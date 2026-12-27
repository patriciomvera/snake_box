import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s41895 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490135) (lf 6272568606372032331796) (lf 57349)) (node (lf 123158188531870) (lf 1117009264881107028) (lf 123158188531870) (lf 123158188531870)) (node (lf 5033746499) (lf 116553870114856) (lf 5033746499) (lf 5033746499)) (node (lf 6778806309) (lf 9150612004428334268512) (lf 6778806309) (lf 6778806309))) (node (node (lf 9740061023700435124228) (lf 9060024344) (lf 972858889278717972) (lf 9740061023700435124228)) (node (lf 58827831877675) (lf 94561490010136) (lf 58827831877675) (lf 58827831877675)) (node (lf 13893198019) (lf 963864884029063212) (lf 13893198019) (lf 13893198019)) (node (lf 69826438324327) (lf 1103473178908606496) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 5436088337) (lf 136348502523932) (lf 7969903254934091546656) (lf 5436088337)) (node (lf 62126769446957) (lf 1080987063388209176) (lf 62126769446957) (lf 62126769446957)) (node (lf 12544182333624451366932) (lf 1116998268757737524) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 206716307161176) (lf 8191020976244990836744) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 48929945346057) (lf 117656804573236) (lf 8781623053369664536624) (lf 48929945346057)) (node (lf 1531963) (lf 963872580610506780) (lf 1531963) (lf 1531963)) (node (lf 14967087259) (lf 8855473085556978401338) (lf 14967087259) (lf 14967087259)) (node (lf 3277089) (lf 1071957875511640072) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1335429) (lf 3514795) (lf 8191048004439824875540) (lf 1335429)) (node (lf 12013854883) (lf 1117015861950873696) (lf 12013854883) (lf 12013854883)) (node (lf 11953940565910645915652) (lf 1116992771199516712) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 61029808136231) (lf 1117019159881777254) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 42333143932933) (lf 116557561364504) (lf 7969732112650693017622) (lf 42333143932933)) (node (lf 1417261) (lf 125351036878872) (lf 1417261) (lf 1417261)) (node (lf 1062970472097464516) (lf 864785694911365164) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7584211025) (lf 134701315129382) (lf 7584211025) (lf 7584211025))) (node (node (lf 10403094675) (lf 112155286634507) (lf 7969786163542802956324) (lf 10403094675)) (node (lf 1080961229026328720) (lf 102258474024988) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 47834326425623) (lf 1008923970718318644) (lf 47834326425623) (lf 47834326425623)) (node (lf 3187075) (lf 6493947543058389352456) (lf 3187075) (lf 3187075))) (node (node (lf 12550627475) (lf 136347495333899) (lf 999917876880851032) (lf 12550627475)) (node (lf 483357) (lf 105561572507676) (lf 483357) (lf 483357)) (node (lf 15101305045) (lf 8855446067257749012544) (lf 15101305045) (lf 15101305045)) (node (lf 3244337) (lf 6051198665889813790732) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2483101701) (lf 3309935) (lf 7453223277486374420500) (lf 2483101701)) (node (lf 125355399856260) (lf 9329164394) (lf 125355399856260) (lf 125355399856260)) (node (lf 56630687883331) (lf 1008922871206674472) (lf 56630687883331) (lf 56630687883331)) (node (lf 6913040425) (lf 1103503963624030216) (lf 6913040425) (lf 6913040425))) (node (node (lf 385041) (lf 94567060045852) (lf 7305766419586253045782) (lf 385041)) (node (lf 130304007577741) (lf 1035930175722176536) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449862223) (lf 8486511174787770613804) (lf 7449862223) (lf 7449862223)) (node (lf 2023669) (lf 1103512763341062206) (lf 2023669) (lf 2023669))) (node (node (lf 83418980732527781374738436) (lf 131950724382760) (lf 855785095410728998) (lf 83418980732527781374738436)) (node (lf 34638307581975) (lf 954857684640038940) (lf 34638307581975) (lf 34638307581975)) (node (lf 122609976533143) (lf 1080990361923141684) (lf 122609976533143) (lf 122609976533143)) (node (lf 3178765) (lf 828752500516749320) (lf 3178765) (lf 3178765))) (node (node (lf 2080595991) (lf 864793392365174842) (lf 2080595991) (lf 2080595991)) (node (lf 69823216705591) (lf 1117010363385823260) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025162911) (lf 1117004866230616140) (lf 123710025162911) (lf 123710025162911)) (node (lf 3547567) (lf 6493929530858903093260) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221666949) (lf 3506553) (lf 882806691967041556) (lf 13221666949)) (node (lf 819750800901554310) (lf 7113768984) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13356277897) (lf 1080989262411497512) (lf 13356277897) (lf 13356277897)) (node (lf 1630363545428901930) (lf 1103469879568367636) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1302663) (lf 116553869918219) (lf 8191210137324945391642) (lf 1302663)) (node (lf 7449468967) (lf 963886874261880856) (lf 7449468967) (lf 7449468967)) (node (lf 5704933443) (lf 954865381221548084) (lf 5704933443) (lf 5704933443)) (node (lf 8121147495) (lf 7453115184498247565320) (lf 8121147495) (lf 8121147495))) (node (node (lf 84023517546404981246148614) (lf 1035922481624170540) (lf 999890383050244134) (lf 84023517546404981246148614)) (node (lf 135802505322663) (lf 125351036878876) (lf 135802505322663) (lf 135802505322663)) (node (lf 66526963769429) (lf 8412670160794827784246) (lf 66526963769429) (lf 66526963769429)) (node (lf 3211543) (lf 8781397851398063046664) (lf 3211543) (lf 3211543))) (node (node (lf 8191210140627843104918) (lf 1116998269764829248) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 860289795624386718) (lf 131949851967516) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 123709958095064) (lf 1117009264277127252) (lf 123709958095064) (lf 123709958095064)) (node (lf 3391821) (lf 7305658327697637818380) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 548869) (lf 3342681) (lf 7305586274501646270484) (lf 548869)) (node (lf 1335331) (lf 1008923973335646294) (lf 1335331) (lf 1335331)) (node (lf 15235326147) (lf 126450682724392) (lf 15235326147) (lf 15235326147)) (node (lf 1099008066820260036) (lf 1080987063388291168) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 79174032212100) (lf 3489857543) (lf 8781623037976501747732) (lf 79174032212100)) (node (lf 90067113590792198824411146) (lf 1008900880973791256) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388921869) (lf 94565113954348) (lf 44535388921869) (lf 44535388921869)) (node (lf 110621361578709332567638062) (lf 134700912476192) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 11879456909) (lf 8455946251) (lf 6494001601647080685604) (lf 11879456909)) (node (lf 91882494649641645491191824) (lf 1080989262411497496) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 119311307530389) (lf 1026932871938015284) (lf 119311307530389) (lf 119311307530389)) (node (lf 1121531563521802424) (lf 6272568599774962565128) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 48930482233353) (lf 125351036878859) (lf 999903583229689918) (lf 48930482233353)) (node (lf 105015911276715) (lf 1080966172666970140) (lf 105015911276715) (lf 105015911276715)) (node (lf 14967005387) (lf 1080966173606936634) (lf 14967005387) (lf 14967005387)) (node (lf 3162407) (lf 8781505937789120135176) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335431) (lf 3457381) (lf 6272613642368306118676) (lf 1335431)) (node (lf 8338730055520019054755) (lf 1080989264223535204) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15369543875) (lf 102263037575208) (lf 15369543875) (lf 15369543875)) (node (lf 135805726941383) (lf 1103458883646619656) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 81000834017446539126980612) (lf 125353386082328) (lf 7231871356900223533078) (lf 81000834017446539126980612)) (node (lf 24741897609229) (lf 136347495333912) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854107422429315212) (lf 8412634126500250615852) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1657386792661942320) (lf 1103489672657010736) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 12013723795) (lf 117657073008680) (lf 7969885242734605287460) (lf 12013723795)) (node (lf 1466419) (lf 123151745089564) (lf 1466419) (lf 1466419)) (node (lf 103367511405016791359471638) (lf 1080981565829988404) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3318163) (lf 8191047997842755108872) (lf 3318163) (lf 3318163))) (node (node (lf 2214830107) (lf 864791193073483830) (lf 8781560015069509140550) (lf 2214830107)) (node (lf 434221) (lf 1117004865827602460) (lf 434221) (lf 434221)) (node (lf 69825498701911) (lf 1026926275271098432) (lf 69825498701911) (lf 69825498701911)) (node (lf 3391797) (lf 828743704692031500) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4630618117) (lf 3482023) (lf 6494001592850987663380) (lf 4630618117)) (node (lf 30239724216359) (lf 136348771008632) (lf 30239724216359) (lf 30239724216359)) (node (lf 12027736550504384708614) (lf 1117009263874179112) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8121098341) (lf 1103469879031496716) (lf 8121098341) (lf 8121098341))) (node (node (lf 385055) (lf 3489890315) (lf 7969903249436533407766) (lf 385055)) (node (lf 1062946280693907596) (lf 963875879145439256) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14966972615) (lf 1026915281496997932) (lf 14966972615) (lf 14966972615)) (node (lf 2023651) (lf 134706147213392) (lf 2023651) (lf 2023651))) (node (node (lf 116558232961156) (lf 8456044555) (lf 101166210482214) (lf 116558232961156)) (node (lf 105015777091763) (lf 1035922479140667420) (lf 105015777091763) (lf 105015777091763)) (node (lf 8191327264458147414166) (lf 8456585268) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3293453) (lf 738665111048454152) (lf 3293453) (lf 3293453))) (node (node (lf 6375596055) (lf 1035930177937129530) (lf 6375596055) (lf 6375596055)) (node (lf 96114251522628260181950494) (lf 1080987063388209180) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1843297) (lf 9150548947436481200212) (lf 1843297) (lf 1843297)) (node (lf 3342661) (lf 7305604284502109274124) (lf 3342661) (lf 3342661)))) (node (node (node (lf 188423) (lf 3359103) (lf 999900282278887444) (lf 188423)) (node (lf 8486322024707295297670) (lf 94560953106456) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 118760544960648) (lf 1080990361923141672) (lf 118760544960648) (lf 118760544960648)) (node (lf 16175177901) (lf 134702523645972) (lf 16175177901) (lf 16175177901))) (node (node (lf 1695903) (lf 123154362794012) (lf 8191093047033168429088) (lf 1695903)) (node (lf 12819243183) (lf 116555346771992) (lf 12819243183) (lf 12819243183)) (node (lf 14295916691) (lf 102261695397940) (lf 14295916691) (lf 14295916691)) (node (lf 8523800663) (lf 5682263782215928414216) (lf 8523800663) (lf 8523800663))) (node (node (lf 118209782145171) (lf 1116987274916986924) (lf 972878685991010346) (lf 118209782145171)) (node (lf 9076653869361651925158) (lf 136347495333916) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12691792317210438565912) (lf 1026920779055136822) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3326231) (lf 7453250292487068925960) (lf 3326231) (lf 3326231))) (node (node (lf 53328528777241) (lf 963882479772155980) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115691389105) (lf 837764092583575592) (lf 106115691389105) (lf 106115691389105)) (node (lf 123709823844512) (lf 1008923972731666518) (lf 123709823844512) (lf 123709823844512)) (node (lf 3244369) (lf 7969786150348663422988) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 548875) (lf 3277151) (lf 5903651739295679725588) (lf 548875)) (node (lf 2886000675) (lf 1117010364392734806) (lf 2886000675) (lf 2886000675)) (node (lf 14161633475) (lf 8456142888) (lf 14161633475) (lf 14161633475)) (node (lf 1099008066820014244) (lf 9150621013826612281444) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 352267) (lf 100064618266648) (lf 828750302432985110) (lf 352267)) (node (lf 102816082665643) (lf 94566456066072) (lf 102816082665643) (lf 102816082665643)) (node (lf 1495239061920104460) (lf 7527091331768779194412) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 132507192058031) (lf 1103473179177041956) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 792721505079361672) (lf 3489988619) (lf 7969741127546529169444) (lf 792721505079361672)) (node (lf 132503030849709) (lf 1080990361923141656) (lf 132503030849709) (lf 132503030849709)) (node (lf 9003002018649834406084) (lf 963886874261880884) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2007261) (lf 7305586267904576503816) (lf 2007261) (lf 2007261))) (node (node (lf 1269787) (lf 7113965575) (lf 1071964475802632260) (lf 1269787)) (node (lf 104466155454634) (lf 954868679756480540) (lf 104466155454634) (lf 104466155454634)) (node (lf 122060556353738) (lf 7896161332227578953792) (lf 122060556353738) (lf 122060556353738)) (node (lf 3309863) (lf 8781541966586139164680) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597579) (lf 3342697) (lf 720657309608706068) (lf 1597579)) (node (lf 55528894308389) (lf 126453166194790) (lf 55528894308389) (lf 55528894308389)) (node (lf 13758931077) (lf 105560230330408) (lf 13758931077) (lf 13758931077)) (node (lf 1108016365720846534) (lf 1103472077786349576) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 112711552868493) (lf 9060565016) (lf 8191102048734865047574) (lf 112711552868493)) (node (lf 97318390292645) (lf 918834384642424856) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465223) (lf 918828890439909420) (lf 5436465223) (lf 5436465223)) (node (lf 132507124990128) (lf 134703329247300) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 7748434236364146507923) (lf 123154631229480) (lf 8781623046772594769956) (lf 7748434236364146507923)) (node (lf 12550856883) (lf 131948911853596) (lf 12550856883) (lf 12550856883)) (node (lf 122610110881991) (lf 123152416636980) (lf 122610110881991) (lf 122610110881991)) (node (lf 3514795) (lf 828750301493461000) (lf 3514795) (lf 3514795))) (node (node (lf 2214830101) (lf 1008906381149601846) (lf 1071975465952673872) (lf 2214830101)) (node (lf 35738356244535) (lf 1035944469373550620) (lf 35738356244535) (lf 35738356244535)) (node (lf 12913153249393488019486) (lf 9150666030031676768320) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3359031) (lf 7453151215494289850380) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9463472261) (lf 3424627) (lf 7969741118750436147220) (lf 9463472261)) (node (lf 56628540203047) (lf 100059182235672) (lf 56628540203047) (lf 56628540203047)) (node (lf 14430036163) (lf 1035945568885194792) (lf 14430036163) (lf 14430036163)) (node (lf 1621361844068073572) (lf 134702523580428) (lf 1621361844068073572) (lf 1621361844068073572))) (node (node (lf 1187979) (lf 102263641554972) (lf 7010483408616565243930) (lf 1187979)) (node (lf 3288719403) (lf 1116998268757737496) (lf 3288719403) (lf 3288719403)) (node (lf 62128917192781) (lf 864791188308672564) (lf 62128917192781) (lf 62128917192781)) (node (lf 1859763) (lf 5682227753418909384712) (lf 1859763) (lf 1859763))) (node (node (lf 30238247673875) (lf 94567328546860) (lf 7453376409769309945894) (lf 30238247673875)) (node (lf 105015777091735) (lf 94566456066076) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076798001593970114710) (lf 8412553067204515938358) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3244303) (lf 6494001586253917896712) (lf 3244303) (lf 3244303))) (node (node (lf 12819112095) (lf 1116994971498381370) (lf 12819112095) (lf 12819112095)) (node (lf 106115691372703) (lf 125351439925276) (lf 106115691372703) (lf 106115691372703)) (node (lf 53332287299617) (lf 9150593983432754987092) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260743) (lf 7010483400919983849484) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1237127) (lf 3473791) (lf 7453367392674450538516) (lf 1237127)) (node (lf 26940786663433) (lf 116553870016536) (lf 26940786663433) (lf 26940786663433)) (node (lf 14497120392) (lf 1117024657037197352) (lf 14497120392) (lf 14497120392)) (node (lf 1957999) (lf 1103500665894404116) (lf 1957999) (lf 1957999))) (node (node (lf 1140957193) (lf 125353654517788) (lf 792721500716531744) (lf 1140957193)) (node (lf 16040452267) (lf 1008923970718318616) (lf 16040452267) (lf 16040452267)) (node (lf 1728707) (lf 918839882200645684) (lf 1728707) (lf 1728707)) (node (lf 16712130791) (lf 6272559592575707807752) (lf 16712130791) (lf 16712130791))) (node (node (lf 963870385950048390) (lf 102263909990452) (lf 891813893100847152) (lf 963870385950048390)) (node (lf 9076653868811560468630) (lf 954863182198259740) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136904298930391) (lf 8412580091001303466042) (lf 136904298930391) (lf 136904298930391)) (node (lf 3195163) (lf 7305703361494888349704) (lf 3195163) (lf 3195163))) (node (node (lf 87045020344130017658339344) (lf 1117004867103031372) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 869299194036617376) (lf 1026915279751708712) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 7181492323) (lf 1026938371241181270) (lf 7181492323) (lf 7181492323)) (node (lf 3375445) (lf 101164465651724) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375457) (lf 7305604288900155785236) (lf 77978150488493595035746308)) (node (lf 11476967587) (lf 1026943867054456843) (lf 11476967587) (lf 11476967587)) (node (lf 55531042086981) (lf 954863182198259752) (lf 55531042086981) (lf 55531042086981)) (node (lf 7449927719) (lf 1117018060370149476) (lf 7449927719) (lf 7449927719))) (node (node (lf 1400971) (lf 105562176487448) (lf 6125057705276382412822) (lf 1400971)) (node (lf 783720904639398026) (lf 112155286732824) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 121509793849485) (lf 9150422824656682041388) (lf 121509793849485) (lf 121509793849485)) (node (lf 131957436039342) (lf 134701180911652) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1812127763) (lf 100064886702120) (lf 828759099465662500) (lf 1812127763)) (node (lf 132503030833297) (lf 131949851967512) (lf 132503030833297) (lf 132503030833297)) (node (lf 1761367) (lf 116555346772020) (lf 1761367) (lf 1761367)) (node (lf 1720444884563640414) (lf 8191029983444245594120) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10404224882845061103626) (lf 131950455947316) (lf 111063023091786) (lf 10404224882845061103626)) (node (lf 855786745484361882) (lf 1035933474257109020) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122059885199514) (lf 8265105220901695832128) (lf 122059885199514) (lf 122059885199514)) (node (lf 3244331) (lf 8191327221019652587528) (lf 3244331) (lf 3244331)))) (node (node (node (lf 7158066364012550996100) (lf 3506539) (lf 6125057704176870785044) (lf 7158066364012550996100)) (node (lf 125905692565637) (lf 126452897923174) (lf 125905692565637) (lf 125905692565637)) (node (lf 125908377247941) (lf 1026932871938015272) (lf 125908377247941) (lf 125908377247941)) (node (lf 1108016365720617126) (lf 1103486371437723656) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 7527046280383705464964) (lf 136348770959384) (lf 101165136740374) (lf 7527046280383705464964)) (node (lf 130303739125925) (lf 1080963973643681816) (lf 130303739125925) (lf 130303739125925)) (node (lf 6375989323) (lf 8855401020266358947884) (lf 6375989323) (lf 6375989323)) (node (lf 811091) (lf 134705074077790) (lf 811091) (lf 811091))) (node (node (lf 46731190542357) (lf 126453166161960) (lf 828759099599880230) (lf 46731190542357)) (node (lf 12550824083) (lf 819749693805658140) (lf 12550824083) (lf 12550824083)) (node (lf 122609976631495) (lf 1080989262411497524) (lf 122609976631495) (lf 122609976631495)) (node (lf 3227913) (lf 8191075019440519381000) (lf 3227913) (lf 3227913))) (node (node (lf 2214846491) (lf 1080963973643681803) (lf 2214846491) (lf 2214846491)) (node (lf 69823350956087) (lf 116556688949276) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101321431) (lf 963882478899740748) (lf 15101321431) (lf 15101321431)) (node (lf 3244351) (lf 8781316788803793485836) (lf 3244351) (lf 3244351)))) (node (node (node (lf 10000375941) (lf 3408249) (lf 828759098391920660) (lf 10000375941)) (node (lf 88859811120685952419553286) (lf 117653515763736) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 15503909063) (lf 1035951066443415592) (lf 15503909063) (lf 15503909063)) (node (lf 61030076801067) (lf 1103492968776024076) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1695889) (lf 105557411463179) (lf 6493992588950267789338) (lf 1695889)) (node (lf 3154468903) (lf 1035940071326973976) (lf 3154468903) (lf 3154468903)) (node (lf 12396716473473078771728) (lf 100062672109620) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2007269) (lf 6272523563778688778248) (lf 2007269) (lf 2007269))) (node (node (lf 47832447000599) (lf 963864884028997643) (lf 8781541983078813581350) (lf 47832447000599)) (node (lf 105015642841255) (lf 112155286732828) (lf 105015642841255) (lf 105015642841255)) (node (lf 48934106603545) (lf 8486367065097252634678) (lf 48934106603545) (lf 48934106603545)) (node (lf 3195157) (lf 7453232278088559411208) (lf 3195157) (lf 3195157))) (node (node (lf 14966579355) (lf 963875879145439243) (lf 14966579355) (lf 14966579355)) (node (lf 864796144299327662) (lf 1080990361923141660) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 123710025212121) (lf 9150611997831264501844) (lf 123710025212121) (lf 123710025212121)) (node (lf 3195211) (lf 6493992581253686394892) (lf 3195211) (lf 3195211)))) (node (node (node (lf 22541666164741) (lf 136348502523915) (lf 7969885233938512265236) (lf 22541666164741)) (node (lf 3288670245) (lf 126450682626072) (lf 3288670245) (lf 3288670245)) (node (lf 12175328513094859710474) (lf 837764092583641132) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 69826572574823) (lf 134702523662358) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 2214731785) (lf 9060565020) (lf 972878685319921696) (lf 2214731785)) (node (lf 1450033) (lf 1117010363385823256) (lf 1450033) (lf 1450033)) (node (lf 46734814781461) (lf 1026926274868150324) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577781943) (lf 7305577260705321746440) (lf 16577781943) (lf 16577781943))) (node (node (lf 13745439023113) (lf 112159514787892) (lf 7969903263730184568880) (lf 13745439023113)) (node (lf 136352328261814) (lf 1116992771199516700) (lf 136352328261814) (lf 136352328261814)) (node (lf 16711885013) (lf 9150503897146556252218) (lf 16711885013) (lf 16711885013)) (node (lf 3440925) (lf 891813890416492552) (lf 3440925) (lf 3440925))) (node (node (lf 123708011454623) (lf 1026937272333533268) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115221553312) (lf 100059182432296) (lf 106115221553312) (lf 106115221553312)) (node (lf 15504007363) (lf 9150666042126304673878) (lf 15504007363) (lf 15504007363)) (node (lf 3490133) (lf 5682272796012252938260) (lf 3490133) (lf 3490133)))))) (node (node (node (node (node (lf 90117) (lf 3178841) (lf 6493929535256949604372) (lf 90117)) (node (lf 1008911880453079184) (lf 1117009265149542484) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 13356277955) (lf 117653515960360) (lf 13356277955) (lf 13356277955)) (node (lf 6778560549) (lf 1026943868799320160) (lf 6778560549) (lf 6778560549))) (node (node (lf 9740061028098481635332) (lf 2684551179) (lf 999880487445594132) (lf 9740061028098481635332)) (node (lf 32438747488291) (lf 918828887084204056) (lf 32438747488291) (lf 32438747488291)) (node (lf 927853687049044106) (lf 1008900880973856812) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 69826438324303) (lf 134702523744288) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 5436219409) (lf 136347495137291) (lf 972865486348484640) (lf 5436219409)) (node (lf 62126769446953) (lf 1117015860944044056) (lf 62126769446953) (lf 62126769446953)) (node (lf 1531270608053633044) (lf 105561572507700) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 136905775325369) (lf 5903633718300100444168) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 18143619751945) (lf 117653515960331) (lf 891817192172601406) (lf 18143619751945)) (node (lf 4228341811) (lf 1008908577555300380) (lf 4228341811) (lf 4228341811)) (node (lf 14832787659) (lf 1035930177333149754) (lf 14832787659) (lf 14832787659)) (node (lf 3326241) (lf 7453340364479616499720) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1597573) (lf 3375461) (lf 8781343814799604269076) (lf 1597573)) (node (lf 15235080355) (lf 1117015860944044043) (lf 15235080355) (lf 15235080355)) (node (lf 11953940565911115702276) (lf 100064014286888) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 131407143526599) (lf 1117024657037197418) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 42334217805837) (lf 117656804573208) (lf 8781388851895389683734) (lf 42334217805837)) (node (lf 26941055131685) (lf 126450682724376) (lf 26941055131685) (lf 26941055131685)) (node (lf 990904631520952460) (lf 7822338316140471222316) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7584210993) (lf 1103478677137915946) (lf 7584210993) (lf 7584210993))) (node (node (lf 12013707411) (lf 116557292929064) (lf 855785095276511268) (lf 12013707411)) (node (lf 8855301943827497320592) (lf 105557411561500) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 52232641372183) (lf 1026938369496236084) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195139) (lf 7010456377123196321800) (lf 3195139) (lf 3195139))) (node (node (lf 837756402512576650) (lf 136348770959412) (lf 1071975470918910040) (lf 837756402512576650)) (node (lf 532533) (lf 1008918473160097820) (lf 532533) (lf 532533)) (node (lf 15101305037) (lf 9150593972437638709312) (lf 15101305037) (lf 15101305037)) (node (lf 3309873) (lf 6124985642184786214924) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4630585349) (lf 3342703) (lf 738671708118220820) (lf 4630585349)) (node (lf 1026915284114751620) (lf 1117024657037197323) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 56630687948871) (lf 1026937269984591912) (lf 56630687948871) (lf 56630687948871)) (node (lf 8121098343) (lf 1103463281961631756) (lf 8121098343) (lf 8121098343))) (node (node (lf 647185) (lf 94560953008139) (lf 7969849206241004863510) (lf 647185)) (node (lf 130303739076749) (lf 102263037575192) (lf 130303739076749) (lf 130303739076749)) (node (lf 13893198023) (lf 9150593961442522431532) (lf 13893198023) (lf 13893198023)) (node (lf 2007267) (lf 134703328395332) (lf 2007267) (lf 2007267))) (node (node (lf 10000416900) (lf 136348502523944) (lf 882806693175001126) (lf 10000416900)) (node (lf 11437512784544503578662) (lf 963864884028997660) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 135804653068439) (lf 1117019159478976564) (lf 135804653068439) (lf 135804653068439)) (node (lf 3195149) (lf 7010501413119470108680) (lf 3195149) (lf 3195149))) (node (node (lf 4228112411) (lf 918836587893719098) (lf 4228112411) (lf 4228112411)) (node (lf 69823216672815) (lf 117656200593436) (lf 69823216672815) (lf 69823216672815)) (node (lf 14967038159) (lf 8265105231896812109908) (lf 14967038159) (lf 14967038159)) (node (lf 3178821) (lf 6125012663782550487052) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221798021) (lf 3187075) (lf 891813891221798932) (lf 13221798021)) (node (lf 1035923583015338118) (lf 131948911755288) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14564253833) (lf 1117018059967332392) (lf 14564253833) (lf 14564253833)) (node (lf 1630361895557480490) (lf 1103472078591655956) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1433735) (lf 116557561364508) (lf 6125057710773940551712) (lf 1433735)) (node (lf 7449600047) (lf 1008922871206674456) (lf 7449600047) (lf 7449600047)) (node (lf 14430150867) (lf 963872580610506804) (lf 14430150867) (lf 14430150867)) (node (lf 8121147479) (lf 630578719991365640) (lf 8121147479) (lf 8121147479))) (node (node (lf 84023517546408279848181766) (lf 94565113888779) (lf 8191327237512327004198) (lf 84023517546408279848181766)) (node (lf 135802505322647) (lf 126450682724380) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332287332377) (lf 8855401025763917086774) (lf 53332287332377) (lf 53332287332377)) (node (lf 3227927) (lf 6494019600652427411464) (lf 3227927) (lf 3227927))) (node (node (lf 1318945) (lf 1116998270033264704) (lf 1318945) (lf 1318945)) (node (lf 1581121) (lf 136347898544156) (lf 1581121) (lf 1581121)) (node (lf 1013431976714764448) (lf 8412724221582542372950) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3490125) (lf 7969759128750899150860) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 155655) (lf 3162463) (lf 675621313334919188) (lf 155655)) (node (lf 2617548835) (lf 1035945571099918422) (lf 2617548835) (lf 2617548835)) (node (lf 13624729795) (lf 7113965608) (lf 13624729795) (lf 13624729795)) (node (lf 1099008066820260004) (lf 9150666047623862812768) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 1138699) (lf 9060122648) (lf 7010456384819777716246) (lf 1138699)) (node (lf 90068884478223274941366282) (lf 1026915279751708696) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 42336231399437) (lf 1080958476085526572) (lf 42336231399437) (lf 42336231399437)) (node (lf 110621361578709332299202606) (lf 1103500666699710496) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10805715081) (lf 94560953106443) (lf 828753601907441700) (lf 10805715081)) (node (lf 91882494649641645491159056) (lf 1117018059967332376) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 121510599237829) (lf 112157300195380) (lf 121510599237829) (lf 121510599237829)) (node (lf 1121531563521802424) (lf 6493929528659879837704) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10330573015638421454868) (lf 126452897726516) (lf 1071961177267748926) (lf 10330573015638421454868)) (node (lf 105015911276699) (lf 1116994970222805020) (lf 105015911276699) (lf 105015911276699)) (node (lf 14967005339) (lf 1116994970625966138) (lf 14967005339) (lf 14967005339)) (node (lf 3211559) (lf 7305793433487435923464) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597575) (lf 3506533) (lf 828750302298767380) (lf 1597575)) (node (lf 1351717) (lf 1117018061242564708) (lf 1351717) (lf 1351717)) (node (lf 125908377182403) (lf 1008911876090232872) (lf 125908377182403) (lf 125908377182403)) (node (lf 135805726941351) (lf 1103463281693196296) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 81000834017453136398098442) (lf 125351036649483) (lf 7305658333195195957270) (lf 81000834017453136398098442)) (node (lf 3020251149) (lf 8456142872) (lf 3020251149) (lf 3020251149)) (node (lf 1062970472097415308) (lf 8486421102795223040044) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 132507192107185) (lf 134701986218032) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14161207443) (lf 123151745089543) (lf 972867685371740196) (lf 14161207443)) (node (lf 3691421747) (lf 125351036780572) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215052822) (lf 1117010363385823284) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3350935) (lf 6051252706886319079432) (lf 3350935) (lf 3350935))) (node (node (lf 15944730714125) (lf 918834388870463542) (lf 999907975236288582) (lf 15944730714125)) (node (lf 434205) (lf 963886874261880860) (lf 434205) (lf 434205)) (node (lf 69825498701903) (lf 1026926276613275712) (lf 69825498701903) (lf 69825498701903)) (node (lf 3473717) (lf 7010429357724455305228) (lf 3473717) (lf 3473717)))) (node (node (node (lf 2483200005) (lf 3506545) (lf 828753600833699860) (lf 2483200005)) (node (lf 56628003282983) (lf 2684583960) (lf 56628003282983) (lf 56628003282983)) (node (lf 12027736550504854511622) (lf 116556688949288) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 7584129065) (lf 1103472078054785036) (lf 7584129065) (lf 7584129065))) (node (node (lf 647199) (lf 9328558108) (lf 8191327228716233981974) (lf 647199)) (node (lf 1062944631225090188) (lf 1026926274868150296) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16040714439) (lf 1116987273641803820) (lf 16040714439) (lf 16040714439)) (node (lf 2023635) (lf 1103503968992739416) (lf 2023635) (lf 2023635))) (node (node (lf 116558232961156) (lf 9329164328) (lf 972878685722574886) (lf 116558232961156)) (node (lf 101717107957927) (lf 94565113888796) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002144061571222) (lf 1117024657037197364) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3326221) (lf 7969732104954111623176) (lf 3326221) (lf 3326221))) (node (node (lf 6375858207) (lf 1035930178205564986) (lf 6375858207) (lf 6375858207)) (node (lf 106115691405495) (lf 1117015860944044060) (lf 106115691405495) (lf 106115691405495)) (node (lf 53332690018385) (lf 8412724220483030745172) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162439) (lf 693631313797922828) (lf 3162439) (lf 3162439)))) (node (node (node (lf 319495) (lf 3383707) (lf 1071957876316946452) (lf 319495)) (node (lf 26940786663461) (lf 3489988632) (lf 26940786663461) (lf 26940786663461)) (node (lf 13289160840) (lf 1117019159478976552) (lf 13289160840) (lf 13289160840)) (node (lf 15906676941) (lf 1103486372243030036) (lf 15906676941) (lf 15906676941))) (node (node (lf 1695919) (lf 123151744991243) (lf 828753601639006240) (lf 1695919)) (node (lf 16040468655) (lf 1080980466318344216) (lf 16040468655) (lf 16040468655)) (node (lf 1761491) (lf 1080966172666970164) (lf 1761491) (lf 1761491)) (node (lf 8523800631) (lf 5903624711100845686792) (lf 8523800631) (lf 8523800631))) (node (node (lf 118209782210711) (lf 100059182432263) (lf 999900283755282474) (lf 118209782210711)) (node (lf 9076653869361651925142) (lf 8456142876) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12691900407449987481624) (lf 8855473083357955145782) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3490073) (lf 8191120055436793167880) (lf 3490073) (lf 3490073))) (node (node (lf 53330676293661) (lf 1026932871938015243) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115691389089) (lf 864785690750451752) (lf 106115691389089) (lf 106115691389089)) (node (lf 1859683) (lf 8486529212276024311894) (lf 1859683) (lf 1859683)) (node (lf 3260753) (lf 855785093665898508) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 286739) (lf 3293535) (lf 6125012668180596998164) (lf 286739)) (node (lf 3422871587) (lf 1117010363385823243) (lf 3422871587) (lf 3422871587)) (node (lf 15235375299) (lf 837769590141796392) (lf 15235375299) (lf 15235375299)) (node (lf 1892455) (lf 1035953267077333092) (lf 1892455) (lf 1892455))) (node (node (lf 614411) (lf 102263641554968) (lf 720658409120333846) (lf 614411)) (node (lf 102815948431523) (lf 100059182432280) (lf 102815948431523) (lf 102815948431523)) (node (lf 1495237412451287052) (lf 8412535047308448284716) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 131957436235982) (lf 1103478676735262756) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1204243) (lf 9328558120) (lf 8191102056431446442020) (lf 1204243)) (node (lf 132504104607919) (lf 1117019159478976536) (lf 132504104607919) (lf 132504104607919)) (node (lf 9003002018649834406036) (lf 1008922871206674484) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1941725) (lf 7453160220494521352200) (lf 1941725) (lf 1941725))) (node (node (lf 85231410240267290920763402) (lf 9060565044) (lf 972886383511928902) (lf 85231410240267290920763402)) (node (lf 104466155454618) (lf 963875879145439260) (lf 104466155454618) (lf 104466155454618)) (node (lf 122060556353690) (lf 8265096213702441074752) (lf 122060556353690) (lf 122060556353690)) (node (lf 3326247) (lf 7969903241739952013320) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1335443) (lf 3391851) (lf 7969714097152671875092) (lf 1335443)) (node (lf 55528894341157) (lf 1080990363735162982) (lf 55528894341157) (lf 55528894341157)) (node (lf 15369674949) (lf 1080969471201902632) (lf 15369674949) (lf 15369674949)) (node (lf 1108016365720846502) (lf 1103473177297993736) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 112711552835717) (lf 131950455947288) (lf 6494019608349008805910) (lf 112711552835717)) (node (lf 97318390292621) (lf 954863182198259736) (lf 97318390292621) (lf 97318390292621)) (node (lf 6376005711) (lf 8412670155297269645356) (lf 6376005711) (lf 6376005711)) (node (lf 16175186096) (lf 134703463465030) (lf 16175186096) (lf 16175186096))) (node (node (lf 1220629) (lf 125353386082344) (lf 828755801064947750) (lf 1220629)) (node (lf 12282388643) (lf 136347495235612) (lf 12282388643) (lf 12282388643)) (node (lf 122610110881943) (lf 1080987063388209204) (lf 122610110881943) (lf 122610110881943)) (node (lf 3383707) (lf 7305631303900850290696) (lf 3383707) (lf 3383707))) (node (node (lf 1946329101) (lf 1035927978913873974) (lf 1946329101) (lf 1946329101)) (node (lf 35738356244511) (lf 116555346771996) (lf 35738356244511) (lf 35738356244511)) (node (lf 12913288357932668928030) (lf 1116998269160849472) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3424567) (lf 666609716033650700) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10000343173) (lf 3506547) (lf 8191102047635353419796) (lf 10000343173)) (node (lf 88858040197222780681601030) (lf 102258473926680) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15503777987) (lf 1117010363385823272) (lf 15503777987) (lf 15503777987)) (node (lf 1621357445350457384) (lf 1103486371706159116) (lf 1621357445350457384) (lf 1621357445350457384))) (node (node (lf 1187975) (lf 102258473926667) (lf 7305631313796454940698) (lf 1187975)) (node (lf 3288719399) (lf 105561572507672) (lf 3288719399) (lf 3288719399)) (node (lf 53331750395921) (lf 954863182198259764) (lf 53331750395921) (lf 53331750395921)) (node (lf 1728691) (lf 5903588682303826657288) (lf 1728691) (lf 1728691))) (node (node (lf 47830433718291) (lf 837764098019508268) (lf 891803991053746214) (lf 47830433718291)) (node (lf 101717107859607) (lf 100059182432284) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777753) (lf 8486340043499488362550) (lf 1777753) (lf 1777753)) (node (lf 3260687) (lf 828753600028393480) (lf 3260687) (lf 3260687))) (node (node (lf 14966595743) (lf 102263642112058) (lf 14966595743) (lf 14966595743)) (node (lf 105015911309487) (lf 1080989262411497500) (lf 105015911309487) (lf 105015911309487)) (node (lf 1585320401457315920) (lf 8486529211176512684116) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3293511) (lf 7305631306099873546252) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1368199) (lf 3506559) (lf 882786896194338836) (lf 1368199)) (node (lf 3288670247) (lf 117653515862040) (lf 3288670247) (lf 3288670247)) (node (lf 1663051) (lf 131949851967528) (lf 1663051) (lf 1663051)) (node (lf 62129856929895) (lf 1103503964429336596) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 2214731789) (lf 126452897726492) (lf 855785095008075808) (lf 2214731789)) (node (lf 12819226791) (lf 1026938369496236056) (lf 12819226791) (lf 12819226791)) (node (lf 1728659) (lf 954868679756480564) (lf 1728659) (lf 1728659)) (node (lf 16712130775) (lf 6493920521460625080328) (lf 16712130775) (lf 16712130775))) (node (node (lf 963870386419851398) (lf 105562176487476) (lf 101166881570864) (lf 963870386419851398)) (node (lf 136902151184567) (lf 1026920777309929500) (lf 136902151184567) (lf 136902151184567)) (node (lf 16711885015) (lf 8486367067296275890234) (lf 16711885015) (lf 16711885015)) (node (lf 3244315) (lf 792708306576998408) (lf 3244315) (lf 3244315))) (node (node (lf 87046200935750735069642768) (lf 963886877550231636) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 106115624272048) (lf 1080958476085461032) (lf 106115624272048) (lf 106115624272048)) (node (lf 15504023779) (lf 8855473100950141190230) (lf 15504023779) (lf 15504023779)) (node (lf 3391829) (lf 972878683977744396) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1106053) (lf 3408225) (lf 7453178241490100633620) (lf 1106053)) (node (lf 12013838499) (lf 1035951068658057312) (lf 12013838499) (lf 12013838499)) (node (lf 55531042021381) (lf 1008906378532012072) (lf 55531042021381) (lf 55531042021381)) (node (lf 6912794663) (lf 1117019159479009382) (lf 6912794663) (lf 6912794663))) (node (node (lf 1663115) (lf 112159246352408) (lf 6272631657866327261206) (lf 1663115)) (node (lf 837765199746654346) (lf 116553870114840) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 130305886871693) (lf 7527136367765052981292) (lf 130305886871693) (lf 130305886871693)) (node (lf 1080995317645164718) (lf 1103500666968145956) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 3422740499) (lf 102263909990440) (lf 7010555471708161441828) (lf 3422740499)) (node (lf 132504104607889) (lf 94560953106460) (lf 132504104607889) (lf 132504104607889)) (node (lf 52232775721031) (lf 1080980466318344244) (lf 52232775721031) (lf 52232775721031)) (node (lf 1720444884563640382) (lf 5903651732698609958920) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 102815008776339) (lf 131948911951883) (lf 118759604551760) (lf 102815008776339)) (node (lf 532539) (lf 105560230330396) (lf 532539) (lf 532539)) (node (lf 1843421) (lf 9150548936441364922432) (lf 1843421) (lf 1843421)) (node (lf 3309867) (lf 5534689831825006821388) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1089541) (lf 3162479) (lf 6493992585651732906004) (lf 1089541)) (node (lf 94569074278532) (lf 126453166358630) (lf 94569074278532) (lf 94569074278532)) (node (lf 125908377182341) (lf 1117004865827602472) (lf 125908377182341) (lf 125908377182341)) (node (lf 9076870067985174806694) (lf 1103489669972656136) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 918828891648401546) (lf 9060728856) (lf 972878684648833046) (lf 918828891648401546)) (node (lf 130303739125901) (lf 100064014286872) (lf 130303739125901) (lf 130303739125901)) (node (lf 7449731147) (lf 9150548925446248644652) (lf 7449731147) (lf 7449731147)) (node (lf 811059) (lf 134706147819630) (lf 811059) (lf 811059))) (node (node (lf 46732801155093) (lf 9329000488) (lf 7305703377987562766374) (lf 46732801155093)) (node (lf 3557072917) (lf 837764092583575580) (lf 3557072917) (lf 3557072917)) (node (lf 122609976631447) (lf 1117018059967332404) (lf 122609976631447) (lf 122609976631447)) (node (lf 3260681) (lf 6125057697579801018376) (lf 3260681) (lf 3260681))) (node (node (lf 2214846487) (lf 1116992772206690358) (lf 2214846487) (lf 2214846487)) (node (lf 69823350956079) (lf 1026938369496236060) (lf 69823350956079) (lf 69823350956079)) (node (lf 15101321423) (lf 9150611993433217990732) (lf 15101321423) (lf 15101321423)) (node (lf 3277119) (lf 6051207673089068548108) (lf 3277119) (lf 3277119)))) (node (node (node (lf 11074117765) (lf 3424633) (lf 792714903646765076) (lf 11074117765)) (node (lf 88859811120685952352403462) (lf 123151744991256) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127008023044291) (lf 1117015860944044072) (lf 127008023044291) (lf 127008023044291)) (node (lf 61030076604459) (lf 134699570298892) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1302667) (lf 105562444922908) (lf 828753601236353050) (lf 1302667)) (node (lf 4228243499) (lf 1080976068271767576) (lf 4228243499) (lf 4228243499)) (node (lf 12396716473473078755344) (lf 1080963973643681844) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 2007253) (lf 6493884492663606050824) (lf 2007253) (lf 2007253))) (node (node (lf 47832446984211) (lf 1026915282100977708) (lf 7969903258232626429990) (lf 47832446984211)) (node (lf 105015642841239) (lf 116553870114844) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526963769431) (lf 9150449851752004452406) (lf 66526963769431) (lf 66526963769431)) (node (lf 3227925) (lf 747672310303211528) (lf 3227925) (lf 3227925))) (node (node (lf 12819095703) (lf 1008911876090232843) (lf 12819095703) (lf 12819095703)) (node (lf 864796144299327646) (lf 1117019159478976540) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 123710025212065) (lf 1026937271729553492) (lf 123710025212065) (lf 123710025212065)) (node (lf 3244363) (lf 7969732107153134878732) (lf 3244363) (lf 3244363)))) (node (node (node (lf 22541666230281) (lf 9059926040) (lf 8191246162823429537812) (lf 22541666230281)) (node (lf 2751766537) (lf 131948911853592) (lf 2751766537) (lf 2751766537)) (node (lf 12175328513094792527882) (lf 864785690750517292) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 62129856897071) (lf 134700241387542) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 3288473609) (lf 7113768971) (lf 1071957877122252832) (lf 3288473609)) (node (lf 26941189365801) (lf 117656200593432) (lf 26941189365801) (lf 26941189365801)) (node (lf 48933972254741) (lf 1035933474257109044) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577650871) (lf 7453151213295266594824) (lf 16577650871) (lf 16577650871))) (node (node (lf 48929945346069) (lf 116557292929076) (lf 972874282441506864) (lf 48929945346069)) (node (lf 16644513974) (lf 100064014286876) (lf 16644513974) (lf 16644513974)) (node (lf 16711950553) (lf 9150548933142830039098) (lf 16711950553) (lf 16711950553)) (node (lf 3178785) (lf 101164197216264) (lf 3178785) (lf 3178785))) (node (node (lf 123708011454609) (lf 1026937272601968724) (lf 123708011454609) (lf 123708011454609)) (node (lf 1597507) (lf 102258474123304) (lf 1597507) (lf 1597507)) (node (lf 15504007331) (lf 1080981566769725526) (lf 15504007331) (lf 15504007331)) (node (lf 3539285) (lf 5903633724897170210836) (lf 3539285) (lf 3539285)))))) (node (node (node (node (node (lf 155653) (lf 3211609) (lf 828744804740546580) (lf 155653)) (node (lf 1008911880453079184) (lf 116557293273172) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 13624713411) (lf 123151745187880) (lf 13624713411) (lf 13624713411)) (node (lf 1603336999258325028) (lf 8855473106447699329120) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 9740061028098951421958) (lf 9328459800) (lf 1071938082557263892) (lf 9740061028098951421958)) (node (lf 58827831894059) (lf 954857684640038936) (lf 58827831894059) (lf 58827831894059)) (node (lf 1679437) (lf 1026915279751774252) (lf 1679437) (lf 1679437)) (node (lf 69826438291503) (lf 1103486373048336416) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 9731940489) (lf 136348770959388) (lf 999887084515360800) (lf 9731940489)) (node (lf 91880723694654925561987088) (lf 123153758814232) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1531272257522401300) (lf 954875276826345524) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 136905708437720) (lf 6051207670890045292552) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 48930482233365) (lf 123154362794036) (lf 104465953325118) (lf 48930482233365)) (node (lf 3959775259) (lf 1026922976333217820) (lf 3959775259) (lf 3959775259)) (node (lf 14832787611) (lf 1116994970223198266) (lf 14832787611) (lf 14832787611)) (node (lf 3227941) (lf 7969849198544423469064) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1138823) (lf 3391845) (lf 6051252713483388846100) (lf 1138823)) (node (lf 12013887651) (lf 1117015862219309152) (lf 12013887651) (lf 12013887651)) (node (lf 13758931139) (lf 864793387331960872) (lf 13758931139) (lf 13758931139)) (node (lf 131407143526567) (lf 136347898544234) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 80999653353768227677749252) (lf 123151744958471) (lf 6494001593950499291158) (lf 80999653353768227677749252)) (node (lf 26941055131661) (lf 7113965592) (lf 26941055131661) (lf 26941055131661)) (node (lf 1062962225558880396) (lf 7896125292435443646508) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129856716849) (lf 134702523826218) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14161191059) (lf 116557561364520) (lf 101166076264484) (lf 14161191059)) (node (lf 1080969475564880016) (lf 116553870016540) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 103367511432038939215151174) (lf 1035945568885194804) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3227907) (lf 7453178234893030866952) (lf 3227907) (lf 3227907))) (node (node (lf 18143888236565) (lf 9060728884) (lf 1071978769453793374) (lf 18143888236565)) (node (lf 532525) (lf 1026932871938015260) (lf 532525) (lf 532525)) (node (lf 14832804045) (lf 1008911878103760960) (lf 14832804045) (lf 14832804045)) (node (lf 3326257) (lf 6272559594774731063308) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1409392645) (lf 3408241) (lf 7969732111551181389844) (lf 1409392645)) (node (lf 125355869642884) (lf 1117024658312331376) (lf 125355869642884) (lf 125355869642884)) (node (lf 12027664488512300269574) (lf 1035944469373550632) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7584145449) (lf 1103464381473275916) (lf 7584145449) (lf 7584145449))) (node (node (lf 253963) (lf 94567328481308) (lf 8191210135125922136086) (lf 253963)) (node (lf 792728653582860428) (lf 918839882200645656) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966972619) (lf 8855464070661142249516) (lf 14966972619) (lf 14966972619)) (node (lf 2007251) (lf 134703462613062) (lf 2007251) (lf 2007251))) (node (node (lf 116558232961156) (lf 136348770959400) (lf 891813892429758502) (lf 116558232961156)) (node (lf 11437512784544503578646) (lf 1008900880973791260) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 135804116066455) (lf 131948912394292) (lf 135804116066455) (lf 135804116066455)) (node (lf 3244301) (lf 7305649318299359805448) (lf 3244301) (lf 3244301))) (node (node (lf 6375596059) (lf 1008908580441292858) (lf 6375596059) (lf 6375596059)) (node (lf 96111964126363120197550110) (lf 1026943867054456860) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14967038111) (lf 8412679184486756958292) (lf 14967038111) (lf 14967038111)) (node (lf 3195205) (lf 6272586616372495335436) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1105927) (lf 3219847) (lf 101165002522644) (lf 1105927)) (node (lf 1035927981061849222) (lf 136347495137304) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14564237449) (lf 125352782102568) (lf 14564237449) (lf 14564237449)) (node (lf 16175177957) (lf 1103473178103300116) (lf 16175177957) (lf 16175177957))) (node (node (lf 1695879) (lf 117656804573212) (lf 828752502127362080) (lf 1695879)) (node (lf 11879702699) (lf 1026937269984591896) (lf 11879702699) (lf 11879702699)) (node (lf 1745107) (lf 1008908577555300404) (lf 1745107) (lf 1745107)) (node (lf 8121147447) (lf 8190984947447971807240) (lf 8121147447) (lf 8121147447))) (node (node (lf 84023517546408279781031942) (lf 1080958476085461003) (lf 828759099868315690) (lf 84023517546408279781031942)) (node (lf 135801968320663) (lf 7113965596) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526426865689) (lf 963870384271835190) (lf 66526426865689) (lf 66526426865689)) (node (lf 3277079) (lf 7010528434717234380808) (lf 3277079) (lf 3277079))) (node (node (lf 18143888220177) (lf 105562176995392) (lf 18143888220177) (lf 18143888220177)) (node (lf 35738356162593) (lf 94561490010152) (lf 35738356162593) (lf 35738356162593)) (node (lf 123709958095008) (lf 8855446079352376918102) (lf 123709958095008) (lf 123709958095008)) (node (lf 3178833) (lf 828759097855049740) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 155659) (lf 3211615) (lf 7969669061156398088212) (lf 155659)) (node (lf 2885984291) (lf 1035945571368353878) (lf 2885984291) (lf 2885984291)) (node (lf 14161600707) (lf 131948911951912) (lf 14161600707) (lf 14161600707)) (node (lf 1099004218327990436) (lf 1080987064327864416) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 106507) (lf 3489857547) (lf 8191048005539336503318) (lf 106507)) (node (lf 90068884532267570048622602) (lf 1035922479140667416) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 44535388872717) (lf 1116987273641361452) (lf 44535388872717) (lf 44535388872717)) (node (lf 110621361574202983892762670) (lf 1103503965234642976) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 11879456905) (lf 94567328481320) (lf 7305658340891777351716) (lf 11879456905)) (node (lf 91882494649641645356941328) (lf 125352782102552) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 121510599237781) (lf 1117004865827602484) (lf 121510599237781) (lf 121510599237781)) (node (lf 136905573990584) (lf 828744803935240200) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 10330573011789929414664) (lf 126450682724363) (lf 909834889216999492) (lf 10330573011789929414664)) (node (lf 105015911211163) (lf 102263037575196) (lf 105015911211163) (lf 105015911211163)) (node (lf 14966939803) (lf 8265060184905422045248) (lf 14966939803) (lf 14966939803)) (node (lf 3227943) (lf 7453376393276635529224) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1204363) (lf 3178857) (lf 7010483405318030360596) (lf 1204363)) (node (lf 29140078370853) (lf 125352782102539) (lf 29140078370853) (lf 29140078370853)) (node (lf 14295867589) (lf 1026926274868150312) (lf 14295867589) (lf 14295867589)) (node (lf 131407143297191) (lf 1103464381204840456) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 81000834017453136196747268) (lf 126452897726488) (lf 747680006884605974) (lf 81000834017453136196747268)) (node (lf 26941055082509) (lf 837769590141796376) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695823) (lf 8855355984270085161004) (lf 1695823) (lf 1695823)) (node (lf 16175186156) (lf 1103500667773452336) (lf 16175186156) (lf 16175186156))) (node (node (lf 12013756563) (lf 123154362794024) (lf 999889283538616356) (lf 12013756563)) (node (lf 3691405347) (lf 126450682626076) (lf 3691405347) (lf 3691405347)) (node (lf 119311441748167) (lf 1026943867054456884) (lf 119311441748167) (lf 119311441748167)) (node (lf 3449251) (lf 6125039683181291503624) (lf 3449251) (lf 3449251))) (node (node (lf 1946378253) (lf 954863185621057590) (lf 8191327255104513048646) (lf 1946378253)) (node (lf 368669) (lf 1008922871206674460) (lf 368669) (lf 368669)) (node (lf 69825498701855) (lf 1035933475868033088) (lf 69825498701855) (lf 69825498701855)) (node (lf 3506485) (lf 7231790286609372577804) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4630683653) (lf 3359091) (lf 7010510426915794632724) (lf 4630683653)) (node (lf 56628540153895) (lf 94560953008152) (lf 56628540153895) (lf 56628540153895)) (node (lf 98531217821735768159698950) (lf 1008923970718318632) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8120999977) (lf 1103473177566429196) (lf 8120999977) (lf 8120999977))) (node (node (lf 647215) (lf 100064618266652) (lf 6125039693076896153626) (lf 647215)) (node (lf 1062946280693858444) (lf 1035933474257109016) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16040845519) (lf 9150666019036560490540) (lf 16040845519) (lf 16040845519)) (node (lf 2023603) (lf 5460866824533992112136) (lf 2023603) (lf 2023603))) (node (node (lf 14228299908) (lf 94567060111404) (lf 999900283486847014) (lf 14228299908)) (node (lf 101717107957911) (lf 1080958476085461020) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076770979996205891734) (lf 131949851967540) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3162383) (lf 8191093033839028895752) (lf 3162383) (lf 3162383))) (node (node (lf 10805829787) (lf 102263910383674) (lf 10805829787) (lf 10805829787)) (node (lf 106115691405487) (lf 123153758814236) (lf 106115691405487) (lf 106115691405487)) (node (lf 53332690018337) (lf 8486511196778003169364) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211591) (lf 7969687071156861091852) (lf 3211591) (lf 3211591)))) (node (node (node (lf 581639) (lf 3408255) (lf 855765298430066708) (lf 581639)) (node (lf 22542605918217) (lf 102258474024984) (lf 22542605918217) (lf 22542605918217)) (node (lf 118760544960648) (lf 126452293746728) (lf 118760544960648) (lf 118760544960648)) (node (lf 15906676909) (lf 1103489670777962516) (lf 15906676909) (lf 15906676909))) (node (node (lf 7600842271574581133446) (lf 125353386082332) (lf 747685504442744864) (lf 7600842271574581133446)) (node (lf 11745452199) (lf 1117009263874179096) (lf 11745452199) (lf 11745452199)) (node (lf 14430134467) (lf 1116994970222805044) (lf 14430134467) (lf 14430134467)) (node (lf 7986798679) (lf 6051198663690790535176) (lf 7986798679) (lf 7986798679))) (node (node (lf 819742003734659206) (lf 100064618266676) (lf 1071957877793341482) (lf 819742003734659206)) (node (lf 9076626847213796245654) (lf 837769590141796380) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564384981) (lf 1035927978309894198) (lf 14564384981) (lf 14564384981)) (node (lf 3522841) (lf 828759097586614280) (lf 3522841) (lf 3522841))) (node (node (lf 53328528744465) (lf 1035940073810214988) (lf 53328528744465) (lf 53328528744465)) (node (lf 106115691323553) (lf 918828887084204072) (lf 106115691323553) (lf 106115691323553)) (node (lf 7181475939) (lf 8855464093750886432854) (lf 7181475939) (lf 7181475939)) (node (lf 3293521) (lf 882806691430170636) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 548883) (lf 3318163) (lf 6272586620770541846548) (lf 548883)) (node (lf 6644097059) (lf 1117010364661170262) (lf 6644097059) (lf 6644097059)) (node (lf 1613893) (lf 864791188308672552) (lf 1613893) (lf 1613893)) (node (lf 7449927779) (lf 1117018059967381604) (lf 7449927779) (lf 7449927779))) (node (node (lf 1155211) (lf 102263909990424) (lf 7969714098252183502870) (lf 1155211)) (node (lf 102816082649251) (lf 102258474123288) (lf 102816082649251) (lf 102816082649251)) (node (lf 130305886871749) (lf 819749698637578284) (lf 130305886871749) (lf 130305886871749)) (node (lf 131957436235950) (lf 134702523777060) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1543675923) (lf 100064618266664) (lf 6494019616045590200356) (lf 1543675923)) (node (lf 106114751766673) (lf 126452293746712) (lf 106114751766673) (lf 106114751766673)) (node (lf 9003002017000365523092) (lf 1026937269984591924) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16376496348) (lf 675614716265152520) (lf 16376496348) (lf 16376496348))) (node (node (lf 10404098780955983101962) (lf 7113965579) (lf 999907981276201030) (lf 10404098780955983101962)) (node (lf 104466155389082) (lf 1008911876090232860) (lf 104466155389082) (lf 104466155389082)) (node (lf 122060556288154) (lf 9150539929242110165056) (lf 122060556288154) (lf 122060556288154)) (node (lf 3162411) (lf 8191264170624869285896) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597587) (lf 3441003) (lf 8191075026037589147668) (lf 1597587)) (node (lf 88255274378863047984037892) (lf 1117019160485757030) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14295801989) (lf 1116998268757737512) (lf 14295801989) (lf 14295801989)) (node (lf 1071983720075411622) (lf 1103478674856214536) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 774698310208405636) (lf 131948911722507) (lf 7969786155846221561878) (lf 774698310208405636)) (node (lf 130304007577771) (lf 963870381587218456) (lf 130304007577771) (lf 130304007577771)) (node (lf 7449747535) (lf 8855392013067104190508) (lf 7449747535) (lf 7449747535)) (node (lf 16175169712) (lf 16443179088) (lf 16175169712) (lf 16175169712))) (node (node (lf 46732801122323) (lf 125353654517800) (lf 7305676356389798494246) (lf 46732801122323)) (node (lf 12282388627) (lf 8456044572) (lf 12282388627) (lf 12282388627)) (node (lf 135804250415303) (lf 1117015860944044084) (lf 135804250415303) (lf 135804250415303)) (node (lf 3178761) (lf 720650712538939400) (lf 3178761) (lf 3178761))) (node (node (lf 10477894764999764770828) (lf 1035927979182309430) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 69823350956091) (lf 1080980466318344220) (lf 69823350956091) (lf 69823350956091)) (node (lf 105785658228184424395685918) (lf 8412670172889455689804) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3162431) (lf 7969660049559096819724) (lf 3162431) (lf 3162431)))) (node (node (node (lf 11074084997) (lf 3252619) (lf 828755799856988180) (lf 11074084997)) (node (lf 88859811084653856798556166) (lf 105557411463192) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14430101703) (lf 117656200593448) (lf 14430101703) (lf 14430101703)) (node (lf 1621361843396968488) (lf 1103489670241091596) (lf 1621361843396968488) (lf 1621361843396968488))) (node (node (lf 1302673) (lf 102263909990428) (lf 720660608143589402) (lf 1302673)) (node (lf 4228259887) (lf 963882476215304216) (lf 4228259887) (lf 4228259887)) (node (lf 12396644407632502292496) (lf 1026920777309929524) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1108019663920054450) (lf 6051162634893771505672) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 30238650343447) (lf 918828887084204043) (lf 7969885243834116915238) (lf 30238650343447)) (node (lf 135802102669479) (lf 102258474123292) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287348821) (lf 9150422830154240180278) (lf 53332287348821) (lf 53332287348821)) (node (lf 3293455) (lf 7010510420318724866056) (lf 3293455) (lf 3293455))) (node (node (lf 10671579287) (lf 102263910547514) (lf 10671579287) (lf 10671579287)) (node (lf 105015911309471) (lf 1117018059967332380) (lf 105015911309471) (lf 105015911309471)) (node (lf 1585320401457315872) (lf 1026937270387376212) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3342663) (lf 720652911562194956) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1630343) (lf 9059926027) (lf 7969876226739257507860) (lf 1630343)) (node (lf 2751782921) (lf 123151745089560) (lf 2751782921) (lf 2751782921)) (node (lf 12175202411205714526218) (lf 136347898544168) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 69826572574827) (lf 1103469879702585366) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 3288473613) (lf 126450682527755) (lf 891813892027105312) (lf 3288473613)) (node (lf 16040452263) (lf 1035945568885194776) (lf 16040452263) (lf 16040452263)) (node (lf 1744981) (lf 963875879145439284) (lf 1744981) (lf 1744981)) (node (lf 16712130743) (lf 828743704423596040) (lf 16712130743) (lf 16712130743))) (node (node (lf 7896026205551422750854) (lf 105557411659787) (lf 1071957878195994672) (lf 7896026205551422750854)) (node (lf 12886417590) (lf 1035927976698888220) (lf 12886417590) (lf 12886417590)) (node (lf 15101272277) (lf 9150449853951027707962) (lf 15101272277) (lf 15101272277)) (node (lf 3277083) (lf 7969786148149640167432) (lf 3277083) (lf 3277083))) (node (node (lf 87046201075363972919820304) (lf 1008922873824018516) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 106115624272032) (lf 1116987273641295912) (lf 106115624272032) (lf 106115624272032)) (node (lf 15369789635) (lf 9150621006130030886998) (lf 15369789635) (lf 15369789635)) (node (lf 3424597) (lf 1071957875780075532) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1138821) (lf 3440993) (lf 693635711844433940) (lf 1138821)) (node (lf 15235063971) (lf 1035951068926492768) (lf 15235063971) (lf 15235063971)) (node (lf 11953868503918561476612) (lf 1026920777309929512) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 61029808365639) (lf 9150666050922397696102) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1155085) (lf 112159514787864) (lf 6493992586751244533782) (lf 1155085)) (node (lf 837764100167843978) (lf 117653515960344) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 121509793800333) (lf 8412580083304722071596) (lf 121509793800333) (lf 121509793800333)) (node (lf 131407076245678) (lf 1103478676869480486) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 5570224147) (lf 105562176487464) (lf 7305703376888051138596) (lf 5570224147)) (node (lf 864788446912544912) (lf 3489988636) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232775720983) (lf 1117009263874179124) (lf 52232775720983) (lf 52232775720983)) (node (lf 1720444884563509310) (lf 6051225685288554807304) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10671579283) (lf 131950724382772) (lf 122058139484240) (lf 10671579283)) (node (lf 483381) (lf 1080969471201902620) (lf 483381) (lf 483381)) (node (lf 1810645) (lf 8412724209487914467392) (lf 1810645) (lf 1810645)) (node (lf 3178801) (lf 5682263784414951669772) (lf 3178801) (lf 3178801)))) (node (node (node (lf 872488965) (lf 3260783) (lf 828752501322055700) (lf 872488965)) (node (lf 125355869642914) (lf 131948912394251) (lf 125355869642914) (lf 125355869642914)) (node (lf 8412670172895966150788) (lf 112158642372648) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7584145509) (lf 1103490769484300296) (lf 7584145509) (lf 7584145509))) (node (node (lf 918828891447050372) (lf 9060024348) (lf 999900282413105174) (lf 918828891447050372)) (node (lf 97318390243469) (lf 864793387331960856) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989319) (lf 963864886713696300) (lf 6375989319) (lf 6375989319)) (node (lf 679987) (lf 134702925742142) (lf 679987) (lf 679987))) (node (node (lf 46732801187861) (lf 131948911853575) (lf 7969786164642314584102) (lf 46732801187861)) (node (lf 1387137825643986964) (lf 864785690750451740) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 118211661586583) (lf 125352782102580) (lf 118211661586583) (lf 118211661586583)) (node (lf 3293449) (lf 6272631650169745866760) (lf 3293449) (lf 3293449))) (node (node (lf 4228128799) (lf 1116992772475125814) (lf 4228128799) (lf 4228128799)) (node (lf 69823350956063) (lf 1035945568885194780) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101321375) (lf 1026932873683042380) (lf 15101321375) (lf 15101321375)) (node (lf 3309887) (lf 6124994649384040972300) (lf 3309887) (lf 3309887)))) (node (node (node (lf 13221601413) (lf 3449251) (lf 7969786154746709934100) (lf 13221601413)) (node (lf 127005875298467) (lf 125351036682264) (lf 127005875298467) (lf 127005875298467)) (node (lf 8486466157489704943750) (lf 123153758814248) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1630363545429098570) (lf 1103503963892465676) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1433739) (lf 112159514787868) (lf 101165405175834) (lf 1433739)) (node (lf 7449468971) (lf 1117004865827602456) (lf 7449468971) (lf 7449468971)) (node (lf 1728595) (lf 100064014286900) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 7010393326728413020168) (lf 2023543) (lf 2023543))) (node (node (lf 84022336846697872777953286) (lf 1026915279751708683) (lf 8781559997477323096102) (lf 84022336846697872777953286)) (node (lf 100617327796375) (lf 117653515960348) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287348761) (lf 9150503894947532996662) (lf 53332287348761) (lf 53332287348761)) (node (lf 3326229) (lf 7969741112153366380552) (lf 3326229) (lf 3326229))) (node (node (lf 14966579351) (lf 1026926277485690944) (lf 14966579351) (lf 14966579351)) (node (lf 864796144299262110) (lf 136347495776284) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 123710025179297) (lf 9150621005030519259220) (lf 123710025179297) (lf 123710025179297)) (node (lf 3293515) (lf 6494001588452941152268) (lf 3293515) (lf 3293515)))) (node (node (node (lf 79790579942186610048679940) (lf 1879244811) (lf 909808493958610964) (lf 79790579942186610048679940)) (node (lf 3288670217) (lf 136347495235608) (lf 3288670217) (lf 3288670217)) (node (lf 13893214411) (lf 918828887084269612) (lf 13893214411) (lf 13893214411)) (node (lf 69826572574799) (lf 134702523695130) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 5435957257) (lf 131950455947292) (lf 7969876233336327274528) (lf 5435957257)) (node (lf 35737416605737) (lf 1026943867054456856) (lf 35737416605737) (lf 35737416605737)) (node (lf 1531272257522516036) (lf 105560230330420) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1117028512710705334) (lf 666607517010395144) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 18143619768329) (lf 116553870114827) (lf 999895880608383024) (lf 18143619768329)) (node (lf 136352328261814) (lf 864793387331960860) (lf 136352328261814) (lf 136352328261814)) (node (lf 1117015867454570708) (lf 9150611983537613340730) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3211553) (lf 972878683709308936) (lf 3211553) (lf 3211553))) (node (node (lf 105563922088080) (lf 1035944471588290644) (lf 105563922088080) (lf 105563922088080)) (node (lf 4765294659) (lf 105557411659816) (lf 4765294659) (lf 4765294659)) (node (lf 1035953273856082082) (lf 8486529217773582450784) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3359063) (lf 6051207677487115059220) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 286725) (lf 3227993) (lf 7010438369321756573716) (lf 286725)) (node (lf 123158188531856) (lf 1008923970718318599) (lf 123158188531856) (lf 123158188531856)) (node (lf 14161584323) (lf 125351036878888) (lf 14161584323) (lf 14161584323)) (node (lf 130307497435301) (lf 1035951068054077536) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 9731907717) (lf 94560952975371) (lf 8191327227616722354196) (lf 9731907717)) (node (lf 58827831861283) (lf 963864884028997656) (lf 58827831861283) (lf 58827831861283)) (node (lf 44535388921925) (lf 1035922479140732972) (lf 44535388921925) (lf 44535388921925)) (node (lf 110620845065368920025317422) (lf 1103489671583268896) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10805715085) (lf 9060728860) (lf 8191327234213792120864) (lf 10805715085)) (node (lf 91882494582086001678942224) (lf 1035953265466703896) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 119311307530437) (lf 963882476215304244) (lf 119311307530437) (lf 119311307530437)) (node (lf 136905708437688) (lf 6124994647185017716744) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 48929945329673) (lf 125353386082356) (lf 972881985465417790) (lf 48929945329673)) (node (lf 34638576050203) (lf 102261695397916) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832722075) (lf 9150666026733141884986) (lf 14832722075) (lf 14832722075)) (node (lf 3309861) (lf 8191210127429340741640) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1204359) (lf 3424613) (lf 6125039689778361270292) (lf 1204359)) (node (lf 15235113123) (lf 1080989262411497483) (lf 15235113123) (lf 15235113123)) (node (lf 14295802051) (lf 1116994970222805032) (lf 14295802051) (lf 14295802051)) (node (lf 127008828350631) (lf 1117024657439916144) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 81000833945388945089052676) (lf 123154362794008) (lf 828753600967917590) (lf 81000833945388945089052676)) (node (lf 3020251173) (lf 131948911951896) (lf 3020251173) (lf 3020251173)) (node (lf 1062970472097464460) (lf 8265060173910305767468) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7583965233) (lf 134702523875376) (lf 7583965233) (lf 7583965233))) (node (node (lf 10403111059) (lf 117656804573224) (lf 7969849213937586257956) (lf 10403111059)) (node (lf 1080969475564863632) (lf 117653515862044) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 103367511432038939215151126) (lf 117654858416180) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3252619) (lf 693629114774667272) (lf 3252619) (lf 3252619))) (node (node (lf 18143888236557) (lf 9329164340) (lf 972881979022901310) (lf 18143888236557)) (node (lf 532509) (lf 1080976068271767580) (lf 532509) (lf 532509)) (node (lf 1826911) (lf 8486529200181396406336) (lf 1826911) (lf 1826911)) (node (lf 3277107) (lf 6493920523659648335884) (lf 3277107) (lf 3277107)))) (node (node (node (lf 2483134469) (lf 3457393) (lf 6272640663966070390804) (lf 2483134469)) (node (lf 56627600613411) (lf 136348502573176) (lf 56627600613411) (lf 56627600613411)) (node (lf 12027736546106338197510) (lf 1080980466318344232) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8121016361) (lf 1103466580496564236) (lf 8121016361) (lf 8121016361))) (node (node (lf 385035) (lf 9060122652) (lf 8191246163922941165590) (lf 385035)) (node (lf 1062946280693907620) (lf 954868679756480536) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16040714443) (lf 9150611975841031946284) (lf 16040714443) (lf 16040714443)) (node (lf 2007219) (lf 134703731048522) (lf 2007219) (lf 2007219))) (node (node (lf 14228299922) (lf 9060728872) (lf 909828290939273254) (lf 14228299922)) (node (lf 11437512780695877238806) (lf 1026915279751708700) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9076798002144061571270) (lf 136347495776308) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3260685) (lf 7453223270889304653832) (lf 3260685) (lf 3260685))) (node (node (lf 4228112407) (lf 1026922978950807610) (lf 4228112407) (lf 4228112407)) (node (lf 96114251527134608588390430) (lf 1035951066443415580) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1008928926440472734) (lf 8855401042256591503444) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3227973) (lf 7010456379322219577356) (lf 3227973) (lf 3227973)))) (node (node (node (lf 73735) (lf 3416479) (lf 972878684514615316) (lf 73735)) (node (lf 1035927981531652230) (lf 8455946264) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14497136836) (lf 126450951569448) (lf 14497136836) (lf 14497136836)) (node (lf 16175177933) (lf 1103478675661520916) (lf 16175177933) (lf 16175177933))) (node (node (lf 1433759) (lf 117653515763723) (lf 7969732118148251156512) (lf 1433759)) (node (lf 11879702695) (lf 1035944469373550616) (lf 11879702695) (lf 11879702695)) (node (lf 14295916739) (lf 1026922976333217844) (lf 14295916739) (lf 14295916739)) (node (lf 8523800679) (lf 5534689829625983565832) (lf 8523800679) (lf 8523800679))) (node (node (lf 100615985488019) (lf 1116987273641295883) (lf 7969786166841337839658) (lf 100615985488019)) (node (lf 7010591510958326464662) (lf 131948911951900) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526963769369) (lf 8486511180285328752694) (lf 66526963769369) (lf 66526963769369)) (node (lf 3293463) (lf 7305676339897124077576) (lf 3293463) (lf 3293463))) (node (node (lf 35736342732825) (lf 105561572507659) (lf 35736342732825) (lf 35736342732825)) (node (lf 4362477601) (lf 819749693805658152) (lf 4362477601) (lf 4362477601)) (node (lf 123709958062240) (lf 9150593984532266614870) (lf 123709958062240) (lf 123709958062240)) (node (lf 3211601) (lf 792710505600253964) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 286731) (lf 3244383) (lf 8191029990041315360788) (lf 286731)) (node (lf 3422855203) (lf 1080981565829988363) (lf 3422855203) (lf 3422855203)) (node (lf 15235342531) (lf 136347495333928) (lf 15235342531) (lf 15235342531)) (node (lf 9003074083391570215076) (lf 8855473108646722584676) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 221195) (lf 9328558104) (lf 6125039690877872898070) (lf 221195)) (node (lf 90068884532267569981440010) (lf 1080958476085461016) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1495239061920104516) (lf 94566456131628) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 132507192058063) (lf 1103512761327796256) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 11879587985) (lf 9060122664) (lf 747687703466000420) (lf 11879587985)) (node (lf 106114751783085) (lf 126450951569432) (lf 106114751783085) (lf 106114751783085)) (node (lf 119311307415701) (lf 112158642372660) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007277) (lf 7010438362724686807048) (lf 2007277) (lf 2007277))) (node (node (lf 10330573015638421438472) (lf 126453166161972) (lf 107764488208452) (lf 10330573015638421438472)) (node (lf 102816351084699) (lf 918839882200645660) (lf 102816351084699) (lf 102816351084699)) (node (lf 14161633435) (lf 918839885556187200) (lf 14161633435) (lf 14161633435)) (node (lf 3260711) (lf 8191246156226359771144) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1335435) (lf 3309929) (lf 7305631310497920057364) (lf 1335435)) (node (lf 55528357437477) (lf 125353654730852) (lf 55528357437477) (lf 55528357437477)) (node (lf 15369609413) (lf 1035933474257109032) (lf 15369609413) (lf 15369609413)) (node (lf 135805189808295) (lf 1103469878763061256) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 95117487743109) (lf 126453166161944) (lf 7969741119849947774998) (lf 95117487743109)) (node (lf 3020201997) (lf 864791188308672536) (lf 3020201997) (lf 3020201997)) (node (lf 5436465227) (lf 9150503889449974857772) (lf 5436465227) (lf 5436465227)) (node (lf 132507124990128) (lf 134702926594110) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 14161240211) (lf 123151745089547) (lf 8191327236412815376420) (lf 14161240211)) (node (lf 92484965266054652776169490) (lf 7113867292) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 119311441748119) (lf 1035951066443415604) (lf 119311441748119) (lf 119311441748119)) (node (lf 3482023) (lf 6493974564656153624584) (lf 3482023) (lf 3482023))) (node (node (lf 18143888187405) (lf 963870384875814966) (lf 8781650087062056714310) (lf 18143888187405)) (node (lf 1564735) (lf 1026937269984591900) (lf 1564735) (lf 1564735)) (node (lf 69825364418639) (lf 105561572851776) (lf 69825364418639) (lf 69825364418639)) (node (lf 3522869) (lf 7305577262904345001996) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4630814725) (lf 3391859) (lf 747678907372978196) (lf 4630814725)) (node (lf 56628540137507) (lf 3489890328) (lf 56628540137507) (lf 56628540137507)) (node (lf 13893165251) (lf 1026938369496236072) (lf 13893165251) (lf 13893165251)) (node (lf 8121098281) (lf 1103478675124649996) (lf 8121098281) (lf 8121098281))) (node (node (lf 81605370723245044590002182) (lf 100059182235659) (lf 6272613645666841002010) (lf 81605370723245044590002182)) (node (lf 1433647) (lf 1080969471201902616) (lf 1433647) (lf 1433647)) (node (lf 1071978770998051014) (lf 1116987274044571692) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1859795) (lf 5534653800828964536328) (lf 1859795) (lf 1859795))) (node (node (lf 1237015) (lf 94561490010123) (lf 1071957877524906022) (lf 1237015)) (node (lf 105015777091751) (lf 1116987273641295900) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798002144061472918) (lf 136347898544180) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3211535) (lf 6272640657369000624136) (lf 3211535) (lf 3211535))) (node (node (lf 10805829783) (lf 1116994971229945914) (lf 10805829783) (lf 10805829783)) (node (lf 106115691405471) (lf 1035953265466703900) (lf 106115691405471) (lf 106115691405471)) (node (lf 53332689952801) (lf 8855446078252865290324) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227975) (lf 6272613637970259607564) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1122439) (lf 3441023) (lf 7969849205141493235732) (lf 1122439)) (node (lf 2751782949) (lf 105557411561496) (lf 2751782949) (lf 2751782949)) (node (lf 14497136776) (lf 131948912394280) (lf 14497136776) (lf 14497136776)) (node (lf 15906480301) (lf 134700107169812) (lf 15906480301) (lf 15906480301))) (node (node (lf 1187857) (lf 125351036682251) (lf 8191102054232423186464) (lf 1187857)) (node (lf 12819226795) (lf 116556688949272) (lf 12819226795) (lf 12819226795)) (node (lf 14430134419) (lf 102263037575220) (lf 14430134419) (lf 14430134419)) (node (lf 7986667575) (lf 6124985639985762959368) (lf 7986667575) (lf 7986667575))) (node (node (lf 963857191810515078) (lf 102258474123275) (lf 8781541985277836836906) (lf 963857191810515078)) (node (lf 9076653869361651826838) (lf 864791188308672540) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101272279) (lf 1116992771602710582) (lf 15101272279) (lf 15101272279)) (node (lf 3162395) (lf 7010555456314998652936) (lf 3162395) (lf 3162395))) (node (node (lf 53330676293657) (lf 1080976068271767563) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115288670369) (lf 1008900880973791272) (lf 106115288670369) (lf 106115288670369)) (node (lf 6778806307) (lf 9150611998930776129622) (lf 6778806307) (lf 6778806307)) (node (lf 3342673) (lf 909828289194442764) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 548899) (lf 3342687) (lf 7010456383720266088468) (lf 548899)) (node (lf 11208532131) (lf 117656804900950) (lf 11208532131) (lf 11208532131)) (node (lf 55531042021443) (lf 918834384642424872) (lf 55531042021443) (lf 55531042021443)) (node (lf 7449927751) (lf 9150666049822886068324) (lf 7449927751) (lf 7449927751))) (node (node (lf 1269899) (lf 105557411430407) (lf 8191075027137100775446) (lf 1269899)) (node (lf 6862972516324592599178) (lf 105557411659800) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 112713566560397) (lf 8264979109117012951084) (lf 112713566560397) (lf 112713566560397)) (node (lf 1080995317645164718) (lf 1103490771363348516) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1812111379) (lf 100059182333963) (lf 7969759141945038684196) (lf 1812111379)) (node (lf 132504104607917) (lf 1117024657037197336) (lf 132504104607917) (lf 132504104607917)) (node (lf 9003002018649834291348) (lf 1035944469373550644) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 69826438225983) (lf 7969669054559328321544) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10404224882845128286218) (lf 9329000500) (lf 1071965575314260038) (lf 10404224882845128286218)) (node (lf 102816283967642) (lf 1026926274868150300) (lf 102816283967642) (lf 102816283967642)) (node (lf 120960373571738) (lf 954868682575216704) (lf 120960373571738) (lf 120960373571738)) (node (lf 3195179) (lf 972852292208951304) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1597603) (lf 3457387) (lf 8781370836397368541204) (lf 1597603)) (node (lf 125905692565667) (lf 1117019160754192486) (lf 125905692565667) (lf 125905692565667)) (node (lf 15369543813) (lf 105561572507688) (lf 15369543813) (lf 15369543813)) (node (lf 1108012517094375590) (lf 134702523547656) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 918813498284261508) (lf 136348502523928) (lf 891813891356016662) (lf 918813498284261508)) (node (lf 95119232770189) (lf 1008906378532012056) (lf 95119232770189) (lf 95119232770189)) (node (lf 5302214727) (lf 8486466138791496826924) (lf 5302214727) (lf 5302214727)) (node (lf 974931) (lf 134704671424600) (lf 974931) (lf 974931))) (node (node (lf 29139004497941) (lf 126452897726504) (lf 8781415882289246978086) (lf 29139004497941)) (node (lf 12550824099) (lf 94561490010140) (lf 12550824099) (lf 12550824099)) (node (lf 119311441649815) (lf 125351439925300) (lf 119311441649815) (lf 119311441649815)) (node (lf 3211529) (lf 7969714090555602108424) (lf 3211529) (lf 3211529))) (node (node (lf 1302559) (lf 100064887128118) (lf 1302559) (lf 1302559)) (node (lf 35738356211759) (lf 1117009263874179100) (lf 35738356211759) (lf 35738356211759)) (node (lf 12913288357382309134366) (lf 8855401037858544992332) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3211583) (lf 8191020978444014092300) (lf 3211583) (lf 3211583)))) (node (node (node (lf 13221568645) (lf 3375481) (lf 765693305882492948) (lf 13221568645)) (node (lf 88859811120682653817520134) (lf 116553869918232) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15503843527) (lf 1026943867054456872) (lf 15503843527) (lf 15503843527)) (node (lf 1621361844068073512) (lf 1103490769752735756) (lf 1621361844068073512) (lf 1621361844068073512))) (node (node (lf 1433745) (lf 105562176487452) (lf 7969714100451206758426) (lf 1433745)) (node (lf 7449485359) (lf 1026932871938015256) (lf 7449485359) (lf 7449485359)) (node (lf 12396716465226540220432) (lf 1035927976698888244) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2040053) (lf 6124949611188743929864) (lf 2040053) (lf 2040053))) (node (node (lf 47830836387863) (lf 954857684640038923) (lf 8191246172719034187814) (lf 47830836387863)) (node (lf 135802102669463) (lf 105557411659804) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526426882133) (lf 8412580088802280210486) (lf 66526426882133) (lf 66526426882133)) (node (lf 3326223) (lf 7305658325498614562824) (lf 3326223) (lf 3326223))) (node (node (lf 12819095707) (lf 963875882433953856) (lf 12819095707) (lf 12819095707)) (node (lf 7084410014100092207262) (lf 125352782102556) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1585320401054597152) (lf 8855464092651374805076) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3162443) (lf 7969714092754625363980) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1122313) (lf 9060122635) (lf 891794095449096212) (lf 1122313)) (node (lf 26940786647049) (lf 125351036780568) (lf 26940786647049) (lf 26940786647049)) (node (lf 99740291179273090748661770) (lf 819749693805723692) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129856929871) (lf 1103472078725873686) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 5435957261) (lf 126453166161948) (lf 101165807829024) (lf 5435957261)) (node (lf 16040583343) (lf 1080981565829988376) (lf 16040583343) (lf 16040583343)) (node (lf 48933972369429) (lf 1008911876090232884) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577781975) (lf 7010429355525432049672) (lf 16577781975) (lf 16577781975))) (node (node (lf 18143619768341) (lf 105562444922932) (lf 8191246178216592326704) (lf 18143619768341)) (node (lf 136352328261814) (lf 1080963973643681820) (lf 136352328261814) (lf 136352328261814)) (node (lf 136904298930389) (lf 864793391492759610) (lf 136904298930389) (lf 136904298930389)) (node (lf 3293467) (lf 8191147077034557440008) (lf 3293467) (lf 3293467))) (node (node (lf 87046201075363972919787536) (lf 1008922871206674443) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 106115624206496) (lf 94566456066088) (lf 106115624206496) (lf 106115624206496)) (node (lf 15369789603) (lf 1035945570495938646) (lf 15369789603) (lf 15369789603)) (node (lf 3473749) (lf 999876089399083020) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1204357) (lf 3490145) (lf 7969687075554907602964) (lf 1204357)) (node (lf 11476983971) (lf 1117015860944044039) (lf 11476983971) (lf 11476983971)) (node (lf 11953940561512599404548) (lf 1035927976698888232) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 56631493189671) (lf 1080990362862747750) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 42333143965709) (lf 116557292929048) (lf 828752501456273430) (lf 42333143965709)) (node (lf 837765199679471754) (lf 123151745187864) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 130305886822541) (lf 9150449846254446313516) (lf 130305886822541) (lf 130305886822541)) (node (lf 1974385) (lf 134702523793446) (lf 1974385) (lf 1974385))) (node (node (lf 10134659219) (lf 105562444922920) (lf 7453277329477995986980) (lf 10134659219)) (node (lf 1080969475564880044) (lf 100059182333980) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 48934106488855) (lf 116556688949300) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162371) (lf 6272586614173472079880) (lf 3162371) (lf 3162371))) (node (node (lf 12550660251) (lf 136348502523956) (lf 130854232637520) (lf 12550660251)) (node (lf 483373) (lf 1116998268757737500) (lf 483373) (lf 483373)) (node (lf 1810637) (lf 8486511185782886891584) (lf 1810637) (lf 1810637)) (node (lf 3211569) (lf 5903624713299868942348) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1409359877) (lf 3285391) (lf 7305649324896429572116) (lf 1409359877)) (node (lf 1026915284114751620) (lf 136348770959466) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1630279) (lf 963886874261880872) (lf 1630279) (lf 1630279)) (node (lf 8121016421) (lf 134699301863432) (lf 8121016421) (lf 8121016421))) (node (node (lf 253969) (lf 9328459804) (lf 1071957876451164182) (lf 253969)) (node (lf 130304007577765) (lf 954865381221548056) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449731143) (lf 8412724198492798189612) (lf 7449731143) (lf 7449731143)) (node (lf 1666396739890462770) (lf 1103503967247908926) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 83417800140907063963435012) (lf 131948911853579) (lf 8191147093527231856678) (lf 83417800140907063963435012)) (node (lf 1499191) (lf 918828887084204060) (lf 1499191) (lf 1499191)) (node (lf 135804653068487) (lf 126450951569460) (lf 135804653068487) (lf 135804653068487)) (node (lf 3326217) (lf 6493992579054663139336) (lf 3326217) (lf 3326217))) (node (node (lf 6375612447) (lf 100064618856502) (lf 6375612447) (lf 6375612447)) (node (lf 34638576148527) (lf 1080981565829988380) (lf 34638576148527) (lf 34638576148527)) (node (lf 123710025162959) (lf 9150666036628746534988) (lf 123710025162959) (lf 123710025162959)) (node (lf 3350935) (lf 6272568601973985820684) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074183301) (lf 3473785) (lf 855785094202769428) (lf 11074183301)) (node (lf 127005875364007) (lf 126450682527768) (lf 127005875364007) (lf 127005875364007)) (node (lf 14564253893) (lf 1035953265466703912) (lf 14564253893) (lf 14564253893)) (node (lf 1630363545429098538) (lf 1103464382010146836) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1695883) (lf 116557292929052) (lf 972878684917268506) (lf 1695883)) (node (lf 4228243495) (lf 112158642372632) (lf 4228243495) (lf 4228243495)) (node (lf 5839167571) (lf 864793387331960884) (lf 5839167571) (lf 5839167571)) (node (lf 8523817079) (lf 7305541231908302716936) (lf 8523817079) (lf 8523817079))) (node (node (lf 84023517438318590189256710) (lf 1026915282369413164) (lf 972868784883367974) (lf 84023517438318590189256710)) (node (lf 105015642742935) (lf 123151745187868) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426882073) (lf 918834387998048310) (lf 66526426882073) (lf 66526426882073)) (node (lf 3162391) (lf 8191102041038283653128) (lf 3162391) (lf 3162391))) (node (node (lf 14966841503) (lf 1035933476740448320) (lf 14966841503) (lf 14966841503)) (node (lf 864796144030826654) (lf 1117024657037197340) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123709890961569) (lf 9150666041026793046100) (lf 123709890961569) (lf 123709890961569)) (node (lf 3342667) (lf 828753600296828940) (lf 3342667) (lf 3342667)))) (node (node (node (lf 9739988966106397196292) (lf 9328361496) (lf 7969903248337021779988) (lf 9739988966106397196292)) (node (lf 1400875) (lf 8456044568) (lf 1400875) (lf 1400875)) (node (lf 13758980291) (lf 954857684640104492) (lf 13758980291) (lf 13758980291)) (node (lf 69826572574767) (lf 1103472079396962336) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 3288604689) (lf 131950724382748) (lf 8191246169420499304480) (lf 3288604689)) (node (lf 62125695672361) (lf 1035951066443415576) (lf 62125695672361) (lf 62125695672361)) (node (lf 1531272257522515988) (lf 1080969471201902644) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2039929) (lf 7969660047360073564168) (lf 2039929) (lf 2039929))) (node (node (lf 48930482233367) (lf 116557561364532) (lf 8191327243009885143088) (lf 48930482233367)) (node (lf 16644571321) (lf 954865381221548060) (lf 16644571321) (lf 16644571321)) (node (lf 14967087307) (lf 1026922978078392378) (lf 14967087307) (lf 14967087307)) (node (lf 3244321) (lf 999900281473581064) (lf 3244321) (lf 3244321))) (node (node (lf 123156108132496) (lf 1080980466318344203) (lf 123156108132496) (lf 123156108132496)) (node (lf 5033730115) (lf 112155286732840) (lf 5033730115) (lf 5033730115)) (node (lf 1876069) (lf 8855464099248444571744) (lf 1876069) (lf 1876069)) (node (lf 3424599) (lf 6124994653782087483412) (lf 3424599) (lf 3424599)))))))
set_option maxRecDepth 524288 in
private def p41895 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4cba99ac5c909a94cce2e484d8a6630d04932532f82324cb61a092a8a65703641925329807a02a2993c271061647c49275325895e019c2008446a647019c2235321819e1d3443187e509ad4c7e08486b4a63b18dc34e407f80ce002403f47578eae033a98dc71707914c66033817d02bd4c5e32d847aa62b0cfc13053138b9e4722988c7390fd11c9e0338726a61f1cac225530d8e9a033a985c0cf0e9a218c39a8080a613091412a484f90ce213c35f4c13876a304a983c7e509a94c1607c930380ce0212980c05f02854bfe033826d008201f297ec38707894bee39c87a0a5f3492404252f782fa03e413882d324c94bd6033807ea5e7019c021807ea5e30f9418552ef8b9e1362976c1b701aa039c38b868b078e1a7c1f18324a4cb019c94988150f22094c009800724c94a4e033873d0ece4a4a945d28b04b11eee41f87baa4db033c93681f6a4e3006406792710e451e6e40a879aa5d70bac34e52e980e20774299816ea5cb070c04792e48f8f21543e352e784320b223eac7bf0fa94b961e281930f7a4b8e40a8776a50f4a1c06752e180b60adc96fc21904751d3e3a780cea4e70e1c067927303254b761f7837ea393033c26c91c90e994b6e17586aca5b30fa41b8527d842e49f296bc6ff06f54b5608f807103b605b2969c06701e2029403f92d18e721d12144c3870511211e0398846a59f024414452cd99d20e6c67e52cba51e1dfa964c06f00a60f6a8fdc06f00a647ea963c31704754b163f787bf0e951d263cd88150e914b0e08482bd06392e1e1ce8b86a547025408482bd25451ca639487ee94c329845528d1915d304e45b24a6194c204dc09d8bb294c32ba409e8a60a5830b9c13052bf81aa038494847318e621fe2423c2e7108d482690485d4a57b4a3c3cc52bb8baa4824380485b90ba216a3aac755019d2006400882110e51fce43387f2a5731ba42d4871ca56f075c1f05283820e4a0a434c86b10d248da3c4c1050f114ad610b823a96770e7459d524781aa036c9234c9987423262959c6b50d31494603881db24a11e564318794a5630844310825aa55f21543c652ad8efe1ce642a8738a55705f40f852a980d2033c9468164a54f1e5c3cf83068e8721943a152a5a4960c1a92ec6bf24ba208a951c05b01694a864328796a5174a2c3c6529980d64a62943c74d10c61d023c4c09500a202d2395c7d50e53033c39587568e431e243c887210e521cd43e992868f9f1d440674727819e1d343a887210e4e1cd43e79287a50e020294fc0cf088e1d4494ec8550f9d4a6e3c888150fa54a661088254a52f1004291844ca52b122456d529380fa00140ae479f90ca1e7a948c05301114a2694480cea51f21543b1528d8ec64a2e42a8750a5131d4c8f5815c8f471ca43d152878012111a942c681190d4a0e04a92468ebf218c3af528180d2010407c817d24ff01f4924c0cf24921cd293ec2f300e60d3c1304775907e1dd293dc7cb0ef549869308788a4f307040ae527790c61e223b8c8650ee11f2e43187caa4eb033c939c77124e321943a7526f8ef607ca936d2490ef549ae06a831ca4d304140445267823e05b23b2c765107e1e3a932c15d00fa498e3af926190c61cd292fc77d0eb321943ac525d90d6213292dc0ff249949663948790a4af197492ac86d1067219c4195253820207c2928c35102d909163c880cf0e521d5211ec23d00420912927c21104a54936182924b819e1e74924c8630e99491e02c80b4a48b01cc1798847842e0982397c72f108d490e011803704750f6e085808887b30f6c07383d8a4831b6c21685a50a2148fe11082230da948f612690ae8e0b1b5c2bc8704a47713fc3fc87010e631cc443047338e6621a291cc1e90ba948de36f871c8f53219c3d447338e66215c380523581d6171a919c6f50dae0dcc3845231a44e1752917c6df0e0148b610e8038a457175426f881d0fea13fa914c6eb0e391ec643587b0a44f1fcc433881aa44b0eac5a352238b3e1c521a2c1590689488637986d70ae61c12428c8510d7d1fd642e87f48ed71cc43b5521f821e0c723d9c6d70e091cb639687b306894876292921b8fe21ff643587fca4330e4c1ca83370531485e18d831301d9485601980350bf9484e11382f105314846377855d02b2149a907c2ef052d48361768298a417174c904c85b10ba2072903c6d90c121c4c288520589be13f2901c393072e480604c821905de0a628ffc5410a7204c28fec06f23f7043404451f98246050a8fbc11f028547d60a18033048147ce18391f18f12218c3ce47b590c61ed28f7c0d901d207fa8f6c7d123d720fc3b251e981be039401c421d8436087436a51e780ea1c1437886f308b9479608591e3839e07f28f0c6ad0d6a0bac8efc4cd01d941ee843900f0a3e41ea385c6f10e15477608591db839e07fa8ecc10b23af01bc044480b90c6202a8eac11f0289081e2d184aa8403081c06a82008e1b15ec38651d38cde1c528e8c6d70e19473e1f78324a39b13548e5c7cb2393218c3f2454f85d61a6a2a4c54f0d9615228e3c6e50ace1c028e2c2f1053520964338824a38719bc2d18714a38318b48d951bf8e3646f642b91bb90d621a28dcc6e30abe1c028dbc6cf0d9618dc31882f504c1371e6e38dcf0aae37926e3c55b0ac2371a8dac6e50e01139e27384e9007146ce10f82ed04d1) (q (ReplayFast.packedGroup 6 0x177c38a53fb8a3a05929fcc04101014fde01a8123024a11749fac6230c521b522fec5fd0da94fce087928300b20b0405b814d27e3169436d8714a7df0d341ab840d881e103436a53ed8faa1112939c09105b649ca9f5c5a309414fa69308254a7cf0ba408783ed06394f9610592ff27c7498412953e1875204fa9efc4c908b94f762598820a7b701c40ed80eca7b300f424692f527af4b4405353d58e7e1fbc26c53d383ba05b29e8c48d09ad4f3e00f91d6a4df1d7c93753cd83b60ba41f4835107ad4f2e175831ca6d301c49b453c985ba1f3a9e3c6670e294f161988396a7870c749e0c3250cd20b2a1e7c3cf01d9477e0ef91dea77f15b42719240a77b174426a53bb87fa11129dcc51902dd4ede3a1877ca76b09549d9c017088d4e76266939ca7630b4c30c86a30d0d477e17b91dea75f4ab40f953ab8eb61d0c9d553ad891a029a9d5c13f075202929d4c5d103e54e9e3b2825aa74b20843ab87350faa02049d1c00908894e8636b8714a597173428e81f32596057a8f9c2d30c321a8c8f98254a73f148c0b2539d85ee1a6a9cdc4fb02814e66201845ca72f1464309845c85870b0c38a4243843a090a9cad261268d4e4e39c8080a72301548eb538f867e0dd29bec61b26e30ff4223536f87d60dd29acc2f726af132c07652a785a24a9c145534f85ee0f7a9a4c75f24f14cf61c083e307ad102620484070da94cbe0e28820a65301f49319278a64f014c8eb5323903e174a1b7c36f02dd4c660be9278a62f01649be436f8df60da21b3c3670d9a0dba94dd29b088d1d460398750a5db1304976408580ce0212986c08d26b14c260359308a51701ac94552f782064d5a978c4b7269d4bbe16993268e4301b4390528183764a02969c06b26e10a260488288a56303f426a529789664bba948c2d525e147d60499316a3cf024c9a4486b89824cf2433c2df265d219603692b090c712e494b485d811a4b4a42ac6d723cd214e02f91f490a306ec9b7484d83764c62424c1bb25ed210e258932290830234994470d8dae1c32040c067010101f6033807c8107019c0414193811e064a129c06b04a502a604680a8815b0234056428b81220a2a0cac08f032906660478198889301b4224444780da111a052c08d014911de0498476888b01b4222444d80da1132225c06d0895065e047819684af01ac12b425b80d6096a12ac06b04a90966035825882cb01a40b2415f80d2057a0b0c06902c1058e034816282bb01a40ae4475812611d223cc09308f1029e04680a681570234055483f89a2123a147c091051d11ee049847a851b0244146483b80e24a4241bc85d10a11ffe42e87fe904f217441347e190ce1f8200cc8550031201e42a88068f0b21543c2475b90aa1d6a410c86326191c7e431871e8faf218c41d47c190c61f5a3d7c7c10f5d1db63e0876c903f208440f47f990421fe23f1c8210fc520c6424883690532124414472590d61c923dfc7bf108520be3df8830902f1efc40b48098f7e20223f7c7bf0fdd1f263df87c8902b20544204811902a20ba3c3c8150f0d0cbe41f832e8f8b20fc4084781907e1e02391c8650e451e9e43287c48d7f214c35f4725909a1afa197c7a7065d006639280188e471c8c00c471f8e3e00629c6c38703860b6c1e2534780d64d1a93cc11900d249e29c0c1b927014b0603992c0a7171bc438252138132484a906c0992419483e04c920e8e171b5c38540bd812a02f205cc0950171182e36c860aa38301cc8e0426180e60982241c09b090509a6039826884cb01cc132426380e6098a133c07304cd0a7e04c829e852f026414b429981320a6214dc09905350a7604c829c8a271b6c289416d80e205b20b9c07102e505d60388174816f025405b40b5812a02d205dc095017505c6038817082df01c40b746098db21822308c6d90c21183636c860c8c1f1b6430745178db6145a288c6db0a21145636d85148e0f1b5c38347098dae1c220d1c09703454e2637887b2a36701cc8d943db80e201441ed5387831207ca9c2cefb03563b829c1c1cf24cf01c49335381811e045c0d28192810b1744042537f8cd61c529bec107012a02dc05a91c303fd4dee03881cf02d91e7e33782c68ec701c40e787628f2f1e7c3cb53798cde12829bbc1d30bba07fa9bac5dd0401117603a845ca6e74a3c3dc52fd8a1a0532971c5c709d6165a927d2930f7b20543de478d85be01ac0e192fd0f1a493a3c8d2e30f214dc616f81c3070e493c1e4878d8f1a21543dc47df8f7e1f7a3b7c8630edd4dbe08a817702b94db601a843ca6d706c40f95369839e03b29b3c21704814d9610b823ea38b02648e2536385e21a723a9c4c90c75033e3a980cea4d301440379268a6c301548ec535f80aa47f29aec05123f94d6e0868089805200840445359a50e02a298acb6d07722df23b1c16d003e0f6a3a8c067019e019c3a888550ec64c540ae53578d4a135a9aac3e304094d4e21f8630a6a31f2c39a534f80ce024c3959324a69b1dc43e6532780ce4c9a9a5d2cb03ed4d262009316a5174a2c067534785b2493a9a2c7cd0fb321943ec534381320b94076474d80ce033c3a688630e6a02040039308a6830c64076533f821e07fa99ec7170b6d4a36067928d02bd4cee1af83e098e731a4637868118e54ce603982e701d902160429337a55a07da997c1c3011e) (ReplayFast.packedGroup 6 0x48fc130531b83960b8c98d557b838204640b25579820e02d2abbc2d904b555d6095853d02e955ce0e38164aae3167c23e9410aadf55a436a556d8ade1782ab5c1fb0bc955a626384130905559e0b78370aac7558cab28a5d02762ebaab2c137027a2b92ab1caa116c204e468a556190f6227c09e888aaabf557c463813b11bd557e09c813712f524ceaaf8933045a261aaafc233045e243aaaed03f208a147c7fe555b80e205bc01680ecaab301cc131802f01d9555e27195558df61b52aa9c579248155460e894bc89f31ae427c8604aa9f17cc304554d8fc620aaaa5c6fb0a8d5526214843700714db600f936c817b017405e5547a266451c32d914eaa6728dc3228944aa1f00f498653e9a7d202024a9d5332a1e254aaa2c7f10ffa149aaa1c1392a5155062b99510aa7f1bc4383553d82b242f2a9dc02f04c154e606f80db0136025c36585c70b3154de2b89510aa670e7ca994fcf8b463f3aa9ac6bf0ff213f27e7c6671f9d54ce1ce8950aa63025400e8099005e0904165552f812a026416482c50cda4342a96c5750a21405604a8099062e4052a91c7130591543e1d489709f9f026c04a84a69f8b02647e28fcf034e06ac8144fcf9f8a025404c8fa5034a3f3a471c09b012e1674a9148a191c6543c447813d1141543e09c813712fd238e43f88cb0276238a46ad50f2a3a2352a87c3a12a1d54ae7fc8f9b034e3fea1a2c6ef068954a626f855909fd545ea8b89d0aa4f1bbc0ac85590272149c90d84feaa4b1ebc3fd552389ca165aa90c01d005e08eaa8fc64b12893f0e04a8097219a404c0d78fc2a19f507c16550158cd20b227e2c0950132025c7e290cf035e4052a16c4b72859543616590d1803a00bc1204fc79f8e3f46a86902d03563f42396c72d10dd3f1e7e390d0aa3b0e74465551b807a4bd49688840aa330e6c4f15517873a268aa8ac02d01b605b2a89c9c1074625c2a88c6f30e113f2e0d781a51f95543e1d589709f8f405c0d78fc6aa1b06940d38faa9faf06ac7eb550b85da087c1315509a5e6541e931815caa0b0b9c9a2550380ba02e2a80c225044e1b52a7fc09105a21d529a2c21704c511ee25b8401089a4d1423d54fd8bba171aa7dc10f07de0c72a7cc621089553de08c928ca9eb120c2cf947aa9e7024c25c8820a9e30b7c0e587cea9df06040b154ed8b9616d2a75c109056602e2a74c1d7071a068aa73c6e70e35539608794e383a203b224ac4950e29538608794df83a603b2a6ec2e50531536e17282b129b3086414b486990d2215aa67c071299d535e2f68604a9ab12242438faca9a30df437981d129a1505ea0b8444a9a73ed40c08f9aa9a308142b883750e11533e03a8548a99b041c7d95429896250a4225538f87d64e3a953c65b254d532e01e8489014d532602f8148a98f18b41344193838204640c944798e821f0423c54c5a622135aa61d2d10149530607e84af25194e6e026939aa97f196c34454bd81320bbc07654bb85e60982a5cc38b07b152de08a81191f3952d63918736a51b01a494654b380c600e2a58c20d05524b3aa57c5f9295b1be436a54ab862a19bca54c0b105911e5e16883050f2e4b3aa53c2d1041a0a8c14554a5897e185c22354a38d4a0c2aa50c537293f07540938174a93b075c1c682ef07ad483e1c6920ea9370b9c1904327821202e218fc32701ae0c7aa4cc3cb06620e42a4ad495292f525c607864b1a75525e3278649180d52566a58c0d0c9a34e2a49c0b705915246266854ea91f15548b1548da90e16a43f8948ba3761c62a44c5552455521e26f855509fd520626f9480a90b1554a41c5a92572175440f8872a903155495c84ff28ff1fd4437547d8dea1c1aa3dc4eb0b25053609081a2828f053400f8146a8f319d438d547789ca4902a3ac2ef07bd51ce27285108aef15dca3654718cca1ad2a37c7b30d92182aa36c59d09ca144aa35c4df0fe613f2a34c4e50a29519e2cd94658db21c52a31c2f50d39518637d8550a8bf1bec1b5545d8866145aa2dc10f0bc2074c8f054598fea13f291dc5572475198633a8660a40f10cc903545789ca167428854558f4e1f9aa29c8590e014dfe2cf86d926fd1ade40d881d0fe6216c27f86b70e0151460f785d6a89f17dc2fa8038a89b13942c8534186224d02a25c6c10e29512608781fca88f15d42f0498d862e0fda47ac8f507562632a22c3170d61510e178944184320a62248c093011a1242a1fc093012250e2a1ec85b106912462688490a877216c38054398bda198a95bc2ef071a4adaa1bc06b0fa64a7492c87cf001e0952a1ac09309762082a19c095020e03b2a18c01f047543862cf8596a18b017405b508d870e0f22845d08b03824312845d08d21160724870508d838e070c0e5908ca18b07140e190c4a85f1d0c3e64fe781fa03c407d8fe6a85b1004a15c44728534d44040542780d2148c43191ed02c95096022806901e6508c428875f0e81508e0d780a4a8430b541f283c4a83f1b64120541d808603ec13e8080a8370b541f287550f7a0f12a0cc043088e505e9a892f4a82b014405b5413824e4deaa08c5c309d61642a07c1d5024e068aa06c0d901ae1a629dbc0a5276e07caa05c1d502d950260e3834102b9501e275859b0b721642a02c121280707340d1540181ee012424680a8a54f0a8c10692a6a7ff073c1f68204a7fb))) (q (ReplayFast.packedGroup 6 0x704a7b4f1b8b3a1c52769c1a71dd124b64968ed303563c6a496c1af034a3b4248ec1770ba9245643081e31153207c2ea489b8cce120a44cc57902912246af185732bc615e44548899122a226c0bc817d01c2224406982052bc6154c03a806f004e006c2358415123a24b40a495ad124524b626f92310a012476013801b029256b4496491591362264454817902fa578c2a9807500de28242bc846b13e610542ea92270a0922c600b8007285522a644d80e11122034c44c82052bc6039403888a90b8e425a454c07300e2009c00d81830af205247ff82751239226e070889101a60814072806f1e72038444880d311320814af18027003615e40a495bf220d2266af188910aa601d403788a7113215cc2bc846b1146227c20a84df09fa1fcc40d85d503d621ea448d5e30aa622c403a806f0056006c48a95c106e6229c440888b11220cac2b9857908d6228c44f841509be1bbc27e87f10ff61ebc454889b087a134445986650d6a443c30585eb0e4922a6445842f115208c44ad833cab83245438386f1136222b491480730c364532adcc485087956863328608a4e3010c97a841f24371e9c39b510780e201bcae0508f82b23c32829d107124505460aa815124e1282e39a87cb088927f6a1780a6922b578c03a806f004e006caf485730af211ac20a89fd02922454505905304fa01cc038921b1ffe42940c183ef211d486e039817d02f256b41f79048a0a701cc037802700360524aaf8eee941757a4af185730af201d4037846b082a27f448a870304ea09cc48a826f004e006c0a4807500de00a450590531de63be477683e90c36090477b95a1068226ca829ca0b01ca03840bb90530b8e570a829c0e501c201bc1f78f398b8e3ce2505c02700360524038806f2abe3b9a48ac92d122a249cadc892280f301e493849fdabc6154c38386dd0de226c491490530c3626cc4fe8a0b09be056490d55e98dea0dcc38355e7848257963368714abc701d4037846eabc304ec28252ffa5fe1cd41288820abbf147c84c541987fa5062aeed10d04ee44ea4d4c3a31351576e135826d1ee9576697d8306abaf0394070807500e2286c2e355d5a1423d2c0be90e6aba309c40c3903aab9f3c2c0bd8ef2ab9301cc038806f2b923c1c0c38ffeab9301cc037818102f63bba8d7c07500e2138c2a6510793fa09344d649b181ca038437985c6916326c445880e501c2171c03880750de6286e275854c93af48842e349b1ab9222c403a807300e215244eb95cd1362432c8b191af116226c403890cb13ae573407080d3040a441c0be80731436458a4d8c8b113ae573c4d895d0aba71e9c20e55d1ab9a01c403990b101c2034c10290970312286e13a8880936301cc03895cf216222c44eb95c906e64e24ab0855d1362286c126892caac32204ab08890ab9f275c28f88b12b9a0604440807300ea09d48ab55cd80ea01c40378f991e32147c7c749d791625724ae6807100ea15244eb8373124e26bc12693891415275e03888b100ea15244eb83a31301573603880750a9201cc03791631ebe42c40c088a2ab9322c4ae4807100ea152403991a1232a42f48a6851f0e121bc437a95cb941626bc1268926ab93039407095110b8d571e7be817f1e195706ade95c11dea01c403795c582ee3c32ae0c0712b7a01bc79855bdab7a05f40c19004ab7b40ac0bc9090ab77096c3b28164ab6b3c540bb8efcab67009c00d8148a2c301c40378f192b823ce2458c8b101ca0384069807500e215cc2bc85c720a64584adf95bb040a0fbc1b995c32b6a56f4863861b2b65570e038806f1e323ddc13995a6ab7f038407285c7004e006c0a4807100de56fc78c95c182ee3c02adfc0712b6a060c80755bd84ea414aaddc07100de3ce4ada9096923b24b40f7891ca2c322c407080e50ae6171ca3e953f22c2038407285c700e226cca9e8a0aab671c0c45885730af2154c1b98927125a248cad995b9ab36243aadbc13b130156d682980e101a6009c00d817902fa46bc1028149206946be1b982752b4d414e039807100de009c00d8f5f216205e40a49052a357186c30c91aea2c301d403991ab0c364582ad9c07500e626c44d789bf13661ba431c85d30ce2522ea458818a45301d48ca48b18aa6229c45d88b128fa2244ad995b5075e48a2adac0e101a607fc1fa55b39122229c45d855311320ee4914d323245156a6991871c916322ec45387030aa656a444c837311221bac458871926474c8c43948b180ea01cc3388639115a1a0445855b182fa060c80555af8c363bbaab0c24d1159224e445839d1125256eaaf9560926724cc4a6822d0462256aad6c07300de409c13a8eeaab573bcc13a9048ab530e8c44552c786620dc290dc527243613f2887c01b00524b1c1ba4f49a21e09d47a450f580ea01c403790b71ef205f487a55a79102249c0ac8914ab4b09c41369118ab4719b430855a180ea01ccacfc5f30c6d45c603a806f1ef209c48b8559d80520902a95c1372a55566e26f959724364842accc66f2445565e09d9486ab2b475cac9c02104c101fe39d87d100fe1112a10c1bd2841564616993088e431c8412a558f853e0cc41c9558d83aa14dc0b7558b841656261708254ab0f13549c9d3930fd1561625784872b0711d420e87c70fb5560607480d904094cee179933aaaff036406b869caafb) (q (ReplayFast.packedGroup 6 0x237c1d5897a833b51940ce4973a06642042e79086833b0acc4b99527004e06840ce94bd25662df25c3c3ab170d235e1d583a311ad549ea93958716fb0e8c1d5839d16f92e6e1d183ab1735561e04d8291033e03b4037807508d556161788698aa4f53a4a9383f692e70acc4b98033004e06840ce94bd053e0bc4745c7150d621b5c74592b383fe0fda4b9c2b3256625ca673cce707422d8266fce8f19bd3b2e2b085551a5525ce38a86b12a4e1b5ca74809b07ee25cc01c82931d173a2c747c3a707362d52745cd0119f2192467f49999d16173c7654973918e264c4b98999134a07ac33a8e8ea5670acc17892b2aaaf19345fe553986ee3ada674cce907422d92a96cb69074233b266fcb570742337aa93c1cd03fd53f646383a712e553e607e9586a76f03cc9db52cb837e4b2a939c1c324e5021607e8084a9eb03f4b1854f1898e53d2867c70f219d01fe07e807ea9db0ffcac254a38206528aa72c06b29e14e1e07c9386a91b1ba4a4654c7896653b2a14c0fd2851509e0e49426a11b0b6c84653f789964fda8f9c27323e5526e25a92f6a5e303f497852ef81f64bbaa39c6d107254ffe08793fea87f011cafb542385ce5652a05c1c503314fee36d9556a7b307249fd53ad897e53e29a7c0f727594cee17494e4a52f137ca93529183a653f28f3c0452845290e33386b4947b03dc9ec428985b60a22516c101252d289e07f9290943312dc8f3486b839621aa432c2dd10c9218e036886290bb00f442e4a138b4254b2507c2212ca127fe257962493ef0114afd49ef8de654e24f5c1cf02dd279e0ed933a93b7049cac649d9821a526a4b3c2f5298d25960ef934e92c7049ca05485180d22142420c0f11081257624184e512b3101428a49578042008c488c29901d6120a485c6210e4122d62c986d3072d216e06b80d9053200dc24144918922216c4884887899a0bc4076485b8752258c48587130126023445a89650cca2574a1f88351072216c3f18493082a10644ab84e50a22221c2b6857912b246e44b348b592161c4c049808d0cda19a4513943f106a20e442d87e30926105420c89ff09ca144445a856d0af2283c8dc8a4292c728f4334896291f713442e94491922212441d588fa925f266c490c731237112464858713012602341d483ab118619b44f588390fc612442498415125e23bc20c89d913ee51cc49086491445276638985e10af61924481492f92160ea41d583a3118619b44f588390fc6124441888710b4e24bc4f386750e32276c37485b913b127ae0498091287e1984516492f92160ea41d588c30cda024c046883910621f8c4388491092624bc33a8908925f27ac50c864b125d27ae2d389090e3250ac37586e913d6248491988ce93d716e45094955842e0982490c57b143210642bc89f69217242c336866b12a9242e48589eb0cde0ea44ae490b921624844f78667075225924f7c92112ab0ea44aa49218cd219bc4f7490b8752242c337864b1241242e325890aacaf0cc41b4499b827654a24c4c56d0a21253e36587b2922324444c4894f075a23224c4c66d0cd22624325899aacab0b9c13356538066007c120565186960992b27c21704c950f64108011088922c6a1e870084af22c412b564d8df20db4b25c6d10c6d59260be95c0ac8f03ec3905645a4c64bd2a68c3eb29a1590e1f79448ac830ff4224563f898e0bc434b472191621c82abbc2112aed2a5e1ce839b152d435e20c94d69faf0eac1d68c8c9f9b3f347eb90d6ac7b168428946ed8dda1b8c3748e2095b72c2456d841915d558ee08785e6ac731be42f98630ac6f04341925203872e0ac49015635827a5202b19c6fb0a820db2afec03d2bf958c62e884d8a82b0414a0a51d580a64752b17cb3f168e10645a0423f843208fab16c4e50b2558ae0ec814cac531b5420496278bf600e2b12c3ff090e11d2b11c39707c1483610f920cabfb03c4a61807cabbb577413895fcac43013c301841eac3f049c928561dac3a587c59b8231168d587e116822f16c1587658d8b2b04662c72b0dc31d0cd20c9234ac1db07bd1a4e34980eb0d2958661738262a3930b5408186a72391585e02e80b4ac2b123402480f709620ff4b0a93bb0f9a4a743d387e9083a158c26a5615891a012407b85590aba1074a2a84d49ba315642ae855f1ba128261fe84b1091a0124a00930d0e8a055c94e844493eb28244fa855b13e528262b085571411229e453807500e215542b088a3116e15242d38890ab131884ac447858e8a1e1411a56138d8a1b042a847338e661c62b08c23b0c1d583e967879b29fd583619f949c9f9b06bc0d28fccac17224445b5609868226bab03c1c92c0b148c0af5603874a0c1ab00c3a7060957fe2cf84a6abfb09b488e55fb835e03cc05353c78b464f1aafcc6090d9e1452424c341109157de15680a8893f127424f55f58d9a1542af9c6e30e0157c61d588e4abdf0844984529985b24a629f2c26d27c9273e3348714930b05fc0dd81f691d30e744e7421591d20eac4c24213842a084c39255ed8fa24a748f587cf001a057aaf5c5f30c15570e36786c90a99570616f9330a1a7267c31cc3ab120118d631c86c90c693f4e0dd8f9a893f127c38a4fc99f92434c0d58fd29f9306bc0d28fc8ab7f1d7c0ae54f7893a1c52a15c6df0e3148c6072802b1135443e20084749e73) (ReplayFast.packedGroup 6 0xeac5cb8b8f287220d441390d704622c8a673c5a9245522c613f80ad116a11cc7298ce72742160c2c3966b173622c47429439106a20c43fa88712952154c9c48cfb0d021b9c38d83af07261b343d954a9a9520e9c678945919e952a65ac8b5d28b310649024ce788e602b413f8e532cd2339c2cd956d173652a41d38cf119f2516467a54a996b22d845ae9459883250e426f855728b1339e23980ad04fe59a47298ce719e233e467b8b5719fa1064a1c8561106a20e43fa87e31d7b14140d9849299cf59a45cd88b1074e1b7c5ac8b6116be10642b08ebc92df0cc4a5748d38c9a2c7245ac40b0986120a43ac46700ae11ba330c66103ae076cafa83968cc30e441ca86cd03aa1542056c59f28ca026c056847f08fa167c45a8875033e068446b93410cc2234c163821b07220bdc35848d3a68200e405982c890eb167c23e809b0e2a0c5ca5586c50d8e0b1c1648593072202cc0cf83cd2b3a03b2330d341295203b2056c661015a21d41d5839d11a521d646483a112dd198643a866119cd393624c871490eb339c0d0859f08fa11fc14980ad013621d446b80392b1a02cc2558063059a043c38a808d1c9a53f243acce70342167c23e847f052602b404d88750072563405983152a4d21d643b83ab10e95a960f581e715f95a8e37b863aacf759ecb344959813600e40a189589d173a2c5cb56a181d20f7ab4fc023080a5a7aa1dc6df28755a7e28a969d8242050ab4dc5a5085a050c28a4d77873a35dab4cc13b162d5a5e195833cad2b1b3c318569386fe3a52b48c6eb07721c6ab47c03500460522b46c6f70a8d5a2e3fc882aad13089c10c860a99f72d8c1d38cfaad0f17ccb42c6f70c615a0e36786c90a8d23f641883af11f95a06217954eacff1054aa7567d8d7a13fab3dc3ab07462e7ab34cb69074e3402480d669120159e61d58bb4acef131c34c567587562f72b39d667116159c62f98e38acdf0eac5f0566d8dce19e438c566b8de615cc2a34e398de218c25cdcb9b1c7159a61d583a31739599e1d583a3174159961268346acc7182412056618cea1a04702565f87562ee2b2ec13d0276299ab2dc4c70d59596601c83392ca313bc36a562583fa1792afdcb970c9a2c8aafbc4ef02d25182ab5c13d02762952aafd1d708d552160819320970b137c5c252b38046090291dc3170d69390626386b099df15842824ce9873633ba434c8690e0102b60568ce6970f2e1c6744cff8af617825c2c13d1709339e2cf859319bf1b1438a4b858dc648ea480cb67074e33fa47ec8710e3523e667b8b5719ea52040d8948491632dac1d38d02906f10bc23540ad8cc202b2331d05f20d61c5c83446618cc619842cf847d1c821c5436c86d7073a0eac5c28b890c922e2a330c47d08fe026c33088d7052606842cf88b08cc30e342cf87150d820e3c331858f08fa09fc04d84732ad65634038807300ea0dc42a889870db21b5c95983ab11f223b448388fd1202239446685ed0cc21b7c26f832b106e20d2331c66319ce337aa96c1cd03f9390672085e5039a068c0198027053e4d0c739550f839a03b2673c6630b3e1c5436b86d919ce54b44c3864919d5261e18b8a428cc7163c2cf847d08fe09fc04d847303420a4c38a86631163563401c80b10bca12ac087950e8cc71b6436086d700e201d44c38993133e25ec4d285510bda1b7c4c086630aae22c2a93c4ab2a1f018c16654fd833a514e1d583a3172906765af83a719ed02b6056819d2b292eb668983ab1759067614981a1015a06742cf847f013612ac10a843100713afe09d813d14b53af6a2987f3106613f435c86629d1b2df466f4e8b83d22b2a742ccf9074e2d82729ce531d030eac1d18b909ca72d6c1d38cf29c732d941d38cfc91af235ca7e40ad9c72390472980ac9cf707bc5274e7385e21aba735c21f05da0a7a72bc37b07e933ae67583a116cd394e010801f053e039c0d14e4181ae035414f8033034502b62cf9465015938f6090814a815b11f40ce859f095638e424280ac9333156c5704135873a294a056c09b0e2a395cac39527281e0a8472082e5053e00a4019821f01da052c0e68e4d1ca6011409d813d026a21740568745251e39ac71e89989c830b3410c82409c7b117c2328e3d1c82581c7164e6b9d423af4a048e7a9caf026c38a82a11cd60b9472b4e6b8d821b1ca93940f053e00a4019821f01da052c1b881b7039a394c72680451cd606bc5b58b5516a60f0475e85cf1d7d39ae7448e8d1d0a39d474080f7096601a416f930c9caf026ca9382cd0d6a0864ac2829f01ce3a2a71cc19d0b1e167c23f827f01360a840d0838f071a0a4c38a8e39007210c42554e539ce639bc2e78e609c9b396c72e85cf1c9138e63608473003601c4039807502960dc42a88e389c8b0eac46f4e3980ea01cc038806f00ca121425584152bee3914726955f075601cc038806f10ba233471c8e33068238b2726ce731cde39ac7328e2b096603dc0e582df2a1d39167298e291c86395c72d8e5d1c8a39340e5817901fa12f408a852305be4a32afbc6d90dae25ec4c38ecb132626042f6866309be5166a2c8834833b167c23e847f0136125c05980b1033a0854ac69595ab2a2e0e1d5839d1705565667283a116bd5636148819f01d9561e1ce83ab16fd26664cc85cb0ba23a32a93c2ef29d2075c01380eca567)))) (q (q (ReplayFast.packedGroup 6 0x19a433048278a463eda411c22d18851fde1d5865d815a19a415384f998fe0eb45ad42af821a508a153c0ad0cd20a9c8b586692cc50a9e15383a9055d0cee40887d2855f0a9c0568669055e209c32e891116a2106405686650cd20cec5a793890aa6587452690d7027613deaa6882a867702b4334870f2462199c3898ebd07462cf43fb8b390dd60cac20c85ed116a0cec27b882310561c943fc84dd09be14145a185532d1913de05686690cca47a219dc4190bda0cec27c90d709ee4972488c3ab054d197605686690cce19741534827815a19a4153866524490abe332866908e60abc48883ab1692209c5a8495784622fda488c6670cd219761d58b3e855f19943349224854f02b433284730cba5a1c4888419055e50e415582a72a4d0abe20c82ae904f495c41a882723d1244633383ad16b123e61d68b528fef1be404d90372932163c4ab950112de00e232ec0ad0cd2199c45a866508e6321463e8c8f2cca2cdc2f68419067e1bac47c8911191a4e242a98a81027214143fb88310cba19c4b0886b30c6a17ec9604911815a19a4332891091f319a43328c850bda323c47c8c870cba20c4438863f191a59a49108c8319025a262d48718ad0f0eb45b056698e2633fab32c6670cd21c3c63b83312cca1be4b3484c72ad2120c20886d4acd3199c45a86690c6a59a49069498acd31be433388b50cd218c431a841304be120c06c831d0d6559963348665190a321c3208be4a5b74b6c35a52eba5d61ad2a73c331295f1be41b6531d8de61eca942c4eb2a953a16087831d01ce07f20d6c3a316c102b6a5792851d0a06b4056859f08fa026c1d488c1263a2cf2a57c3a3250b3a140d692850b3e11f404d88c716ae4c7638a86c50b26067c90b86b4a50b3a1405683a5166d48660a38e629d0b02b40d683ab1d0940863fd876d031d3a162cf847d01360eb42498715129a1b142c9819f242e290a720c1590ff61db40c54b478dee11642a348f9a50a323a458c3a916791c6e59b83a516ad160e2bd87b2835b02b40d688f9116106b60d680ad11f2160c81080ad295e1c6a3f0c3a9169d1c6e05681ad11f2160c45a8e410b0622d41d48b3f168e2d3c5a883a327422cf42c394990fc20e5c1ca8b3910da1b441d786eb0e3619c43408e39169139061d48b3f168e2d4436f863f16921f8442c87010aa6155c7428b428fc320948f44583916a026c2398b6b166e2d942c186d90fc2120c07584c72cb62d8c3409257106221c4a7383af2432161c38a4583acd62da436b88b5074a4e845ab85830b0e52641cb83950d9a1b441e6870707d255f4720931d0d5d23e605688f92cc70eac644565babd618d43599639108d23e61d588f8ab1b155c2b08de291f302b447c94af8fc2596c24147e1806e008c3f052578be21a0432e48f9835a22d40568473295e56342c38395072e0ebc368833111f217b41d68fd7191e31dc37592572c2319c43408e39190d5636a5780ad27423f5aa57c0ad19ed495e92b871a91f30eb46424493874e23e20d6c0ad035a124c458cb5b0cc30ea45a04493875602b40d683ad18fd06b605688b10cc209fc23981ad22d6124c2479439106a0ea44138b3f23d3587486b449396b22cdc5b0841928720abe41a8839104e1f8c86b82af092545ae5b2902187522d2a247c3a9168d06b605688b10cc2255c13f814b22d60eac6448473075a3f5c6428c7d274250e420c859b0b0e20d441c8c830fea1f8c249848f035a06cc81085cb0a0945ae1d58cf6a06f0cc41e5839299130eb46444cf7875a2446642864d17c923e61d68c7a916300cc01a89108cc3255c33080370fc3104c20296108cc3120cb4491e88cb3016c05b40ad815a22c432c93a10b0e0e541cb86d1066e0cc4330916b24760f7a330c0d501d2120c0118405016e598c16546598cb248ec72946598cb248ec33087e1173e2e54a5486d92bf51f86b5394a90db20e8cb358b688cc348ec1d3866129521b641d595571a0119861d38659247633da32cd23b173622c4056923b0b9256348b59669116a1f8447c8ba1173e2d5c59186df0ac21c0442b91bb0f6240dc5b78377065619645c9866107be0e44366833706721544a57814f2cca2e628b5c0d701d60c4424182c9004602da32cd1bb0dbe137c2d48725285619648b556698da6163c1cb5037973e1b7c19883970722163c1d792b90e362e4c3388681206e2e6247cc8f907462da247cc561074623e2668c4eb28c123e65b586df0e02215c8dd88f916a60ee4b4892b90ce21a045ae968716c523e619883970722163c1d792b90e362d743388681206e2d8a3f0c8b12b1a02b445a83a72cd20eac2b086d908e6340c6788bfd11f233448da88590fc21054aa796a891f30cc41cb858f11f25aa63238cfaad4f2e541d18b5e99ef0eac67b558dab1a59eab34c3ab1a015636b34958d2cd7234c5b05669874e57d61d59557aaae33e2acec6710d5956361d195faaa9b1fe42825527a1ae553424948f986621be41c886d5075e55a447c90378df215441af8634916322c405686b50562182cab486aca047408c81b81a71f7153f61d18b98a95f17cc3058609047210148f48482a9572d641d38cf0a953166c38a522baa92182275ec4f30342164a27cc70110b220943f984f909f93a16275968c8fc31f843f98ebc916348ec72988b104fe02b42398b9b0746) (q (ReplayFast.packedGroup 6 0x3cc4ae28ef4aee710e425556518dee5942bb8c09701320e5a8b3c6650c153c5e04d8f169fd3077c1c94fe39fc6459c7f482a922413f8ebb882a3055a3f8abb8cfdb054a445abb7c717225d5db606880dd063955562759554a86303aca18576b83aa05babb4c0630c1149ae073926aaddb55fc9e5543181b20c729a7c049269d45e6368821b2dd9456e01994309f27456c7c9827122f13c5e2028038992f0ea464b4eff9e2e40cc77f817d20195d9e0af9765801a2082bb1c11502bd425618b82cc9e2f3cdc78b818321293cde0bb81791e6d5d86177829eaebf196c145575d86da0da40ed816e9aef35dc1d18ce8a5cb0b6c972575b85e6098ab66d6cd0b2d4b961c392e4ab4b0bdc34e4f398a463ce26b7cd8b076235ba536c38714d90dbe1b783669f0b461c8d087172345356eb7085969aab3e148374c258df25d4c36a4c159aaa356a609cc25182630527b6cf6d1e825694885575986da5d5e09586d4aeab1becb28575386665d5264bc39d192d3db6ba98f6caeab0cd401c513f8d3a1aca7bbcf77227e09f47af4f7784e609d47bb4c2587720f0461251bf85ea098a6bac6df237d1cce36f87329ab735d41e08d5aaea709dc1358f52aea34744ba7c6f506e936565028555142d2b1e5638d94ae731bec27783350da9552eaa5839b07462feaaa5d73917f9430eaa586fb0da60da27c2cf8521852b0e1d88ac29f0b05e47c24f6da27256947b6574d80c205226aac3b9076a3552a30c16b28c135de6bb8d02ae971bd4ba357498246049436a5747866a0da2ba2c1d30b8d5d0e0e883dc9b37366c89c82751ed95d061bf836893930e744e4573f87462792b9ec07101c20f741b3573b86fe5b12370c6e11bed5ce61ce8c249b3709cc13e8f52879f0f341e74d959b363652563cac70aae2b1c2b28ac8ae6f0b941905735899211ba563cd910abe2b1a6cdcd9b0ab22b42b99c64d17e55cc62a693d30a8d5cbe237972d90ea475a6fdc6df0dc637eab95c2ad2bf95ca637a87b2ae4f0dfc1b3572581ae03541ef572386fe0db2236c4590ade11b2b90c2e907bd5c7e37c8632ae3b0dd438345718de615c43d9571b8dea160ab8cc6e910021c62b8bc7d90fcd5c563788582ae2715ec2f45711923a46e2b87c55b1b894b9608b92e4ae1b116c318570b8d4e4a92b84c6f70daa589e2fc9626ae0f159453a4c5d8c9a3172400c8010a4d2fae1d183a917d5247642c885710c21fcc3fe881f12395c163808e5790ae21848dd881f246e17541d781e31cad21a636f8868a8774ae4a1d886eae07199c356570188b2119a86bc667095513de20c84f721ad5bfe96284d4adfb1f043a04c198c9a3062b07c2d12c1d5bee08186a505ae4a92578c5650aae2bc2b7cd5250a051afe377832b0d7d5996b4590d6831b09b40c65661819e1f142d84e0d86625994b2b4e07acc2381c706554d99920ea469e495792ae0ea4aa6495792ae323ab7bc55528b142d60bc90b4a9171ba433a948b0ba95bd62f6865ea6af08bc535510180ea4d5a864c6b526be11aa206c40d08b941fe83f90c902ee4402b79c4152b415bc602c8148addf0bd4abe56ed8c12018c11d554589be5512b75c0d90b8d46fe8df8700add304ac0b8491daa5224742934c9590da3252b73c4ed0da9325637485a91929566eacd8a82acdb16a4b3656e5869e0e42a3ac39728ea0e4ab71c4370c19381e3398e068dd719d43758718908b211435456e1898a120ab67c6f72d9d5b7eb4282f504c15b7622c846eadb70864a6e56d98e3e1f0c20f56d78be61832b6ac4592d095b4e33295eaada3199430856cf88b218da905d20b0e0152b636c85f329592cfe1d79664967b2cfc59e434386561b941a156cd898a171ab65d6b907215b262d4959aad8f1b7c37286e11ad95b160b78366ad8717c4339865ead832ff41d28be4ad7f193c3238d40ad7b0e4c1ca80992d715aee04b809907295ae619b83390071530604994c0ad6f03ac06c8320ad6b0e4490986d4ad67101424156b18b52156c991942a9313138c4c456afa41a559ab56c6cb0a0e1ecaab3c3cb0662559aa32c66528c95a063359680ad57087411d56a78b52174a673c55519cd5a7e2d492389a03199c9d04c8999122d92247c0ad09ca16742c9848f1a0222d4b4f8483098e5a9ab54c3a916855a9e2bc946d08de47ec3594d0199ee02b25f7c23304622fba59ecb3d1a015a56119823117e95a361d58bdaacd7323c1d68b6aaccb48341c85663872e0e4cb14c2ef0531584638986ac99ef199c9f8448f815a1b6c2ce87150cd2123c67b8fd79fae2da267bc48f015a167436d87150cd21f861d587e0891f02b42ce86db0e2a1994247966b091e02b42ce86db0e2a19943348cf6aa9b08bc608448f815a1b6c2ce87150cca19a41d5848f0752193458d55278c9a2cd2a11c6652a9d315e1168c56a4bb1be4b1452578b3a1394031805f0a29495633286aca4631b3431b52258d5a586c35951e986620e628b5d6950a8d3af692b925517ed124e45884928e3708cc1188bea8927124c38d48b187460eac4584cbd8756123a650c13b09fd3256ace8718967f0e8c59f4bf78d021b9c38c4b3f8752327a59ec3a519192a4654883a307523282548cc8f074a340a488c3a31b3920ae64a8cbd02b22a423fbc1391555197636086c30c610a9e2d185e0815b197405682a70fee) (ReplayFast.packedGroup 6 0x7bc4a395ad0af204ec50248a7842a22442d48373114d093e0c78215004e006c0a4824f0af221da127c21301ca03842e380651122267c48e8915137623a40708073004e559c127472d8dd21cb495c491d80e22474a9e89ba923b267c039807106da22b619888e8914f01cc038836d0662274a127c3a313c1091e198836c8427091c10a418f81ca03842e38065042a01c4037891d031e084c12788a7048f22dc1238890914f15747be424f8e122842109c07100de084c45185671ef9084e038806f0ab63df412391a0831f247407280e10b8e085403a807300e2250c45386df031e48bc42b91bb049e16a495c95cd235a458c865907b115a0b7c290861b022a071c0bc815d04264e9a127c18f123a0384069807100de093c451418f831e229e10a894313ea229c2d4855d2c15229e4fa8215123a51b44f98563114d27d64a1891d01ca03842e3807100de27d44c08a1128da27cc451813b201a3bfc07080d300e6228c102813b07d60dcc837960920a127d610a807500e216a444895cd219641ec0bc88b69287247403289a5142e085445d855d0f66291caf988590fe6565ca368a0491e723cc8a6491d804e006c0a146fdabe22602032c06511ad063e51a821480cb0854032818f146a1bf2456c07300e2458c1a090ca8dfb03940c780e10b8e1b2c37e859d0b2200ac013801b2d36120a37ec0e5031e03842e389f5128608540328cef0dfa1be437f807500e601c40378027003605242be916321963e648d6908702f2186c45646fd9c8a57c437f86fd0c260f8c36e870109be216442b8861123a1fcc8dd87fd103e521c9029237285614942e985d5027a0ff40de84bf1b2933be36e8a1719de28126cac10103e249ec2234cef89be5c4445d48c187520eac46048d1873a0eac468411d823a045427f4a358ab6159c45149f5831e27d4af8894293eb08542d489430756241a4d8c55b2be621843b589b1026e241a4e9c39d13a526c60c581e9120d26be26f8524928708540c7898101ca038403a807300e201bc2e389a50b52250c8638f8f22ae222c914817d21fe243c1f7827122ed250e10a818f130226942d480e501c2171c032855b00e601c44a190b1130226942d4855b111605644b687330df2185c4c5494380ea01cc30d898b0c6a19c439948f380e20d0485e4065831e0854032899f130221e644885a91349054e07c81f1255a4bd2032c18f00ca054c10a887701ca03842e38a1113ea2804013801b116e05242be813b210d054e0c7821501c2034c013801b1122054c3818149048e110e0ff9106848f22ec2d488a282a71bd431c86f100e6009c00d815313e6572c0a488a30ac604ec828415380e601c42d481531b2a28e491e894680cb1b2c03289b12aa61b2c072802b0b3a120c2c8415380ea01cc2d485230a3a28e44a3824d22a901960c780e501c201cc0388a110886019485385c72f3d01962218943116e063c038806f00ca01e613a8f0c80cb284443c821501ca038403a806f00ca05640a9815713761be451a85c710ee091c1258f7f00f24652221c18f128623cc10a80e501c201cc0378443116e171c43b8f5f02fa3ddc1f790ee8887063c10a80e501c6038403a837b0df228d42e388770d3a46aa03cc441088601ec03c4915867e0dea479c37b042a0394070807500e601c437c8a350b8e21dc858861b218d23b621995a090ef291c2d48a108c7326bc2d489be831f1bcc0c7899f0de618e20c7c18f0de61bdc37d887711e6063c37986fb10ee15b4a2b84330c7e0eac4764877842a26944b6888b0ace471c2b694cf0b4e395a0c7c18f042a21dc48a94cf0b4e1bec37986dd113e22ec2b0970492f7158495d4915842a21dc0c794cf0b4e1b74038806f004e006c2b381490e02245477f487781c2063c379821501a601c40378a012b6622dc2b1824f83fe3bfa0c7c6f321a6154c37b86fb0dba5e844b689a513161c0442c88610fe61dac40f802700360524445821512f621dc07080d300e607fc4ad88c709fe33bc91c81e909c216ac2eb818b031e409c02180fd04a2093c0a857a18de61bec1d580270036052c07080d303fe21ec1bd910691e70eac47951af8ada46babcfc07500e64514291914ca96b52d404054458cd25112668c07100ea3342bced22f28d62162bcdc6f92ede1b441b857998cca2886219954e93eb14644fa8a010aaa2882bcbc2f12a02563abcac62d237d33fe2d18cfe80ff12c403f53178e1e4c5aa51c2d7294542360e1908caf2705dcbc957138b465c4a747c3a31d1d50fe07a943ea3cf03cc8f355c58b365712bbac66d2ee957b608f89ea941301a450452ff80d64bfa0a8c06902a14bb617192eca51301a4944541b837a506aae8c0692bd9129613695d08947129438984a2a537188494d9588af2706ecbb1541782fa01fc8f5884d002a0014a0b579180aa48b2bc7c315061e03b2bc6d29d088d5e2e17594e0af1307ec1fb52eba5d61ab27bed0671efa05e485d578781ce03a434c44a9812a026c254578582d20db2baad7532ea95e0e34886b2af031b2c3668130aeff041405c577d8bea10ac304577b8ee21cdabbcc62b0da92ab61da8aacaeef077c1ee576f8df218da898d1272ede44c2bbac5f7046e182a6d9c691053d35be6b78db2adcf17dc8b346ed8df65b9a370c6ed0dc10d5e1ab86d4ab8b16e4a3d55bdab7a))) (q (ReplayFast.packedGroup 6 0x2a261d48a88a6170bcc1ac8260a5f719b416651598cda182a8a9c10b03fd44eebaa80389fd31334bc54fe183b23fa2145d15322b244ec1458fe0a5af15d421e52bb81f609f43538f7683eb173c0fa52b580ce03ec16880cea55b14bcabe4f1ba10e09dc84b48018db63c6a38ec6e910021c7294dc4df0dd24ae42d48555100149ee028977ea4970184288521da40a137c90e52378cd618426d6c121024a164a6b9c2df04b135666d68d7307823562485c4bf121548a6154848b1361488e0788080a38f06f40808756a3530bc414f515da2ba09e41379138a2bb4464139910aa2a3169428b502fa05e454430b915ca05f186c30c91a89c1f383c7d74c6b98d63e8a80fcfb5203e069c8194e0fa05e069c80c4c6ba026069c8134c5f897e082c1fe929a92bf317c4af8c6318e218f46354c6998c6303c1198bf498c308b41178d3a98bf383c6348c610c86317a649d1c719aa08b464951c7846208bc63b4c698c7e19246344e0f8c8e19343278e0e9c230154b55495f92be385c3228e1092bf19043258e1c91e323c44af82a91f891e1602382ad0f0a50fa8d6d53b01d9421e0209086a35709f4981519580824bd28c1c2f70d3145deae3818902fa42ea8b0c26704c60d5491f5157807a02928aac11902bd43fe3268b30a1df5d240a150cb82320652863d501052d42c60dd817d02a5425e97d8304a10f09dc03e507b8c361c8281ac401096e111a810c03d25e9403e0ee81729b730d7c1a983f09abf0b5c92594a28f2f08341518796905720ac0518d5f15be05646dc500983764d2c0ae4f9982ee3ea27bfc09105a20a8c9264f7785a20c2a72bd1450682460a3e4c7c90e95391602a82410476369633686089b2b2f1c52f81ef173133be54f8a9d0b522aaa658c101275132b6b2981749957087c17682609953047c95f816c994f255402a8ca581ae475a651c10d05ce0c9264dc1272ed5324602991f698fb014c0a44bf78986102c22e4ac98c32562c3c9882f0ca52a0ea1b8447148f004400b9308947309ec7774a358b52285e50b81ef03d6296250bcac903d22e4a502ca051b4a2b4c0f48ba0940b28145e681e7160928160f781eb14cd27d6175932b0a9d279620296e08e3301a403583468b5719f42d5871893c3047c0b849d385ea099a4e4c1db02e526fe07d95d9010126ce90287312be526c64d98ca5136232bc5f686470c9a193c6558ca9195a508c20a843319461f7465849b393662fb24ddc4af09ad26ce4d88caf0c8e19343278cab195232b422c86f70be6508c4d996d2936326c49108ca4936710dc95a863693632fb44d98ca318fa26c464886f52bd2160c64d8a83194e07bc09d8ce7196126c665889bb194e26cc65189b118f926ee2c18c7d1366328c26f86c90de232ac3208645195232b433295a10c16105411589bb02762a0a4ddc32b2df20cf24d9cbed0af24e243828cab0d961b243209207195126c62d4959a9353156ca1d49a5827214124cfc5f908b618da4c5c6cf0b26165c20996e0928f408428249438b4a12aa493c5af019d24760318f1691e7206c43685d30d421c623eec5572f3911e616996468517196c16b84bb091211e41528009000e11dc145879b0fb911e624482a50cb6040c25d8479015123a6033930a91cb123c47286c50e22164a472c6ab05e2131c14f80372446120a45dc03f022e069407c81952ef64bd2456c4872c41229e507845d081a00dc1aa82649133072428e9762912312c428f93ba90f3026417680ec90ef12dc20084448dfb045c0dc81948c7317340df9386865307249cf424f87fa091e27d841c84271674b16418f81f60202072c065042a01d40398071031e154c10986fd2be6215c8dd8247134a16a495c8733075e19c4072896d06e21b4431d898b17ee264a072c247042a039407085c7031e084c37e89a50aa657cc42b91bb0c72093a123c32900ca063c10986fd048e154c10a95f310ae46ec37f80e100ea01cc038802706fe0decab389d30b524ae439983af0ce20dc4368863b13911486219866d2a9d0ca6032818f04261bf412382150dfe039407085c700e6009c1bf837b2ace274c2a995f310ae46ec371807500e601c42d492b90e660ebc3388371065246ac290461d8e764bd2290c07500e601c48ab90b10c3a1484392463984260cfc96b461f8f8e107a123c553042a57cc42b91bb01ca03842e38247049e22ec0ac89b0848f154c123821501ca03842e38073004e187c4df956713a5187eaf98857237601d403980710b524ae43999195229a0ebc338861b06ce18d44d9424781ca03842e3824713520854af9885723765cfc127c0730b5223cc95c424781c601cc03882472e79084e0c782131422093c013801b1131093e10988a3042628444c0818f049e04ec2bc89f2849f084c49380e101a607fc10a95ad03d22392109c215042621e44cf4213849e084c0c78065042a01d403980710c721bbc195815910ee22442d48579140a137c09d959720123ffc3f887250bd6187c31b8a3890ef084c31c815901ca03842e3821500e221dc48a90bc8c73093c109818f01ca03842e38065042a18e443b89bb114e23a40398071123a0fac456837091d301c48b088e9206a05f480748e982f2060c84b48a7842a03840698071040a27848b081ef206a05e484b463981c2085406988910b5218e4453820513ca) (q (ReplayFast.packedGroup 6 0x24a606e80db005e28ac51789c72bd20f744ee83b504c63d5244ac28710c7026404b93c4850f027c48680db005a007401785b70c3628dc4da88af02da24e4120828702b209bc78245b781ba037c34e80dd005e09a404d8f59013216dc7b0861714610a1e30d92211419054636680dd005e09a406d8099012e588c1cc8151136e28c452089cd0c360f047aa4151aa2a0374017826901be026434e8151050e16dc30d89b514760f044e545b79e9e196c7b042879eca196c7c4415181ba00bc134809b1f063c4c7ac902f068226d204fc09f075e026c04b88e302a20a1c2cc86cb0d9e1b4c275863712621c1c5248a15144a280c482963513450a1e04f815101be036c04d809712524b8a0a8c09b012e166c2cb86cb0d9e1b4c31b89311f161c1c4a040a1834e07ca04fc613121a026c04a808b0132025c4de88952a2a0544050908b013e3b3c7848f191e260b6c25e84011e2a0a1603680f7253d064e3ea91c6813f2254a8a81510c2602540168099012e027c7728f291ed60e1c16d82850f9a4a843b894b103263d340d593011e010a1604d90351f29027e309809b0132025c25e8523013e3c947b4838705b6112c04b809b1e4a02647b480951dc21f3495087712962064c7a388532709027e3098095012e218c3e68771050a027c76883870232502a142c8630fa21f148f58523097a071c04c80971e3e0464abd89f1078216da04fc61310c64a7425e81c700da022c04b82db013e1f3c07b8f2682a3184c04d80950116026404b8edd1f063c8c7b280a11e1e027c7c340a1ae2a037c06d89d6813f070408c8401096e148ca13886308f61f343e887710fb247aca05819508ea057c1428287013e02840a84895812e02648f495e901b6034400e802f04823c444d389d5138e246c44a8971138208c4b8a89c5040a07bc79549d5803a00bc1208099012e0ed44ee89771452247a4d3c01d005e090404c8097145e27544a589a7145308c45144f11803a00bc1208097013247a478e8f1112353c7604c80951e860374068827927863dba788c39b123d3b66b5d9698937b29244d18a2b003a02640178097137a47a44e88945048208c47a18a299e3a0e1c79e49bd9456007401789bd2d7627444a28241078208c47a14941928228aa4f8c099012e3c7c7848f6b10c64d34a054941aa3e291249aced91e7a0ab47b1492980620074471859f123310f4235490d923224344948a3e9263037406d8099012e0d3cb11492981323d9c04d8f8d0cb63e4406f80dd13e23e2c34c490d812a0374068801d013200bc49495e904823d1448693c10589243604a8edf01323d9c154976d121a09e47b849298de2037404c802f012e098431b86d1072e235248cd77b1f1e250449a864101b600b49108f8b125224c40ba89191e22056444249319262036c06895e9123e221410281ef1e6524d606e801d005e5dac49a49419452190431e8940945328a432289349f1f28ac32089449f1700c400e8fcf08de4b5c23549f1949228ac06f80db013600c400e8097144a3e3c971859f11c627c421e8a0308323e2a7c7c09701363e3c2d48a152f1713ac2cc577f9f2218647ab577b9272037400e802f2ed7098c7ab826f04823d12baac0991ece026c7c68f910cb628fcb388a30ae7f19ac304573dae220a4cb65571180720684b5e570585965be608480b6abcb1b64af256b5a6be0fe2b55c6db15672a4c559813d14a15a8e2659368ad3340544a95647822a07240af562d8d8e00bc04c801d012a5dc48678952ac430fac4b2560b81fa03ec7555609a67218caaf8c11502c1571eae38d14ab9b37641188c48997f0e9c5ae4c57980a34b41178c8297df2fbc62b8cbeab8f08bc63f55b38db21b6c6e58c410462344a9a8d35110ed566e105956d85a60952aa9c7cb0f85473625891cd10ed54f624b843ca8b703dc43b848913f937760e397629baf03f49794dd3843224722dfc5bf2ad9310e6e6856715cd2c4e2b0856515fd2c2e5db813b16d128062b08565160127e6388870f13f1248e7f486ac8a8f151c49149f98d6a516c2f44923940227e44914a018dae1b6ca9e8dc893f31b6436b89f91a5604ec57c49f98c9a24962b28af292471b5c36d8a73187e159462945478aa61b64491892513f2159453b86490c7e29ec2a38a7893f324942a989230dae303c09d8a7c924b154c49186d90dae2494320864d0c9628042a396992929151e36086c308b218c43628547099a15340ee870f0d22566c4fc4a018dae2c4c09d8d4293f71a4435749258aa6248c36c86d7124a34ec09d8b0a924b154c49185610aca24942a989230aca191c36c8459160d24962a9892493f301c436d88a101d9249638886d908de21d48ec85e915f9248e36c86c30d821b5c36d870f0d8a248c49289fb1bb227e4323864f1ba6554cad98dd6924b1b0c36086d70db61c3c36286410c9a192c6ee8a011406571c6ef49238db21b0c36086d70db61c3c36289231886249462486490c7e311c62295c788b256ce2a686310a8e0774266869101da566e35a810d08dd554e36c86db08b2374aa9ec6d90db637143268c3e849f01341274d5f8206357aa9dc6f906e1533e22c96a2a877274cb2a86aea857073499f53fb871e162cb5a53a9995618ea9d3d74900714e7e36d836906da076cbac93fb02dd4d2e1ad816ca6171b5431d923f2615) (ReplayFast.packedGroup 6 0x3b5a462c27504fa3f72450caad155d1fdeb2e87f716d516de45085b6917f22bc45cd0e304ea3caa457c27b04de3cb2450c8a103de07a459148a19856079c59445b794ea29bc0f58a4a85170a2cad544a9825a068a145c28b04e63bba101c5b7040612a42db82031e7d22765fe871b185916de13c827b04de3d42254c2731e750de63349530850f13442eb408b89be155c27f4025804a0a1c254808b050e009447188cb11420de44bb9015075a25421bcc5b711c625fc44786ff07c6079c8158379113a218c4b8489d83ce0f8c2db8fc5070216dc06e80db012a025c09c9011070e0f747e348859f9a407a143c3ab110a0a1a44ac5750bd122161d183a911b640544624287804a22143278286910b0eac47f487f886626223cbc5a10aea5172254c99d0c9e244a18ec5752c790546832903d20b2415408187968117036c06881fd012e026c0ff859b0b2e1b1401695c502de037c06e81510e2a405433686992a5e405436986cb07da0fbc1b5808a82a3034406d81ff0b36025c04d85970da65dc44a9408b8d9e1b2c01286ff01ba00bc130863312bd009606d80d1011605440128a25063a07fc45c88e31406158c2db84a903d224122dbc8e3005a00740a444a9a06604e4482431d91c6026c04b857d0a5a14c42cc40258116037c018802524421172145c27504fa4122143c3ab117d009604580df004a026c04a8031005a007404c802f012e116414595e92a7e21549c588d5072e5af422f81490da20fac1f484a3113a54bc450823b0c1a0a1a145c28b16fa3a3c4bb428b8de2218cb8e4287912a23c20a8c08b01be00c40a885712e2a117204fc6cd0da218c2045c09f01ba036c0688095005a007404c802f012e0544143828b0dea16dc13a8863063a54bcb0d93a105961c1c3d982412892050c045951309522214450904718d6409c1c3887f209a05f41a88ffe910b0a2c37a87048953025c8668fc32026060c43f408b803a00b40a180d101ba0c94431809b012a022c017809704c60d4c1a786132846142c4509513095222147ce901b202e407480c8ff9096e10040e382db050922162548387110912a604c8fc5205212a48004885812a3f448169007095305f443f431d8b6e0a2c14380d101ba0c7413d827d00ce026c04a808b003a02640178097047612a488c911f21b244747ec911504c60d4c1a784b7080203c4309909d2236111c0e082db0e5516de143891f0746244a145c28b050e0dd2254c0dd01a20074017831d0476080a145c9290e0d0a1e46a802501b6037c06880dd2bd246b404a802d003a026401780972d76588c36689450e0e0fa41f5869d028654bc11d82031276252c49c8913110a22fc34081372045080e13a827d04f644220a8c9050756268a04fc09f115e51c446e88af02a2027c4e086f50b060a1caf480df01ba1a5c017826301b6034404a802d003a026414584a92a461694101823b029626d42db8960895319ac254428b805e0374131828b127228cc4ef8a1d13da0c0c2688f7285170a2c47b8f60895310bc254428b813224b404d902f012a186430b828a925b24b430c8617226924b68b7861b226d23de30d8f90915f23740a880db005a00744a095e9050e51244319513028624b447b898f13be22bc09b89a6925b00740168143005e0374131892d2a3925060a888dd128225a44e2492d812a025c49695af137925a646e8a37147e00bc06e826302a2034400e8099012e40dc80a89d112d20a048eb89aa9283037406883252bd2270246ec151013e037406880972c7225044db83252bd223724dbc09f003a00bcb69823b013e05441439015138a508c2f9976f0df2184c04d8095011600b400e8099012e1c1c1a7834b295a5ab40a488a11dee3b347788ef91df63ba477e81c305b612dc20082849283025404c89410cca5b4c16495209283037c06e869891bb40dca8b4151813e054406f80dd01b6009406891ad2b3e18d44db86f10d32250446e49ab9ece186c7a749a783ce3baa2dbc0950132025c4d389ab0c363d9c7a285b71df126ae04a8099012e3d3c79d8eef0b6f0aa449688c482a316dc1438099012e054446a96bb072e0fa44d586cd0e0e28da0a8c09f050e037c06e89c52e3a054434e89ab2ea9271e7698eea938b268c1d189e2938354cc52245b7850e16da4decfc91c1d269e76f861b1dad16de4de89a7013e037c06e80db012a026404b83df2c4656944d586cd2eaa28dc2db870707d624e413988f71db63c840d38f2e937b269c06e802f04c226de06e80db0132025c4a29622936b025404c8935926a26d476a82a31db526d615282a91e7d26ae06e80df0d3a00bc13489ab2efd269e4d3809e9357186c2db49a7812a0264b5d895312f319b416449458d9a592a4a0c099012e0e64a39923091bb037406d83e113a23b64a8c489d803a00b40a180db02da025404b89ab13d2237444e897902b254aa478c09501364104838860311e23ec244ac09529aa2252498cfa10c063eb244ac09b012a128c04c88949253026c04b86cb121a27ba48dc5c7121b166c2cb4895a086415c7d9922920e5027e04f828781a200748eb409f850e027c06e80db112a243451b8a3b139657a41ee89df076a037400e802f04c624e41208f5504de3d0a486c895050e027c486861b125219044a280dd01b600bcaf483dd04c6252c48d89d51ea9))))) (q (q (q (ReplayFast.packedGroup 6 0xabc9b092691356272c4e28e9f1d6a12ac301826f091a30e22a3c3170dae24641bb804b1d061d8c73c88ff1cd201bc2a3851f0a3a3acc75c81d31271246636b831706fe23fc38886d90db60c5c3348e6926be3a5448c8eb708ca49a44e589c51d6a12ac301848d1b6a2b5c09d8d08923323fc734804b1d0601bc48c85470a3227ac0258e830d821b1c73c836b0a3e14740e88eb31d7224e6264897091ff24644eb404b91ee246436d831700960cfc49d8c7d11fd24b61fe94a491ff0c5c36b804b067e0ddc73482a111fe39448f387470f0206bc47b893b03c6246438886d90cd21a7c75a892d1cf2278c4b485e9030a151c4a88cb10a3206dc656492da3ce1d2c3f787470f0206bc07986d706ee06ec0bb8cb112d2118c2328eb31d6212c49e848ff862e012c19f88f7136d012e47b83171226246436d8c7d11fe27bc18b892d13be275449c8cab258239e474a8e691d4a0824034811510a2012c048876108c611943918eb307fa3ac249cc8ff13de0c5c4ef89d500e623dc36086c706320c44334836b12720084028826305961ab43478db307aa25c24f7c05513d9275649688f712320c6418b8669122620ec4f1492d83c6246418b89d50db631f449649e9899627a24f6c6d926cd27a6bca862d006e117247fc8f7062e244c47f81e312320c6418b86691076278c496c7110dae0dfc9af89611d6e17a44968e9493c7078c38892e913be49a42328961138a3ae42f28e511d6a12ac0d7848d0b9e2e8a4efc6d706fd27760dd851f02c5275e36d8c7c93ab23dc18b8912938312c4b1848ff91fe1b5c18b837f11ee246436086c70db60c5c150836d1276394473c942518fa39a247fc8f70d821b1c18b88ff06da26de934893a91ff1b5c18b837e91ef1b5c18b837f11ee0acc04a88ff12321b6c18c8311062e26dcb7889611d4a478c73c82010d3e27542e4817900821c4475a80fd138217844a994e1096201d475949d58b9205e4020869f095a254c75a49d1804202da4e0c0670bba3ae425989c10e6a46524e0ceb903920454048875f10425d8cb0382db05b20b74bcf8eb31d5e3aec265933a936f1b6c48c88f72de20c5c741896111fe27042e483191d6a060c07c86d90db61a7c8ca873f0fde136c24289b72ac5270647b88ff12321b6c18b869f1d0603e4b788961030624b475b8eb5232a270439f875f0fde27445168eb893a31b5c36d857d25d21464bc98e78938303e4020873513823adc0c4919493831f9439a80f90dae1b6c2be92f5145a05f475c85331cf126de86286031d6123de18b89cb11ee0c6418b82a110ba1b5c36d837f028e26dc4b048f7938203f447f804106320c5c15089cb11ee02943a2873904f6020247bc6d706fe1b6c47b814712c206bc0bc8e83039e39e24ddc3a7165526de0d781ab1d0654b473e48ff936e0c5c47f89ca931f018c21e48ff938226dc4dd82b111fe1b64868898f12320c64188831705421a7c4ea89d1091a271636b89c493a303f436b86db2a3621043a5837f299227424eac0fd0db21b5c36d8063087a1214a8d88410e960dfcba689d192c21fbc0bc84d71cf212b49b449cd81e2546a4e5c6d706fe39424e0c317138127161bf8eb093831b5c1bf8eb4937b017436c86db1379269e24389b50cb626763f387d908ed133e24784ce931f0c4418b898f01f203c473f92c31c91263e4ce89190db21b6c18883170542263c74c8ec31d124b0c1588063134e396c47f95b92a35263e4ce89190db60c5c15089b71356263c7438e55134e21740d794c91cd9263e36b8317131e1b64031824100521b6c15888ff087a121448c831705421a7c4d394c92a36390c01f92f50e7e1fbc26b89c1019622ec72349c18d3e28b426b8e5d095a07644b849bd880a54f24ddc317135526764ce89b7862e0af44d5c6d72d25267618b899d0086246436d869f1356396c72589a725ea1cfc3f78a2d1cba26d472c858d1c8e06e445d94c91c8526d624389ba9357246418b82a10dae5a4c02186db134e4bd442e8737035e1d0ca6494011cdd269e36d8183299225824cec6d7131f0dfc741497f85c225de13a874c92e31b6418c866926824d0c04a950c9233246436d8146929707043ba81949233009c01680330d821b1c36b86c506320c4418b837f12c225c44bb81311cf2246407681d706d63abc13096ab06823a7a48cc97112960c5c36b837f0db2594c74a8eb501fa24624bbc9710dae0c5c1bf86d92ca63a544b0812712fe073c4bb497f9cfa1b6436d8e83034a558c5278231149525de18b831903f925c64a583170dae0dfc4b0831902f2060c73c91e31d0524664a58041095a01dc01a801f0db21b6c334869f12e24bd439f87ef09ae121448c497189961ab24b4c6d72a71258636b837f1cd1254e07e84d926224bd24a8ce951cd224b649685469297007c18c8317127124b636b86db129624b42aa855b1a3924b64a586d7125a56ca4a5c6d90dae252cad985571c0208c462d494b8db21b5c36d85550ab657324a0cdf50c9a314249dc6d706ee38da49cd1d7122524b62ab8d3492534b1426b491f89824a02489c6d706fe38da47fc0370046433a47bc6db028e07f41bf8e83030639a2478c2dd297d238e94695d111bb005422248db91b609d41378f4091b7442c13d8f5291ab0e5c0eb83909197297c5d8813b16c523164628edb04e6) (q (ReplayFast.packedGroup 6 0x3e6a794c2d105463c6c99e92ce9d0f14642918e869e4f07240e281bf1f363e74a098f9e9e4b1f2c6b491c123663ebc791c61308953c8635382f901de078c0888f111f363ea41a8961f195605cc7ce8fa3011e06e403582d31e3a3c7e2a08fb69e3b12cc9894f19871a077c17783e09e2b540414f4f13871a39aa788c10d1f4e29d413982791f463c267d4927d1f4129d60858f9f1f6604347d384631f6a1a9c0bf85d114f629d435a87130bd13c063f487e5251e5d9a77dc06f021a03b277cc1bd05aa2082778c09105b61f3a24ac0c3019612c425784b3096a3ebc7d88fb71f72026c5fb8fe9092a3e9a774c0c30196533408784b1095e12cc25a8fa71f5e3ec47db8fb9092a2fda772c26d1dc33ea41a98fa29dbf1024a594edd9f523b6e1a98f9a9db3111ca5286130c363ee47d18089237d3b5e08187e91dab1a9c4da4ed3836e06ec0dc8f9b1f3a14cc093816e9da34ba47da4ecf83ba05ba761c61b088d3aee08594cd1d9a09dc744c0411c953a1e0ba8f9a9cfb12d47dc4e5d842e3e8472c80889cab3e947d08fa7058a0a8c72a4e598446087c7d2822b021a3e9c16282a308c218344988e5584f22fc2413d1df104d19460e894488b0f0fbc7d4404f87fa12c401286510e46180c7d381030d4e0cec30d8fa305ea013c2228587098e3ec44da94551159161e085806f26d203b47cd81d3104d013e301804f07fa1f343d388ad0b0e3ec2728c27b04f23b343918fa68b0f1f5439f87d31022392c76686510e46131c7d386a70b0e194a725c0fd0101161e30b8fb90c363e8c17a80730faa1cfc94e8025096201b4081941d0b0e3b3408580ed036e07443e782d51f550cee19d84468e473ea47248fb508ca3eb49af8fa1009e194403780251fd23edc17583fd021612c403683ef064a51240e681cf1f3a3e6c04781190a4611143e687a70e4622b41068fb111ca3e92328ce491f6a11947d683fd1f720c2430b94a50d423e9c3e9935f102224c432886ff25ba3ea2724c43f0aa6119c02b91d89c8f040c35384d89c1f3ed42328fac8b0f184c0478f9d01263ec40488fa51c860c2430d8fb91f4658fc9068587139d37d6151826b060d35c61a98fa886770cec3294d6f8da61b2c72186130c2e10347d74d69869e3ea26acc40107fe3ebc2308fac9aaf0244af74d539f4a52747ce4d518c4212fc94e92af088e005cac44cad82060b84138890a9873074c7db4c1581fe06fc14d4ac395863e9494c87930f7e1a1c32d8ba38b1a3ec2561c4c903be01bca5e838d02163e7c0dd940f1f352ab630c827325321e4c3df8ac30cb62ab47d84ac3a7622aee25a8fb285371a8c30c8273155e0244047800f1f4a3e748f9838d05de0a8414d4aaf85a601ac98492a50412084415096291f4925fe30c8a4912fd2ab61398a9694773e7c0dc81bf14752a5e5568a971f552ab60e581c3147728ec7db4a979f660c247d7840b00ea186406581b7004a0b4c7218a971f3a07040e28f9b1f6e15042c4857f17ee05bc0b9801f067e309412c879313161fbc24292f6952f16347db81c91f3629beb0f8fa890933ecc30982d31492009403b82f91c861d3425884b509663ebc7dc8fb700ea12547cf811123be3eac4248f9b03ba29ba524c003001e4fa224ac61303a6132403a862d1f460b4c1398025149203b47d9810b1d9a2a1424a8fb0950b024c257874c94df114c22c802504e6188c309807514820cfc6b992770e6a020401d816f0256309224ac45902161324948849508e129263168fa304e60b4c30982f11f4a0244108929926121e4c3f781d3099211642e385c91f661a9c25784db1f62291624288b4892b100cb70857f1c861252520c1752aea04a49fa4a3f9f36534c9984a3b8b1a3e7251bca2f1f5128cea858fa48faf09dc7d0430985ae1a9408184b100da1f5c51b94a304fa09cc13c8ecd1f523e8c7d0936124fa3e7c7d581bd061252941fd8011080247249908fb10b9e121451943098fae28dca5182791f4209f47668fa926c23e7c1398fa324fa3eac0de86a502060b5c18482a1096201b494e87cf012248347d24a37946e09f413982791d9a3ea47d18fa126c249f47cf83e51f5528de3eb82d70d4a040cb0147d78c2e0b5c352810309621e843ce87a5253a1f5c3f794a508961a2c97b84d907f610042d484851f6228ceb708fb6946312c47d94a2f836e28bc7cf937b024e05cc7ce81c31f560facb9294d0945f06e44b18f9c945709bc9af8fa0907b0b8c25a87170396172c345883d0f8a16ca514c68b298e1f1441e4a258d423eca50ec5d10b9643a250aca5714b615845324a0d8aca159c6e54a039ab2360c1d88d6c93e335a46d583b11afd27be4f78d57078235c24f7c3b9076a354229acd5907720ed46a9452d8a6a14b436a49e38a7214fc91f49df91422b0c56948a191422aea4ebd0f91e62060484849d5982a35ba4e2c181030e06247fd49b781f24aaa4b8c289257a55ea4b4c96905520a8c7e049699f760a9484e49518fee2bba49dc93b12a22d0409d8b3692a304dc09c8c7e92772a14526813d150124e654b8abd07462a5248cc91920fa122c7d94919891a121c7d848ff81fa4e4c4da48f782fa058a2a3c10100d205fc2e884d90fd21f943f5928f10421e0493c83b71309012e18b88f71226012c38886d90dae0c5c334891906ee3a0c2a3896908ca) (ReplayFast.packedGroup 6 0x25267db84c112920cfc4238fa125023e0e65580911f4925267d58fb70e2e130407c81b725261ef440a92ed0c2654144a492811f413dce07c83e504fa493c1e34f6f81ce18b49a24f6b81f2148c25e94171f653d96158832083c33b640db8ecd011e07847d78617097e1c9c7b1827b042e3e820f0c1e3029e06440f0808f1db203a47668e431eca00dc10b89e31f42117413d862f250248fc25d85891f613d9676c8ecd15763d8e08c808f036e039c3a84ed981d2035407380e11d9a030416e82e305ae3e947d58fa7043e55440ed81d71f3e3e6c7ce817d1ca23e84020827b2652395619f82609ca3211c1ea94da955b01d401280ed297a0bcc1748fa51f463e9c04882111eca03ec55695909c930b8413a84ad0992130c3458fb71f663ec407e8a850b5a13624c2c0fd11d1247e0e881df1f3e247c7db4827a3ae3b32017c21f1f4a085c7d0802f005226143168653104e3eba4c2c21f1f4a085c7d08519006e00bc0148bf31f5e148c28f8fb71f6a13348ef898525220442707c21f1f4a085c7d08519006e00bc01482dd1f722b248ef8fb70a463ebc3168bf389961172564c2dd1f720b447d38653130928a60ed817484af09d430d825692e332ac7d248f1898a3eda455c1c71de1151e08682e704c6475c7cd804f1f3e3d04011803b00aa015c49896d71f520d3c7d58fad1f66013c7cf810d05ce151c2318faf09620ff476c87cd0fa21e9c3e2841f090a2464b708fb70b9e148c2d845479f663e7c01280731f6a119c2e8817f0c5a115c57e88ab1f7203b42f384b50d4207642a38f9c90f3098401981709027392c13d8fa11f520d4c4234689821e4da2140c4af07fe11da027c281009e25c47d74281809e3ebc9b08fa11ca23eca027c723009e3ea49b08fa108c609e47d382af07de0d543d9837e809f013c3918d710ec5013e391806f0216013c7db81d3004a132407682f51f724ce47d386a310f23e949b08fa1058a0a8c3598bf2809f3e6c7248a290c261c8c7b58fab1f721c5c0e3804f1f6a147456482811026383a140c7232a163e947248fb909823dac7d58717102a0a042618fb31f621a844784281902a1ef4391950b1f4a02447248fb909823dac7d5871705c6071c03480250216397499c82651f4e0cfc351931b0d120a04b7d8fb29c931c8c72e979494533ee426087231ed63eac38b82e31f36071c0278fb50a3a3ecc3508a289c1f531c7d94ac98e46039c72e826308b23152391cfa302161c8c7dc8e0f1f4e4d7c8eb8fa100ae09bc4988a251591383e7078faf0d4609cc9b084611f4224c456447239f461c8c7d382731c1e3ebc7b18fa526c211847d08931058a3ecc1518e550d4e18443328bf29c1f09cc4b8c04f1c923ed2027d3611f66118c7d0804f1f5d1c8e4b88fb308c61c8c7d7497185d63e8c012810b1ede25c41f783ed06ce5a8c70749719ede0cfc7da806f004a3fa47db82eb0216487c1508fb30e463ebc2658f6326763bec9b48fa51f5607347cd82111f3a14744b84f6f9f6a01bc0128fe91f6e0bac3b18f9b0a3a161c90f82a11f661c8c7d784cb1ec64cec77d8fa51f560734108834112e23e72707c06f06ce073c8ec801d003e3fa4861816e809f013c7248e0e9ed73ea4179834f2b2647627b4c3ff11593d8e265810b00de0264aa882f11f5603b49b482df03a607347cd8fb7068252dc7b4876724b23d8c105826f04a53da69ec8f6788c63ed27b2c0250c3618647d793591f713d8e9b08fa09ec3184c7accfb31eab0bb47d2809105ce3e9c17a8fb900d20b3c08184b50d4a1d5c3a787bf0ee21a1c345865b0e2e3ec47db858d1f3a52dc7a8c38703313d3e0e3806906823d1c3e792a9255e004c12d4f47801a003cadd4f438d4a52127a0c1bb037a3b4e7cd835f1f55194e048862d1f5e01b407780d901aa035c06886531d9a042c77d8fb31f3e3e9c25886a705a20a8c13c92a5060e06fc3d28fb70fde3b4c4e08fb48ca703bc020827b01021cd439e86530f463e9c16882a3060e3b963538fb28ca73ecc32984b1096a3ebc3168fb88ca7043c7cf8fb301de036406a875f0f96010430980911c86194c7d794291086392c28c80150e761e0477280c905b60b747d58fb90c4a18ac79f8f9b02fa148c0ae8fb7067e25942e383e30b9207da79fc35f02ea3cf609497569dcb019c94088211f3606e40de8f9d1f560d7ca4f4653821e3e7c7d980411c96184c11587350e7a1cfc93b88110fde3b947d1862d1f7209ec350865329ea24c4799c45f1f693b9610682d904da0952520c10d1d9a01047d980ef01aa390c06684af096212cc25a8fb11f5e3edc7dc854117ee2904316833f1dca3e8c1298f31a4c202024c2c10d1d9a043c7cf8fb301de035c7988fa3130a3ccc131498581de04347668fb3021e3e7c7988fa301ae3cf47d7898504c53cf60878f9f021a3b340be81bb0122019c7d980ef01b20354a0b8523232a14647db87350e7e1ce441087ef1de20b747d58fb9273a1a7c79dd3330b8d2616077810d1d9a3ecc0878f9f1e623e8c1108223006e05f40dd806701b2390c22e852d0a323ed48ca85d10e6a1cec39c875f0f023bc40b189851f560cfc1f197249e67390c25784b109663ec47d78fb713c62fda798c09102fa06ec16c826d27ca4a04ae0833f096612d47d48fab1f6e3ee4797c3e912c93cb60be8f2b82da))) (q (ReplayFast.packedGroup 6 0x5fc0178fa313ba022461c4e518a9e3ee26b7c1d103b63e7c0be8f9a92ff09d4170897e90f300bc7d181b703ba077c0e98f9b10f23eaa61cc3411f5529b614f88ad8702066243cd6491f3d1ed638986b48a5b03fc07d833b9f3e013c7664089836e076c0eb81df1f3652dcb028fb6805f00bc0448ecd1ae23dca044c02f01ce390c04482230a5a3ee47d4835304ce21e431592ac8113022401781cf1f3e03e403381dd1f6e076c7d58f6f036e01f439c833b19563e9477883c789663eca19dcd71005d022601780e701c2036c721804100863e847d6821704c6098437c835d02ce3b7a017c02f1ee622b47dc8f6f01aa0f1c7d7861701120cea1e3cf73115a3ee47cd806901ce397413185470df2189c7d386a31f523ee416b804f1f3e03fc19f8f6f036e390c1a7834b1f561b541f28a270f3a1ed4a1a83c71f621c5c76c41e19ad23eaa017c8ad1f723e6c7668223005e0782498d1eb0e764c0a456cf9b1ede03540738a6d04c609846b797950c260cfc7d7833b1d9a05f47cf8fa9039a074c0e88f9d296e3edc7d588ad06510cee8eb854700aa015c7d38fad12620ff47d986a709620cea536c0d50042475c7668e511f3e29b461c4e51805e3e6a536c2171f42010410f8fa501223dbc0db8f9f03a23eac16d8fb301fa247e25988e8915b1d843b492a10faa22b41048217043e3e847d2828905420a8ca7d8fa6915b098cbca86131f5e088625e868a83c33e7c0e88fab03a63edc0e68f9d1ede039c0f0826304c235bc309833f1f7249e426082e30ece3d8c3de881501f6247a0f0cf9f03a23eac0e68f9d1ede088410f8a6d1f4900be7668f6f01f205f44568fb91ade085c7d0804100fa1cd43af81e1036e075c01794b702bd22b6766817d01f23dbc0db8abb115a3e1c001800500824a247d082d705ba07847d38e511f493e1e0be8f6f115a03e40db8f8700fa0034a834f878446019c7b781b701f222b4994927f1f3a0b8c0eb8faa9ee7039c130808981aa02227b7cf6f1f3603540738f731d9a475c0108d7104c13dce7b78f9b01ce3ea47b5835312a93dbe0738f87067e3dcc7668f6f044605f47dc8f9f1ed607340e98217268a52dc7db97950c263ebc1948523097a1da43ea844a9f0f035407382610042085c8eb8f6b1d993dce7b980d504ba053c2a38fa704f24e447d04f7381aa039c04482629edf3b340db80e704f609f47d08fa91f4e25541a9834f067e3e6c7d581e11f3e0734a7d8f9d296e0ac493c8fa50ec20e1c78dc771033135be07382632f2a3ebc130833f0c2606dc06a8f1b1ede3dcc7db84bd1ae23e6c2918d6e9ee707740ef81d31f3607847cf4f6fa3ae119402a96d7126229da78dd7951f5e039c1318fb504c20cfc30980d51ede3c6c7db81dd03a63e6c7cf81e10a3e27748eb876900ae1f54b208fac9e375e547d780e704c212f428d8f1b14e605ac7cd4f6f9f6a076c0ef8f9b0a923edc28e8a7294db0e645364f6b84f63e8278dc51d036e039c13182612f2a184c19f8faf1adf058c3b487d50d1507967da80d501ce14b4766804f1f3e475c0bf80211f363ea40f28fa306a609820f2cfb50a5a3b340278f9f02fe3e6c0ea8f9d011e03548eb80551f42015c0db82df041624c41378d6f2612079459596d7165935be2968ecd1f6a013c7cf817f1f3607547ce82df00d6023c2e681b701d2184c7d9810123923c747d389498d3e153a41ec0d503ba3edc0e78f9f03b63eac0c48ecd01ce475c0108fb30d4220f4309861904c63e8a296cfb529a606240e78f9e844714b47cf81cf29a6088c7d4452d83123ea47da8223957619c407389491f4614b47cd835304c2099c43c82230a6e5a124a4c61904ea0b840db89491f36073c7cf80f912fd252617081b702fa3e7c0e681d303a23e747db8fab011e0d0412c928b0f1e1e4c07d87bb0f7e247e9768fa68a5b05f47cf8fa9029e534c034852d01fa3eca345c523089514b60e88fab05c6074c7db84c1039a3e7404781b70eae1efc0e88fab05c6074c7db871709820354073852d0d161a7c35191cf1f4d14b607480e71c86184c30b8263141e45847d782230a5a35ba456c33f01aa039c1308cab042e3e947d0809105ba22b448f80891d9922b619f80e704c2008406a91d703c33b3407c81b701ce038406d8e4303c23ee44a488ad04f63e847d4821712aa54147b7835506960cfc3128faf0daa3dac7db81d9296e54247d684f31dbd22b64a481e11f723b3407c8fab036e039c0338e43115a0cfc4238fa10082274c1308cab00fa184c315862d1f4a1ce491f8faf1de250b425e8fb11db316247db48ad83c23ee476680f9036e3b647d08041265201f47ce87350e6e07643af87a71f6e23dc0ae85190a46147400a8faf1f6a18b422f8bf71f5a3ec44568fb29db307847dc8ecd01f23dbc7d78f6b26063edc39a81d90ebe4c647ce494983c23ee476680f91f5606dc07480e71f4e0b541f2827d12920cfc94987a306161a7c34c49499d9a3eac1f282d501f225547d08f1b05420a8c7d2821f0531078676680f91f5606dc0738ed903c23e740ec8fb70e2e25247d386a304fa3dcc513833f0f42255439c90871f41252676680f903c23e740ec8fb709823b640db80e701c2036c0338e43129209ec7d08fa9042e25547b59505067e0d541a58faf0c4e1b540978edf1f5a4bcca8497650e69) (q (ReplayFast.packedGroup 6 0xebc4f38fa300d6023c0948365022600cc7c48fa5070e2aec067877503313e261c9829e93cf35c44f3462f8c4e18bc36a4a3787020a7a393ce431f2a3ee425f8613011e28dc3934ec38066098a4f3c03304c10d9676182cf0066098476183651f720b8c0f046539f1205921b2cec3059e044c0198653099613342638faf1f6e3ec44f38269067e0d947cd852306523e268f6887686cb00cc76182cf13ce09a4721812702560d941af8fab2f2e3e224f3c65309963ebc2638fb1080213347db8ec3019a044c01a801f004e00b47218613088e1f343b889e707025ae4a058f95025e3e724f3c6530c26131c7d884cd1f6e132c7d78ec3059e044c0198013053e3e9416d8fab07c2279c19f8fc1a84e3e6a329cec3059e009c0168033002603b47e0829f1f4a0b6c7d582630ca63c227e0c02d059e009c7618035003e00cc72196b909e63eee1318f958c4a5de2761c2cf004e00b401980131f460b8416982d91f723e9c7d28ec305324d0434c4ec39f460b647d282cf00660a7c1708fb9098e3ec42658faf080213347db82d91f4a0b7c7d580cd02260e041c68f9d28161dcc94e8ec28d2b0b3c2d380132c3e0d449288f9d02e6044c28c85371f5e1a547d888770f9a1dc47c8d40b07020f8234ad251006a004c1a881732c3e0b3c7c88fa707d21a527c8c2d729e23ee2728cecd0b963e447d3833b1ca246549818fa104ea54147d14e51898612cc19d873f0fde136434f86a11ca13e4676685cb09660cec8d58f8fa622391a537c1c9038a072c7cd8f9d14de3eaa7c6c01302dd26760b78f9a923312d47d889191ade196c1ff899c9c9306fc78e47bf8c320b8413a82550f261fbc3df8e489f17196c7d24f8985b63e927c3c1c70e7201a419d8ef11f4a1cd43e5814f001a005441082df05aa3e8c7d38f871d9a542c309862d10863eba7c3c21f0a8e32aa519c1c700d20cec0be8f6f1ee61cd439c87cb0ebe23dc0ae8519001a00547b38fb913d23ebc25888431de2184c5194f7386764bd27b7c1c700d20cec0018009000a01040ae8fa10ed24a3ca8287d50c26210c7d7862d1f723d9e25a82e30f9d063e138818e9ec73ebc30b8faf07fa12c4223929d0fd21a8451645879f5a3ebc1fe84b100da026c19d8013098a3d8c7dc85871f3e11ac037810d1df64ce49a182e91f463e947d58621037a5e3477845878026013c08784690bba161c1024f63898a004c1758efb08d50d5e3ea8fad0676004c72180c71f5e12c44e0889127764ef43528f9b0a32146c2428fb91f6e55a40b7900f1f520cd40958356818f174419d86a7018d35be19d8fb1123212bc26a4c398996004c17580251df525de17b894b802621e61f483de907b03e4391c18925e9088e16e975e83cb024415192a4835357442224089896a0222017c013059e0b5c0174089837601a419d85d10d423c0426c402f9df63e9a009cfb3067600bc7d1801309663edc0448ecd04ea21e2044c0891f5e3d9c0178fa31f66004c2598fb703be3eac0ee8f9b0682074c7cf81d9296e02247d784af1f620cec2e8817f281240243b4894b0fde1a7c063ca4509b5004e7d9833b0e463e7c41e8ecd00263eac0ed81d703be3e6c7ce94b71f6e031c0f28fb503524b2a0f2c83d1d9a02242318fae818f02247d7817f1ecd004e7d9833b044620f476680c70e463e7c0448faf005e3e8c03581b705be033c3c080131f3607747db85cf1e3a1a7c4a581f708c607924a5c0d501ce0f8c1f283251f4d07967da81dd03ca3eda009c02f1f4601ac7d9833b018e06dc16f87cf255e02247d7834104b6004c231928910cf05fc7da40c79f660cec0448faf005e3e8c04780c71f3a07540eb81d91f363eac7db8f4f0a3a3d9a41ec7231f3e3ecc19d802f1f4620f40478003001a3e740ea81d71f363eac0be9645281120f63918f9f1f660cec111802f1f4606dc13a874d05be3eac0ed81d71ade3e6c7ce94b726061cec0d4894a8e473ecc19d8223005e3e8c0db8723039a07447668f9d1f56023c16f8976867703f4080833a8447184c0178fa301d2039c30c82228d3b0864158829884471a747dc40899f6600bc7d1806b036e03a407384b101123e6c0ed81d503ba073c7d58f9d1f6e3e7c16f808f020220f47668f1d0d3e088c7dc88670c261a6a433c2750e41088e7d9883d1d9a00bc7d1806b01123e6c0e78f9f020212c40ea8f9d011e06dc0ed8fab05be1f3c39c929d0446188497a8009088d20f67d984b101123e6c0ea8f9d011e06dc0178fa300d6073c7cf810103b63eac16f87cf253a07747db80e901ce3c7434f8ed91f6a146c22593ad0c261a6c7dc41e583ca20f47dc40899f6612c40178fa300d606dc0448fb510ce3e7c0808c390a463edc0ef81d91f563e74a5b82df0682023c3e79289253a05f47668ed988ca4df47d64c399f66219c7cf8101096200bc7d1806b036e30e47d581d71f3a023c76c930f1db23ecc4338f9f18723eac0ef8fb70b9e12c4080802f1f4603a417082d91f723e94225929d0fd2136434f95849db300bc30d8fa298733ecc4338f9f096204040178fa305be186c7a748679f6612c40178fa30e4607340e981d11d9a3e747db8fab01fa148c43340899f6612c40178fa30a3e02247cf8723039a07447668f9d1f5603f443340899f6606dc08085d102fe02244eed28f0efe32c41d381f68113) (ReplayFast.packedGroup 6 0x44c01680330026071c1468fa707923e8c17385af26723bec0878ecd1f3e05f434692890f332aec7dc862d04c51a3617380331ca916be1468fa707923e8c173807b1f36071c048806906ca00cc25684c90986132c06787551f6e3ec47dc87bb102a196c98d8717067e1a343098268879301ec7cd81c7012201a41b28341079212b426484cb019e3edc7dc87bb26350f2603d8f9b068208441468fa7038e02440348365022600d4013802d0026242c3cc87b90f9e0a3c1e486831f720bac61c80ed1d9a0e660878f9f02fa3f44932428d80f63e6c0e3809100d20d9408980350b5e3ec41468fa306820e6448587cf095e3eca1ccc4ad0992132ca7f8fb70f363ee2146c3991f3a04bc096807b1f36071c03480331c8618bc14680eb095a1324265826929fe3edc7dc833f0f371ef498d428d9c860e647ce812d025e18bc2d78fb1012200d4019845d0f36146425d828d1f720cfc4b345af87323e74097812d012200d40198e43098616bc7d1862f08ba1e6c28c8791051b01ec7cd81c706ca044cab987610ece47ac95087bd0e760f141e494211f3e013c766891b051e0a3400382fd0101246e34194631f7116be26183991f3a01ec7cd81c7012201a41b28113006a08441a0890b0f321ee43e792cf078a0f2417e858d268e3edc3c785af23d655ca485d28f255e05949cb9576873301ec7cd81c702260e640cc479b80f63e6c0e38365022600d4019845d0a324aa43c8c33f04c90e6603d8f9b038e024403483650ee61dd494780cf070a3e8c1cc82f50afd1ddea0e8ecc873312b403d8f9b006a00cc1cc862d0aff2aec7dc439984d2117419f85192af50e163bb87bd0f361dcc957821106820a2412982fd271901ee1b28113006a049c7ce808f070a15fc03d8fb905d60bdc17882f51f4e3eac7d28fa30a5a0e1c03583990f223ebc7e48fb71f9a3ec4a0584b924e91e461c2807b1f720bd47d1879105e23e941088365003e035c1758fa7104e186c12a482784e2209a3c8c38500f63ee40938f9d05ee3eac1788fa5070e15fc08987279e361e2a1ccc38500f63ee417a8fa305e23e9410882eb1f4e0bdc7d581271f3a0d9430982731ea21e4412a407b870a1c9c7d382e505ce3e947d1890b0f1601ec3099299145609d4766407b92161e2c1c287271f4e0b9c7d1806b024e3e741748fab05ca3e941c3821102520e642bf808f06ca3f143a7891b1f5e1884ac48a2b1d9a01ec560491b870a1c9c7d382e71f46049c7ce82e91f560b947d2838702520e64075803508ba47fc7db87170c32360a485c1271f3a0e143938fa705d23eac1728fa5070e15fc0898f1a8e4f0e14075812b025200d40198e4312163e8c3938faf0c5e11740b482648e4f242c7d1852d12363b3413e8fa9024e3e74094812b06ca00cc1a9872704c9246e1c280d7279d242e139852d0afe0e140938f9d011e0d944858fb70982246c7668619009e3e7c035852d0eaa1e8c6ab8fa505de279c7d54a6d86123eca48dc57f12fd242e55d806b0a5a15fc0938f9d011e0d943aa87a312163eac48d8ecd009e3e7c4f3c6a3144d246e2bf806b024e3e7404783650f9e0e140758035123635447d7491b8a821174309874c921714b414d457f870a03ac06b81271f3a0d94013802d017e032c0e281b903863edc7cf8fab23be013c99d82f31f723b347d38fa304e215fc4858fae8aff004c5564385805a279c7d183851fb215fc7dc891b1f6229b47cf86891f4e2a5c016802700260e140768a6d1f3e53342bf8fb90d123e9c35284b51fb203bc7c48fab13ce3e8c0938f9d011e3f745574a6d8afe3ee455d81271f3a06e47ee8fd9005a009c009838501da03bc4f38fa300d6023c1b281130066033c3ba8d5714da3e927eec57f1f72279c30c8fa29f23013c4858ecc923715fc7dc84bb005a009c009838501da03bc7c48fab13ce3e8c03581271f3a023c094836502263f747d7891b02d247fc1f08fb70702071493a940a92373f747d7857f1f7212ec2398fd9005a009c009838501da03bc7c48fab13ce3e8c0938f9d02560d94089803508ba184c7c8891b1f6d3f762bf8fb913ce3e8c3108fdc8aff0e147c48fab025604a409380351c86569434c861327ea3ebc7ee8fb11f9e226c2bf87149fbb3f64016802700260e1407680ef13ce3e8c0938f9d06ca12dc54181b91f3e013c3908ecc9f2301ac04781c52516033c19f87751f213f66016838513ce3f0e7e88fa2945f0d447d443859f123eac4f38fa3024e04a47e38a2f070a09cc7d38fa9072e4f321c2c12702560e147d784c9098616621c2c9e71f463f1c5178fa5095a01ac0938f9d011e0d940898fc31f7213347db81c5019e1dd41c2940a9f87084425681271f3a0d94ac486210f26355c3ea81c51f863edc20084c51f6128be7c48fab1fb23ea41a88a2e9fb312b44f38fa300d6049c7ce808f06ca033c3ba8113006629b27e1c4ad088d3e267e18775024e3e741d7812900663e247a8c1c302263d427e8c01304e609d47d38efb1d993f3e241859f0b253f36a788bf29f9315045f94fc39f863f1c0938f9d0386279c7d1806b011e04ac09483651c86033c1e38fb71f6612c42578faf1f6215049fa8bf69f873f0c7e3c33b1f653e267c48fa490d714642a0886b1f6d3f160948127098212fc25d8fb71f5e3ec48ff8bf69f873ee40938f9d0386)))) (q (q (ReplayFast.packedGroup 6 0x3e922d7c08914623eba1c2c4ef1f72030c7d1807b1f3607041b2811305ee0bc47d58fa5070e0e140cc44ef81123ebc2d784ef01123ebc0618fa300f63e6c0e0811305ca0ba47d28fab070e0d04393886489df3f1c0448faf09de16be5368fa689df01ec7cd80c31f4616bc7d483411f5613bc4a545af81123ebc25f807b1f3607041b2808f00d21d5c3ea875524b2030c7d1862104b513be0448faf097e030c7d1862100f63e6c0e0808f00d20d9419f8fc70eaa1d5c92c87d504b74ecc12d40c38066030c277852d2c323e9a277c191018613bc01985af05da0bcc1738fa51f563e9c3c881608b5f030c76144ef81123ebc03d8033097e3ee417a8269066a04c6279813087af0bcc146cd6904c1031e0448faf00f63e6c04781c102260d94954851f1f6a148c7db80690eaa1ef4a0d80c7078905860448faf00f63e6c04781c102260d94954851f1f6a148c7db80690eaa1ef41c3938d2836031e1f193751f3d030e03d80890322030c17a8625006a007c013802d0066390c2798c2504c1030ebc0809f0c621b3c0984089818e3b34044861302c20cfc03d8f9b06ca009c016828d1f460d047d58fa9018602fc0e481bb038205547db8f9f1f3a13241f5949d26763e947d3821104e2095493b87352605030e03d8f9b02c20a347d18fa906823eac0638ecd01860224309833f06ca004c1eb84ef0aff21e47d344ef818e3b3406180890c260d94296827114921d321ebc2e905de3e9c7d2852d04e2355a146c0c71d9a030c0448161067e01ec7cd8069006618b49608cab04c23ee47d38fa505e61a8c296827d1f56071c14694ff07621e8c7bb40c78112184c0b0833f00f63e6c019804f1f3e06ec1eb80c71f550f5e03d8f9b009e3e7c0dd80c30112009c016801308ae3c447d980ed06760bdc17482f31f723e9c14d8fa281870f5c0618faa87af032c044861302c20cfc03d8f9b0066031e1a08fa31eb20982061c0c31d9a12b403d8f9b004e00b40098f1101da0bdc2bf40c3895a02240b0833f00f63e6c01a801f004e00b401980131c86031c061817d15763ea47cf8fb912ce18a43118fa306823eac17b83eb01da0f5cb2c8ee8818f12b40b0833f005a00cc00980c701ae09f413a8fa726723e8a063c261018d030e27780c3260513be03b80cb095a058419f807b1f36044c01387350ebe49dc0af85191f6612bc25a84b3092a3ec47dc8fb70f323e8c1a0827509de3eac7d48f2f022113be044861302c201ec7cd802700260d0494c8fab297a3e92044c0891f650d5e8ef8866811300d41ab845d02c20cfc03d8f9b06ca009c01684ef1f6e14c40448ecd29a616bc0dd81c703823e7c7d58f9d26763e9c78c861d1f491d9602188ff17451876766833b23561a9c13e873d0f46580c95d45af806a0d5c22e84ef1f6e14c403d80891d9a534c19d85191f360d94089815f0b5e53048f58fb10e761e6498180c784ea3e8a044c03506ae11742778fb70a623ed428c807b1f360d94089804f08c21d947cf8fad03761744044815f1f721da461c87ef1f4e031c6b744ef867600d41ab845d09de146403d8f9b00d20d9408985a7039212cc2d78ecd009e118c3b28f9f1f6a152c2f3928d1e0228b42e686f311ea190c51145af806a0d5c22e851900f63e6c1b281130c3a057c2d7928c8c3b058419f807b1f3605f47d48f9f0c3a3e8c1a0938f1f55246e1c68fa48c3b00cc132435782c20cfc03d8f9b06ca044c01980eb095a132426184cb04d23edc7d88fb31f723e8c0e4809306760d5c30e928c8f7305f47cf461d9f361d944bf8ecc86af3ecc19d807b1f3601a425684c91f6e07241b284c31f62024c410873502c2056428e8fb508be118c7d692f31d99058603d8f9b00d20d940898161095a132426184cb1f6e3ec47d98fb90392024c19d875725521fbc28e8fb508be3eb435089b482c301ec0b091eb0e760d5c76687b91f4618747d387bb29a6117c485d41d1f591eee29691aa8f3301ec01984b509663ee47db8967066a16342c481308c3b00cc30e82e70f311ee61ab8ecd02c247ac39d876724b20d941e487b91f4e030c30e435782c21da43f7804f08c2118c7cf8fb31f5a3ed42e88d6f06ae3e9c30e8c391cf91ee61b2827502cb059404043c984e2063c0b2c00704a5058603d8f9b006a004c72187b91f56059405f80cb039206ec0e0861d1f6e3e7c7ce8fa7009e04b40978ecd07923e8c138816108ba1eec9fa94cd10cf2ab47dc416180f63e6c08985190a62534c0b047bb8c3a3e9c1b280350026390c22e861327ea09647dc87930d4a1fbc79d43c985e60f220b2c7b91f5601ec7cd8365022600d4013802d02ca057428c876508ba3b3430994d302fa117c7cf8fa91f5a3ecc99d8043067612547d3879b0d4e09f47d188e90c5a0d3c35989b88f7301ec7cd8365022600d401381c72ae6057428c845d0c261d9476694d302fa117c7cf8fad1f661254021833b0c3a1e6c7d38fa30d4e09f431688e90d6624fa3cdc27514924a2a3b2c04f08c6219c7cf461d80f63e6c0348365022600d430e82e705d20b947d18fab1f4a071c048890b1f8e1f3a346c7652aed187603d8f9b06ca044c013802d002603b477d80ef021e3b347cf817d0376057494485afa3d6000c30e43c980f63e6c0198e43039207047db8f9d0b1604b43178262851b024403d8f9b06ca) (q (ReplayFast.packedGroup 6 0x71c7d5468d867600dc1fd840308163eb47d884af2a1646fc7d28fb90d4a269a343c4c908be14c47d6845d17ee010c0188fb10c423e9c13e86a711fd18860098547267116be1c094208aff05f476e4547acaa043c7cf8fb308f73ea419f8353069e3e6c5198faa88f30104077883d01023e7c13b810f1f4d113603d80130a32147c7cd835f02e90f869288fa886cb09c4169852d00f6004c39c92af26060f24a69828d867e05b212dc2710a5a212212ccf9b038e28fa122d4e91f3902260de808883c301ec00993b882c301ec009886b02dd031e173828c818706fca79408987ca07da03dc0891f5e030c7ce807b097a12dc5d18fb680f73ecc063807b1f3d031e0448faf03c23e8c0168027018e3ee41f08fb71fd23e9c0b0804f1d9a186c23c4161818e3ee40f08fa307c23edc013802d00f63e7c0278fe91d9a09c47d3407b84b205847e3824503c23e8c0448faf00f63e6c0348365022606eca0b928d0f9e3b340bf929d0b5d031e7e3824501123ebc03d8f9b003e096c7d38fb3018e3e7ca0b91fd1d99031e063825907c23edc013825b1f4e091403d8f9b03c23e8c7e3836501123ebc3108f4f1f5600b402794e107da043c76684c528620c949d6826d1f621a7c3e98fa1102a0ac47c58686818f02247d781e11f4618847e3824500f63e6c1b280c703763e447cf425b81123ebc0f08fa30c423f1c122807b1f360d9413980c703763e7c0278ecd195a3eca12cc24503c23e8c1f08fb701863e7403d8f9b06ca044c2c68fb101263f1c12c8fb905ee3eac0e3932c84b33f1c0618f9d07c23edc2c68fb1048a07847d180891f5e01ec7cd83650c423d3c23d8fab0cb60bbc7d242459f8e02247d7807b1f36147c7da851903c23e8c1f08fb7004e00b412281bb038e3e7c7d5804f0bba1c9c7668fb904b23ecc6568fa729c20fb4ac0425981d64a42122c1e11f4602247d782591f56091417482ef05ee3e9c7d28fb90122084431082732b21091634681e11f4609147d4833f04b23eac0448faf0026186c12d82730afd096e0f08fa301863e7403d8f9b00d20d940198d5726123e94105838d241e52747d094db05420f8c9268fa6848b02247d781e1048a3e8a12cc0891f5e01ec7cd81e11f460d04122c24502c2186c03d8f9b06ca01a43e792af253a07847d1808904b63eba122c3e11f6e030c7ce844d048a3e9c06b81e11f4601ec7cd806906ca007c3e792af04b23ee41788fa5104e4d1a12cc0891f5e0d94310827304b109160f08fa301123ebc03d8f9b00d20d9417582e51f723e943108091048a55da0f0c3e11f6e07841768fa505ea3ee4048836505ce3e9c296807b1f3601a41798fab038e1d5c3ef80c31f3a02247d7858d14323ec20f0c54701123ebc03d8f9b022600cc761861308961f448f58261067e55cc0f045479f660f847db80c31f3a02247d7807b1f360d94019874d02ae1d447dc85471d9a16347d884ef25e11d460618f9d025e04b40198e431f751d367d98fc701863e74097812d00f63e6c1b281130066390c3a68ecd009e3e7c0dd85471f723e540b08269067e4a222a3c0891f5e01ec01982610a8e0c247d3474d80f63e6c7e38365022600cc3468751038e3eac019828c8e4f1334948468d87c23edc0618f9d089b024c5d143e180660f847d1844d05e639541f08fa3089a01ec7cd81c901123ebc29180c31f3a0d940898fc72552024430ecf131f4911367e3844c89df184c131444d9f5602247d7811300f63e6c2268329251e0f847d181c90a4601a41b292a91de23e941768160889b0f847d1833f00f63e6c0e4803304ca3d8413043e180f63e6c226834107c23eaa226c0891f5e11347dc862100f63e6c0e4852306ca044c7e38f4725510f861f08fa701123ebc2268fb90c4213bc009833f10f23ea2277c0891f5e01ec7cd811305ca0ba47d28fab06821a34194444d87c23e9c03d8f9b039202247d7852306ca044c00982eb1f8e0584954844d06823e7c7d583ed289105860618f9d006602440b08fa4889b0f847d38fc700f63e6c0e480891f5e148c1b28113251a4aa47cc833f068225dc7d543e180f63e6c0e480891f5e148c0348365022614b41f08ecd009e3e7c2778fb9089a4a343ab817f0faa16be76c8fb4889b00cc0488fa5089a46a2277c52d00f63e6c0e480891f5e148c1b2862104e6031a226c0c31f3a02247d7807b1f36044c1c0838d1f560d04194937328410f86296807b1f3607240448faf0a460d9413883858c36031a0b0c1a1053d031ea1b8a470899030e0448faf1462031c7d584ef1f4e0e14009852d00f63e6c0e0808f00d20d94089874f0ee2030c19f88ad07c1030e04780c31f4601ec7cd81c109de3e9c29681610c260d94139928a818f13bc7d380c31f4601ec7cd8341018d13be2778fb901863e8c03d8f9b0382023c0448faf06ca044c013802d00260bac7e385af01da3bec0878ecd1f3e3ecc0be84b11f523ce49448fb7067e0d047978faa8b5f13bc7dc807b1f36070404780891f5e01a41b284ad098e13343ab8fb11f6e1f5430e416189de3ee403d8f9b0382023c0448faf00d20d947d3852d0b5e1d5c3ea8161098e13347d88fb70c3b1004291844482c3004c2778fb91f4e0e14016802702c116be7d3838509de3ee4013802d002612b40b0d57f01d9031e1c2852d006616bc0b080c7146e) (ReplayFast.packedGroup 6 0x4a743d1844b144e146479f8faa87cf1e2c7d1810d1f4e3ecc353829b1f5e12c407783d70c2601b40278f9f00de01ec0dd83e71c8e1fa43f687e5253a1e8c223828d0896289c00884011f5a3eac4108fb100ae383c78b43e787ae00bc7dc878b1f4618947d9810d1f4e03bc06c861305363ebc0278f9f0026390c2e485cf1f6e0f9c16882d51f4a3eac65583592aaa171a1f3c1bb096201b41f387cb1042004422343e78d4e1e741f3830a8f170a6c7d78fb3096204347d380ef01b2035c1eb8613004a013c7cf8fd105a61e343dd43d785363ebc012804f1f3e0f5c7d1861b0f16035c06c80ef021a3f447d38fb30f760b4c258878d8ea23f4c541478b85363ebc1eb8fa30c3600bc7dc8025009e3e7c03780130f1605947d382eb0f323ecc0768fb1096213342008fb7088e472c51641659f460a6c012806f002609cc3c680ed02ca3eca3c6c27305363ebc30d802f1f72013c7cf82f105ee3e947d5929923e2289a3c5c29b1f5e0f5c7d1861b09763b947d344bb85363ebc0178fb9004a013c7cf806f00260bac3cc8fb301da3ec419d84b1099a10047db84470b9e4a743f484d529aa0f8602b91d687af00bc7dc804f1f3e0bd44e9950b237e4d147a08fa500423e848eb809105363ebc03680ef021a3e9c7d982d1054609e4258970a853700bc7dc83d709760f847d0829b1f4639648df429b805e3ee461c8fa707ae3ecc35383e11f4209e40278f9f05361fb43d18a271f5614b400982d31bea3c847d243e1897600bc7dc8c391f4e0f5c7d986a701ae013c7cf93451f4609cc14d87ed0f460f8214dc4bb005e3ee461c8fa707ae3ecc353852d009e3e7c14d8bf314ea28b42c3cf1f1f3512ee0178fb918723e9c7d986a70a5a0094037807b0c2618b47d182d304e612ec3d087a5255e1fbc12a820904163e8402a84c180720a6e201840b05363eb225dc4bb1f4a00bc7dc8c391f4e18b47d1827307ae3ecc353804f1f3e004c5138f211f5512ee0178fb918723e9c3168fa304e6184c1eb8fb30d4e013c7cf9299255e1e841f0ca2707c23eac7888f9a87af00bc7dc8c391f4e132c012804f1f3e01bc00980ed059e0bd417882f71f463e947d5827304220f5c3098255255e1e847728a2687af013c7cf802f1f720bdc7d581bd05e23e940488c391f4e0bd47d1827300d60b3c2968fb30d4e289c3d0879d255e20849a384af09660d047d88fb71f36102c7e4402f804a01bc03d802f0c26186430b8fa31f5e542c7d28fb3067612d435083d71f42015410b803907f6100c2058fad134e3ec21ebc02f0c2e3ebc30c8fa30c260f5c06b8e5904c50f5e01786130c2e3ebc7d986a1096a0cec30c8fa32a163e9416e8025009e3e7c009846108c63eb47da85d109b224643f684c30f464ce47d38279051f0a8c183402f9f6600bc7da828f1f5e0c247d386a10676013c7cf84651f5a0a347b1929d1f6e1fa42c3829a805f0f5c47a828f1f5e1a8419d84bf00da00940278f9f13821fa43f7929d088e112c200851b1f623edc51d84c5005e1d5a1ebc28f1f5e0c247d3810d0d420cec25f8671004a013c7cf80130c6a4ce41eb8fad08ca3ed44e087e9253a111c22584010a3623c47d843d7851e3ebc3388635004a004c1848fa7021a4ce4350833b009e3e7c1468f63253a3edc3f484c5053726d47d8428f851e115c1478fb30d42013c7cf84c91f6e173c14d8e0508c6179a14dc671051e3ecc0278f9f09923edc2e7829b2b3a19a466083ad178d0a6eb0885e4851f0094037807b051e0a6c7d3827304f23e8c7d08055042e00e4201840f1c890a6e14780250026043499c8a2b1f450a3e0128013051e3e8c14d8fa7021a4ce214dc28f1f4639740278f9f07ae3eac0de83e51f6612d435182f90ce23ecc359893f127a357a147c025005e013c7cf828f1f6e06fc14d8fab09823e9c29686a30976289a260c28f1f6e013c7cf81bf09820094017806f002604349a187df1f490a6e2608025009e3e7c0098c151f4e0ba477d428f804a00bc0278f9f051e032c0de81b91f563e745128ac2851f0094017804f1f3e0a3c7d3852d0d4612ec5138fab15760a6a25dc06b004a01bc03d87a10f3a4abca1a82552b163ec41048fa10816015401c428f804a00bc0378013021a4d0c77d8fa505d24a647d5878f0f8a0a3c1a081611f350a3e94c878b0fb21e3414792d309750a3e94c878b254208441da828f0d061f7e7e38d568f1b1e3425dcf9d0b1a3ec425d8d5923e916be2d781a287c3013c7cf807b144e0f847d547bb85a612c430d8e470fd24a7495793b48f33131c1758efa8f2301ec7c64751809e3e7c03d85cf0ba23b447db428d89624dc20f0c04f1f3e12c42668fb70b9e391a0b2cfaf1f460b4c19d84ad06123ee426384cd1f623edc0b2861b1505059603d8013037e07247cf8f9b009e078476688770fa61f5492c873f051a05920f2cfb9099a3edc036833b095a085c10f8fa11f4a0b443a886a703c91d463468f268e9b3e9c353852d0996130c7dc8fb104c6085c10f8fa11f4a09e4953468d8392072c769468782c63edc259833b2a0a3e8402086870996130c7dc8fb104f61a8404088ff0e7e3eb43f784d90b963cca343c547002655620b1c0130992058c17385472ab1058e34384c91c863e9c346845d0a3215044f18f9b29a61eec39a875f04ca098c19f82f302c6))) (q (ReplayFast.packedGroup 6 0xbc603d801302da00bc7668fa704b63e8c13887910a32013c07780d301a201ec721833f0df60bc47db853b0a663ed423c80811f42010c184821d1dbe3eb2178c2d3005e3b34138804f097a0a8c0df8f9f299a392c1e4800927da1e4a151c04f01de0e1212dc07b002635c40b641e58ab615846c8404f85463ebc178804f099229bc7db404f85e23ecc1518faf00ea07947d1804f005e3b3400983c71f36071c0e081c903763eac7ce8fb71f3e52f404b91df1f4a3ee4352825b05da534c97785dd26a9096e1518faf005e3b3402781e51f4609c417883c71f36071c7d5801303823e7404b807503923edc8ef8fb91f661a94a5e8fa504b60b4c29683570e6a1cf493b87a325320c1c6fa861305423e84921845c878f096c3c84357805e3b3402781e51f4609c4296930284b70f1c7d582f104b60a8c7d78075005e3b3402781e51f4609c400984111f3607040e48f9d1f6e025c1ab44119f66096c1518faf03ca3e8c027802f1d9a14dc2a08fb51f6e172c1b287e91c8d0f1e17882a31f5e071c0e5858685e310447d2809904b60a8c7d78075009e07947d182d3005e3b34138852d00ce004c1e387cf01263ec426180ed05e23ee425d8613149112ee0f28fa30c3223d2208c25b009e07947d182d3005e3b34296806701221f3c1e3c02f1d9a013c0f28fa304e23ecc39c83b31f5a0a8c7d7845f06c90ece0218e4a861b06ec7cf430980f6004c0b6834d1f51096e7d983c71f6e013c0f28fa305a614b40178ecd04e20c3412d82591f560a8c7d78075096a12bc7dc8fb10136477a12dc30905463ebc2988fb3005e3b3406582a31f5e013c0f28fa3095e3ec412d8bf6861b0a8c7d7807b002605bc2a08309878e3eda176c33f00f6004c0aa8f2a82af01ec009851902ae2672151cfb3009e07947d182d3005e3b34138852d096241ea134c06710421f3c47493a50e6a4abc003930302b2094a0f2c1e505ea3ee40278fb30d4a12d41768fa501220bcc7d582cf01ba01cc296802f1d9a01ec00982691f42085c15183091f5e0c347db81630c26116412f81751f36071c7aa430d805e3b34033807b0396247c410803b0fca1302151c02f1d9a09f402742698122019c02082770546083404087350e7a1e543d194a7259e0a3c18283b30cee20820f2cfb300e6013c17c802f1d9a004c012827d01da0c343a68faf06123ee40f284cd098e09a47db8fb1067e1a3476e85230ca621dc00284ba861b0c3422b8fae861b184c256802f1d9a013c353827d0a5a004c1848fb9099a131c7db8fb1264a1f4c94e87a30fd2391c51685c91f3e08141f192bb061a3e94150920c851f0b44147404f809e3e9a1ebc04311fd0cee1728f64859732ac42382ca853711ec7cf42359e5a3e7a0f0c5cb27aa392a0b2c26d0416010472582350f0e1cf2027c02f1d9a01ec0098025009e184c0b281e11f461884a828fc71f42010414d8faf0c2e3ee404084c7099a1cd47d88fb70f9621dc7d485231db63a1a14dc2e7005e104476641e1809e009400986190c363ee47d7816185d64402027c02f1d9a013c0398fa304ea24dc0178ecd009e01d40398fa304ea01c44a281610df207841b6425780823cc20f0c0711f3600bc766801303c222020b0cfa9009e0584071894a82c300bc76680731f4609d403a8faf1f8e3eac16f8a310e41013e012802f1d9a01ec0098e43009e09d413d81651f463e847d49339108e085c1aa84ad06963f1c76f8fad08ae3ebca0c857f2c863e7a027c04f1f7200940178ecd00260a6c19d8fa30c6a0b8412b934301da3e947e382e925323eac3c787c502c23e6c0e3834115761e6a19dc29b009e0094009933908ae3ebc04f8fb3005e3b34012807b1c860cec1eb8fa1108e085c37c8edf1f5a0a3402184bb8faa1cfc725429b804a00bc766829b1f46188417395051f423f1c1eb8faf08231a1c7d943e7a47e098a1ebc02f1d9a0104256807b002650b40408fb10e6a13143e58fb708961a2c76e8e868537013c7dc8025005e3b3400982e104ae4d0c0768fa51f8e0ba494c8fab0f1e49dc3e2873505363ebc25f8720853700bc76693030102010c0b08fad08be534a12bc2e1005e3b342568fc70e423ebc26484c31f663edc7d886a1150a1efc0e281cb04223e747d58fa5071a536c1058fa0809f00940178ecd00260bac7d980ed067612b426584c7099a3ebc7d88fb7264a024c3e9929d24b2013c0b2942d00823e84a828fa329ca4a647d58fa529b60e341c4920282cb00bc766827504f63e8ca828fa0809f004c0128fb3005e3b342638fb109963ebc99287d50e7e1f4c92c929d012613347db84ad06760bac0278fa30c56059440992f51f363ea40f0d6430f7105960178ecd00f6390c002804300823eb47d08847042e3b7c19f835d1f81013e0178ecd00f6004c13a94e504ae4c0c7d5833f1e5a0f7c1f68f9e805f0f5c309804f005e12ec7d3402f9f66013c1eb861305363ebc0178fb9004a01bc00984b10d4e059417a80ed098e07847d887e908025e32027c3d70c260a6c7d7802f1f720094037807b1c86035c0868fa71f6612c43c58fa30c56013c13c8fa11f5201544aa8217069600e47ca8edf07f610447d684471f624a7476b404f87ae00bc7dc878b1f4618ac312810d1f4e3ecc353829b1f5e12c4309804f1f3e004c72183e71f361d4472387e90fda) (q (ReplayFast.packedGroup 6 0x23c7d28f131f39003e00680c31f36013c07780d7005e3b3403d801302ba055c7d0820b04b61cd43ca927704a60cfc7d4800f05e23e9c7948fa5018a0fac7cf9281011e0912062c02f1d9a004c0ab8fa10416013c07780d7001a057412d873524ee094c19f800f0f2a0bc47d38f291f4a09540618f9b018a527497f81c11f39003e0618f9b02ae3e84105815d04b61cd493b82531f52003402780ef005e3b34033817d05da3e7c41083eb001d096e0ab8fa1005e3b34020815d0611055e0ae80c31f36013c069802f1d9a01ec12d817d1f3e5334194873507663eb41518793255e1f540ab809101263e946e98fb082af00bc766804f01863e6c0be8f9f299a0ecc7d694d301de019c3e7815708be3ebc9d18e4a8547057402780c31f3600bc766825b02fa3e7ca6683290e6a0ecc7d6835529a6094c17681590546117c7d74355805e3b340038e4a865300340178ecd01863e6c12d8fa902fa3e7c1f5815d009e03bc033807b24ee003c41082ed03824d1c7ce94e91f49003e048808f001e3e947ce960d04a5096e0ae800d01863e6c02780ef005e3b341788fa704b60f8c1aa873b0e7a0ca43c087a31f3e0c140dd83ad136d0d560ae830686530fac7d4425b85e23e9c0ae800d01863e6c02780d7005e3b3400980c504b607040e481bb1f3a3edc7cf94cd060e1cd493b83291f5e32b47dc8965067e0f749a3891a8653013c0618f9b03763e7ca6681c91f6e07047ce815d01b2034c068802f1d9a01ec721858b06523eb435387648653018c20180390412087412a853f0c264e62183c04f01de00bc9818ecc84b7057412d804e818b030c7cd804f01de00bc7668091011e03147d28f9d2c1a4992178c15d001a030c7cd804f01de00bc766810f1f3e06ec9328fa9067e0fa41348091011e354a134c0c31f36013c0878f9f0376096e077802f1d9a019c97c415d809e036406b80d11fa100360618f9b009e03bc0178ecd1f56071c0ae8fa7021e3e7c0be800d04b63e8a006c15d1f4e00347d58235805e3b344238fa10082013c0618f9b021e3e7c0be8fb3038e03bc0338cab1f4a3bc439c8f7282bb013c077802f1d9a019c0618f9b1f56071c0ae87cf255e208439a82351f460d041e44235801a00bc766823500823e84124c217009e035c1304235801a030c7cd8fab038e00bc7668067009e03bc0ae88210e6a035c4aa83551f4105760068fab01863e6c02780d701a601ec04880930006003c7d28fb102ba3e8410c891d1f5a092411a873524ee09a44aa8fa284d30d041294249809e035c0178ecd04e209847d14235809e03bc0178ecd00f6004c1d9807d299a08d20aec00d01863e6c7d5802f1d9a09dc0ae8fa30682245a0aecf83001b3eac1248fa305e20c1c7d68fb300f602447d2821f01263ec402780d3123a3e840478f9d001a000c19f80c31f36071c077802f1d9a09a47d3815d29a60d5439a875f08be3ebc194858d1f6d0d560178ecd04ee0c2602780ef010105760ae9263210d0c1e178800d00060cfc0618f9b038e013c077802f1d9a0c1c7d3810f1f3e05f4a8392f4860f0bc40478f9d01263ec40488fa5001a0cfc0618f9b038e013c0178ecd00f6004c18394cd1f3e05f40ae87670f7a16ba183c04f01de00bc76683090e7a1cfc3d187ef04fa1a9c26b8307090a0a8442d4309805e1dda178c0c31f36071c02780ef005e3b3403388210e6a3ecc13482f112163e9a178c0c31f36071c0178ecd009e03bc06980d100f6390c1348fa71f520d2c1aa829b1f42010413b88e88537085c76f4269809e00bc766810f053509260618f9b1f56071c02780ef005e3b34124825b84ea5702128c73b25e5092619f80c31f363eac0e3804f01de00bc76694d302fa3e7ca66810f1f4e09c41248fad08be3ebc1348003001e4f8c0c7424980860ecc4748735001e49dc12940c3809e03bc0178ecd00ce01ec00987910a32096c0878f9f06121f2c12480c31e5a06242bf8fa91f6a3e8c1a885371f563ebc0de82df287909267d98791096212cc78f8fae818709247d1802f1d9a09d41248fa301860cfc1849277009e096c0878f9f1f6603bc0178ecd00ce0bc44418739145e3eac0de8d731ece184cabf8fb88497173c2da42499ae2030e12d8791009e00bc76680c31f46151c37b83568187013c12d810f1f3e1e441b28faf0a823edc0df8fb3096614dc7da85d1005e3b34b1d830901de019c061845918b2359c47a82491041030e027825b021e3e7c7d9879106ca3ebc29b8fb50ba21504b1d8fb7061203bc0178ecd00ce184c7288fb10186092c1288c1a86cb0c243e58fb30f221464258861b08950d5e18487cb009e096c3c8851901ae00bc7668e430a8e211c3098fa12afa4b0429e82091f5e29042254309809e096c3c8802f1d9a390c1848fa30a8e1bdc1ab8fb50a5e48fc96083091dc10d5e3c8804f005e3b3412d83091f46151c37b8735021e3e7c07780d301a201ec721818908f24bcc7d08fad108e085c1ae8ede86131cd40178ecd04ea0bc6027825b021e3e7c7d987910a3203bc0178ecd05e23ed429b85331f5e3edc25881bf05460b7c7d486951f550bc60c4930284b71e441788faf0a823edc29b8fb5005e3b347d3825b1f460d943f48fb30966172c72342f19f4e096c7d182d3005e3b3413887910a320bc439a87cb24ee186c12a80170891) (ReplayFast.packedGroup 6 0x302c3228d3e902b4744ba787b290270f8c5cd47df8b42511a3e9d2211a8d1f266a287bb8c9e302a056c7bb015a351a3ddc7c92cd21f4a056c7bb0f92264c4cb87df0d6a1ab496d8553015a166c2f2810f01da131c3f6ccdf0b21022e09c892101151f7e3e487d78b3617823e9c7c90af61c3435a85e707de2e6a056c0ad1a3216843e485e503f22e6a056c0e90f9213d43eb84150fbe342c33387d327d607e405692cc8fbf105420c8d370cca508c97547d79a921b7c5b2870110b21fcc282813915491f4e2d185e48f931eec35687c91a8e169c33887d70fa6154c3ef47d7899a19c43e48d470b4234643eb8d270aae351c2d387df8e6635223ebc7bb1326265c2e086b5242e2e6a3e9c7bb1326265c3c685e88f9315ec9c487bb0d5a1efe26692ea8f7719a464447b9827a14123d2c7a51c3a1a0471147a58cea19e470d479d9c42389c3398e248f3743ec85f817d1f011e4637b854c86df0dbc0b6478f885e56823c6c9230d69188631089691f7d08160878204868f05641a3478b84ce0bcc1c8478786d60db417983e68eef43ac853817d1ea51d9e25884d68ecb012420e87c9014d12ee03684ba82bb057431947518ab657ca3a6c23d048219a4973472ba216448c1a0909e8e4314cc64d46ab899a1a6234ec4b1282d1a560dd81f28d1b1aac38a468b830622ea343c6d1066a0cccaa495a08cef10bc91b4653875a3262315c1a303b21642310c09d12d2426c15690b28c3b03dc01e89fd2649183e465860f027204f4551460f95ce04dc68b40bb820e02ea2dac6752de9108613d86030106486c21045af830a32c492f939a8b0f12e423a457f9c9612c45054547a6c656941c8452d8cd22002277c1070983016405b44bb925a12fc39544958dd25a24b8c948d10e605dc454447ba1ce180c87e4479a89e1832226c44d117211e42e78f4888f3444c13a8f4c889b22bc13d826f1ebe173c7ad44498cd248ea208c5f32dc50f262fc970c878f1164acf43998cd21ad21c2c0350046050a1b2c365027204ec5b34365976a04dc68d4361999a330c2688cae8653374419485650ace370a1abcb1318850d5604d84c529bd0ca66e88de71ba2158c6e4430d839a454a183c30716062bb42aa8af886133df41849005030e3c32184c18102f63bd2183c30715e22b8a183c56113310bc68f785c685db1b2c369836a85b30c5c1f9429b80e60a6a151d17713ad0a3e216915084d319b4307425b8d921b2c90342598eb60502129c64d189909262ab9458848b0e7c6724235a6be1ad210fcc5d1c05058e0ef85c682bb1b44364836882af12cc0e58820818f0bdca7140c3828e56f203ec8a113be0ee41e08abc80f704049ee404f8cde00be2cf84aa8027017478b400f8a46420a006c013067e055c7d180c31f360034027800f108e3e845648970801f00bc00781628027030c7cd802f1d9a003c7cf817d001a013c077807b00263e9c16882d51f4a3eac8d594e90e6a4d247ce401382ae3e8c00680c31f36013c03e8fab00263e945648fa1042e031a009c07d1f56055c7d1801301863e6c0178ecd001e3e7c0be804f01de01ec10f94e91f3a4ca401d80411f420ac411d407d809e3ecc0ab8fa30026030c7cd802f1d9a003c7cf817d001a033406480ef05c63dbc7dc807d0e6a3e1cadf41579f52030c7cd802f1d9a003c7cf817d009e03bc0ab8fa10082003416f8fab05a63e9c1f482d91f4a004c03d8375067e4ca41224157801a0b4c7d382d91f4a013c06b869c8027013c06c80d701a2004c7e140c585620c7a009c00f1f3e0034066802f1d9a03147d582d51f4e3ecc23d8234801f0034027810f1f4e0b547d582d11f4a0b5c7dc82d31f4603340618f9b001e3ebc00987351e4a146422685231f6a1c9c7db4013809e043c7d3800d05aa3eac1698fa31d763c22007c00d05aa3eac1688fa505ae3ee41698fa31ad24702006c0c3009e03bc069802f1d9a00345188faf02ae003c12494cd092a12cc25a80131f6e3ee47d1853104b23ea4b108faa801f05747d3802f1d9a09c40078fa2849300bc0ae81638222013a007c15d1f4e00340178ecd001e1f5a0aec157001a032c0618f9b009e03bc06c80d701a200bc766810f15763ecc7cf8fb90966004c0be8fb71f463ea47978fab1fa257020abc00d0196030c7cd804f01de036406b80d1005e3b3419f81571f460e64006833f02ae3e8c7d984b31f6e28c47d780cb01863e6c02780ef01a600bc7668fa7022209c424a92650a62534a0abcfb3002728c47d7802f1d9a12cc25a8fb71f7218b40b1400f842e013c06b826315763ecc7dc84b10c5a3eba006c00d001e3e8c00980c59ad200bc76692451ed5004e0078fa3001a030c7cd802f1d9a004c0be8fa91f3e0d3c9b7401381863e6c0ab830d02ae0c1c39e87a30e6a1f2c0618f9b03823e74006800f1f4603141348fa7009e5334009835906c205747d782491f42187402780ef051e1a7c352940d1f71092602794cd01ae034c068807b1c86085c14d8fad09de0a320aec04f299a030c7cd81c91f6e07047ce802f1d9a390c0b1858b0c5d004e0278157060e1cd43ca80c31f3607047ce800d001e3e8c06282691f4e03bc06b802f1d9a01ec00994e91f4a3c241068f2882af00340078fa3018a030c7cd804f01de00bc766806724fe001402092891f420cfc12440c58122)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14024d9c557136532660df81f29913143cba64c5d80ea01cc0388c5c990b15cc2bd80e498bb395c8604c5780e601bc7b64c4d84ee3d7244ac5a11129310e65e9687190930e6a078127293e0754ab34b4d969a0eac6454c1b8daa0e3c86349958da21b3436986372dde027a177c2ef132910e633584390b4a57e260ac42f2e7d302e3d98bdb8d9218325e3c6c90d9615e49034ba38bee085c3054b9b891221025c7cbef18ad2e365c681ab034e40c25c6c00d034a3f525c4c70f0d592e0635086a723012dfea0a87890b464de25a0c0972a1d238e1d58b408cb7123402483fd051a554c20f41a991c600440d444bf897e112a140c65b05012dee37d854d2b861b4c58947b78c8e1eda3b0c7610f4e107a5b4cc3b1b7e192c6dd42fd85fa0c0c66649718dc625c25b2c4af0912135496280a8969f15d42d085169677139c28a4b138dda44ea183c329060d1ede6c0839d1a811dc60e1908d070e1edc3b8819696171b54578c4f309e200e24aac6b50e261792092c05523ae035c9a28125042e25543128e4492ab2bc4653805523ae035c4aa934495e301548eb80d7268a049410b86271c892b0e3378206942b0ca450a4aa58aae15846264955842e58e4120430198e22fd41808c34824b015410b8241024a015417ac0d123ad0496303812505ea255410b805500de275c21482f51549049602a8217194e04945614ae9880a10bc2414ac9896a1a9426c4ac3994a098a092c6f9024a119423080552c722b0c31893650e2619bc36785f90a2610f2092cca71592049419a821700aa475c06b8ae926892b2602a91d700aa085c03780d115912ba6a56824095c7047c95f816e959355241204ac3958601549b34ac3ac721184aa74323821e0fb41914ac18bd2074c2f04abf80b609024e0d4ab0746270255ec3a1073a2da255dc50f028d24c60c0893102bd2abe040892d007e0032556ce071c112a96039803904c6098427994ac952f131c2414131834204c2542c1031da92a0e49e942f2801221e04c888694eb023c997438b83ae0e2c25449ef81f609f4aec941c876b27bc1da8b8c94df46d48de969094db123c48f4a5394a62ccc31f8b2c94a719043268bda949301bc02993a6948f0fdc2494a4187560ea459d4a3f80ae10f22a5c4eb0a9528ee1b28a63027a2a9a51bc3ab1685194e3298b8b073e2d3a519c4b51e8528c68d886a322f528be0ed81cf07ea49aa515c3d923091e9604882d10f9d1e763d2879c93fb19b44fe97752a9128a636686d10c6512862539617094125761c2895c944b13a40a14a23aa4e2f5a4f3c0f713cd286677b8181200d282e0bf8ee693fb27f430449518fee25445dc81371a3d27f6a2782390c2127c6bba922a93df4c541dac3b517420f045b749b993de26e454a49e78912279a4f7c137027233824f3c4af2619278e4f18b0b027204dc68e49e395da299409e8aa893bf254481543b5876a0ec45bd49d78da20cd491549d39c16158c6ef49c187562e3a4dcc9b916fe04ec52949b9827a04dc55f42df85be0b6c89949b786fe1e1a4cfcb01159e07ac531499dab8a16e4a0185e4933314cca07947a932f27bc4f849958d9a1b1c3698f14932733ac1ce83ab171126460948a2892ff1b4436686d32a0239ac8d486328c5718ac2cb497792ee25ee67183a116b925de1d5839d170125c637286df1ac902860dc80a08d1706e434548f7837623da4b4c1011381259e374968892cb024495a494b81f646aa49fc4b7221d0a062438280927b12c49dd43c98dee0f223ccc09b0f3124de0789020925b00f491149238dee267a44cc17b11311bf60d286fc8dc31bfc37049218cd2425248fc59d2899246e037979092330cd4bac40858312021248bc17b1e6d1b8636f86e0921708f412082192a4523fe08390c491eb017c91640a181e60282478c143028e0184a2b48cb8382455245dc4b9090e173c4ff9717256121e62d185e890d70a948ab475580d2071c3aa4867808209ec72548658cca1a3c22b965a90b70bcc13347d389ba1b3cb7984fc815b02b45cd47c98b5256a2056c0ad1a621f24693887910b635146a487d31a8e02b469887c91a4e16a4374886710c91f4e4358d490f92349c42d8d45015a34c42d487d31a1613442e98819237659b469f881d0ffe2a9490884df271634623e9caa50fa621ae66c92330f92349c6a480ad1a6216a443347d38f92349c3e984df110634623e9c7c91a4e02b46988d490b5248443ff881d10d51f2642d87c90fa522e613195050bee182a457c31b28e122b690495f28e9b19a418b874d212922a637896712b3e57ac17a8954914311c49cc846e910715e4a3b48798aba2a92178c1d305e1219e0568d31154a157443385791a8e46e4430881f10d748e45b24867815a14646a48d190afa219c6a2885b015a34c45528cfd03de2ba46734867815a34c4552855d10ce174c40d87f315d2521a433c0ad1a6213446858867015a34c42688d0b0b3e4e82433c66f191121960568d310ab657cc430881f0ba602b4698855b2be6215c3fe87330cfe19e433e89a9132226542688d0b28ee346426f87dd12f614948e387d50519216e2248c889093162c2a646ab8be6567c31882f50d55209e12e82288f771bdc22c916a815b02b46a287bb0af6209a423c66d2951209e0568d45104e1eee3dd8d46904f02b46a287b30de2) (q (ReplayFast.packedGroup 6 0x1b6c2718d4506fe34e26a2c62d0c4a1e441ae95549a73138c69c81df07ba1674a3694e71a7e05a40a143c984ba0f24271802502d200e42ce8d3e945318d451496329a7f492c2894d398df20da41b38541128934deb1d87b50bc10a9e0128667054e1e3443c4d318d9e14f4bb74d2791ea14522afccfd1a4e2a6c2af8d109a4f155c2b28a9c98d72c346ed808b17ad26a634784570c6914ae91788570ffa46ec36f89a912ce16a41d78671145218d421f953b029e14aa62ecc5d0c92193437f8c6b1661346626682eb01d9342e0b489f295cb157c2ab8ae482bb1be40ae4cfd8b361b6c2ba947728da23c4090898b2e91057617482eb02b90396072839299d70cc41c98c9b06e123ce2d495290fe623ca5e9cbd3075634e266fc2d502ad33661d383ab19f1334608f888499831be4319976f08ae1a62642c9192eb931ae1d5949498bb1bfca4a83ab18af2f4c3278b2a984b369c5e7c3a7179d2dee276894c8e5b0564396495d92ba5b825a0c10707ed2cee19c973096271c4c1664b0b9b5a23c2578c1cf02e528465088af10912121c7f64af1a31a12347f74a119fe24664245918e93fb04241924751816a128a398d5970e621d4200dc01b1675221e00d888693f3006c5a049f380362dea4f8c01b1615275e00d8af0935b006c58948f5803623d24c0c01b13f925b600d89f092b7006c4eb478d80361e3223cc01b08f11a1e00d868686ab006c1aa49598036589a4a6c01b2e11004e00d8012923b006c48e40c78036031a499c01b2e79245600d8c24921f006cb8849078036513a46fc01b2cb1235e00d96ca91a3006c4fc48cd80365e3a463c01b1fd1230600d8f16879f006c1e748bd80365d4a45bc01b2d7122ce00d96bc9147006c92e489f80362562449c01b2a91222e00d95509103006c9a1476b803653823a4c01b2979194600d933a89cf006c9a044e1803650ca221c01b23bd0c2600d9216853f006c8f040ed803603b201cc01b00710a2600d84e6840f006c8db40e599360daa070c351139101d633793a080e70ce40a140718cce081a037c047055208340528749051101961f6865080570974b8f4029823e05ba013cf3d02dd006e070802b0ae20384014802b11ae01cc038806f053e0dcc00d88a311025c54ab0802700ca147c84c827b1e0d019646b802b053e0dcc00d80e12e2a558444080e5005201cc0378f5d04f64442013c02900ea01cc037910d04f63d5a00dc0e511ae00ac14f8373004e006c3d986f1061205244d680651302572c09d8cd8861300ac07287b30d960384013801b028658f2032c0e511ae00ac14f8373005201cc038806f004e006c27a855902920194101895b2b4e403214fc0e523a200aa072cc8500550386070802a805300ac01480e1a4420392069d5252d2d00a62cd802880f30ff420e406591ae01c4037830907de3bfa015c02b121e00ac1d588bc8057034c015806501ca0dec8d7802b00f23342069c02b00ca038406980270036330407291af0292110a10ac32d109d05161358e3281c7519411e407981a603840ff85a7042a575c2a990d312b601e4013801b028a237c44f81e92b5901e603980710d6e01e4463890710d223441d792c680f30eac91c888a8053006c014876b047500ae46b80790892166c03c807500de00ac013801b005208ec0a195e308d615d44ad946512664b5c73193c680f3166c03c807300de00a400d823b01c6034c190820280f301e446b84e100e601c4037876b053e1c5436386c106e20fa4101487b82fa05dc715429f91ae01e414f887b056a526446888c690f71dac039806f04051dae00d8029283e579a270c4e100f20a7c43d896d1165138607180d300e601bc00d8029064208ec7b6407980f2233414fc079118222dc3b5889311ae24544e3801b004e050c038806f129a0a7c2708ffd1dda0fbc0be9024929b04dca4a429f8036009c0a180d300e601bc2cd829f016e19bc38a8e2b04da399214fc8d7004e166c070807300de27cc14f81a329320ad4101429f8036235c0138143001a038c039806f005240dc14f894d058927ce46b807300e21c5416686c70d824b624a6c3ef1299271e36c8846929b31ac13689c6922b006c3b58029283e211c120489391ae01cc038894d06ce0f2c44989150ed625b6014801b283e01c4037802702860904ade83090cda4ff24a6c0791181245603c88b311830eac4b648b398ae01bc03988d700e2009c00d836707da0f2c0a195bd11251dae46083ad12991386039806f20723bb4138903a82ab4124779826d207501e648a807300e201bc459856f0aea3304270815500f228420aac5750ade154c039807100de46d40aa807982b201e485344e1804e006c2ee8149220d0556430876b10b21fcc2e4807500e227cc66f95b702aa138485b834118b905560aa90bd037e062a270c5c9004e006c270814520d1317646b90f518ba0fb48b84cdf80ea01cc038806f214e45147a9914d02aa05e4270c4bd09c1330643d88b78756222a459c8b71982193c45948b7916e330600d807100de0c240138142935b414c4f98cc11359336603995c920a133060398071004e006c0ac90af0286572265ec559240932be2ce9468995b42d482e4ca79e0e09ac782493584da4292310c9351fc60604310418fa4ee1cd40c74ca589621112270c5b1101e4a749dd844509c2) (ReplayFast.packedGroup 6 0x4ae37f8c5d02560f240eb868f05120f540ef879287ab1be467e85c68513317409581d70d221a3c33886db0df200942ec83af0c46226c12e862506b222b41ea8f95051221d42a98728915b1b6c01280ed0daa0a2421a808708d5226e311802518ba04ac37f83c903ae1a3c34885d9075e19c41bf976f2c9a1b3c0ed93db02de047c44d85531aea59ca44dc46f0a2604343da462398ba1be409586ff0792075c1bf89e90c4614a4198939e8bb331740eb868f0dfe04ac1e486db0df2176412e862513d2139448f859d0daa0cd444f8023086a120c44d846b24d212aa2ecc6ff06fe1be4b2b852883af1bfc62e812b07921be40eb86b30f26077ca2488950bb218d431885f90aa60ebc2d3886918aa087c50288ac8bb3115c2e341d798ba075c07580d92449075e095879303ae317435980250bb1075e0eb821292331b6c14489148a2f10d423880530a2d1e4e62e86ff06fe04ac1e486f901ca14a21e4c4e30ada0dfc5a383c90d2234e21e4c4e30ada2d1c22c8791079228a2371c12508d5189ea35886c8a533a3c61b44cf92aa1aca203c5910e221b521eec7dd1ca50d7e625864d1bb5094e129835d0c9a5c3c6e5435d987e156c62042a3804a18cc35985fb0722139ca6e428587363382129d58d0aae1584129412b98ba101c142812b0dfe00941ee835f060e15f4267835d069642ec2e380d503a6076486f808f0232466cb97834b21f204041ac918706ba42ec0e3833f08a627a445e91a3096a0b8c94482a302ee014c83344cf82561bfc1af857d060e0f741428c5d0bf20dfc75b81630df235421afc3dd050a169c22c835f0da60cc41ae809f0f2219c42a987331aed0d7e22c83dd050a04ac37c8c5d06be18c4294867104be169c37c86ff004a0dfc1b584eb12aa1e4426785530e6514a612f802502d614ec29980ed12aa0434b6e435f850a00941ee825f18ba189435985f90aa60d7c2d3812b0df21bfc1bf836b075e21a4267c1df1df61dac0a380c3140a277a1eec28502561bfc1ee81630b8e0774b9343dd8df21bfc22c976f128a5c8c1afc459004a05a4299887512b10a1609586f918ba1bfc1ee857d050a1a3c22b89a90bf218c216dc47124d200ba142c3dd0dbe04ac37f83070e02215c3fe857d06fe46848cd84b31d6e184c01284cf06be0cc44bf835d06b245a485d918701220b6c0e3852913d211bc43a919324d222f47f983fb050914a67c28d7686bf31742fc825d1d6e1be4012835f13d221d44f8435f8df23adc62e85f90daa137412e919b23421a7c19f80250c621acc21f84530a520d7c32890bb21f228b43f4928f10a2419cba48a492e9a11c22fcc6270c4a11bc43a91fd0d65133e09586ff07ba15f41bf830723363adc8d08c5d0df2184c34f833f2296133c31989190d223214198897f22d255dc3c987ef145a43e4ba18367039e5cea267c6f90d9e1b442fc836d19363f3c2cc43d387a6133a294c6df0df20dac7c2814f0a523152267c3d501d90f7662e83dd080f03ac06c868f24490f7622c86f9099e0f74369835d0aa10f762678c5d080e1b8c37f837f08b213ac12e8db304be1be434f802528c215441ee80ed01de25543448f951d5e3ae47598eb51d4a3a0c0e5806d01220b6c78e49559f2a234638786b48e5335d46bb46e398ba116401296850d9e518435985d989ce124a267cc5d08b257dc4a2976f2d06154c2ec440788b2101c34784ce880f101c2a9833108b257dc37c86ff06fe1764371872906be13ac2a8472986621be4a2f852f1f2a1c3c35a804b1c191b8e22c86f9004a5a143678d4528c20d7c35984e71c19176637f837f0df2009431a976f06d20db4338869112b20ebc9ed8d75010e11ac03188db12a9101e1988459004a2d1c2a496830d8a34c412e88751359092627884f30906500c2ca412b98ba13b44f986910d1e19c42e486f90d3e1bfc1bf812b04ba27a431282490b4e101c2a985d90bba1ccc3718db32eee1ca4346839915211ca67418eaf1d663ad475281bd00da040425884d901220b6c39446e3804a0cc4072835f03be1b8c77d80c315dd1b8e1cc86b505321c3c36a858b072d101e01288d1054e11bc2338a3f26da1014203896f0b3618aa124c9f30492166c3714c3d9a6e5cba371c6c718ba1a3461e46df8dbe1b8a61ec399092509262cd8c5d004a27cc347869109da04ac4f486ff06fe19c437c85e504920dac34491e513d6290c9b6846a84930ebc01285e50bc2154c3288d75148630f2095c6ff06fe31744f9869109da04ac198833504925ddc1b381dd2e75092662e89f309da1a4437f837f02560cc419a859b049130de5be955684931794ba189eb06cd04ae37f837f18ba27cc348868f0ce213b437c802506d20db41d78c9b03b64f6c0b78033006a594c09582490b36165cb708a43054e3bec2a988db1aea255660883a3186d09261ee83af004a34dc2a98d7518aa09244aa84e72cc5092601286511486092261ec24918a92e1661b864d1b55092663595f30c9a21646258c3d0fe60922577cafb15de2aac5c28a668dc71b8c62acdf10c9a31524f9cc5d129b1ab4334849289db009422c856f08de119c4688875054e28fc9b68037124613b44f9835d1299355e2e381d90b2d354e85c817d1ef535461bf836b03ba009a072c33101c935261638abf0591351e025926a9a8b1b3c31385509a73))) (q (ReplayFast.packedGroup 6 0x48bc42c95950fe614ac3e98baa88731184092959e83cb07946cc85571b25013e3c786c90d9e10bc33b9681004a1a1c36c850b136e10e428a847124d2013c70845158a2a15f221cc665087610e228ac78f0bea1b2436786d902d214dc48d88368a171e3c36486cf0cee5a0433286d908921ab49758e11099620da283cbf30d5913b66ca81e703d62bfa21dc11f0286017c21d44e99812138e1d58b2c899f009426795a100c622f42718370899f199436884ce88770094308860b0876241a23dc6d108f5138e3328ba3237e511411d44cf8bee0dc48df95050d5d11ee8bc860a86db0db41b58ba32eb50a6e2f986f90db20094a569739053634c4b91443595ca24946e240bd817a49ec238434b93ae16621a4cb8911a2012cb7642a3804a0d2a088c11105460d2417684350c8e2f3a21ac11106920a8c21a434982220a8c1a4443593760bb2203c3a318110d2e33484e70d690d2637f863f0c9a294c1d38c2e85db369c3238c2c8547044462e844905da310a124c24905450bb637f863f0c9a294c1d58c0885b7313c3238dea854731943238e12849318fc3268c6c84531bfc31f8940843f0d5c323863f141a29da095cd3f028504460958147022104ae0958c5d043e08a40128895086a1f7a114c12b0222087c1c285a10db600942ba88950a2e07ec8fb8143117a5cbca9d84e90c5d087e088814718ba04ac088821f206e0484a4c83cb06621be4224920d11e229b43908370843f317410f811119ee051a10fc111043e4afc1148459049211ac9b682a28453044410f92bf0dfe0b6c2be822926da11c216dc12b18ba112411e821f02220b6c1e8838508924afc012847100c214540a188bd0bf2047ca9d42db843e03a408883850906142428682ab8c5604842cb421f8222087c124814685475d3463e846a849311642b684e32dba32443c8421f8222087c0a34229ae9a31f4238421f8222087c2e384c509ca1674b158596843f04440a6821282cf009418489fb01d9044662e81110cce04ac01292db0d6a1ab418d868f01da059c2d181d783f216f42f2416782563174088866725b61ad418d80250d5a1a3c0768167033e40da0b3c12b18ba044433386b506361bfc0eb84490d5a08f434792db004a03b41e8816708b2087a0b3c6f9004a15f4b97845313d20b6c21888bd04520dc40b38038843f13ac2e29460822304ac62e8449043e044419883cb206e5264906953b193616e424794068223087c088859b280e16e445a95f71339044662e812b043e0d242a98449047a075c0128111116a118c22b82490b4e16f418486b30ce227a4399820306be315415583d48493166c28585e482233174095821f0692075c2a981110892009423592690492169c2de85bb06121acc338873306be31541ea87f7001a0a8c32682ab925e3042151cbd71992028c6de42498b36179412481fb279d0a76276839d07522fa210fc11118ba04ac22486f9043e0a7481b949903424834b8084ce853b087c08897010546087c0888c5d0256075c22483590dfe0c1c11e846708e2115c93491d70b8e00840e981d9053a22142ec961d2c5e3f6c15591168547087c37c82a3116a0bb42a5940f2f150bb637f81d7060e317409582a3116a087c088844908e20d2c08591d7003e042ca0191dd03fe16542cc83d10e260bb41f786b4869708f42ec8c4308f6180c895912f0b9e5652151c21f0222119a10fcc5d025611240eb86ff004a154c2be82a30b4e170c2e283090d6619c4399835f043e0f543fb86b724720d2a151c6ff03ae15f4275845918ba04ac22486f905460cc4a4c848f080e4834909863485471bfc0eb857d09d61be422c855128c257dc088846b05463172276cbfb073e2f92151c99903461c4cbc586b50f321ab2088cc5d02560a8c0888349804a166c2f08ac10bd216ec0fd80ed06125e0a088cc5d0256075c15184ed26da117c23286f9004a09242ee85bd0b760c2435988d107ee0fe422183490222102402e92d68493166c22486f90bca07e412496af29310926a0185931316141c124434baa4e5532151c1d702563174224802505460d2c311845909d65b742e185c52e5e1e4451f8309021636e449146238b4e105437f86df060e0d64a81972f087e115c23085c703ba074c0ec8eff110a295c90e8a5886b30354b75434b85460d2c22c92848697075c9b6841502561be41a584cf06b1142e1248590899f40dc0cf956686b3105462e812b03ae1bfc18384490bb10d2e62e812b0dfe075c1838449241a52642ec42a398ba04ac22486f908be0d2c19883cb206e52640cf920d13520a8c909976e86971bfc0eb857d09d6117c9b68c5d0256009428592e90b86171418486b50e260d2c1ac89232dc218aa1acc359099d0d2ebcd83f30696133a285cc5d0dfe075c2be84eb08be4db437c94610aa226640d187132f161ab4202868f090508a62fd82288a0f1a3c31841d7995e04ac62e844903ae51b221ac1fb07da110c35941d78a16141c2a98025084e10d445e842d082a1b6c37c81d71146262c0d085d98bb248bc6218b8710b2193441294d72c3a0e841d68be88453097401591c50451097e37c836906d6097c0b3955a8bb30f24326954c8a2b1be40128427086a22f448c825d005608a41b891c5193640da1eaca7f0c9a2c321e4cb3507563042144c59d0a29075e36d84e50da9) (q (ReplayFast.packedGroup 6 0xac10f870110ae46ec3d884070c8e18fc1a18c1c880f0bb4612864d080d188e334802509ce03b434896850c6a17ec6558d4885b718fc579422984520b6a176c2ed0c7e1934617434387725a443408619068602b2088c1110c8e159e2b38b1b07522c722b3c3ab0c4504462b381108c5f2c74311c3ad17c910be33b842f2546128a1d8c02b132e18bc3268b850c460ec4611463180be00e2317c02b182619344cb4623985219346bf45f980562c7c3268b728b8311642b785c1187917661d683a118f1171620c8d8e8acf159cbcc94232da6105421b823b042e0f1c2e285d9191e31fc3ee8c808bb3238c1d58b510fba2d0a2e2c3a9075a2d745b587dd16b50f1e37b83c68acf159c621864d16360eac5f245c38056170c32683ab19a9170e5fc8c1d182e10643dc45678752310c1d688d28a570ea447c4167805630646b041118222059a095c52b025651b2297c66f27e114ae0d085a109ca084c2cb85bb12b90a760a3800c84bb2d3412e829c8a0b0eac5914501980e0eac59544dd823e3b3a236c8cd2f11104601c89070dd90d3eb5f872885ef2c743278b6684bb0ea45a64167990e0eb45b1411187520eac5a4404f9402373c2b38aea805704440b3802b0b421e5c219857508e24b242f4402b809e00ac343802b0c9e013c08882f70cda0974645829d875a2d9a12ec64f009e09741d48cb484bb044402785c504ba08ac2978dfb0c4604ec1d48a8e84bb013c08885c50a5e17cc36c80252dae104420a8429053a22f448a813b0b86137412e850111261fe409788612cc60e749178d8885ef0444a338166853b14ac3ee8b188057059c027811100561ca41a786b70aca04ec14e85eb0d2618c423685d90dc21c0442c87f31066188c11582f70cbe09fc28294990bf21842311c70110b21fcc3d4967d067917662b78147211111b62368630853b013c0158729069e1adc09d856502220a7437085d90cda152a2ecc70110b21fcc3048505882a14122a5c3ab07522c6a14ec111053a1b64aaa446d98e619d4317434f988a190c62342f78d5e1ca214ec111004a0ccc19886ab12b500ae0b3811105ee00ac303804f0df217cc2ec846d0cda0a742a5834f0b8717cc37c86d92b3e18cc22b8622869f0444015866d0a960d3c9068624853b0444015866d0b86124c0b3811105ee00ac303804f0df217cc2ec846d022200ac33686f90be61b6414e8c848b870444015866d0a9514be2ab85650a5500ae37c82f70222553c03186d9004a10a445e85f3009e00acbba89f08057553c03185f30df21b6411d8ba3005614bcacf84590c450bde08885f30df2059c02786d90dfe0094b6b915905ee0dfc2088429117a1cc42e183eb03f2009ca9d829da41a526414e47318be61be436c802508b226b412e959e85ef0444b6b85f322b2013c36c8025082210a448a88bd05ee224c09796630539170eaf587132dae17a42e185e485ef1be412e802b19820bdc1b446af87461aba394cc090c8630321b6c03706d91abe3578c328dc719b44b646df81ce035419046b794f2190c53d46af8c8630ba318c63118dd1aae336829c82cf013c0b3862b8c561a1e327864717b20eac6a045f98cda17e2318c64318cd18be3218c6c86db00d401192430cda0db2315c5b90c8613a2312c391053917e614e864f0f6d16e660683ab1661059e02781110df217cc0b384330c1a1764088804f02ce17cc219860d0b8a1be436c846b08ae114c2fc86330c461b4c19a85b88bf304440b3843308d6114c2f9860d004a097492b89188a572bdc3278a7282cf013c08885f9086e059c8eb84610a55059e08886d9009e17cc2e280250bf210dc21488bd0dfe15f4237845702ce1be431986238df25e1c8c180272a75059e08886d90bf210dc01285f3085222f437c816686bb371c3278aa506b917e6088804f0b8a17cc37c86ff0c1a15f423885d980aa475c092940d0c6517162f986f9004a1164acf825d0b8a224c35595f68b8b1b8c30645c388be1aaa2dcc6d9004a18243898d268a970cc414e452f8be61be45d1802b0996567a295d40d2c7114562cd85e8809f044402784cf8cca519a22ac59d1311113e06c88a08877326c668436d804a224c483860886af141cb97428998560e8c602404f86ae044421988ed0d9e199437f804f2efa5b44364836d08760a221b6c0250d0e1b6426789b686af013c37f81110cca0d5c06c851506da15f4b97844f0a0d0db601286870cca1bec22a837f06da05a44c094310d69115606c84552e5e1bec224915b2486133c297852a8a2b036408886650dfe184428a84370852475c2a5857d0a0e11ba2a5c0e901b2009422a829f2bed14ae36c8025043a246c449846a8a2b199401286112dce224a1abc111009e145214dc3570c8e14ac14d856714e114ae2b09706899f00943438665099e0db41f494708a2b1994975450b8e0221643f9920516fa33d41cd8ce287a31c0442c87f30a0a394a14dcdcd0c8e3102027c1110cca553c37c96d3086e17cc01286870db21bfc027837f053632140b3c25d13e1013e08886652a9e10dc43296d30df25e6437f804f004a1a1c457816707a2112411d850b17460f1c183450b8cca553ca5688af218a5e640a384372da61be411d92df17465264acf953b08b2117c61c91db110a142c5338bb916d62f0c3988bcc8a171be4acf84592f32) (ReplayFast.packedGroup 6 0xfda323c6472bb63d2c13891208c8f44f462691108c87190c1388cac8c8741440bc90ae8c5f03cc936462ba2163f7c15491328c47035c07381fe8c3b0ac4b6d45f983fe039c19045d9807e00f400645d781f207da2e1c523232d17068cb861b229d16ae27285ab080a165a0f0c4b303c1156e35c850287630ec4688855b1a2516b61d58b9084d3224c13445ab89ca356c10945a183ce14aa2b2caff09a22b622b0d56b1ca5157e1d38b1c8aaf0eacb0e455187522a2a2a5c71b113a08bc63d436594760d94575453599ea0eac5c9452d9a460eac5dd452b973a07bc5e4434386865a947458d9c83af166c0eb415d85ce0572294c10315911486078886a849712cc125434f82020d3a0fac10103e90e2607c869c86470ba419142ef87120bba28bc35b1321143628681468a170e349fd446780ce49fa21ac4af134d10be03394b48843010421041e181fa0782213c2d714650f7607b8a0887870b9c45c439f8912187207fc0ff1df101ee0df807a849706fc125435dad76243a1a7c4b1277907d60df81f486935aec46b4343972e29740f78bc4864f0e9c73d8b5e85ef018421e42ed8aa617a4183425ba6c25ad2114cbeb2d81087e5c08a3083cb2b2c1d18aa0835b0af4193411182e627240e783f480d701ac088834f022206b403586ff292a1b642f982f703ca0eb4114864f108e2f920f2c6d90aea16843cb825b0a2e43ba088c06b075604441a186430c9e2cb2088c3ab035a01ac08885750b42145c10f81e518ad044630983a9075601ac015821f18ae08a43278b1b022219b41a4422980d600ac12e81110cda0bb210fc64921fd07962ba86db0f2e17cc12d90ee835b01ac0d6864f03ca087c114834f0a4218ba129c5d9073e2cda114c253043f06b4327864309c607940d6864f043e5a042908a210e2621fc1d583a913622d1426883c2843f06b41d5864904510796035862b043e01ac37f835d043e06b43278b1d07ba087c05681ad0c9e00ac1d68c0517fe2f9426881111806079460843dd843e094a1aed6812929087e035862b043e0eac0d6864900d65a0462b421f80d618ac1d581ad0c92193c035802b043e08a42a5811106b908a60358c56843f00ac0d6864f07560ea458f832b0dca0e8c380885910be215c43087f30e5e46ec3d8881f0e3208a410f866d2a9e2c940888415240a2c9a10fc8c313622d2c5a284d111f60a1c0df8b510b5651e433a821e84530ea41d583a3035a19243278ba5178a134411441ad80d606b41ee842704ba14841a74427835a0f74035825d075614841a143dd80d6109c68d81ad00560974315866d2a9e044420a83dc884f06b4035802b04ba0eac5da8bc916ee1584372870110b21fcc315866d2a9e044420a9205177d0f764d98d28873f0e7c5aa43d587562c921e8c3ab0cc10f0e1d583a916862d2c59481e516a10ec62b085571a410d7e1d5852b16710d261d58b25164e2cd4596967f0fb90d0e598864717b10bb603582ed1a52346c1a7967f13650bb603583ab176a2efc5f08b310fba191c20a954f17b10b861d58bbe85370eac531425380d61bfca4a424983d2175a114c32b0dca1c0442b87b10e32218440f91bb10be1cbc1d58b2917ae23bc5e8920b0b56175ca3c86750b5a087e1e1925b0d51079633a96b0835b01ac5e9864d0b71059e67d83ab29f9044622c97750be65b7c1e3408b99b206b45cb406b822214b4035401b828600e4213801a80d7044403580d501b20a8a035c08b022219a403581670d6a11f42174167822211240b3834900565b1c0358249278e0d0a0b3c06b0056022c07480eb022211241ef96810d1e115c4d4809f19560e44294406b8056022c07481110cd200940f2806b0aa60a6c356829f099630f2035c111004a022c0748669089201ac14f859b2c4901ae01581110116112401281671302007c05b803501d6079413380e907be1a7cac0806b040f0094499406bace61bfc0158377076235d443490f31fd645048c28101011a01ac1708e4882cf00ac0888669011607940748449004a09240b38553043e1ab414f84cb0bce11bc23391e5082a15241ee822882cf0444045802b03ca092422496c70e0221643f982ed022219a4356867114de059a0f2c0eb0cd21a3c4d486b304c22744165419b833e0d2a098c19f026216543698fe08263067c2cb408b840e04440158025011626040a381e503360ce44e4813083cb0444045802b0dfe11240128981003e475c10389710cd2142ca11841503ca1ab433882530aa62b1c23786290746157a129d6731aea0f441da807d13720eac09c83c119a5022e10381110cd21bfc29a808b04a60e64356804b0ce24f1c1af8ac7086a19341d38a4b0aca2c921afd22f1aea21643f9835f0772059a1afd5f52bf5094e01586ff06fa094c2be820121f216dc32681472ac6419a045ca2306be315404583d48a6b1124088419b806a007c46b88b30522066c076450b822219a497543b1805614d43238c1283cb508c20a83b11d1e07921d8c9710a16394a0b3c1670b8617e2103c1110cd200ac01282071302007c1d892ea8a6b14d450143b1aeea0f1cb408cab2582524a103c1110cd24bac015844908b2188c2e083b1040e101e3638994840f1bdc7f088d50526081c2a881db12c60e4a1d8c20100561bfc1bd814707620f64879905f0b6e1934ab1434385da)))) (q (q (ReplayFast.packedGroup 6 0xab4152910b288244ca29ec0671ea62fdc23185e7126a1c2c0158a1e88a3452407787350fca1354246914308be452c2308f53007a1c8a043d14d037e02348a484b301de59840f180d11d3e019c7a9810d08c61184043914b0bce22944958a07030a4574b8084510a8a14f4825821d0f0e32a2561caa5228d2b060d7926f2f252a960d38aa4957b2734a1f82a1054a442c55bd44322652ac64658aa58b1a436a548c029214d2a3e3bb81830a66137482540a981520a94a749132950316348a34a7f8052412a53dc533214d29c64fb904a860743ac7a987770306499c82540fb8fca1dec07d85d103ee0c0ca7a420583a608124cfcb25180204dc538471b981e0eac599452b8a56267a276c4ed0e3529e6b468d4294e70a44164455b8c0a1fe42ad45c3a34a170c85f4a6f80d6278a536d15f22f609c47cb4a6987562f5241bc8370c8d295e2d4932312cd294e55b8ab109a22ae2528cadf16321344582458787fe122c2c396fd014d293e2b8857b0f6e33fa526c5590aaa2a7a524c0912791290635084d6947f13342f24995947e31a2357c3cb06621abc4ca4a3f947e3184b4a8c8c947f318c6308cc68fc31f847eb44078062101c35c44118db2104251dc201205528ceaa788a988be22a2435c33110d633aa103c239040d28c62c6848e846f08e411b803894530dd437a837e944b176497a4a2394b62964533862714ad287636a821d025a247244ec11f081223d242bc26f10ad10c6218889d19f208b464e4a1984de317a276cd9509da07a46cf45a18ae624d2295c52b03d2168221cc4392a9d16862d08da0904714dc0b847619966208c68a45078a0e11aa292c6c7072d110626f86e70b5215544b386272e3221b443788730fe61ffc40f94870a4a1754026885108821d8224ac5550b52137c24a4a13ae2e27fa505c147205523762578487256112f63af87cb0a4612f446e96069413010c97a8dd701f243b249ac17102e6007c06a91d6906f24d45048a0b04d620dc28f8f0694173d1428f8f049413577413b82712bbd12960c384a503023ffa4e2c0e71411245e77f89c51416245c0c28f02941727145058eea941b44bc8bf826b22c527c62ac855d188124d64f8851f213a24d47854a0981aa0c92501c0eb26551b863708a509403355450c818702f63c3a4fdc20501ce27ca321c28b0c8605ec0c38f0b04e63c1a321c6431eba09cc7ba49f3821e0c924f8c837223927a68188f3502f2424a4efc6f50e11274e033806d1ef11f4e2ba87d2935b1b2c4d64753899a1d4a4e8d145097a45324e4c36512a219e430748278526209a4ddcb8d21aa2e347e5901c8beb1b6436785f50f0f1bec45e8787007126e62cf8074866b1bec19a45bf8b7e03b24dbcbf7123d152e37c854a90cb21945994301a90e489c1804997932e29a41188a80866b0cd4bc249b3804e48540b7495b85e2256a4d8d74b2d8926b636786d3190926a655e8ced07562e2a313c62712cd269e69a8ecb1a3926662ce8998933b2874896499989ca1bb24cbc23326ad152ea57811f2eb910c62ff854a816702cc2188ac2932b0f2cb2b4991a4822894147498da92a0ea4499498b806e4aca3efc5a3085a1f7c2ba8a13169e17a42c492830945262614880ec8a071f04983412b8aea04aa1d0c4190a0504d609a83a092ff2a841d58a5c92832504b35497199020eb45ae4245992e09122d5c59d0b55209e2fd882692df2f1c38248f38aba23ca12fc33504bd11b6068846c92db0404724443587fe10d20cdc0db033513b61f184ec8f931ba43e4495d8b3a2c2ca36495b839a084a095c4e50b3a04aa4aac3ab166904d61d5813492870dec1fc494187520eac5a8493392661924b99493397e2193c662419383261112497c37b07e5249613382f307e5248e49d83ad2c391e1e0b48786923303dc5b2490f8b3a06842d548fb89ca32bca0286ec8d5f1bec35742539482094a413c333104d23e661c953a91df0f2cbb04367ae8e3b3c1b34245848a320a476c66d2bd50e8654a83a1149d238e1d5839d16d9235e4618c0491ab0eac5d348d387562f22461c3ab165122b64568b5e87a30f4427c48b991720eac1d48a4c91732a041d68a4e915b0eb41d58c8291471bdc46f489b8a8e139c359486baa165b92434d4dd07d20e42180c55d2d3d0bf617e830090cb192c5ef4861a4d24d7c164485f80ae47642f448598afa5cba42bcb331876028c5fa4837abba3d5c1358f7085fb0bf46d882fd106d17f610e85fc908f30ec3258dbe835b31246ec864b1bbd016e02d81ac906f0bfc64f47f7984e361c3258d7c8fbb27240b981cf13191f4e3db87de8f732fd41d68b328f6f5cd445042ab8556120cb7080e9029a164a3d4d5b12b691abe357839283cf079c3d481ef17951ea656881e7173d1e5e333842d12851e4e4b1947503b60e4a3c8c39111aa0f7a0f5c1eb14c91cce07596a08e635604948472f81ae036434d4729ae0a0b1a0f3c1e903ce368a0f5cb0303d62b4238dc4ed15991c6666583ad17b91c0666683ad17bd1bb6b66859288b7274c58b4361a17246141a0914885530aa41b0440788b6101a372c2e72af91b861268a5e8d7359445bd80388d6f3bb41358eee8d5f326c1b346aba2960604853469d930a23a40788ff08d0f1a1c30c861b232d1a1e8a28617229d198618983e905320e4232fd2c12976) (q (ReplayFast.packedGroup 6 0x3f7c8a487db8912451c24689e522851a167ef8f53007a078c10e83d70e8a1dcc3bf87db0d091c8e54090da8d0b452407786570912451c2c690db034e06e40f8839b032d195e07780a7127e2b0a25fc011020a04240838f5322720f5c4a59149002208848a281051ea6041c8758631021244e425880ef01b21cf439f87a30fde12fc26c85c91b36289c0b191408c6314642998389214d12fe08491390d4e45221ebd0eb151e3d4a110c0112292117c298914304423f7c08281091ea6366c89c941d0d4e1cf41eb8811228e2fdc309847580d6195a110c0d90022117c8a18531229203bc24682212272043c0868f5308ea14a48a784bf17ee451c4a489b48a5312d452044bfa2864524246801101de3a7c9fa8589228e12bc26a85c906b111d687587e90fce1ce43a18ac914e10886008845f228645242468e9f0a620be435384631ea6366c1b183d7096a451c8a78bf70b124fd2008d14901b2035406b914d096600442e790eb021613840878f531fbe44e41108363a29203bc50f86a72989088600880ab228a035406b80d9229245342e790eb09c23f7c2e5914b091a117c8a140ab81aa035c06c9149229a173c87584e11fbe02ac8a3822101aa035c06c91490b9e43ac2708fdf021e44e42a280d501ae03648a485cf21d613847ef810b1ea6043c89c88410e8a0b4639c8a1e815745242e790eb021e44e406a80d701b213847ef810b1ea612cc200848901562e6c3a087c108e902ae06b8544802345248a684b30c6245140088fdf015643ac085810f1ea644e401e8037228e1224228891905f653e201bc10b1ea600f40879139006e452425980ef05a21354a7c87e71eda1d0c42082a1054a2ada168d14901b20886242848d2d66450a055c08d00da452425980ef037e02ac4b687cf043a3d4c08686a7227102ae01b91490966092c7a9810d22720b54168914122661c8c3f387d90e8602ac8a38401091211d2055d14901de035c110943f22160864a2091a905420e3456580aa844312142468220849700dc8a484b301de08743f484d5090a122424691470443450c2028a96843b00f403b81e32292035494e8739126e20f43bb81832296412c08f80290a3224f4054cc89228500de8a78037227204347a9810f21d601b48a480d50152088451687e90fca1ce410e880b126e1a1412587770306146453f4221806e44e408790eb037e04347a99149096619ec33f821d101e16ca10ec0d5253a1ce425f8221126e1464853818314fd02a6875914f011a4524350896c806f02340369149096603bc06a8e9f05f20b5c352852912da1fa43f387e521d61ce43a1882102ae29d408587870392450486d8f5308a2429c01e9147024e02a4246816d1936450c1b184eb043a2472008c631228a01b48a691490212041c89c90eb0022451c0498037229e0b5c352896c806f45348a38093020e43ac084913900da452401b913305a21a9c4b64037a28e04240828f532292035c01b8787056e51023c3cf531eda3a248854037a29212cc07780d901ae1cd439f87cb0fde4c9426c86130d3e1a5a008c1092272452425980ef00221cd439f87cb0fde00dc26a852907f6121403dca97229d00460849139229212cc0088e46806f452408491390a52453c25980ef09b21a7c0828f531086184c3974011820e43ac0828f5300da452425980ef0fd21f9494e803700f61e1c53a80110eee436c22285478a32326a01bc109227204147a9914901b20b5c168914f22662294241803707f646a442186130a8d2296084913905a244cc16b914f020a3d4c56691488c6345248a684b3114a281c8a3840b0c623f7c08281091ea644e416b82d10e46453c89987e9152e1ce4566c0b1092e510c8a18f6d076518c68a69149096618c43a2874b0e721fbc3919139021e04348758f53126e2b240c1904a8c6345344528a07228e102c0688acd1ea60434085913921d60b5c168914f22662a5c242943f13ee167c885904b1b5a08643184acd940e451c0649149096603bc5689139021e43ac566904b030606bc9d7893695a3102c16b8723229e1fa454b8739090a24b417d8840959b281c8a380c9229212cc0778e9f21d62b2439a873b0e7e202c3c087ef09aa136424691430b6216cc28c867f17ee117c8a793f52296163c31c8acb834e436a564d0eb007a01dc06a8ac9126d281e8a484b301aa24ac3f487e70e721f643a18a0722720424087810d1fbe43ac7a9848913ee00f449b904b159320f43bb914b0a6e00a2503d14905aa0b448a08a071fbe27fc8a18a1f158f11847a94a1f84fa24b2503d133229204147a9886722160adc900492ba29203bc26a84891fbe04247239138914b45248a684b3010e3f7c0828109020e44e43918f5300ce43ac8a484b301de1f943c38a7503121ddc86d89db22951e1e03387e90fca1ce403d800325e91c8e7239148810f45248a684b301de023404390a700d2072441087570fca205c26a848d228616c428e868988be452a043d149229a12cc07780d901ae034404390eb02161a247a99139007a1c8c7c780808e473d4c13e91388a7b061c82544519ea600f40339139011a452425980ef01ae122448c84d529f20a8415287e51eda44cc53a815729b2436c1c69140810f02348a4914d0966035c0f180870a32114403d806700023d4c08691390a7a451c48c85458542) (ReplayFast.packedGroup 6 0x17c47a824307f617fc93841938112436c06a80d701b213847ef9149091a02340858f5300ce03443b591390006002436886cd1d3e009c85386ab0382109c393914e8113035406b80d909c23f7c8a4848d01a21dac89c810b1ea6001442087410f82071a002c0090da21b3436980d71d3e0a8415280888007452428c80052286000c0c98f531bae1cd43e5875f0f8224f48a28541214e232c86d81c78b1a06a64ff91468327000c00291430a324524077810d020a042c0c991391fbe43ac8a2808d091a14c42a0914b214e174403481bb1582109c825914f00a606a43a2928f100e232c2b490db09ea38f20d4c0090d9a452474f934f2802069c15082a521b644cc285962a8007000c08590eb032645142988541229605fc8534193800a450c0828fdf009245242468519127a1f343ec8743097d000e0029143001245247a98085228a12c40c981290a664f4c8a5835b2c2a45040018fde83271464002914322923d4c0429145127a1f343a1804307fa15fc00486cd0da6036406a80d70a9a1ddc2708fdf091a24fa042c5310a821aaa002c5192292001406680cb096212bc8a2914708be15048a590a708c23d4c35580090da21b34369914901de036406a80d701a23a7c7a9808521d613843b58fdf2272366c01e86a7126226fc08c82a1054a436c044cc1b2265021600887350ebe2ac2008cf53126e4c147ef81091b35001628c800922920214002914b0a6214cc8a290a7002211947a9807f23d606a2008c46500123d4c0bc904b02463222002c0850012154c0088f53000a0624355818721d60d6c9c1904a8023154c00486cd0da60044230854c8023002436686d306b604a42a09730800b02140048f53000a02248534005a292064c87585d101de06ec4ee819321d606ec28c8009229203bc47b884d11960cfc00290db29720f8c00841938a32002406c80d501ae13847ef89370e6a1d7c0c990a70353232c1c590da83270024044c35b02524f4a042c5190012036406b80d12282000c7ef808521d6042c3b58f5322720b54044914b02c6070c0e390db214e15048a28193126e1cd43e588771501064e0c3896320960cc4a0241639ea600f489c808d01de09f44744089a282034406c80d7010a43ac3b5913905aa000c7ef810b1ea600f4033808d0a32002407785310a66451485381c703521d5c47481790faa3db482588770436048c48e9146810b45040f180851ea6043402b83f1011203ee232914a811302147a9810d22720f9416a81bd00063f7c04685190012452406a80d10ba202240c2817f2096429c2a09267228a22f403683fb0325022604688970c5d02160de80031fbe023428c8009229203bc033803d0112452c2e88189002220f439a873b0ebe20843c082df076e0284a7790db214e0e3ca074003a29203bc0828109020e3d4c89c90eb07ca06f4044914b010a004400180fa811314c43189144802317440c49337107900268a4801108123f7c26d91430112002474f84b5096212bc8a79145228e14e429f84972add00262048fdf0442452c0048f53020e43ac0c491490ba2042489c81630d4e254a0b1c0890a32136c8a184091fbe041c87580091ea600448a480d11d3e001401f80412096442c0b191450712429c2a1853b1139058e044851908123f7c08390eb021200247a98221229600440778541214e366c0dd89308113452423a9145096210247ef8221229600247a9810721d6062408491390022022441e9305000603ec0b1914081f7062403381bd01fe03ea044d14908123f7c110914b00123d4c08390eb031217440849139002203bc39d878102c602248a0416381b214540b1447589b6450c110914b00123d4c2048fdf020e43ac0c49149021244e4008840327be184c6cd86a712961cf4408847489b70884004841508e110260048f530442452c008914901aa10248a184db0d56061cb0a904b228a150401444db8fb6034406c801101ae136c875876b227200242a28f5288131f6c06880d90022035c26d90eb0ed644e40048f53081215162a289cc908712bc8a344098fb6034406c801101ae136c875876b00123d4c110914b2292035474f86ab030e412c014811f0a8614ec20488f511491f6e0089149090a1f6a281ce9f0e29136e0048f53007a08848a580112292174441e81890e6e1cec39f87430f021fbc05090db09b6122454044dba29203bc05384d5095e2b0a004c221229600448a480ef020a042c7ef90eb0ba200248a1848d09b62a948a384af0a0627fa26dc1051fbe45240049143091a08848a5810b21d61744086913901de4d3c3a587ef0d4e136a004c00906c711848a24009820a3f7c110914b002245241b191430012195e242848913ca451a004d1490962042c87581051fbe08848a5801101aa0d3c3f487e7253a1f643a189f7209612fc00484450a32147c54844bf820a3f7c085865721d50d8e08590eb020a3f7c8a4848d00920d3c3f4929d0f8e224403c824f214e13d48ea904a844300448a480ef0442451425f8fdf06c60434085913921d6210c8a1848d00921a9c3b387e70fb21d0c32b484388ca0d8e25f8fdf229208848a284b10022036406b80d11ea61a14875876b2272210c1b1493f81a2036406b876b22724524077884105fe1d9c3f4929d2522146449e48a5a272442c3c392d1287d210e2428011097e))) (q (ReplayFast.packedGroup 6 0x436a002d14d037e03e40d38004804f039c16780270f9e146494e93ba800b06448a0803d229a019c01b808722660b7c0024087811a0a5c8d482a1229e0294171928680df047c74f853702de326c06d90db034e161c8a3840b17ee23d4319910b235201bc899407380223f7c03b81e30312452c1eb914d037e060c8258777023e03e418192d512c6278441180e721b614648a289d1034e00de0549141007a02348a680670002161c9dd91470f9a4a743a18ef10f9e029489982d505c60a8489c914f11ca0c82008c07703c6060c82580070eed00261598298800f01648fb4005870e023c0cb87710eea249a001d2d12801000600080090da64524001800521b6164c389859f000e3f7c0d381ab21d6412c085810f2272004402f80611eda442c1669143055a12345f640118012000c00290db000e3f7c0d5904b02460004109814a800f000400480050426436c001810721d6069482581232de100168a48001229a12cc00480d5025a0e2c0d19141071e0cc40e59133000a3f7c0828109020e3d4c89c90eb12ca173c1f287810606175a002c0090716450409680d503460e3c16f9133000245340e59149096603bc0029139021e04348758f530b9e019c0438ef1043a4512002c009000604b406a81a3071e44cc048838b22820b7c000914d03960be415280051ea6042c87581af00e6412a002d1490002453425980090da21b3436980ef1d3e01dc033803d130a279c9868f6d228e123450e914280074524000914d0966002407780031fbe023400390eb0216043c7a9913900ce00f400885cb0156452c8a280370112429c08c90cb21b6001407d80a52282337c3a04119807a019c04687730eea1ce43a380cf125a0bec05240fb87160022044c1290a6e27aa01bc001015645148a691490b96452c00481c50392072c86d90a722820d6ca504011800e43ac087810b00063f7c000914d002203240438451228a00dc8a3401181de4524000914d0966000c7ef800721d6042c7a9810f227200440239143001216c428c8089214e145c8a082d502c5004601e880f101a1f1439c87430fd624b405282ff09b1001e0018fdf229200048a684b3001203bc06a81e30b9e06fc0089141000e429c0239143011216c440b878303e61ddc0bf80fa811300048a685230a3a1a248a24047891a5bfc9a74011800245340df91490b9e078c0018fdf001203bc06a801103e607d41f29139021a3d4c3bb8639025205bc8a5853704964512008c001229a06fc8a485cf09661dec3c1880b0fde16cc51687170d3e50348a74003a29200048a684b3001203bc06a81050212041c7a9913921d6019c2e781bf0006001c8a083e505aa07d43bd880b14ea16c42a390da800f04a49a54003a29200048a6810721d6173c08280ef214e1ddc34a877f0e720042000c0092292000c04490eb048600048a180471ea6064c50480430e6a1cdc3b787430352436c08c934f02a6001c7ef411982323f7c04490eb0352436c0d2904b00b247e400441a98002450c044804703263d4c50487350f82071c8a441198002450c044804703263d4c50487350f8243ac8a48aa50351011e04490eb001203540828fdf008e069c0d790db209612a4039c05300e5011e0009143229204147ef8009000602248758243269e1d043b780470a2e0e2c85390cb21b5011e8a481051fbe00048a1934f0e8e1e0408691390012000c04490eb04861b4436680ef01aa3a7c8a083f107ca2e4c0f8802706ce429c0ac8b6e8027118c8a24007821244e41f291410a2e065408c90a68003004c7a980fb00263d4c0828fdf021a44e40048003011243ac121914901de03542e88047034e2a9486d9147000a12a4257891907020e3c00080072c1e44ca023c22100263d4c0828fdf0012000c04490eb0486452465887830fde086c0238403080a45148a38489069d086e8a48221011243ac0048003048632c43be87430ba2004c7a981051fbe043489c80ef276e029c10d8489080a451a121c1bd0376450428b90a6808f04147ef80090d9a1b4c0688e9f008e0114885904b0246246a110c08921d6000c00486d10d9a035474f817f004e429a009c08921d60024366914900ee064c11090a70376004c8a585d10e12004439d873f0f021fbc9c38243228e2a947ef81091b3601ac53e4243a29212bc49540ff8d16436a009c08921d6088485381bb00ee064c0338009229203bc22f914509621a14084913904861ce43d29133044a03fc049808f228e436c096801281ff002403b808921d6117c8a28685021244e40338221214e06ec8a484b101de064c12187390f4a44cc07f82ef2281090e03b801081ff01dc04490eb08be4514342810922724524258819300ce03fc39a80108443000c00481291d9d064e044800300121b4436680d51d3e009c3bb40898006002436886cd01b2035474f810b1ea6022401392910d550226044914301a2036406b876b227203542708fdf02163d4c8a486570325086e00480d701a20a8415682a5221644cc10d8063116e0a5a0c9c9370e6e1d0c01e80090d9a1b4c07780d701a23a7c4e6943f014e0a841528005221644cc86d821b00c6090c14b81ab116e10acb47904a8113034406c80d70ed644e406a84e11fbe042c7a980090d9a1b4c8a480ef1d3e123404490db032628f44e681ab05420ab4825910b0246) (q (ReplayFast.packedGroup 6 0x1cdc39f87a70fde01e420e8423228a0fec1ff914701362fdc2948603229e442c9fb862911e900f62879143229213d40028065228a0ff405580bb1ea6010c01e8dd68177000499340ab8a1e450c000848d09823f7a032c5790a1e450c0328487011322d48a34065800a01ac56e403daba61cda00bc06b14f1001e57a82db15f100168a48017000a49a47a94005800e005c00290eb000200f40ff85df0b46452c260853c807b005c00290eb03a2073c05590a7040205e41f993f32095001e00391450962005c00290eb00023a7c03285c9015607f4043803d1ea602fc0448001000a43ac03280ab03fa00f405f80c907c63a7c00b808705421c5416182c122723db484b87868157005c934800521d6073c8538f530d5605e482580a98aea051a01ec0650b92001c8a284b1002e00148758e9f03f2021c7a980fd007a022694180bb2af2412c242801f00ba05e426a9143214e1fa41fe816f253a1464222403d9d3e005c0438f5301fa0f8c0039145096201b4161871522160aec160803c810f50548e9878880cb005c9348007228a0014875800103fe073c85381d3229a148c0e690db011e07448a081b723de080431184b100da005c7a980fd02f2412c277928327e6121416c9139084e0b548a787cf0d364a74791403da2723db47bf9132800f005c9348017000a43ac74f8f53007a019482584ef250619bc00386ab1c9a4a0c02c84ef25fa4de2032cf53007a450c07e800521d605e40c390a7229614dc4f5803500ca2fdc5f99147229e121c4ff97170a51019600290eb1ea605e485381cf030e452c29b8173011227ac0158e9f135a005c04a800108ae097c9fa8651229e1acc6cd86a128fa31c201ec017000a43ac74f803d2096061c344403d893e13ba00bc087007a429c00b91431ea601943554087802e450c037c00107c101960bc8abb209500f60438065007a3d4a032c00521d6073c0b7801f00dd00f60549145000a43ac04395ed20963f7c64d90db035600f40e7816f005a00440228173000200ac032914701de1a1c31a8a790e1a4ffc4d8406589120e7c0328645012102a600290eb010e57b482580172286117c0554087800a43ac0e78017228602a4933904b010e14dc055d14b030e2b1a043cfdf000a43ac0e780a9007a05b4016801101ee4514036800521d6073c933904b008a258c86d81ab02da044c01a801f006602ac8a081c324e644cc17288b3010d02ae0e7816d005a0fb4399865081533f7c01e80a9015503be17584c726d102ae8258335067e001487581cf000207f41f183ed0d5e45041b794030666436c0d592e522660b94ac740a9802e450c03091f6807b44e4353803c810b0a8448c403d8002005c8a183e12272005c8a18fdf011a001487580011ea6366c01e8e4b010a1cfc9bb845f0fde274472385c903fe06dc0e8869d05aa4502042cf53000a43ac8a586ab08de061c0f0904b229a0214af6404f809e474422d409181ee24a40534065807a53e42e481fe802f3f7c2468415000a43ac00b80910156019405440ab800a43ac0088f5300ce123407b808d1d3e01948a080ab054250043a587430fde4ac42e4933f036e073c3a790a70d560b7c0bc82b52096143438a40ab800a43ac032914100223d4c033848d01ee02340008e8501561f9c3f287ef0fb21d0c9a780ef01f60c8416782e505d620840ab9133229e070c8a682810e4503ee0fc80f7011a3a7c18480fb229e0b8c0ab85bb229903ee463868d0bbe1f5a077c00521d63a7c03291411ea6019c046933f285606dc0e786df21b61d5c35581ab05c6412c8a7850d0d1902ae95884d70b921a7c2fc40a9a282025c04c809b2d76436c89984a3070e270a048c0171ea644e47ef8091091a1d143f48841287e526c15082a522162adc8a74091a2720b447a940179fbe1234024806f003a007c02a80532216412c301809122724574a1f87850e8a005c30f4091891a012400290eb0022024405491450f8e118c21184fb229502a624680f7000a43ac3a287e9269e13540d585c9061a436a048c48d00920014875843f07fa196c20f86870f86231c3e5914d127a148c28c807393d6429a008c4b50966453c463914c800b00040028f530022429c0bb9327209501be00091d6806f12343b24011802200147a9806f006e4522037c0051ea600048a581851076412a01bc101193614640ea89db08ca1c848a29143229a274449e85cf253a1fa47238a2d09aa44e43508487229e1e648a34011800a3d4c00080112096061401b914a808f000401bd3cf08ca450c86d904b034a4ba48a684632292274408085cf008e009e9348fde802300147a98001107500160f18077030606243bb904b2296047c1eb914d000a004429b882302de152c074939917ee450c8a388bb2291004603b81e30312452c1eb8183209600441098146802301dc0f1818922960f5c4e88005229a06fc0c1904b0eee047c07c80670002025c0ea896319360dbc28c80271fbe023400881e9034653a41e991332cc216c416e87c5229e1fac2639149228e122426a4027812e05341e99571098100468a28c9b0a32047c644914327761f343a1934f2291001603b81e30312452c1eb914d037e060c8258777023e03e40338e9f0da61b3436880111fbe023401e8073067e0d6c1988333228232248a1806f228a27440138005281e) (ReplayFast.packedGroup 6 0x44cc259815721d603bc191914f2282072c5244057806e005403180072096013c08a90a7022e436c0ea80892292011400091d908ca43ac8a585d100ae1a84353914f22721e641759147010a0c8202bd149006e00540318461228a11948a591d9014243aa00ac089013a00048858015054218ac1569737227100568a480f7000e412c02280a50e8a4a7401b807b00ae013c08b90db012e0054002800123b2119423090eb229645142e893b70962111c0de81bf0d0e4504221914c80f7022403d80a79ea6001442e404f81f6013c237800720960114002812d009e3d4c52280be81230a9496f913280f70a8404e800102ba5cdc315404f806e11848a4803701f6452c09680072096011400291450122121402781410eba20244f2914d0a36172c2b4404fa292022407d812d006e10140488485009e029c350807a814f45248a284b101ee001c8258045000a13643f493ab0fcd013e27a914b0b9213440274091a292451425880fb229604b407b8007209601140028001014e02443a2874b253a1d6c3f7814109aa0d3c2e5855521d6453422583550d4e1a1c1759138825b03ec8a480f7000e412c0228005228e122405387450eb6050401b8005000e412c02291492296451c24480bf1ea603dc053874b0fde12bc26a855528b60d8a07dc0fb1ea6452407b80072096011404e8005144a04b442e40fb88ca00de8a49143000a28f47a980072096011401b914b00264d3c3a287c7253a12340b083fd051a18f420f4037a69e1d143ad80f709f64e6c00a80368113452407b800720960114002814b229602248a184fb269e00dc3a2801504b1022634f9149000e412c0228089228e122425780908113054c0a5914b0d3e4524003904b008a0014044914d0b9612cc4a98ac68113054c0a5914b229203ec87585d101122b1a07dc153158e026c00289370b1a03ec86d415382961a7c8a48007209601148a284b1012212142449147080a5b848a491450962452c34f8005000245342e5895307c23d4a050c4b1000e412c02280910912451c07b80050ba225a43f5878103e602840df815282c312c40b1414b8296004c34f9149000e412c02284b102c2450c0b1c48d01210586232814b8d3e4524003904b008a00147a98a3d228624dc05f87350e7e12243b787ef228e026c03f845f228a052c8a6858d21b61bf407d90ea8297001451684bd21d6429c4f581270295057e003904b000a146429b9647214d05767a9910b000a44e47b6972a818f125c00090c480ff146404d80050002023422f8465228a3d4c4e9914901fa24dc25887350f96111422580150d0e01fc26390a70a6645340ab90eb018e4da20abc007209606bc2e78088818f031c1678157228101fe002807f23d6232cb0381538192436a07dc007209606ac08b87350e6e1dbc3a18195000e412c0d58001038a070c8a69141098a222c32880fa829712348a180f7000e412c86d81ab022e0114002800107c23d4c42e92f5025b1cdc3ac93e0823f14642918c9b214d0196032846100ca45247a980fd000e412c01f85c9000a000422f92f523a21cd439d873f004a1d7c3c087ef023e048c25684b5273203b48a7869100d60bac89c8d9b0d4e31c2091c0250002136472386a1227205848a7411fa2961724003904b023245342f38899039e429a08cc007209600140ee81d303b2429c87590db034a1a52032c5c92292001c82580052286019408c81b708c63d4c6eb80fd0e761e0408f84b3229a17740ec90eb21b606940f9411f800a45247a98dd70e7e1fbc2e480fd09b2391c34f811f2271046603291430b92452408c85dd229a12cc09184631ea5048e0028dd701521cfc8a387ef148a4ac208cc065228617248a480072096001400090eb0202118c7a98dd701521cec8a387810136130c5fb80ed0af602ec0b990a703621a5205dc15d0056366c53e40a99bae4c4446e4065a286452c003904b09f600148e8806b15d9001e00380a928ae051a003c007015202ec2374007958e452408c8fdf000e1214032411f83ae2712003c005126e1cfc3f7873b0f021cdc3a180f1000e172426a84b3096a12bc8a6914f228e163404d8abd21b644e4050801121d50466002914908c23d4c07e81190fd21ce48ca930322164a8c6cd4119a292000426080070b9203f40824043800a11847a980fd020a1fa439c8043260502a60548006820b121424b884309a902260788005126e022439d914d0f02326207dd1330a4244e2055c1bb0d2a147c055877a819316348a640bf926e03c49eb40838762269a037cf53000a020c49b806e81571f2c3af8445002a057a044c101000a24dc39b873b0e861e04a6580a10e4501e67a980050e7224dc981806f9fbe010e6cd92a311b5001e0038146807b128c9bc8788800f00f48a59149000a515c219804300de118403c800708ae02242e885cb21d65d148a6408980d62c0a003d14b000a22843db800701d24534014851d214d01e638587b7136d01be01e914b000a451403791d100d62be2037c51b0a3e453426e90a680cb12240444043807a544402194570866452c8a4800500de11bcb6e8065116a451c2448fdf09de43ac2e88afd15fe18fc581406f807a01bca2b406595ae2b7431f8ad8808751dc01ed14909ea00042878509228615b401e848500864c9c7a94043800a3a7c07e80431bae))))) (q (q (q (ReplayFast.packedGroup 6 0x260089147001212bc8a44009808e453c0099141037a00248a5914d0022451c04980072096000401b8f53007e03e441e80570e760b7c3c0888700ca046201bc00720964534023914f0002004c8a08037008a016c16f888703b2436c0d2811703ba429c0de8009229600148a485d10b5e02ac1b19142808b00248a58011228e001c825806d228a4524230914309f6121c022405ba29a011c8a784cd002645040de8009229600448a38093000e412c002800110421dec0278fdf012a016c0d290db03b203b4175913907ca07dc032c5d12291016e0de8011228e024c410877b000a32c48a44047808e013c7ef405780ce015a023c01322820b8c0de8009229600448a38093000e412c0238f5300ce00fc07c8057a49220f2023c0472286004c8a082e30012452c230914500da452400891470126000408085d1238e1fbc028c1052189011e004914b0022451c003904b09f601142439148808b00448a383ff000e412c0269582806f04048a440138012452c8a68011228e001c82580050002452402781010ba23f7c04a8443229e004c7a9803f015220f44a991430e6a1cfc352805d0f2a1fbc89c8105017253ac02d82a12266442c1068222802700248a59149000245340278fdf012a110c8a7810100264514008914708021a84a52929d0fd225a2009c001012a110c8a781df0022451c26480ed0e920ba489991390d4a10d40284009a29a002400891470026451420084b700da001c8258005000211948a48f53020200fc97a802500f21cd43b987cb088e1a1c2219141037a3bc4899888703b2077486d90a7034a4e041cd90b08013004c8a18011228e45242438101228a002486d81d90016284c3b3400b804a000435386a1227234648a74009804a00448a39149090e0404003904b009a100425b806d012600140008117034a002c7ef8045150a14a401b9139229e442c17584431ed245043e192730e3e44cc1048008808b06940dc8117009a1fa43f5875b0f0204fc1d19252806f00448a3848700021d9c54285290d3e44e48a782eb057a0c82009c011228e024c003904b000a117c8a1804d07fe452408084af090e118c7a98dd724e21cd439f86030ede1f043f7910b038e26d454290db0c9644e430e811703724e04233842f050644ca008c007209600448758013008a3f7a009c089002650547a94013a29201948a18013002243ac003904b000a375c39a876f0b1a1bf486d4013802243ac8a48101000e412c002914d037e173c9b58065228600dc002877f0e72375c7a980130ef6001403291430efe1ce46eb8f53253a453400890eb006e001c49e811f097a009e02390a6802301948a1809b000a00048a4807b004e3d4c03380fd1bae1cd43b7807300ae45142618bf700d2429c00880ed06aa27e40db81d1229a436ca849141096629d41df819880230004002809b229201ec0138057228a130c5fb8069214e01948a18f531bae1cf43d1873901fa019c16780112272366c353830b074a27ba008c0e7000200441748881228222ac8994069839e05cc9b4953f0175015e00280652286009c7a98dd70e7e1fbc39a87cb0e7203f4033807b00d23f7c01b828d00fe429c4f58057039e007c86d808f010a07148a684c525210216258809b00021f3c16780ed098e453c524867b05ae44cc3b39139090a53aa03fc4b100f601cc00280652286009c7a98dd70e6a1d7c39c80fd00ce0004b03914d0b1a0d5486d82cf011e07043e74073800e412c089811500e501ee0329143000a01ec39a8dd7004e3d4a03dc51900ca450c01b87cb0ebe24f48a2853102be4532013c02700d301948a18007209601a428c807b00fe45148a4800b01ee123449e84b103564a7486d87e9266a0c3203fc07b08c600da03dc069013a01948a18037000a3d4c078807b0a6245340af91eb04a101ee7a9851900ca450c01b8007209600148a28a250e6a1f2c3af93bb01962744bb18a7a80d3001c825806921b606ac0054069806e015c853858d229a0724003904b022a01a40468065228601340028001229203dc03d84b3228a130c4fc8463059e4924037407b8962581c29187690faa4eea032c037000e412c00280c71fbe01fc22f91452292002c07b81af035643ac86d84651ea6289439a8057214e12f40644057824e27aa028c461228500de05080571fbe00dc0288085229a01ec86d914b000e412c0028001016e125c8a891492286172c27d80910ad215ac28c851d0dfe01948538a1523ba06948754091800e412c08b8005100a200c3ac875f273622640d280908143015c7ef803700a202148a6914b000e412c00091450a3602dc24284972292450c49e9553049d00de042914d006e4522048d0a707b643aa042c08500ae3f7c044c49b0932140a042c08500465b82042c0571fbe000405b407b8192452402b8fdf006e505424c87890cde140a01bcf5301fa00da02bc007209606cc005404f800e412c022c1af001500de7a9914b2292001c8258005007e4bd439a875f1132429c01b873f0fde172c259812308dd00de003904b039e075407f90ea802b4d4497a400b800a00dc00a806300ae3d4c00591391b3657f415080908017015c05382a11ea600dc00a8063000e412c027811721b6025c08a90a70016044c044914901ee01140028001017e24dc2448739228e23042c68219229a) (q (ReplayFast.packedGroup 6 0x19e0638aa90de2019c3828a9a80cf031c55486f11532160c5508a9f0832031c55493890aa648840338a9d19de19c43749459243a1fcc21f881b192a38e431a85d50cd217ec0f184932bd2197a064c0c724422aa2058c63d0161031e37f80ba817f5c5455140bb80d62aa204fcaa114d6027c3208aa2813f29ac55080bb154e193455486f127121c14b8a922100ce154c54d8a9f153a33bc33884190dd25bdc90e87f10fe610fc8dd8c950c6a027c95c8669167d02ee535864b154102e63348c9481634e2c55140ab8cea02b2054d2d906f5029e1a68170813729941d58aa881235da430540898112167c0718090812b086404a40918b3e51942cf86670122026c247858d0a4a1c52052cc9317f22f9c1198c1c8143255c6328cc9045a34f204ec9951d29011e4cb80468137199c2cf84a701124c7c25040978e2a1b1c1c84091812228c433380890122025414a82270066483423e80990b3e123c04b97032b8a16f45219363110e1e643c68309021221e486b845f0c6e5dbc37883df02ea01ac1bb899511b61cac6104097811202442cf8667091e162404a8227044a483423e92eb2d9e3f8437640958532537473940918cce167c38a86672bfe1b148708089071a167c33384a10212041c52340898cce167c048808902621c540258095059a0b1c05888870d61025604486670b3e1c54a328091012a0adcaff409580961b1c1bc866705920e4405884430d61024e035967a81130244333859f0b1a11f404987150d8e012c7f08393072e1d2405880888127024423f847d0b1a026c3338033003e0ce41ae8fe1072e1d2427380b1059a167ca3296528123123c2cf86670fd9022633382c9059a435c149891c810f15742d4948a810b55144cd407f93c60a7203dc139026e334a03cc0e901b203ac06f961b053e0c92039c291079a0e52037c0592d3901b6126800080d3192c5354067a7161bc4b8a922115361ecc54f8a9d0832154c3134065a8e24d7c33295a12192103c283405b928e09ec27b405783a2454a028c963201e5ba42c9404f980608bc640404795162a841168a76808b263459e403790ca2f52016cdc515e6158c6f14015a72a24b2009d03d20b209dc77a4009922a55f2003c0250012001c21b91d908ca118491086d907c204341bd837f0df600b41fb92511435001e00395a32442002e03587e080130024003806b2442004c00a860d2dae568c2fb91bf2c325d6c1f9800a802b004c9348009000e19dc0359221086e11941f0810d02164bec90680150e260fe42f482fd22e644648b282a91fc9005630595eb174617d41324013a4d20024003867700d648841e380150026475c1f086112b461c4c43f805313c6003442b903c802729e406b80d9021a1a5c8ae802f1876118445a8a108013001cb6884370026475a003c05505ea001c02a8009115e475a004c0070012004e08694708013001c0048055120e1b8c00993cb28e1004e92a8007801201548eb80d1120e1b8c09283c72442001a004c125078e015491086d9001211842328013005a00dc00b91d706fa1cbc01740378db20154004846108ca00b4910935f26c2250a016c02d0066342a017c0150c321702009c0090c0e08d2008c9d521e500260928009066a00d41e38055244249a48eb80d922b619b40178483024a49a40358a79002a284461d824d1ab9002e3ce82fd22e9002601a802d024a015491080090df605a445e837124d24d7c1bf803311de25e48ad4009a4420dea003c06b14f21ee43228700800b035c1759608800300248758005090a00048a19149002201148a34005800a00547a98007209600fc8a480fd25ea1cfc3f78011228e12bc009914b001243ac26a84d70b9645340e9800a8003001c82580151ea600fc000873700dd0006003904b0026452c27d8005002a3d4c008914707fe00fc210910b00021e9c20e8485091619647ef4013802a3d4c0098011228e001422f91492286375c39a87c113fd00560098461002a452c8a48011228e001c8259143009a13eca76401588c6004e01b8013228a00248758011228e001c82580052292011c8ee8f53007e03f400a4047a29200dc8a28011228e3a7c2e48047009e3f7c07b84892399013ea0a8087093a2dfa023d1490022451c8a284b7008e3d4a01bc00921d6004c0e7800103fe146400490eb0026073c74f8173135a00da023c00921d600448a380072096001401f80fd01524bd48a1873f0fde13542428045891223fc7ef40378022326c4864013a28a00248758001214e004c291851f229a4ddc8a540138026429c0089147228a00dc43b4043871a5d8201bc007209604540089147080212dc00280010f9a1f443ec91eb08ee57c4b0388cb1bba0cfc8a690db2282025c22192b72a8d004e0099148804f01ac6314013890a00448a3800921d612242438fdf11fe450a004c0092292173c0808011228e12e4003904b000a004c8a28027228601341ff8487015213547a987e908c61f1c123914a804f004c8a2804f1fbe00248a485cf0002010c8624013809e3f7c00491490b9e04040089147000210040099143006e452c28d8ca5253a009a009c011228e100400491490b9e040425c8005090e02a426a8f530fd2004c94e8ca4806f013c7ef80092292173c080800108ca01e4013c7e900a1004e00480070a36047c29180272295) (ReplayFast.packedGroup 6 0x51dc0a34051839e47442cf923300b21464028811f003203c42ae89b902c225740a38917274234041f5862323de19ac34c823d0376075c49d822f2ac5073e2cf923300b21464028811f003203c42ae89b902c225740d793a11a0219ac0dd83650387192cab1411f937248cc02c8519023e168c0e581610382070cb8a8cff2e26169c0fd87df039a073c5fb93df004610943a841cf828e01a4aae41cd846258740238c93252e1d820e5caf1201e178a0e1c119023d070608c823c823f26e40e0811f047907069c489b90386070402c8519039a072c0e786672e060c6cb9783570996008c8eb88a0839f48cc8e8965507d201642ab85190dbe05cc0e79045224e4444850834100f5075e822913112a1072e4dc81c30382290c02c81cb039f071c45c41cd8cd651ba0e5c161039208b449d827920b90726822912112760bfc1b240a7add2029c36a41c78ab215745d641c5899221520e1c1470383253c92041618382159c0b0852f070a05842ce88f109ca515c48782aa838351b40b0c12300b248cc0b081c1163e2c745948b252d922cd20e0c16100b2048c4f88127028e48cc1d581230a322fe4078815903d24034578903282c3048c093814700b2146491981c302c207045fc8b1d02b24a5c80685a702e205cc57881c4838348cc8e880590a32070c0b08123024e051c4cd839d0fe21ec41d58b1f164205641958345201a0ebc0e041c58876178c00f80d50b4602da0e1c12300b215640b0c16116490706a4f80a7072506fe0ac814f014a5754873932702ee06ee11e900d208a06e60ac80a4817b188c133405980b24c74051c193180501669c4805880d30ea449d405980d2488402c86410a5901a6910816280cf19045dd40598f661b2402c922122b2055202cc96f028e02f402c922100d206e4033897101462ef41d68cb681475aa405186451b6d028e09b800d0146191465c41b9a3a24884919806922b605c4b27896f028e02f402c8665046a06e41f7891700cd06e60a3828b118a190c49d8a5901462b52034d22100d24744919964f12de051c91081b907de2bc49b0864283731ecc364866d0c1225bc91986cb028e48840dc8917293e05cc80780e915d216620dcc66d0d9224d4430935f01320fdc37192b72f01047e08f87b2835f051c0298990817b26e4910815480b348849199269017a01648d982652c9e099cb2a802101ae06ba05ec7b30d92305405e9159089e196202cd26900b2214cb2992a3244248cc0b8864315ea19045794059a4d248840dc81bb037e0a3c02c8990837f48848e89233028e052c00c8ab514b22bd45798ae1049a08c409e90388297245c1f7814a837749a491986d702e205cc00f803501aa03a405a845d0cde53dc23441b9a4d206e402e96f9040506e69348470836f258c4248548836746cc507878a80f72acc03d8b7102762d4a0d8cc7718f20f0464741af816a1e7c05b41a9862e094a0d3c3ab0dc1058e0b18d24834b08c420c833d0f561eb4414855a8297052c32341a387522a320cec98b131e11c20ccc0d701b20c6c89f4197859a01544854195aca653220c9c3ab164d06463f1883e82c70eac5de4161875630020afc13d027629620aec1390031056e93480550e99055e2ae87c882ab25c41d48a3680c316ac09080610285054e3248a788297054c252814b02f6329a0a9c1550d6e09dc138903882971294ae7414181be25643a9413faea21c12098c1e9010d040e7f3810301ea3b8a096c5550c4d049e4cf813902762c72091c0190756292a08cd7130cee4d8408c411f8d92305208ec7f90d7d0466b8a8a4e822f10e4af5411586da262a053c129014d044e0358d4a8213167447d41058dd223ca080c3170cc103fe06a846c809301240b040fd8be61b6433697750122228c35c8331080d03ee1d18c2a81e322b40ce80f1089234ca078c0f101f30674af4806b1a6903c660280f10c9e34d2078c8ad01e234b43368c0501f21bc4aa788a90f6503e63228d2e81ef10a4aa740f18c963012077c31114e5038e5c18ce481a74e2433288a92845034609d80d32bc1032e088900481935954492400fa0ee003c80540c781e2530c55740bf8ac22d5a05dc67514ad02c62bc809f80d6026a034c04d14b1019e52c83ad150d01361d5801981760064033896f1541006605d804d154e2aac53592210c8a02fc00c4067809a01a4553404d9556013403380c71552199c44780c900325c4c3c68cfe80cf013455580bb013e019c550409f899e488400c404d9556013405d80c9153225bc2bc938b1542027c44a87d3259215da04fc0c9013e02c2026c8830175006654d8a9f153a33bc52684df009a0344550801909fa1fcc64a86690196124a00cc69f09be1ba44468889082e106c20c8a990cce5c0c64a86710fe6259c52b9719290e21bc439811d0ffe207c4d785d50962040426b87e9251e006442885ef0429034654e8665192a1fcc90284152a9e0194b68404d954e034454d8a9d149a33bc54f8069090a137c374888d11122a84b408c15154617ac33c966d015a189c220971910da3af40ad87f3109e0ffca43832d009a5b62068ca9b153a293454f8a9909a202ac52b40cb889222e2058ca9d153e12142ff92b910da1fccb7b8a9b01622a9c033c06715461904535409f818e2aa43d986f5152617fc1e0809f152902c606380b11551))) (q (ReplayFast.packedGroup 6 0x3fd413a8341002906c6a9f87070de600bcaf48111019200040d88c6d1ada37dc58a8275211d06c601e8315005e015c15f86d70e2a4ddca9f84490d260fb401e85790a1a183c3314057aa7e57a406487070d921bcc01e844911b645642dc808d0a0215e431e812318da31446228c59181204ec082402f83461c1c37995e9007a54fc22482a108ca04440649361259215e4386846300ae0c3c00081d323de1a6c01781b10c1e40f48318a1920c1015e02b83f2836706cc8ba86a7233d06ce35086a322e506c62e191911fea467c5419196834749a4af4953f0192068c46d82bd1b35068e224953f0e0e16e404686c9034607441f982bd22b2140431e84e88347041c0ff419d8722094a0cccbdf17ba19d45f140bb89a202ea0cbc4e50639047e1f58200809b01ac026811f11b20eac4ba411f8746047a0b9c6f510d5058609d8bac811f15ec2f4878d0fad01360268173011b15ec01e404d82e60234026887c811b57a401e819702c215cc04689091192239cb6488ce811b023c04681e9027206d43bc87f5290e0eac4c1416182c203c20cbc197092220020cbc97d07562382093c127024505ce48183ab134105861d588ea82b70e8c6d0411f874e232208cc7a913d101862b6946d08aa4efc030401187b2004207cc0f900320c9c0f48b568217079c0f540d7827604d205ac6d3167501c6734871480b301ac65d403da71200f2028c217157d00f691991d100b2058408f81c9023249a428c8935007a071c02880b507d24d7c15791fb021a0f840ce91d7004601c401d83ef01ae2fdc22e907f2d6e0a8408583652ac618f4307410b801a42044b9891881af046405a810d2e5901c62d381c5292201c40e0908905420034806908120ea41e483782e307b902d608c810b23ae02d401181c510e902d691981190216475c0108265004601640b0811f007a07240e3819d27220f8499380510a3224d493480b517e6035a05aca0d0396070483c85230169035e28c893524d22fdc3d9821f0d96035a085c059023e046401e81c9038e014428c810b06b21cbc0a3821f06ca42244b98aac81af16441b28713032e06ea028d233023207d40cc8059023e072401e81c724d2035c4908519126a4c9c0dd816100a248cc08c8059023e072401e81c724d207d406b89210a3224d4993860f0375035e0ad823c807b04649348161003200f40cc9391033a24842a88641034500f608c81c9023e00f40b080590a3248cc0b98a5314a2052c0ce80d706b2099c0fb85a903622c44575824d291d06c63228564833b0f840d84173839200649198059023e05840b98aff15ce2c4458a855501762c3a0b9c64516022ae45758b1909be15542d48a570ba6185440f86be8297052c32086451611052e583864b1621046691991d100b2146401e811f0392073c0d9811902c20674101817307de11bc3db84710806113417b814b03ed06ce02c851923a248cc0d98119823211ba0d9c0590a3200f40e781f103e606cc0e481610406075c28c8203248611c423788a117ee2fcc0fe80d90aaa540c536821f1f264a5446241f3ad6e22820d9c1f1023e07240b091d1246603c4544839d03ae038c0d98173028e052a0f8c1c90cda1ecc91986c922b2593c0b981f30c12105436e81cf023e00f40b080590a3211bc450843f01b207c40fb81fd0aaa487453685a914a107f6575864515cd07de580864515fd07c68e887b30d9a073c1f4833b03e105ce02c8519246605cc07488a083e707240f941d78392016428c92332c9e456c0b894c903ad073e0e781f58f661b24ad0866500b2146421488af06ad07ce0a381d683c305c43ee915a839f11c40e7840308dd073e8e8803d039211c402c8519033a1ecc366936d2e9a48cc0b8811f02c210f4010805d04ca248410181d707de011c45f81e108de4f7c0e78869048907c61c8813483c33d2c13a911083af05848e8891707de190a0e4c1c912b9046636b93890231073e2e6899c839b2e3c02381e92c39072e50690a10a4644a20e4c59d09ca072401e85ab0a2107262c58d3f2d3a144a0e0c07b0c1e09340ac90af215642a47de9615215906fe1e78392823f166c08f85e880e301c40238c93039a06fcb0e41b1a722302a0d7c26f1471047eb8a816100b214648e892330dae0fbc0d795e5038206c408f81192486080a0d8d1d1035e07043d995e528960fbc91980590a32072cb8a81b08383217c9b08c0a836347440b08059246611c430388370366094a0d7c1af03f65cba0d7d1d107de5c540b080590a3248cc36b8119023e008c4c591d90405047e0e285e08233099c07588a6816b400c1358ffe80e3557430780518c82558a01ec16100b214648e89233023e00644dc80510b4607040e581af016a49a442f915100e20464b8a8cff2e26169c1f7803d0d262fdc0d8961d192606fe94b95c683630724aae817b1392428a05ac1af23a2047c00c923300b2146402885a30396245c1f58a0103f60fbc0b089b90382052c6559715036609940d88021016a18820d7c9b900a21f7c0a34051839e06bc0e7926900b214649198051201e047c00c80f10aba26e40b081d303ae03540ec939107c2475c44280212712302c5a9826516c606fc91e41d780a2073c02c851906b2171c2cf83e1098a00f20e9c1d322a5073e02c851924660144807811f0032073c1788916839f) (q (ReplayFast.packedGroup 6 0x3be02586c30d821b5c07582e7061e00141bf8178813b011c02586d7013600a401986d90db603b404e9653272253240b780ef13c6067204ec0330e221b6436b86db1d36257c2be8457147e1972023c0290dae00cc38886d90db608f40ca809d13560fbc18482ed171228fc2be8e9a80531b5c01986d901aa0364086810f02160c54023806b0136265473f8e3102d6060c0148e628217043c08680d50dae00cc36c810b0136048c32681e482171b5c1bf8e831226060c085802912c100de36c86d7006d066e6c58d870cea36120cac6d90d861b0436b86df2d6e0c84002895e82fb1b6436b8b68808f1b6486888cd047900ce02380a5006505ae36c86db030605f472f81951ced042e0858e78808f066c0b58353008e0fbc36c86d70056026c0e7804b047a265473f8e7702fa05dc71891fb1cc5073e36b8047033605ac015835307de00cc28c86d90d861164b6a9613099a073c11e89d9132a39fc7188e771d320e2474b41cf8dae066c36c802b292a009402386c7119a3f841ce87f682d7066c38886d90dae1b6c387802b013a012ca4a81ad013604ec0b5409d8db21b5c11e809c833b38ac0be8e6083371b5c1bd81018e221b5c36d870f028e0402052c6c32d9d025ea64813b00e1011e04b8047014a012c38780330d860ba44fe82cb2d9d025e02380a50096280c01986d706ee3abc38886c30e1e01ac4ea809719565614a6740a582d21b5c1bb86d9047a3a5421880a52e4202841dc8eae808f011c0b4cd47138903be36b86db14de397a023c6c10d8e1b5c02382e905ce5d02023c169009650c490f976d1df61b6411e87110dae0dfc48989ab1d0610c4077804682d327cc01986d90dae01144fe96370542184c28c86d70db611641bf891313963a0c75a8eb309622a0c1c4844b1d6239e43e681690e865d348f3896082f31b0436386d705d20b941758369072227543ce8ec082d7051c03840338066037e36c80de821738dc0be8e8281bf1b5c4af4033804a037c01987110e1e4b6c5c48efb098e5042054c9951cc500ce06f87110dae1b6c3878033257e0402019c04b021649ac01986c10d8e1b5c054410b8dae05ac1bd8a2e820329bc03840df81be1b5c02586d9047a036c4d540ef82fa06240f78e791d6e2e3c29985e481bf1b5c36c804b047a0c4c36d80df013626547188e9529f639fc0c1921881bf012c01586d70db208f41bd8e9501b701ac4ca40338096036ca8282e70db21b6c1338263004200cc0a480df1c6238dc023835329f638b443d8e2e81bf00ac02586d90dae265404d89ab1d2a398c0c1817907de0d4c73a40dba6b65862069c139060102561c880ff1311019600c8b590272341200ec01d2bd2036a00ec01d0cca034c3df9254803b488406d95e9003a078404a401d803a199423d80db2bd2034ca1d84cf007a51c4189925500ca459c30896e70d92484c232870707d253ec08080df089a091206fc01d0cca11ec3124095803a199423d80db28e25b9c8b386c90e0e04041294065a4aa19c4a3880db2bd2488406984cf12de00f42a9801d26be456c03294c9082a02549f383e92b7a037a04ac665003a025423d819c81bf00641d58a2281b751c400e866501b60f0c5d1954f2da610dc11d40db8cca036caa785f30335036ea38801d2dda495204cc1d12e4100c601e8814803b112400e8e8c8023042c008401daeea112426786d901de00740e997750db2133c22480ef003a00c407e8fe11136133492a40318db2133c224977501de0074336835900623f8414f403181de133c36c84492eea074c00ec099003a00c406e8863039e036c06f85c683a70ce44c041cf8f221b4436688df0692036c1ef41cb85621e420cdc6f12712117c31b40ef839636943c7866d0122123cbba8449039e074cb9290c501de066c1ef41d3839619b4048848f2eea218c4c081a10695073e6d284290cda081c30541cb891e1b44bb886cf0b3206844c041c983b20a7a0e2c5ad19e5070637c90370796526490688f8837719acbb9404d809a1d520dac04d0975033e02680ce8367106411881a50d761af4302968b074106c617982e707e1068e6d585c51b2d04de20a812c82235994b7b40f38816104c31d402784b6009a017c06b006d009e93483f9062a475c029802107c200bc013801508920a840798111013d03ce815903d20c20034832895f04de180ca0080f3091a184c000865b0e96418c3f797950a5241aa088c3f9062a475c02983e1005e0054224806b292a04ec65781ac804f0054091844907f20c549af802f07c2475c0299495022240f48308603004d044609b805780d62cca017c31526be0f84ad1401588921c1ca9f803d2bd21bcc3648553002a0fe41fa9655062a0ebc000802f0b421c349af91d722b2014c08885b90246140431e8056822309bc0a590e5213e05dc81e402f807a15ecaf487070de6044400a83f5075e0fe401e85532a7e112401781a300ae048a0d1c4492a7e57a438386f3002a0fe4088802f2caa000413a8f0d0d263e040d186a11ef5068e6f98d6b02b22c42017d6550002186401782750d263e02017c1230d261e6a00ad5e92a7e112401780c9002a366c2dc86930365015e60f8c6d18a231640ac872d0b521af438e40158e0e00bc02b953f08920c5419d869307da57a4064800103461bcc08881b10c323e0485f916d2316) (ReplayFast.packedGroup 6 0x5067f890dd03564192075c0eb00b20502035c2b505f209fc33a869f2bd6033432585b500d605ac41984d1108906560ca80cc83ff08dc13441eb836607aa0fbc45d273200d40118478832f0eac08986eb024104ce046813314dd063e224800a82cb063c33a8164826704cc0cb41d3a17205dc87b4113822606761d5816e832b52540a2c3ab03b9042e2ce859081ff005c0668641021611244af40e58af200f2019d5e9006502d619880b4800b039c002409987da026204ec0d901fd0026004809c81bb21ac07240858ab20212002c0dd0009020e04181f70225043e2aa8a5681fb157452b40838106525a06fc249244e2692041c14526fe07640fb8113021e037c2f98113032a19b40e980fd0136067433680912eea074c07884d114ae154c04189d7240d043e0878645002d014e2f986f900a507f632280fd002d07de224809283eb051c10083432ac640ca0f9c23d117e07340f8ceed04ea40e20b4c3ab020505360b48165028a06cc0a641ed8d1e1ab20f5c3ab0201079e1d5812080d701ac42340cd80d603320cdc06b03350796035871a833301ac0cc41e180d6194a0eec06b10c9076603589a8835b01ac0d641d780d61e720e9c06b134507460358904839f01ac32a41c180d637e20ddc06b1af506760358d2a832b01ac686418f80d636fa0bec06b175105e60358bca82df01ac5ef416b80d6316a0b4c06b18e905960358dc082a701ac6c5414d80d637820a4c06b1af105160358d4e824301ac5f1411d80d6314a087c06b181d042e0358c34821301ac5e0410380d62de2080c06b176d03be056806b2ce9037e0358d4f0156044a029c33100a5036e09c95430ab23902066ca691a75031e3338050816715cc01e40b1874614d2054c28b04fa09e493e8eec814f5c540b140038006029a004c0030011029600189b2813b000c1f3409b800652a204bc0030bf9022600186e480ff000c9f7407180064c2a037c0030819018e00189ce80bf000c91f4059800655f2029c0030da900464418010808b1bbc1a34011a8ee15d42168caf008a4efc02987970112017c031924708920042029c0532d0214bca3b857501624efc035806f0e321c0403883ad00b2333c0988cc280e31c043258b3280df385c70a8e011bde2f540988e1880c705344cc405f92b60422008c06b06fa0042029c4e5085a32bc2d293bf00a649a42358bf700de165a029c5a503761e5c4af40458a5e4efc4418cf700a65a04022825306620702029c42d0fbe32bc2d293bf00be014c2358121257e2662029c42d0fbe139465785a5277e017c23580532d35017e2728bf7123e13246ab405d80065662028c0030e29013626f811d1335011eb8d837480830f140f687bd009900fe95c947f2ded00ee2aa87c8806f000c8e140338cda00a6519803c8007000c36c870f0052015411e941f04322182014c0330db6051c3878029006e0b3403586d90dae02a201bd269000500ae5d68ebf01e1000e001802911a1000e015802901be184c0018037008238d47518e9d2c164a6493b873500521b6436d93f901023a4c01d803f2ca605247334041806e000c06f8613005600a436c870f00e208f4b2982a11a92008410480412c16014475082d32ada4abc93b87a10e6a0c141f1804680a31a9c2dc40478db6020401f814912c1010601b807f0b7100de015804104fa00da020c0290056011a001c02b0052000c0208047808e3a72020c00304fa000c0158037808e38ca001c03725c20864a0f806300be00ec36c823d054200ac01485b90006040c03f86a71d42396c1698081018e1cf43d19600800700a47558e351c9e3aa400183b2806f037c309802b00521b6436186c10dae1b6c38780510b7201c47558e351d263a74020820b0c6e00dc15082cd014a219c0b284530e6a19243019277035a314c754825500ba117c066843d1d5a12142aa94f880e300ac02885b900e201fe3538e3e80e300ac02885b900e21a9c750407181be00ac02885b900e20104309818f2b3501c63538e9880a301440388e3104e23a42038c277028901460148e351d2609b474e403781be184c0158029040616e401b86a71c7e3a8474c960b04ae566a01bc6d70db200a406d8e9280571b6436b895f00a21b5c36c949506f600ac01b405180523a9c309805100e21a8c3538ec90c5a3b14235807f00c627b203fc27d0052582c36c86d70e1e3a64020942d1d8e26f472d82cd055a24cc4ca407180a209f42dc40519c7e1a9c01487110db21c3c2dc82791c62085c4f68051047a018c2558e291a9238ec655848d005605f2025c63d02a500de1d58036808f00a413a82731c6900ce36b86db14dd00a6b16806b008e05a401483ef020100a636b86d90db600a4025823d132a051c4f18e628053011c01481950db601c40a386d90dae1b6c0d6809b292a04ec0198e611cbe05fc43d8e7126ba475c1f0857d00fe02cc7368e6f091a05f2038c7110d8a07540ee8592808f1b5c01486d9008e265402580ef01da0c94038895f005200cc38886d70db6115c32e8a3f10b101c602586d7013600cc38886d90d861b0436386db0e1e0fbc1f6895f292a06b422b813b0c6e01c49f995ed06d60b2a023c6d7013600a438886d90db61c3c023804b01de0c9404e83ef1d2a52540d69653012d027602380ef0dae026c01987110db602742a985e90651)))) (q (q (ReplayFast.packedGroup 6 0x1c45b5401f8016017c01e855328b21fcc40d87f10ffa023407895e90832044426f85ed00321ba42d4803f025a007c2e992110baa149c17181bd0d060e0c08d820f065e134c4b580ce80bf002c00c808d01e200e4027805d007a154c6888d0700be00746918c03015a2d7402dc13903d2016a02fc05d1a5201cc02e805f082a00e4688804f1a0e1064691954f0cda25c202fc05d1a52002c02e803d00320234078804f1a0e134401c8d110aa6037c5ae404f80160174027805f00c20074af480ad00ca34a4039c1630c8a300a032c03900ca345c60086451a3501960058019011a03c40328b6716c619cc03940658016006404680f103d2019406d8cd70c8a336a030c00b00320234078805d0072348c68a8b6101a634f202fc00b00320234078804f00ba00e4b4095e91a4634545b0806119a9013e005805f007202344c38a432e0657a40788019028e19c41e8805d009e2d74039c49516d5013e2ff823d00ba07a409c8071009e40f41f7902480e307a406980db19b9017e005805d00720234078801900be34a468d806b96ce034c6a6405f80be192c58e806580160234078801900ba300c0698c1080c307a406d405f8072347c0058019007201746888b5b011a03c409880ac80bb02cc005405782c203c2028c82d105e49dc39f825501820202025c077015209ec81d4043835e07c2001c00b00a200e401580b300060d9400e8669018e558c491893b14c20ea403283d102220552001c00b007202cc01595e9028e00f438185530c8a192c30795630be65a04af2800314c224ec17f83a90032019426880430d52212c40f87a9050d010e33a895080730394005403780be197a018c2010a56282a017d53f0015008e0b18d670b5235b200bc1472065004e018800a80234e24005c093002600440ec800b0a5e04aa008c01703c2063c0098011002e020c04f8061073a044c07181bb02a6066c01180fc802f002c041818f02260eac00b402181ce48d2009c00b0106076400583ab0026005c01040138026024c0058133075604040818057006e0cac0be81a5138e0332009c0930016004c0ec402381c613440a440218126063c089401f89be1ba4392401b8d9e13cc3714013abd2006c01095e910c6004a00dd5e910c60cc400d8023003e1bec00984eb0472025a00fc01b0046007caf483cb29320a4c1f1886301ba1b240ff80fe803757a4224949903ae1a4c149903710c60cc400981a10572026c017859d003500be0a18a6f04821044183857d211100860499499052640dc43180210482014c09784f10071008604984490472065200bc179012611240cc81210042042400b80cd005e024a00bc66d00ae191400b8a212a9e04dc080402f88920772010c093089200bc0e881fd00ad004e0498013033e112406a80e9037e020c0ce81e5028a192c06640138126004c18783cd0522526449740138126012c2cd95e500ba03bc224895f026600dc0418013206e52641e58827034209fc04a809f00e616ec01084e50216227c2ba8d3e804303340a680210cea05940f585b880430334b7a8835023a06b2009c04b00ba01ac2cd8093125e008400985970b220e342dd82c509c2250a009c0930b36026c099803707c60e042398043072e0b142c694150bca0fac98b80128087024c2cd95e501de0334041844904fe0a4c02194390b2620c42d3816910e2065a010c04b00ba024c224859b2bca257c01b86cb0d9e0084b3b858f116a4ea41cb402189ca024c025805d00d624bc2cd813308920f8c1c08021281a110c2ca85e5071a0fac0a382c524d2004e0098150804324bc224859b2bca257c01b802101da07ec4a140218d9e1b2c2cd80d90b7616541c682c5016e008413084570c7501ae049859b0136233415a85bb29320e4404c85e480bb024c224859b2bca257c01b86d30d9a1b44198805d119a02242dd85912cee22d431d405d86621b3436980930892166caf2895f006e0164497838b00d6165cb3b80f28097024c1f18129028a03fc04981290662012c02e86d10892051408388b70d9a1b4c1f18059016a01c43898b13058e02bc1c780ed0ea61662038c09307c6112404181290d9a1b4402e833103ce05143698059016a041c03880eb01d9041e36686d307c6233404480ff0da21b3431984cb128903ae2c8875301fd02d6b3b88b50c7603fa035c5972dc2164a025c04b004604a436980830126079c035805d00e203b405b848102d60b12038c0930892503407786d10d9a1b4c0418145019a02d4162810707ee0e2c2cb859308e622d42d38ebd00e2005a05ac6d30126112413f838f0b2e164c2398359287201841d5883902de05e40be80b5032101ae389859f16261ca405b82ef1681012e0118093089204a4041833103ce051402e80cd01de0ce436686d307c6233424080eb0e261ca40ce806b009503ae2c880eb01fd05ae1c78596828b1b4419b833904d104a60498449010606740498083089204a40b588ed028a03320b5c0ef002e012c066866d0dce19d4bba86772b4610dc4498729034209fc1c988fd2d8504a60f3808280b7106402d411d8fea54a40e0864b023902d6080841902f902763c9812902d901ce028800b00e6218ca4c83cb05220ad404e83f703f216fa039c00b2bca018c4af86f702d607ec0fc856f08b202d40db80732ee216fa0b5c56f0bd1) (q (ReplayFast.packedGroup 6 0xf60178043007a00dc09183972a160004139826f22e6480c892404380161b34383403d800600dc49c4039800600dc03e8a2a806f002c01b8f7b28fa00e201bc03d21ee00dc8cd817f030a42e46489064806f002c01e8579006e074c0a39064806f002c00185730af200dc934803d21ee2b8c64d90650282015c0f780be807b00f401fd47d001500f6005800325921d8c83290b902f6466c2bd82008073000c01c90f7006e080201cc00b00ee06240c18d53233641942b989e0806f002c2bd800b2a6e466c4ef803720ca278485c817f03023dec96490f6806f06140c3817b21ee3dec3b190b88067000cb3940318016000c2bc813e8053000c4e0402780060dd200fc003028e559451d401580060d94018400d80060e9c0e24003803e0eac01c80151766002c0598039002a2eac006801d175e00dc0468bad0052000ca6b83d1104a02e200ac00b001a00a400e801f004e0cac0018039011a02cc019803d002a1c0c2a980d114b6296452e8a671446137c37785a90ce254d4320921d0bd64d4c52f4029801600742248044804f002c00a83730052007c1d5835f08922dda001c0390006003418b83d10006003418b803e801b00a400f8065009a003403080272d920a6a001c0030086012a006c00b016600a4170801e8007002c01e800308c649a40468039028e00a400f802b00ca003400e844917de08f4821903f07560122025c00b007a000c231801506e6168493480b30072051c014895100c2003400e8a430892028411e8ffd208640fc41580488087002c00a804306e6007c025802708920d7a013c00b016600a400a8373004d012e0058015007a000c1b985a124d202cc01c81470052007c025801d06ca00349bf804f091a0eac8058a6302b22efa027c02911aa007a025c00b008600a4025804f0b3e01d412e404f801602cc014801f00722b6cb6482e08097007c01c8a4308920ea41d5962e808700e4026844907a100de01c965f003d000e01c801f0086013c00195870016000c04680592b29000e0058015011a00dc3698373195600cc1cb8391009616140014059803e035c0058059002a0dcc01e801f0aa6521c02587fb07ee04d43b681e30316056447140598016005401b86d306e632ac02e804b07220162025c0150072051c019927d009602a4779405d801602cc0af801e80b3002c0598976806f002c046803d002a0dcc38180370c460162027c00b002a0dcc6558029007a1c0c1f480890da60e440d48992808700e40278043009a0c5c1e840438072051c019802900ba0d9402180650456017c03040658016023401488d3003d0186014966f003d017e00580b3005200541b9805f004f2ddc0138ab880bf002c01c802906ca02cc00f96970f5a1fe4a4382e080bb002c00a83ef007202340a38033003e007418b806903e5013e0058039011a00540a3803300520a2c1b287b50005013601c802900bd01162ab801e806700a42dc84490acd00a60198039003e0f54019803907a201143368029006600e400f83ab0c8a2ec2022c00b008a00cc01c89b907a101160198039008a01346da4045808a192c005804f006600e40598dc4809f002c0198039009e2eb401e8553009a376c05d8dd4809b192c022c03900660f5400f4033803e00cc09e813b02460114026866d00520182026c01f006604ec091803903850116019803900d2007a019c01f075600fc032805d008a00ca014c00b002a0dcc0144045801619b400a8373007a19140598a33001600541b9801f16ea058c1958045133500ce0058067003e00cc5978b2d0be201340598b2680cf002c00a8373163d011600587fb0f5e007c19e876d0fe21ec401e855300890176005801f075600541b9805d06562c7c3258b7280bb002c00f803d0aa6019402e8ca10ff61ebc3b687f10f620cf4059800b002a007c1d5837300ce01ac58f85010c020132035c00b002a0dcc01e85530c962dcc022c159031a011202ec4df00ba019e00f83ab164e192c5dd4065807e002c00f81230756192c4bf803300c3191452f404f811a002a01fc00b011a002c05988b90016007c1d583a9002a0dcc59c8b4516865b245a8402781a6358a00ac00b2bd200bc01c80150c1e049c099807b009e01b200ac00b00c2146401c8147005e007c0138123007e02340278001004a0054271861b0c32418c8358bf3099600d408a8171207a07dc0dc9004807f57a400540278016009caf4806a804f002c01c814700ce418c01e8065011a018428c814f0a4641a41ac82f12056030c2329391004e00fc0e6903c80d700e40a380610a32032a027c02f017a013a033c00b007a00bc01c814708c63bd4af4827d04ea4164b2a800080cb002c0178065003d018600f83ab001600bc059816300c201ac5df801d00cd01ae00580b3005e058c322806080cb57a406481a700010186005801f0166064a02fd679003d013e0d88266807f002c5ed8706803f002c00f804f0032023407880391a0a017c68780d316b1007e005801f007e0074030403f80160194056805f00320234078803d0aa601ac05d95e9007d01ae005806500be0064046806b01e10196005801f015a017c04680f1007200f42a98d15003a346c05d8d1e803f002c056805f011a03c401c803d0aa6007c68f80bb1a36112427c401f801602b402f8019011a03c4af4801f007f) (ReplayFast.packedGroup 6 0xae005864100c9009e036801c8003000419f802680430204025401d804e000200ac3a300be523402e4001807e01c40358099004200b4005804b028e005401780012056191400e4021805e0264025814701120004815801d0c820232000c0710112012c024860f00f600ac126800110b6099c4a8800321e6020c0104089828e012c09380892055026603980708007254403d83b90122000c0ae805c804300841799188808b00641d18044805b00b401ac55f0069000e00180be812f000c0fa401d800613b2005c01d0015025600181a28127000c07c408b8006022a048c0030ac1023e0018492811b000c1a14089800616da041c00314690206b8a800a80ff000c458407d8006059a03cc00328a501de001966680eb000c48040738af6002a038d1d1001501be3d9800a80db1bd4005406b8af2002a034c0031b1d019e0018b9480cb000c6d4406380062e62030c0031741017e001853480bb000c0e240598006363202bc00319e101560018b9680a3000c5ce404b80060802023c003158901160018a548077000c567403980062b4a01ac00317f900960018cf88047000c681401f800630c2007c003185500260018da0800f000c6d740058016008c00286f50e0a051a002c00b00120014003801d0792007c77e827b001d007e0058003000a002400383c90096416ca18926b003a00940869339209e09bc007c23d2085001e0018005063e416c0258228800b002c01d8003007200241e4804b20b627140058003000a01140038519003e011c2e340058006011400480070a32007c1e480510096421482d8005138a003c01a90770c2e387c3258e12806b117401a807f02e9003e00580090792012c82d80052106001c805800f0a3a42042bd846300aa04640a54051808a00241e4854f0096416a022c0030012280c82d804b079100e6001800b000e146400f801d0cd21ad4356803901d207b402880790996420c83b851b21021c0c05240398016000c33486b50632001c28c80250546015c01c85830af65c6c153808f0fae1b3445085db03be07247f09415008a41b201cc0090071015e005803b80125c5401cc0030402281481840098006002c00385190062007c02b84df0012007401c837514521ecc2a984ff0fe6206cb53959500760cc433480630d6a1ab418c805902e60e441c98ceb03da2204149858103aa5e5400740598006002c0048031003a00e4003801f14521ecc2a9805709be13fc3f9881b2d4e00ec33486b5063256541ba8519004a03841e980518006001c1cc866900f21ab4265800e807708f45c790428013002c001801f008e0022016c00307461412004c003006200ec0038009210616a4016905b000a230c028864b02b501460018910805b000c0038009210616a4018803b009603ea004c0030062015c003851900420d64192905b009616e4351810f0511001e0059221000600c400380b10075001e00592210012012c82d8005005a420c02880070c8237c2028c00315f614d4025905b00a240c40f78de880a3000c102402d8006002c01892210a6a00b402883c8805b000c00592210a6a00c402c802d0af637a4028c3a3007500b60058051244200742d3803121024e243eb802d0c82058a02cc0030016172491082010006285c81840518016000c2d380090096416c00280510b92015481885cd210215cc29a81ef15e6192c57b40558006012c4fd905a80a3000c00580510c82192c0038e051bca1bc422c857308de5a0c651863680a3002c00180510ae215cc6ff86451bfa1eecb6e82eb2c6d01466f18ded0c8a001a025c27304fa09e48278efd024a410a004c00b2442028a003c00b0ae2029a002c00b003a000c00580070be61bc430985ff004a0c7c501866d22b2001408b80f70122012c9518efd20ae1764028904f00360022028c275042201440e740078016000c0038efd003e0c7c50192210cda22841e187030af6413cb8e89fb04ea40c409187a901c20374aa540078006043418f8a0307c219b40038da50c221b44364805500de557a02bc0031d0200ea021c0031d0100ee006800b003200ec0a380430ac601640ab91a70ae6015a02cc0030086008c00c8147009a016429a80d316ad016600180590032158c1de83bb00ba015c52b86711299015e00180190b922d74100805680bb00642b19451103a1ffc40d87f303de32fc00185630b921ba42d48a57197a26bc20a843f08d649a402e80212c6e017c7ea90f101ea06d202fc0030e61017600191051fee27ec0da80f522f90166b94800a809315cc005403b8006007c01d835103b602741ec403b8006002c1d781470086172400f800d0076006408f805716ae0c9c024857316b9015e0f481392061013e005856324423442026d2210015012e00582b10096007411f4049a1260124881404b80060312024c17b02fe40c2022c9bb0769010e01c80f0807b160c005403980165c6c0114037ae36002a011c00306ea007a006c00d16b5007e01b81230006007c011912504f209ec13791731ef6328c000401f8016000c0119125006e007401891d10032048c2bd82310686007c52e40238016000c011801d0e0e51f411e86cd007219a496d81cb0d69008e017800b28fa002c00195410e1a00f4a4f964f0002010c8b989f5138a280c8cf97210b8e18641b080232339010e01b82730245))) (q (ReplayFast.packedGroup 4 0x19a40268003004e01bc019800d197d004e0198011009a02040788019011e19a40068cbf00050036018800303de154c2d48c950baa1fcc40c91bb12ce19c4b81800d2dee00a2001c08f00060016005800080070094011801300620174039804900020064078805f0cd2325424a87f30ce25bdcb8180568003000400c83ab008a00060188001000a04ec0214001809a00c40008005005603c40018951001a0d940498139002e2d72001c0310005005e04380ac800300040188005002e03c44a8800d0272158c00d804d16b9006e94d81772905005e0028031006e01ea002c01f006a001403e864500e90016018801f0102008401680f103de00141e48c0119ce158c00b8c02800b00c400f8075010203c4325801b000a5a0468a8d3d020a348c0248096803700c407881c7009d001603a801f011e00bc04080f10c96007400d84d10009006e4318d090036014a017c01f004e00f4078802d03de004c024802f12f6339c674402f80620a12016c01f004e01d4011806f0062017401e80f10092017c0558494802f012400b401f803e00ae01b801c803f01d4018839d00f20e8c02e80330002013402f80150dd216a4a40867f0cfa522404281bd0081002634088130d02007c3408679003a01b401e802b00de002401d804900d6017c02e80d300a1) (q (ReplayFast.packedGroup 3 0xc1d18003000e002400080312e0601340408671012201dc00a8078800f0004001807f0016003c0018669002600240088553000e01640068066800f00c4026805f00ba48143f98c9500c201a4003803900b62552004c00900f9004e018804d00be002c007805d0006106404a8059192a1fcc4cd8046801f020400480030756018a006c03100ba04f40d9800e8017000c1d580548013002c01880030086190400181230276009c1e48009009a00f401880030792005446b40038006002e000800b0115000e000801d0062005c006804d0026000c01b801901e213e41d28c871902002424a401792820036015801901e2) (ReplayFast.packedGroup 0 0xa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41895 : (runProg 6 (evenMask 217) (s41895,get4 s41895 0) p41895).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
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
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h52 h64 h76 h78 h84 h90 h100 h104 h109 h116 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s41895 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3722,Z7041,(R u1 Z3 1)⟩,⟨(R (R Z807 u76 76) u78 78),Z4582,(R (R Z807 u76 76) u78 78),(R (R Z807 u76 76) u78 78)⟩,⟨(R u1 Z1672 1),(R (R Z5078 u84 84) u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u52 Z2564 52),Z5841,(R u52 Z2564 52),(R u52 Z2564 52)⟩⟩,⟨⟨(R Z164 u36 36),(R (R Z3978 u76 76) u84 84),(R Z7163 u104 104),(R Z164 u36 36)⟩,⟨Z1032,(R (R Z4768 u76 76) u90 90),Z1032,Z1032⟩,⟨(R u109 Z1908 109),(R Z5199 u90 90),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨Z2836,Z6298,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z343 7),(R Z4114 u78 78),Z7475,(R u7 Z343 7)⟩,⟨Z1197,(R Z4886 u76 76),Z1197,Z1197⟩,⟨(R Z2160 u58 58),(R Z5350 u90 90),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6745,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z555,(R Z4278 u90 90),Z7729,Z555⟩,⟨Z1447,(R Z4970 u78 78),Z1447,Z1447⟩,⟨(R u109 Z2325 109),Z5578,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3472,(R Z6847 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3763,Z7065,(R u65 Z22 65)⟩,⟨(R u65 Z851 65),Z4666,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1736 u36 36),(R Z5100 u84 84),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2632,(R Z5868 u127 127),Z2632,Z2632⟩⟩,⟨⟨Z265,(R Z4012 u76 76),Z7211,Z265⟩,⟨Z1076,(R (R Z4793 u76 76) u90 90),Z1076,Z1076⟩,⟨(R Z1971 u104 104),(R Z5246 u127 127),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u52 Z2884 52),(R Z6430 u104 104),(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4147 u84 84),Z7518,(R u65 Z418 65)⟩,⟨(R Z1231 u84 84),(R (R Z4907 u78 78) u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2204,(R Z5383 u90 90),Z2204,Z2204⟩,⟨Z3318,Z6768,Z3318,Z3318⟩⟩,⟨⟨(R u109 Z644 109),(R Z4307 u90 90),(R Z7763 u28 28),(R u109 Z644 109)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R Z4990 u78 78) u127 127),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u126 Z2386 126),Z5635,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3547,Z6887,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3824,Z7089,(R u1 Z38 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4720 u117 117) u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1779,(R Z5150 u84 84),Z1779,Z1779⟩,⟨(R u52 Z2670 52),Z6018,(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4054 u78 78),Z7258,(R u7 Z305 7)⟩,⟨Z1118,(R Z4821 u76 76),Z1118,Z1118⟩,⟨(R u7 Z1997 7),Z5293,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2949 121),Z6598,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z462,(R Z4180 u84 84),(R Z7588 u28 28),Z462⟩,⟨Z1358,(R Z4927 u78 78),Z1358,Z1358⟩,⟨Z2233,(R Z5409 u90 90),Z2233,Z2233⟩,⟨Z3372,(R Z6796 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z716 7),Z4372,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1566,(R Z5027 u78 78),Z1566,Z1566⟩,⟨Z2434,(R Z5752 u127 127),Z2434,Z2434⟩,⟨Z3620,Z6906,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3863,(R Z7129 u28 28),(R u65 Z70 65)⟩,⟨(R Z964 u84 84),(R (R (R Z4747 u76 76) u78 78) u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u100 Z1848 100),(R Z5180 u84 84),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6110,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4083 u78 78),Z7367,(R u71 Z327 71)⟩,⟨(R u7 Z1148 7),(R Z4859 u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2091 57),(R Z5330 u90 90),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3020 57),Z6725,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z517,Z4236,(R Z7624 u104 104),Z517⟩,⟨Z1385,(R (R Z4946 u78 78) u90 90),Z1385,Z1385⟩,⟨Z2254,Z5467,Z2254,Z2254⟩,⟨Z3424,Z6817,Z3424,Z3424⟩⟩,⟨⟨Z754,Z4462,Z754,Z754⟩,⟨(R Z1605 u127 127),(R (R Z5055 u78 78) u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R Z2501 u104 104) u128 128),(R Z5788 u127 127),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3672,Z6964,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3732,Z7046,(R u1 Z7 1)⟩,⟨Z811,Z4594,Z811,Z811⟩,⟨(R u65 Z1695 65),(R (R Z5083 u84 84) u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2607 u116 116),(R Z5847 u117 117),(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z3985 u76 76) u90 90),Z7169,(R (R Z188 u76 76) u84 84)⟩,⟨Z1044,(R Z4777 u76 76),Z1044,Z1044⟩,⟨Z1928,(R (R Z5204 u90 90) u117 117),Z1928,Z1928⟩,⟨Z2849,(R Z6330 u104 104),Z2849,Z2849⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4119 u78 78) u127 127),Z7490,(R u71 Z363 71)⟩,⟨Z1206,(R Z4891 u76 76),Z1206,Z1206⟩,⟨Z2166,(R Z5367 u90 90),Z2166,Z2166⟩,⟨(R Z3120 u128 128),Z6752,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z564,(R Z4291 u90 90),(R Z7738 u28 28),Z564⟩,⟨Z1484,(R Z4976 u78 78),Z1484,Z1484⟩,⟨(R u109 Z2332 109),(R Z5585 u127 127),(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨Z3498,Z6855,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3780,Z7070,(R u65 Z26 65)⟩,⟨Z859,Z4684,Z859,Z859⟩,⟨(R u100 Z1741 100),(R (R Z5114 u84 84) u127 127),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2656,Z5954,Z2656,Z2656⟩⟩,⟨⟨Z270,(R Z4026 u76 76),Z7219,Z270⟩,⟨Z1082,(R (R Z4797 u76 76) u90 90),Z1082,Z1082⟩,⟨Z1975,Z5262,Z1975,Z1975⟩,⟨(R (R Z2902 u54 54) u64 64),Z6502,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4156 u84 84),Z7548,(R u65 Z427 65)⟩,⟨Z1235,(R (R Z4914 u78 78) u84 84),Z1235,Z1235⟩,⟨Z2213,(R Z5387 u90 90),Z2213,Z2213⟩,⟨Z3326,Z6776,Z3326,Z3326⟩⟩,⟨⟨(R u30 Z655 30),Z4318,Z7822,(R u30 Z655 30)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5010 u78 78),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2407,(R Z5639 u117 117),Z2407,Z2407⟩,⟨Z3564,(R Z6891 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3830,Z7096,(R u1 Z42 1)⟩,⟨Z922,(R Z4732 u127 127),Z922,Z922⟩,⟨(R Z1789 u36 36),(R Z5155 u84 84),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u52 Z2677 52),Z6042,(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4059 u78 78) u90 90),Z7279,(R u7 Z314 7)⟩,⟨(R Z1126 u94 94),(R Z4829 u76 76),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2021 71),(R Z5302 u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2955 121),(R Z6686 u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4187 u84 84) u127 127),(R (R Z7592 u28 28) u104 104),(R (R Z490 u76 76) u90 90)⟩,⟨Z1368,(R Z4932 u78 78),Z1368,Z1368⟩,⟨Z2237,(R (R (R Z5414 u90 90) u117 117) u127 127),Z2237,Z2237⟩,⟨Z3378,(R Z6801 u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z723 7),Z4402,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1579,(R Z5039 u78 78),Z1579,Z1579⟩,⟨Z2454,Z5759,Z2454,Z2454⟩,⟨Z3641,Z6925,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3880,(R Z7134 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z969,(R (R Z4751 u76 76) u84 84),Z969,Z969⟩,⟨(R (R u100 Z1866 100) u104 104),(R Z5184 u84 84),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u126 Z2813 126),(R Z6130 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4094 u78 78),Z7408,(R u71 Z331 71)⟩,⟨(R u71 Z1163 71),(R (R Z4864 u76 76) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2119 121),(R (R Z5336 u90 90) u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3030 57),Z6732,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z535,Z4248,(R Z7648 u28 28),Z535⟩,⟨Z1389,(R (R Z4950 u78 78) u90 90),Z1389,Z1389⟩,⟨(R Z2264 u36 36),(R Z5498 u127 127),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3430,Z6823,Z3430,Z3430⟩⟩,⟨⟨Z771,Z4520,Z771,Z771⟩,⟨Z1637,(R Z5059 u84 84),Z1637,Z1637⟩,⟨(R (R Z2506 u104 104) u128 128),(R Z5801 u127 127),(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3691,Z6988,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3754,Z7053,(R u1 Z14 1)⟩,⟨(R u1 Z823 1),Z4614,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1703 65),(R (R (R Z5087 u84 84) u90 90) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2612 u116 116),Z5855,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z3990 u76 76),(R Z7192 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1051,(R (R Z4783 u76 76) u127 127),Z1051,Z1051⟩,⟨(R (R Z1948 u46 46) u54 54),Z5211,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2858,Z6350,Z2858,Z2858⟩⟩,⟨⟨(R Z386 u104 104),(R (R Z4127 u84 84) u90 90),Z7497,(R Z386 u104 104)⟩,⟨Z1212,(R Z4895 u76 76),Z1212,Z1212⟩,⟨Z2183,(R Z5373 u90 90),Z2183,Z2183⟩,⟨(R u126 Z3205 126),Z6757,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z599,(R (R Z4297 u90 90) u117 117),(R Z7747 u28 28),Z599⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z4981 u78 78),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R u109 Z2342 109) u125 125),Z5608,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨Z3505,Z6868,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3800,(R Z7077 u104 104),(R u65 Z30 65)⟩,⟨Z879,(R Z4696 u117 117),Z879,Z879⟩,⟨(R u100 Z1751 100),(R (R Z5123 u84 84) u117 117),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R Z2660 u116 116),Z5974,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z289,(R (R Z4034 u76 76) u117 117),Z7224,Z289⟩,⟨Z1103,(R Z4802 u76 76),Z1103,Z1103⟩,⟨(R u7 Z1984 7),(R Z5267 u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z6538 u28 28),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨Z436,(R Z4164 u84 84),Z7563,Z436⟩,⟨(R u121 Z1274 121),(R (R Z4918 u78 78) u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2220,(R (R Z5399 u90 90) u117 117),Z2220,Z2220⟩,⟨Z3337,(R Z6783 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u30 Z664 30),Z4342,(R Z7845 u104 104),(R u30 Z664 30)⟩,⟨Z1554,(R Z5016 u78 78),Z1554,Z1554⟩,⟨(R Z2423 u45 45),Z5650,(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3572,Z6895,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3837,Z7103,(R u65 Z62 65)⟩,⟨Z935,(R (R Z4736 u76 76) u78 78),Z935,Z935⟩,⟨(R u100 Z1793 100),(R Z5160 u84 84),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u52 (R Z2687 u36 36) 52),(R Z6062 u28 28),(R u52 (R Z2687 u36 36) 52),(R u52 (R Z2687 u36 36) 52)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4066 u78 78),Z7298,(R u71 Z318 71)⟩,⟨(R u7 Z1132 7),(R Z4836 u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2044,(R Z5314 u90 90),Z2044,Z2044⟩,⟨(R u121 Z2962 121),Z6715,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z496,(R Z4192 u90 90),Z7612,Z496⟩,⟨Z1373,(R (R Z4936 u78 78) u127 127),Z1373,Z1373⟩,⟨Z2241,Z5425,Z2241,Z2241⟩,⟨Z3385,Z6807,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z739 71),Z4416,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1585,(R (R Z5043 u78 78) u117 117),Z1585,Z1585⟩,⟨Z2472,Z5772,Z2472,Z2472⟩,⟨Z3647,Z6937,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3884,Z7146,(R u71 (R u65 Z125 65) 71)⟩,⟨Z976,(R (R Z4758 u76 76) u84 84),Z976,Z976⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),(R Z5190 u84 84),(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,⟨Z2825,Z6154,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z335 7),(R Z4100 u78 78),(R Z7439 u104 104),(R u7 Z335 7)⟩,⟨(R u71 Z1171 71),(R Z4869 u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z5341 u90 90),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u121 Z3046 121),Z6736,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z543 u76 76),(R Z4260 u90 90),(R Z7690 u28 28),(R Z543 u76 76)⟩,⟨Z1393,(R Z4956 u78 78),Z1393,Z1393⟩,⟨Z2274,Z5515,Z2274,Z2274⟩,⟨Z3443,Z6832,Z3443,Z3443⟩⟩,⟨⟨Z779,Z4548,Z779,Z779⟩,⟨(R Z1653 u94 94),(R Z5067 u84 84),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u57 Z2518 57),(R Z5806 u127 127),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3707,(R (R Z6996 u28 28) u104 104),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3758,Z7061,(R u1 Z18 1)⟩,⟨(R u65 Z843 65),Z4651,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1729,(R Z5092 u84 84),Z1729,Z1729⟩,⟨(R u52 Z2620 52),(R Z5862 u127 127),(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z3998 u76 76),Z7202,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1072 u117 117),(R (R Z4788 u76 76) u90 90),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1959,Z5233,Z1959,Z1959⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z6382 u104 104),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4132 u84 84),(R Z7512 u28 28),(R u1 Z398 1)⟩,⟨Z1224,(R (R Z4902 u76 76) u127 127),Z1224,Z1224⟩,⟨Z2189,(R (R Z5378 u90 90) u117 117),Z2189,Z2189⟩,⟨(R (R Z3232 u61 61) u64 64),Z6761,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z625 u45 45),(R Z4302 u90 90),(R (R Z7754 u28 28) u104 104),(R Z625 u45 45)⟩,⟨(R Z1499 u125 125),(R Z4986 u78 78),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R u109 Z2347 109) u125 125),Z5618,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3521,Z6878,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3808,Z7082,(R u65 Z34 65)⟩,⟨Z909,(R Z4706 u127 127),Z909,Z909⟩,⟨Z1755,(R Z5142 u84 84),Z1755,Z1755⟩,⟨(R Z2664 u116 116),Z5994,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z296,(R Z4044 u76 76),(R (R Z7252 u28 28) u104 104),Z296⟩,⟨Z1109,(R Z4810 u76 76),Z1109,Z1109⟩,⟨(R u7 Z1992 7),Z5282,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2945 57),(R Z6558 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z453,(R Z4172 u84 84),(R Z7578 u28 28),Z453⟩,⟨(R u121 Z1280 121),(R Z4922 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2226,(R Z5405 u90 90),Z2226,Z2226⟩,⟨Z3353,Z6790,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z707 7),Z4359,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1560,(R (R Z5020 u78 78) u127 127),Z1560,Z1560⟩,⟨(R u109 Z2428 109),(R Z5724 u127 127),(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨Z3609,Z6900,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3859,(R Z7118 u28 28),(R u65 Z66 65)⟩,⟨Z942,(R (R Z4742 u76 76) u78 78),Z942,Z942⟩,⟨(R u100 Z1799 100),(R Z5173 u84 84),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2732,Z6078,Z2732,Z2732⟩⟩,⟨⟨(R u71 Z322 71),(R Z4071 u78 78),Z7309,(R u71 Z322 71)⟩,⟨(R u7 Z1141 7),(R Z4854 u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2055 u36 36),(R (R Z5323 u90 90) u117 117),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6719,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z503,Z4219,Z7617,Z503⟩,⟨Z1378,(R (R Z4941 u78 78) u90 90),Z1378,Z1378⟩,⟨Z2246,Z5438,Z2246,Z2246⟩,⟨Z3413,Z6812,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z746 71),Z4435,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1601 u127 127),(R Z5048 u78 78),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2481,Z5777,Z2481,Z2481⟩,⟨Z3663,Z6948,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z155,Z3967,Z7154,Z155⟩,⟨(R u52 Z983 52),(R (R Z4763 u76 76) u84 84),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R Z1895 u45 45),(R Z5194 u90 90),(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨Z2830,(R Z6194 u28 28),Z2830,Z2830⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4106 u78 78) u117 117),(R Z7449 u28 28),(R u7 Z339 7)⟩,⟨Z1182,(R Z4874 u76 76),Z1182,Z1182⟩,⟨Z2145,(R Z5346 u90 90),Z2145,Z2145⟩,⟨(R u121 Z3059 121),Z6741,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z548,(R Z4272 u90 90),Z7719,Z548⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z4964 u78 78),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u100 Z2282 100),Z5540,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3454,(R Z6841 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z794,Z4566,Z794,Z794⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z5073 u84 84) u90 90),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u121 Z2547 121),Z5814,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3713,Z7037,Z3713,Z3713⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3725,Z7042,(R u1 Z4 1)⟩,⟨(R Z808 u78 78),Z4584,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R u65 Z1689 65),(R (R Z5079 u84 84) u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u52 Z2576 52),(R Z5842 u127 127),(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨(R Z165 u36 36),(R (R Z3979 u76 76) u84 84),(R Z7164 u104 104),(R Z165 u36 36)⟩,⟨Z1034,(R Z4773 u76 76),Z1034,Z1034⟩,⟨(R Z1920 u117 117),(R Z5201 u90 90),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2839,(R Z6310 u28 28),Z2839,Z2839⟩⟩,⟨⟨(R u7 Z344 7),(R Z4115 u78 78),(R Z7479 u104 104),(R u7 Z344 7)⟩,⟨Z1200,(R Z4887 u76 76),Z1200,Z1200⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5351 u90 90) u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3107,Z6749,Z3107,Z3107⟩⟩,⟨⟨Z557,(R Z4279 u90 90),(R Z7734 u28 28),Z557⟩,⟨(R u30 Z1448 30),(R Z4972 u78 78),(R u30 Z1448 30),(R u30 Z1448 30)⟩,⟨(R u109 Z2326 109),(R Z5580 u127 127),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3475,Z6850,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3775,Z7067,(R u65 Z23 65)⟩,⟨(R u65 Z853 65),Z4667,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1738 u36 36),(R (R Z5101 u84 84) u127 127),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2651,(R Z5869 u117 117),Z2651,Z2651⟩⟩,⟨⟨Z267,(R Z4014 u76 76),Z7214,Z267⟩,⟨Z1077,(R (R Z4794 u76 76) u90 90),Z1077,Z1077⟩,⟨(R Z1972 u104 104),Z5258,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u52 Z2885 52),Z6450,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4150 u84 84),(R Z7522 u28 28),(R u65 Z421 65)⟩,⟨Z1232,(R (R Z4908 u78 78) u84 84),Z1232,Z1232⟩,⟨Z2207,(R Z5384 u90 90),Z2207,Z2207⟩,⟨Z3319,Z6770,Z3319,Z3319⟩⟩,⟨⟨(R Z646 u78 78),(R Z4308 u90 90),(R Z7765 u28 28),(R Z646 u78 78)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5005 u78 78),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u126 Z2388 126),Z5636,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3550,Z6888,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3825,(R Z7090 u104 104),(R u1 Z39 1)⟩,⟨(R Z915 u90 90),Z4723,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1782,(R Z5151 u84 84),Z1782,Z1782⟩,⟨(R u52 Z2671 52),Z6030,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4055 u78 78),Z7261,(R u7 Z306 7)⟩,⟨Z1121,(R (R Z4825 u76 76) u127 127),Z1121,Z1121⟩,⟨(R u71 Z2016 71),Z5296,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2951 121),(R Z6610 u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R Z4182 u84 84),(R Z7589 u28 28),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨(R Z1363 u28 28),(R Z4928 u78 78),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2234,(R Z5410 u90 90),Z2234,Z2234⟩,⟨Z3373,Z6797,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z719 7),Z4380,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1571,(R (R Z5028 u78 78) u127 127),Z1571,Z1571⟩,⟨(R u109 Z2438 109),Z5754,(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨Z3632,Z6919,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3866,(R Z7130 u28 28),(R u65 Z71 65)⟩,⟨(R Z966 u84 84),(R (R Z4748 u76 76) u78 78),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u100 Z1853 100),(R Z5181 u84 84),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6114,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4084 u78 78),Z7398,(R u71 Z328 71)⟩,⟨(R u7 Z1149 7),(R Z4861 u76 76),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2112 121),(R Z5331 u90 90),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3021 57),(R Z6726 u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z518,(R Z4239 u117 117),Z7627,Z518⟩,⟨Z1386,(R (R Z4947 u78 78) u90 90),Z1386,Z1386⟩,⟨Z2255,Z5478,Z2255,Z2255⟩,⟨Z3425,Z6818,Z3425,Z3425⟩⟩,⟨⟨Z758,Z4464,Z758,Z758⟩,⟨Z1606,(R (R Z5056 u78 78) u127 127),Z1606,Z1606⟩,⟨(R Z2503 u128 128),Z5796,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3677,Z6978,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3750,(R Z7048 u104 104),(R u1 Z9 1)⟩,⟨(R u1 Z814 1),Z4602,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1698 65),(R (R (R Z5084 u84 84) u90 90) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2608 u116 116),Z5850,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨Z194,(R (R Z3986 u76 76) u90 90),Z7179,Z194⟩,⟨Z1046,(R Z4778 u76 76),Z1046,Z1046⟩,⟨Z1931,(R Z5205 u90 90),Z1931,Z1931⟩,⟨Z2850,Z6334,Z2850,Z2850⟩⟩,⟨⟨(R u71 Z365 71),(R Z4123 u84 84),(R Z7491 u28 28),(R u71 Z365 71)⟩,⟨Z1207,(R Z4892 u76 76),Z1207,Z1207⟩,⟨Z2173,(R (R Z5369 u90 90) u117 117),Z2173,Z2173⟩,⟨(R Z3121 u116 116),Z6753,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R Z569 u28 28),(R Z4294 u90 90),(R Z7740 u28 28),(R Z569 u28 28)⟩,⟨Z1485,(R Z4977 u78 78),Z1485,Z1485⟩,⟨(R u109 Z2334 109),(R Z5586 u127 127),(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3500,Z6856,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3782,(R Z7072 u28 28),(R u65 Z27 65)⟩,⟨Z864,Z4688,Z864,Z864⟩,⟨Z1746,(R Z5120 u84 84),Z1746,Z1746⟩,⟨Z2657,Z5958,Z2657,Z2657⟩⟩,⟨⟨Z271,(R Z4027 u76 76),Z7220,Z271⟩,⟨(R u30 Z1084 30),(R (R (R Z4798 u76 76) u90 90) u127 127),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R Z1976 u104 104),Z5263,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2908,(R Z6514 u104 104),Z2908,Z2908⟩⟩,⟨⟨(R u65 Z428 65),(R Z4161 u84 84),(R Z7557 u104 104),(R u65 Z428 65)⟩,⟨(R u57 Z1239 57),(R (R Z4915 u78 78) u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2214,(R Z5388 u90 90),Z2214,Z2214⟩,⟨Z3328,Z6779,Z3328,Z3328⟩⟩,⟨⟨Z657,Z4328,(R Z7824 u104 104),Z657⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5012 u78 78),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2409,(R Z5642 u127 127),Z2409,Z2409⟩,⟨Z3568,Z6892,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3831,(R Z7097 u28 28),(R u1 Z43 1)⟩,⟨Z924,(R (R (R Z4733 u76 76) u78 78) u84 84),Z924,Z924⟩,⟨(R Z1790 u36 36),(R (R Z5156 u84 84) u127 127),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u52 Z2679 52),Z6046,(R u52 Z2679 52),(R u52 Z2679 52)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4060 u78 78) u90 90),Z7287,(R u7 Z315 7)⟩,⟨(R Z1127 u94 94),(R Z4832 u76 76),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2022 71),(R Z5308 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2956 121),Z6690,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R Z4188 u84 84) u127 127),(R Z7593 u28 28),(R (R Z491 u78 78) u90 90)⟩,⟨Z1369,(R (R Z4933 u78 78) u117 117),Z1369,Z1369⟩,⟨Z2238,(R Z5415 u90 90),Z2238,Z2238⟩,⟨Z3380,Z6802,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z725 7),Z4404,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1580,(R Z5040 u78 78),Z1580,Z1580⟩,⟨Z2459,Z5768,Z2459,Z2459⟩,⟨Z3642,(R Z6927 u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3881,(R Z7136 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z971,(R (R (R Z4752 u76 76) u84 84) u90 90),Z971,Z971⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),(R Z5185 u84 84),(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨(R u126 Z2815 126),Z6134,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4095 u78 78),(R Z7413 u28 28),(R u71 Z332 71)⟩,⟨(R u71 Z1165 71),(R Z4865 u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z5337 u90 90),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u57 Z3031 57),Z6733,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z538,(R Z4253 u90 90),(R Z7649 u28 28),Z538⟩,⟨Z1390,(R (R (R Z4951 u78 78) u90 90) u127 127),Z1390,Z1390⟩,⟨(R Z2268 u36 36),Z5500,(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨Z3437,Z6826,Z3437,Z3437⟩⟩,⟨⟨Z774,Z4531,Z774,Z774⟩,⟨Z1638,(R Z5060 u84 84),Z1638,Z1638⟩,⟨Z2507,Z5802,Z2507,Z2507⟩,⟨Z3692,(R Z6992 u28 28),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3755,Z7055,(R u1 Z15 1)⟩,⟨(R u1 Z825 1),Z4615,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1704 65),(R Z5088 u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2613,(R Z5856 u127 127),Z2613,Z2613⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z3994 u76 76),(R Z7197 u104 104),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1054,(R (R Z4784 u76 76) u90 90),Z1054,Z1054⟩,⟨(R (R Z1949 u46 46) u54 54),Z5216,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z2872 u117 117) u127 127),Z6358,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨Z387,(R (R Z4128 u84 84) u90 90),Z7498,Z387⟩,⟨Z1217,(R Z4896 u76 76),Z1217,Z1217⟩,⟨Z2185,(R Z5375 u90 90),Z2185,Z2185⟩,⟨(R u126 Z3207 126),Z6758,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z620,(R (R Z4298 u90 90) u117 117),(R Z7750 u28 28),Z620⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z4982 u78 78),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R u109 Z2344 109) u125 125),Z5610,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨Z3506,Z6870,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3803,Z7078,(R u65 Z31 65)⟩,⟨Z882,Z4700,Z882,Z882⟩,⟨(R u100 Z1752 100),(R Z5124 u84 84),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R Z2661 u116 116),Z5978,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z292,(R Z4038 u76 76),Z7227,Z292⟩,⟨Z1105,(R Z4803 u76 76),Z1105,Z1105⟩,⟨(R u7 Z1986 7),Z5271,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),(R Z6542 u28 28),(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z440,(R Z4166 u84 84),(R Z7568 u28 28),Z440⟩,⟨(R u121 Z1276 121),(R (R Z4919 u78 78) u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2222,(R Z5400 u90 90),Z2222,Z2222⟩,⟨Z3341,Z6786,Z3341,Z3341⟩⟩,⟨⟨(R u30 Z669 30),Z4350,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1556,(R (R Z5017 u78 78) u117 117),Z1556,Z1556⟩,⟨(R Z2425 u45 45),(R Z5652 u127 127),(R Z2425 u45 45),(R Z2425 u45 45)⟩,⟨Z3575,(R Z6896 u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3840,Z7104,(R u65 Z63 65)⟩,⟨Z938,(R (R Z4737 u76 76) u78 78),Z938,Z938⟩,⟨(R u100 Z1794 100),(R Z5163 u84 84),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u52 (R Z2689 u36 36) 52),Z6066,(R u52 (R Z2689 u36 36) 52),(R u52 (R Z2689 u36 36) 52)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4067 u78 78),Z7300,(R u71 Z319 71)⟩,⟨(R u7 Z1135 7),(R (R Z4837 u76 76) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2045,(R Z5317 u90 90),Z2045,Z2045⟩,⟨(R u121 Z2963 121),Z6716,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z497,Z4200,(R Z7613 u104 104),Z497⟩,⟨Z1375,(R (R Z4937 u78 78) u90 90),Z1375,Z1375⟩,⟨Z2242,Z5426,Z2242,Z2242⟩,⟨Z3386,(R Z6808 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z740 71),(R Z4418 u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1590,(R Z5044 u78 78),Z1590,Z1590⟩,⟨(R (R Z2475 u46 46) u64 64),Z5774,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3649,Z6939,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3885,(R Z7147 u104 104),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u52 Z977 52),(R (R Z4759 u76 76) u84 84),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨Z1871,(R (R Z5191 u84 84) u127 127),Z1871,Z1871⟩,⟨Z2826,Z6158,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z336 7),(R Z4102 u78 78),(R Z7444 u28 28),(R u7 Z336 7)⟩,⟨(R u71 Z1172 71),(R Z4870 u76 76),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z5342 u90 90),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u121 Z3047 121),Z6737,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z544 u76 76),(R Z4262 u90 90),(R (R Z7692 u28 28) u104 104),(R Z544 u76 76)⟩,⟨Z1427,(R Z4960 u78 78),Z1427,Z1427⟩,⟨(R u100 Z2276 100),Z5516,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3445,(R Z6834 u104 104),Z3445,Z3445⟩⟩,⟨⟨Z780,Z4554,Z780,Z780⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5070 u84 84),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u121 Z2535 121),Z5808,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3708,(R Z6997 u28 28),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3759,Z7062,(R u65 Z19 65)⟩,⟨(R u65 Z845 65),Z4654,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1732,(R Z5095 u84 84),Z1732,Z1732⟩,⟨(R u52 Z2623 52),(R Z5864 u117 117),(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4006 u76 76),Z7203,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1073 u117 117),(R (R Z4789 u76 76) u90 90),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1960,Z5236,Z1960,Z1960⟩,⟨(R Z2876 u127 127),Z6386,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4136 u84 84),Z7513,(R u1 Z401 1)⟩,⟨Z1228,(R (R Z4904 u78 78) u84 84),Z1228,Z1228⟩,⟨Z2194,(R Z5379 u90 90),Z2194,Z2194⟩,⟨(R (R Z3233 u61 61) u64 64),Z6764,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z637,(R Z4303 u90 90),(R (R Z7759 u28 28) u104 104),Z637⟩,⟨(R u62 (R u30 Z1504 30) 62),(R (R Z4987 u78 78) u117 117),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R u126 (R u109 Z2377 109) 126),Z5623,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,⟨Z3524,Z6884,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z35,Z3818,Z7084,Z35⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4708 u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1758,(R Z5146 u84 84),Z1758,Z1758⟩,⟨Z2665,Z5998,Z2665,Z2665⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4046 u76 76) u127 127),(R Z7253 u28 28),(R Z297 u78 78)⟩,⟨Z1112,(R (R Z4812 u76 76) u127 127),Z1112,Z1112⟩,⟨(R u7 Z1993 7),Z5283,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2946 57),(R Z6566 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z456,(R (R Z4176 u84 84) u117 117),Z7581,Z456⟩,⟨(R u30 Z1305 30),(R Z4923 u78 78),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2228,(R Z5406 u90 90),Z2228,Z2228⟩,⟨Z3355,Z6793,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z710 7),Z4362,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1562,(R Z5023 u78 78),Z1562,Z1562⟩,⟨(R u109 Z2429 109),Z5741,(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3610,Z6903,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3860,(R Z7123 u104 104),(R u65 Z67 65)⟩,⟨Z943,(R (R Z4744 u76 76) u78 78),Z943,Z943⟩,⟨Z1805,(R Z5176 u84 84),Z1805,Z1805⟩,⟨Z2735,(R Z6082 u104 104),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z324 71),(R Z4072 u78 78),(R Z7322 u28 28),(R u71 Z324 71)⟩,⟨(R u7 Z1143 7),(R Z4856 u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2056 u36 36),(R Z5324 u90 90),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6720,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z509,Z4230,Z7619,Z509⟩,⟨Z1379,(R (R Z4942 u78 78) u90 90),Z1379,Z1379⟩,⟨Z2248,Z5441,Z2248,Z2248⟩,⟨Z3415,(R Z6813 u104 104),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z748 71),Z4443,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1602 u127 127),(R Z5049 u78 78),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2484,(R Z5778 u127 127),Z2484,Z2484⟩,⟨Z3665,Z6955,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z158,(R (R Z3974 u76 76) u78 78),Z7155,Z158⟩,⟨(R u52 Z986 52),(R (R Z4765 u76 76) u84 84),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R Z1897 u45 45),(R Z5195 u90 90),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2832,(R Z6214 u104 104),Z2832,Z2832⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4107 u78 78) u117 117),(R Z7452 u28 28),(R u7 Z340 7)⟩,⟨Z1183,(R (R Z4875 u76 76) u127 127),Z1183,Z1183⟩,⟨Z2151,(R Z5347 u90 90),Z2151,Z2151⟩,⟨(R u121 Z3060 121),Z6742,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z550,(R Z4274 u90 90),(R Z7723 u104 104),Z550⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z4965 u78 78) u127 127),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u100 Z2285 100),Z5557,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3469,(R (R Z6843 u28 28) u104 104),Z3469,Z3469⟩⟩,⟨⟨Z804,Z4568,Z804,Z804⟩,⟨Z1659,(R (R Z5074 u84 84) u90 90),Z1659,Z1659⟩,⟨(R u121 Z2548 121),(R Z5815 u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3715,Z7038,Z3715,Z3715⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3726,(R Z7043 u28 28),(R u1 Z5 1)⟩,⟨(R Z809 u76 76),(R Z4586 u127 127),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u65 Z1692 65),(R (R Z5081 u84 84) u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z5844,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R Z166 u36 36),(R (R Z3980 u76 76) u84 84),(R Z7166 u104 104),(R Z166 u36 36)⟩,⟨Z1038,(R Z4774 u76 76),Z1038,Z1038⟩,⟨Z1924,(R Z5202 u90 90),Z1924,Z1924⟩,⟨Z2843,Z6314,Z2843,Z2843⟩⟩,⟨⟨(R u71 Z361 71),(R Z4116 u78 78),(R Z7480 u104 104),(R u71 Z361 71)⟩,⟨Z1203,(R (R Z4888 u76 76) u127 127),Z1203,Z1203⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5363 u90 90),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R Z3118 u116 116) u128 128),Z6750,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z559,(R Z4286 u90 90),(R (R Z7736 u28 28) u104 104),Z559⟩,⟨(R u30 Z1455 30),(R Z4973 u78 78),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u109 Z2328 109),(R Z5582 u117 117),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3491,Z6852,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3776,Z7068,(R u65 Z24 65)⟩,⟨(R u65 Z854 65),Z4668,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1739 100),(R Z5102 u84 84),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2652,(R (R Z5871 u117 117) u127 127),Z2652,Z2652⟩⟩,⟨⟨Z268,(R Z4021 u76 76),Z7216,Z268⟩,⟨Z1079,(R (R (R Z4795 u76 76) u90 90) u117 117),Z1079,Z1079⟩,⟨(R Z1973 u104 104),Z5259,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2888,(R Z6454 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u65 Z422 65),(R Z4152 u84 84),(R (R Z7526 u28 28) u104 104),(R u65 Z422 65)⟩,⟨(R Z1233 u84 84),(R (R Z4911 u78 78) u84 84),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2210,(R Z5385 u90 90),Z2210,Z2210⟩,⟨Z3321,Z6773,Z3321,Z3321⟩⟩,⟨⟨Z653,(R (R Z4310 u90 90) u127 127),(R Z7767 u28 28),Z653⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5006 u78 78),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u126 Z2391 126),(R Z5637 u127 127),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3551,Z6889,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3827,Z7091,(R u1 Z40 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z4724,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1787 u36 36),(R Z5152 u84 84),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u52 Z2673 52),Z6034,(R u52 Z2673 52),(R u52 Z2673 52)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4056 u78 78),Z7262,(R u7 Z308 7)⟩,⟨(R Z1123 u94 94),(R Z4827 u76 76),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2018 71),Z5300,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2952 121),(R Z6634 u104 104),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R Z4184 u84 84),(R Z7590 u28 28),(R (R Z488 u76 76) u78 78)⟩,⟨(R Z1364 u28 28),(R Z4930 u78 78),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2235,(R (R Z5412 u90 90) u117 117),Z2235,Z2235⟩,⟨Z3375,Z6799,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z720 7),Z4396,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1574,(R Z5036 u78 78),Z1574,Z1574⟩,⟨(R u109 Z2440 109),Z5755,(R u109 Z2440 109),(R u109 Z2440 109)⟩,⟨Z3633,Z6920,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z88,Z3868,(R (R Z7132 u28 28) u104 104),Z88⟩,⟨(R Z967 u84 84),(R (R Z4749 u76 76) u78 78),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u100 Z1859 100),(R (R Z5182 u84 84) u127 127),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u126 Z2809 126),Z6118,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4086 u78 78),(R Z7401 u28 28),(R u71 Z329 71)⟩,⟨(R u71 Z1158 71),(R Z4862 u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 (R u109 Z2115 109) 121),(R Z5333 u90 90),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u57 Z3022 57),Z6728,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z519,Z4243,(R Z7633 u28 28),Z519⟩,⟨Z1387,(R (R (R Z4948 u78 78) u90 90) u117 117),Z1387,Z1387⟩,⟨Z2258,(R Z5480 u127 127),Z2258,Z2258⟩,⟨Z3427,Z6820,Z3427,Z3427⟩⟩,⟨⟨Z769,(R Z4466 u127 127),Z769,Z769⟩,⟨Z1614,(R (R Z5057 u84 84) u90 90),Z1614,Z1614⟩,⟨(R (R Z2504 u104 104) u128 128),Z5799,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3689,(R Z6982 u28 28),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3752,Z7049,(R u1 Z12 1)⟩,⟨(R u1 Z817 1),Z4604,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1700 65),(R (R Z5085 u84 84) u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2610 u116 116),(R Z5851 u127 127),(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z3987 u76 76) u90 90),Z7185,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1047,(R Z4779 u76 76),Z1047,Z1047⟩,⟨Z1937,(R Z5206 u90 90),Z1937,Z1937⟩,⟨Z2851,Z6338,Z2851,Z2851⟩⟩,⟨⟨(R u71 Z366 71),(R Z4124 u84 84),Z7494,(R u71 Z366 71)⟩,⟨Z1208,(R (R Z4893 u76 76) u127 127),Z1208,Z1208⟩,⟨Z2175,(R Z5371 u90 90),Z2175,Z2175⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z6754 u28 28),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R Z570 u28 28),(R Z4295 u90 90),(R Z7742 u28 28),(R Z570 u28 28)⟩,⟨Z1487,(R (R Z4978 u78 78) u127 127),Z1487,Z1487⟩,⟨(R u109 Z2336 109),Z5601,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3501,Z6863,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3793,Z7073,(R u65 Z28 65)⟩,⟨Z875,(R Z4691 u127 127),Z875,Z875⟩,⟨(R u100 Z1749 100),(R Z5121 u84 84),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2658,Z5962,Z2658,Z2658⟩⟩,⟨⟨Z272,(R Z4030 u76 76),(R Z7222 u104 104),Z272⟩,⟨Z1088,(R Z4799 u76 76),Z1088,Z1088⟩,⟨Z1977,Z5265,Z1977,Z1977⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),Z6518,(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4162 u84 84),(R Z7558 u104 104),(R u65 Z430 65)⟩,⟨(R u57 Z1250 57),(R (R Z4916 u78 78) u84 84),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2217,(R Z5397 u90 90),Z2217,Z2217⟩,⟨Z3333,Z6780,Z3333,Z3333⟩⟩,⟨⟨(R u30 Z660 30),Z4330,Z7827,(R u30 Z660 30)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5014 u78 78),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2411,(R Z5646 u127 127),Z2411,Z2411⟩,⟨Z3569,Z6893,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3833,Z7098,(R u1 Z44 1)⟩,⟨Z926,(R (R Z4734 u76 76) u78 78),Z926,Z926⟩,⟨Z1791,(R Z5158 u84 84),Z1791,Z1791⟩,⟨(R u52 Z2681 52),Z6050,(R u52 Z2681 52),(R u52 Z2681 52)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4062 u78 78),Z7294,(R u7 Z316 7)⟩,⟨(R Z1128 u94 94),(R Z4833 u76 76),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2023 71),Z5310,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2957 121),Z6713,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R Z4190 u90 90),(R Z7594 u28 28),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨Z1370,(R Z4934 u78 78),Z1370,Z1370⟩,⟨Z2239,(R (R Z5416 u90 90) u127 127),Z2239,Z2239⟩,⟨Z3382,Z6803,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z733 71),(R Z4408 u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1581,(R (R Z5041 u78 78) u127 127),Z1581,Z1581⟩,⟨Z2461,Z5769,Z2461,Z2461⟩,⟨Z3644,Z6928,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3882,(R Z7140 u104 104),(R u7 (R u1 Z101 1) 7)⟩,⟨Z973,(R (R Z4754 u76 76) u84 84),Z973,Z973⟩,⟨(R (R u100 Z1868 100) u116 116),(R (R Z5186 u84 84) u127 127),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R u126 Z2816 126),Z6138,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4098 u78 78),(R Z7418 u104 104),(R u71 Z333 71)⟩,⟨(R u71 Z1167 71),(R Z4866 u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2123 121),(R Z5338 u90 90),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3032 57),Z6734,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4254 u90 90),(R Z7651 u28 28),(R Z540 u76 76)⟩,⟨Z1391,(R Z4952 u78 78),Z1391,Z1391⟩,⟨(R u100 Z2270 100),(R Z5502 u127 127),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3439,(R Z6829 u28 28),Z3439,Z3439⟩⟩,⟨⟨Z776,Z4536,Z776,Z776⟩,⟨Z1640,(R Z5062 u84 84),Z1640,Z1640⟩,⟨(R u57 Z2512 57),Z5804,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3694,(R Z6993 u28 28),Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3756,Z7056,(R u1 Z16 1)⟩,⟨(R u1 Z827 1),Z4616,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1712,(R Z5089 u84 84),Z1712,Z1712⟩,⟨(R u52 Z2614 52),(R Z5858 u117 117),(R u52 Z2614 52),(R u52 Z2614 52)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z3996 u76 76),Z7198,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1060,(R (R Z4785 u76 76) u90 90),Z1060,Z1060⟩,⟨Z1956,(R Z5221 u127 127),Z1956,Z1956⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z6362 u28 28),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4130 u84 84),Z7501,(R u1 Z389 1)⟩,⟨Z1222,(R (R Z4897 u76 76) u127 127),Z1222,Z1222⟩,⟨Z2187,(R Z5376 u90 90),Z2187,Z2187⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z6759 u104 104),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R Z621 u45 45),(R (R Z4299 u90 90) u117 117),(R Z7751 u28 28),(R Z621 u45 45)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z4984 u78 78),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R u109 Z2345 109) u125 125),Z5615,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨Z3517,Z6871,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3805,Z7079,(R u65 Z32 65)⟩,⟨Z887,Z4702,Z887,Z887⟩,⟨(R u100 Z1753 100),(R Z5125 u84 84),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2662 u116 116),Z5986,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4039 u76 76),Z7244,(R Z294 u78 78)⟩,⟨Z1106,(R Z4804 u76 76),Z1106,Z1106⟩,⟨(R u7 Z1987 7),Z5274,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R Z6550 u28 28) u104 104),(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z450,(R Z4168 u84 84),Z7571,Z450⟩,⟨(R u121 Z1277 121),(R (R (R Z4920 u78 78) u84 84) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2223,(R Z5401 u90 90),Z2223,Z2223⟩,⟨Z3351,(R Z6788 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R Z674 u46 46),Z4352,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1557,(R Z5018 u78 78),Z1557,Z1557⟩,⟨Z2426,Z5711,Z2426,Z2426⟩,⟨Z3606,Z6897,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3854,(R Z7108 u28 28),(R u65 Z64 65)⟩,⟨Z940,(R (R Z4738 u76 76) u78 78),Z940,Z940⟩,⟨(R u100 Z1796 100),(R (R Z5164 u84 84) u127 127),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u52 (R Z2690 u36 36) 52),Z6070,(R u52 (R Z2690 u36 36) 52),(R u52 (R Z2690 u36 36) 52)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4068 u78 78),(R Z7302 u104 104),(R u71 Z320 71)⟩,⟨(R u7 Z1137 7),(R Z4850 u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2052 u36 36),(R Z5321 u90 90),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6717,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z499,Z4211,Z7614,Z499⟩,⟨Z1376,(R (R Z4938 u78 78) u90 90),Z1376,Z1376⟩,⟨Z2243,Z5429,Z2243,Z2243⟩,⟨Z3388,Z6809,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z742 71),(R Z4420 u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1591,(R Z5045 u78 78),Z1591,Z1591⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z5775 u117 117),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3651,(R Z6941 u104 104),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3899 u78 78),Z7148,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u52 Z980 52),(R (R Z4761 u76 76) u84 84),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R Z1893 u45 45),(R (R Z5192 u84 84) u127 127),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2827,Z6174,Z2827,Z2827⟩⟩,⟨⟨(R u7 Z337 7),(R Z4103 u78 78),(R Z7446 u28 28),(R u7 Z337 7)⟩,⟨(R u71 Z1174 71),(R Z4871 u76 76),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2136,(R Z5343 u90 90),Z2136,Z2136⟩,⟨(R u121 Z3048 121),(R Z6738 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z545,(R Z4263 u90 90),(R Z7696 u28 28),Z545⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z4961 u78 78),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u100 Z2279 100),Z5519,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3446,Z6835,Z3446,Z3446⟩⟩,⟨⟨Z782,Z4562,Z782,Z782⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5071 u84 84),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u121 Z2541 121),Z5809,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3710,(R Z7000 u28 28),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3760,(R Z7063 u104 104),(R u65 Z20 65)⟩,⟨(R u65 Z847 65),Z4656,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1734 u36 36),(R Z5096 u84 84),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2625,Z5866,Z2625,Z2625⟩⟩,⟨⟨Z247,(R Z4008 u76 76),Z7204,Z247⟩,⟨(R Z1074 u117 117),(R (R Z4790 u76 76) u90 90),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1968,Z5241,Z1968,Z1968⟩,⟨(R (R Z2877 u117 117) u127 127),Z6406,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4138 u84 84),Z7515,(R u1 Z402 1)⟩,⟨(R Z1229 u84 84),(R (R (R Z4905 u78 78) u84 84) u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2196,(R Z5380 u90 90),Z2196,Z2196⟩,⟨(R (R Z3234 u61 61) u64 64),Z6765,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u109 Z638 109),(R Z4304 u90 90),(R (R Z7760 u28 28) u104 104),(R u109 Z638 109)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z4988 u78 78),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u126 (R u109 Z2380 109) 126),Z5632,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,⟨Z3545,Z6885,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3822,(R Z7085 u28 28),(R u1 Z36 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4711 u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1763,(R (R Z5147 u84 84) u127 127),Z1763,Z1763⟩,⟨(R u52 Z2667 52),Z6002,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4050 u78 78) u84 84),(R Z7254 u28 28),(R Z298 u78 78)⟩,⟨Z1114,(R Z4813 u76 76),Z1114,Z1114⟩,⟨(R u7 Z1995 7),(R Z5284 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2947 57),(R Z6582 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z459,(R Z4177 u84 84),Z7584,Z459⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z4924 u78 78),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2230,(R (R Z5407 u90 90) u127 127),Z2230,Z2230⟩,⟨Z3357,Z6794,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z713 7),Z4364,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1563,(R Z5024 u78 78),Z1563,Z1563⟩,⟨(R u109 Z2431 109),(R Z5742 u127 127),(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨Z3611,Z6904,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3861,Z7124,(R u65 Z68 65)⟩,⟨Z958,(R (R Z4745 u76 76) u78 78),Z958,Z958⟩,⟨Z1817,(R (R Z5177 u84 84) u127 127),Z1817,Z1817⟩,⟨(R (R Z2740 u54 54) u61 61),Z6090,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4080 u78 78),(R (R Z7357 u28 28) u104 104),(R u71 Z325 71)⟩,⟨(R u7 Z1145 7),(R Z4857 u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2083,(R (R Z5326 u90 90) u127 127),Z2083,Z2083⟩,⟨Z3018,Z6722,Z3018,Z3018⟩⟩,⟨⟨Z514,Z4231,Z7622,Z514⟩,⟨Z1381,(R (R Z4943 u78 78) u90 90),Z1381,Z1381⟩,⟨Z2249,Z5462,Z2249,Z2249⟩,⟨Z3420,Z6814,Z3420,Z3420⟩⟩,⟨⟨(R u71 Z749 71),Z4448,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1603 u127 127),(R (R Z5052 u78 78) u117 117),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2487,Z5781,Z2487,Z2487⟩,⟨Z3668,Z6960,Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z162,(R (R Z3975 u76 76) u78 78),(R Z7158 u104 104),Z162⟩,⟨(R u52 Z989 52),(R (R Z4766 u76 76) u84 84),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨(R u109 Z1899 109),(R Z5197 u90 90),(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨Z2833,(R Z6254 u28 28),Z2833,Z2833⟩⟩,⟨⟨(R u7 Z341 7),(R Z4110 u78 78),Z7464,(R u7 Z341 7)⟩,⟨Z1193,(R Z4883 u76 76),Z1193,Z1193⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z5348 u90 90) u117 117),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R Z3069 u127 127),(R Z6743 u104 104),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z551,(R Z4275 u90 90),(R Z7724 u104 104),Z551⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z4966 u78 78),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2291 u76 76),Z5575,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3470,(R Z6844 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R (R Z805 u76 76) u78 78),Z4570,(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨(R u1 Z1663 1),(R (R Z5075 u84 84) u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2556 u117 117),Z5838,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3716,Z7039,Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3727,Z7044,(R u1 Z6 1)⟩,⟨(R (R Z810 u76 76) u78 78),Z4593,(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨(R u65 Z1694 65),(R (R Z5082 u84 84) u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2605,(R Z5846 u127 127),Z2605,Z2605⟩⟩,⟨⟨(R u100 Z180 100),(R Z3983 u76 76),Z7167,(R u100 Z180 100)⟩,⟨Z1041,(R Z4775 u76 76),Z1041,Z1041⟩,⟨Z1925,(R Z5203 u90 90),Z1925,Z1925⟩,⟨Z2848,Z6318,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4118 u78 78) u127 127),Z7483,(R u71 Z362 71)⟩,⟨Z1205,(R Z4889 u76 76),Z1205,Z1205⟩,⟨Z2164,(R Z5364 u90 90),Z2164,Z2164⟩,⟨(R (R Z3119 u116 116) u128 128),Z6751,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z561,(R Z4290 u90 90),(R Z7737 u28 28),Z561⟩,⟨Z1461,(R (R Z4975 u78 78) u117 117),Z1461,Z1461⟩,⟨(R u109 Z2330 109),Z5584,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨Z3495,Z6853,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3778,Z7069,(R u65 Z25 65)⟩,⟨(R u65 Z856 65),Z4683,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1740 100),(R Z5113 u84 84),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2655,(R Z5872 u127 127),Z2655,Z2655⟩⟩,⟨⟨Z269,(R Z4022 u76 76),(R Z7217 u28 28),Z269⟩,⟨(R u30 Z1081 30),(R (R Z4796 u76 76) u90 90),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R Z1974 u104 104),Z5261,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u52 Z2897 52),(R Z6494 u28 28),(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4154 u84 84),Z7535,(R u65 Z424 65)⟩,⟨(R Z1234 u84 84),(R (R Z4912 u78 78) u84 84),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2212,(R (R Z5386 u90 90) u117 117),Z2212,Z2212⟩,⟨Z3322,(R Z6774 u104 104),Z3322,Z3322⟩⟩,⟨⟨Z654,(R (R Z4312 u90 90) u127 127),(R Z7787 u104 104),Z654⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5009 u78 78),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2401,Z5638,Z2401,Z2401⟩,⟨Z3559,Z6890,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3829,Z7095,(R u1 Z41 1)⟩,⟨Z921,(R Z4730 u127 127),Z921,Z921⟩,⟨(R Z1788 u36 36),(R Z5154 u84 84),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u52 Z2675 52),Z6038,(R u52 Z2675 52),(R u52 Z2675 52)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4058 u78 78) u90 90),Z7275,(R u7 Z309 7)⟩,⟨(R Z1124 u94 94),(R Z4828 u76 76),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2019 71),Z5301,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2953 121),(R Z6654 u104 104),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),(R (R Z4186 u84 84) u127 127),(R Z7591 u28 28),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨(R Z1365 u28 28),(R Z4931 u78 78),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2236,(R (R Z5413 u90 90) u117 117),Z2236,Z2236⟩,⟨Z3376,Z6800,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z722 7),Z4400,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1578,(R Z5037 u78 78),Z1578,Z1578⟩,⟨(R Z2452 u127 127),Z5758,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3635,Z6923,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3875,(R Z7133 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z968 u84 84),(R (R (R Z4750 u76 76) u78 78) u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R Z5183 u84 84) u117 117),(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,⟨(R u126 Z2812 126),Z6126,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4087 u78 78),Z7407,(R u71 Z330 71)⟩,⟨(R u71 Z1161 71),(R Z4863 u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2117 121),(R Z5334 u90 90),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3029 57),Z6731,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z531,Z4247,Z7639,Z531⟩,⟨Z1388,(R (R Z4949 u78 78) u90 90),Z1388,Z1388⟩,⟨Z2261,Z5489,Z2261,Z2261⟩,⟨Z3428,Z6822,Z3428,Z3428⟩⟩,⟨⟨Z770,(R Z4467 u127 127),Z770,Z770⟩,⟨(R u30 Z1620 30),(R Z5058 u84 84),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R (R Z2505 u104 104) u128 128),Z5800,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3690,(R Z6987 u104 104),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3753,Z7050,(R u1 Z13 1)⟩,⟨(R u1 Z819 1),Z4611,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u65 Z1701 65),(R (R Z5086 u84 84) u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2611,Z5854,Z2611,Z2611⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z3988 u76 76) u90 90),Z7189,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1049,(R Z4781 u76 76),Z1049,Z1049⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5207 u90 90) u127 127),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2857,Z6346,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4126 u84 84) u90 90),(R Z7496 u104 104),(R u71 Z368 71)⟩,⟨Z1210,(R (R Z4894 u76 76) u117 117),Z1210,Z1210⟩,⟨Z2177,(R (R Z5372 u90 90) u127 127),Z2177,Z2177⟩,⟨(R u126 Z3204 126),Z6755,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z572 u28 28),(R Z4296 u90 90),(R (R Z7743 u28 28) u104 104),(R Z572 u28 28)⟩,⟨Z1490,(R Z4980 u78 78),Z1490,Z1490⟩,⟨(R u109 Z2339 109),(R Z5607 u127 127),(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3503,Z6866,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3799,Z7075,(R u65 Z29 65)⟩,⟨Z877,(R Z4692 u127 127),Z877,Z877⟩,⟨(R u100 Z1750 100),(R Z5122 u84 84),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2659,Z5970,Z2659,Z2659⟩⟩,⟨⟨Z285,(R Z4032 u76 76),Z7223,Z285⟩,⟨(R u30 Z1093 30),(R Z4800 u76 76),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u7 Z1981 7),Z5266,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z6534 u28 28),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4163 u84 84),Z7561,(R u65 Z431 65)⟩,⟨Z1256,(R (R (R Z4917 u78 78) u84 84) u117 117),Z1256,Z1256⟩,⟨Z2219,(R Z5398 u90 90),Z2219,Z2219⟩,⟨Z3335,Z6782,Z3335,Z3335⟩⟩,⟨⟨Z663,Z4334,Z7831,Z663⟩,⟨Z1553,(R Z5015 u78 78),Z1553,Z1553⟩,⟨Z2418,(R (R Z5649 u117 117) u127 127),Z2418,Z2418⟩,⟨Z3570,Z6894,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3835,(R Z7102 u104 104),(R u1 Z45 1)⟩,⟨Z932,(R (R (R Z4735 u76 76) u78 78) u90 90),Z932,Z932⟩,⟨(R u100 Z1792 100),(R Z5159 u84 84),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u52 Z2684 52),Z6058,(R u52 Z2684 52),(R u52 Z2684 52)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4063 u78 78),Z7295,(R u7 Z317 7)⟩,⟨Z1129,(R Z4835 u76 76),Z1129,Z1129⟩,⟨(R Z2024 u104 104),(R Z5312 u127 127),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u121 Z2961 121),Z6714,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z493,(R Z4191 u90 90),(R Z7596 u28 28),Z493⟩,⟨Z1372,(R Z4935 u78 78),Z1372,Z1372⟩,⟨Z2240,(R (R Z5417 u90 90) u127 127),Z2240,Z2240⟩,⟨Z3384,Z6806,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z736 71),Z4414,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1582,(R Z5042 u78 78),Z1582,Z1582⟩,⟨Z2463,Z5771,Z2463,Z2463⟩,⟨Z3645,Z6934,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3883,Z7141,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u52 Z974 52),(R (R Z4755 u76 76) u84 84),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R Z5187 u84 84) u117 117),(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,⟨(R u126 Z2818 126),(R Z6150 u104 104),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z334,(R Z4099 u78 78),Z7420,Z334⟩,⟨(R u71 Z1169 71),(R (R Z4867 u76 76) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2125 121),(R (R Z5339 u90 90) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3034 57),Z6735,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4259 u90 90),Z7672,(R Z541 u76 76)⟩,⟨Z1392,(R Z4953 u78 78),Z1392,Z1392⟩,⟨(R u100 Z2273 100),(R Z5508 u127 127),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3441,Z6830,Z3441,Z3441⟩⟩,⟨⟨Z777,Z4543,Z777,Z777⟩,⟨Z1649,(R Z5066 u84 84),Z1649,Z1649⟩,⟨(R u57 Z2516 57),Z5805,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3696,(R Z6995 u28 28),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3757,Z7059,(R u1 Z17 1)⟩,⟨(R u65 Z840 65),(R Z4618 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1720,(R Z5091 u84 84),Z1720,Z1720⟩,⟨(R u52 Z2619 52),Z5860,(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z3997 u76 76),Z7199,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1070,(R (R Z4786 u76 76) u90 90),Z1070,Z1070⟩,⟨Z1957,Z5228,Z1957,Z1957⟩,⟨(R Z2874 u117 117),Z6374,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4131 u84 84),Z7508,(R u1 Z392 1)⟩,⟨Z1223,(R Z4901 u76 76),Z1223,Z1223⟩,⟨Z2188,(R Z5377 u90 90),Z2188,Z2188⟩,⟨Z3231,Z6760,Z3231,Z3231⟩⟩,⟨⟨(R Z623 u45 45),(R (R Z4300 u90 90) u117 117),(R Z7753 u28 28),(R Z623 u45 45)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z4985 u78 78),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z5616 u127 127),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3519,(R Z6874 u104 104),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3806,Z7081,(R u65 Z33 65)⟩,⟨Z897,Z4704,Z897,Z897⟩,⟨(R u100 Z1754 100),(R (R Z5126 u84 84) u127 127),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R Z2663 u116 116),(R Z5990 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4042 u76 76),(R Z7250 u28 28),(R Z295 u78 78)⟩,⟨Z1108,(R Z4806 u76 76),Z1108,Z1108⟩,⟨(R u7 Z1990 7),Z5280,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2940 57),(R Z6554 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z452,(R Z4170 u84 84),Z7577,Z452⟩,⟨(R u121 Z1279 121),(R (R Z4921 u78 78) u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2224,(R (R Z5404 u90 90) u117 117),Z2224,Z2224⟩,⟨Z3352,Z6789,Z3352,Z3352⟩⟩,⟨⟨Z705,(R Z4356 u117 117),Z705,Z705⟩,⟨Z1558,(R Z5019 u78 78),Z1558,Z1558⟩,⟨(R Z2427 u45 45),Z5722,(R Z2427 u45 45),(R Z2427 u45 45)⟩,⟨Z3608,Z6898,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3858,(R Z7113 u104 104),(R u65 Z65 65)⟩,⟨Z941,(R (R Z4741 u76 76) u78 78),Z941,Z941⟩,⟨(R u100 Z1797 100),(R Z5172 u84 84),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u52 (R Z2691 u36 36) 52),Z6074,(R u52 (R Z2691 u36 36) 52),(R u52 (R Z2691 u36 36) 52)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4070 u78 78),Z7303,(R u71 Z321 71)⟩,⟨(R u7 Z1139 7),(R Z4853 u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2053 u36 36),(R Z5322 u90 90),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6718,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z500,Z4215,Z7615,Z500⟩,⟨Z1377,(R (R Z4939 u78 78) u90 90),Z1377,Z1377⟩,⟨Z2245,Z5437,Z2245,Z2245⟩,⟨Z3390,Z6811,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z745 71),Z4434,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1600,(R (R Z5046 u78 78) u127 127),Z1600,Z1600⟩,⟨(R (R Z2480 u46 46) u64 64),Z5776,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3661,Z6942,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z141,(R Z3911 u90 90),(R Z7153 u104 104),Z141⟩,⟨Z982,(R (R Z4762 u76 76) u84 84),Z982,Z982⟩,⟨Z1894,(R Z5193 u90 90),Z1894,Z1894⟩,⟨Z2828,Z6178,Z2828,Z2828⟩⟩,⟨⟨(R u7 Z338 7),(R Z4104 u78 78),(R (R Z7448 u28 28) u104 104),(R u7 Z338 7)⟩,⟨(R u71 Z1175 71),(R Z4873 u76 76),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2140,(R Z5345 u90 90),Z2140,Z2140⟩,⟨(R u121 Z3058 121),Z6739,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z547,(R Z4264 u90 90),Z7715,Z547⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z4963 u78 78),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2280,(R Z5520 u127 127),Z2280,Z2280⟩,⟨Z3447,Z6836,Z3447,Z3447⟩⟩,⟨⟨Z783,Z4563,Z783,Z783⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z5072 u84 84) u127 127),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u121 Z2542 121),(R Z5810 u127 127),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3712,(R Z7028 u104 104),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3762,Z7064,(R u65 Z21 65)⟩,⟨(R u65 Z849 65),Z4665,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1735 u36 36),(R Z5097 u84 84),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2629,(R Z5867 u127 127),Z2629,Z2629⟩⟩,⟨⟨Z262,(R Z4010 u76 76),(R Z7205 u28 28),Z262⟩,⟨(R Z1075 u117 117),(R (R Z4792 u76 76) u90 90),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1969,Z5245,Z1969,Z1969⟩,⟨Z2878,(R Z6410 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z415 65),(R Z4140 u84 84),Z7516,(R u65 Z415 65)⟩,⟨(R Z1230 u84 84),(R (R Z4906 u78 78) u84 84),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2198,(R (R Z5381 u90 90) u127 127),Z2198,Z2198⟩,⟨Z3317,Z6767,Z3317,Z3317⟩⟩,⟨⟨(R u109 Z641 109),(R Z4306 u90 90),(R (R Z7762 u28 28) u104 104),(R u109 Z641 109)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z4989 u78 78),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u126 (R u109 Z2382 109) 126),Z5633,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,⟨Z3546,Z6886,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3823,Z7088,(R u1 Z37 1)⟩,⟨(R Z913 u84 84),(R Z4716 u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1765,(R Z5148 u84 84),Z1765,Z1765⟩,⟨(R u52 Z2668 52),(R Z6010 u104 104),(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4052 u78 78) u84 84),(R Z7256 u28 28),(R u7 Z304 7)⟩,⟨Z1115,(R Z4816 u76 76),Z1115,Z1115⟩,⟨(R u7 Z1996 7),Z5292,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6590,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z461,(R Z4179 u84 84),Z7585,Z461⟩,⟨Z1341,(R Z4926 u78 78),Z1341,Z1341⟩,⟨Z2232,(R (R Z5408 u90 90) u117 117),Z2232,Z2232⟩,⟨Z3359,Z6795,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z714 7),(R Z4366 u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1564,(R Z5026 u78 78),Z1564,Z1564⟩,⟨Z2432,Z5750,Z2432,Z2432⟩,⟨Z3613,Z6905,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3862,(R Z7128 u28 28),(R u65 Z69 65)⟩,⟨Z961,(R (R Z4746 u76 76) u78 78),Z961,Z961⟩,⟨(R u100 Z1846 100),(R Z5178 u84 84),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6102,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4082 u78 78),(R Z7358 u28 28),(R u71 Z326 71)⟩,⟨(R u7 Z1146 7),(R (R Z4858 u76 76) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2086 57),(R Z5327 u90 90),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3019 57),Z6724,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z515,Z4232,(R Z7623 u104 104),Z515⟩,⟨Z1384,(R (R Z4945 u78 78) u90 90),Z1384,Z1384⟩,⟨Z2252,(R Z5463 u127 127),Z2252,Z2252⟩,⟨Z3422,Z6815,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z751 71),Z4452,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1604 u127 127),(R Z5054 u78 78),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2493,Z5786,Z2493,Z2493⟩,⟨Z3670,(R Z6961 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z3976 u76 76) u78 78),Z7159,(R Z163 u36 36)⟩,⟨Z1023,(R (R (R Z4767 u76 76) u84 84) u127 127),Z1023,Z1023⟩,⟨(R u109 Z1902 109),(R Z5198 u90 90),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨Z2834,Z6294,Z2834,Z2834⟩⟩,⟨⟨(R u7 Z342 7),(R Z4112 u78 78),Z7471,(R u7 Z342 7)⟩,⟨Z1195,(R Z4884 u76 76),Z1195,Z1195⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5349 u90 90),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3071,Z6744,Z3071,Z3071⟩⟩,⟨⟨Z553,(R Z4276 u90 90),Z7727,Z553⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z4969 u78 78),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u109 Z2323 109),(R Z5576 u127 127),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3471,(R Z6845 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R (R Z806 u76 76) u78 78),Z4579,(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨(R u1 Z1666 1),(R (R Z5077 u84 84) u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2560,Z5840,Z2560,Z2560⟩,⟨Z3719,Z7040,Z3719,Z3719⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41895 ok41895)
