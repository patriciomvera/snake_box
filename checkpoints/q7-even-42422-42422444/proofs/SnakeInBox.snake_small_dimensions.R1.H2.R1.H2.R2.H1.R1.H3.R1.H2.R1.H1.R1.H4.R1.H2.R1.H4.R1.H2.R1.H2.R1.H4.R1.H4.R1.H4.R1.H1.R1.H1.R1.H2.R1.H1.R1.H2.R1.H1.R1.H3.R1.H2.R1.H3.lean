import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s35660 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506539) (lf 90117) (lf 90117)) (node (lf 1351717) (lf 126454307012636) (lf 1351717) (lf 1351717)) (node (lf 112713566560397) (lf 116555749605460) (lf 112713566560397) (lf 112713566560397)) (node (lf 61030076604459) (lf 1044917583901622294) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 79174032212100) (lf 7113736203) (lf 79174032212100) (lf 79174032212100)) (node (lf 1433647) (lf 112163071557696) (lf 1433647) (lf 1433647)) (node (lf 6107586627) (lf 8559964864919107715080) (lf 6107586627) (lf 6107586627)) (node (lf 8121147495) (lf 936845484885409824) (lf 8121147495) (lf 8121147495))) (node (node (lf 5435957257) (lf 112155286896651) (lf 5435957257) (lf 5435957257)) (node (lf 136352328261814) (lf 9150449846254446313516) (lf 136352328261814) (lf 136352328261814)) (node (lf 6510321741) (lf 8560181037701221892104) (lf 6510321741) (lf 6510321741)) (node (lf 3326221) (lf 8781587019075087368230) (lf 3326221) (lf 3326221))) (node (node (lf 8043492070650799079562) (lf 1116978477548142616) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 125907840311491) (lf 1008911876761583680) (lf 125907840311491) (lf 125907840311491)) (node (lf 130307497681093) (lf 7674737324360576057356) (lf 130307497681093) (lf 130307497681093)) (node (lf 3547567) (lf 8560289158177139441734) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1204359) (lf 3424633) (lf 1204359) (lf 1204359)) (node (lf 10846928735012479320070) (lf 8486367050803601473564) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5436465227) (lf 126451354255462) (lf 5436465227) (lf 5436465227)) (node (lf 7315497005) (lf 882806692101259286) (lf 7315497005) (lf 7315497005))) (node (node (lf 42334217805837) (lf 12885426187) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819226795) (lf 917576) (lf 12819226795) (lf 12819226795)) (node (lf 12544308438262509764628) (lf 1071931485487104008) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16712130793) (lf 1071964470836232224) (lf 16712130793) (lf 16712130793))) (node (node (lf 3422740499) (lf 1008918475777507404) (lf 3422740499) (lf 3422740499)) (node (lf 11732417495893667069982) (lf 9150539918246993887276) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 6510338139) (lf 6493920523659648335884) (lf 6510338139) (lf 6510338139)) (node (lf 3326231) (lf 1044936280431722544) (lf 3326231) (lf 3326231))) (node (node (lf 120956816408716) (lf 954857684640038936) (lf 120956816408716) (lf 120956816408716)) (node (lf 12027736542807803314182) (lf 1008922871206674504) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 56631493189671) (lf 7231817312605183361044) (lf 56631493189671) (lf 56631493189671)) (lf 3244363))) (node (node (node (lf 2483134469) (lf 3408255) (lf 2483134469) (lf 2483134469)) (node (lf 10994736874783114616842) (lf 981870487788011548) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 16040714443) (lf 6051162634893771505672) (lf 16040714443) (lf 16040714443)) (node (lf 110620845065368920025317422) (lf 8560226081394077073430) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7527046286980775231620) (lf 1138794) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 105564995961004) (lf 136353669906516) (lf 105564995961004) (lf 105564995961004)) (node (lf 2023623) (lf 7231889363602151653384) (lf 2023623) (lf 2023623)) (node (lf 7449862207) (lf 891813892295540772) (lf 7449862207) (lf 7449862207))) (node (node (lf 117108525670547) (lf 1026940570868416602) (lf 117108525670547) (lf 117108525670547)) (node (lf 141300197744825) (lf 8412670160794827784246) (lf 141300197744825) (lf 141300197744825)) (node (lf 12986944728738600452128) (lf 7674521151578461880332) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3277089) (lf 1044942878038360132) (lf 3277089) (lf 3277089))) (node (node (lf 14966579355) (lf 119852807815192) (lf 14966579355) (lf 14966579355)) (node (lf 57729796874249) (lf 7517061192) (lf 57729796874249) (lf 57729796874249)) (node (lf 127008828350631) (lf 8191093040436098662420) (lf 127008828350631) (lf 127008828350631)) (lf 3473749))) (node (node (node (lf 1105927) (lf 1105944) (lf 1105927) (lf 1105927)) (node (lf 90673421238057828838834188) (lf 116559775957036) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 101553310987325458780586000) (lf 7010429355525432049672) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974965) (lf 8560181047596826542106) (lf 974965) (lf 974965))) (node (node (lf 1433739) (lf 918834384642424843) (lf 1433739) (lf 1433739)) (node (lf 105015777091751) (lf 136354877866086) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232909840411) (lf 999900281473581064) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326211) (lf 909828290939273254) (lf 3326211) (lf 3326211))) (node (node (lf 18143619768341) (lf 125351439925259) (lf 18143619768341) (lf 18143619768341)) (node (lf 15235326147) (lf 8043699256020504772672) (lf 15235326147) (lf 15235326147)) (node (lf 15369789635) (lf 7453232280287582666764) (lf 15369789635) (lf 15369789635)) (node (lf 3522861) (lf 8560226103384309628990) (lf 3522861) (lf 3522861))) (node (node (lf 87046201075363972919820304) (lf 1035951066443415576) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1679437) (lf 9150611993433217990732) (lf 1679437) (lf 1679437)) (node (lf 62129454243913) (lf 7674737328758622568468) (lf 62129454243913) (lf 62129454243913)) (lf 3490145)))) (node (node (node (node (lf 155659) (lf 3309935) (lf 155659) (lf 155659)) (node (lf 11611185315) (lf 7084324429206577840156) (lf 11611185315) (lf 11611185315)) (node (lf 114912724033677) (lf 1026940568922259546) (lf 114912724033677) (lf 114912724033677)) (node (lf 13355929156955920744490) (lf 7674584207470803320854) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 9664798854) (lf 819740897712504843) (lf 9664798854) (lf 9664798854)) (node (lf 7449485359) (lf 125357211287616) (lf 7449485359) (lf 7449485359)) (node (lf 14295916691) (lf 7305604282303086018568) (lf 14295916691) (lf 14295916691)) (node (lf 7986798647) (lf 107764488110112) (lf 7986798647) (lf 7986798647))) (node (node (lf 9731940489) (lf 116557561364552) (lf 9731940489) (lf 9731940489)) (node (lf 12752076954) (lf 94565516771372) (lf 12752076954) (lf 12752076954)) (node (lf 6241755165) (lf 8560199052099731406856) (lf 6241755165) (lf 6241755165)) (node (lf 3260687) (lf 891813892698193962) (lf 3260687) (lf 3260687))) (node (node (lf 33537319477275) (lf 589848) (lf 33537319477275) (lf 33537319477275)) (node (lf 125907840311429) (lf 9150611986836148224064) (lf 125907840311429) (lf 125907840311429)) (node (lf 130307766132901) (lf 8560199054298754662412) (lf 130307766132901) (lf 130307766132901)) (node (lf 3260741) (lf 8560289160376162697290) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1335435) (lf 3539321) (lf 1335435) (lf 1335435)) (node (lf 88859811120685952352403462) (lf 918820090991411228) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5302214727) (lf 666607519493423112) (lf 5302214727) (lf 5302214727)) (node (lf 130307430383788) (lf 7305793441184017317910) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 81000834017453136398098442) (lf 589835) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 16040583343) (lf 123158993305676) (lf 16040583343) (lf 16040583343)) (node (lf 117112149942421) (lf 7674584199774221926408) (lf 117112149942421) (lf 117112149942421)) (node (lf 17249018041) (lf 936859778536783904) (lf 17249018041) (lf 17249018041))) (node (node (lf 14161191059) (lf 112159246647372) (lf 14161191059) (lf 14161191059)) (node (lf 12819292335) (lf 9150566939844758159404) (lf 12819292335) (lf 12819292335)) (node (lf 12913153249393756454942) (lf 7305577262904345001996) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3195163) (lf 7674728336952530599984) (lf 3195163) (lf 3195163))) (node (node (lf 2214846491) (lf 94565516541976) (lf 2214846491) (lf 2214846491)) (node (lf 15503777987) (lf 1008926169741606984) (lf 15503777987) (lf 15503777987)) (node (lf 108203214782563847118798886) (lf 738671705165398036) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3391821))) (node (node (node (lf 4630814725) (lf 3539327) (lf 4630814725) (lf 4630814725)) (node (lf 11745452195) (lf 1008892085552283676) (lf 11745452195) (lf 11745452195)) (node (lf 8781650092566125297862) (lf 7231754255613330292744) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040706222) (lf 882790193923620890) (lf 16040706222) (lf 16040706222))) (node (node (lf 385035) (lf 1138800) (lf 385035) (lf 385035)) (node (lf 105564995944592) (lf 14630649946) (lf 105564995944592) (lf 105564995944592)) (node (lf 14161600663) (lf 828759097586614280) (lf 14161600663) (lf 14161600663)) (node (lf 210014103650366) (lf 8560172045895129923620) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 14295474325) (lf 119855828041818) (lf 14295474325) (lf 14295474325)) (node (lf 140750441922744) (lf 8265123229802647207990) (lf 140750441922744) (lf 140750441922744)) (node (lf 123710025212113) (lf 7305604284502109274124) (lf 123710025212113) (lf 123710025212113)) (node (lf 3162407) (lf 999907981276201030) (lf 3162407) (lf 3162407))) (node (node (lf 999903581552459926) (lf 136347495497752) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 58829174317131) (lf 8265096220299510841420) (lf 58829174317131) (lf 58829174317131)) (node (lf 135805189808295) (lf 8191102047635353419796) (lf 135805189808295) (lf 135805189808295)) (lf 3391835))) (node (node (node (lf 581639) (lf 105557411430411) (lf 581639) (lf 581639)) (node (lf 130304007577771) (lf 126455380754476) (lf 130304007577771) (lf 130304007577771)) (node (lf 123709085573325) (lf 7674512142180183867400) (lf 123709085573325) (lf 123709085573325)) (node (lf 974931) (lf 891802890870751264) (lf 974931) (lf 974931))) (node (node (lf 1695879) (lf 105562176553024) (lf 1695879) (lf 1695879)) (node (lf 135802102669479) (lf 7822239236948668891180) (lf 135802102669479) (lf 135802102669479)) (node (lf 12765561280206010400794) (lf 8191210127429340741640) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3547567) (lf 1071957877524906022) (lf 3547567) (lf 3547567))) (node (node (lf 1261021641035644936) (lf 1117019160485757030) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 14161633475) (lf 8043735284817523802176) (lf 14161633475) (lf 14161633475)) (node (lf 1035953273856082082) (lf 7231916387398939181068) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3309873) (lf 8560199085085080240196) (lf 3309873) (lf 3309873))) (node (node (lf 2617548835) (lf 125351439925272) (lf 2617548835) (lf 2617548835)) (node (lf 59928820162629) (lf 8265123246295321624660) (lf 59928820162629) (lf 59928820162629)) (node (lf 66527500738633) (lf 8560226080294565445652) (lf 66527500738633) (lf 66527500738633)) (lf 3391845)))) (node (node (node (node (lf 548883) (lf 3457393) (lf 548883) (lf 548883)) (node (lf 15369347237) (lf 8264916049926136627228) (lf 15369347237) (lf 15369347237)) (node (lf 130305886822541) (lf 1117012562409291866) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315742821) (lf 7674593214670058078230) (lf 7315742821) (lf 7315742821))) (node (node (lf 221195) (lf 981870486713761803) (lf 221195) (lf 221195)) (node (lf 4228243495) (lf 136352327729216) (lf 4228243495) (lf 4228243495)) (node (lf 14698569923) (lf 792708304429383688) (lf 14698569923) (lf 14698569923)) (node (lf 2023655) (lf 122058139484192) (lf 2023655) (lf 2023655))) (node (node (lf 14026940553) (lf 125351037042699) (lf 14026940553) (lf 14026940553)) (node (lf 4362575901) (lf 918828889097732140) (lf 4362575901) (lf 4362575901)) (node (lf 14832853149) (lf 8560289124092278980616) (lf 14832853149) (lf 14832853149)) (node (lf 3195157) (lf 7674737340853250474026) (lf 3195157) (lf 3195157))) (node (node (lf 85837127663781805736280084) (lf 15033171992) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1026932878448541828) (lf 1116998268758130752) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1062977070778040484) (lf 6493929535256949604372) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3227975) (lf 8781695136252470034526) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597603) (lf 3391869) (lf 1597603) (lf 1597603)) (node (lf 819750800901554310) (lf 918820093004709916) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7449731143) (lf 12348989472) (lf 7449731143) (lf 7449731143)) (node (lf 7584211047) (lf 8560172038198548529174) (lf 7584211047) (lf 7584211047))) (node (node (lf 95118293049477) (lf 14227767307) (lf 95118293049477) (lf 95118293049477)) (node (lf 62126769446957) (lf 13691125836) (lf 62126769446957) (lf 62126769446957)) (node (lf 121510330671253) (lf 7231871349203642138632) (lf 121510330671253) (lf 121510330671253)) (node (lf 892989) (lf 1071971067906097184) (lf 892989) (lf 892989))) (node (node (lf 945840594210685075) (lf 1035944471588290644) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 35738356260913) (lf 9150611975841031946284) (lf 35738356260913) (lf 35738356260913)) (node (lf 14967070927) (lf 8559955859918876213260) (lf 14967070927) (lf 14967070927)) (node (lf 3375389) (lf 8560181059691454447664) (lf 3375389) (lf 3375389))) (node (node (lf 2080595991) (lf 100062672109592) (lf 2080595991) (lf 2080595991)) (node (lf 57729259987013) (lf 1117012562409111624) (lf 57729259987013) (lf 57729259987013)) (node (lf 135805726957799) (lf 882786895388737556) (lf 135805726957799) (lf 135805726957799)) (lf 3211601))) (node (node (node (lf 13221568645) (lf 100064618266635) (lf 13221568645) (lf 13221568645)) (node (lf 33538393350187) (lf 1026906484061798428) (lf 33538393350187) (lf 33538393350187)) (node (lf 62128917192783) (lf 8559919828922833928200) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856913457) (lf 7305658335394219212826) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 647199) (lf 918828891043889196) (lf 647199) (lf 647199)) (node (lf 12349374612) (lf 15033303136) (lf 12349374612) (lf 12349374612)) (node (lf 1843413) (lf 7674638242969750470664) (lf 1843413) (lf 1843413)) (node (lf 141303889002688) (lf 8781695104366632828964) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 30238247673875) (lf 1026943869403299936) (lf 30238247673875) (lf 30238247673875)) (node (lf 4765294659) (lf 1026920777712959542) (lf 4765294659) (lf 4765294659)) (node (lf 15101305041) (lf 891789696731185164) (lf 15101305041) (lf 15101305041)) (node (lf 3309863) (lf 999913478834339920) (lf 3309863) (lf 3309863))) (node (node (lf 35736342732825) (lf 112157702848536) (lf 35736342732825) (lf 35736342732825)) (node (lf 99740291233317385788735498) (lf 8412697194487219961932) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9076843046387410583718) (lf 891813891221798932) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3539291))) (node (node (node (lf 1630343) (lf 116557292929048) (lf 1630343) (lf 1630343)) (node (lf 130304007577765) (lf 105565330604086) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912791199888) (lf 675614713043927048) (lf 114912791199888) (lf 114912791199888)) (node (lf 2023635) (lf 882796790993436704) (lf 2023635) (lf 2023635))) (node (node (lf 7600842271574581133446) (lf 981890277923356683) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1107989974287311014) (lf 864785691287486508) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 999920078253801626) (lf 7453367386077380771848) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3227913) (lf 8191237165519779430438) (lf 3227913) (lf 3227913))) (node (node (lf 10404368998033136959498) (lf 136348502524016) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 46734412161093) (lf 954868681635692608) (lf 46734412161093) (lf 46734412161093)) (node (lf 107598678076773038304280644) (lf 891813890684928012) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3309887) (lf 8560289157077627813956) (lf 3309887) (lf 3309887))) (node (node (lf 6644097059) (lf 136347495825432) (lf 6644097059) (lf 6644097059)) (node (lf 100344827939109294114947084) (lf 1008922871877861460) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13282196226605860044872) (lf 7305604289999667413014) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3359079)))) (node (node (node (node (lf 1138821) (lf 3359091) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 864776895194464284) (lf 1368103) (lf 1368103)) (node (lf 8707854109071898132620) (lf 9150621013826612281444) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584194637) (lf 7231916392896497319958) (lf 7584194637) (lf 7584194637))) (node (node (lf 1269899) (lf 85770967580700) (lf 1269899) (lf 1269899)) (node (lf 11879702695) (lf 15033172040) (lf 11879702695) (lf 11879702695)) (node (lf 12544308438262509879364) (lf 909801896485847048) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1693419988264583272) (lf 891820483057057824) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1543675923) (lf 9329000520) (lf 1543675923) (lf 1543675923)) (node (lf 4362592303) (lf 8265096202707324796972) (lf 4362592303) (lf 4362592303)) (node (lf 14832804045) (lf 666609712812425228) (lf 14832804045) (lf 14832804045)) (node (lf 3211543) (lf 8560289142783976652842) (lf 3211543) (lf 3211543))) (node (node (lf 86322065875085) (lf 917528) (lf 86322065875085) (lf 86322065875085)) (node (lf 56629748359235) (lf 1035940071326974024) (lf 56629748359235) (lf 56629748359235)) (node (lf 1892455) (lf 7674521155976508391444) (lf 1892455) (lf 1892455)) (lf 3408201))) (node (node (node (lf 1409359877) (lf 3506557) (lf 1409359877) (lf 1409359877)) (node (lf 8486322024707295297670) (lf 954848890023739420) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14966989007) (lf 5460866824533992112136) (lf 14966989007) (lf 14966989007)) (node (lf 61030076833839) (lf 8560181045397803286550) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 6346382602072256233604) (lf 15436144742) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11216124835161333678096) (lf 125358553464916) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1728663) (lf 8560036922513145774088) (lf 1728663) (lf 1728663)) (node (lf 2105565) (lf 7305658340891777351716) (lf 2105565) (lf 2105565))) (node (node (lf 83418980732527781374738436) (lf 116555749425163) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1441187619047702560) (lf 9150449851752004452406) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 53332690051105) (lf 6493929530858903093260) (lf 53332690051105) (lf 53332690051105)) (node (lf 3522845) (lf 891820490707484740) (lf 3522845) (lf 3522845))) (node (node (lf 6375596055) (lf 1026926274868150296) (lf 6375596055) (lf 6375596055)) (node (lf 57729259986953) (lf 125351842578504) (lf 57729259986953) (lf 57729259986953)) (node (lf 135805324288167) (lf 1044916484389994516) (lf 135805324288167) (lf 135805324288167)) (lf 3342673))) (node (node (node (lf 11074183301) (lf 9060565003) (lf 11074183301) (lf 11074183301)) (node (lf 33538393350181) (lf 100067101294636) (lf 33538393350181) (lf 33538393350181)) (node (lf 62128917192777) (lf 6051198663690790535176) (lf 62128917192777) (lf 62128917192777)) (node (lf 13577312605488510992464) (lf 1044936278955327514) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1187975) (lf 1008900880973791243) (lf 1187975) (lf 1187975)) (node (lf 30239992635415) (lf 15301738596) (lf 30239992635415) (lf 30239992635415)) (node (lf 16644833492) (lf 855785093397463048) (lf 16644833492) (lf 16644833492)) (node (lf 3227907) (lf 7305703377987562766374) (lf 3227907) (lf 3227907))) (node (node (lf 10256632915856673923078) (lf 123152819290123) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 6644359235) (lf 1116992771199942710) (lf 6644359235) (lf 6644359235)) (node (lf 6913040483) (lf 1071933684510359564) (lf 6913040483) (lf 6913040483)) (node (lf 3244331) (lf 8191237178713918963774) (lf 3244331) (lf 3244331))) (node (node (lf 53328528744465) (lf 1008926169741606936) (lf 53328528744465) (lf 53328528744465)) (node (lf 927853687049044106) (lf 8412724216084984234060) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 62129454243941) (lf 7453367392674450538516) (lf 62129454243941) (lf 62129454243941)) (lf 3342687))) (node (node (node (lf 9739988966106397196292) (lf 123154362794008) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1062946280693907620) (lf 12214681654) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1728595) (lf 7231799291609604079624) (lf 1728595) (lf 1728595)) (node (lf 958565) (lf 891806189405683744) (lf 958565) (lf 958565))) (node (node (lf 3288473613) (lf 105562445267008) (lf 3288473613) (lf 3288473613)) (node (lf 12953526455) (lf 8265006130714777223212) (lf 12953526455) (lf 12953526455)) (node (lf 6241869909) (lf 8781532959386884407304) (lf 6241869909) (lf 6241869909)) (node (lf 3178765) (lf 8560181054193896308774) (lf 3178765) (lf 3178765))) (node (node (lf 14698127515) (lf 981870486713761816) (lf 14698127515) (lf 14698127515)) (node (lf 97926090784102505085681668) (lf 981890278997311552) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 107598678076773038304034852) (lf 7453340366678639755276) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3440961) (lf 8560199086184591867974) (lf 3440961) (lf 3440961))) (node (node (lf 11476983971) (lf 116558702215196) (lf 11476983971) (lf 11476983971)) (node (lf 130306155323595) (lf 1026937270790029396) (lf 130306155323595) (lf 130306155323595)) (node (lf 15638249700) (lf 882787994900365334) (lf 15638249700) (lf 15638249700)) (lf 3359083))))) (node (node (node (node (node (lf 155653) (lf 3539307) (lf 155653) (lf 155653)) (node (lf 1315075282931302404) (lf 10469851164) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 130305886871693) (lf 1117009263874359380) (lf 130305886871693) (lf 130305886871693)) (node (lf 13355938164705535475786) (lf 6272631657866327261206) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 79174032212100) (lf 9060614168) (lf 79174032212100) (lf 79174032212100)) (node (lf 3288719403) (lf 116561118134336) (lf 3288719403) (lf 3288719403)) (node (lf 1745107) (lf 8781325793804024987656) (lf 1745107) (lf 1745107)) (node (lf 8121147447) (lf 1044931877552914464) (lf 8121147447) (lf 8121147447))) (node (node (lf 3288604689) (lf 112159514787912) (lf 3288604689) (lf 3288604689)) (node (lf 12819194011) (lf 1008900880974020652) (lf 12819194011) (lf 12819194011)) (node (lf 6510321693) (lf 8781541966586139164680) (lf 6510321693) (lf 6510321693)) (node (lf 3162383) (lf 8781695105466144456742) (lf 3162383) (lf 3162383))) (node (node (lf 1286173) (lf 11543085080) (lf 1286173) (lf 1286173)) (node (lf 125908377182403) (lf 9150593972437638709312) (lf 125908377182403) (lf 125908377182403)) (node (lf 130307497681061) (lf 8560181039900245147660) (lf 130307497681061) (lf 130307497681061)) (node (lf 3178821) (lf 8781695123058330501190) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1335431) (lf 3449251) (lf 1335431) (lf 1335431)) (node (lf 10847144907794593103878) (lf 864776897476165660) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5436465223) (lf 1117019159479009382) (lf 5436465223) (lf 5436465223)) (node (lf 15906676941) (lf 891813891356016662) (lf 15906676941) (lf 15906676941))) (node (node (lf 80999653353768227677749252) (lf 12886040640) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040452267) (lf 16643981384) (lf 16040452267) (lf 16040452267)) (node (lf 14832804051) (lf 6272631650169745866760) (lf 14832804051) (lf 14832804051)) (node (lf 16712130745) (lf 936857579513495584) (lf 16712130745) (lf 16712130745))) (node (node (lf 5570224147) (lf 1008918473160097803) (lf 5570224147) (lf 5570224147)) (node (lf 12953575607) (lf 8265123224305089069100) (lf 12953575607) (lf 12953575607)) (node (lf 6510338127) (lf 828743704692031500) (lf 6510338127) (lf 6510338127)) (node (lf 3424537) (lf 1071957878195994672) (lf 3424537) (lf 3424537))) (node (node (lf 990878240020267148) (lf 1008900880973791256) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12027736546106405347334) (lf 1026937269984591944) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 61029808136231) (lf 7305604288900155785236) (lf 61029808136231) (lf 61029808136231)) (lf 3293515))) (node (node (node (lf 4630618117) (lf 3441023) (lf 4630618117) (lf 4630618117)) (node (lf 10994736874783047434250) (lf 981870488190664732) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14966972615) (lf 6272523563778688778248) (lf 14966972615) (lf 14966972615)) (node (lf 16040902862) (lf 8560289131788860375062) (lf 16040902862) (lf 16040902862))) (node (node (lf 253969) (lf 917511) (lf 253969) (lf 253969)) (node (lf 97318457409680) (lf 123159932829786) (lf 97318457409680) (lf 97318457409680)) (node (lf 1630359) (lf 7305676339897124077576) (lf 1630359) (lf 1630359)) (node (lf 210014640652382) (lf 936849888569327652) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 14295408787) (lf 1026940568519524363) (lf 14295408787) (lf 14295408787)) (node (lf 141300197744817) (lf 954863183674900534) (lf 141300197744817) (lf 141300197744817)) (node (lf 1585320401457250336) (lf 8559964867118130970636) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3195173) (lf 1071964475802632260) (lf 3195173) (lf 3195173))) (node (node (lf 12819095703) (lf 123151745351704) (lf 12819095703) (lf 12819095703)) (node (lf 12101532530700077023300) (lf 136347495776328) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 135805726941383) (lf 828753600833699860) (lf 135805726941383) (lf 135805726941383)) (lf 3490133))) (node (node (node (lf 73735) (lf 196619) (lf 73735) (lf 73735)) (node (lf 90673421238059478307602444) (lf 119858310889516) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 101553901283135817486237712) (lf 7231790284410349322248) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 958563) (lf 8560226083593100328986) (lf 958563) (lf 958563))) (node (node (lf 1695883) (lf 981884780365135883) (lf 1695883) (lf 1695883)) (node (lf 105015777091735) (lf 917610) (lf 105015777091735) (lf 105015777091735)) (node (lf 12765570287955625001034) (lf 1044936277747367944) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3350935) (lf 936849888703545382) (lf 3350935) (lf 3350935))) (node (node (lf 13745439023113) (lf 125353654567012) (lf 13745439023113) (lf 13745439023113)) (node (lf 13624729795) (lf 8412634137495366893632) (lf 13624729795) (lf 13624729795)) (node (lf 15369789603) (lf 828755799320117260) (lf 15369789603) (lf 15369789603)) (node (lf 3178801) (lf 7674737355146901635140) (lf 3178801) (lf 3178801))) (node (node (lf 87046201075363972919787536) (lf 123152416636952) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 44535388921925) (lf 112157703094348) (lf 44535388921925) (lf 44535388921925)) (node (lf 66527500755017) (lf 7674755343157132083220) (lf 66527500755017) (lf 66527500755017)) (lf 3514795)))) (node (node (node (node (lf 286731) (lf 3342703) (lf 286731) (lf 286731)) (node (lf 125905692565667) (lf 774704902646890524) (lf 125905692565667) (lf 125905692565667)) (node (lf 121510062301325) (lf 1026940569324912730) (lf 121510062301325) (lf 121510062301325)) (node (lf 13355938164155175485482) (lf 828753600967917590) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 9664798852) (lf 864776894657298443) (lf 9664798852) (lf 9664798852)) (node (lf 3154468903) (lf 126456722931776) (lf 3154468903) (lf 3154468903)) (node (lf 1794259) (lf 7674539163777948139528) (lf 1794259) (lf 1794259)) (node (lf 16712130791) (lf 108863999754272) (lf 16712130791) (lf 16712130791))) (node (node (lf 11879456909) (lf 123154362794056) (lf 11879456909) (lf 11879456909)) (node (lf 1392794) (lf 1116987273641525292) (lf 1392794) (lf 1392794)) (node (lf 15101305051) (lf 8191291192222633558024) (lf 15101305051) (lf 15101305051)) (node (lf 3293455) (lf 1044936280029069354) (lf 3293455) (lf 3293455))) (node (node (lf 51129505521691) (lf 13690830872) (lf 51129505521691) (lf 51129505521691)) (node (lf 125908377182341) (lf 1035933474525855808) (lf 125908377182341) (lf 125908377182341)) (node (lf 128108474179749) (lf 8781559983183671934988) (lf 128108474179749) (lf 128108474179749)) (node (lf 3342661) (lf 8781695125257353756746) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1597579) (lf 3187075) (lf 1597579) (lf 1597579)) (node (lf 127005338427555) (lf 1008892084880998428) (lf 127005338427555) (lf 127005338427555)) (node (lf 6375989323) (lf 936823497136144392) (lf 6375989323) (lf 6375989323)) (node (lf 1957999) (lf 7453367393773962166294) (lf 1957999) (lf 1957999))) (node (node (lf 95118293082253) (lf 1138760) (lf 95118293082253) (lf 95118293082253)) (node (lf 1450033) (lf 125358016593996) (lf 1450033) (lf 1450033)) (node (lf 14832804037) (lf 8191093033839028895752) (lf 14832804037) (lf 14832804037)) (node (lf 16712016057) (lf 1044946171204288544) (lf 16712016057) (lf 16712016057))) (node (node (lf 10403111059) (lf 112157702848523) (lf 10403111059) (lf 10403111059)) (node (lf 12819292319) (lf 1008900882047959084) (lf 12819292319) (lf 12819292319)) (node (lf 15101321435) (lf 7453151215494289850380) (lf 15101321435) (lf 15101321435)) (node (lf 3244315) (lf 8191237171017337569328) (lf 3244315) (lf 3244315))) (node (node (lf 2214846487) (lf 1116987273641295896) (lf 2214846487) (lf 2214846487)) (node (lf 15503843527) (lf 1026940568519524424) (lf 15503843527) (lf 15503843527)) (node (lf 131407277777123) (lf 747678904554356756) (lf 131407277777123) (lf 131407277777123)) (lf 3457357))) (node (node (node (lf 9463472261) (lf 9059893259) (lf 9463472261) (lf 9463472261)) (node (lf 783720904639398026) (lf 1008892085954936860) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1712209) (lf 7305541231908302716936) (lf 1712209) (lf 1712209)) (node (lf 131407076245678) (lf 891797393312579610) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 647179) (lf 16644104312) (lf 647179) (lf 647179)) (node (lf 12416491669) (lf 136354072559706) (lf 12416491669) (lf 12416491669)) (node (lf 16577716423) (lf 7010555456314998652936) (lf 16577716423) (lf 16577716423)) (node (lf 17249018081) (lf 7674737337554715590692) (lf 17249018081) (lf 17249018081))) (node (node (lf 14295408773) (lf 119854284357643) (lf 14295408773) (lf 14295408773)) (node (lf 140750441922736) (lf 8412697182392592056374) (lf 140750441922736) (lf 140750441922736)) (node (lf 15101321425) (lf 7453178237092054122508) (lf 15101321425) (lf 15101321425)) (node (lf 3211559) (lf 1044943977549987910) (lf 3211559) (lf 3211559))) (node (node (lf 35736342749213) (lf 1008918473160097816) (lf 35736342749213) (lf 35736342749213)) (node (lf 58829979623499) (lf 8412670172889455689804) (lf 58829979623499) (lf 58829979623499)) (node (lf 9076870068535266394310) (lf 7453277320681902964756) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3440987))) (node (node (node (lf 1122439) (lf 9060286488) (lf 1122439) (lf 1122439)) (node (lf 95119232770189) (lf 11543593004) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709085556881) (lf 8191020976244990836744) (lf 123709085556881) (lf 123709085556881)) (node (lf 811091) (lf 936838887815544864) (lf 811091) (lf 811091))) (node (node (lf 1433759) (lf 918839886160166976) (lf 1433759) (lf 1433759)) (node (lf 135802102669463) (lf 8043600165833586163756) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610245001371) (lf 8560145008904202862600) (lf 122610245001371) (lf 122610245001371)) (node (lf 3383707) (lf 7305766428382346068006) (lf 3383707) (lf 3383707))) (node (node (lf 1261025489527668744) (lf 9060614250) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 15235375299) (lf 8265096213702441074752) (lf 15235375299) (lf 15235375299)) (node (lf 1876069) (lf 7305703363693911605260) (lf 1876069) (lf 1876069)) (node (lf 3326257) (lf 8191291225207982391364) (lf 3326257) (lf 3326257))) (node (node (lf 2885984291) (lf 125351842578456) (lf 2885984291) (lf 2885984291)) (node (lf 44535388872717) (lf 8412697198885266473044) (lf 44535388872717) (lf 44535388872717)) (node (lf 66528037642313) (lf 8560289130689348747284) (lf 66528037642313) (lf 66528037642313)) (lf 3424613)))) (node (node (node (node (lf 548899) (lf 3482023) (lf 548899) (lf 548899)) (node (lf 125905692565637) (lf 8486276978811053899804) (lf 125905692565637) (lf 125905692565637)) (node (lf 8707854109071898132676) (lf 9150612004428334268512) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315742797) (lf 8560036930209727168534) (lf 7315742797) (lf 7315742797))) (node (node (lf 352267) (lf 1026906483658555403) (lf 352267) (lf 352267)) (node (lf 7449468967) (lf 13690830920) (lf 7449468967) (lf 7449468967)) (node (lf 14698569875) (lf 101164196823048) (lf 14698569875) (lf 14698569875)) (node (lf 16577781943) (lf 127555697704992) (lf 16577781943) (lf 16577781943))) (node (node (lf 14027202705) (lf 125353654517832) (lf 14027202705) (lf 14027202705)) (node (lf 4094009373) (lf 918828889500385324) (lf 4094009373) (lf 4094009373)) (node (lf 15101305045) (lf 8781695088973470040072) (lf 15101305045) (lf 15101305045)) (node (lf 3227925) (lf 8560181056392919564330) (lf 3227925) (lf 3227925))) (node (node (lf 85837127663781805736280076) (lf 15301640216) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1026937276495052932) (lf 981896874993221704) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1044961022799544484) (lf 828744804740546580) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3260743))) (node (node (node (lf 7158066364012550996100) (lf 3416479) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035923583015338118) (lf 918820093407363100) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449862223) (lf 114357061681184) (lf 7449862223) (lf 7449862223)) (node (lf 7584211023) (lf 7453376400973216923670) (lf 7584211023) (lf 7584211023))) (node (node (lf 112710479093893) (lf 15033491552) (lf 112710479093893) (lf 112710479093893)) (node (lf 62125695672337) (lf 136353133035596) (lf 62125695672337) (lf 62125695672337)) (node (lf 990909030104334484) (lf 7305658325498614562824) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 761917) (lf 1044957166320730144) (lf 761917) (lf 761917))) (node (node (lf 1220629) (lf 116555346771975) (lf 1220629) (lf 1220629)) (node (lf 35738356260897) (lf 94565517049900) (lf 35738356260897) (lf 35738356260897)) (node (lf 1008928926708908190) (lf 8781316788803793485836) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3391773) (lf 8560226095687728234544) (lf 3391773) (lf 3391773))) (node (node (lf 4228112411) (lf 100063074762776) (lf 4228112411) (lf 4228112411)) (node (lf 40136939708425) (lf 1026943867054456904) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407277777095) (lf 891794094777696276) (lf 131407277777095) (lf 131407277777095)) (lf 3244369))) (node (node (node (lf 10000375941) (lf 123154362793995) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131661) (lf 1026906484464451612) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750395977) (lf 5534689829625983565832) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856716849) (lf 828759098794573850) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 647215) (lf 954857684640038923) (lf 647215) (lf 647215)) (node (lf 1343636) (lf 136354475212896) (lf 1343636) (lf 1343636)) (node (lf 2040021) (lf 8191147077034557440008) (lf 2040021) (lf 2040021)) (node (lf 3162371) (lf 828755801064947750) (lf 3162371) (lf 3162371))) (node (node (lf 30238650343447) (lf 1035951068658057312) (lf 30238650343447) (lf 30238650343447)) (node (lf 5033730115) (lf 1026920778115612726) (lf 5033730115) (lf 5033730115)) (node (lf 17248821457) (lf 909804095509102604) (lf 17248821457) (lf 17248821457)) (node (lf 3326247) (lf 1044949475108126800) (lf 3326247) (lf 3326247))) (node (node (lf 53328528777241) (lf 1117004865827602456) (lf 53328528777241) (lf 53328528777241)) (node (lf 120410416455883) (lf 981896876067078220) (lf 120410416455883) (lf 120410416455883)) (node (lf 9076870068535266164902) (lf 936849887495585812) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3162463))) (node (node (node (lf 1122313) (lf 116553869885451) (lf 1122313) (lf 1122313)) (node (lf 130304007577741) (lf 12214403126) (lf 130304007577741) (lf 130304007577741)) (node (lf 1008921229322190992) (lf 6124994647185017716744) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1859795) (lf 891803990382395424) (lf 1859795) (lf 1859795))) (node (node (lf 1187857) (lf 1008911876090232843) (lf 1187857) (lf 1187857)) (node (lf 1107989974287310998) (lf 7527136367765052981292) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 990912328639266970) (lf 7674728314962298044424) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3260681) (lf 8560172046994641551398) (lf 3260681) (lf 3260681))) (node (node (lf 10671595675) (lf 10469212184) (lf 10671595675) (lf 10671595675)) (node (lf 55530505183301) (lf 9150539929242110165056) (lf 55530505183301) (lf 55530505183301)) (node (lf 107598678076773038304280612) (lf 909828289194442764) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3350935) (lf 8781695121958818873412) (lf 3350935) (lf 3350935))) (node (node (lf 11208532131) (lf 105563585773596) (lf 11208532131) (lf 11208532131)) (node (lf 100344827939107644646129676) (lf 1008922872280514644) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 136904835916005) (lf 7674539171474529533974) (lf 136904835916005) (lf 136904835916005)) (lf 3457383)))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 1204357) (lf 1204357)) (node (lf 30239724199971) (lf 7527136358968959959068) (lf 30239724199971) (lf 30239724199971)) (node (lf 8707854107422429315212) (lf 125351842627684) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584194605) (lf 7305703369191469744150) (lf 7584194605) (lf 7584194605))) (node (node (lf 1400971) (lf 85769423388683) (lf 1400971) (lf 1400971)) (node (lf 12819243183) (lf 15301640264) (lf 12819243183) (lf 12819243183)) (node (lf 12544308438262509879316) (lf 936823494652723208) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1693419988264583272) (lf 936856480001851424) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1812111379) (lf 136347495497735) (lf 1812111379) (lf 1812111379)) (node (lf 4362592287) (lf 8412670155297269645356) (lf 4362592287) (lf 4362592287)) (node (lf 14832803997) (lf 6051198665889813790732) (lf 14832803997) (lf 14832803997)) (node (lf 3227927) (lf 882806693846089776) (lf 3227927) (lf 3227927))) (node (node (lf 121506572230805) (lf 16643981336) (lf 121506572230805) (lf 121506572230805)) (node (lf 56630151028807) (lf 112157300195400) (lf 56630151028807) (lf 56630151028807)) (node (lf 61029942616135) (lf 8191029990041315360788) (lf 61029942616135) (lf 61029942616135)) (lf 3457353))) (node (node (node (lf 2483101701) (lf 3539325) (lf 2483101701) (lf 2483101701)) (node (lf 1400875) (lf 954848890426392604) (lf 1400875) (lf 1400875)) (node (lf 16040730831) (lf 5534653800828964536328) (lf 16040730831) (lf 16040730831)) (node (lf 7449960527) (lf 7674755344256643710998) (lf 7449960527) (lf 7449960527))) (node (node (lf 7526974222789667537028) (lf 15435874315) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 106114751783085) (lf 126458065109076) (lf 106114751783085) (lf 106114751783085)) (node (lf 1827015) (lf 8781397851398063046664) (lf 1827015) (lf 1827015)) (node (lf 1941725) (lf 8560054952304818077732) (lf 1941725) (lf 1941725))) (node (node (lf 10182981044251920580612) (lf 1117009264881107028) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1441187619047604256) (lf 100063074910262) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 53332689952801) (lf 7231799293808627335180) (lf 53332689952801) (lf 53332689952801)) (node (lf 3178785) (lf 909834889216999492) (lf 3178785) (lf 3178785))) (node (node (lf 6375858207) (lf 105560230330392) (lf 6375858207) (lf 6375858207)) (node (lf 57729796874309) (lf 1117018059967332424) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108608413863) (lf 1071938082556870676) (lf 128108608413863) (lf 128108608413863)) (lf 3375445))) (node (node (node (lf 13221666949) (lf 9060614155) (lf 13221666949) (lf 13221666949)) (node (lf 26941055082509) (lf 105564659515436) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750363153) (lf 6124985639985762959368) (lf 53331750363153) (lf 53331750363153)) (node (lf 13577312605488510992432) (lf 7305793443383040573466) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1302673) (lf 94565113888779) (lf 1302673) (lf 1302673)) (node (lf 34638307581975) (lf 136354743648356) (lf 34638307581975) (lf 34638307581975)) (node (lf 1794139) (lf 882806691161735176) (lf 1794139) (lf 1794139)) (node (lf 3252619) (lf 855785095410728998) (lf 3252619) (lf 3252619))) (node (node (lf 10256632915856606773254) (lf 1117015861950873696) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 13356277955) (lf 1116992771199991862) (lf 13356277955) (lf 13356277955)) (node (lf 7181475939) (lf 8560027917512914272268) (lf 7181475939) (lf 7181475939)) (node (lf 3309867) (lf 8560172060188781084734) (lf 3309867) (lf 3309867))) (node (node (lf 53330676293657) (lf 1026940568519524376) (lf 53330676293657) (lf 53330676293657)) (node (lf 981897982156300426) (lf 9150593979034708475980) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 66527500755045) (lf 7674728321559367811092) (lf 66527500755045) (lf 66527500755045)) (lf 3375457))) (node (node (node (lf 79791760533807327459983364) (lf 123151744958475) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1062946280693907596) (lf 12214730806) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6107603027) (lf 7305586267904576503816) (lf 6107603027) (lf 6107603027)) (node (lf 958549) (lf 101166881308704) (lf 958549) (lf 958549))) (node (node (lf 5435957261) (lf 105560632983563) (lf 5435957261) (lf 5435957261)) (node (lf 16711622839) (lf 8486367059599694495788) (lf 16711622839) (lf 16711622839)) (node (lf 6241869901) (lf 7453376393276635529224) (lf 6241869901) (lf 6241869901)) (node (lf 3195149) (lf 8560199068592405823526) (lf 3195149) (lf 3195149))) (node (node (lf 10671579283) (lf 1026906483658555416) (lf 10671579283) (lf 10671579283)) (node (lf 97926681079912863791333380) (lf 981890279399964736) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 130307766132963) (lf 7305793435686459179020) (lf 130307766132963) (lf 130307766132963)) (node (lf 3473729) (lf 8781560015069509140550) (lf 3473729) (lf 3473729))) (node (node (lf 15235080355) (lf 119857237147676) (lf 15235080355) (lf 15235080355)) (node (lf 114912724082829) (lf 9150611997831264501844) (lf 114912724082829) (lf 114912724082829)) (node (lf 136355080093924) (lf 891795194289324054) (lf 136355080093924) (lf 136355080093924)) (lf 3391851))))) (node (node (node (node (node (lf 286725) (lf 3244399) (lf 286725) (lf 286725)) (node (lf 10773348923200854310916) (lf 10469900316) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 121510062301381) (lf 1117009263874408532) (lf 121510062301381) (lf 121510062301381)) (node (lf 13355938164705535475754) (lf 6493992586751244533782) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 79174032212100) (lf 136348502523928) (lf 79174032212100) (lf 79174032212100)) (node (lf 3288719399) (lf 119859653066816) (lf 3288719399) (lf 3288719399)) (node (lf 14698586323) (lf 693629111553441800) (lf 14698586323) (lf 14698586323)) (node (lf 974951) (lf 1071953475719790624) (lf 974951) (lf 974951))) (node (node (lf 5436088337) (lf 116557292929096) (lf 5436088337) (lf 5436088337)) (node (lf 1556650) (lf 1026915279751938092) (lf 1556650) (lf 1556650)) (node (lf 6241820749) (lf 7674755336560062316552) (lf 6241820749) (lf 6241820749)) (node (lf 3211535) (lf 7305703380186586021930) (lf 3211535) (lf 3211535))) (node (node (lf 18143888236565) (lf 12214255640) (lf 18143888236565) (lf 18143888236565)) (node (lf 125908377247941) (lf 1026926275271098432) (lf 125908377247941) (lf 125908377247941)) (node (lf 125909316706469) (lf 7674755338759085572108) (lf 125909316706469) (lf 125909316706469)) (node (lf 3195205) (lf 8191291228506517274698) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597575) (lf 3473785) (lf 1597575) (lf 1597575)) (node (lf 10847144912192639614982) (lf 864776897878818844) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 6376005711) (lf 1117019159479058534) (lf 6376005711) (lf 6376005711)) (node (lf 15906676909) (lf 936849887629803542) (lf 15906676909) (lf 15906676909))) (node (node (lf 81000833945388945089052676) (lf 589831) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12819226791) (lf 116561923440716) (lf 12819226791) (lf 12819226791)) (node (lf 14295916741) (lf 6493992579054663139336) (lf 14295916741) (lf 14295916741)) (node (lf 17249018089) (lf 999907975236206624) (lf 17249018089) (lf 17249018089))) (node (node (lf 10134659219) (lf 1026932874287022156) (lf 10134659219) (lf 10134659219)) (node (lf 12953575599) (lf 8412697176895033917484) (lf 12953575599) (lf 12953575599)) (node (lf 6510338079) (lf 7010429357724455305228) (lf 6510338079) (lf 6510338079)) (node (lf 3490073) (lf 7305766433879904206896) (lf 3490073) (lf 3490073))) (node (node (lf 120956816359564) (lf 1026915279751708696) (lf 120956816359564) (lf 120956816359564)) (node (lf 12027736546106338197510) (lf 116555749425224) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 65427854647335) (lf 7674539170375017906196) (lf 65427854647335) (lf 65427854647335)) (lf 3342667))) (node (node (node (lf 2483200005) (lf 3473791) (lf 2483200005) (lf 2483200005)) (node (lf 11745468587) (lf 8412724189696705167388) (lf 11745468587) (lf 11745468587)) (node (lf 16040714439) (lf 6493884492663606050824) (lf 16040714439) (lf 16040714439)) (node (lf 16040902830) (lf 8781695096670051434518) (lf 16040902830) (lf 16040902830))) (node (node (lf 385041) (lf 1106032) (lf 385041) (lf 385041)) (node (lf 864788446912544912) (lf 125358956118106) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 2023575) (lf 8191120055436793167880) (lf 2023575) (lf 2023575)) (node (lf 210014640652350) (lf 7305793448880598712356) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 10537312389) (lf 1035947770123173978) (lf 10537312389) (lf 10537312389)) (node (lf 141300197695665) (lf 954863184077553718) (lf 141300197695665) (lf 141300197695665)) (node (lf 1585320401323032608) (lf 828747003226963980) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3227941) (lf 909835988728627270) (lf 3227941) (lf 3227941))) (node (node (lf 14966579351) (lf 7114129432) (lf 14966579351) (lf 14966579351)) (node (lf 12101532530700077006856) (lf 136347495825480) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 135805726941351) (lf 7305658332095684329492) (lf 135805726941351) (lf 135805726941351)) (lf 3539285))) (node (node (node (lf 188423) (lf 1138712) (lf 188423) (lf 188423)) (node (lf 97318390292645) (lf 123156845821996) (lf 97318390292645) (lf 97318390292645)) (node (lf 101553901350691461298487312) (lf 7305577260705321746440) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 958547) (lf 8781695098869074690074) (lf 958547) (lf 958547))) (node (node (lf 1302663) (lf 100062672109579) (lf 1302663) (lf 1302663)) (node (lf 135802505339063) (lf 16643981418) (lf 135802505339063) (lf 135802505339063)) (node (lf 12765570287955625000986) (lf 1071957875511640072) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3482023) (lf 999900283486847014) (lf 3482023) (lf 3482023))) (node (node (lf 18143619768329) (lf 125353386180708) (lf 18143619768329) (lf 18143619768329)) (node (lf 14161600707) (lf 918839884214009920) (lf 14161600707) (lf 14161600707)) (node (lf 15504007363) (lf 7453250294686092181516) (lf 15504007363) (lf 15504007363)) (node (lf 3211569) (lf 8191246189211708604484) (lf 3211569) (lf 3211569))) (node (node (lf 87046201075363972785569808) (lf 123152819290136) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 44535388921869) (lf 1117004865827848268) (lf 44535388921869) (lf 44535388921869)) (node (lf 66528037642341) (lf 8191264177221939052564) (lf 66528037642341) (lf 66528037642341)) (lf 3539297)))) (node (node (node (node (lf 548875) (lf 3375473) (lf 548875) (lf 548875)) (node (lf 15369281699) (lf 7527046286976412385308) (lf 15369281699) (lf 15369281699)) (node (lf 130306155323533) (lf 9150612001129799385178) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941613) (lf 7231871356900223533078) (lf 1941613) (lf 1941613))) (node (node (lf 1138699) (lf 918820090991050763) (lf 1138699) (lf 1138699)) (node (lf 4228243499) (lf 12885770304) (lf 4228243499) (lf 4228243499)) (node (lf 1728707) (lf 738665108095631368) (lf 1728707) (lf 1728707)) (node (lf 2040055) (lf 111063023042592) (lf 2040055) (lf 2040055))) (node (node (lf 14026940557) (lf 123151745351691) (lf 14026940557) (lf 14026940557)) (node (lf 12752076954) (lf 8265060173910305767468) (lf 12752076954) (lf 12752076954)) (node (lf 14832853205) (lf 8560226073697495678984) (lf 14832853205) (lf 14832853205)) (node (lf 3326223) (lf 8560172049193664806954) (lf 3326223) (lf 3326223))) (node (node (lf 15944730714125) (lf 14227767320) (lf 15944730714125) (lf 15944730714125)) (node (lf 1026937276964839618) (lf 105560633327680) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 130307497435301) (lf 8560226075896518934540) (lf 130307497435301) (lf 130307497435301)) (node (lf 3162439) (lf 8560289163674697580624) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1335443) (lf 3219847) (lf 1335443) (lf 1335443)) (node (lf 127005875298467) (lf 1116978477548503068) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449731147) (lf 666609718516678668) (lf 7449731147) (lf 7449731147)) (node (lf 62129856929895) (lf 7674728322658879438870) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 112710479126669) (lf 13691314252) (lf 112710479126669) (lf 112710479126669)) (node (lf 35737416622125) (lf 126457528238156) (lf 35737416622125) (lf 35737416622125)) (node (lf 14832803989) (lf 8560027915313891016712) (lf 14832803989) (lf 14832803989)) (node (lf 1153058410315186360) (lf 999913472794427424) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14161207443) (lf 981901276059746388) (lf 14161207443) (lf 14161207443)) (node (lf 864796144030826654) (lf 1026915280154820652) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123710025195727) (lf 7674512144379207122956) (lf 123710025195727) (lf 123710025195727)) (node (lf 3277083) (lf 8560172052492199690288) (lf 3277083) (lf 3277083))) (node (node (lf 4228128799) (lf 100060390408216) (lf 4228128799) (lf 4228128799)) (node (lf 1035941177349128326) (lf 119853881704520) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 128108608643271) (lf 792714901499150356) (lf 128108608643271) (lf 128108608643271)) (lf 3490125))) (node (node (node (lf 10000343173) (lf 85770966892555) (lf 10000343173) (lf 10000343173)) (node (lf 1417261) (lf 9150593952646429409308) (lf 1417261) (lf 1417261)) (node (lf 53331750412361) (lf 7674476113383164837896) (lf 53331750412361) (lf 53331750412361)) (node (lf 131407076245678) (lf 1044919782924877850) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 385031) (lf 16643981323) (lf 385031) (lf 385031)) (node (lf 1507492) (lf 125359358771296) (lf 1507492) (lf 1507492)) (node (lf 14966907031) (lf 7231916385199915925512) (lf 14966907031) (lf 14966907031)) (node (lf 17249018049) (lf 8191246171619522560036) (lf 17249018049) (lf 17249018049))) (node (node (lf 954848892909928580) (lf 1117012562409111559) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 140750441873584) (lf 981884781841825846) (lf 140750441873584) (lf 140750441873584)) (node (lf 17248821471) (lf 101164465258508) (lf 17248821471) (lf 17248821471)) (node (lf 3227943) (lf 1071965575314260038) (lf 3227943) (lf 3227943))) (node (node (lf 35736342749209) (lf 1026932871938015256) (lf 35736342749209) (lf 35736342749209)) (node (lf 99739700883462732043010058) (lf 9150539935839179931724) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9076870068535266394278) (lf 7674638249566820237332) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3473755))) (node (node (node (lf 1237127) (lf 112159246352408) (lf 1237127) (lf 1237127)) (node (lf 130303739125925) (lf 11543642156) (lf 130303739125925) (lf 130303739125925)) (node (lf 123159329751244) (lf 8559955857719852957704) (lf 123159329751244) (lf 123159329751244)) (node (lf 13651122103079349665842) (lf 1044925280483049504) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1695903) (lf 918839882200645643) (lf 1695903) (lf 1695903)) (node (lf 105015642742935) (lf 819749697698054188) (lf 105015642742935) (lf 105015642742935)) (node (lf 999920078253867210) (lf 8781505937789120135176) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3178761) (lf 7305793449980110340134) (lf 3178761) (lf 3178761))) (node (node (lf 1269787) (lf 7517061131) (lf 1269787) (lf 1269787)) (node (lf 8338874188302428700867) (lf 8412670166292385923136) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 59930430971973) (lf 8560081960708442816524) (lf 59930430971973) (lf 59930430971973)) (node (lf 3522871) (lf 8560226106682844512324) (lf 3522871) (lf 3522871))) (node (node (lf 2886000675) (lf 7517061144) (lf 2886000675) (lf 2886000675)) (node (lf 100344827939109294114947140) (lf 981901274113589332) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13282160193960349040712) (lf 8781695095570539806740) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3457381)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506545) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15369281669) (lf 774704904928591900) (lf 15369281669) (lf 15369281669)) (node (lf 8117504253868195217548) (lf 1117015860944175200) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315742765) (lf 6494019608349008805910) (lf 7315742765) (lf 7315742765))) (node (node (lf 614411) (lf 1035913685262712860) (lf 614411) (lf 614411)) (node (lf 7449600047) (lf 14227767368) (lf 7449600047) (lf 7449600047)) (node (lf 1744981) (lf 882780298318970888) (lf 1744981) (lf 1744981)) (node (lf 2023607) (lf 130854232637472) (lf 2023607) (lf 2023607))) (node (node (lf 936845489248239752) (lf 126452897726536) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1564735) (lf 9150503889449974857772) (lf 1564735) (lf 1564735)) (node (lf 15101305037) (lf 5534689831825006821388) (lf 15101305037) (lf 15101305037)) (node (lf 3277077) (lf 8191264189316566958122) (lf 3277077) (lf 3277077))) (node (node (lf 85837127663780156267462668) (lf 15435874328) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1026937276964839556) (lf 1008918473160097864) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1062975421309026468) (lf 7231799298206673846292) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3293511))) (node (node (node (lf 1089541) (lf 3441021) (lf 1089541) (lf 1089541)) (node (lf 1035927981061849222) (lf 9150503880653881835548) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14027448523) (lf 101166881873968) (lf 14027448523) (lf 14027448523)) (node (lf 7584210991) (lf 7674737329858134196246) (lf 7584210991) (lf 7584210991))) (node (node (lf 112711552835717) (lf 15033171979) (lf 112711552835717) (lf 112711552835717)) (node (lf 11215908654132681342992) (lf 119860995244116) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1827027) (lf 7674593206973476683784) (lf 1827027) (lf 1827027)) (node (lf 1711431637323710524) (lf 1071984262045827104) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 46731190542357) (lf 116555346771979) (lf 46731190542357) (lf 46731190542357)) (node (lf 35738356162593) (lf 1116987273641803820) (lf 35738356162593) (lf 35738356162593)) (node (lf 1843297) (lf 6051207673089068548108) (lf 1843297) (lf 1843297)) (node (lf 3473693) (lf 8781695110963702595632) (lf 3473693) (lf 3473693))) (node (node (lf 6375596059) (lf 1116992771199516696) (lf 6375596059) (lf 6375596059)) (node (lf 57729796874311) (lf 1117015860944044104) (lf 57729796874311) (lf 57729796874311)) (node (lf 131407277777063) (lf 936830091722489876) (lf 131407277777063) (lf 131407277777063)) (lf 3260753))) (node (node (node (lf 11074117765) (lf 125353386082315) (lf 11074117765) (lf 11074117765)) (node (lf 33538124898341) (lf 1035913683316555804) (lf 33538124898341) (lf 33538124898341)) (node (lf 62127843418185) (lf 5682263782215928414216) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129722499121) (lf 7305703371390492999706) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 81605370723245044590002182) (lf 981879282806915083) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12349374612) (lf 126459138850916) (lf 12349374612) (lf 12349374612)) (node (lf 2040033) (lf 8560081958509419560968) (lf 2040033) (lf 2040033)) (node (lf 3187075) (lf 7305676356389798494246) (lf 3187075) (lf 3187075))) (node (node (lf 84022336846697872777953286) (lf 123152416636939) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 5033746499) (lf 9150611981338590085174) (lf 5033746499) (lf 5033746499)) (node (lf 1153045214564942032) (lf 936825693675978764) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3162411) (lf 1071984267011932264) (lf 3162411) (lf 3162411))) (node (node (lf 53330676293661) (lf 1026937269984591896) (lf 53330676293661) (lf 53330676293661)) (node (lf 120410282221763) (lf 981896876469731404) (lf 120410282221763) (lf 120410282221763)) (node (lf 9076870067985174806694) (lf 8560145015501272629268) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3277151))) (node (node (node (lf 40133852209157) (lf 119855827861528) (lf 40133852209157) (lf 40133852209157)) (node (lf 130303739076749) (lf 123157516910646) (lf 130303739076749) (lf 130303739076749)) (node (lf 123159329751184) (lf 6493929528659879837704) (lf 123159329751184) (lf 123159329751184)) (node (lf 16510632146) (lf 936839987327189024) (lf 16510632146) (lf 16510632146))) (node (node (lf 1140957193) (lf 1026926274868150283) (lf 1140957193) (lf 1140957193)) (node (lf 1107986675685179542) (lf 7822284272944942678060) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1810525) (lf 8191237149027105013768) (lf 1810525) (lf 1810525)) (node (lf 3293449) (lf 7453376409769309945894) (lf 3293449) (lf 3293449))) (node (node (lf 10537361555) (lf 774704900767711256) (lf 10537361555) (lf 10537361555)) (node (lf 55531042054213) (lf 8265123235300205346880) (lf 55531042054213) (lf 55531042054213)) (node (lf 107598678058756990325784612) (lf 936849886958714892) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3375425) (lf 7674755370644922777670) (lf 3375425) (lf 3375425))) (node (node (lf 11476967587) (lf 10469572636) (lf 11476967587) (lf 11476967587)) (node (lf 114912724082885) (lf 9150593983432754987092) (lf 114912724082885) (lf 114912724082885)) (node (lf 136355080093924) (lf 792716001010778134) (lf 136355080093924) (lf 136355080093924)) (lf 3228009)))) (node (node (node (node (lf 1335429) (lf 3375481) (lf 1335429) (lf 1335429)) (node (lf 56628540137507) (lf 7822284264148849655836) (lf 56628540137507) (lf 56628540137507)) (node (lf 8707854109071898083468) (lf 1117018059967381604) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7315693645) (lf 7674638250666331865110) (lf 7315693645) (lf 7315693645))) (node (node (lf 1663115) (lf 12214255627) (lf 1663115) (lf 1663115)) (node (lf 16040468655) (lf 15435874376) (lf 16040468655) (lf 16040468655)) (node (lf 12544308434414017740820) (lf 999873890375434248) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 206716307161204) (lf 999906875724562464) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 3422724115) (lf 954875280248963148) (lf 3422724115) (lf 3422724115)) (node (lf 4228309039) (lf 954857686116761644) (lf 4228309039) (lf 4228309039)) (node (lf 14832738461) (lf 6124985642184786214924) (lf 14832738461) (lf 14832738461)) (node (lf 3277079) (lf 891813893100847152) (lf 3277079) (lf 3277079))) (node (node (lf 86321998758028) (lf 864785690750451736) (lf 86321998758028) (lf 86321998758028)) (node (lf 12027628456416746422278) (lf 1117004865827602504) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 61029942616103) (lf 8559964871516177481748) (lf 61029942616103) (lf 61029942616103)) (lf 3162443))) (node (node (node (lf 4630585349) (lf 3359103) (lf 4630585349) (lf 4630585349)) (node (lf 10994466657705893576714) (lf 9150539909450900865052) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 13893198023) (lf 5682227753418909384712) (lf 13893198023) (lf 13893198023)) (node (lf 7449960495) (lf 8560199059796312801302) (lf 7449960495) (lf 7449960495))) (node (node (lf 7527046280383705464964) (lf 15436177510) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 106114751766673) (lf 14227947604) (lf 106114751766673) (lf 106114751766673)) (node (lf 2023647) (lf 6494019600652427411464) (lf 2023647) (lf 2023647)) (node (lf 17181802716) (lf 7231916400593078714404) (lf 17181802716) (lf 17181802716))) (node (node (lf 10182981046450943836164) (lf 1008926169741606919) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1441187618913386528) (lf 1116992771199664182) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 1585320401457348688) (lf 7305586270103599759372) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3211553) (lf 936856486981271620) (lf 3211553) (lf 3211553))) (node (node (lf 10671579287) (lf 1116998268757737496) (lf 10671579287) (lf 10671579287)) (node (lf 44535120437257) (lf 126450951569480) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407143526599) (lf 6493992585651732906004) (lf 131407143526599) (lf 131407143526599)) (lf 3391829))) (node (node (node (lf 13221798021) (lf 136348502523915) (lf 13221798021) (lf 13221798021)) (node (lf 90673421238059478307651620) (lf 11543314476) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 62127843385361) (lf 6493920521460625080328) (lf 62127843385361) (lf 62127843385361)) (node (lf 13577312605488510795824) (lf 7453376403172240179226) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1433745) (lf 94567328989228) (lf 1433745) (lf 1433745)) (node (lf 65424633159703) (lf 15435907174) (lf 65424633159703) (lf 65424633159703)) (node (lf 52233044189259) (lf 891813890416492552) (lf 52233044189259) (lf 52233044189259)) (node (lf 3260675) (lf 882806693175001126) (lf 3260675) (lf 3260675))) (node (node (lf 12282159251) (lf 1035953267681312868) (lf 12282159251) (lf 12282159251)) (node (lf 13624713411) (lf 105560230395968) (lf 13624713411) (lf 13624713411)) (node (lf 7181492323) (lf 828753600296828940) (lf 7181492323) (lf 7181492323)) (node (lf 3391789) (lf 7453376422963449479230) (lf 3391789) (lf 3391789))) (node (node (lf 87045020344130017658339344) (lf 1117012562409111576) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 981896882577490058) (lf 1026932872340865100) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 57731273498697) (lf 8191237155624174780436) (lf 57731273498697) (lf 57731273498697)) (lf 3408225))) (node (node (node (lf 9740205138888510980100) (lf 125353386082328) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1062944631225090188) (lf 136351656640566) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5704933443) (lf 7674521149379438624776) (lf 5704933443) (lf 5704933443)) (node (lf 2023543) (lf 882802288551657504) (lf 2023543) (lf 2023543))) (node (node (lf 2214731785) (lf 1116998269764829248) (lf 2214731785) (lf 2214731785)) (node (lf 136902151184567) (lf 864785693569187884) (lf 136902151184567) (lf 136902151184567)) (node (lf 6241869853) (lf 7674737322161552801800) (lf 6241869853) (lf 6241869853)) (node (lf 3244301) (lf 8781559997477323096102) (lf 3244301) (lf 3244301))) (node (node (lf 14698143899) (lf 1035913683047514136) (lf 14698143899) (lf 14698143899)) (node (lf 97926681115941660810297348) (lf 9150566950839874437184) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 128108474425541) (lf 8560172032700990390284) (lf 128108474425541) (lf 128108474425541)) (node (lf 3506497) (lf 8560226107782356140102) (lf 3506497) (lf 3506497))) (node (node (lf 15235113123) (lf 123155772080156) (lf 15235113123) (lf 15235113123)) (node (lf 121509793849541) (lf 1035944469642133588) (lf 121509793849541) (lf 121509793849541)) (node (lf 16644907238) (lf 936831191234117654) (lf 16644907238) (lf 16644907238)) (lf 3441003))))) (node (node (node (node (node (lf 548869) (lf 3285391) (lf 548869) (lf 548869)) (node (lf 1315106069256880132) (lf 136349911810076) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 130306155323589) (lf 8486529214475047567450) (lf 130306155323589) (lf 130306155323589)) (node (lf 13355938164705535279146) (lf 7305649325995941199894) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 9195012228) (lf 10469212171) (lf 9195012228) (lf 9195012228)) (node (lf 4228259887) (lf 123158187999296) (lf 4228259887) (lf 4228259887)) (node (lf 14295916739) (lf 828747002958528520) (lf 14295916739) (lf 14295916739)) (node (lf 974903) (lf 104465953177632) (lf 974903) (lf 974903))) (node (node (lf 5436219409) (lf 116553870278667) (lf 5436219409) (lf 5436219409)) (node (lf 1556634) (lf 94565114118188) (lf 1556634) (lf 1556634)) (node (lf 6241820701) (lf 8191264170624869285896) (lf 6241820701) (lf 6241820701)) (node (lf 3244303) (lf 8560081977201117233194) (lf 3244303) (lf 3244303))) (node (node (lf 18143888236557) (lf 12885426200) (lf 18143888236557) (lf 18143888236557)) (node (lf 117111747289221) (lf 1026926275673751616) (lf 117111747289221) (lf 117111747289221)) (node (lf 130307766132933) (lf 8191264172823892541452) (lf 130307766132933) (lf 130307766132933)) (node (lf 3227973) (lf 8560226109981379395658) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1204363) (lf 3506553) (lf 1204363) (lf 1204363)) (node (lf 10847144912193109417990) (lf 9150449837458353291292) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 7449747535) (lf 136347495825514) (lf 7449747535) (lf 7449747535)) (node (lf 15906480301) (lf 1044936278686892054) (lf 15906480301) (lf 15906480301))) (node (node (lf 81000834017446539126980612) (lf 1105992) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040452263) (lf 119860458373196) (lf 16040452263) (lf 16040452263)) (node (lf 14295916693) (lf 7231862342004387381256) (lf 14295916693) (lf 14295916693)) (node (lf 141303956185273) (lf 1044943972181000224) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10403094675) (lf 112157300195339) (lf 10403094675) (lf 10403094675)) (node (lf 12953575583) (lf 981879284283686956) (lf 12953575583) (lf 12953575583)) (node (lf 6376087631) (lf 7231790286609372577804) (lf 6376087631) (lf 6376087631)) (node (lf 3162395) (lf 7305793455477668479024) (lf 3162395) (lf 3162395))) (node (node (lf 1302559) (lf 94565113888792) (lf 1302559) (lf 1302559)) (node (lf 13893165251) (lf 1117009263874179144) (lf 13893165251) (lf 13893165251)) (node (lf 108203214782563847118798918) (lf 8191048004439824875540) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3375437))) (node (node (node (lf 4630683653) (lf 3506559) (lf 4630683653) (lf 4630683653)) (node (lf 11611234467) (lf 8486511165991677591580) (lf 11611234467) (lf 11611234467)) (node (lf 16040845519) (lf 828739306377019400) (lf 16040845519) (lf 16040845519)) (node (lf 131407076245678) (lf 101165404782618) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 647185) (lf 917515) (lf 647185) (lf 647185)) (node (lf 105564995960976) (lf 14630600794) (lf 105564995960976) (lf 105564995960976)) (node (lf 14967005383) (lf 8560054936911655288840) (lf 14967005383) (lf 14967005383)) (node (lf 210014640521278) (lf 7674728330355460833316) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 117108525670533) (lf 119853881704459) (lf 117108525670533) (lf 117108525670533)) (node (lf 106115624272048) (lf 9150539923744552026166) (lf 106115624272048) (lf 106115624272048)) (node (lf 15101321437) (lf 7231817308207136849932) (lf 15101321437) (lf 15101321437)) (node (lf 3260709) (lf 936857586492899398) (lf 3260709) (lf 3260709))) (node (node (lf 14966841503) (lf 7516782616) (lf 14966841503) (lf 14966841503)) (node (lf 1663051) (lf 8043735291414593568844) (lf 1663051) (lf 1663051)) (node (lf 131407143297191) (lf 7674593213570546450452) (lf 131407143297191) (lf 131407143297191)) (lf 3359067))) (node (node (node (lf 319495) (lf 94560952975371) (lf 319495) (lf 319495)) (node (lf 97318390292621) (lf 125355869110316) (lf 97318390292621) (lf 97318390292621)) (node (lf 101553901350691461298454544) (lf 7453151213295266594824) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 974947) (lf 882795691481792544) (lf 974947) (lf 974947))) (node (node (lf 1433735) (lf 100063074762763) (lf 1433735) (lf 1433735)) (node (lf 101717107859607) (lf 16643981424) (lf 101717107859607) (lf 101717107859607)) (node (lf 12765570287955624935450) (lf 7674701293364533772296) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3514795) (lf 1044936279760633894) (lf 3514795) (lf 3514795))) (node (node (lf 18143619751945) (lf 125351842578443) (lf 18143619751945) (lf 18143619751945)) (node (lf 15235342531) (lf 918839884616663104) (lf 15235342531) (lf 15235342531)) (node (lf 15504007331) (lf 8560054939110678544396) (lf 15504007331) (lf 15504007331)) (node (lf 3244337) (lf 8560181070686570725444) (lf 3244337) (lf 3244337))) (node (node (lf 1335331) (lf 1117015860944044056) (lf 1335331) (lf 1335331)) (node (lf 42336231399437) (lf 1117004865827897420) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129454227529) (lf 8191291198819703324692) (lf 62129454227529) (lf 62129454227529)) (lf 3375461)))) (node (node (node (node (lf 286739) (lf 3408241) (lf 286739) (lf 286739)) (node (lf 11611185285) (lf 7822194192156302082076) (lf 11611185285) (lf 11611185285)) (node (lf 121509793800333) (lf 1117012562409242714) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584194667) (lf 7305658333195195957270) (lf 7584194667) (lf 7584194667))) (node (node (lf 106507) (lf 954848888546885643) (lf 106507) (lf 106507)) (node (lf 7449468971) (lf 12885819456) (lf 7449468971) (lf 7449468971)) (node (lf 1728659) (lf 747672307484590088) (lf 1728659) (lf 1728659)) (node (lf 16712130743) (lf 114361557975072) (lf 16712130743) (lf 16712130743))) (node (node (lf 11879456905) (lf 125353386082376) (lf 11879456905) (lf 11879456905)) (node (lf 4362575917) (lf 8412634126500250615852) (lf 4362575917) (lf 4362575917)) (node (lf 14832853197) (lf 8781587002582412951560) (lf 14832853197) (lf 14832853197)) (node (lf 3178773) (lf 7453376411968333201450) (lf 3178773) (lf 3178773))) (node (node (lf 18143888187405) (lf 14630469656) (lf 18143888187405) (lf 18143888187405)) (node (lf 954875284410613892) (lf 1116998268758081600) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1062977070778040516) (lf 8781695091172493295628) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3211591) (lf 8781695128555888640080) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597587) (lf 3375485) (lf 1597587) (lf 1597587)) (node (lf 127005875364007) (lf 8412634117704157593628) (lf 127005875364007) (lf 127005875364007)) (node (lf 6375989319) (lf 936830094205911060) (lf 6375989319) (lf 6375989319)) (node (lf 7584211051) (lf 8191237156723686408214) (lf 7584211051) (lf 7584211051))) (node (node (lf 112711552868493) (lf 14228185172) (lf 112711552868493) (lf 112711552868493)) (node (lf 62126769446959) (lf 13691076684) (lf 62126769446959) (lf 62126769446959)) (node (lf 14295802005) (lf 828753600028393480) (lf 14295802005) (lf 14295802005)) (node (lf 893021) (lf 1044949469739221024) (lf 893021) (lf 893021))) (node (node (lf 14161240211) (lf 1026937272333533268) (lf 14161240211) (lf 14161240211)) (node (lf 1581121) (lf 1026915280557473836) (lf 1581121) (lf 1581121)) (node (lf 15101321423) (lf 8191020978444014092300) (lf 15101321423) (lf 15101321423)) (node (lf 3326235) (lf 7674737344151785357360) (lf 3326235) (lf 3326235))) (node (node (lf 6375612447) (lf 954863182198259736) (lf 6375612447) (lf 6375612447)) (node (lf 44535120453701) (lf 119854284357704) (lf 44535120453701) (lf 44535120453701)) (node (lf 128108608643239) (lf 101165002129428) (lf 128108608643239) (lf 128108608643239)) (lf 3178833))) (node (node (node (lf 11074084997) (lf 1105931) (lf 11074084997) (lf 11074084997)) (node (lf 26941055131685) (lf 8486529180390187106332) (lf 26941055131685) (lf 26941055131685)) (node (lf 62127843434569) (lf 8190984947447971807240) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856913489) (lf 828753601236353050) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 385055) (lf 819749693805658123) (lf 385055) (lf 385055)) (node (lf 1507476) (lf 15033253984) (lf 1507476) (lf 1507476)) (node (lf 1108007568218308758) (lf 7305703361494888349704) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 17248821441) (lf 8191291207615796346916) (lf 17248821441) (lf 17248821441))) (node (node (lf 1237015) (lf 1117012563415990362) (lf 1237015) (lf 1237015)) (node (lf 1597507) (lf 9150566945342316298294) (lf 1597507) (lf 1597507)) (node (lf 141302345490641) (lf 882782497342226444) (lf 141302345490641) (lf 141302345490641)) (node (lf 3260711) (lf 936859785516154954) (lf 3260711) (lf 3260711))) (node (node (lf 53328528793625) (lf 112157300195352) (lf 53328528793625) (lf 53328528793625)) (node (lf 99740291179273090748661770) (lf 8265123241897275113548) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8781695141208057757862) (lf 855785094202769428) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3490139))) (node (node (node (lf 1368199) (lf 112155286503435) (lf 1368199) (lf 1368199)) (node (lf 97318390243469) (lf 136350985551916) (lf 97318390243469) (lf 97318390243469)) (node (lf 1008921229322190992) (lf 8781316786604770230280) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2023651) (lf 101166210138144) (lf 2023651) (lf 2023651))) (node (node (lf 1695919) (lf 954868679756480523) (lf 1695919) (lf 1695919)) (node (lf 135802505322647) (lf 9150404810258172526636) (lf 135802505322647) (lf 135802505322647)) (node (lf 999920078253867162) (lf 7305793433487435923464) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3211529) (lf 7674728331454972461094) (lf 3211529) (lf 3211529))) (node (node (lf 85232590831888008332066826) (lf 9329049706) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1613893) (lf 954868681233039424) (lf 1613893) (lf 1613893)) (node (lf 57731139018789) (lf 882806691430170636) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277119) (lf 8781587035567761784900) (lf 3277119) (lf 3277119))) (node (node (lf 3422871587) (lf 136347495776280) (lf 3422871587) (lf 3422871587)) (node (lf 100344827885064449117683724) (lf 9150566961834990714964) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13282196222757368004680) (lf 7231817313704694988822) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3506533)))) (node (node (node (node (lf 1106053) (lf 3539313) (lf 1106053) (lf 1106053)) (node (lf 1026915284114751620) (lf 774704905331245084) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8707800064226900869260) (lf 1035953265735155812) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584194661) (lf 828759098526138390) (lf 7584194661) (lf 7584194661))) (node (node (lf 1155211) (lf 85769020735499) (lf 1155211) (lf 1155211)) (node (lf 11879702699) (lf 14630469704) (lf 11879702699) (lf 11879702699)) (node (lf 46734814781461) (lf 891787497707929608) (lf 46734814781461) (lf 46734814781461)) (node (lf 2039929) (lf 1044939574134423584) (lf 2039929) (lf 2039929))) (node (node (lf 1204243) (lf 7114129419) (lf 1204243) (lf 1204243)) (node (lf 4362592311) (lf 8043735273822407524396) (lf 4362592311) (lf 4362592311)) (node (lf 15101304989) (lf 5682263784414951669772) (lf 15101304989) (lf 15101304989)) (node (lf 3162391) (lf 8560226092389193351210) (lf 3162391) (lf 3162391))) (node (node (lf 85837127663781805736230924) (lf 868376) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1630279) (lf 1026932871938015304) (lf 1630279) (lf 1630279)) (node (lf 1062977070777794724) (lf 7305586274501646270484) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3342663))) (node (node (node (lf 872488965) (lf 3473789) (lf 872488965) (lf 872488965)) (node (lf 1035927981531652230) (lf 8412670146501176623132) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14027448519) (lf 936856482484977732) (lf 14027448519) (lf 14027448519)) (node (lf 7449960551) (lf 8191246163922941165590) (lf 7449960551) (lf 7449960551))) (node (node (lf 112711552966797) (lf 15301927012) (lf 112711552966797) (lf 112711552966797)) (node (lf 11216124826914795126800) (lf 123159530176596) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1728711) (lf 8191102041038283653128) (lf 1728711) (lf 1728711)) (node (lf 2105581) (lf 828753601907441700) (lf 2105581) (lf 2105581))) (node (node (lf 10182728842672787832836) (lf 116557293158484) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1441187619047702576) (lf 1116987273641852972) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 53332690051153) (lf 6272568601973985820684) (lf 53332690051153) (lf 53332690051153)) (node (lf 3490077) (lf 1044939579503476798) (lf 3490077) (lf 3490077))) (node (node (lf 4228112407) (lf 105557948629016) (lf 4228112407) (lf 4228112407)) (node (lf 44535120453641) (lf 125351439925320) (lf 44535120453641) (lf 44535120453641)) (node (lf 135805324288199) (lf 999880487445200916) (lf 135805324288199) (lf 135805324288199)) (lf 3293521))) (node (node (node (lf 13221601413) (lf 126452897726475) (lf 13221601413) (lf 13221601413)) (node (lf 24741897609229) (lf 85769424027676) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192781) (lf 666607513789169672) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129454063665) (lf 891813891624452122) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1187979) (lf 1008900883591462956) (lf 1187979) (lf 1187979)) (node (lf 1499191) (lf 15301689444) (lf 1499191) (lf 1499191)) (node (lf 16711950549) (lf 8781442887394336833544) (lf 16711950549) (lf 16711950549)) (node (lf 3195139) (lf 828759099599880230) (lf 3195139) (lf 3195139))) (node (node (lf 10256524826167014998022) (lf 123154362925152) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 5570617411) (lf 100063075188790) (lf 5570617411) (lf 5570617411)) (node (lf 1859683) (lf 1044912086343483404) (lf 1859683) (lf 1859683)) (node (lf 3195179) (lf 7305793463174249873470) (lf 3195179) (lf 3195179))) (node (node (lf 35736342700049) (lf 116555346771992) (lf 35736342700049) (lf 35736342700049)) (node (lf 8043708269824413548682) (lf 9150566957436944203852) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1908841) (lf 7305793440084505690132) (lf 1908841) (lf 1908841)) (lf 3318163))) (node (node (node (lf 40133852274697) (lf 119852807421963) (lf 40133852274697) (lf 40133852274697)) (node (lf 792728653582860428) (lf 125356540198966) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 123159329734800) (lf 828744803935240200) (lf 123159329734800) (lf 123159329734800)) (node (lf 991349) (lf 1044926379994693664) (lf 991349) (lf 991349))) (node (node (lf 2214731789) (lf 105560230330379) (lf 2214731789) (lf 2214731789)) (node (lf 1107989974220062870) (lf 8043645201829859950636) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6510321755) (lf 8560172030501967134728) (lf 6510321755) (lf 6510321755)) (node (lf 3326217) (lf 7674737338654227218470) (lf 3326217) (lf 3326217))) (node (node (lf 120407060603027) (lf 85766739034136) (lf 120407060603027) (lf 120407060603027)) (node (lf 55531042086981) (lf 8412697187890150195264) (lf 55531042086981) (lf 55531042086981)) (node (lf 107598678076771388835266596) (lf 1044936278015803404) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3408193) (lf 8191264204709729747014) (lf 3408193) (lf 3408193))) (node (node (lf 15235063971) (lf 112160655638556) (lf 15235063971) (lf 15235063971)) (node (lf 121510062301387) (lf 1026937270387376212) (lf 121510062301387) (lf 121510062301387)) (node (lf 136355080093924) (lf 101165136347158) (lf 136355080093924) (lf 136355080093924)) (lf 3309929)))) (node (node (node (node (lf 1597573) (lf 3408249) (lf 1597573) (lf 1597573)) (node (lf 56628540203047) (lf 8412580074508629049372) (lf 56628540203047) (lf 56628540203047)) (node (lf 1695823) (lf 1117018059967430756) (lf 1695823) (lf 1695823)) (node (lf 7315693613) (lf 855785094336987158) (lf 7315693613) (lf 7315693613))) (node (node (lf 1155085) (lf 12886007872) (lf 1155085) (lf 1155085)) (node (lf 11745452199) (lf 868424) (lf 11745452199) (lf 11745452199)) (node (lf 102762974726246480931749908) (lf 1044909887320227848) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 141303956300009) (lf 1044942872669356064) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1812127763) (lf 981896874993221643) (lf 1812127763) (lf 1812127763)) (node (lf 4228309023) (lf 954857686519414828) (lf 4228309023) (lf 4228309023)) (node (lf 1826911) (lf 6272559594774731063308) (lf 1826911) (lf 1826911)) (node (lf 3293463) (lf 936849889374634032) (lf 3293463) (lf 3293463))) (node (node (lf 120956816408724) (lf 94562832187416) (lf 120956816408724) (lf 120956816408724)) (node (lf 98531217785703672605851654) (lf 981901273039798344) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273252903) (lf 828747003763834900) (lf 57731273252903) (lf 57731273252903)) (lf 3195211))) (node (node (node (lf 1409392645) (lf 3383707) (lf 1409392645) (lf 1409392645)) (node (lf 90068884478223274941366282) (lf 8486484144393913319452) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966972619) (lf 630578716770140168) (lf 14966972619) (lf 14966972619)) (node (lf 7449927727) (lf 8191291199919214952470) (lf 7449927727) (lf 7449927727))) (node (node (lf 7527046286980976582794) (lf 868363) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 864788446912544912) (lf 14227996756) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1826967) (lf 828755799051681800) (lf 1826967) (lf 1826967)) (node (lf 7986733119) (lf 8560081973902582349860) (lf 7986733119) (lf 7986733119))) (node (node (lf 10537312403) (lf 1008926169741606923) (lf 10537312403) (lf 10537312403)) (node (lf 106115691389105) (lf 8265096208204882935862) (lf 106115691389105) (lf 106115691389105)) (node (lf 1585320401457348640) (lf 7453160222693544607756) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3244321) (lf 999906881764573252) (lf 3244321) (lf 3244321))) (node (node (lf 12819095707) (lf 112155286896664) (lf 12819095707) (lf 12819095707)) (node (lf 57729259970569) (lf 126451354222664) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407143526567) (lf 7674584206371291693076) (lf 131407143526567) (lf 131407143526567)) (lf 3424597))) (node (node (node (lf 7231862348606289805445) (lf 85770966892568) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 90673421238059478307651596) (lf 112161729380396) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 62128917192721) (lf 828743704423596040) (lf 62128917192721) (lf 62128917192721)) (node (lf 13577312604388730732592) (lf 7674737332057157451802) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1695889) (lf 94567329038380) (lf 1695889) (lf 1695889)) (node (lf 11437512784544503578646) (lf 15435956326) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232909905995) (lf 936849886690279432) (lf 52232909905995) (lf 52232909905995)) (node (lf 3318163) (lf 891813892429758502) (lf 3318163) (lf 3318163))) (node (node (lf 819742003734659206) (lf 125353386131556) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 14161584323) (lf 1116998268757803072) (lf 14161584323) (lf 14161584323)) (node (lf 15504023779) (lf 7305658327697637818380) (lf 15504023779) (lf 15504023779)) (node (lf 3457325) (lf 7674737351848366751806) (lf 3457325) (lf 3457325))) (node (node (lf 87046200935750735069642768) (lf 1026943867054456856) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 981897982089117834) (lf 1026932872743518284) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 66528037642343) (lf 8560172037099036901396) (lf 66528037642343) (lf 66528037642343)) (lf 3440993))) (node (node (node (lf 9740205143287027277830) (lf 126452897726488) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1062946280693858444) (lf 12885491776) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5704933395) (lf 8191029983444245594120) (lf 5704933395) (lf 5704933395)) (node (lf 991351) (lf 891809487940616224) (lf 991351) (lf 991351))) (node (node (lf 3288473609) (lf 112159246352456) (lf 3288473609) (lf 3288473609)) (node (lf 16711688377) (lf 864785693971841068) (lf 16711688377) (lf 16711688377)) (node (lf 6510321749) (lf 8191246156226359771144) (lf 6510321749) (lf 6510321749)) (node (lf 3260685) (lf 8560226090190170095654) (lf 3260685) (lf 3260685))) (node (node (lf 14698111123) (lf 85769020735512) (lf 14698111123) (lf 14698111123)) (node (lf 117111747289283) (lf 8412724209487914467392) (lf 117111747289283) (lf 117111747289283)) (node (lf 128108474425509) (lf 7453376395475658784780) (lf 128108474425509) (lf 128108474425509)) (node (lf 3522881) (lf 8781587036667273412678) (lf 3522881) (lf 3522881))) (node (node (lf 1017906985415508131) (lf 125354795368476) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 130305886871749) (lf 1035944470044786772) (lf 130305886871749) (lf 130305886871749)) (node (lf 16644907236) (lf 999881586956828694) (lf 16644907236) (lf 16644907236)) (lf 3457387))))))
set_option maxRecDepth 524288 in
private def p35660 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44ae06a870710361e44895512f85b61d42896c2db2111426e06a870710361e4484d512b8b460e92894c0df058d449e01b80a6a24b1bc43ac512381fe10a4885511f8842018c1aa911ea243018c88fc3b7073d447607f842f0b3e442a88bd11701a9446e3d78462a2330a8c32451178e0e1bc403e470d8e1a035288ac4af09b1444e031816502ad444630083d0a21f0b5c1184fdb8a763f6a886c6f10f65442e1dc86db80c61b6a884c3810b29436e0b290daa20f1c0c06a5055a0aa088a882c149096543f603190fca20703b40758648a2031bc43b350ff81fa01fe031807ea1fb00ec03c50fb82ca03f41428750a1f3166432650f780c600f41df807aa1eb0cd415c50f38a76119a878c32f058d425e07680eb20d316d4326475180c6425c3eb87510442003c0029068a12f018c37a871f212d421e8438226a1df018c0b281588edf201c3b750ed81b603ac16350eb849a0afa874d08f0e5541d600a80d520ea1b5a3adc7d70eb5439e07784748f0f206c3c350e5824a41623cbc7730f2d438e19f82c68e931d2406a47058e0a03527edc0d508ce3f6c38150e1a1a60cf286fd0b903b941f60f9907ca1bb1bc437e504980de412211ec0930479432633b90c8a1b7018c07e81ab03ba055486cd08f0e7d435e3dc87730e01435614c82c6a15f025c085826f215d434e41087788dbf1b7c3dc50d184020b4a867c29904611a6e34d90cd8d6a207c41988308d3b19dc34e46e78dce1f0a824c2992091432e23b853ea19319fc34d50c790821f2641987c89043208c410470b8e160352862c133059d401e33b867f0d3b1a7423d84f9103e126c3dec8330f791d563aa90070569430e21d8648a18310ec07850bf8552192282cc06d0386416285ec82b0ea942ee02780868e9b206c3a650b98e7e1bc640d86f0a16b019c85a408182120202844c06501aa42240ad50b78eae1d9415b50b5807201e237dc82d0df5413e82782b6a16720f43634fc58cee40e441ec6b51f8a20f2858cfa70fcd42be02a80b8a13b024c03381ed213a08fc3a590ad905a1d5a843d0870e9942ae033909ca15306a40c3908381aa02943a4c70310561be2371c7970dbf0354371870c8dab1d243a886d50dbe1bb43ca9082a14f1c1c06a46db81aa1c0c38386d50db61bb43c89083a10601f2852c351214703541cf87072143206c3c8509f8ea21f5c3ca509d83da088a84dc5a321330d541d2509780f2000c0aa4765905a1d9284ac04d0101424e04e843501e1424684480d4a10b421406a508f90361c6a846c997211718bc4cc50898e36421e40d8706a10b1c247ff81548ed31b7c3b45083800e0e7a38bc82b0e2d41be032906ea103019401d80fd02ca41fe03c904d81aa4134376507d854a01bc17082308e5b201c3965065a0ca1d2283dc1b102a941e641587488e5320b4394478d90561e3283bc0d50e0e1b6c3c8839ca0eb20b438250738e76077a838c0db057d41be08f906d81aa1c1c36d871b02ad41ae092815e8e3b1c74403874ea0d3055403c90678e2e419641586eca0c704dc830c73d0e2320b43884ff3813a3fca82fc6df0ea14176420905b90661fea82cc2e302bd415e08582c2a0ab1d4406a86df0e15414e0f68220a0a30ad4827c0d50ec641364158702a09701bc152904983e608c2823c06f054a07cc1195045908a204632d86e58dca2042821c3b70b4d410633f86c51f521a623b6c05101051ba6374876ca07f07ec33a46e78dce209a81ec50303a614fa81dc6810bc61a62375c81d0dd620f481cc67f0d8d40de3f086e7206b1df419c50339fea00ca3bac77520631bac41e902ca05f07d402a8216a05b1a1c363502b8a7a40a63de88330fb9409e33b869ca04b143c35e47bf90461efa3e3c7c7107e1cc2392c6e70e49408e3dd9021907e1f1a80fc51d015a068280ec29f0495406e28c8623070a104a80cc53d08ef208441187de88db11b406f8476a02f006c017838ea02b07d41855013860e0c2c808c09b03ea0a84125500f899a131c098408780d6021a2a7c3630a9d403604e843d06c60f7a805c6cb0bfd40263a4900790561d8a802c0db01be14ca801c0710d220eb2800c7931fff201c38e4ffd80e210f47fdc3ad0b6f16b42db86749ff3038c07480329fef1ad43f5882310693fd60fb86749fe710fc1ef4ff18d5613627f7c51508313fb621084649fd714842a047d390561f4a7f4c12502993f9e28a841c9fcb189c35e4fe3887211d27f0c06b021e02127efc06b01093f763c68fdb90561eba7ecc29d0c95153e04e843d07ad15262a785490d793f5e21c847501b614ca7e7c09d06ba3f3a7eac4371fa701c41ad83ac9fa301ac21b83ac810701ac08880829f9f0fd421a83d69f9b12342478fc905993f2e35a8337106220cc3bb4fc9842a08340194fc78a3a1af27e2c83f105d3f0e30983cb0c0d3f0633b869b0ae63efe40f87e990661fa27dec25d1f771ad43af8813106d3ee63138fb78a2a1af27dac4fb079613a27d9c145059d3ec62e38f969f5f13dc2724fad8cee19fc2e885d50bae18ac34d8fab8d8a3ea640e8fa7907e20f27d2c12f03013e8e33b8fa18d061a72512c31106262bfa50bca25061e285a7cfc487091200ca7cdcf9b1f3b18545714f9b842229b27ccc61b0562197a7cbc1f9053e08e27cac2b10c36097234cc6770d313e4e22a845917b5) (ReplayFast.packedGroup 6 0x142c28a8181003602ea025c04b017547ae298848b09d947a6313841aa3cf037c06e8648a3cb193c2cd8640a3c7043c04551e1837a057a8efc1b705b605528eec48b0a1614ac27651db81f6010c1f580a6a16f093c0f590b6a3b30b0c0778470a3af154c35e51d582260b0a8e9c03b00f93dd68e98425085e3dd28e9cf8508463dda8e8c5bd0b8619d28e7c5690ce9473604b81a2a397146c35e436586ce0d9433a51c98f2e0e728e3c29b067e46fa8e2c361071d470e21b83aca2ef09cc8bb51c1868a1af2832c1e921fa419411051bf82260b1a8dec4250f3946ee03681c301e146e619f82bea36f00dc03c51b5806e0ef41f5807b2367437405251b1838a057a8d7c01b1fbd41ce38b9072a35b0a7416151ab81de11ba8d4c4db02e10d0e35e83430589469e28c86bca34b0c9c07851a38536071c88751a186a20e728b5c1c300da45aa8cfc1df014a1bec39e519d86c20e4a86fc037030e437a8cdc22300260e7a8ccc44723010bbe1778674a32f1c4409c5195a172077a387c70f026d464e1f580a4a3231aac180518f886e11ba8c6c6ab0bfd462e13a86bca31316642fe518780620e428c2cff5042d1c3e38b870ea3071e74839511b8f3a446a8c0c2a90c95418e83181dea2ff093405e517d8de201f28bdc4451fa545e61a8839ea2ef103405e51758efe1ad28b9c44501e142de14190b7047d45c63d78460a2df188c7e3516d8b160e4a83dc71720f5455e37e8713026d4546378807ea26b043420480bca24f0d6c1c951238eb608fa3aac093049e07ac3aa51218d6a44763bf833886c30d841af8674a22701e4833907aa2230aa41965107809a3f7a87dc7590e9a414a87ac2430eb243ce3a68220a153059483d509f8d5617f284ec69505e1426684f839e8e0f01bc383475585061d52828c08f20a11d260478748a0ab019c82a508780ce421a84ac0f721513fee0388ffaa10302548914ffd850a4472371c4290dc51b5603486d49f2b06ac8404a2586c63ff250bc101226920fe21290f290770a1c87a4839812a444241bc42b213120ce0d59156906301c48a8482d8356444a415c1ab21f5208e21191209037023c89348138516427203ec06300f901e6031807880f7018c03d45758cf215d22bbc6790aed08860338220814f023c053423f812608fa0b7c09102dd05c60488170874301a41d0439f80d20e7a051c08f01450f3e04a83ce873b01a41ce43a580d20e921d1c0690745089603382248453019c114422380ce088a113c067044d056e032815a82af01940ab415980ca05620aac06502a90f3604a83cc814b023c05240a9811e02a224ec67b0939128633d84a0893f19ec24f449b8cf6126a121c09304850f4604a83d0893319ec24c424181260902405ca25142d20261878f948af319e42bc45718cf215c22b9c6790ae5201e03690948e47208c39147eb90461faa3fac83310611ea641987a88ebb20cc3ae473390661cca36cc81b0db11f8e40d87f48e8b206c3a2471390361c4a3cec82b220d1b4e41586d28f0320ac3ce477f8f021dfa3b0c7810ec11ce63c087388fc31f8c3f047cf8fc61f3a3e1c7e30f851eb63f187ac8e6f1f8c39b47ff90261ffa3f9c8130fe51eae40987aa8f37204c3cd47ed90261fb2336c83f0cd91fe641f87f88fe320fc3f847738ee6202a3ecc7730fb11ee63b987b88f171dcc3c547d78fae20223fbc7d70fed1f5640387d48e83201c3a046d7905a1b5a3c2c82d0f091d0e41687428d6b20ec35a483590721ad2418c8310d6920be41786b4903320dc35a46e1906a1ad2336c8190cd9005637080148dbb1b7400a46d98db2005236bc6d700291b4e3698014a1bf03f403190dea0a7019c829507b823e019483d50cf80de433a80ec09b20390f5e04e83d68183025c06040bd812e02f27d8c06f1f6108c6037823087b302741ec43dd813a0f7211cc06f047108d60378234846701bc119423780de08da125c09b04950eb603883ac82bf01b40af408980d6022205dc097017502e604b80b8817f025c05f4fa581323e920c0c09903013e5e0378f96a2d70aa486047558eaa08fa8b4c6230d79437e86f8078a0d701b48355167881211c23afc8130ebd42d607f90b4a2cb1b3c7db4765850e040c19a82b48eaf1d943ab516381ba192a8b0c021005e0eb28afc53322bb122c27947718fae1dc28adc1b70ea11e963b987a48e4f20ac3935159811e03e412d80410145455e08c816102a9455604c81c1221d454e0f982168c9b0a8c326408580d6013c042470385ee0c0206ac0d50ca61c0c41587630571414612d80f920a11c2638480d48103012c03580809fc3013c7f05151822610dc078510f822610e407847498e92029a045c05101151c6e14e82c68e2b201c38a470780c60354031870710361c6c8878154a29f194c231514d87962a5a8a5c093211145263c686ec8dc7018c04a86e3223d451e394878ea28b0f8423850d9a1b2078a888c3552221421e84380d4a0a70a2c8295143822644fa8a0c78f0f3f20b43cf513f81360a5c07843db813a0f6a89ec06301aa1c0c41586ed00fa001482a479181aa1c0c383882b10361bb43c8807b000e0e7289dc0d50e061c1c415881b0dda1e441ce800700f90f7e04e83dea2732b7c31b8ae2a26f01bc14c80f0a26b0ef4230513381be44c607782c28ff71fec41988410d85)) (q (ReplayFast.packedGroup 6 0x389466f81651d1d4e66038806f272f157c2e8539581d2036423a53938de61e4c1db839d000e01ea8fcc1ad23f14e461429054a71f1b54111538d8ce607fa9c5c1e927130a4c111517d88c245f43d9405180a2021a3c3c7870f414e1e7fc83aca70b11141d653838b764b8a739ce73076e39d29c0c29f04d20b0a9bfc0df22c54df61ae83d6a6f70d3c1a883d7080233ca9bcc28901f2429a9bbd03f04614dd62708170a6e706c408f815aa6e301940dc870aa6df12341b58674a6db13ac2a7536b851608a29b4c1b702b547ae28783d323d50ace04a860103da415411188130ea60acc3b98640a6cf434c864536588820dac1ec536390321ffc3015361895e10729afc7ff0f994d760378233005203c29adc81f0fd215c23e3c7c703254d663408698a6af120c9aac6950ce901360268086a6a70dd49a8c55b0ae14d3e28b8554a69b122c2769271099d4d2e3078521269619ac33487fb0c054d2e290860f251a138a9a4c61709fe179c9a3c37524b54d1635d81a1033e014c05e53438b22163c02e9266a4df185c317855b24de180a9a0c14305a5138e27b852109c54cfe31380b704f54cf618b92c6a677015c06053398bf24cd299bccaf1dba0ecc76f53358d9a1ab2999c6770a064c4a998cf0b1aee094c790532f8266126a996c4550cb14cae04e80990a2213c286fc1a921bd4ca607180d708e94c9e0148230a64b4ab429f532385860d327d0c6771f414c863e18498a63f147420c531d8fea4c6e40f90c89b3f36bc6cf81871a454c6604b809b12df18944b753178d7609ea98ac0970132146c0a481a2a61f025c04c930ea627485c37053118ab615ca987c51703414336370882124653e868668fa0a61b11ec24d530b804e00640a653098d760682983c51f09c94c162d58674a607206437286589023204440c53018ffe181297fc27b01c2035c16352038852480a4b7c21104f9237e915860491bb2064372865c8dd31ba44b7861b11b91ba6307861511bd0b7e34182df204e1ba441452fd88ea106297dc52109c94be604e809922b94bde07080d7058548d691a86e0a4cb499424c469b8cee1a6a97ac29f03f208ca979d0f725e3419c0aa52ef85324b8a976c05701794bae55c8aa506e62a52974c1fd0ce94b9e33a81fd06154b9604982830e154b8e0f9823287a310a41aa83a522820f42369c06703d21b4a970c42d06aa168c1d252df8b460e8a96ec3d907be143c93d52db812a10ac3ce52d9852206ec85352d781f2040c61f420383d2080a96ac10b04ce02f2969c6850d894b4628a83ff0d794b3e21b8470a59b00bc94e8f9f02992efe2f485e5177d1fc630b87f0a59717942bc92c99f7e1a62963c30f06714b1624684cb06ce19d291ec48b247915de2ad8576924b01748ce490fa55203c404c830a91ff243c47f83751249243e1bb8371121d4b0e1f283e31a4d4b0633b8fa3061e433295fc30f05623f2a95ec65b25771b9441252b98f7e1ff28f7d1ef07394ade21183b719af335c1d152b5806e0f9405252b3876e0e8a958c4e107994abe86e80a2a55b1f8441a52ab8202108483652a981360a8407852a7854a08c2952c119023e345a836c06520d94496892823ca547094c950c1ed04794a7e02e8032a53b159494dc6930ce91d5e14182b50eae08f294cc0ef01be08cc00e8fdea52f194c15c5271887a49c294acd9b0976365a848c1ab21220562949c4ff0a7a1f743ef87bd1042128424d83b10cd21a62948c605251f0c5411d8304a51b1f3c42387cd0ffe18bc301928b8cce1b0a164c4d1071d09ce139810b01790b0616480dd05814a2619183048a4f149c31d86c2a50f147405b81a49fb3111c7ec52859f4e1b0a3f8c5590ae516a62d487f10fcd4a0e29f92818fc2211a93fc6cd0d7949f62899212a4f7122c27752798c5e1b1293bc6730b1d49d6150832ca4e70434239527186c60eb2937c571072b1fac3fe438d871a007c1ca526d90321b9432f526b821a02f2934c0570802499e1ae838ea4cb1f0c41a52638d961af2930c52109ee14fa92fc611244149760bc830aa4b71ef43f485710cd61262303c60f0c0d496624284b2a4af08441695255870a12ca929c695099d494634a82f2a49f20643ff8608a49b19cc2c8858f00ba0d7c1c7524b8a3e40e2924c3850b29491e28f84eea46f48dc24d46078c5e181a922c6cf0691490e18a8306a483144491e523f8ff21e9a91ec17909dd48ee2b18032a473148427352378f86209c81352358f7e126a919c67f204d48c622b83f18c320fc2917c147096548b62b185610065486e281921aa4571fe44175229890a13b2908c4f92421434e8698338a44f052416952258562097a911c1f50495487604a808f2439488604a80932429487e41087fca43b115c1f8521b8122023c188921983aa064a90bc821204d48562ad8608a4271b3c35e521188f613a2907c7ab0e69483603387952142417c853800b0445482e04a842d0f39482628e901f01e2025c0d052078a1e13ca902c0570175480e1aa83b919db0e7c66bd14900f9332e6768ccb052a335a900c065106e40040ad51ff807e019407b91fb106647f638b86f8a3f7063c05151f9850e0cd419051f7807a03fc1df807ca3eb0a1c19a870b0ee20c82676c289050e33b28f9c517034947c601e83b3073e47be8a4807a9aff362c2d18d7ea3db) (q (ReplayFast.packedGroup 6 0xedc1dc8c291bd237ac635c54b08e930a606588b306ae0ecc1db8c2898c303a406c8470985301bc0368061004a005c2688c291bce37246cd8ddd0aa60b2476093b51b6e3d441fa8dc101fa43f442591dd1bca00ec0f486ef278a0d546d3811f0dad30a6268806d004a005c295854b1b32376c76093b5071e15346df93c51b6a369407e93a9023e43f41acd06710590d5e1ab84d510d50d5e0358c6b019601ac25a84bd06ae13442a3854b0a9a34121abc06b12b64e5463493bf08460ed41ac8c292312214c1ab8952985301ac336c10518ad0d66036806b18a606ac62b435780d601bc62d806d18a630a403082d9260a31ba0f8c06b00de316c07380d905220a1463090e318b907be0f881ef0cd90b662d18293214e42841d2801106b20d5c84482dd05b21a64336881c9a0b31a46eb93bf276a1af22e9c6e70d31032e035853508b6174c0658c8ba72a31a2626c79321423ffc853800902ad21364268968819714d42e9845b01d20364038806b019611d467e4723876233ca065c72308b6174c06580e901b201ac23a82cb19511f7e2ad86110ae51c8e07480d900d6174c22d847519bd05ae44290272076432433e887f0bae17a49d040cb8ba6116c06585430fbe1c8c0b588608197174c07480d908ea032a4aec55f0b2121362f185e912b91696010801702473f1c0a640cb80d6116c685820110d64454679835100920ec46868123019633440a885a18bfe17f42af859482a3039c06c85ff0c4a0b0a065c06d00d631f40d5806f196a07a4615810301960482091c06b011e02444258c4d1916074c0cc884c82430a1403087050e164e4436b905f0b4a16840908123044219b40a8881d0d322212065c06f00d632d4142806d18fa03a4072806101960e6c21482231a0a1d2c36b811f126e322a2e9c45b10d601b42e9911520320ecc9e59395121638b29e6c09121294f2e4359115274b03a406c84751d35406607480d900e2406423a8ea2a52b0594889501981d20364038806d08ea242c71a48ad852244ba2e9c45b01d2036445685d30772392e23a8de88ba7116c07480d900e2392a2e7c5d30cde173a456c45b01d2036403888ad1c9711d46f048ad88b621ac1d993951bb6392c2ff85d710d60e1446588ad2192140480c4e4b90d6392a949c1ab1a2947c671081651d1145b61df83b31e9544ae7a3909187663cf2760c025002e45b2725c8cb252622ba6a8cec1007643f40f490909a933524725818d1aa135260c781851a91226638b815488b722641de845b10d601c403691f12256445492ace2902ca3a62895d1f11132116c0368dfb02ce059494a4dfb80e201b46fd81631b6542463778743040d25ae241851924a9259633f86c2926f13ac299489980e2116c0358c9710d601c422d806b09b201b463d8459274a05840e98c650292226223ec627016e107222dc44d08b6116443583b5076e0ebc4b890c9103e207441387bd1f4e1f844b2893709fe128424c853f0cd211f44b58161110525ae42d806f00da01ac0308c730d8e1b0c0d68291225525964b28459076a114c49493a5090621ac4b890c9104e1f8481e88990a3244141c285fe92cb21ac22c8971076a432441387e1103e1fa42298929075e0edc03593b919ee44546369091070a25949d281610a7e1abc2b8855b12d533a607380e505ae0cb467453c98a3644129e3c355079941be0d8906ea78b03940108fc70301424643584d8990b143435e485180c20b6c14888512121315661e8c571872061c62a4c3d987a30fc0c68c84987b063c0c28c3ca7873ce466e53c180e201ac66e83b519c54efe038806b18da0ed463253bd89fe14fa9ddc013000a33b29dcc07100da01ac64083b518f54ede71c81651d4d41d6038806b193e0ed464b4dd780e241d41db83bd1bad41d6038806b1bff31941d78c62918b01b40358dfe90d72314435415182a6054483a4f39876e0ef479c48c5918a22ca9dac025002e161c1c953b38d1e0bf499a53b1876e0ed468853af8d1a1ab29d6c6250d794e9e34682ff26694e9643c91f188b2220a462c8a708b2231273ad0fd0dda087c3ce48b78d1e0bec45b4e4386a247c2485c16510c121ae430886b121537fe48a8dff18be01b40358c7782c231da6ffc06d122a364e0358c92922b24540b281671b2524566d781631bed2416114871d02b522567e38894913f31f40b08c6890d703a4072853309a612f472186ab0d524e5417f886b0a1e227c35e486b80e201bc0128017071e37fc4358eaf1d463a6c73a93a70b3e241448a939911fd21ae038806d02ca4e944354dff80e201ac6ff489f81d2039c038806f0c92174c44f4dff9936343467e8cf3076221aa44fc623113d242e6ff890a9c8703a406c8475273537fe430806b01d203643558dff08ea342a6ffc2ff00e237fc0b28eb31d4a0ee44534dff80e201b47218e371bfe0ee44354f5182c605946db4ce980da01ac63f82db19d1242e9ca8f5091d30cdc3bf884890d7242c43581db11d14eae16d8e96a75305940b38d98a74f3a6c1df8eaea74b38d41dc8e40a747146c28e838ea7434e6443e539f81ce0364163539d84ca0afa750c07100da01ac7118cdd02ca3a2a44fc89f10c122e610882cc916f01bc03682f4913f009400b839300e201bc45988a7115e22dc45c889f06ea076c7508e710b463a629cdc06d00d6) (ReplayFast.packedGroup 6 0x322c68284090802371c6178dcd1bc602541aa81209a0b01bc0308d2d1a3a34841fa8d2b1a3202540b28cc4991710bc1f085150cda06e43558c5319160fd407a8037037201bc03085ff0bfa162c2cc8d0510c205946d5857b1b5134160308dad1b9636f40b28837229243f2645cc8b1b99314e0a88d9a8cdb14540368ce91b3108760f880cb115e10bc627806f00da19b41dc8c530d564e546cc8dc7185e06e46828d2d081e10042088de306aa366c6e6809502430a1407f83b900c233148538075214204841d2800f043a4222682d3950d560f846458dcd02a234146cdd1c1273d34162558ff0991703d401b806f1b8e018400b8023050a15ec3a48dbf049a162c10b4c5381d20364725466d80d6322a0f8c0cb115e10bc627806b076e0ed46368d05070a07c429a8ff083e301ac6a8858b18b207c40368c5303720f840308d9b0cda1b7e36f84649b3711746834d51811e025461c840118cd341e035806f18b607a40f8806d18a606e482a80e901ce01ac2cc86310c9631ba682c8af076e313c1da806b231a31b2457c8af1a0925160f48220915f032c28f80250042005c257838f0b4a053435c923d189e12bc00b82cb004a0e4c49780cb0a3e0e3c03885a50d5233c42c885d706de01b44578949129e24b433f8699103e20943de87f3093a11e433584cf0d22251431885a68dcf1b9c8644cf180e201b4339866f099d22be6278025002e12bc1c785a50d52232c257867f0d3a22ba2e9c871110a220c43a84f9094219fc2f585d299c31af435484d8989f338462780e901b211d4674c35723ad3386038806b19c212bc62f8dd1076e374a670c06b019601bc036806119d210bc6708cdf1c4a3b8c1dc81b91ea63b04761939b1d1e00ec07e80790dda1e3438b8159105a00240088e750749338667483b719c24f02674c0711e8e01ac0388cdd1d4235447454c4f80e21ae42558cf119d2313c6e84cf180d612ac35c8c4f18bd33a6012801709560e3c20283b707723d4c670cec10599334e07380e50d9e0cb2662c0ff050a33063ce906d0dda000c03c4cb785b24102655c1ed20a9329e14590aa86af03a406c83568dd71bac8644c4f804a005c7664c498a2a0e3a2bdc28503d2096c3a480a707361bf43a6822286af101c23840cb9b360d5c038806b004a005c065857b0a9615442a98ce119fe32746248d1107623cac67a4c4980d61aac6248cd302a21af2624c06d00d631fc0d5810301d20364238806b0b4a33d435e83e100d601bc65b828500e233fc073806100463774313840d1a0e092c6278429198a010c12987488b4b12bc653457b8196366c1ab806f00da01ac0308025002e37042bd8d0b19c232dc63f83af084633d4257838f125e0b2c2d28cab0d9e07a46748c9d035604149cf8cd3050a08843a7874d1ffe429c004815a8af70d5c6cd80cb1b8238dc2a3854d0af60ebc0358025002e33046248f2b19b53306037806b004a005c7958cb0994f24bc2d24c4999821af406c806b002e24bc67b86ab0bfe188c3128589017a329c0208c48998301b403586bd125e33dc63c8c9503560414355842300d601847528cc101260a2c3ce86f90bfe03a406c806b004a005c31186250b1202f41ec8ca7189233c412b83e5014d3a960738023049618942ff492f895e3d422bdcdc1019601ac1ab8d9b19be38dc2bd8d0c923b05e4183457b8d5615342a386bd097a12d42bd48ff91fe24741b9892e9c6f01ac0128017076a0ec46798d0b095e0e3c7a8854d0b4937060658d9b06ae01c40358025002e33f467f854d1b820eec7958cee9b8301ac065807119fe12d4065806b00e234046cd8dc119fd372627c930c9b8301ac0388cdd0d5615342a384bd0d7a15ee33a857b0bfd032e6cd8357019637042688dc89bbb03a406c83f908e137261d983bd06de03a406c807100da37242a585510aa638dc752816510e21af41ba84710c4621f26e4c07100da008400b912b1c6a053475182cb030603f40b281ab1bba3b2a6a8c025002e0e4c2b580fd00e201bc1db83c11e963b7c7608d509b83366c06583571b9215342a58071004a005c6e08f2b1e723cf26e0c3571b36032c6e4854b0a9a3d242a38dc109a203f4038806d0042005c0a682cb03061af47a88ec7076e38a47ac8ec49d8f03f40368e2d1d8e3d660d58ddc9ea3009400b83930c460e3a7a4c071004a005c7958de49e7f3a3c1db8e8a9bcb3a641db8e9a9b9301c401280171bca372474e8f2b895e3b361c98de7071d37262a98dc89bcf188c2d24de59b8201c40368021002e03f46f28f651e9238dc25781ab029a0b2c0c18ddd1d9937966e083b7077237942a8855309a2379a767cf59238e3caa6f3c0e901b2379c7b88f3f0d561af4756c4711bd7188c2ff4de7804a005c1c99169071d379607e806d0042005c7b58e3f1f1a12bc0d58ec1029a3b3c0c18ddda32a43f26e0c07100da009401080171b8212bc1c9838f029a188c7e385530a9a37240b28e37076e38fa6e4cead076e3a926e0c07100da37041db92549b83370471681651d3537062a58e2f02ca3a726d3c1030241256e34c928510392486038806b12b633746d38d0101d2036423a895719fa115449086231b6f0b2c2d04da78bd6255a6d2c2db1ebd366e06588b286af0d5c682c07100d631940368d97121636ca614c7bd09410d5e07480d906ae)))) (q (q (ReplayFast.packedGroup 6 0xa1442c45f5885e147c07480e700d61e5c1d285990b4617d43258d1291ff008400b85510a26145c0a688fc809301d40f8806b0d7a154c09080490e4701b40358c79058b0ebc63e4121876a1c8a024c0cb0a3e33c403a81f10d7a154c47e84d105961654354806b02420ebc47f8c2b0091048603585a119ed0126065851f19e201d40f888370d7a154c47e8021002e13441658595029a1b3c354842f035e03a407380d900d63f9c090841308fa0664162927b125a33cc9bd8ca919a207a40248da6925b0ebc2ff8cf691fb01ac6eb8c6890a31adc35d88510aa9216e86492bb0cb121661458cbc8beb03a406c86b70d76155423886230be911fe036806b18f20ebc1d88c7d08fe320241bc1f100ea01c4037806b196632bc65883af076232d465c847f8aa2154c355885883e301c403781f108fe0ef41df88371dbe371477b8ef90d564e5442d855310b3214435e4837906e216447e890b8aa6154435e48fda72a216641b847f077e0ef40f8807500e23d1c6f08f7d05962162457c2db1055220e0b2885da32a01e242dc021002e12b40a6851709b1216635585a090ab1a442674837906e11fc01e83bd03e201d406580e901ce0364038806d00c2008c8958e231bba06e42388f451d160f84313840d085603f41258d711e120a2c3a4825305863c7241bc47f077e07c4038806d106e38e44858ea6906f11fc1de81f101961aac0a8883710a303a406c8eac906f1aec35b851f00e201b40308e351e5e3a8c2aa81b902ca212c43c852319891d1612d80a68b4b183442e88552192207c82d922110b111fe038807503e201b4714890b1d3108762f5888283e301d403683b308fe47c42d283b7076601d40f8821d1bb507c62d2855303e214541dc83b300ea1d1435e83b300ea0ee423f81651d3e1aac6f581f08e8b01b471886ab1bd61af22e9c2852129169623f83b7076601d403693a502ca4e54716447f83e20ee41db83b3019601d407480d900e216942e9912b08ea10bc23f45d3819601d41d983b7077207c42d2842f01d2036423f84751bb601d41d983b7077203a406c80cb085e07c42d2847f08ea3db428f85d3213d11fe0dc853509aa134444288712192207c3de849d08fe11ec392c1570e0714a43ec87208ba733c4038806f00da1a4426785d1094e1aac2e986e71109169628f80e901b201b47108e2d1b2a38c4355888508ea43242a9881f0f7a169426885d390e233c4348849d08f219d22d2c5f509a2379a0f8c3b7076601d40f880e901b211c46ed41f18196147c0f883b9076e0ecc217807500e201bc0368c611e7a38b461b8eef0d5606e410e84d9094e133c34a8e9b08bb018407e8165109622144288cb6843b0edc1d9807500da38b479e8021002e14d4268814d03060b2c74d81651d8d07c61dc83b7076601d407480d908e23db203ac0e901b2009400b88af00ea0e3c25781f108ba0edc1dc821d1bd111760358025002e0e3c25780e901b24efc634821d859211ba0f8c025002e01d41c784af072205a62c582d280eb313c0f884af0042005c1658025072624bc065851f19e2164435591150bae0534457836f0b4a048403a821d03ae174c0b4870283af01b403581af037231c20b4c16903e212bc6278021002e0b2c0128393125e032c28f8cf10b22175c35591150b4a048403a86cf029a147467488af00e201bc03687250d221754180862b05ee0c54820806b12e223f422e81d719351c9639280e901ce01ac32588370b461d1241bcd0f020a3282392c06f00d632d40828c8e8e071b3c21780610e06429c850908f0e9a1c942fe474592d2401c498472580de01b40358599074a0c04008801305ae056c1148c728e071b3c2eb807100de1c0c18a8cd30d2a19d42fe84790baa18ac7d6897111fa24ec157849d0f821f14372877f0cb61ac419b4703a73e03a4073806f00da01ac665864b0d221c0a0b4c0cb115e10bc0f8892f095e008400b8c4f029a0b2c01283930a3e33c42c886ab222a175c2d286cf273e048403a821d0a6a0dbc07480e700e201b40358061129224b44a790c9103e209441387bd0f361c9424e83c502d211e422e81b9099e14a434886950faa192c6698ccb0e11087628e851f24790486049809510ba216c864881f20b6181c42c4075915e0edc62781f1004212bc00b82cb004a0e4c49780cb0a3e33c42c886ab222a1694367939f029a14746748535030615ac217836f00de01b4030812101fa06bc10e807502ca384470e8e09050a07a48538745040d08760d785d303be136c39d87d30a51048606588af07c207c42578021002e313c0a68183059600941c9892f0a3e33c42c886ab222a14d428e8ce90b4a1b3c9cf821d076e10bc038806f00da37f46198e731aaa3a040dc840102420d54754421d876e10bc038806f00da0184047803701ea029437c86ff0e8208746fe8e731d0239ac336c1b90af50876037806d00c206bc0ef879d02ca38441428e1c83e3032c45781f1043a14543368c2f106e0ee46748de8906f06e421780e901ce01bc035806118d2316c6a88c6d07ea10242cf8c671872315c41b80f72142429c149864918dd30be06588af189e07c410e842f06de01ac2eb86ab185e31a46a883c508121e6c61c8c57104a03dc86489711a0e13447608c58985f313c35580cb115e07c410e866d03721454217806f18a6) (ReplayFast.packedGroup 6 0x1194158820490b323f4024816700e201bc03688591dee38d4797835986b242d242cc8fd0092059c07e803908b62172226c1cb11fa03f4024803900e201b442c845b089a388c0d58882889b216422d88fd07820ef422681cb0092059c07e8039125e04640d5906288b714d422d492f80e201b401280171c5238e435593a318a521660e5885111fa0124038806f00da3d1c77b8e3502324e7c197833f1b4a436a226c1cb11fa01240b3885e86b304641ac41cb90a223f4024816701fa0364038806f00da005c0c1818f030a072c77b8e351b02397c0d580b9049a113485782671d963c4487e81e905164492226c06d00e238d40378ef71e5e253c85a912f0dda3d7c85e830325423c420e5c049031e060c47e816701fa01c406c806f00da018400b83bd078224bc2268e231c1e34f47148e39017602e420786ab080209346298e331c36253c04a8421216a1bb437a879d0ed2072c15a444d8042060c072804911fa0ef41e0892f0302063c0b3807101b201bc00b81190356113476f8d5f1dda3be435589490176314c2008ed91dea0254210895110b20c0c75c8eeb050e3e524a8c07100de3bd404a89490d56314c76c8ed505064aaa226c049023203940c1802111fa0ef41e0892f0302063c0b38071089a35c46bd8d830d5625246298d6b06b242d24a4c025002e143c429c4ab071d113e2878418889b0394010818111fa012409980d9002e02ec05c8627089a42bc16a850f1b351136226894f01b2005c05d80b90c4e039401081810a1e06ac1de816701fa01c420084eb1e4e3d9435e882b0a76109489782d712923d5c6698852889b253c06c8017017602e431380e50042060428781ab02ce03f403886bd12a22524212844d0842113c7bb854d12ad254604980951e1e0c0c8978f5c929f01c4142829105163c941818f04929306ac0b380fd0072018483f493b8dda01e2497c1850306059c07e807101b201bc0368061002e35247288e571be2396c05d81ab081e10042088e5d1b3602542108e55216a0a14826492d8df6028a428c0e901b2214423a4921a1ba42d2428c8510b4b15442d2485191fa01240b3813323e6217c0728183004201c402488fd124235240c0850b031e35c48eb83571af60efc6c1854b0d562142490c18301b2005c05d85150b4923f6038806b009201b463d8119192e05840d58157211e1cfc47e892119fa154449780f7125924be2a8853500d601c40368c7b035605840ef818f125b169462549218a6a01ac038806d18f606ac08c816102ae423c39f87210fb2039406c8021002e04140ef8183031e06146258c89017602e40c091ed0c4e136c35e854d19fe109429448fd80d601c40368c7b0092325c0d5811902c2055c847873f272a33f4082845b03be060c0c788fd1895116e29d845a91fb0414035807100da31ec0d5811902c2055c38f87691ffe01bc65980d900c2005c05c824d1242330c47e826708b2113c6678853050a1c22490c06b00e201b463d81ab023205840ab8719215a01bc659828b254123f606c801701720934037807100d632cc1338ccf050a040c15b4857831e215a42cc0d9002e09ac05c485781ee0292325c025002e144c62442d9831e467a03ac6730965012607480d9009211d403a41f18b3e0a14081920d074a0034009939083af1364065c519090612ca03ac1f100ea01c403580cb19ba336c1d78cde819701d40f8885911fa0124065851f00e201bc036806b00c21aac26c81d7094e24a426786910c960b646818cef196633f42198293020a14ec4298953124218c44a883730dbd0b6603a81f111fa216435580cb0a3e01c4036804909b2129c26786910c9624a40eb85d700de01ac217872305b20ebc29d8cb119f2168c4a942d980de01ac0308cb51856343c2d1895310fe25a442b81d905b1192e07480e70c9524a6038806b11ff325464d83af192d2166038806b106e33bc67e83bb1a0120de0908cf7075e3432024c1f100ea032c038806b009220dc64b806b192a01ac42c83b1193e1aac2a988ff11d71af428f885090b30ebc0358c9a909b023c14280f90e1920de02481f11b25012641b81f100ea032c038806b035e012466e8cdb085e0ebc1a88cdf0aa2213442c85a5188d216638080e901b201ac030808f01ee010c3868291051611c466c8cbf07c202940c38303190d2136035807119ba10bc07480e70f2e0e942cc85a30c963392024c83703e201d4065807100d623fc0248cef18ca2164680807100d633bc4968c4b008603dc0d7851f11d6154c42648eb80d601c46258cef0aaa33f435b86cf07d60b2c20e939f125223ac13f8ccf05622342496c6ab0a3e16942aa86b71b6d16962a985a490b301c403583bb19fa154c42c8c4b0b4b169435e485980d601c41dd8cfd0aa606bc07b8043109b1af407480e701b201c40358061004611c41f0862707f2092c67d8cc308560a2c3a482530586333a2d2c0e901b2103423840498196147c03a81f111fe012403585a518c60ec463684d510a1169641b80750196147c16585a50bae167c26a8cf10b2621342fac07100de1a442e845a58196147c03a81f111fe012403584d50b4a214467b45a580ea07c4065883709aa147c47f80490d6e155421781af01ce0364011835118c2189c311840d0b4a092c18285f5237201ac03088590e1a4b5c07b8c4490b3)) (q (ReplayFast.packedGroup 6 0x3ca47b581510a8e252209ec8c5023a01141d983b7077200540ce8f6d0d5601240b1803902d6209c3f089510279067607480d908ea01240228163109604741dc83b3002a046446280e700de14d42a9854b0aa206740d580fd03de3bc41ac888312ad07be29a8049008a058c08e83b907660464217885909a21c8426a88710fb22214294857b2191067603780611d3a39c474f81b9085e25a46628e7c808b005402488c5023a01ac0228161043a07bc1cd85530a9615440ce439b802a012402281611251067664e8c95076223ac0ce421d80d61aac0ce83b1192907be09980e901b207bc26c8483096614642378928808b0054462811d0092011410e81ef09b1087609980e501b201ac0108017090612cc28d85190a1a217c0c080bb187907be03586ab272a20da022c04509aa2212022c015043a012408c811d09a221c4864881f0f7a01141d78423073214d403588750a5633d40dc8724808b087486488250f36207402484d110e219dc4258119023a01bc0358061078a0d440238371092e0dd4436887d0c4619fc022890b196901167d381ef0dba3ffc42c91df0d8d0056024844d118a011435585d7002a0dbc1e2879b104a4324465439989f211ec24c413d823221e426c8543092a15144978858808b0054462811d0092011409e816300d60e6c1cc835719350e6e07480d900d60e6c23a8c9a8733058c1cc84ab0d790e660358025002e0e4c1c78f5108ba0e642af85f488bb1aa426c839b8aa6326a1ccc06f00d606741cc859f191d0e664988135112906760358c9e827b04f426988c5027a1a8c022801506de01c4036887109aa21e443584ff0a3e133c23c84990f7a1f742a2413d9096011400a836f0092046408e8025002e221433b819d07260e3c26c813d204e209440e879b08ba4e6443f83990736178c1e2803909be06e40db86ea89bf14d4037806102ae1c6439087d90dae3abc1fa854b1cee3acc75581ef09be14a222ec885033a13647a88045002a1a4443f85e312163aba0cec045002a12ac268887902d6209c3f085430a8a147c28184f710be48f443a4045802a0dbc0248119026605840d580450a6a067426c888502d6125441281570f361c64388845d12d621f42f483c5007204ea22ec045009205840ce816b104e1f84412879b110a19dc29a84d9094a06ac00a836f023a03a406c807100de01b4237886d0a0214f428f842f19e2133c2fa869510fe178c1e2845d1dfd0676022853500920584462807100da009400b86a30d5221ac28f84d3099e0e3c7a8848b278a1af4429895103390116024816110f21354024816110f206ac1b78119023a009400b888509a20e4c43881570e421f6409e8045204e10bc294857b903e13e423d894e827b19f4340939910fd01160248161110a212c0d5801506de046408e807100de409c412881d0f363e9c36386c30c5610c414a85cf20da21fc07e859b07890056024801502c2218200ac11d076e012408c88c5026601ac2bd801520ea30fc35584d9092a01144b585fe808b01ac0378c8f01b2009400b8391017a02ec2b5858b049a060c646804503d208143a38715027900562bd811d118a0054024466d8b0e17fa00ac025002e0b2403583b7187e10040378c8f20ea1aac22585ff203600522bdc11d076e112c02488c500d600fc07d866d0956235c46884d720ea32641f2857b203617fa2bdc06b00de323c0308025002e0e4443685870b1632342bd8d9b1921234625583b7004a005c83a86ab188e0e442c388d0988f112c80d8c4691af012408e88c50cda12ac62488d7070a1af43548c47876e17fc83a48d79892311c024811d118a19b425583b709a6234600b80250722027c03590750b16314c646827f1922096c46b845311a13126074802507fe0f62623c049023a2314268866c8af707a414287450af61bf40a990f28cdb03ec01f809f076e01bc0358061004a005c1c78f5107c2311c1fe8ce118921aac7608c8f191a4b442a68c53193a19b46484c49876e41d2623cf51004a005c1c7844b1fde136435590748da71be41aa86d2802b108c08c80e901ce01ac0308c9920ea02541aa8ec1191a01140f480150f2e4b841d290f9194130de9568544986713ac0c04c2f8356040c8364c2b847a1d6c9724971867e0cb24b4c0e901ce036435591bf02a211d42a891c092af06ac08c8957211e1cfc0ef81e3031e0cbc8df8d68910714d40d580fd01ce036400b888312ae423c7ff873f0de6077c0f190fd03060cbc05c82c723163af24abc85923be3b3a4a9c08f012a35824a8c049023220b407e80391ffe1bcc03c494f8f7a12624a4c54d0d7924be28191970e310676099806b187a067442f48c5809204cc462886091fb0c54375421b807e023c08c81ab10ae03dc37e86f9211e1b643ce821b02a9220e07480d922cd214e0128017081e214a42ec3f508e121660dc815690a3096c051444d82c6218216fc2b1061e0cf20f2c1e5077a0efc7be41e59ec60f047b341cb836e22b208ec04911fa04740998dfb10c1047602488fd007201c4037806d01fa059c42881cb089a216406780d1035606b47118e0f1c6a386c1de83c108b642d47148e390dda1bbc37986f70d5641e438887430e821ee40f2885d092a04e4007811d04420b7c442485d80da01c40378e0f004a005c760838f0726381c1f0856b03d2) (q (ReplayFast.packedGroup 6 0x20d43708c590f5a1fac1f982570dad386e3088e1a9c47157431b86029c431fac36b4e1d86460c1a5eecbdd0c3e18745884bdd965a18845ee4e1b8c2a184c5874e1988f2126a708cfbb04c1383e02a80ba947b28f42848bcc9c1b07548904e09862e0ce2703c7c3094137ee1b585689bf3124c0bf84ee9be7027c13f4df18c3a01126f7c371094137ae34885ca9bcf0d8c21e83d8909344744244de183020c2a6eec32b0609375e2ad86111ba73fdc2b94dd18ab618449b14dcd86d204bc7fc83de9b83036c6e04dcb886a11d2345c68b0ba9277e0ea81d113bd05060a080329b8f0f7c21a841c98fb31f450f4dc581da0cb24bfc1d512fd37060c080df005e0f7a6dfc1d1196d36f62f285e7178536de28c8387245d32de18b8cb69b5716842cb4d518c2e35426d4c60f249d35ee0b681a0804b00946bd4da7862a1b1a6d2c48d0065366687090269b27184490a4d818d0e0c5c3624d7b81d20f7a6b8c7c30fdd221644286630cca18249af84e8910b20bc9279021110935ae0fe81f50b2135a62ef93589abf18c42ef90409aab06f409581809aa3179498e4d41a572126a69ed36f07bd34ee82d8d07901e1962600c6850c621b0a5fecc010c622ff25ffc62f0c6e2ffa682c68d26dd33fe0198cfb891e19d267cc47b242233d6811849899d318dc8204ce5891e05749294ce18c222dfa3edd0210fb511de23b90c88c17157431b860a99b318bc2f2845c99a707d42ca4ccb8c5e4102661c6070c5e32fe3ff88450d8932de8698fa2996318c49694ca983aa30da650c6170d6932762ad8c8a99330e542b94c8f8c0e183c9154c8d86ea4b2a645c67f1f81322614b82c6990f207c34c4c7d83a626e2638d21f0c0d319e33c8c58977b179c5de419183aa0642630c107209d3166308855b249d315e080917c98a7110496e421d8bb20872022c5db008905460818150989f04049c94c4b811e4de2624c107252d311e03392d8987f040495b4c3d83724802619c43123c91b8e08086e28daf184436b466d889619b23a2c0410e892136033884c82430ee40904bdf8c5e4d2a5dfc1b526e92ef6308935292d3183c94642038076080a4adc43125bd255e2ed8bbe92a303ec8c9494f82264b3a4a4c03f23f524de27b92389263186490e492f81f646d2494c28d047920fe082883e9077040c41d4839885220e2490c4f71fd5220e288888289bf143426f445b8842116a1cdc1c1073524460e08c3290af00fc42b447d8a3a11f22bbc6110aed1fc62ec87f0920f0c5c81648eb838e444246bc5112479234609591e0919704348bb483380ca20ca40dc0f51035081e2d78206916721fc45980bc918b0f6c1ec848506ba12ca459c01d003e092c07783d8912b168c39148858cd613a2441c17909e121fe06e80df049600c41ec487d85560d2a26fc17909bd21e60f9823090eb135c4888377120d097e7dd825e90e30a6411b47918f22000400691ee90db07cc11a486b8f3a217e006839c90a7487c8134225a7760892428c1651159212e07f8722906f419c03d4747849e1d92392c4410c991c8e9dd938e8e23111c0e385328dbb07b49b546d786ee15da369c6d30dae186430b8bdc8daf1b4c60d861d17c51b4e30786130c222f7a351cb1d0c3630022d4c5e70b5119b61db81e48c9718c43178bbc8c8b1a4c2af85ca8c872a8c2ef8a9c8beb0c2c13290128ba72a6c2d4c5eb15b516961bb837515250f1601b83c48af707a4148822080970424025454383ea085a26fc48509dd125e33a836108ff159c019445d8cfe256a22dc35307c60f32226c5b32709102e0fc901c878b03d49578078873710fc49b4359825641621abc1c306590b6632180ef0c8908762ac87f10c6216a2103c66f0ce640fc14c823283df43a40b8419d83d2088410381698e861d2a09ec057017104761a8842323b61bf4850839c80c3043c04440498c3a15c2022c6810ab24d6c34c40178b464e2200ac06d00d6005408e813d002e31c407480d908ea0edc0368dfc802f04f40368015118a0474024806f02d200e41d983b70772059c00b83e1033a01149ca8e111c8235043558c5310ae248470e404587c201b403780610d761ae428793c5008a10141fb8e0d1c6234ec6f78e2b12d2023c21485d31c31011628c83e100de01b40228e111c8235046f983fd1d82023c42b811b1c761b4c704419d802e0674429840b0089067607480d908ea0f840b380fd076e01b407480e500de01840228e11082210046cd8e3b1c3a02542148355050a42d437687810f3a0f340d784db0a6638fa00bc16701fa0ee41db803900da03a406c806f004a005c23780451c2239041c783910d5612ac2b5858b18a6382470e81e921fa1bbc37d874302a208148bf8d4082d714740d2416980d60054036813d272a31f422d88b282a3063c428413d802a0474024813d02a20ecc01c85510a96154c29a806d01d2036435e85a506ae37e47178d3b01fa059c0d7914505b1054609e8015118a0474485835708fd04f6036806b002a231408e8045027a31f49dc86ab0cda012408e8015008a04f4036806b18fa4ee432581330d7a05a4805413d823a0054036804902660edc6fe93a910c10116036872307660edc7164015823a01c400a8045076606746f2813d118a047402283b3076e0ee400a819d1eda1aac0378eef0092058c0d5835903de) (ReplayFast.packedGroup 6 0x45ca710c49f1ae24d4270dce210dc133e609984a099e30f2c1bb839919f21f040b687ff1ca20c2a5eec361072122ce70d8bdc8fb71f6c9de46e78cf2375a353c377073202ce6b88578815b0bfc6784025804a05e480982cd015a45bc78280230dce1a9c18383410da102b601280ad02f2404c166830b060e144443f80b30da21af4871851109e222cc0d0515f971a115c5b24e5d8c2a39727d5cfab204d21fe2888179064e0d0435e934501be21fc8af8882a3131f0c4139232a2ff19ec27f931ca2fb03b42375169891a3f22719c67b1c652376158830f11b94256647906194ca0c3c5434f77861e41827b5c48d0ce93af621a83da9b9b18bc7b24025804a02b426c4d6b9d7a418a373c623212a05d48b38ef10dce163c2c883811f91210e29084ff0cfe485c3e588431d82418a678d013059922de33b8e5e8d3f416c7d38fe6804b009434f86cd05fe0b3416790130b12066c35e48118562204234fc02522ce22dc28e916f0c461a9c34f82cd059e15fc106858b2026066433a8dcd083522de0568025016605cc0ba91671de245a445b86ab0599334e17d82ce8167404c66982cd05f63dda012d3a719e214740598623204600941c086231ad60c1418581bf02ea22dc1668e3b05f6008c7b548b7841a22dc7e45177a0421392678d3a719e141860ed932499e3459c056906102e605d47788cf122d245dc01188b7916e3daa8bbc38f1f92164a8b4c48d22d13dae77880331ed6039c1968304a2d31a346788674a2cf05148adc21505a544be1b88453205740ac1cc5061a0c23c14809801d00620e3c2c9512b8c5e3602012c0b30a3a188c01286e70b1d4476205911185c20c127bbcbf301b64d125f9c30b24ea0c1a5e4cbc917e63ddc5f4480d901e203482d8fa70d861b243339290a20b203c406905b1f4e181c9478f58a1e71adc1a650e39ebe06849a280df061622cc8af50e18c5e1a1c36150db887e0f62669c30b060e0a846694f638c5e0ac47b24d699ec64aec6b450d382da067a866c1f52015396e2af8592978f396c5e343ed88f60f2c1b8845309320fb43d587c0a1970ac419e4faf88f63eba85ac3cb19f1334e669824b21570074018838e978f42ac28084f7178d42ae5e484fb17d1425683090130b2141d62af929aa0c711ec97d46e78ac6158482646a38d46183c30a8b1e81671474311801f01660e246e3449d8dce1272678c17502e605e404c85630ac23fe4678904ca0c3158c7825023812e027406b80e325f933e627c8cf89ad735ac7b5501d8bd62662124c02303fe09240784f6ba0c64132778c09900523c120a3c29105b6058c07f915a804b0364074802508ea104a056c0ad07160e0c1c2851b02920b4c1069022828319dc98940ad8a3602b42429104815b146c83080ad02924072056c51b0c4645bc7788f6b2036106c0a380ad08ea1a9407481410b1d33c62998cf0a0c3052483044e38796138a831c0e704954186831851b203b12cc80e848709120b4c7e4821501b2418282bc29720ad418e0a481d6a0c302f40d243098132026c184504d806640d60ba8f04a04740740d2819f25da05d406c8032a03b02648e650198ac607fa0a0c6230a3615840a080971b8f371c20d500b852e092a09cc13920c2077a7f8c35d07b13fbe31789649fd70f2c5ef4be397c6184c30a860f16253f9e2ae863725224b4a7e1cfc30c26185458a4fc3966a18845f24fad8cd20c543028faf1caf08ec72b48e991d21b120a0c51b0ce6158c2b0814109653dde31783cb1f863d64301823b062a19ac184816d1f693dae25986a524ed323e1e584fb191e2064417823b0ffe3e9c18283151eb13d9e317881f103a416c7d3860709ba25927b2d2bd21913d8e31885df0cb13d7e0e383069ebb360418b88e89e13093c32d4ef18a36188c1c28f090d7a1a942c744e389ee20bc81088190ffe148449b84e302da19ac3348609216608ec7784f098ce63c227acc62f0c06199c3624f5189fe13dc5f64be39ea22f8c3108b329eaf0d741ee4f518c32186c5884c1b9836186c30b8b2c9837306c30f8b329e1314641c284b30c4600942b1836b1e0a0f7c09380ed086a3c240c04f4980a602e20c8c50303212f4628084f717a13d165a7831716f93cae34985670ce93c960298f1d821602e2776c52103b63bb2788c40b06093bde33986711ded38ce1878e329e1f0e1c20e4f098a3202746db803306ba10740cc84b29e0b0c2c1838ef98542092a5b0c4f70a022d8277bc22d0ba93bc618a83089ddb432c8134eeb86de12ca76cc05b07213b5605092189d9f19dc8664ecd848e09f2765c6910ce93b1e39b9034996f0ca418247758eea0ce229cc3171f4632dc40e853920612f665ec85010a0628ba5eccbd90a122912762c50d090a017402c84b29d8714843e58843126e3b0681c8ebd82da490a711c6371c4641749694eb98d1e19d2669ccd304953ab630892c926a13aa630f87f49d4b0dd49a88ea1a6421fba74ec5171bc1086e033821a99a7158c6694e7586ee38aa739c05d072539c623d8e2a9cd70ddc92d4e5f8cfe0c3c9894e5d861e20d272dc4f90a0a13fc5e74e5782da0c2272ac68d0ce9394611d8d929c0f381c3f74e4b8a0a206271fd21f0c0538ee2cb8591071248ea71bc8e91b0138ce0ed8c369c5f1a4c17a4e2b8cf64992429c8531b2538961bb86130cf6))))) (q (q (q (ReplayFast.packedGroup 6 0x2bbe246929c929b02b4548476182f20c1c80982cd05ca475a31ec61f0c222cd212ecb2f015a2cfc12e8b2916022bbc2908317120e2d8c420816d0f7a098680990d305a509760568b2f167e097459c8b59169e0c3c7d68b5a84bb2b9459f84ff0cf2060c5b58307060a05b411d868716f60c3c18b87f50d6a206462c90b316922d8c42087610fda02542928523040225346c0826104ba15dc36b863d16e92dee2ad8b7d0a422ccc5c84b7581f2010c8414b6b967e13fc33c831516920804809816d16c62df418788190fda15dc1ba8bb096c713fc2909063218e40b25a4c4ff05a604cc3438b49061e24f485981db0a4227725a4cb7d1b92148481887ba967f05e45f98f5f11ad29d619182f90d2a29d2599c62f21c241743024b2f815a2b02596c51f08f24902595c5e516312c363c086f893630ddc58689b109412c8e8e6830b0ce6102c2e64b198c3e19e458c87f5105e375c40787f90cb62c7612791e49633326440787e920b64c4412a91e496270a0c6154b0d8cf2386a4ecc61f0c222c724e6c6991f7e4c424d2c699103e1fa43de93111362126a4cfc301059d24f61879175258d248618082cc89c735c42bb43c985f62d82156c317066d097e18b862f1c6d02b6056825f039b009456640ad815a097c56740ad9242138c308867904be009426980ad039a2c8c586909515a107365e386110cf2418441788190dc23e9c81087f90fda1efc0e682fb059a0b3c10081330aee267c9868bc8839b41840e68ad10c2219e46478aa8839b2f1c308867916ea24fc49e8bcf169227344ec8be9061e389434390b3079226947e58103039a0ab4581c7090faa14a253acf1105e12486271825f004a134c056906112422c8c5958b1909f211ec5898b0292432b4456184d30a3a248417d82cd04022cb427c8ab69243248427c862f16d62cfc1588f5c9243184433c8a8712420c5c53a4b2d8cf2184454388dd0c5e3742589c6111623179c7524b0f8c521af257fc02d2069273618b8b48933f2f3c1b98ba892434afc56848178292067a271c17923c1097e012825f015b1a3436682ff09a602b416682cf02f206640a2819b069a0d2435e829b23aa085c31482c30062037c1c98d3d0829127e94186c68807479482e86c884bf0094201825f093e24844598b11133e2f4426989cd09c619ec40b8bf889c7138c5bd89e8939b27345e5852115fd267e45984d3133e302a490d0e312420c3c5878b2d1fd62cba490cb8512422d8a588cb8516c62ddc490c3cb17be2e1a24fc49f0cf2009412f88b312422c44269852116262ccc4f68ba309c52cce33c8b7b061e2ccc6788b1e9627274427b867903b64c941878b1297470c3c4d44b7b83b6148427b932496c305241674b118806127c56449b1826643424d2c30f22ea4cf2490c49f04be24842698b8d16ce33c45b8492188062dec24fc02504be22cc20189a509a62f1c8cb849f14c226c458889a708ae0ddc0ed8ba3124126c65ef83cb14bd127e2908679061e3eb43fa86e10eee21043df89072196076c4e789d7136211ec1bb82fb218a127a4d2cb6109a62a142908a83134a2d948af837720552e8e8148398934b2f7c1e58a8084bf100c0128c1b04be26945c38c0b165e148427b830f09a627ac5fc8aff83b619ec99249a584be009428e8c1b0806134c8da8a89133e205c33d89a5165a27a44edc5211eed2696290862f13aa0c3c6a089a493ab148433d87f51cae21049454817963627545fb82b103b618bc40b865d08b22e8a4cfd1b5164a276c5f5830f03b619ec8fd425f8806147412f8ac90a4213dc269899f13522bfc6a08b1e933f009460d840304be2b2429084f70cf2267c5c68f7713d9267e28e84d30806097c56484f70cf23ebc72e87c30f9e267c55f50d3826637227d7c25f151d3eb627b86790fea20bc42090210ff21f6e290855b0c5e1b247d686c284bf4654012851d1836100c269919709ee148412f8a610fb6269c6a0c1db277a1f744d7c7bd0f92267e6e490630266434a3edc0250a3a306c8ca84d30806465c290825f14c218bc8c984f70d1a35044cf816d03b61f6c7d7425f89ee19e428e830f0fea20bc3bb90212196076c4d7825f20c526be29084f70cf20c3c3fa8841120e275c4d78bdf05f623748cfc2010599465e5318679061e2ad427f87f50eee432c0ed898e902f0c3c8f688169caf148427b87f5105e210481087f90d92418c30283151cad465652d8a8d004a306c2698403150a148454184f70cf218bc8ca87f5105e21048108d6b0d9132662ad865b04a2096464c91e4a32b18bc20180250a3a306c2698a850a422a0c27b868d1a8205b47d79197233d35060cf830b239a04cc11d84791a82479246ec3c705620c3c33c86b50ec2098c04f880910321fb42bb860106de465446e425f82da0c2c0d0823b013e097a8fdc7f50eee432a60dcc1b0c1e18543088b2ea3db1dfc8654cbf997e47962ad8604a3c31a348ebc48b239b4b9c78244038a2205e4201868d11ae122c29884f326de0f627fbcff726a1097e18782b104bd100e0bc8403202646e617d82cc8807100c0bc90130d520b32201c5110d7a14440bc8bf31ebe13c420181a0a36b13fc27b8beaa33f1f2c3e687eb0dca4c4412c865aa32f179c53f5195889610528c9c4590bce4d2468351739032156c98050e396ee0c3c5924e5180e2) (ReplayFast.packedGroup 6 0x2ef42f3880d8fd2341a3b9c6cf269e147c8708bb110821fa45de465f96422fbc5a38c050c5e197c2258ba70bce231458c465f8c5e156c367934f0a3e2ccc870880d174e21042f387e91e124c42293c63d0ee62b042938b35171e303c18784f91ce20dd45e144e389c60e62293cac10ee629bc31e8679004a145c32f869515222b2c27c847b1cba1f0c3e7849b0a4e04cc0b682d32422080446e8ae68cbf18f433c80250a2e2a44187865f09f211ec72e8e2b0f861f3c1ba849b02660b4c100901302da484446e8bc48cbf0c3c7a28b4f18221a1c32f491b89aa0092462c5390cb121fe59b8b111615210e3678517161d1f9e01285170c52498a36bd177105d197e31782b111d10d2617f83488a7318bc40684dd2209126682d8b1c84b311ec24c87c10dca39c412c865e8a5b0dd467a84e4892f05e41838325064e008e778802502f23c1480f802301e20f4c29688828493092427c84fb179909265f7850517ad073e1ba8b9c839b300c5c78be5061e39d2056c46b08d203c2012c1cf039a073c0128249015a13dc27f8c090fce2fda056c1cf004a092429c87e71812146c0568c1d12c6257c0a48aff05a6120c36b84b3170a27a402e81db176e125c60b903b104e1f84290853e8fcf146c242817909be13cc21f814910fd14e601280ad039e092460e8bf70a72009405681cf0492307412e8bf68a73210c6044249849214e401286d782920b3c169851b09061b5c2598db7042e07d41828341034a10447e34539849229d412481d9118a073c01289330a72210c2908fa3103a3e9c7f78bf88a73092401281d9039e2b12293d013239a0b4c23c932e849323140e780251de2149c35986af09ee246c3f3848317a22ddc4a08db70cfe14e48138b4b103e207482d8fa71fce0924603491b839e00943b991b48a4f246c241851b004a052416984b300ba149c9ab81f7042d149e48d81490a4d246e46281cf004a1dcc48d89650c2a3b3a4b2cb1b10862c923b9c17909161dca48dc91b21c60c3c4218b1a92672d044218b4a92372db44218b76918b073c056802515b522de32b904e90ff146c25981a308022312298c6910cea11fe2b2847e839f073c2988ace90a73cac01947e7890a05e43b945318a621f9c0a486110ab619fc16982011f8217940e78ad08fcf073c5678531039e1f9c55b8a6509f213c456847e78a6209540e78ac284ab19fc0bc8511060e0c2c18a823b04a91f6e1bf84b28ee7404c18391cd167e0b9416646d7890612cc2edc05d072215de01882168a6302b40e78ad2892f1a4424b44f18c5e2caa240c81f103a1f247d38ec109c9102e11d905b23c9100e27f8ab484ab409c40f881d20b63e9c6c99039078e147c2784249a53a3cac82641d99de205e48098f050616102c12441cf8806073c0ec84ff1086097412a8ac6880700940a4851b05a608048098179080614c433f85211836120c259848106de017402292cb042e3fd43488c208a6319fc8138a63103e187c3f4848309660dbc2bb85790bd22eb2293c2cf015a0c02201c14905a602b42018ae50a42146c012848309030804259836f00ba15dc10b87e703ea3fd47d383050cfa369a201c14905a6404c0bc80ad15950c7e02e918484c32df41878b2884ab13fc12e88430cfe1844130917f139a1a6440f905b14c6184412a91e50c5e2b22130c5e51591097633f8179060e404c18a82d30266409c40f881d0f7a3e9c24d8b2d207107660e789d903b2097453a826117da24cc49a8f51168614847d1881f103a209c41087c91f4e1f84761903912ca14fc29e8315063a0c7c2138105060e1c14386816d0f3e1dcc2728481079e115c1f180450c8109860ec89d9039e098433f8699103a3e9c40f905b0f922ad43ed8abe84c3179455f425d83b2073c12e89d90cfe2a0c45b8b171dda268212ec4f7156907660e7867f02f20c1c1858f05062a0a8401181d904ba0c9c904902707a620744418fa72495076655e817920260b34185823b060e0c544ec867f03b2147c7af86eb08062fcc2eb85db0c560b945918aba83b314440bc84f1078e214a0e7c025015a073c5fd8c130a4e2e241308c0d0a4213fc60e8a7516aa07643dd8dc902660b4c809816d20c61f3c42390e1183d09860e780ad004a304c29382611711149e5fd867b183a2cc430a84ff061e1fd441788410ff23f9c60c8527181a27543178c1e8a4f05e42458691239909260bc830b03fa00c418383270a22235c245853109e6092480f83d884bb05e4183830b202621fc16641cf815a2b4c12e8a75015a073c57241d98a4213fc7d390211ad640b20e7c0ad165e13fc4d58521135e0804809816d20c61f2c3e687cf0fd61ffc42386d70aee497c1ba89b513b62d6c27f90630a421f243ee853f03b2073c29e87cf108e1a1c5b18527063a246c88d49dba1c229f24d7c4ff05a604cc4d7816d20c61f2c3df8dc8936b26d487089f0935f0b4c09985210c7a0c1c18583150476100c31785211b921eec7d3902d16b526ae056825d04c22b2a3b0c3771c0e1b5a130c179060e0c2c8098f05064e0c94166802310fe47ac904425d965e13fc056863d04ba098459a8b011356076c3b08b290a4233c429f8b150fba14744d7494d891619d2130c4ff015a18f433c876104c22e3c60789db13dd098627f80ad0cf2253472e87c30f9e2b2c831816d04c1)) (q (ReplayFast.packedGroup 6 0x306633c9172982f2a7454f862d1541304e0368307025600ca608c5a30b3a3d2a425c2851095303e1228024981b189c1604c09820e453a603c199030130160319116980716ec7e94bf78072046c0c280fd02de2cd403d4bf588520d541ce4bef823606a40b74bed825624425f5c1b902b520ce42b91fd10652fa60b381651b212f9607f807c97b710c40f48b7297af03f40ee90b900f52f461d98f6c979f058c0b08c9e979319bc17a4bb7971e080411d8278975b19d425382d29747171c49941918622064210ec6850439054601f815097230a246244b6d82c22db257bc51f15ed2c6e2888b1a8daf02dc36b42558c220952205c51108152e3e30891e497131b3c9a74b878c224d425bec62324911d1607c8744929303dc4a449318a0224c2593c50b164d14e62888538965f18945974b7b80624b325bbc06521092dd60d691f4882f01946264415882e1aec20a4b738b46426400b4b6d83562bfa5b5c3bd007a01ea5b4c74f0de601e4002822296bb059462783b71ffe20b4008800323dd2d6e048906e96b319e47544b5589f61b825a7c05b202e05325a6c05b071d14fe0ea85030a7d2d2e290902c9693025c04e841a968f49c48e18412968b057417a4b43885613849e34b4185ca19d259fc5610706163a59cc5970b2215841c74b3782ce058463a4b358e521bba599c5c50ce92cc634985d0965f158c1058590834704a40d14b2d89820d92595c03302ea0c1a594c6951ed52c9e295927a922b24546498c7718bd2c963488cfa9647026404d830a96432c845fa850117992c8627f850517b52c7e31084530a0230da580c09d16012c760ba813f03452c6e09f8177034514e60bb85389633122c9aa42bf81de0afa58bc0db22f92c561728306962303ac8384b0f861e23a215fc0df057d254602189509617408449b4b0186ba00ca57fc11902ad2bde2158f74847f180411f4aeda6aa2bae43f916895d30a941194ac588860eb255dc67726392ad61ea841294fb334479483b31e5d29d679f8c928cbf144432f49db891e04c232fc49302ee197c86d84f28cbf144432f84ef07b205dc7fc49d982ea067a4eacfc9027e0b3a4e6c2f5025a19d24dacf8127623e324d8c3b5078233724d7c4b5097a3fd24d5c5910ac2158c16989a5827e00ca4d0c057226925962628963897219d24afc03b0339250621c846e914f00544534933854e08ca46ec67f1f550ace14982b2918b019c66243ed8c260fb243fc69519f521f67498ce31c4e3cdc79088af1dcd20d6108827e8fcf02dc98f479180d21e423e5c05b23891efe28b92628ee704a433a46d78a3a47a2321c6431541197e28884ec8c7b1aac79e452d88aa14b229cc49309dd14b630c926c8a4f0c948d244e58a2e484a26ec67f1d59126623d84f90dad125e7168c79076e38a2198c23b0661102e0bc84f286630f1c304426181ba036c19642558ab6180a0e6c1cd09a20092124c5e90bca2a820ecc149133d073612a802504921b3c0e685170d7a18a424b867f157a2b1c27c847b242e1f2c0ec8133246d07663678517033e06940b6930703b1095612a824914ea009428b86cf0d7a18440e6862904c20cc424c84f90816149c57644998c221264593433184c229d401286cf0662137427c84f114f513763088b4d09331794240cccb1b9a0c5443e433184c200943678331081711ec27c86830d3a409c099848102d6147c0ec43318d06184456485e50d3227346e6881f0c5e1262130ca750c2200943678261163e2ba42f28fa3104a1b9466c862f0a3e1964225934e84c329d43088261156a0cc42728b4486632ad41308fa3103e416c55f855b0c22336431784dd0c0509862788abe84ab09540e6425d8d261732124cc1b039a092412e826109f22b2427c8ac70c5e179482090c9062a207c205830484c314b41308a6d0a5a19e472f42618bca0cc413090c9103e496c1ba8b068663179433c83308a4f149c575452d951e179429690c9103e496c1ba8b5c8a5b13c457b85278cfe11ec2f289a484bb2af42ad825d0a4e2c5c58f85e519b218bc86484dd1c7d149e2938abf0bca3d8a293cb6916e2139629c85e50cfe18bc86489cd0cb6093c7b3425d8cf2097458f8af50bca0cc6317931d19960cc47b2425d8cf2397c12e4261861e19e46a8425d89e22dc2124c1cd0046092412a825d0a0a2aba124c2551579008e0bc9013059a0c1c18582a10d2e008c1958300839f0ddc0e741d98a2e1af4206934e839b009428b81d911661f9c12c84e504c22cd4607847b0a4e096412481cc84c300940ec87e704b209242728843004a0964459826119e22aca130c67904c22f5c37087bf136113960ec87e7004a22cc28b8b2118062f3427285278d9e2c3a272cb73061e09645f78679191e301212cc52b11ad094686b846483b3246c29381d90c7a09446018b35181e309c27c84e508962f0c6de83750732096405944e583b2303c23d84f9004a1b3c9a7851f096a12f48e68bc302da14b2128c52714ea076431e80250cbe1dcc27c847b10fe009431e81d914ea1dcc23d84f90a2e1b3c35e867909ca112c206816b0266126c3e087c30fda1ffc372883504a22ef45734251978a18bc32e825123c9139623d84f9004a1b3c9a7851f096a12f48e6816d09ca1f2c3e787bf108e0e641ba8bc521c22cf23b9cc11169e18bc3b9844b1762) (q (ReplayFast.packedGroup 6 0x485e21184251a52132c6975215812605940d5828b20ca3e5445682d7084a109c6918d251a5e34cc19f88eaa4130594900c15f1a2947f6141824f047913362668d2e9fb710947ed51fb801e088a8fac5bb25320eb28f7c06b021e03c28f6c3b70a9634b28f2c1ad050e1e72146c093051a429a8a1c285051634848a18d1ea3c3348c1738d1ca3af0d8494f51b5836e469669182e71a29465e8c4810500d2108404a80611a42369c8ca90d9214d46568508bf4a3274dfc6994da785020a0c14282891a3e34746d38d32a3130ebc8c3c0511a4d45fe142842300d2041c06f8447088234bc69580951a3206bc29d879d0f5e45fc1d7808b1a4d45fe211917d88c245de04592c2a2eb348408382890ca64bd415b824f1a3d45ce01d9146a2d300ec901515f867e348a8a7c1f305a507ee0fd8d38a29341c42d1879520be4e2a8a3c10100f944d6083865708cd201612782b68faf434c68e81f3020e201485087d7086201a4882859925ea4b8c68f82a525ca34940db8d15046a445e1738d22a20b0edc880c4310745438e43c8d1aa1c3341c86dc2e11a4532ae0498caaa1b306bc0d58d2f21af12fc68a50d3a19642ec61c50d18026005a865c107052642fe1db8894a173354469350b3820606bc60450b18206346281cc3f51a4d3f1668c81ab1df3133468a4cc5835e3462604c6510b3a3024619c0930122347c1818d1698130a140339055209e079c0f6824d1df2347a3fbc095084244f20d9c1a70ca6041c21187f7073e42843d98c0908ce0f8429a90db073600bc68b81b30362349468a82ed02bd1fde1a78ff309d617c668b81a91a3117b68588b912162166c1da82890ca6041c2118069185a0adc1878fc5073e1e5485087f70fae1ecc2f685f11866331460484670a022d6441788410ff2497c853831b0a4a40e27e2c6530512041c85882b7061e166c1da842300d200341d1879521421fdc3eb87b3214e17c46628c0908ce0c6c29285011f8942c62cd83b508461d9c84cd0a10745425668c81a911a2345a842c4cd21071b0469750718b460d4421883a4a0c709bc4d050618c4a1682055c0ab0349381616682cf1b3f01640a6495792ae367a69cc4c1096e19d2265c4c7099640fa1fec3fd238134d669a8257049e34e269acd3504a6381282ed1f119b5376e9618dda9bc741746f183e71a5941761f583e31a55413600f83aca07704645bb503587c6118c30087b10f3e0f3a231c3e308c540c67ff8156a05b4bd4977827c99530c446544ff7861606fc1824fcb9fee3f2a815ce01275639da80fc4ff0a0627e27fbcff703b6074c4f94ff7950e07444fe4fcb9322261c0ea89729f7f04448834a0b861e0c445054faf876e0ebc67b4fad89063b2a7d5c4570a8937463118dd0893711ec09a849a9ba314641c28b489b4719e46e84d498c4e3f1a681c61b257d07962eb83b903c932963119022988b167c6814c439a92368a620cc43194a31041278c44994b094c12b8ca49953140c654456f9a3615bc6934f7b830e077a7bbc4af072532f6850839e9947451c5df4c439886328c12d8cbc9c77188c71d4f75a4e2470c20c4f6b8c46163a03ac519070a01d45be4f678c2614243fa4f658d1a1b42787c0af0c4e09f413f824702263c3c0194f5f883a10641b783c724dd3d767a28f51848e0c127a2c03302fe0c1a79fc37f07aa47a279bc3130a061fd2797d0dd10353ca608c88589e2345245fa47838f1a1e0a784c40924092dae0808b6a9dfb18447fb40d5820e035277dc69305ed15ce15585729deb496c6434ef1848e0c2a776c01d230d3b0e312821112b93b0631285909d5321fc0194ea583823d7a73ac0ff0206041c64d4e7180c603fc14187089b27364c87e4139823206ac09c47878a16145c0c0437b86a60f3c3c3837a9cbf01549354e3f8c5e181270dc447217d255e71f89571c35395e311859689df049c09484ee9c93146c2594e3f831e386a113c291044d22562188894907b03d403e46c58c1e1b143ff86031eb2198c41e46c5908a206433086c49c6f19ec28387f49c53351c77d8f790b463e2a6a3cd471dea166c77e4d478b3e16747bd418d9a8e06340c28d4e9a8f351c0c78e489b47368c6944e25803e3f7a6d1cdb3030e368a70dcd4d030a35124abc18d1c8d177e2ef8adb15ce176457045df92ae2b642ef8ad49c134c9c0784237846e08cc174903e9c0f00ac1c84dd7806e028a6e9c11f02ad36f621f84eb26f9369e0fc85b5046535461fa8d509b27440415a4d918d9e0d2a6b8c03700f52c1630d8617160935ae06d80ed08e1354621a8ff098bb006c6a84be9a27e0c1259bcbe9166e317206ac28901a91d5e0f5824f0ead1d566908d1b0eaa347a6a8c02f072135060d590d902a934f60b08d228083061c02080a48f171e2c3804a47822202224beca4712fa076c5104d3b8abe17cc2c84d0783f20a7c1184cfba2a633d617c8059059d33c6906839f19b300340099054998b186c30a86408c6718cc29186c299330a9c11b4c8f8a0e0502231c42108c531de09a84a08ba3462425043a98aca0ea42e84c758cf21a6c3338dd289e719cc27784f306d6436a62fc43f07ad31661888e08989f18bc40687de84330c5410c82f0989b32c485887f098930be41674bb785f20b322b9c55b0fda1ffc5db8572985734ec3014c2180ba2c0260ec3fb24e5) (ReplayFast.packedGroup 6 0x140c5cfff105900160028d31031234940e38d2f21ee06fc68c80fd031634a40f08d170122039468e8067034e1bcc87e8d1b038a1c220f0c433085634cc6168d2a838b039468e80eb05160a14945418b831234940df8d170122346407e81c71a5e070c68a92a521ee039468e81a701d610bc42c88c520de3ffc690828b0de6347c87e91d51a3506260028d3101ca34740d380ed01b603ac148857b1a2a06f40e28d171a5e346404880fd0312062c690876525061cec0f0528381ca347403381a725b61e746958433085e34cc6948c2d86c611323b2c32f237d062e0c48d1901fa069c07680db066a062c0f0c1e30a6a11d20c5c1890af6345468c80fd037a345c04881c51a5e039468e829100ce069c39d87410f3a2da42178599250634a20c4c57b1a2a346407e81bd1a2e02440e28d2f01ca347414880050896019c0d380ed01b630b48858d3308ea14d42618d29085e1c243ce87410ec64a44690876510760cd430d81e10316062498152919ad603b406d8475235a189c485457b9746039468e82db034e056438f905f01ca347416d81a701d622b42bd905301fe346c945cd1f1a42475613291d4800b0014164c0fd1a31001616480e51a3a069c0028d290b3e0ee4678893b8522349487b893b02fb419c03f400581ca34749458d2f0592069c0be8d2b012a001487b8d25188e1d34948929789863452948c29105b608840079088a1ef070c393cd1902ca3452002c17d1a5602540728d1d251634bc16481a7000a34cc39390f71a4e3f54946c691096e16f433a4727812a039468e81a70dda1bc43938c471a4a070c0df8d151a2e4a949ba417d86c64a2c076900d02fa4b72164c0ed01b6031c9458d2f085634ac16483bf250b217469342c9818e4a2c697842f1a524a14376842b1a560d8c03e8035007a349c1fa82c9162d4a2e0728d1d034e07140e38d1510a23492942d0790e4e1c5c06980e51a3a4a142cc8223001e4a2c68a882d1a314a2e0d380ed037a071468b8d2f085634ac1b191a9a3520f7a942c717018e039468e81a7250a34949418d2f038a3454428c8511a314a160e181bf1a323454952882ca50710ac9388d2a9277069c0e181bf1276345243fc28910fd364e07f90fc8e0f070c0df8d191b263452072c0e5222e1c1a072c0e524ef036c0445275a1b63492854c5bb0465425e61c8ba382ca3462072cd1901ca34520e0c101084a3012072cc3901fa05940e08d33174607cc68d803b00f21bb438b90a901ca425a854c1a7037e24ee9528156838330e40b280fd034e440c85492750002000c01d8b771a360a240e0893b1a4149d60b290a901fa069c93a807900124bc293ad10b00c6069c07e90a9222641fc68b8295037e34925d1c0eb046616d46988ba31a5208c416b8599034e036c93a8c39077249dc697842f222e34541d1900102b149de0e281c71a2a039468c52759a623f7c028804f1cb615bc4c95097a12e34c2885cd1902ca34540e18d25038a420a881c4310866241469450a985ae1c1e075914f046107060728d31187203f469280eb03e64e0c9718d290b6a34cc14a84310e0e07026c9d0a91a2d039607291031a6521e661c8d25066a0a1c07e88791a36364c126824f1a3e07e412540e5987203f469280e50383345c0e090828393341c0498d1e829f099416140e5a4ee069c61c809101ca34a42cd8431221503960a7816d0392132c08f927701d630e43838427085a34b469580e524e921fe32882b881cb069c07580e5187221e416b92f31a4e01747ea8b010b8221fa383c11f0122069c0758706a4ef03ac61c80c5051e0a541448d1f1a4a34840fc81c3037e346468a8d1702ca24ec93acd1b0076444c939c2d7046124ee1959048800b018c149859d20aa1e74002893aa42b0a4c20f8443086e10f46978d2d1a560f0408087f70a4a119a266c28f1a660a0c69084cd242945a68b48599193145a606292731a4241248b48d1aa4e70a0c93750e1964649cc692927521c2347a939c287052a49ca93ac283051e49ce6908d33022610ec89b42258772167c112526f9a0e347a936c3b7228d49968418d32a4a71b046994fd19c4a3f42927c6c11a49492e1b283aca4930efc91ec3ad06b6349a91dcd330d82241625d8d2e845306dc03282db0016429c844874d001e08a2005c0090016241291cc653020e0a0415282a11a3a347c8698d1b194e40244025237812607b49c8522f9a6603742138431086610b46968d291a5e34ac806852b1fc50ace21682b2a45709dc1278a5ca44348240f14f95835606b461fcd1505da3492266c0930b8e34a403485b51a6203cc06f80db01ba035c2668c39022247bc6968d191a42108c32b8283049e436482744cd83d608042e38d290b6a34c42cc80f301be00ec1dc807d24061bb437786f51a5613343a187691a420a0c1278205056e15bc32b835d1a5a0fd41ec44cd822634b42668423084e34a42e38d32899b044c696803b0b32133461f8d28899b346407980630126171c699828f1f2a1e7468a81af099948760f5828b0445485e0898d2d084610942668d28a42b043c61c8d19022634b407980dd242a347490e921704654876079810f1872044c6968d19242a347406e92211a52487411952219a32043c61c81131a5a03cc5ae521d81e6043c61c81131a5a346490a81fb1a39486616b832f04c1)))) (q (q (ReplayFast.packedGroup 6 0x16640648b6916ed1b666518d2d0042009c00286d9022620c441b922e9947241410f802f075a1664247812d1a2a032408b81b9084a42240058b778b92347236cc12d1a2a045c01786d905320a6c14b8d1d1a4a347c1d6859926d21c7638e86dc8db304b468a80c9022e00bc0108027000a03c441891ef01e634b461c8d1902ca06ac0aa8b771ffe024400086f31a2e01ec09783c11ff634c231dc093025a34540648117004e00b400281b70db2348431d8d1d0532314c8f78c391a3205946518b7723a634cc2e3823299470a6401692728c7704b468a82db03da1b6469081b701260194064811719461d6485382430c7634cc8378c390ea334640b2875098a7110c22292648db317c468b812f005a403c68e85c90db204b468a81170ee34da438f877118a5403e0968d15022e0b6c829874f1ffe4da2651d08f02b5314e8fc8d1893b7110c21e8d2f09c234aa2f8c16d0be11b6616b82348be304b44ed430da20634ca096c6d9025a34cc151812b05520c32096c5f10e961b640968d210532347414b8d1f03da314c00b8d2898a71b640968d2102560a6c692900f210517c60958d170db204b469082971a3e0a6468e81ed0be203bc0648117005e42b4394824302e21804921412d825a00b46518d1d18a634a42e4815d0469314e6518d1d2162434461c8d230256345c09680c9005a0b9c6298234a1a31b6406e91ae994742c425f8d2f086617c4033812b1a2e024406490a721421c2c82f84c31a52168c94580168be304ac2f846d99a324a7c6998ca30256345c0d486d91a3a019c0958d17012203240138021000a434407880f30e121cb49418d2b022e00bc8d4528b80260e92941d29f1a6610b40138021000a434407880f30db23474033812b1a2e02440648117251634a480792831a5d4a7e8688648a517009c010800521a203c407986d91a3a04ac68b80c9022e10a49459291897e34ba945c06701224a0e0da87090e5a2efa93bc2e31a454346868893b9276471e1648c389277087c6968d19020624ec6905143a38e348a868d1431a4a434469182e32129434620f86d91a3a019c0958d170122032400d87090e16429c396905f214249dc699928b087a10d46948d2d0b46434406f882325054a2e0958d170122032420f86d91a3a019c384872d24ee34cc85390a101be045c00d8d2b177e34bc22184391a5234b42d1911f25073f7c61c5277822e111c2208d2f177e34aa921c4db07be34aa8f1c021004e0014079821f01e210ec69651438256490a651c12b086610c4697900f1a511b6688b86d88b9317042e4867498a7033469984310b32024434886750b5e34c41dc90950db52cce01682328db300b411840c981920a04016823101921b64699829524e91cae1db918918711b6614080c9005a123c11980cd8b7e2cca064c2811a3a0a4c69986491a3a0a4c69984411a5611146948355088e34bc01083591a5a0a2c68f82851a420a4469280cd0192045c1818d1709c22efc395872f0f4a116c69385f51a3607a436c803b23c630e21acc2931a66001421d914286af147c1ac90591a2e045c2618d29076e0d5c6958ca317e90d5e82c802f05c60d641408c531a420cfc1ab4c538512314c6995215837642541718d249fb706bc7ed51df8b3a0a4c11187530f7248528eac1ab1a313bde77b8f2aa3a7109c218842d1a5a34a4695809d106144f60db86f100ca087c1468d1f0dda1e3400480110f3a0a441438d1d1a42018461c92f50b32171c4118d28a21706dc0b2872122161bb438b90eea217087c03d83b7078234a46988207840e34e2390c1b700ca087c0008007000600ec0aa8d1b0e42423c97787970b32208c69485c71a6643e62138295214d43de69281ad1a31430614b91d4a14b18c441f506f888a001414e8b2323dd3f661428103035607a4111874f20be1f5425d8d2f084a4dc429d80951a564034712c4db0a5130b62cc859f213e34c25adc2a9000a25c249dc113011120de14e90c085fb33141db821f086201a414780930f3a1bb441b893b0b46347497782fc9277024c1478431043e0edc36d483780d2087c3868797076e16641d14241875e42920e2c2990586093421f81c51a56447c3c790ad106e347c1478601048120de21f8d2b223e1e5c37b83b7043e099417ed1d31a3508fe68f81e703c30a3c11f41c58b32071468e829910e20b1c161902d0c4a17dc17e8d22838b16642d18fd91a6505f60028281051247bc69040e5a0be1b72002c1c502fa0014696821f03c234a40728d1d01da0ef41e08d271a623f4c25d85990b66130c6978d331a2a0624885829304522d6c69281bf1a2d05f60028d2d02fa109469781e1034f12ec694417d838a34640028d2d043e039468e817d012200040048d17037a06fc68a8d2502ca20dc8ef417d800a34b410f817d01ca34740d3893b22791c1e3dc8460843f041468c417d8b3205f461c81e11a5203b406d8e25075905f62cc81e11a52069c076817d075a49c41ad8d2b1a4e025401e8c0482fb039468e8291043e349487b817d0e0d07860728d1d03c234540e18d25052200146968d19020a49dc61c83b708461c8c2d18d3301da03ac87c48c5875e46823b2c089187115ee88c8d1e83c300146968d19084604145ae81c4800b00140e2d2771871062621781e11a5100160c48d25038606fc68c8d15254a) (q (ReplayFast.packedGroup 6 0x626079807c825b0bb40888c39025a3484698843b1a460c6c68e82851a3242c41e885990b6616ac2d88d290d5617fc0c487230766349c2c58d1b03d2088c83c86ed21fa05944b18d1483130624697801521ad0f46176843b22c50c6e06e906885db10ec698800505da04b469082851a62348c68c90b108761aac23a85fd0a9616642d98d2f1a5206240d78cd885db347415385b526b908e61ad844c825b10ec089829d08e20394073cd23022646fc8e0862705850396238851508e90336176924e81930a6431d40c7800a01bc37a87690dda018c59180f1226e0a9c1528d211a663494858920b063621fa061c1af25b5020e0898836802b346461c81650106005469080c322863492061c0711a5210a469580c701a601bc68e8d2301ce036420f82db20ca346c16182711b3615241fb847281072c8c00280c3053a443a00ac165018e0344005800500de01c468e8d29105622bc214801505ae3494695807f11d61bcc19780830e824a9468b92210a6a0322061cd19187234840618d1d019a04b42a582d71a3230e401080d1083e001429980e509b64a9468b81ef21dd04b661c802102ca21e2066cd191872030c68e80210a960334072c39b1a5610a469485c7099608ca066d2a50192345a061c02102ca031c06880d30016001441588af05ae3494475832f01864a9468b80c90a6a48848cc87410b322da2064c0d10e22136c0f7882c8187107c00280f10016020c69584291a52131c8e8937e81070e6c8f9891080430a9c1548d1d115e3492005c005004e0084017812d1a2a020c69485f11a2e002c20f8431085e10a42118d331a5e34ac69684eb07ae0e6c68c80ad054e0a741548d1d1a42349452388af1871002e2f88d17025a345406481170042009c002800b1a5e030c0668d3321a2111c07880e51a5a45540888d191a4230e40b28c2e81cb3464061800b1a5e1c740418d29025a345400d8b5d210503360418d29019a34742d1800b1a5e030c38e812d1a2a03248ea8cd88187033468e80831a5204b468a80c90472030c1e88d330b4608a4692829b0542348468f9239194e34b43a9879725c241c46958fcf1a4d030e07780cd1a3a002c69780831a5204b468a81170186087c8588d2d1a422ddc14e829702b634cc68f871f0b4603921e8c0cd1a3a04b468a80c9022e0aa41518d251a3e06dc16d914a8473033468e800b1a5e17c468b812d1a2a032408b84eb1a56025411c83d11a660aa469281b722590f4611c85f11a2e002c69784eb1a56136c0668d1d010634a40968d150192168c11483d11a4a18041508d1e847303bc0058d2f025a345408b80c3043e42c46968d2116ee0a7414b815b1a66347c38c879f0471033668c80cd053e347c04980c905323484858812d1a2a01941528d25036e429c8478117003620b484142398be2345c0418d2909b613ac41c8d2a819b002c69785f11a2e04bc0968d150192045c016871d10aa34cc06690d104720b5c8ea908890ab21540418d29025a345408b802d17d630e41db8b330b320e8c3c98fff04620b5c9b4927497d717c468b812f010634a4016823104664a6c2d78b5b9a6201842f68d2090ab002c697871d025a34540108027000a34b421c8d1901e206ac0888c3902ca002c69785f11a2e020c694812d1a2a032408b906d0f2202541d98d2b1a4e13ac7e7471d8042009c00280f3043e03c421c8d2c801700b40058d1d0e3a0a94939800b1a3a1c74152812d1a2a06e42f88d170192045c42a9089012625c61818d1e90ab00b44b8471d80163474016871d10aa42c4690829912e330f42cc823290ab349408b812d1a2a1c740dc80c921124344929471d8016347416b812d0106147c2f88d17025e00b442a8234801704b468a800b05b625c4692400ba12e34840418d2916b634cc2d1871d025a34540dc80c9022e30f4005908892e3425c69080831a522d6c69985a30e3a001416b89711a451c760968d15022e0a5c14d8d1f1a4a0b6c38e8bea96b743445ad8d18a1a317c468b802f21a12d6e84b8d21053a478c0968d150372032408b906d211234f416b82db16b6349284bc01b212e420a8d1c5a319b1425e858812d1a2a06e40418d290be2345c064802f19b2168c699909721a30254695844102fe0f7a84bc12d1a2a03240dc8117174641b266cd20d19b20e92818d1991a5d403e88f8d2a987b020c694812d1a2a045c0108027000a03cc10f80f11a5a10e421a8d2f187a34aa36cc2a50c77436c1184083825a34548ea812d1a2a020c31d8d1d1a460b6c692900f0db2166416b80c9000a434481889711a4140c60968d15212e30e436c85990192045c8588d1902ca40c45b450d185360a846908d1f216232aa31dc08305ae00b48678d070462348468f82a5216218ec69250978036021a807c01b201e420e0438c38a01f04b468a8ba3018e034436c8599025a3454064811702ae3ffc5b48d1d061b171c1864ca39a4a4aa468f4b77825a34540108027000a2dda36cc02f0db20eb25bbd1a30226349489b82db1a391b660968d150192045c00d80df083e110c21e84371a5e34ac69681b9012a087c8368fdf212d020e0968d150192045c041841f088610f421b8d2f1a5634b40dc8095043e4222041c01b194634b436c808318711b6636c8d21005e123c1d6812d1a2a045c25d8d2f0372056c7ff8ba32162) (ReplayFast.packedGroup 6 0x110469584451a52447c3cb86f70f2a417c20f83c1043e021468e85c5228e013c61c800b007a00ec6938d1b01ab07cc8eb4085809e30e40058005044a01fc16b806ba4123462027c0850b3207ec027817d1a41013e45781fb010a16640278d2901aa34cc2268d31164601ac0028423076a195c19082a701e211043958d2b0f660d5465e41fb810a1134698810f1a420444696804f1a520ed4211859903f63454438841683f71134698810f1a420444696804f1a520ed421180850b3207ec20bd13521321eca0fdc08501aa34cc0fd8d1d0b7e0444696810f1a4203cc2cc804f1a5211346988d190a6a14ec697841705060a1c68f8d251a0e2c64388441783560ed42118069082e1e343ce800d073d105e0d58657076a108c3b182b903b6105c1d141fb809e34a42268d31022234b41da8423021e348407980850b32346414284630e1902160278d29089a34c468c80851a3a167c0fd80f3021e04446908d2d0e1a0a1421183b508c721c49498cf083f7013c694844d1a62021468e859f01aa34cc5918d1900d600140fd83211a42020c14e88791a5a03c46958423076a111c1aa8d2f073e3f7441f43219a3a013c06a8d33164601ac002832101e210ec38e8d2c86431134698804f1a52167c06a8d331a320a8c1548d1f1a4a329c804883a83f7013c694844d1a62021468e859f02fa348432b88ae82fb013c69480d51a6611346988b231a3201ac0028083053a21e469680f11a56087c21183b5088e0d54697839f0a7642843d9917c810b03546998d19054e326497a893325c63e5468f801d1a363f7c049804f1a5201a42268d3101e6043c0888d211a5a0a0c1278423116d013e06a8d33009e021468e81fb126502162268d3101aa34cc8378d21010a044469686572176346c68c817d0f6e1da441d8d250f661d34858828503d20ae490c822082fb013c2268d3101aa34cc8378d21010a044469686572162111419083ac809f113469880d51a6641bc6908085022234b432b90b1164601ac00585990b8e3474142817d0ece1dac3a687b90446079c0f48d1b009e00cc190c35b06c6349c69583bb08c505f60be8d1f01aa34cc8378d21089a34c42e38d1d0b86166404281111a5a195c5918d1900161d9468a83211fb2346a190c06b009e07d41b2803282fb0354699906f1a42113469885c71a3a0a142cc8085022234b432b90b1194e1d343b388052176346a042c0d51a6641bc690844516463464035800501e20a0415382a30552347468f8d2503da05f42cc82230e9a1d9c3a380851a3505f668c80d51a660aa469281ad0546347c049906f1a42113469882a71a3a019c14090b102fa34b432b883b0ece1d8c3a6879d20a6109416d8ef91a5d03562268d3101aa166c694859d1a3a166419080dd0be10c862268d3101aa16642cd8d290b3a34747ef9299209905f60888fd081ab0354457414f852e053a06ac0d51a5211345ad40d581aa113469884371a5a193c0be8d2115be10f469584371a5a037c2268d311fc2022c2b784152586396c555417d81aa10f469580951a32110c69781af086e34b429d844d1a62193c10f841f01be0a2446191770dbd0356591800502fa347406a8d21021e44da06ac17d1a3a453c68c86d91a4a06b419a8a471a5a109c2268d310ca234b446388c301a905f60be8d2f249e10cc2268d311646346400290b31a420a6c8f7417d9f8a11346988b2302fa34641908d21216219443a7883b1a4a440c604474f80ce2c8c035800b0ece1d8c3a6920b04464e2c69581e71a360d8c027803286432c8c0be806b000a043c89f91ef1a3e0a6c692832105b6421468a4321994e1d3c3b78321065e329c3a590ad03da08f412682c08ecb3464005883b1a4a4164691470d850a108c1da859f226a1ecc850874d233511363868d330eca34a4226801f010d1d960308d211b4e291c696821f1a32215468a81ab00ca108c3b28d3d00a2349c1d788a9214e428441b8839185a34723b2c989148e4624696470d80c234843868a470eca34b2386ca471a5a109c0308d211b4e087c42a8d1511d634743868093012a024468f8d2b1a2e49c42cc822906063492386c905148e34b410f842710aa345403280611a42369c68c81ab0e1a1f64329853b0dbe0f844b18d2b166738942a74963948e34b402892c291d716ec8fa81fb06ce2ca411a485590aa22be5238d2c90f3110414e91ee90ab21540308d2090ab21546948089010e037c264801f1ff5215642a918690e3346429d929090ab108c1d783511a463464005800502be416416b8d25073a1e4c3b791f89073108c1d791788ecb34a43b28d1d21a60b4a3b2c5ed1a621d943b390a1106f108c0448051010e0374693801d075e0d441198599073d1d963298d19172220ec1978d251a460b848c8472b9a32108c22084471a5634bc8cb91890a7644d4698471d9a52037c68e871d1a3620dc69990cb0ec91c761428069043e107c8698d330882111c6958d2f012a0d54395871c906f0a142208d2b088e34bc3958095043e107c8bf8c3900763314602471f9a66110469584471a5e1cac1aa809500d2087c20f81f91a3e0a0c38eccc520ed18ee0dc81bb187d17c625b82371a45132e0fd90a8898f001418d913687ef05948d2431b863621c21e8d1b11a5d0c6e68c81131a5a0bb669182d705ce0b8468a910b1a49))) (q (ReplayFast.packedGroup 6 0x346c01d926d0dea1da48ba82330e3e4d72041c2831009005e69080831a62005c07382071a39053e16d920081cf039c696821f1a42005c038817d000a348c0e2913f029e107c221843d088a346c6978d2b1a6607a404a938b0526417c1029054838b348c0738d2d043e348400b807102fa020c698804f1872018c0028d1f01260a2c653874d20be07840e280f1083e110c3858d2f040b48549b88d14838b347c04e88bd038a34aa0f0cd1f0126087c0278c3900c60a7414d8d331a4a43dc87c41c58b6634cc30088c0829f053c69040e79a4200140418d31002e10dc0e28d1d01ce01c489f8d1f03da11d4072894f02fa0b1c1608c0d0536093469281e10e9642b449441e18582487468d9263042217fa0e2c2990b764d72073c083002e10dc0968d33000a01c489f8d1f051e03944a783e103da08141fc84071a56349c216860106a60f3c3d1875b0485005e0be80831a52005c0e2812d1a66078423880e5047e039c1f08431009e30e414b8d1f040a0fe42038d2b1a4e18041d983cf22820e7a11fc35506a24a1469541fb88e2039423a86272425078614681c5002e34a40278c3903c234ac42e8d27076634a40418017038a0784695885d1a4e0d4409681fb1a6507860278c39059207820fdc43116e62f6c0f68d1b2182347a0f0c095010607140968d33052634a4218804f1872018c8a182c705820a5c12690f71a3e1c2c30081ed2245071600b8d2902fa001469681fb1a56071468f809b227e44dc68e823f00da34540278c3923aa1b8c14882ec838b34a40be804f187234b40fd8d2b223e1e5482f81e105fa347414586dd038a1b8c1acc2d7212a345217ec1e10476005c002806f05324a2470441e183f634ac6948d2d03c20a3686a8d1c83c305f40278c39223e1e3c85681ed05161b8c38d8d3321ee078414d90ea83f734a46968423009e30e41db821f002e05f403181fb047e347c163829b1a4a43dc84c828c847f00149cf913e83f7005c002809d226e3474694817d047e34cc14e80f100da34542bd81c58846013c61c821f00c6348c19f8d2521ee0b6c146874d0db903a614b939c802f34a40778017058e107c0be8083009e30e40e28d1d1a3203f40748d2d047e34cc223844103f634bc69590a1012a311c176d15f1a4908fe149823e81d3013c61c8d1901fa107c07780e901c6018c002812d221e10d41ac8d331a5e34ac0d78095213508fe0278c39043e42fa0fdc04f187204b4220900f1a59071689886bb010605f420f8d31205a16d469981c51a5a08fc0fd8d18847f341c824827c83f7013c61c80fd001600141fb8e431a4e101423687871c3907160418d31009e30e40e28d2f05fa347c68380cd85da346200bc17d1a52013c61c80cd1a5a005c8d6871b088234ac88f87970dee49b401d8d1b04e2081200bc41f1a52013c61c817d019a34b410f83b70daa4eec0778d33002e34740fd8d2b087e34bc17e8d1f27020b1c102d1c11a4507ee20f8d2902fa013c61c80cd1a5a0edc10f93bb0daa34cc00b8d1d010634c41e381c508910336041817d083e03bc07480e31a62013c61c8005025a46fc88784351a660b0c6978d2b019a00f401d8d271a36162c138927f0bfd033612691bf019a34740fd8d1b2182347c300881283f74e2c0b481fa819b0d540278c39074a1e3c3c990ad1ffe081416b863b019a34548778d18840b433c683823e83f709349c581e90e960814856856b0bfe078493f82691a3d05f60be8d1d0b3207ec38d8d330b4634a4938837b1a5a253c7ea8437058203948f4437b83f632240418d3103f61c6c699817d1a3a168c694859924e234ac0278c391a3e08946938fd301de0b1a112c601089610b401e83bd1bc60dec2b585f883f705f468e8599010634c40fd91ad058634cc07782970b46347c6948fd31a4e17e41d69271069e34ac1128d2d129e0394311841a844b10b40278c39043e0ef4325903483f705f468e82bb0b3207ec69485a305b234ca0fdc599000a07ec2218225088a34ca112cd2f22be493a0fdc07101e200ac1d6417d8b32020c698829925de4bd4161827d0c4a17e2041c04f18722c8c041859902fa347426392ef1276346c01d81fb1a52166c1dc8d3300fa11043768d2b0f1a2fd20fdc2990be105f60418b23000a16742cf8d331a520a747284083810601b468a804f18722e8c4304083810634cc59185d7009e00140fd82251a3a173c0be913f01e2347c8e3829b0126329c692874d0976440c6238d2e844b07ec591804f1872001489b841f075634a420b8d2d086a10e48708d2b1a5e11348248d1b05920892226c04f187202541dc863b05921b6a20bc04f18720ee4591800b043e089468d904903e61a4c8eb8d27107200f43cb86f7228d07ee591804f187207ec68e84c705324bbc68d893b044a17c46944321a07e08ca112c04f18720ee401d841f19ad07ee0418d33009e30e4002829302fa44fc68f91c7194e41e437681fb1a5210c404241fb809e30e4924804f187201f401e923c82fb0a4c591804f18720014077841f127602146948831088610f46968d2f1a56193c1e087f723be06d40dd81ed1a2e25c4692408587721c8a041cb23009e30e40028083053a34b4078821f0782107c22284411a5234ac88f87950f2e417c37b817d240600ec68d92ef010a34720bec0051646020c696804f1872) (q (ReplayFast.packedGroup 6 0x1400790a7012a34ac21e8084801f053c68f809b00da34a40388005001e021695480f11a4a0a8c91d400f8e9a013c61c8063002e42c4010807d1a3a0a140368d29087a34ac04a87050e52110c69792db0ec6021469684451a66194c15c832f01de053c68f800502a6349419682d70606088468b800f13b605c20a9c06d18a634a20a7c0851a5a00840368d29002e01f468e8285009e30e48588063012607b465592e5214e16643ad86f101ce349c1ad9271270a34ac69986010485039e01e83bd228d0216010806d1a5201c400b807d1a3a0a140278c392162018c0028437010a04b459180f10546347c04980e7214e32ac378859923ee3f5469340e7810a01b46948071086e001459180f1055243da042c06d1a5210dc038804f1872005c03e8d1d216200140a790f72552347c0a985991faa349c01e80e70f421bc43a68079010a414a073c06d1a5210dc0a98599075a0d3c0738d2b1a660014038814f21ee4aa468f8601004245141e7415381ce34ac699806d1a5210dc0028071029e43dc9548d1f0c0201f468e81ed002e0a14653874b215a090a0a7c0e71a5602540368d29086e0084038801700fa347414290b1000a054c655814f1945054e00b807d1a3a0a1485880e71a5602540278c3900c600840368d290b323f54693803d09861c9c83f414f8042005c03e8d1d050a42c40058005210e0b5c0a740e780da34a4938859900fa01b4694801701ce34940108d1d050a42c4114929681cf01b46948437004201c400b807d1a3a42c400292a91a3e49c42cc9237098612ec68a81b91a5d00860708d1500da34a40388017009e30e400291031a66039c6978425085634b4695909300423462073c06d034d038603680c7898634a2042c2d7001600140a9920080db01b486c8d188107168c070406d810a01b40418429085e34ac0638d2e8107020c696801700fa347414290b119b2468c070c59f025a34ca063c0831a5a10e40278c39000a424c06383b323da40e423740c7810634b400b807d1a3a0a140278c3921622254699812d0546167c68f8ca70ea641e43cb86ed0742001c5f24085810634b400b807d1a3a0a140278c3921623454063859901c234cc0968085085e0052070c01700fa347414290b101c1031e00b807d1a3a0a1485880c71a66038621891a2818f34540418d2d002e01f468e804f187204b42cf83b91176212c7fe8015802a34ba041c397002e01f468e8285009e30e4858800521961c741db84231a661c8c2cc80831a3e026c15180f100da3454070884f018d03860db80e71a49020e03e8d1d009e30e400b8285084642c41db87230b32432c69983970e3a020c69282a901c2039c68a91bb0132345c0da929081cf06e481840e180fa34740498423009e30e41db8017050a42c4063c0632275020e03e8d1d03da024c211804f18720edc00b82852162018c89d8423009e30e41db801700fa3474142808304421d4c83c86ed17ca001c8e44083836e0d6203ec0172162013c61c8063001601bc07380e105020a9c14f82a51a66347c6928093010634b42138653018e34a41db85ed00fa34c468d81f30fae07142cc85b90c821b043008d2f1a56475c0d982411a4d071600b80e7054e34cc0418d2d018e34a42f68d31213e348a063c0831a5a039c14f8d1f054e34cc077804f1872031c60185bb1a4e49c41128d2a818f039c1538d33002e020c6968653009e30e469883c1154101f601d824f03d6449403e408381ce0a7c68f82a71a66005c858804f187207146988651018e346c85b80830c021d9c69586f11aa247dc69340c7802e039c1538d33038a34c4328804f187201bc00581f3018e308469383bf1541031e0f98017009e30e4073829f1a3e0a9c699828101de0384037800b1a56180406391f71a4e0174019835b1a520ee454f41c581ce0a7c68f82a71a66005c0e28d290b76470c93883671a5618040f08b2910d9078668f82ab03c107160f481c51aa234aa0e2c0e7053e347c1538d330c0207a40e282a51a4a005c85882ab040a1d5419a8d18840b162c4368cd30bf507a60278c391a4e0ecc0e280e7053e347c00b82ab03d221b49158d1a83d3013c61c8d27076600f407382a71a6610c414f8d1f01260a946928281002e42c40278c39236a30120e2c0e7054e34cc218829f01de038403780172162013c61c85990b7208ac0e28d2b10ba349c01e8351076633b20e2cd331a3e0aac0278c390c022a7c1d98d27038a078668d8277049e29aa0e2c00b23ad039e037800501ce34b48498d2b03c2071469441e181ce34b40378005086e07820e2c0e71a5a01bc00281c51a5e10e40f0cb2301e107160738d2d002e013c61c800b000a07141dc812d1a660784144835508520254858804f1872018c85390a1074a0a24858804f1872018c90586ed001600142cc92e31a3643f468c83f724110716214809501ce34b403780172162013c61c81c5025a34cc1448cc50db630142cc803b25c6346a0f0c63b037248020e2c017009e30e40028b2301e210ec699859b0512331484040e781ce013c61c8d310782005c0bec6571541039e00b84cb1a52039c2cc85b51a660a24329817d2162013c61c926d006a001c01e803b1046349c68d87950b1607cc3b48217049a0ada0bec04f18721bb43c6910481cf132c69480170556013c61c800525c6) (ReplayFast.packedGroup 6 0x6fc196430d80860de43c580a485fb18bc3fd42eda08a1b22164c42316b90ae60d581de856f059c5fb42a78d9a0d2212bc257052e2aaa14fc09f1a6a380c12d8e14853b0074016814c853300b401890ab1c760e4a14bd2eb04ae0dc454d428d828a04fc23f428b80b6467212bc5a525d5090e20e850f07be1052120c62f171d08fe21592b084630ddc710422b82523692114c64d23020c12113d29d10a50896916821101a108860938180843f014c05d4207892612447e44205840a17642f08a9a840b2a742f38ad483f3177456c41e98c2e32320f0ccc91e3e0ef478d41c9805a006c10b41c5a45a164a0dbc36b07b906ce67c82ce834f184460c418b99ea2eda0b7c20f02b305141694155859a4944107815d0065054e0e89366829f19a42839234802b00546b68d5b049e359a096c62708e103561e5896909cd01be03780d481c3044c7f140d9827e495a069c3130c4202842848e1081a318942ca40cd849a0092064c36f078e1b5a063c30f16b102160a58ec505a5020e5918f3f0c4e01f4019807f84123b3203ec20f02960b4a038c627004901b608680b880d719ec24c404f8c4e1f9a010c42503761e7200bc127180d001e21280fb07ca13840b7872f0e5a1e9437f83cd000e029200ac0151e0e095c75f401584b6094c75d40138d720692007c1052379002e20a8627201a143c20e400581fa2d72001c01505ae002c68e80131a2a000c00780052092346c266926e800b005416b800b1a3a004c68a804f187234640b2800301a6003c0798d21022a0a2414180051a66347c694812d1f2e45a42cc8d2b1c8642e200ac0131a2a013c61c8d1902ca000c00780f3002a348408a828905060a1c0028d331a3e3494694812d077201fc18186ed20f6345a00ac00b1a3a000c0098d15001e005469280171a3e133468d81f30191005e00a8d25001634740098d15009e30e468c8165001e03cc1818d17222600ec68d907d059d005600781131a5a002c68e80131a2a013c61c8d1902ca000c06980cf01e60a543908d3300f21bb489e88988017348c0098d15009e30e468c8165001e03cc0058d1b21fa1bbc3a18003052234941428d21067e0b0412682028017000c1488d25050a348419f828b00da347a002c003050e34941418d1f051234cc1428d1d21b63ec2001c005009e01ac0078115002a34ac68c80171a52004c68a8c390016347400186ed0e2e41e4938859923f620b200ac0131a2a013c216842b0029000e68c800b1a3a004c68a804f18720594035800f022a008400280171a5203cc03c80710006349c7ea859903162da2005c021001e037487180131a2a013c61c816500d6348400780f321fa1bb485e807d0016347a03ec6f50ed201ac6908021000a005c694800f01e63e5c7d885bb1a6634c4328887f10760cbc1308d2480d70014007811300d634b2010c00501a2004c68a800f01e6013c61c82d700421d4468e402185ae03440098d15001e03cc0278c390042346c68c816521fa1bb438b815880d7005c69484251209008600780dd002e34a40f9830d0465005e0098d15009e108c218842f1a5a005600a8d32801707ac8fe4005802634540278c391746001461980131a2a003c68c81ab01e6013c61c8063198100160098d15001e03cc0278c391a4a06dc68c8165000a22b468e4005802e013c61c80050076346c0f9800f01ba08c2002c0170026345469281b7009e30e4031800f01e60084005800500d641fa038c04f187200f400780f3009e30e4005800500d601e2010c0170026345469280211a3a0b6c44e40218392005e0098d151a4a06dc00780f301b2013c61c800b05ae005c68e8021012602540048d1f1a5607e40388d271842346c68c816502aa419c87e40718042002400082d7002634540db800f01e6013c61c80711a42044c6968d19077a0594978807a80e3008400482d700261dc468a402185ae008400780f3009e30e40318d2d022634645ba8d208043013c007844b022a013c0668c38802f004c68a8d25036e003c079804f10a230e2009c00f01e6013c61c80630016001400981131a5a3464010878d00e2005c90483f71a46347417184c31a4a34a40d68291076e21aa038c00f242e004a036c2650581005e0388d1d00da0b5c0109079001e004c68c81131a5a03cc0278c3900c6005c43186f124ee34940d6822721f216648c94071a22e01b6009800f009e30e40388d1d06361a440364071818e00843c6800f002634640898d2d01e6013c61c800b076e108c4ad8bf5074634cc69585990e4a347c1458791035e0f42036c0210f1a003c00981131a5a03740278c39063616649bb84c91a52485c9594021801e004c0278c390042347418d8691097240fc86791e100431bb400bc00f002634640898d2d009e30e426184bf1a5234bc21181af00420a4469183571a49004e0638d2100da347414280710dda1e3483c801700fa020c1118013074101f60278115001d005e03886ed1a4201b468e8285009e30e41db8d2d010612fc00b8d2e80e334840368d1d25220a142178cc50043003c079804f1872018c66c80831a5a0edc010406d8016001488b815e804344ec000926c802f10bc3c6800f01e6013c61c8063074a0034662879c801f003c07091d51a29003e0a78d1f013600840368d2900e2005c03e8d1d050a013c61c90b100c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x98a613c143006521461168b3082ef05dc4284021850e0082612c871044d308e1888e36980f09246034c2184563b2a60ec48d0a61301e6038aa0983320747d3881f20b609049479278981b049c0a64c099a7237aa603ca9b219220747d3881f20b619fc6038305062a49e454f4c078476090454f413982c204e2602c179123a276c601c1c717e52ee605b851d03412d5e3688fc68ae718bc2b94b0596ae2c145dc4bf79aaa0bda3b4cfa5030208843b44b978a061a6a3e3c7c709d12d6e24185309457467c64e4a29945214242818b94945328ac2808a28891312cc1698489090e083c10480328e871d0c38245ab8b564d5a55acab516b62e5a5f7c1a500ae09ca5f4cbe917d72fac1f283e31add2fae79d83eb1ae52fa66ba8f4f07ce3cf22d3c1bf0b4e4d3c206930897cb0a7416948bd830208840e482d2817f042c05f48a7914e22f243cc8a710f121c645388708f23229c3c84895914e225231dc8a70c75071645381c4840f229c1034225914e089214cc8a70531055645381548457229c115447f914e11fa298c8a70a610a36453828c844f229c1134083914e020a5edc8a721252f4645391d6974f229c6104ba3914e3d725cdc8a71e892e46453922c971f229c7874b87914e33fa5c0c8a717d12cae4538b2a9357229c4d54b01914e2c02575c8a715d5275645389d495db229c5764527914e149a056c8a701592dee4538e3a96ef229c89f470d914e1c32487c8a7121d2dd64538fc896e7229c7e640f1914e03c2019c8a700652da64538f9e867b0c440e8833c95e3453454f4a198c22185c5e04a0b941628641898af096bb3f940e64b5b8c3a18445cd45a79ad64d3a0a0ce2b0cd20502024c50506ee169c33386691d4201225acc499190d2d5e30f8611160d2d4e31380b704f915ce37286170ae6196a1cac3cb07292cd624c931a956b186430e8bb8839f2e9c0e78bba947b07544e14a35856229724edc16f13b5278e81b85448347091c28e80b703460d7c1b491e88347229c59580330606068a4edc8a724ba490412388708ecb43ec3b249a5914e05144d2425d845a09724ddc35106f125fe311916491fb147c47e49718d9e0d324b4c3e307d636224b1c3410d79256e0a682d2929f0ecc751493b8a1a4962499c423073924b627f8e32925314ac9a64905816e23ae313827e8b4f18742d348c5835e077a3b0c60f0c5a1962336c66d1a1a2f447be466d8cda1d8468046038c061962460c619265922f63b984a90c75174e2b181f30b21001657b8d091f0e3de475580051c790e565c3839504a916a67578d8d23fe37a2124c5a90492174c56c45a995ce16a455148b79afa3a7c8ff8e30915f109c219842d1f0922b61c9838f0c46257244cc08f012a352a427c53b109d1b1631786c4912b2ca4754487f80d210c485148798cea21c6249849100651e46339879090d70c5c188912090c32b9c53782b115211e3e496878e88cf109c32984668c0b3ad475385a31ced131e8df80ef1019093e34c881f20b6131c127860490bb103c902471f8e3e2cd403c46d58daa155242ac44107b1214e0bf8851892604c2427c421020a030c8b8484b81b603b423a460387d20f8c30148499f463ea46c0483d9ee63c343008f68907706bc0dc8e0080cf01940338e129073095c7a04837947a141c2828a3490631214249814c80f300e407e816700f1204e0498283214d20360898474900b1d4c8a08bf48ff72124658413d883204f420947f7816e189c6e347e78c3220ba36cc5210db11b1e34285210d8d1f6e33c8efc8fb3006470347d781f61d223dbc45919511e960ae81308f4701742c591268eeb0c5c3ba479581ea46da3a4c3e508421d223c9c5031c191e46098847e839703f40e5478b9b722f3c700464f8c9e3a043288eb08c9f195c3278e848f0f33845c0477196a618445ab476b8ed627ac30889ec8edf373c74381611c3d1dae30b860f13d11da662e84b28b8b17145c08a4903a2278a3b3c16d248d18de0d486368933187424c449b89f2126a0fcc5e103f11d9614292a2856f06a415b4761876a3eba3adc60f1c7d1d560498e70808303dc020465f805a197a0e6c56b03991d4e21493c68ea30f048b9474f884623123a5c62720491d1e13390568e5f09ac817472b8a321f6a393c0f51ae11c8e01b883c87531a441d44721886a307238fc18517dd1c7628692288e370434784470d80562dea08ec3af02391c2e3088cbe8e07184471046f58c1e3d6236ec30f1da9086e0b0821a8cbf006c32f46a78c3a1a9a36dc5050ec11b6627f912e8dab142c74e46c98a1e2ad2325c50124610fb627c83ec8c831c0c57f463b80b240ca31bc0f71ef517c60d88dd28bdb094c6eb45dd886a21722ecc2a32445171e9e18f468b8b17140e981db144517164bf89ba8b73005453545a78a020ddc77a447788ee40f22d2c5011f5515ee6a480248adf10148e045598ca60cf2273c22d03fd13363f484cb8aae15c2263d2bd0d3112662828e6a88c70c4c30d86e0889b15642ee85a6888f183c6e64417882e309431b8c26882f18bc3188c2287ef10ec23a43dfa13a057a131c313014214247dd826287a3185c317880d170d0e8602d8f76853f0a7c69a8d3681ab13ec06a439f8abe3b2a1bdc1791e090d6617982f5054a0c821abce6f1c16059465743499a0e0c1418582a50637) (ReplayFast.packedGroup 6 0x1a6441387e119c22b645668ab903b613fc2d285451556112c28e80b7124205bc58e847d009e08245804ce18d32207c3f4869718f9328e0a086830d32207c3f48697151231f63ef82011241313e68c82cd059e313c7824b7d8cee27cc5438b7d14b5313e10a8c0c985f412c683830494af11f4580804e855b140c55d415382821a0c34c88290efe209437282ad028227b40a98a5698573efc609c3b319c526ae98c86251355301e100836f0661283e188830f141d26ae8b389aa96fb185479b407596fa374403a46e98dd22f8c5be807598a601d25bfc3111b7d277e98c8625167e2cbc651497b92f6277c63e8b7e82f7009c0bd4ba38d2e301a5cdc66f185d276e99589da96bb14745ae4467820e119a2f6c0f50bd90a660148298859303f41644b7b971e2dea0f2d31503c909762b3825c8cbf00bc32f4b8f8ac2338244cc09111311cae243872a96a3149c5c04afd80c641fa57ac0d7171d08c630e8230829f19840a740838a1e020a579c60f18552bae3398aea852f0f8414b4299803a0a620dac10323c9003e0d7800e800f06d4003430986122e6a522c617189d287e1848c12844b4c6411249d586122e8a3c3c9d505991dc63b886170c1e2d42198cb5306621b5a2e2c5c50c2225ec4ef8c7d0f0d25ee50f897b03b6291250ecf411e960ebc7a94a1b95ea0c4c50e4a0d941a286c1898af2941b0c3c1888a0c942b285457e83131445285618783111429300e0a6802f024e13bc6018ba29a4f074462c4d259ee23e041d98d1097bb01f45ee4d238cea0d842548b4c82a70c5c0a94d2196460b3c0a18b5a9a3f4be4245853097e32fc42818a3897a708041658eeb0af10ab60a08317055a3e6450a8153134d290660c90c88e1718bc385484988ea1052156c2ad0ca6212227dcbd3148213ec5184bd389fa14245e946f594061bd4947860696e3145c8f98127034128ee51d831116e109de0cc82769a3b386433a49b993d244ac4dc4d1b8c5e212268cc20d17c907960a492271c9208540f24d1592da497c4b34c0f88fe30f25e5c1d110d50cb61828ff706592bee183830502e6303c0784a37860222e20bdc305060e09140bd80f0945f3a945f94a21945e2f2c51b4a1395f6284c1878a2095f70c441898afa998305fc782495b806200bc00f821712b532fe4d282d2993326941674a2f8a0e14145174c8f80b200ca614c2cd18520b3a616c0eb04963022614c1c91b3d30261938304954b2a942838cbe97ab2abc2848a0293fb27f480f8ab682830504658437b9402142455640a181420dea5e0cc9904f107961068b68828305040f28697180e2c7e2af8fac9613189c8d34a4b949628cc27d8a429497142427e8bd483cb0794268814093631424767480b8abe335a0f2c5d703ca3b0c01285d703ca05042af8cd70bd619dc5688cc1156229b468b8a0503a62c7a0f2c5eb0bd22b62090c1e5024233bc1dd8cfc8ba326c466f83b91e8d0ea60868e0e8283175c6168ec302822a540a085eb157d0506616855f02820ea42e8880b14fe2c1c61c8a4b14ba29cc54985052581292e34b8c391646175c670830113a90ea6616855f0bae17444058215004a145c1d482cb23e6484c3118c0923ce02f21d4cc391646175c4ea924520960ea2405c141185a30e42eb8e5b12ba0dbc3118a7315261a0c282902705a630a440f45d1987205045838a5d14e627d43418c8e86f704d40014141985a30e42eb85eb1a32292c0a0820d151e29b453d92c10a0e13e47828a0502f22b220a0ca4b0bae30b42f58d191cb625741b78623215605020acc159238905060a085d10a0a13e41bd8bd48ba30b4c09985d08283202c68a81409497292c2f58c2d17821b3c584820d15c645bc7828ab102da05e41b890b515912c2659185d71cb6257431190171612007c1af853097830094525cc2d0bd62f0428384ff1a2a25fc5254bc18bae30b42f58bc11a3318347cd895c978317ac5e08d17940a0c4c5364bc18bd630e47d08a7a961322b45a6805723e52c1e5838bc10c2a2c22583c60f0c362c1a68ac5070a0a28ca4fec50709fe27f267fc3130622296a647c313191d33d623f85cc99db1894108859699c30e047b54cd98ee6053202ac05500b20692643c623190d335e1c28f6a995721c427649a993da18544d44c39995613446588c2d0bae157c5918aed187133162af8aec998340744c44aa5954a14244fc4cbf8a0a27da41ac625106932ae6558cb098a715846294ae995d20c1265ecf9d14d932c665886970c8532c62f585e315bd32ae616855f0d2e4d5c26c4c398abe1a4c2c88e5b0c461f2c169438b8abe0e2c61c4ca7870a13621fbd1e707ed328e6139256993b049c1834c3f984e12ca59cc5971672016c92b4c29826630a24f0c9e109fe140455249e1987e2ada4bec97d03a207544f04c999c1e09ea646c9890bc626522e9c66f0ba532265ba856115d9321e59185d70b2e0e045bd4c538ac6309a2e9c2f505e6174c574472986224cca36ed02710521dfc41387e1103e1ccc41081db0cee140c188903d0a8a366419c8425020e06ec143904f22361c1431080a10dba1ca45aa8197023605c2623c031003e085a5e5c509179530fe27f8505155130f6242867498732da494d432986520cac0784c3380b60b4a386c01f0e19309e0a58c26985f19cc2e084ce985b1a5c12442638c42)) (q (ReplayFast.packedGroup 6 0x169e0178392846f08dc17f9114846f0bfc26c82790a320d2c8d38fe5046d0fe65968120846f0bfc2ff84830492052c9a08b230a6208dc69590e5064a0c9c16c85a723d62aa401883ad02420fe420692070606296c2dc4aa9984e092c1ea871d0976048452d840d0b71169e0338483065e302445e84c1097a048469283f9081a20ec2d38ec91ee635f47b48ef31e5a10b41499050828f114c6868f611e6637a472081471dfd09e613c82d288a72aa4229845915612aa6568845515511a7668693a91d5d09e634e8b2305fe1adc35c846d09b244549a0814b0b4207146958121098234e41b28c2703fa09e49a08b2302960714241853105fe34ac09084c1098612ec9a68c08995b0484260924a8d3b0bfc26c814b268212b424191150696439459189630a6217f4684846d1a56048426084bb06ca4d34613869d0c51271e74f8cf702ca38c22d3c9c71a02344c656914919710a966938996846f0a9411b41c7838e169a2b1c2d30ac615844d24d35886e11d25dacbc5173a115c5da4d338a3614741c64d31979e3202604cc2d25d247346048220985b3c1461682209a5f05045514d2d960e34765498a5d154627d42848d1986262aea4e3cd1907664eda4dfc9c7137e115c4e14d0985a6052c0e24ccb9c820ef471842db99020b6c65c4487890e309c16947579cfe39a43ab8e789807265c665899893cb02741ae8a78939734744f284551395125e6848cae858b125c60182c49a572e8c5514d2985b2048460b86431ea90b161628c7a9a4f26444c589991fd6263a68ec45308b22742258c4b106fe408c6134cbb8a32106a338cc0d06150db6338836c8b37166c2ce859f1e99166e76f859b1dd132ce7a98f4107d635da52cca591966166c65d4d1ba2da47c268cc3bf07663a9c73090df1b05342676f83b71dc5098e4fa8a9514ba2a4c33d826299ff0bfc366834c99c3433c953834a99bf016c66c495b80b6256c1c94cdb80b60e4a622c26b061529662ce8c4493db01647fa86750c76158410b49d794b23a3a4e2c14115c907a64f789ed138a275c4f4867f03d1269e4f6861b134d15de2bb8392999f1b3c19386d4999b00bc00f814c998f0b4c782805b1819328e0998d1c98fb11b49948462989f242c056862894b72fe441e83b314b5302e13290cc980f33341d78cce8cdb03f40f14121824219b2601c3bd076638d216ac05b00ba0b525fccd09198e18046894bf1895e0b4a5f3c11323b12e363148f1d08292e2e7c88f190c023e2256bc3b71f1d296e7c18f790c023c4a0d9c1b314b60f041dd8cda94b7338c1de8f408ba3174456b45c78b8e296c8488cde970b12bc1674b7d809a42ec16a4b798c46469a5b7c0ef01be4c8a56bcce31ea60edc7a54ac78aca159c53ccc27059d29de55983cb159529c62f08ae094bf114c5f34a5b9e720ebc66d4a59877a3a22529c2cd059e01647f44a498b820bd251bcf4d1dd2167c7aa40b3951a02cc5724a2b80b60e84017814c816702cc57148c18d7a16242fc40b389a602ca0d9cf5319be0efc79e40b3957a0bfc05988b9189d02ce54f84d50d9a0bfc9d785d715ae230430b8375059a06cc10080b28ae319ec40c87ed06ea15c43358e2a94470ac452f48f997224d5a0a7c14f0d3523065f884ff0a0e2922451c09b012e4bfa3f8c09b012e09f23b3c081195d14fe2ad8ead180e1f7a0c8c53f0ece06423b8c62f11811b2610482d28d3b091c24dc30b1fee0882231cb8f16ea2dea0ecc6230b42395a0a9c46314f2118c4cb846303b2126c50a81530d91126e23181d909360504341869910521dfc6938a028937118c0a086830d32207c0ec8a2311f21ef434b8301059a0b3c108820f170a1a745b7849b09322de45b2850f18051a7623181410d061a6440f869706020b341088b85041e08043f48b8d0fe234845c541d98d2e0c040ec8b610d06118c16682cf202604cc0bc8abd0d3a2b1a0ecc697060222e423186c90ee2076455e88a3120f2b5c30b8ae2914705043418699103a3e9c3418141120e1a6c28f84f913b62b1a3b8c46302821a0c34c869706022d8456b8463157a1acc358881f02824d1c5d146c988c62a322d2c62307021b22231c5a508c605043b8846314e11dc653d8a590562111a2d2c697060222e40a084630d2e0c043b88a2b14ed118e23189871a362662231cbf91a362fe452985a502821a5c1808a37189e1a0c34c881f104219dc5be88a313e6296c67f8463181613f4311838500ea2a14106893b184e242c3644b7d8d061a645be881e95f3074c57c4bf9951e294c51b81410d061a64414877f140a29b40e8933c96ff256490d889a94a7294c68d8a5303b228dc34b8abf14da32f496084f912422fe45644a53828216943418699151e209437287f30d2e0c044518787005e007c0438c1d14fe17f45458ce30aba18b48218760946f1a5c51b85a4937342ec02682d283b31a5c0ec45a598fa16940a086830d3220747d389b91512346c5bf8a52981727cc7b38a808b4b328c68d85a497f305e480945a599c231f42d281410d061a6440f87bd0d2e2fe418082cf0266372412c8c0a99c313442d24b59931a2d644c54c7d82821a0c67049eb8d2e24822d2c69702820c042d28fcb0bfe3a4a2d2c1410d061a6440f87e90b4a31f24dcc9b913d531f634b8c7d1325169634b81d91946050401286970d06) (q (ReplayFast.packedGroup 6 0x336409285ad099d02ce060823505960bfc059896b022b25fc26c40b3818208d416582ff022a0d2c36781d709b201741bf82910412287c059418d9d5e0edc75340b3846a0bfc08a834b0d9e030416581d709b20a4405982f9185e08d4591805d01820dfc10480330596045c17f834b04921ae435b818d05f20cbc15982c50e5e0c12162c1f1132e26647af8992856733ac6408cd518da343464f82db1cea2f3c4d689b308b23502148c11506961b3c17f823501820b2c0eb827980ba09e2059c11506961b3c17f84d9018208d416581d706fe017413c8209143e2c8c11a82ff022a0d2c36780c10596075c02e84d906fe0be40c686b70e360fd413c8209006609ec683823b06de0cbc69589d5016507c60f8878a8167092412682b304020fdc7eb844b049202cc8e182c500ee0a42162c76b132a26646b4899a85230e540f8808f1d6639dc74b902b1d56181441d842b0522421a059cb250b9e155c1cb83c30f321e6c3f4905b104a15d486480b30eb6307a159cceb190231b46288c9f05b647fa13cc543060904560c680c1046a2c8c17f8341022a14547dc8d2b039209e42aa84bb097a26bc5e8812084f311ac234852683e3059c0b28d9c822b08d41a080c105962c8c17f81d709b212ac02e91a71fca085c208840707fe07244d781f7022a2d6c69c82d90892149a0c6c2350b2e083410a8b230565030611a82f9031a083410880c111a23c12060c235031a084417f82cb03e21b3c1a582151646083415082c504f22f8c18a84d1159a03042608de7238a47742b489c50282300a2b4c4e30daa2442271cccb1901030611a81f1031a084410a80c11646083415082c504f20bfc367834b159a045480884d10242405c271852684f307c4367834b046a063410882ff05960be4825821501822c8c10682a1058a0c5478288d11216152c2c685831a720b645668279028214be5388ae684f32444692883b138e14bc1d982791c7114be3cb8c9e875326644cd8d5f13290e560018bcf1a850b165918235031a085410682b385422aa20f4c84d0589063617c823503e21b3c1a5904b059613441008b2305fe0e342cb86290412083c1248d2b031a048426084c3096e34e46f384bb06ca14bc2b481e90b3247443c88303107a2fe45c583bd10763bfc7c78f871e2e0acc799418d8b2e0bfc0f886cf069608d412482f905961344695838d062a08041d489110a5e130c4688b27031a0e52314c23503e21b3c1a581c9202218a4909890b0a8e333a36ac69d138e2f3c1de8c6c8a5f0e3412b89c689c703b429786d4872b095c4ff89f91406138c4fd41f185fe07c426c4327841a0a862af8ad283e3120c616823505fe0a841088b1f064e16342c28675159a34e40f84327846a0a841088b1f090630b416582ff09661ae41a58315127611b41ca81210986306c0a0832718750e5660b88dd15450a86616823505960bfc17c82a110da177c5228209041e310c1b78c5d17ba2c0423684bd0e3a243c26281470729243e16582ff121d0e5660b8ba317762ec45e183951739310e11b84c11a720d942b44a458906176c6238237098234e47fa8568854308d45918691054231747768bd0854308d41658483185a0bfc25986b906960a8400d890fa0b20c5448742a1846a0b2c24184b305f21ae41a586911fea30b410082ff042e0924150872f062a0c2c468890f849211b46958911064f114c34e42a188da1ae41a586bb04f604541508327121e0eac0908ba317762f0c5da8a4517892d662cb8215041a15fc5ac4c2d85fe30b426c4c3b933626546748996985b08d42cb857f05fe3eb42fe484d84f223fc0b0884c98372b947e18c0395c229dc711459785fe17fa0c6cc4318aa0ecc0c680030b2e061c6d04b598bfa2b4e5928c1d00652b365518cb11a5907c626282f9046a21b416582ff097a12ac4b1846d03e211b4229814719620ee45698a071336074c75141f188a607c467e842f1a1507c622981471936339c6688cfd196a06b40f84aa985fe17f213cc16304f2165a52dc3bd076e3c9a426cdff18d120ae6f18ddb1bb11e5e59b882b02c231fc63d8c7318f2320c61d842f0f2d20ae0018c5b18de318c63284310f2f41c43cb884c8b2f36c41d98db284f3059c0b28d950766365a11bc5fb08da16e211ac23704f225fc1698279105608dc17c84d117ca2d3c2cb8e5b0b26183435d8625046a19cc337856109a22d3c367834b21ca296c25d91c30aa9296e17f84cf0a9614ac62f8e1b0242347417f89c5196229dc7148ae0905720ac16949119806266a415c27905fe08dc2fe855f0d2213445f28b4f20c219d42458c2c84f30b4c11b84d117ca1b3c4158fb916460d2c1928327015a09e2415c2d3046e13445f282ff0bfe092436782f905b916e60908d2a85bb0e341a58ce121ca095c67b8f2d1c623bcc74f81651056264c4cd82dd16b109e63678c2d1e0a092c29581270da908de17f8279046e01d426c423785a60bfc26c82ff222a08dc35c934102962c8c5ad82ff0bfe0d0435b82791a5616e4209927102411bd6308860f15b116e69a082f91096057c22582ff04920cbc183822123d611d4086841b04fe0f1c4888c1b269a19f42dc8a6914de35a453645b98b7202cc503841715a62b6c28183131b4516e633b90c9103e207482d8fa70b723cdc37a8a048b732b445678c191599) (ReplayFast.packedGroup 6 0x34ac12481430bfa0794425815f170a17f428c81ff043642bc4069133086a47a210dc347062a0ea20ffcd1b19c507965c28120839714642418691059a3fd458f82cf1f5a052c56382170c4e408a0e3ccd914a629220e2c32305e24bbc1a341778bf2051e2bf8674822b11b412b84530c7902ae055800501a633fc26982cf00b2053409385f481a7001416640ab89b20014167811501a600140a58143028e22e497b8b9111724bdc05582cc828f034c0a58143022a0014166814702ee0824596938682ef44cc62383ac828f045415d8236822b0014167800502963482069c4d9000a0b3c0a1814b000a0b340698211041204545ad8c27095e2cb411b41158136035c8798bc081a7001416681430296120c5918b5b13da19bc055cd390bfa11b40558b75070634a2055c5db046d0286348847f0ba901de4e08521138500160028b2305fe01dc05586cf09a245944bf8fb90bfe045406980a1171212ec25e812108220a2c0b540d380ee02ac4bf9165000a1344069840708222e240b584bd051504565d18b5d1775034e591800500ee02ac8b28d910d9e071c17f897f0bfe3ee40698b89097616e2069c325189d02ae03b800505fe02ac65381148157001403b851d05fe02ac26c911504c6120c6db92870a86034c20881a481a7001403b851d12c60c1205fc0b309b101de0028077068a0cfc05f814702ee42ac0698517275a0a92069c00500ee0d1405f814701a605de913858d2395051e17f8b23000a01dc05f817717ce051c5c4851709ca12d425e81c523e609cc02a82d2838b04fc0a28b910ce905de10890611355051e17f8005017e04560f284d8817f01dc00280bf1a660e348e0814917dd02fe00280770156139419f834b108502ae00280b301a501de00280ab00ee02fc28b86cf09ca4eb42c3858d0b020b4c272860d05f213448558d91254e405c367851716460bfc0a28b4d18422c048e2835b23ba0b640e28115097a2e2493581a10606005205fc0770156001459182ff05f20cbc05f82cb042a0834108858b0b1a1614569886d08da136469c89650a362cfc4b18033022e05dc0d292ed01ba037c323937d028e262432181f10565051e0a381c582822b945708a771a8d051e2368146817f001417f922709b101de055800500ee071428b86cf09ca4eb416980bf0b062e2425a84bd0ce9071600280ab03ca034e17f84d880ef001405581e516460bfc09f8145059607145c882250b2a17f435b86bb054214c426c8077096a2e2203bc0051b22439418a814505fe17f45f185d7059649ac0d0830303fe16ec03b8a9f15421204551407797c60cbc4888115188201dc069411594da29ac2408a6e81a7310414f81650eae0ecc7338e7d04b6353a055c00501a634cc1c68c5d09a211b40a48eed16460b4c2ed805d17a22e9c5ad84c1097a0b6422482d305fe17fc0028b230156243c57d40d3800a0bfc05984d90a2e1b3c0698555097617fc2dc40d39ad60bfc1248005016613642ff890b1b222c8c1928c4f0d9e001406991f304ea0b4a069c00505fe0be416582dd048e09dc18540bf8596397c8f940b389064f22002c0b305fe001405f81cb0436034c80d811481a70014059834505fe034c05980bf067e09e405f82ff04c613444ad82d284c74454169421b87fe0ff20e5c4070add02fe00280b3068a0bfc05f897f16f2136205fc00501660d1417f80bf01a73ee431391a709b102fe00280b3068a0bfc05f80d3059642bc62381d7082a14542aa852b1fe5034e16980b3068a0a4405f800516460bfc79285b9082a12dc25d92710786136428a8554817f02cc59180a1822644cc16180eb16a1001605f81cb0576495c0e582bb017e0a44059833f05562c8c17f82f926760af41009049042a08342c685850542470469c896509ea12ac26c838f2686242c2a3834f000a0c1411d826301a60284646899a81a728042f18a068143028433b85e314d2034c55640a1958229bc0508ab2800b34b44da8af7000a086c4c1898b13360b6c4b9421b8d3a0e540f883e518da32e464f821b19010af60e582d3057712bc5a741cb817e0a4467680bf01662c8c15d8215041a0a840e584c108d1072e0598291017e0aec1068b23042a0a8417f8be703950aee14880bf01660bfc2c98e5b0682158489983ad0397048456640bf81660d1405f838d09561af40e582710bb5072e05f8bf10719001e08d8006817f02cc19f80bf0396099418241cb816602fc19f8291072e072c09084c1096e3fd4152d00b0609072e17f8d2a817f0e5c14882f905fe02cc19f80bf049234ac09082bd057612dc2609377024249c426184e30396048426184e30976134438e8453054a34340b28eae857b02cc05f839705220bfc15e8d2b08d6087c169446b8242130c19f8b2305fe092417c82bb096e13049bb84e30786072e12b8cf71eb63a7c77989c7039502fe0598291072e0bfc6958121098202fc234d133249502fe169839705220bfc05983451a56048459184c1096e02fc1e184d9097615542858c0887874d04298814b00bd0e5e059833f068211b4485834b84d20c121a0cbe701650a4659182ff16b20a4216dc6211a310a46169859705fe0a4408a82ff01660d142cb8291169e13642fe85a10d2241842af86bb17ce19d425a8554858b29dc5724291963e17f211ac5ad1a710306348814d0456)))) (q (q (ReplayFast.packedGroup 6 0x16060828fda8aef146457a4575865e25f2118c505046115c609f82d28adf18bc301453793b623f448e452b80ea1b4a250cb0119550d660ae8358893b19cc1ac41ad852a018c08081ad0e911236285892888f3146c01984af13b10ff629b8658867f3cbc3ca41a38a120fca03ac00500ea051c34b815322ce4c642b180d101b226ac91385fd0d26089c8e281a316a5051e03a81470c4a1a5c6d5421b97ee0c1a0a3c0050d2e0dbc03a814105a604cc02d82cd13d60cfc0a68c0d028e0c1c2af83152192207c3de86eb2082147c10d8399094213d42838df9148618c451f433fa6320ff419f84a91e55051e02d8c0d162a337a03ac075244e1a5c0a08b2305a6158c23c85950c1a188c0028921000a432440f87bd028e12342828ab10a0a2a045578a23088d051e0028146891b1a5465144798d2e01d4246836f05a604cc9138141000a248483a8479093a1a8c0a3448d8d2e01d45918563091a0b4c29586951a45051e55e8abf15063d8c53040758a56051c2af807520ea2f9458c84488ad34bd488841478a562edc34b8075028215a4169813303b215bc34b90c9103e1ef433f8aa51a3a1a6c0a38def141915be3068daa8ad301d434b85fd0532331a03ac52b00ea1a4c2af8bac80eb01d42958bb702821ba4864881f103a416c7d385551576284c7f38a148aab0dec7f38bd48a571a5c00289208a4f06e432044bd9352183c4d344b594ca13fc53044b186c21052255c4b70b91126637a8906891b188c2fe8590890302047f0827a879727741e589d288d7266422b898a88d30c443c9445395ce2b842f08aa288933c140758fa488370c2c7fb88bc882b3fd48e744138412083c43c43ff8d9200ca024ca8915022a1c0248a8287fb17f44ef43c3859a082453c43a982962d6a1d3c51d0fed0e5e2f385708543186c150439594fa296c6034383a6de106a1bfcf4b1e8230ac50e4371855637ca0e7c0d71fbd062e0c581ce86db0a7416e434da752227a1a5cb371b5a32440b18df4868b272c4df4341807649b219fc383184d0c9e029814c843b2c646fd91dc8433313410c821c85b7076c16d432598722aea036c06d08250b6e0e88a10827b04f416d81db14990bfe24d81fd05b90bb6938871d258a2b1216ecf0501d6088216dc9bd027a289a15ecb5f167a21ac51642b391fe37941de894e81d703ac1258ff6854f2f0c5ce83cb17610a964688bf30387070c18342a1861e204214fd22306590a462578a2a84f3144c2444277938e27bc31789f0822b04544c041f183e234c4636427399d63a5c0b38dd484c710746e5841a81a7324c0698e88846f03bc6e24225891a395210dcbff17f9072e2b2836d0b95071600f8031013a21e41ed418b83162fec1b8837517c1062e1b98375179905b67c98bb4828f283c50d413d83a607445c1411593ce07544de40d387663a2a05fca3d136d02ae4eb8c928143338c74981651c4d00164dc80050156028405f8971176e139413880d2817f02846248133176e080434a80ab000a2d840c581150422467409e809d01ae038c36b81fb017e4ecc2fc81471206244c48486db123104f605080ab000a2d845db81150422030457785f92766136208ac0ab0142312409f800516c22edc08a8c8925ee33fc26c41158142062c5db81150052085a08ac0a103161a540558005189204fc5db89ed22a60396339896505e9028605580a1000a25c427280d304e20b32069d30f12e2491414d82c30226042c5c491f316e212d425e89ed0599028600280a11172001406980ab01421b346a4846d09a60e3409e816d022a03920b6c09d012e2fa44814115871a04520a3c2350b8d04f605580d30142001407280c1005e007c24685310bf1034e055800516c21362060c2cd04123262050c0a1164602ac00287870ac22dcc5b086750d1a1362050c0050182028407284d88143028467f85fe81432c8c06980c12092080415580ab000a0b3c09f8145042e150c2bb81cb03ee1364366868d01ca3fd469c85d70bf2122c050862b054e0c542e38b05061615ec0b6813d028e0bb432d8521101e2e7c5d584991725051e59d8ba516c62eba09ecba917422ecc3538b9481cb1a3499a40c1815600145b040ab81561b3c00284d501a603947dc82110bfe092426880c081cb02ac3678005069a039400282ce81cb44cc0698059164602ac00280e512fe0c9c5f3813d0b1a49f45a7413d89aa17f42688d2922c20532072c4d1185103862ff824901830e3441c40ab800a04f40558b2316e61a3499a8147059902ae002813d01561a3499c40ab800a04f434693350d9a134c05585f3038a189c3a582cf059a0a2c14e820f01ca2b4c06085651fe6038467f41c58d1a4cd42f984d3185104f609e84d881cb025c0729022827b04f45db821b041202ac31386951892001428c935709622d2456381c4843704f40c58c49176e02ac34a84d90906050c7fa89ed1ba2085a0ffc097013a035c071884881cb027406b80e301ca10520f2c58b0bf5072e899880c81c342bc070841482bf3e0c56b8d12827b1364055800502be2c8c0e585fd059a0b3c0e592710a32052c0a1846303ca0eb49c391c301be082409e86b716dd079628c837f188e0e9c0f291e9015e07ea0f2c4130d6e189c5c6834c83972b1c7d6415f800a0b3c00280ab03962c8c2fe814308c6001405581cb01a6) (ReplayFast.packedGroup 6 0x2b480247638ee618ea081ce6f020613160d781ab1dca12fc70541038eb63b7c21881131dae0a240888caf00c604346ae8037011e39bc07980db01ae1c143ce86fb0ec62bf41ab874b020612e4262815d1d6e3fd45e8476b90ae370a3adc1131dae0a240888caf021a357401b808f1cde03cc25d84c31dca0d5c21981af15f91d5e6578ee3092e0ef47e98edc8e9739bc657835702ce41ac6e147498cf2185c41746eba0964a7482340c98ab602dc7af844b019112d62c6891d13b60c5428f84b487a327f406683d08d131a2418b863111d11abe1138dfa87a300141e843fd8d5e18bc1fe8fee8a6f0b647aa43d193fa0f4437587490e962c8429b8bc68e970f44375862716ae27f23a4c9fd02822c843138b568dd700944fe44b598721baa1e8c4b507a227f44f084f525f2163405b8b1b0d1e46e417d820917a203041ea86d68e472dd40a3465b8d1e157c4a645958d1e0bec32d43818c1e237a06cc1791771013e06c809d01ae038c9878475009d0366312821124ae03645a985630b2a05141c0824700651ba630d8d03251e3ef2244c51b029212222b8c175163a31142b8434784222ce2191c32325120be45db8c0b068d1b9e07e91828dab162c1c646cd862e29ca353c4eb18bd08fe1a983e7047e2c34052465989c61964639859d190519661e083bf1c5918e63558e38894b12941c945a383a6140c2a2418d831a168c1dc83b51935168e75183c1192d0f3e31c83ce874746841d18f430b463b72327c1871aed18463118b9122122caa2dac21100e915b6349838b238915260a08c8a8427183c0a08dcc839f193c54440198032073a105c213041600ca0c6c18d193d13fe0028300856b01a404a8429214d096e14289448207040c12d915903a20ad222ec5f31d810cc659182268633025c04e8418853b1b541d883bf192d070630886790fb61b9c40c836f04021ffc19841bb8cf6392a0aace5f04ea152207cc0f91025041e3a48a9f0382175c0aa8aa30b322a8430790c90c5e37344128e9508ba410414386e50b6616d40dd86591d1639bc212810719e107060aa8aa302823a4a0aac4d515320c644fa850303823a4c4558c3113121a342699335152a29fc09a87231b5e0a7466688b907422a6c744856d08d21a9c18a8154867b134c54a431989aa07049d786cd0dd21c8c1f0824d250e02dc0268d4d19260cf440d41c189aa2a6426990c50d4a001453f8757186236bc0268c9303823a241c68a2b1a921c8a0e0ca950c062a5c27f8a9b1152095c01e874b14ba187c187893d186e4c940dd831903811d5e2f987488e4729fc3918aa08e932a74550863105b23a52374ca990dd22a82391c2c114ba0ac473d46f5800a29fa374ca9308da115c74745ef877217ba210c42107c6285a138c27105811b6e0e889888dab3a641dc8c948da703bc89446cf8a76270a353c9f514e62f2c53f46a3954229fc3fd8a9c8b4f006c2d3429b860a0a6c196420592e6141c4c641f983f2081456f469f81d60604782469d81ba46aa34dc6231f6d19be6da8c9b02c637f2334c01b233910be76f842f1dc90d661678059041a0d64576465b8bf21ab2327ca6705622b62320c64f1d5e3ad43298e828c7b26644c182b1130d18a61239018893b19bc24e44e7848e139a30ad2f515d10d66339856106b11836597803304262dea1acc69506b200ca2d4c5a91c81180e93090291b9117de34a8b448bc71a3c36586ac8bb70e140ec45d58a7a4a0460045d3997a186c3078a6a8b73177c2fb88610582100a2baca910622281a201c2d9082e3cd21e8c3d1156e13e456143d189ee100a064c3d101922bca177c4b905dd15be9b783dc872f185c1cb41918a1e06422aac631260505b60b68c1514be2f12036c51900da32ea295ca831b922a1227dc783137513763138271032d133624787a48753026c04b827a87331a4c7028a53025238bc2d7867486e30c8c178433da1ba1c8a118c375073100ae017802a832f01d41188aab099a065c19e8075046213740a082d326822aec1888b2314a243241d4881f103a1a7c527433d846201d451081970282133455d831113fd065e0a084cd046201d4358860d0d5e184c4598a5121920b4c40f882913d204cc399877f03a20cf41b8819689bb13445ec44cd800a01d454482318462133400285ad1872137418890c90cfe15ba26ec67f0b7243221bbc67f148108c600285ad1872133434b84dd04622c8c9a082d30296120c11386950d6201d426885fb06ee2f7427d8373008a15d474f44fb899a137418889f486ef282c50983731be108c626684dd062216b41698133187200141bb82310cfe432460c8a3a86ef2cd451c423186ee08c43348eac89bb16b461c8005151a13741b98a7e899b13ec169814b26822c8c29585ad099a30e42aa8aba8b732d9460c8b668adf15bc51845559872432440e8fa7103e416c4fb84fd0aaa1a4c23f8c3d154d13ee2d6852b09f515be60c8a3289f730e45528aba899b16b42ea85d30c3a30e4864881f104a416c37284cd09f616e42ad856f14951336284861d099a0dcc4fa45d58b5a2a942e9c61d064916e626e84fa899b011461c84dd187229548648693103e133461e45ad800a054a226c3b30899165e2f9906089cf159c2734593842226aa127c615049d00ae0158c1c8b23157c2e9458d964630122c1c4fd0f8d)) (q (ReplayFast.packedGroup 6 0x118489a83e107ca3b9c0e28ee0835705440568ee3084a040c07981ab0f6611841f083e507d63b840eecedd06ba21520d5c073020602b477180db01ae4284378872706ae059c3a58dc3024a1a5425c8933069e05f631d82cc82a301a40568ee3084a040c0798ee91cde0544770835507ca118442787b30f6206ac3cf83ce82a33ba40a88ed7021e39bc0348103015a3b8c0be8635107e1ecc31f81ab82064284880417d995e39bc0d7808f015a3b8c212810301e6003c85386ed0f5e4284393846102ce0f846e181ab00b612bc9334151811e01a40568ee302060a2432985811cdd039e0678edf00d23b9408180ad1dc6042c76b8e6f01ce3b8404a81511dd20a24329858082a33b840848caf015a3b8c772810302fa054476e417d884a00f41f18c5682a33b8473781af02163b5c0848caf015a3b8c0be8ed305060544371417d80ae3b840858ed7021232bc08180ad1dc60774128826b0a86162c0be8ee684a332bc1a08eb683bb02b477186ed0f1a054488f40e782163b5c0568ee3084a040c07980e70dda1bdc3c687b903ba1184233834f07c2215477440e79cde06bc0858ed700d202b47718425020603cc06f80e708c244d423383e11dce3ba40e28ed31026094485081dc838b4d9442a87250b620712128c0df06a208a67f88edc83bb040c0568ee302163b5c2338ee9021232bc41181518b324dfa073ce6f00d202b4771842502061ecc3d790a101ce217c00740e782163b5c0848caf015a3b8c06f82891dd2039c1ec834f1046166411440e7821232bc05680e71dc5033e0568ee31dca10940a881dd1dc20d8c0678d5d0212042c6578ed70512094477487b310aa1bc4073c40101cd033e77280ad1dc6109406786fd0e021bc43dc82511dae043c1298cae819f3b940a881dd1dc20d8c06b80cf195e043c76b8e6f05120a0c7748ed310aa0f84806874510ae143c75b8dc309de07d464740cf83ba3b8406780ad1dc6109408180f304a61bb437b87d30f7211841f08b3285df061c727425380e6040c17741dd815a3b8c212810303ba1ecc3d886f10f3e1bec1298ed70216043c6ae8caf05df0e8c3934253815a3b8c143828905063b6c7748ed304a635741f287451d6e07d41cd8edd00ba0bbc3b58e6e8737116c270839a85df037c06b835b00660eb480185bd0ee5094e76980ad1dc6042465782531dce1d4475b826b2021094e77480ad1dc608e4073c0e71db9077608180ad1dc603cc23083e507c6357476e810b1dae0a240ee4151815a3b8c772842502a23574084810b1dae09446578e6f015a3b8c08180f30746018c3d987af0de2003c000807a84a3040c0568ee308ce44d47748ee70b664dfa0a8c0ad1dc63b94212810301e6023c2618e0b00ca06e40a841dda26a3ba411c8ee682a31e7458187af09b611841f083e503b9040e0568ee301be040c0a88ee707820eec6578edd021e04241ad84bb1dae357473783ad098612dc77286570a7606bc705806504a20a248e88ee884a302b47718425011e03cc36f8b0307c20f9426d81dd8a9e3b820a8c103015a3b8c06f8151047216cc26184bb0eae49c47058ee5021e04245f5895300ca3b5c6ae8e6f01f21be400782830c9a3b4a0a8c10301be3ba40a88edd046a3f4a0c4c18f20e62db20a8c1511dca02b4771842701e60ef4657810f02123b5c6ae8e6f0ca60fac07c853b04a1054625d8103815a3b8c24b8edf075e014476e40f98e8a42ec75b40ad821a04446ae8caf02061e540568ee9022232bc737810d1aba044c76b80f301be037406b86ed0dde1bc437d8189098a05446e181dd01f2094c76e83bf1dce16cc3234253895e3f541ad823900b6170c2de88ad096e1d8a07cccaf00c600dc0478edf266e10bc1dc84af00b606d407c8ee71db63b4c1298eb7073a4562129c6d50b160f842a1824d014d077665780370a9612ec76f93370772016c773846d07c21d140538eb7049a094c2c585431da506260c482ef1dc2077431542ef815a3ba40c4928d24e1077673784c501e6044c76b810d1aba044465781030de61d04376806301860a1c1418edb1da60bbc0ee839d830e0e6e1818e4e85df044c76b82af1541054637786fb031e05444a485ed1d6e09342ec8ed283133b7c3768717020602b47748189085210bc770854b097e382c2f8839b1c9d0626376878d073a46845fa834f1dba3b841fa8854820704446578063021a357401b808f1cde044c76b80db01ae0d5c0b3874b1b86049426184bf1dbe10bc77281af0206062437686f10f1a06d407c91a1073a3b6c7698edd069e0bbc0fe805b0065040e0888caf1cde0d5c06d81671b86130c25c81250e9602b477480df01ae4cdc02d909d044e4602056c111195e04346ae803701e6040c2198ee50eb64cdc056807b086312fc1ab40ad8eb63b7c21884331dca044c76b8289022232bc031810d1aba023c73780f30dda02b43ce81a91c9d18ae25d8ee48867040c0898ed7051218ac0888caf00c604346ae8037011e39bc0798433035e312c85086f103564cdc57e81110747130c1ab41ab995e1c9c1ab84c307463b7a056c6ef0df61bb40818edd02263b5c1448111195e018c0868d5d006e023c73780f3015a06d43ce8edb0356382c3c183e71dc22fb40c185ed08591e0e0538253085b0c0c76940ad81b6037406b8431085a3b7c770936d09d6) (q (ReplayFast.packedGroup 6 0x60c0218d5d00a606647378e4f0352010476e80731dc604140ef873f0de22dac0848cae80e7010476e80431aba39bc0cc8e4f035200440c185350112003c7df8caf007a03f40ef873f0de201ec99b843708e2103448540418086357473781991c9e06a402981830022003c0208409259e01cc04fc76d195d01ce29a808901fa077c39f87410de201cc75b8d931dae232c485407393421024831826b02aa3b5c769842f0ea901060218d5d1cde066472781a90306004429a80891dc604140ef873f0de201040268caf092e43fa020c00f0082022c65740418086357473781991c9e06a400885350112060c771810503be1cfc37890ff00e60d6c0218d5d1cde066472781a9002214d404481831dc604140ef874100a6025c0d583c11dce12bc2a683a1169a1e8c0e18bb9008200ca021c011030614d40218edd009a32bc737809f1c9e02640da8ee302a2125c1ad87870741054607a80890e4e05443798ee50e8223120dace6f009a32bc07a80431dba00440c185350112003c257854b12163b9420381af259e0e340ef8edf0ad6161c39f84711dce05043f1843b0b3617ba04fc09f0022145c6bd41aba69e12ec24b40a58986125a021c04301ee39ba021c011001e06ac705910700860dbc0c185350112003c657892f1dc639bc05282b88357010c1b78011030614d4044800f097e3b944038caf125e3b8c73781af03be029639f873d0de21bec39380a5266e0f8496741678e4e03d48d94151820a022401b87270dde1bcc37d8741014a4ad431b83e10355048e082808922a21eca087ccaf0112454205fc00f07c20fac10f8d5c802339bc0079107021e02240088005017e25da008c00f220e32bc0088edd0112060c0918ee302a224bc6ae415182ce060c00780530332393c04881a915423f7c0828089001e32bc031803d16d62f5c37686f3065e1d040ef84510f3a0a0415782c71dad048e0078fbf195e03f40a88e4f024606d437687811fc611b423a87211dca10dc7708edf07c22d0a0dac0111dba3efc657803d0112043c03d412380223b747df8caf007a060c044812282a3004476e8fbf195e00f40c180890332048e6ae8123014a1bf4378810f0e4d048e00783e107ce2c5c34e8bdb1dc1043e0088edd001e059c99b8d351dc502b62ff82491dcd00460268011011211b41a28ee2802306d40878edf0022022465780ad1dc610241fa84071aba3b840a883b91dce136402d86a5024502b60878edf01120edc73780ad0d9e3b920dac0110b4e043c76f84d90112003c34691070ee632bc2be8ee707722622087c05b0022449c0878e4f036a055c08b81251c1607140eec55f164907160d8835b011249c45628ee11dca17c427081ee838715f4260877282af4c2c02d8157224d06d6008805b06b60e3c893851d194a004402d912706b61e1a020c6f30dfe03f4031809107c202240078eb7053201046c982391aba3b5c774840924d20b0c45782810e11043e008810e82af0d6c5ba82cc821f016c8938099024e0d6c3c3805b029901de3a7804307d613ea008c0771dc600441f0810e802301dc77184af1dba059c24a8089001e270c8838caf007a2dac37686ef0e2e1e144dd83791dbe004425d84c31dca14940ab8e0a82cf003c1de9107195d043e2578edd001e0fac6ae8149043d01de044800f021e12bc0b3918f12823b9438e8fbf266e01da0b3c10f001e10d423941519e221c9a087c3e1092a12bc76e8fbf195e003c737810f1a6a4cda087c0fd007a022403d86ed0dde1c5c3c289bb06f23b7c00884c3105a382a044c0891cdd04260078fde82070fac1864089820632bc0078088820701cc1ab84c300e60d5c08481c3021201cc218842f1dca06bc0b38dc306ae049407e80630e961a5425c8965021e357404b80531722025c76f82cd1fea1cbc8c2826f17a23b4c76b8edd266e040c409410f824a259425c86951c9e3b9407e8037030e393c1668b231fea18ec5e8836b1dba08fc770410980e610c42178ee5035e059c6e18357024a03f4031800f013206f446883df021e357404781090306074c6aa830309b60ca47698b030a520a3c3ea8ee90f6a45ac2208ee3092e3b841f28460821f02640cc8017065247ac10f4109897223440928073006e1a5404c8edf059a3fd402c8c8917a2461476e9337049a1e3c8d04103a142468207cc063035e109440986f121fd039e0288cae815b12ec0a88ede801f003c0738edf021235740e281dd1dba02b4771810f1dae040c07c8ee90ca62a8207cc069015a3b8c21183eb01f23b6c08180f304521c4429a84611fba1d3a07cce6f021e3b5c04781b50df203e2114c0ad1dc60fac21180690206136c1148e4f09d620147704229808602b477183eb1cde043c76b93cd050e386c76d41dd80a207160738edf001e39bc65780ad02a23b8a0d5ce4f1b7a3b82084c0ad1dc6003c0738edf021232bc7378151897e0b2470540e78976003e0568ee31dca003c067c53b1cdd02a625b8a24801f3b940678edf01ce3574737808f00d202b47718425020603cc06f80a9001e1ebc23083e107ca0fac1148ee0815305440568ee3084a040c0d58caf021e3b5c14382831db63b4c0e287b30f62428437d80a917ea3b82054c0ad1dc603cc06e81dd0e8a3adc911824d06060bbc05441dd87c20fac0ee41c5820602b477180f301be) (ReplayFast.packedGroup 6 0x61415780b910ba393c76b826704de04ac6aa84a1271a13b2034c281008e022c771853b020a06bc044800f00d23b5c03d908f0e7e43c40f1407b80222db46e140738502011c0528d5d00863b7402b800f052a0a3c76d8ed325aa099c208840f068501a60088dc30116011c771853b020a012c770842b00d211943d9908f16d901a60088dc30232022c0238ee30a7604140d78089055e078c39f908f10b1010e02380a51aba022c771853b00963b8404480430ecd011e03d8edd0116012c77080111b86011c6ae83e710ae1bf437d908f00d2039c76f404780f6011c76f809b01024cda023c04700963b84045842b035e025426180e71c163ffc03280730e11026e023808b035e012c770809d232a0ad2034c04700963b84045842b035e0254034809d0e0901e608c906c80e703f43b34047818a00446e1807b1dba011c0258ee1011201cc7058079195e130c76f9337019d01e60398e0b00f2018476b4079801e0a1c14182891db63b4c774809b22d501ce0088dc316da01e465780f900e501e67ff86f3002201e46e1407b8022370c03d8e0b16da3ffc379876d00f232ba03dc07b0176012c770808b085606bc04a80890eda32bc03180fd013e393c0de80bf1dce130c07a8edf09b60d546aa80c30dce0ad429a90a1074a16642fe86a501ef15ec23640f589863b7c3b6809f1c9e03d40258ee10eda32bc07e80630176022c21581af012a022437387050a6a1e7c3a983e108d903d60de80c38132003c14080f108763ba414a828f085a3b6a05fc3b909863b7a04fccaf0022370c0258ee10116138438f407b817e393c04c80f5037a027c0258ee1011600446e18089001e018c01c80fd00f61bb43c680c3050203c421b8bf51dbd03d60088dc30112382c3b68caf007203f403d86ed0e2e2db205fc08b00963b840088dc309c20adc04f40bb8022370c0c1818f0e363572045cee50976022c05d80a500e6125a05dcee5001e10e4635408b81163b92052c0111b86063c052409d81ee03f43b38d5c811712ec76f804b1dc200446e184bf17ea043c705404b80960274315404b8096357473780111b86063c052808b1dba011c04480f507c2291c657933702cd027673781af009635740088dc3031e029421a80f70112003c26180e71c161c640c486fb0a6a02fc237404b80960fec771808b1dba022404e86ed16d61d9a025ce6f01163b7404480f51dc6041405d841f087a10fc2208edf1dca042477483af035e14ec0ef8183009632bc7218123214902ee07a8ee31cde022c76e80111b8602ec25d84bf1dbe382c21183af2342043e8008b6c817739bc07a8ee3020a02240078ee5035e14ec08481df030602ea084c73b013b022c76e878d0e2e1d3c76f84bb01ce3b92045c0111b8602740458d5c819f3c4403d40a5826e00446e180cf0232382c0528137195e04240088dc3019e046c7278ee3007e02240b383e107ca3b841ae86a7021d033e77180fb0022370c01f8089026e32bc0678ee122ae4ad2067c0cf021104de02881099dc63b744a886fd0e26428404480111b8600fc09b80111b86046470584c30e9e3b7a073c0111b8602242618f291c1502760078401240a02741ae80c125d9033e0088dc301170224067808b0976130c7728e0b03722bfc7ff86f30e4e039a067c0cf1dc60fd407a40cf81ce033c76f81091c1612fc087cee51cde00446e1818f0a760542084c2c91cdd033e2258051092d022e25d8ee5001e022c2a784db019e177477140cf8022370c04484250986382c06785268117003c1f083f5080235740848e0b01160292084c0111b8602240dc8aff0e321bec42b8e6e81f300446e18119031e00fc044870f16d902ee05d801f07b103d621a800f08e102fe0088dc307c20fec42b8d5c81530f841f2838f00ae3572039c0811ab9010e5b5910d0841010621b8ffa807b053402c82cc80230104008803d00e6010c76e805b095e0d6c0ab9127169a145431181dd1ee9010e05f800f0022441c65780731aba00dc07a85350112010c771854b1cde3b940d780a91dc210ac1a983e701f2393c087866d02aa04243d04155865e3b8402083cd09b608840df8edb066a2c4476b410f81121cfc084c6f10f2903e60c3823e815300f40079107195e03e41df80a91dcd03e60448988808700f40079107195e010c212862a817f02fc771803d001e00448838caf09761344772842500863b7402d88b9224d02fe0078011007a10dc096890a80e7003c00880411e92087c313807312163b8a039c01109a200440078041043e14547a49107195e01cc76e8043084a3b942a68fe480e701cc0208053007a0d6c0ab8393022e04940938e0b1c9e07140e188ac80e700440078041043e3d24313803d220e32bc04490af04d602fc76b8ed312163b9473a8ee3084a39bc02180f91dba0f0425787a31dcd00f60078011220e32bc29a8edf007a3b8c24b84230202010c76e84af00e60f84230810f0f6502fe2a3854d231501ce0218edd0202010400885350112003c9028b4d1aba0d743938ee10dee0f94383403d807a3b74020871b1aba12bc02d80110a963b94737855101120aec606814d07ea393c2778ee1030e13844bc403d802239bc2a5800f220e32bc07e842f1dbe02241d9803d00f61bb43c691a0808701040088535011202fc5b5910d142d010600885350112))))) (q (q (q (ReplayFast.packedGroup 6 0x7d4021406780720b3400b81f500b2013401a8b230c2a1664349870d05e6309c1818399038e33642af85bf04921cbc8ce8f551e42338c6bb8e271e823d2c1bf8e59051203fc0478351036221fa01cc2cd002e07d4591813f1932015c01c40439646010a02bc2cd03ea2c8c02b8aef19121a542fe824917a20d941bf82d900962a7202bcaef0c29010e5e4889480730b3400b81f51646016464c8183009a001415280390bfe092410b872f19c635dc050824d078900e60028349054a00e41668211202100e601a802b0bfa21f46588452802f0b3402c804d006a2c8c00283051fee0c2c24d8017024e060c0a4804300ae0a9419682a900ce2dcc1cf803880cf17fc12480a119c635dc99883c480af0b3401a8b2305ae32242ff824922a63c2c7908d770eca02b2021c2cd006a084499f80e0806b2c8c0028061058243b43698035059e0b34099805904de09941088209060a0c2c14d85ff04920ca409380f51aee03cc0198f53069e010c02b822103062d841c68f41196606cc0c58103200e2e4a02bc2cd059e01645918209024e05e4612803d05b20bb47aa85d1182d010e167830b024e0b34104805914ae00f4041849a806b001416086d321da2c8c27f80f501f2042c01a830506160b94171896f00ce0b2c138804302d6015c6f0802f1b82090c20c85190b4d015e107820905962c8c438844f0826214c3574043800a0b041268b2321da1b4c27f80f9021600d44b785ff04920c1417182d701ea019c16585a900c207c4107820905ca0c2c06e82ab068a47cc05e827900860604612848c808716a40f8802f10a60f5c324804300ae02fc4158969116d02fe4e88213139d010e6f68d8f1d6a39140218832817b2c8c62e8bd080cf00141608b2321da1b4c27f80f9021600d44b782490bfe0c1417082e50616037407a806105a609f409386bb0c4e1924033922702961da426e8cf5082e0bb40844067800a1b4c59190ed09fe03e406e82c10216192401a827d0c4e0c2c169812712de09242ff830505c60b8417280f500c20e340878057032e05bc08d8cf51959015e1c6818b04ed00d627f800505822c8c1348265048e0b4c02b8307024e00d42ff85a10bfa0e2c02d856d0c22053201ac005058209a413282d300ae0c1c09380670da62c8c87684ff01f203743248247021603d41268061017a03f405f838d0246269401983d9032e00d40c58f6d1eb63a7c6be8cf71ee606b47b4412396460014160826904ca0b4c02b8307024e02f436984ff01ea43b407c810b048e03f405f838d00ce03743248061003e333448e83db07f2046c174861506ca072a08dc10f182e1a4c67a410f871a095c7b940bf800a0b0436980f5164643b407c810b04d2099412382d3024e02f407e806701ba19240309227090e309c1108197253a32141768ae1082e4bd4368860502be02fa07ec2d301fa14649b040fd81fa007c52b8ccc81fb336c12140bd93be0d1c5c7860c80cf175c1248c8713be0d1a02bc0050da62c8c87684ff01f20374160864904ca0b4c1238269021603cc07a82d700c20b9417082e3060603f403382491872277c4ae8347171e2b8420b8643075a29641e0805680cf0014160824d0da60184033810f023617342b2828d184e28ac121819707b213640c591dd1ed2271c05e411b80c2011c7328ed11a26391401d9294821f001436982c100ea277c4ae8347171e0eb420b810982be2a8a07ec2d3164617fc2d0857d00b62252033cc9f1cda019c6ab8eb51c9a3abc73b8e01011e109c0d8820305261d0a07cc329170103d636990ed022646fc5bb8cb681730c4c05c40e98be63b0a073c2fb0d1e0b548ce40cf9d4e3a7c1d98c9e819301d410884bc818b19fc34c881d1f4e18cc41286e5103e416c3f487df00f609047f7844707fa13c422f81eb0a4a2c4a061c16118f502fe4e48a2d03a249f45af40bd879627ba05dce590c9e3a4a05cc5090c421b82054c02d198102962318392813f1f6c572409da40e3bc4438409b82f2090411d830a811718bc28e86270191008e311804f004a139401140898896169203dc60f0c5e216a03cc13513fd011e023913880e703a414d406984ca0a6a031c2b1061e0cbc12682cd0582080461a86e88097012c00740579e02167c7bf404b982228da023c6310c5e2b72021cf731b1e0f9c7c5403982a6105c4308f2280231e2438a813a801f39bc044800f011606bc0238ee3014a041429d8d5d00863b7403183e1240a060c0ef873f013a022c0238ee30a7604140528d5d00863b74007806307c248140c18057017a025c0258ee10022370c1ad80a90722125428d819f00d2382c09c80390ecd01a60958479041618a2031c047014a357403480630ecd01a604580471dc614ec082804b1dc210ac0d780950022370c0448069214e1c148c190ad03060614727809d008e010c76e8ee3020a012c770808b085606bc04a80111b8602241ad807300f2382a039c00f008e02946ae80431dba015c05c824d012e04ac6aa803313aa0c0c0f3823d1da501a60218edd00d2382c03d809d01363ba414480731dad027602380a51aba3b7c04e8081092d02760258ee106aa428402389331dc5026e8bd86910b7a132433a407b808e02946ae80431dba015c04b808b1dc614ec08281af0a3e012c77080111b860224007873f0f66077c0f18fed0306) (ReplayFast.packedGroup 6 0x15c041820100862a6c550868f04322a744558cd3028a04fc113813307922a544c4800514fe13542458a99152e076c30140579542019c8dc805714ba018c5498043153629cc0028a7f01062a7c895862f1082416c12a858d15e1018e02b8a5d0086020c03391b914e61a1c0028a7f0d9a2a6c5a9823b0e162a7a02bc067237229cc0028a7f061e0ac412f8a9e8087001453f806700c646e45508a7300ae2a740428a5d00860c3c344408580ce020c031868d1156158c269804f02b20342031c0670106134c0028a7f010a084452e80630bae16242f98aa10f7e0f4460b82a080c722ac1068083013632640028a7f0422297403384d3152a2e3c549850500c62a8204dc21114ba019c26982fb09aa0f44550800514fe02143668d02810b019c33d833c8107021453980832372019a042c067067a001453f89f5010a2a640ea85030cf621ac0028a7f062e0b5c4fa808515320754188806715421a8c30b80571535021626a80668107020c0428a19153502161088b06810727d4033808501060cf2042c0050db629fa041c00514fe27d4611877700ce316453982fb020d019e55180671526001453f8a9f0c26020c4fa83111361020e0338a93153e184c5518141000a054c041820100a6207c3f487df153616d40218dcd1541020e0338a9f1546050403a8a9b0cfe3ab4913825680cf001455180671a5e297455080430109019e53f809b13ea0c440418a99154616d40338a9a81372a8c04d8627009e2a6c2d68c3900a620945508573153d026e52e8aa30086050455080858c36373454f40838a6a2a645518a7f114a22a44c481db010627d41888107060230e48649367055a11dc41386bf0fc21b746cc86550b45020e5518a7f1532076c4529233104e1f849308a9715422a7c0a08023018a2a6a033caa30ad60924864881f20b62a8430b8abb09a22a5427c8507152e27d404d8a9e80af157c2f980571a763b0458386231542297454984d509a62a6454a898908ae24b437a405794e61a1c5508057000a084453f804314ba0c5c58740578c5e2a7a029cc392191012e34782fb19a646e40a28047a2a603948c240398d960bec26b85e3059e00de1cc859480630e1428c8b69187d00ae0f882e304e5005e27181631bd20ef46ef4015801e0b4c2ff820d22b62c8c16784ff0afe2252007c017001e04fc0a28511002a347c01b4015802e003c0bc925d027e2c8c00282cb2026163402b80c0801f005c01a8005001e006c042805900a600540568835032e20dc0c582490aea027c56d4015802e122c007801b002e021401e84ff223a00747828059006e014c01a90750bfe092400a824b06060a8c77d84c30b9d00561828015062a29ac5368a6f0c5e2372007c017009a00d40028831001e02a401582cb00620a940a988611cf6332470b8165133500c600b8831001e02a40a6802b05962c8c00282270bfa0b6417680390062311c30a8b8f00960dec5348a8b00c62b7a01cc017001e02a4591883100561a5431d402b9646001401b82271241003e00b8831001e0b3427f80371e564a740154037859a13fc16b80388057003c16684ff05ae005c418804d006a2c8c61389d5181a0b845a0802b20ea17fc1248cdb006e09fc35d862709e500de27f82e3181a013401b8045032e2aca022c09d015e0f4c194403787c20a5c0cb89c71335003e12680171062136c026803516460b2c10882090bfe09246718f2101fe003c397826d1aee00dc0228c270066303452981171cb2389c0d881710e5a1bfc05d80a2808b005c0028ccd190a00ee26886d0801f0b2c7908b23060a0c2c7858127050600cc375800f03da08f43ac874d044616640238536802f04cc002801709fe0b2c01d8693008a175c2ff807500ce02f40418ae715222b2c5608dc90cf613e43e087c30dca2b9472e877114de013c55940bd8abe337c2cb836c80cf005c02285ff007613fc2539074808b005c27f803b0d260b2c0268133006a2c8c022929d1e5641d433a8c27134a336c12482ff0106126c12280670c4e02b413f80af017a0b8464e40bd8d26086c19483ab0b9e430c090406784ae15bc0cb82c51ed1011600b84ff00761a4c16580670492120c0224067825219cc5918e5b08c6348a022c0050266020c0948673002e13fc01d86930596013401a8b230516019c02284e7015a095c2b78f69058a2bbc4d28196815b189c482832704fd0116022886080cf33540338f2c81072a5c55190071529019e1d98d391e6101160e79233103e1ef429580450562031c56484f9157d01165318dc914c1010e5508a3514fd00ee00b84ff05ae0b2c01cc04d0ad200ae01a802b049217f4002803900762b7456f837715a900ee00280350bfa00ac124803909320b643408699103e207482d8fa7008e3b4401d8fe7153d00ee3408699104a1fcc79a8d131e060a1401d819d089a011201cc2d90b72105c201824d1da2344c781825b02d2080a015c5fd0ad601d45708aa315ce105c16c85e11e6a3b446898f03050a257a00bc04d000a0b3402c80170072010c152802b181a019c108836c80cf17fc124872f017602844b9402b859a005c0fa8059164629e401582cd002e07d40028043007208ec16e815304222b2c5038adb15ca105c2ba84fd034d010e01c82cd002e07d4591804314a6049402b8a788087019c1668059002e)) (q (ReplayFast.packedGroup 6 0x66241929d0d2a03f47fa80e509a613441c880350966050c31d8ff901ae11bc31d8019059617fc0674087819225ec2e28548806b120c94e80fd0d2a1aec01a81430c7602642fa83a8806b143428d848301ca134408180fd09a6021c19880ff006a4c5a043c087012e383c113900502ba3394084c5b70211040e24180e501fa4d5c08184d30b5e42ec16782e702130924083c1f1009d040e02c8143066100ee269803a81ff1a540ae84cd06060bda07ec2d309a6003a07ccf711f1a0ef468840e5a4ae4d5c31282110fe2314a070c01b00ba3b147248180819f06cc02140c9827a0452063c82100a5031616580bf891e17242fb40bd81ba439a05dc4590b4502be2c58924815b015c7e58640813f02b4021409d813a027a056cfcb0319027e4ba899d03aa268a04ec2db15f22822045d315091101ee10891b8809f02b404e809f011602bc027899300f6265c2ad81c10049027604f808b132202b4057851d009e264c02b861707a213dc0a4898f05a60b3c2428bd309a61fb44cd8825013902e62f380428117022c057804f132602b43658b5c8117013c4c989970ab602bc02b8617015a266c2f2908b0cfe022c2a4824f130502be02b898b0176265c05789910172135c03d804f1326185c33c86e10fd626345de8042815f01ec027899300ae262c28080bb09a602bc4c640b9817202ee027899300ae185c056807b0cf2266c2f290c9103e20843f487f516aa13d4282898f131a05242428b6117a60b4a05cc50509ae2632056c04f1326015c0568205131a01ec057c397008502b64b9807b009e264c02180ad0bd219fc02b8617172e13444c840ad933600144c38973009e264c02b8617008619e43db84d7132101ee03d809f8086013c4c985e700ad01ee0278993008600144c3807b09a626341ba86b30d62496c420809f040215e43f787c3015a334c4c2908d1b0102b6027899306ea33e204fc04f1326010c0028987062225cc03d84d3131a0dd418789830d660b4c8dc81330b1a265c381847b131d01ee0028987061e260c188897300861ac40278993133617a425a90c9131e207c3f487bd0462263428d922716c2120c5e9404f809e01ec002898706220c3c4b989830a2e18942c992630029013e03d84d1000a2634027898b0a0a015c04f899b0cf616d431e8043028214b2027c997013e266c0a0807b015a015c8458abb0426237410282ab062a013c6c8863c815b03244cd409f89aa01ee03d80ad015e02e44b9809f00ae264402185f30bae263433d83d1017611642aa8994813f0c4404f40b980ae264403d80af008611642f98995015a175c1e889970ec218b42ae881515e61f841e3853d0a3e220c290898e815f02bc05c804f004902e602b80b90177183c4cb40b992e6015c056898d0cf6264405c89870f6e010a05cd3a700f502be4c88057015a263433d807b131611ac30c80af12e632a49d38986815f02bc3128024815f262c056898d00862644432924d0db2263c28880af0a3e14e4276934322ce2e42057c991015a263402b898b00861b644c7846b249a0f442ea89950abe4d0c20540ad89a601ea04fc005130d027681390c90d0630e44c2407b9336264402b80430bd6116403d899680cf0a740674057800a2a3c018805714f500c6002806715ce134c0338ae705f60b3c547806715ce1a3c17d803115a2232404e86ad154226640ed809f059a028e6628358813f01342fc828b046a034a04ec133157e2a3c0338ae705f600c456888c90d6e1ae48dc80590d4a2a8485d899903b6180c564848b013a049c644853103f244e429b409d963249ec8ae84bf09760dac2c88e7301a5026e1828307059e0b340fa92f502fe0164612406780ce001454740678d2e00c4568832f0da2015c53d8053104e1f84033899903b649842bd8ac9163214440bc84f280cf1a5c0334077875e01da042c35f0949018e18780628107159c428406d8abe1172031c61b244900c64cc806309aa00c2033c0311331018e03184d515cd018e0318067157e431480382591591019e5b0806380c629ec0028a8f00af015c4cc406380ce018c2688abf05f62b9c03684f9159207340118ad880db30e40028a8f14da0c3c2e98aba80cf0014547806314da0c3c2688abf15622f8c28282fb064a2b9a031c2fb15ce16d417d8ae71872134455f8ad900c62cd4558406395b20bec5738c390cfe48cc40f87e920b62b8c24c853e80632b9c5028031157e04d4919881f0fd2018c56c85ad18722b8c24c87df184608045db8a8e80632b9c0188ad90b5a014c40f87e9187219fc5028ae309321f7c1008bb709a22a3c3948ad080632b9c91985b514da051c10682150cee2814464882101722ac43118385006201b401783d50d3d018e50285070b6a050468b85d3029d015e02b81db00c62b4202bc06315a214d402b8abf00ce147c2908ac909be281462c8779104248cc2698ae680cf0c5c34387750d66127a031c32f05ae13540a98ae680af0c5c343867b092a231c4618ad107a2076c24f851f0a422b24245805711ae281409a84690622316463b89e30eee1df41f487330fc206445584057862e1a1c24f85250a461eec3e287bd1f4e1dfc3ee8d8106764cf42a2828918c1010e03384d50106019c02184d3131229cc343800514fe1b3454c83d103b6127c28f852111ae2a5a021c06705f6) (q (ReplayFast.packedGroup 6 0x255418881d50a06029e90d87310e721cdc7d387e50efa1b0c2ac85408133143c466862724c637e427683d500ca023404986610cce19f434286871176020403683d1012e18bc1c04097919a000c44b895511ca486c32d87391942258203bc50f0006233431392631bf213b41ea8065011a025403b867d0d0a1a1c35f88bb010201b41e886c5112e25540ea8ec7243501b60368c0e81032334001808d0622222466991b900b2089a032c8cd0006023404a8093113625644b68b7f0622140c39a8c670ffe259c305820b00c901de28784ed1bf22334001862724c601c444b895524361ce43f2891701762202038c3d5119a143c3139263012a024c3078607198618bc82d8315101e275403688cd0c4e498c05a808f00e210741c48e73186501c622583f70cba0cd46ac406d816a189c2878ec5070e15dc1314003919a001426a800280d70c5c0488095126e431c5a54061862e238a001c003004900d6047809312da018c47b401f8c12198c35a401385f63512001c0031772000c2bd8035011e024c00983030d52358a009cf5102ea00d403080030af6007c23e8a5700b6004a00fc01f07ea34141d3401f80e202540478093263e359444c82450606430c6bc8d8b1fae01da001c06d006a023c00f800300c2024404a80931aca22641818d79010206946a984f50a3602646c3809710d221dc437887311020ccc309806a8133024404a808f01261b046c5843b1b0a14ec4798923127e255419986131109020601a808f012a22640498d65060635e40b980610101025e04a808f02c212fc69f401f80da007a040c08f012a024c6b291190a66362c03bc6c11b0d007e01a8899012a023c0498d6502ea0914123808d134a023c04a808d003e089423f836711760b646bf82331ac101b60308d0507b9018601a851102f2068201ac061006a01b405b8091012a024c03b893f012e255203bc0950132247c5ef892680db024404a8959129624dc3e687cf0ffe211c183830b062a09ac68a86c700cb01b445d403580c202c405b8511011a197c279803509223ae42c6406182f202dc032851f09a6020403b809912da252c49c83ed00c102660488095011e192c01e87a71616251a040c091124625544ac80d5127d01960328091012a024c040895512b224fc04bc60710021f3c908808789a62ada040c0b700ee1a340408947007a252a040c175016202340488095012624dc29087cd1e2a1eac3ff826b0606091c4988d1516562e441b080d080cb02dc032826b02f206dc1ed83dd01de0da475c832c80ef0254495892717be05e448f406583320b4a030c90d1202245c01e8aa080930ecc021403f8a061404446403d812a023c049864b247e181a013c027005e0f0c0e4403180622b848dc8cd300b21a3c17d8323164600fc02482090c2a0bd4178812500662f449b783650b2a1adc35c803d0dae01941858481033209ec07a806080cb09ac18181a080c3171c5f48b98807b00c4570804900321a3c8dc820919a60bec30a82f5024a00f2024c03f00622b848dc8cd300b21a3c10b8543230a40546ee891b1062088201fc03115c246e417d8b23014500c60308a69007e014c414877f061e00c418a8065066d00c601f804900ea0804029881f0eba0c1411d880900610196158803080c316d4024cad515ba014c33f8c19006100fe1918a8a804303342d68053103e1fa461c867f0042187c34b9357007e155c1b78fc10402065c00780ca807f30e42659356804309342b585ad0d2a00845db82f919f60dc2010c5ad004200fc18789f30d2e16b401f830f0da230e42b5857b009100fe61c83d10c3e2aea010c5ad0c3e00841898c3904022aec0c18503176e3f2c543805310521dfc16f8056804316b461c83130c3e31d428190c9103e1fa43ef8ace800f00641808007010200642688086800f001c04b8081003230c42688021153628a401f85ad0c3a0af2010c4d11a9a020400c824d08da3a3c0108e8b023a0a4474440219d1e03ec04780771d1202ac8ed86f9220e130c25d806104c237dc7488e7b1d0e0194010407786b63b6201fc5ad1739001e00c808109a20c040438daf012e35340038e8b00ee3a341aa803f049a11b474780fb07ca029c37e90a112662df453a4077803202042688099010e0c0404b80071d16353424a8f571d1201dc75e8e8e81330c0449d8eed13c9001e2688019049a130c25d8de71bee3a440dc8daf023235340478e8d0856001c8c780f3022609840888e7b1d0e2454143906c800f3a346fb8e91037236bc08c80651a9a00fc0038e8f01f61f5c1f28281014e1bf48478aff02b60c7418d876e800f255c6d78e8f1d22353472380071d19025e0408019012e087c1308099060a09ac166409980320c0204bc019133d020628d881702920014040408b869a19ba040c0190a36134c18088d1034a020448a804e810f16b4064403b9dfe3bbc1df8cb4806b3bc40194019803203f40728695090612c4045801901fa0394269800526ae155c26880350402177c2fd80871d2500d600284830d2a039407e801909a612c42689357082a0d9c7fa8dfb0aae080485d82cb0e5624ec2ef85fb010e019c7558a9b156a322c153401981fa083c34a8019161200d4081815d05ee189c28c85f712c600ea01ac0190c4e1464241929d0d2a03f47fa8b5b1ff2035c18c81fb1145) (ReplayFast.packedGroup 6 0xb8400882fb05ae0eac01580310cb200d40078001805e000465c40358bc2015a000c00101f231b468981b902320a4c8448105193d00be00083c1077a040407c8ef31ee6005c6ef81b9052640ea015c03b088a110c21e82d7075600c432c802f00563db42ce8f6e805f343c2ce8d0c80570efc07c8f8f1f0e00ac78b83031cc6047c9b990e9177d00ae14981ed0c0243d2011c695098612dc17b8023075a03bc1904011a3860044011c4c31a72170477d4011802210dc5918328803f0c54011401395a6157c10b4011948e470c00682fb0022004c247815d008241d477d8315003e031412480238056013a009c0d72386004c25b8226803f003c1694013801a004c10780d719120b2c06d80dd05f61a5425b91cd01c2313c26c4013821a291c00682fb001e017a008c4ab23850036006801123862c8c05f822d0b8200cc7d68fb31c09004634a91c3164602fc71784c902fa0b3a006cb7d0366003400885f9075a038c05191b8802306cc2db85bb099238ba006c1b30d2a00142fe85ff0abe16ec45c89cd05822c8c0f087870e462182004c07d16d1000e136854280030004001881e8003004400040038f5200240098003124e187404a808f122e0dcc1f7845512d9000e0048001001a0cbc001815280270024000800d065e054c001896d0002003419781530d2e023c0498053103e1ccc3ae806311b6189c00989550da2486c7e3889680270004006832f02a602440498053103e023c3ae806311b61f2404a8013112e036401740138012185c000800d065e054c029881f1846007a004c001001a0cbc0a9800912c2014c40f875d006a16d446d40098002003419781530012031c3fe40098002003419781530012008c000800d065e054c00988bb011a024404a809312ce24ac03a861300a6182440f866b0f923ed44a5820720e9008e000800d065e054c00988bb012202544b38053103e1f2483a80231296484458f8938804700040468023092612443914013812a024c3054011a04e19fc000400d800a2282004c001012a024c63880528007014c90f925e8003001445080030002002418888cd0122023c43381d1001a233c62c87770e66486c0c988d90a0e135c469400d8002000c466800d09aa2362006c0010006233417d886700120744188808d0122025490d87310e6e40843be89370672235418a809b2139000e004800303a2218a001c00906222334048808f0006486c0c988b50a0e0042001c7370efa000c44e8c590011000e0048311000223340018005011a024404780930d1e015c158806305821d7c3bd8337062a0bec72982f305e2026c6aa40098006221a000c00d001223340098001010e24fc00288f30622024404a808f08f6160c0e8887a8023135c4584001919a1b2c009800901220254049801110021f3c01c8001007a13f4908803f06222214633860f12cd00fe466800509a623ba01ec009000a025404988f112860c4463384f50a123f9448f40018012004c46686cb002220043e780390f5a200c39c87ff000a00f4478894b00021a6c48f403d8012004c466801110021f3c01c87f9000a024404a84fd242213a433284d711de24e4188860f105d004646680090122025404980110072181c4a584d7242224e201cc091012a00be4a39211003f134449a4011812a024c8108011003e181c68a401f8012001447b894712c20c4427e874912d9004681088cd0d9600240028625002223dc4a3896d062213f435e869b0a26249c49a867b0fcd004646680950126182c00840138006025404980130f9a1ffc44b86071135004e46680090006224404880952422134c447400d8012000c0028091012a00344458891126e01ac3e688890ffe2334001807b1126497c44b400d801200140488095001a0c4447889370f9a1ffc47b88cd000a0254049925f0c1623d4008c0e9117500362818009000a024404a808f001a23c449b87d10e72064c0e98868801b140c00488cd01220254049921b03aa1cc439b90210efa24dc006807b1286319c4a3400d80c20ce2004c003002600bc022801f117e000c04a80930c0e200c40087ff0e721eb4422912b0072221c000c60f001a00240008091012a023c04983110a12068c0dd83f118ce06540c9845503a200441be4039919a000c49188e10d96142c9d68038803f00fc032860f007a007c4464065912e249c90d920f12610116017801312da011449588cd00ca000c04a80931136256418885090a16319c9d6896680cb1b2c4ac4045800600fc022889b003f0254049831124361cd439c87ff003d0116309892a805f004c00288f711da23ec00280031116142430988cd012a023c0498607007a200447987ad0d96142c1f883f3275a115443a4013800a228424588cd0a1e189c9318095012601c400980770cc2199c34286871176020401784d3253a0f444728da911cd00be038801300ee1a1c34288bb010219f43338661119a143c3139263011a0254049806500da0f446d4809680272334002808d0122023c016801b005e05fc1848ea517e60114009407780e2147c466850f0c4e498c03b84d307a101de0018095012601dc44d895912da2dfc032831103aa1ce463387e512ce02242a04077812a024c03b82fd0c0d01de44b8955062207540534071919a143c001862724c637e427683d500ca01dc04c8071112e)))) (q (q (ReplayFast.packedGroup 6 0x1a2a011c00f0d560b3c16686a51646008c01488c1005701640cd9015045500a600786ab059a1a840bb4023804617e2013c673094e3362011c00f0d560b3416780590d421a942c4857f0d7a19d42518cd88043083c1ff401d895e02ba00cc1f101160d2c32b8056802b327c74f80491d4d00466dc8dbb0ca236b2003c4d30022005400e8005000e00442698001000a17fc01482c109fe3c82003c01109a6001c26880208023134c00084ff059e134c25680010046188c1c2802710162e3c5a3801909fe3d2c7a0801100863efc7a940198046009c1c28f6b09a60062013c02b0afe008c6e884d300b208441068013004d00ae26985db0047134c002814900021344236802b060200c4747400380aa000a006cb230c4e147405b8d4902de008c00680051ec9006600c82490abe00ba020c04b0082011464f404b992e00fc753404784c208dc23a40198032015a021c3af008501161da804280830edc021403f8782010a01ec3b9008500ee1dd804280730ec40214037877e010a00bc55f002d00d60338042806707c464f833f1aad005600a8ada80630054064402f802a2b82015c01502d900a600a8860804f17f466b402380fe15c4019400f800a0004007899e80431b4458440118086163c0d980110ac2157c8e1401f8b8e010a00ec0b900ad00662f08042802f2c8c16782cd158e0a3402c80030ce10056002800102a500361b083828013013c021808b03e206341e083b501863192000c043002a000417d800e800326e400b801500120004002800d0032242c090918d24ae157c16083950c7a25940f44019801a005416989b905f60024000801d0bfe000400480171372003400a86950242152c00c843b0c920aa41518304803b157c2c48b310242191411790c2801b002400a82fb002e0b4c4dc8001001a17f4090854b19ca2c8c644400d802a0bec006869505a626e42fd801d03e607dc4b2801f05ed007600a82d3002e26e4004800105f617ec0908551003a085c02a8c470d2a08742248414803b005416980171372002400082fb0bf60484485854b19ca0824313826d04ea35ac10e91f31bc100662e785cb05ce2e6a00bc01505f60024000800509b202cc00c9357002e0b4c026801d00ce0acc23681d90bfd007606480750041005e00284d9016642ec16581d708da0484159857f00410056004800116fa034c00b8023003a008c004800116fa135400a4023859e008c1668059001200045be85c70d2a009c014846d03fe1b5c9b780c080531a540234027814607fc2364023802e00147e58023003b2df400480010b8e430c00e4023800200245be85c7059e154c00a85e309ae00da00ecb7d001200042e382cd059e242c2c4837f0bc619140064017801200045be85c701ba03bc00b80bd121604b4238800900022df42e385530d3630a426b8014802f03bc06e800900022df42e3847501de0374004800116fa171c485812d08e200240008b7d0b8e154c8b7804b002b17fc12480119e82304c7a54009802200040048693002e007417d82e7002a4e5a00ec55f0d2641d416783610952337c5918786802f002434980110002005c00e802305a2016c092802b0515008e0118016803b0074011c2fb0bfd007602e869306c202bc2d580271dee007401940178012000400880830d260d8401482e716620e8400b80230032249200bc673002d00a61d082ce801300bc00484d301cd002600782d3005e004401882eb124a00740148209001212c2014c05d005100c600782ce805f0144008802f0062003c00889650b0a0b4a018c00105f6178c2e88c7d024a334a017c5fd0b1646e200bc31f05a50046008801705f60052015c4a906610086064809d004225ea011c3611d860b4c1458ed9184e189c3f84017802e2fc400b801100020a6459182d305f61a5426c805b0456133c2a6828b0d361f2a00bc695002e161433a801716462baa00bc01700220bec1658022805302148c240238bbe07940288106802f017400b919d002e0044000801900ba0bec10b85ff0105007602e800500521f6410b86271145005e2c280010b162cc411785cb002e038c32440178b0a2bb2008c0111c5e2c8c166822d0d2601bc00b80a30b4d005e1c580268023494416690470d2a0bd2006cc390a5d0006000835b0d2a004400b800d01d63c14054812f024e05d433a82d30b0a22f200bc0110046005c222802d003a2c8c1ad825d00560bb49ab88f903ee07f4913841a805700b400e80a52155008e1ad8b230d2a00548dc8cd303ee229c3d14017805a0074591835b075a3cac1168483099238bc855839305f60054231401186b61a5400b80df075a004410484e6802300640068011073e19a200bc35b0d2a005c076832b1bba05ec123800c802f0d6c0118b2300a21a5400b8305061600ac16782d324ae1b241718bd1025e0424258402b86b6003c011cb2305f6334c03d80c1078628aa00bc35b16461a54123824501e2003400d80110cea005c17d8cd319320f0c52981c70939005e1ad8695048e0034008800f05a6495c1d584b080232c8c004812924ae19a2006cb2300662f44619400180020d9c59440019372003401180110056037c1d684b7097608d48e8839f05c20b8c17d82d7001e092427180f9009e005c6868425000100ae00682fb002a008c5918329088a110c20f800d05c6) (q (ReplayFast.packedGroup 4 0x147e5868d00220b4c0038017051626e400080130536131c3a382c10016095c74f8c95007e3a6a009c00f1a72001400184d50d1a0d9400985bd075600440038be5000202b423a846d008e0374086830511d6092a00bc00f1a7200443468365000613540028b230abe158c009c3ad270a470c36980ac8023003c00b868d06ca2c8c16580110042004c1d5928d000a000414f80dd00e6003c00184d5004a001423a80ac8027003c00b868d06ca2c8c00882cb0042000c4dc8001000a0a941d691c3057e00640274011801e005c165800309aa000400282a5091e04c40ba801101be10dc22280730159004600780170d1a00b41b28b2300362e1c1658001000a123c26a83ad23a2157c009824d003e007400880470609004600780050006135400082a5091e0b2c0988175000e26e4397846d07c23f2c0198057009e02e400880791571007e002800100d1007600780050006135400082a5091e04c40ba80ac802f003c001800500022c8c16682cf0d1a13541b284b70c7604fc0938bf301da43b442583ad23a202b2001c00f0d560b3416780590d4200745918005000226e40118003004e19d42db8ac7002e007c606890b0053212c5f94003801e008c2f986ab059a0b3c35086a5000a00041a48b23051a19d401586bd00060cb418282a91a72) (ReplayFast.packedGroup 3 0xa944dc804f09aa0044009868d001a005c67b400d801a003c00c8045000a000c00584d300020a944dc804f09aa0044009868d002e33ca00cc00f000a000c00584d300020a944dc804f09aa0044009868d19de005e1b086a90af600561c691c5169a456a006c00f09aa11b400680248027004c0078015007600e467e86a901ed00560078d0100861aa407b8d0c8027003c1b78037009218e40b280148023013c4dc8001000a0a9400580030142004482e8039006e3372008c00f059a1a342698b2306c21e1c492400b8016003c25b8d3900220b4c3468365164600140008cbf051a4ba418282370759002e007800309aa))) (q (ReplayFast.packedGroup 2 0xc26a8011001a002c00289b9013d004e006800b0006001400082a51372013c7e580a10082326c01e8ea28023003c26a846c801b003c0058003000a000415289b9009e13540088013001a005c00a89c7007a495200bc00f00221354354857a802b003c34684d306c20052006c00f000a000c00584d30002) (q (ReplayFast.packedGroup 1 0x54004805b000d005620384050d79001e007868d054a001c0138c0d145e133a009c00f09aa001c006800500020b34167801300b230340144011801e) (ReplayFast.packedGroup 0 0xf002200340058003000a000426a82a513723f2c00986a9006a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35660 : (runProg 6 (evenMask 217) (s35660,get4 s35660 0) p35660).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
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
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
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
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h63 h64 h76 h80 h84 h90 h93 h94 h100 h107 h108 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u29 := (R u93 Z1447 93)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s35660 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3808,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z864,(R (R Z4916 u20 20) u84 84),Z864,Z864⟩,⟨Z1957,(R (R Z5783 u117 117) u120 120),Z1957,Z1957⟩,⟨Z2735,(R Z7200 u80 80),Z2735,Z2735⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4035 u76 76) u117 117),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1129,(R (R Z5116 u20 20) u84 84),Z1129,Z1129⟩,⟨(R u57 Z2100 57),Z6762,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3020 57),(R Z7439 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4471 u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5245,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u62 Z2362 62),Z6867,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3380,Z7626,Z3380,Z3380⟩⟩,⟨⟨Z647,(R Z4749 u76 76),Z647,Z647⟩,⟨Z1744,(R Z5634 u117 117),Z1744,Z1744⟩,⟨Z2592,Z7017,Z2592,Z2592⟩,⟨Z3620,Z7830,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3860,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z938 u20 20),Z4986,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u7 Z1981 7),(R (R Z5863 u117 117) u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 Z2792 62),(R Z7249 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z267,(R (R Z4139 u20 20) u84 84),Z267,Z267⟩,⟨(R u71 Z1169 71),(R (R (R (R Z5135 u20 20) u84 84) u100 100) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2162 u44 44),(R Z6792 u80 80),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u108 Z3105 108),(R Z7467 u80 80),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u1 Z401 1),Z4526,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1574 u29 29),Z5275,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u63 Z2404 63),Z6890,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3430,(R Z7695 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z4774 u76 76),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R Z1789 u43 43),(R Z5665 u100 100),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2629,Z7060,Z2629,Z2629⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3882,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1047 u29 29),(R Z5032 u117 117),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u71 Z2019 71),Z6717,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2848,Z7285,Z2848,Z2848⟩⟩,⟨⟨Z298,(R (R (R Z4176 u20 20) u84 84) u117 117),Z298,Z298⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5155 u20 20) u84 84),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u108 (R u107 Z2223 107) 108),Z6821,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨(R u63 Z3231 63),(R Z7524 u28 28),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z473,Z4626,Z473,Z473⟩,⟨Z1639,Z5467,Z1639,Z1639⟩,⟨(R Z2478 u64 64),Z6912,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3472,(R Z7746 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4841 u76 76) u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1837,(R (R (R Z5702 u100 100) u117 117) u120 120),Z1837,Z1837⟩,⟨Z2655,Z7092,Z2655,Z2655⟩,Z3712⟩⟩,⟨⟨⟨Z88,(R (R (R Z3978 u20 20) u76 76) u84 84),Z88,Z88⟩,⟨Z1101,(R (R Z5063 u20 20) u84 84),Z1101,Z1101⟩,⟨Z2052,Z6739,Z2052,Z2052⟩,⟨(R u57 Z2933 57),Z7381,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4327,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1372,(R (R Z5185 u20 20) u84 84),Z1372,Z1372⟩,⟨Z2310,(R Z6845 u28 28),Z2310,Z2310⟩,⟨Z3327,(R Z7591 u28 28),Z3327,Z3327⟩⟩,⟨⟨Z547,(R Z4679 u117 117),Z547,Z547⟩,⟨(R u65 Z1695 65),Z5600,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2541 121),Z6965,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3534,Z7789,Z3534,Z3534⟩⟩,⟨⟨Z782,(R Z4884 u76 76),Z782,Z782⟩,⟨Z1924,Z5741,Z1924,Z1924⟩,⟨Z2672,Z7153,Z2672,Z2672⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3824,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u90 Z895 90),Z4924,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1963,(R Z5824 u117 117),Z1963,Z1963⟩,⟨(R Z2744 u61 61),Z7210,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z4063,(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R u7 Z1139 7),(R (R Z5121 u20 20) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2119 121),Z6772,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3033 57),(R (R Z7445 u28 28) u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4476 u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R Z5255 u100 100) u120 120),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u62 Z2368 62),Z6872,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3386,(R Z7645 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z655,(R (R (R (R Z4756 u20 20) u76 76) u84 84) u100 100),Z655,Z655⟩,⟨Z1757,Z5641,Z1757,Z1757⟩,⟨Z2599,Z7025,Z2599,Z2599⟩,⟨Z3637,Z7840,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3864,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z943,(R Z4991 u100 100),Z943,Z943⟩,⟨(R u7 Z1990 7),Z5957,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2821 u117 117) u120 120),Z7265,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨Z271,(R (R (R Z4143 u20 20) u84 84) u100 100),Z271,Z271⟩,⟨(R u71 Z1175 71),(R (R Z5141 u20 20) u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2171,Z6801,Z2171,Z2171⟩,⟨(R u108 Z3116 108),(R Z7474 u80 80),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4542 u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u93 Z1590 93),Z5290,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2423 u43 43),Z6894,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3443,Z7707,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4781 u76 76) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u107 Z1805 107),(R Z5680 u100 100),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2635,(R Z7068 u80 80),Z2635,Z2635⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3886,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1060 93),(R Z5038 u117 117),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z2024,Z6723,Z2024,Z2024⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z7299 u80 80),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4180 u20 20) u84 84) u120 120),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R Z5169 u20 20) u84 84) u120 120),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u107 Z2230 107),(R Z6829 u28 28),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7544,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u90 Z485 90),(R Z4638 u120 120),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R (R Z1655 u80 80) u94 94),Z5481,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨Z2482,Z6925,Z2482,Z2482⟩,⟨Z3498,(R Z7751 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z4847 u76 76) u100 100),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1874,Z5710,Z1874,Z1874⟩,⟨Z2659,Z7104,Z2659,Z2659⟩,Z3735⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3999 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1106,(R (R Z5068 u20 20) u84 84),Z1106,Z1106⟩,⟨Z2058,Z6743,Z2058,Z2058⟩,⟨(R u57 Z2940 57),(R Z7404 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4422 u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1376,Z5212,Z1376,Z1376⟩,⟨(R Z2320 u61 61),Z6853,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3339,(R Z7596 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4702,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u65 Z1703 65),Z5609,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2556 u117 117),Z6984,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3550,Z7806,Z3550,Z3550⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4890 u76 76) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1936,Z5761,Z1936,Z1936⟩,⟨Z2680,Z7165,Z2680,Z2680⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3829,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u90 Z908 90),Z4930,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1969,(R Z5835 u120 120),Z1969,Z1969⟩,⟨(R u62 Z2777 62),Z7222,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4091,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1146 7),(R (R Z5125 u20 20) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2126 121),(R Z6782 u80 80),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R (R Z7450 u28 28) u80 80),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4491 u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u62 Z1516 62),(R Z5264 u117 117),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u126 Z2384 126),Z6881,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3413,Z7668,Z3413,Z3413⟩⟩,⟨⟨Z675,(R (R (R Z4761 u20 20) u76 76) u84 84),Z675,Z675⟩,⟨(R Z1761 u100 100),(R Z5650 u120 120),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R Z2608 u122 122),Z7042,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3645,Z7852,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3874,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z964 u84 84),(R Z5008 u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1996 7),(R (R Z6309 u28 28) u80 80),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u63 Z2830 63),Z7270,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z290,(R (R Z4151 u20 20) u84 84),Z290,Z290⟩,⟨Z1197,(R (R (R Z5145 u20 20) u84 84) u120 120),Z1197,Z1197⟩,⟨Z2180,Z6810,Z2180,Z2180⟩,⟨(R u62 Z3192 62),(R Z7482 u80 80),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R Z436 u89 89),Z4570,(R Z436 u89 89),(R Z436 u89 89)⟩,⟨Z1608,Z5301,Z1608,Z1608⟩,⟨(R u107 Z2438 107),Z6899,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3451,Z7716,Z3451,Z3451⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4809 u76 76) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1821,(R Z5685 u100 100),Z1821,Z1821⟩,⟨Z2644,(R Z7074 u80 80),Z2644,Z2644⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3915,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1078,(R Z5043 u117 117),Z1078,Z1078⟩,⟨Z2038,Z6729,Z2038,Z2038⟩,⟨Z2885,Z7325,Z2885,Z2885⟩⟩,⟨⟨(R u7 Z315 7),Z4210,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R (R Z5175 u20 20) u84 84) u120 120),(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R u90 (R Z1338 u89 89) 90) u122 122)⟩,⟨(R u108 (R u107 Z2269 107) 108),Z6834,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨(R (R Z3315 u120 120) u127 127),Z7566,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z496,Z4650,Z496,Z496⟩,⟨(R u1 Z1663 1),(R Z5495 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u108 Z2491 108),(R Z6939 u80 80),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3505,(R Z7760 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z770,(R (R Z4856 u76 76) u120 120),Z770,Z770⟩,⟨Z1897,Z5726,Z1897,Z1897⟩,⟨Z2663,(R Z7130 u28 28),Z2663,Z2663⟩,Z3741⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4010 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1115,(R (R Z5089 u20 20) u84 84),Z1115,Z1115⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z6749 u80 80),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u121 Z2956 121),(R Z7415 u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4439,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1389 u89 89),(R Z5235 u100 100),(R Z1389 u89 89),(R Z1389 u89 89)⟩,⟨(R Z2345 u125 125),Z6857,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3353,Z7609,Z3353,Z3353⟩⟩,⟨⟨(R Z625 u29 29),(R Z4722 u120 120),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1723,(R Z5614 u120 120),Z1723,Z1723⟩,⟨Z2581,(R Z6994 u28 28),Z2581,Z2581⟩,⟨Z3611,Z7815,Z3611,Z3611⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4901 u76 76) u120 120),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1948,(R Z5770 u117 117),Z1948,Z1948⟩,⟨(R Z2691 u20 20),Z7181,(R Z2691 u20 20),(R Z2691 u20 20)⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3833,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z917,(R Z4979 u100 100),Z917,Z917⟩,⟨Z1974,Z5855,Z1974,Z1974⟩,⟨(R u62 Z2786 62),Z7240,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4110 u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1161 71),(R (R (R Z5131 u20 20) u84 84) u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2157 u44 44),(R Z6787 u80 80),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R (R Z3092 u44 44) u64 64),(R Z7461 u80 80),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4500 u100 100) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u63 Z1562 63),Z5270,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u126 Z2391 126),(R Z6886 u80 80),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3424,Z7685,Z3424,Z3424⟩⟩,⟨⟨Z683,(R (R (R (R Z4765 u20 20) u76 76) u84 84) u120 120),Z683,Z683⟩,⟨Z1768,(R Z5658 u100 100),Z1768,Z1768⟩,⟨Z2613,Z7048,Z2613,Z2613⟩,Z3653⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3878,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z969,(R Z5017 u117 117),Z969,Z969⟩,⟨(R u71 Z2012 71),Z6713,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2838,Z7276,Z2838,Z2838⟩⟩,⟨⟨Z294,(R (R Z4170 u20 20) u84 84),Z294,Z294⟩,⟨(R Z1207 u20 20),(R (R Z5151 u20 20) u84 84),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u108 (R u107 Z2219 107) 108),Z6816,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨(R u126 Z3202 126),Z7494,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z462,(R Z4579 u120 120),Z462,Z462⟩,⟨(R (R Z1629 u28 28) u64 64),Z5441,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2458,Z6906,Z2458,Z2458⟩,⟨Z3458,(R Z7741 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u7 Z723 7),(R Z4832 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1828,(R (R Z5695 u100 100) u120 120),Z1828,Z1828⟩,⟨Z2648,(R Z7080 u80 80),Z2648,Z2648⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3959 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1087,(R (R Z5058 u20 20) u84 84),Z1087,Z1087⟩,⟨Z2047,Z6734,Z2047,Z2047⟩,⟨(R Z2899 u64 64),(R Z7360 u28 28),(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R u71 Z319 71),Z4227,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1355,(R (R (R Z5180 u20 20) u84 84) u120 120),Z1355,Z1355⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),(R Z6839 u28 28),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨Z3321,Z7581,Z3321,Z3321⟩⟩,⟨⟨(R Z518 u43 43),(R Z4663 u120 120),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u1 Z1675 1),(R Z5504 u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 Z2509 57),(R Z6945 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3521,Z7773,Z3521,Z3521⟩⟩,⟨⟨Z776,(R Z4876 u76 76),Z776,Z776⟩,⟨(R Z1920 u117 117),Z5732,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2667,Z7146,Z2667,Z2667⟩,Z3757⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4022 u76 76),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1124 u94 94),(R (R (R Z5098 u20 20) u84 84) u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2083,Z6756,Z2083,Z2083⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7427 u80 80),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4456 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u90 Z1421 90),Z5240,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u62 Z2354 62),Z6862,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3372,Z7616,Z3372,Z3372⟩⟩,⟨⟨(R u93 Z635 93),(R Z4743 u76 76),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1734,(R Z5628 u117 117),Z1734,Z1734⟩,⟨Z2586,Z7003,Z2586,Z2586⟩,⟨Z3616,Z7821,Z3616,Z3616⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4911 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1953,(R Z5776 u120 120),Z1953,Z1953⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),(R Z7194 u80 80),(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3809,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z885 u20 20) u26 26),(R (R (R Z4917 u20 20) u84 84) u117 117),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1960,(R Z5784 u117 117),Z1960,Z1960⟩,⟨(R Z2740 u61 61),Z7203,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4038 u76 76) u120 120),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u7 Z1132 7),(R (R Z5117 u20 20) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6763,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u57 Z3022 57),(R Z7442 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4472 u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u93 Z1487 93),(R Z5251 u100 100),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u62 Z2364 62),Z6868,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3382,Z7632,Z3382,Z3382⟩⟩,⟨⟨Z652,(R (R (R Z4751 u20 20) u76 76) u84 84),Z652,Z652⟩,⟨Z1746,Z5636,Z1746,Z1746⟩,⟨Z2593,Z7020,Z2593,Z2593⟩,⟨Z3632,Z7832,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3861,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z940 u20 20),(R Z4987 u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1984 7),(R Z5864 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z2815 126),(R Z7250 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z268,(R (R Z4140 u20 20) u84 84),Z268,Z268⟩,⟨(R u71 Z1171 71),(R (R (R Z5136 u20 20) u84 84) u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u108 Z2163 108),Z6794,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u108 Z3107 108),(R Z7469 u80 80),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u1 Z402 1),Z4527,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u93 Z1580 93),Z5285,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u63 Z2409 63),(R Z6891 u28 28),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3434,(R Z7696 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R Z703 u94 94),(R Z4777 u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1790 u43 43),(R Z5666 u100 100),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2632,Z7061,Z2632,Z2632⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3883,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1049 u29 29),(R Z5033 u120 120),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u71 Z2021 71),Z6719,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z7290,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4177 u20 20) u84 84) u120 120),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5165 u20 20) u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u108 (R u107 Z2224 107) 108),Z6822,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7526 u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u90 Z476 90),Z4627,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1641,(R Z5469 u117 117),Z1641,Z1641⟩,⟨(R (R Z2479 u44 44) u64 64),Z6915,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3489,(R Z7747 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4842 u76 76) u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1839 u44 44),(R (R Z5703 u100 100) u117 117),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2656,(R Z7097 u28 28),Z2656,Z2656⟩,Z3713⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z3979 u20 20) u76 76) u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1102,(R (R Z5065 u20 20) u84 84),Z1102,Z1102⟩,⟨Z2053,Z6740,Z2053,Z2053⟩,⟨(R u57 Z2935 57),Z7390,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4339,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1373,(R (R (R (R Z5187 u20 20) u84 84) u117 117) u120 120),Z1373,Z1373⟩,⟨(R Z2316 u61 61),(R Z6846 u28 28),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3328,(R Z7592 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z548,(R Z4680 u117 117),Z548,Z548⟩,⟨(R u65 Z1698 65),Z5602,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2542 121),(R Z6972 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3545,Z7798,Z3545,Z3545⟩⟩,⟨⟨Z783,(R (R Z4885 u76 76) u117 117),Z783,Z783⟩,⟨Z1925,(R (R Z5747 u117 117) u120 120),Z1925,Z1925⟩,⟨Z2674,Z7158,Z2674,Z2674⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3825,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z897,(R Z4925 u100 100),Z897,Z897⟩,⟨Z1965,(R Z5825 u120 120),Z1965,Z1965⟩,⟨(R Z2745 u61 61),(R Z7217 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z4071,(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R u7 Z1141 7),(R (R Z5122 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6774,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 Z3046 121),(R (R Z7446 u28 28) u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4486 u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R Z5256 u100 100),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,⟨(R u126 Z2377 126),Z6875,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3388,(R Z7650 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z656,(R (R (R Z4757 u20 20) u76 76) u84 84),Z656,Z656⟩,⟨Z1758,(R Z5643 u117 117),Z1758,Z1758⟩,⟨Z2602,Z7026,Z2602,Z2602⟩,⟨Z3641,Z7842,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3866,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z956,(R Z4995 u100 100),Z956,Z956⟩,⟨(R u7 Z1992 7),Z6009,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2825,Z7266,Z2825,Z2825⟩⟩,⟨⟨Z287,(R (R (R Z4144 u20 20) u84 84) u100 100),Z287,Z287⟩,⟨Z1182,(R (R Z5142 u20 20) u84 84),Z1182,Z1182⟩,⟨(R u108 Z2173 108),Z6803,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u108 Z3117 108),(R Z7477 u80 80),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4543 u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u93 Z1591 93),(R Z5295 u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u107 Z2428 107),Z6895,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3445,Z7709,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z710 7),(R Z4782 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u107 Z1808 107),(R Z5681 u100 100),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2640,(R Z7069 u80 80),Z2640,Z2640⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3895 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1072 u117 117),(R Z5039 u120 120),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2030,Z6724,Z2030,Z2030⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7300 u80 80),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4182 u20 20) u84 84),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u90 Z1328 90),(R (R Z5170 u20 20) u84 84),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u107 Z2232 107),Z6830,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 Z3302 126),Z7547,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u90 Z486 90),(R Z4639 u120 120),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R (R Z1656 u80 80) u94 94),Z5482,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R u108 Z2485 108),Z6926,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3500,(R Z7752 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z761,(R Z4852 u76 76),Z761,Z761⟩,⟨Z1879,Z5711,Z1879,Z1879⟩,⟨Z2660,Z7122,Z2660,Z2660⟩,Z3737⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4002 u76 76) u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1108,(R (R (R Z5069 u20 20) u84 84) u117 117),Z1108,Z1108⟩,⟨Z2071,Z6745,Z2071,Z2071⟩,⟨(R u57 Z2945 57),(R Z7406 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4426,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1377,Z5214,Z1377,Z1377⟩,⟨Z2336,Z6854,Z2336,Z2336⟩,⟨Z3341,Z7598,Z3341,Z3341⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z4710 u117 117) u120 120),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u65 Z1704 65),Z5610,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2560,Z6985,Z2560,Z2560⟩,⟨Z3551,Z7809,Z3551,Z3551⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4891 u76 76) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1937,Z5762,Z1937,Z1937⟩,⟨Z2683,Z7170,Z2683,Z2683⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3830,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z909,Z4932,Z909,Z909⟩,⟨Z1971,Z5841,Z1971,Z1971⟩,⟨(R u62 Z2780 62),Z7225,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4099,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1148 7),(R (R (R Z5127 u20 20) u84 84) u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2128 121),(R (R Z6783 u28 28) u80 80),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3059 121),(R (R Z7451 u28 28) u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4492 u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u62 Z1520 62),(R Z5265 u120 120),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u126 Z2386 126),Z6883,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3415,Z7671,Z3415,Z3415⟩⟩,⟨⟨Z676,(R (R (R Z4762 u20 20) u76 76) u84 84),Z676,Z676⟩,⟨(R Z1762 u100 100),(R Z5655 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2610 u122 122),(R Z7043 u28 28),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3875,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z966 u84 84),(R Z5009 u120 120),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1997 7),(R Z6329 u80 80),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u63 Z2833 63),Z7272,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨Z291,(R (R Z4162 u20 20) u84 84),Z291,Z291⟩,⟨Z1198,(R (R Z5146 u20 20) u84 84),Z1198,Z1198⟩,⟨(R Z2187 u122 122),Z6811,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u62 Z3193 62),(R Z7486 u80 80),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z440,(R Z4573 u117 117),Z440,Z440⟩,⟨Z1609,(R (R Z5307 u117 117) u120 120),Z1609,Z1609⟩,⟨(R Z2451 u127 127),Z6900,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3452,Z7725,Z3452,Z3452⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4810 u76 76) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1822,(R Z5687 u100 100),Z1822,Z1822⟩,⟨Z2645,(R Z7075 u80 80),Z2645,Z2645⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3947,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1079,(R Z5044 u120 120),Z1079,Z1079⟩,⟨Z2041,Z6731,Z2041,Z2041⟩,⟨Z2888,(R Z7343 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u7 Z316 7),Z4215,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R (R Z5176 u20 20) u84 84),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122)⟩,⟨(R u108 (R u107 Z2271 107) 108),Z6836,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3317,(R Z7568 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z499,Z4654,Z499,Z499⟩,⟨(R u1 Z1666 1),(R Z5496 u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u108 Z2497 108),(R Z6940 u80 80),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3506,(R Z7761 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z771,(R Z4857 u76 76),Z771,Z771⟩,⟨Z1899,(R Z5728 u117 117),Z1899,Z1899⟩,⟨Z2664,(R Z7132 u28 28),Z2664,Z2664⟩,Z3750⟩⟩,⟨⟨⟨Z141,(R Z4011 u76 76),Z141,Z141⟩,⟨Z1118,(R (R (R Z5090 u20 20) u84 84) u100 100),Z1118,Z1118⟩,⟨(R Z2080 u120 120),Z6751,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z2961 121),(R Z7416 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z334,Z4443,Z334,Z334⟩,⟨(R Z1390 u89 89),Z5236,(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨(R Z2346 u125 125),Z6858,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3355,Z7610,Z3355,Z3355⟩⟩,⟨⟨(R u93 Z628 93),(R (R (R Z4733 u20 20) u76 76) u84 84),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1724,Z5615,Z1724,Z1724⟩,⟨Z2582,(R Z6995 u28 28),Z2582,Z2582⟩,⟨Z3613,Z7817,Z3613,Z3613⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4908 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1949,(R Z5771 u120 120),Z1949,Z1949⟩,⟨Z2694,Z7183,Z2694,Z2694⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z928,Z4980,Z928,Z928⟩,⟨Z1975,(R (R Z5857 u117 117) u120 120),Z1975,Z1975⟩,⟨(R u62 Z2787 62),Z7241,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4111 u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1163 71),(R (R (R Z5132 u20 20) u84 84) u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2159 u44 44),(R Z6788 u80 80),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7463 u80 80),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4505 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u63 Z1563 63),Z5271,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u126 Z2393 126),Z6887,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3425,(R Z7689 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z685,(R (R (R Z4766 u20 20) u76 76) u84 84),Z685,Z685⟩,⟨Z1771,(R (R Z5659 u100 100) u117 117),Z1771,Z1771⟩,⟨Z2619,Z7050,Z2619,Z2619⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3879,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1023,(R Z5018 u120 120),Z1023,Z1023⟩,⟨(R u71 Z2013 71),Z6714,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u63 Z2839 63),Z7278,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z295,(R (R Z4171 u20 20) u84 84),Z295,Z295⟩,⟨Z1210,(R (R Z5152 u20 20) u84 84),Z1210,Z1210⟩,⟨(R u108 (R u107 Z2220 107) 108),Z6817,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R u126 Z3207 126),Z7510,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z464 u26 26),Z4582,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5451 u100 100) u120 120),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2463,Z6909,Z2463,Z2463⟩,⟨Z3469,(R Z7742 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4834 u76 76) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1830,(R Z5696 u100 100),Z1830,Z1830⟩,⟨Z2649,(R Z7081 u80 80),Z2649,Z2649⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3963 u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1088,(R (R Z5060 u20 20) u84 84),Z1088,Z1088⟩,⟨Z2048,Z6735,Z2048,Z2048⟩,⟨(R Z2900 u64 64),Z7370,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4239 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1358,(R (R Z5181 u20 20) u84 84),Z1358,Z1358⟩,⟨Z2295,(R Z6840 u28 28),Z2295,Z2295⟩,⟨Z3322,(R Z7588 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R Z519 u43 43),Z4666,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u65 Z1689 65),(R Z5506 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2512 57),Z6957,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3524,Z7774,Z3524,Z3524⟩⟩,⟨⟨Z777,(R Z4877 u76 76),Z777,Z777⟩,⟨(R Z1921 u117 117),Z5736,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2668,Z7147,Z2668,Z2668⟩,Z3758⟩⟩,⟨⟨⟨Z163,(R Z4023 u76 76),Z163,Z163⟩,⟨(R Z1126 u94 94),(R (R (R Z5099 u20 20) u84 84) u120 120),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2089 57),Z6757,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7434 u28 28) u80 80),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4459 u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u90 Z1424 90),Z5242,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u62 Z2356 62),Z6863,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3373,Z7621,Z3373,Z3373⟩⟩,⟨⟨(R u93 Z637 93),(R Z4745 u76 76),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1735,(R Z5629 u120 120),Z1735,Z1735⟩,⟨Z2587,Z7009,Z2587,Z2587⟩,⟨Z3617,Z7822,Z3617,Z3617⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4913 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1954,Z5777,Z1954,Z1954⟩,⟨(R (R Z2716 u84 84) u100 100),(R Z7195 u80 80),(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3821,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z887 u20 20),(R (R (R Z4918 u20 20) u84 84) u120 120),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1961,(R Z5786 u120 120),Z1961,Z1961⟩,⟨(R Z2741 u61 61),Z7204,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R Z4042 u76 76),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u7 Z1135 7),(R (R Z5119 u20 20) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2115 121),(R Z6764 u80 80),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7443 u80 80),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4474 u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R Z5252 u100 100),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,⟨(R u62 Z2365 62),Z6869,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3384,Z7636,Z3384,Z3384⟩⟩,⟨⟨Z653,(R (R (R Z4753 u20 20) u76 76) u84 84),Z653,Z653⟩,⟨Z1755,(R Z5639 u117 117),Z1755,Z1755⟩,⟨Z2596,Z7022,Z2596,Z2596⟩,⟨Z3633,Z7834,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3862,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z941 u20 20),(R Z4988 u120 120),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u7 Z1986 7),(R Z5866 u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z2816 126),(R Z7252 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z269,(R (R (R Z4141 u20 20) u84 84) u100 100),Z269,Z269⟩,⟨(R u71 Z1172 71),(R (R Z5138 u20 20) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 Z2164 108),Z6795,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u108 Z3114 108),(R Z7471 u80 80),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u65 Z415 65),Z4530,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u93 Z1581 93),Z5286,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u63 Z2411 63),Z6892,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3437,Z7698,Z3437,Z3437⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z4778 u76 76),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R Z1791 u43 43),(R (R Z5669 u100 100) u120 120),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2633,Z7063,Z2633,Z2633⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3884,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1051 93),Z5036,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u71 Z2022 71),Z6720,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z7292,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4178 u20 20) u84 84) u120 120),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1232 u120 120),(R (R Z5166 u20 20) u84 84),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u108 (R u107 Z2225 107) 108),Z6826,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7539,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u90 Z483 90),Z4630,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1650,(R Z5470 u120 120),Z1650,Z1650⟩,⟨(R (R Z2480 u44 44) u64 64),(R Z6922 u28 28),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3491,(R Z7748 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4845 u76 76) u100 100) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1844 u44 44),(R (R Z5705 u100 100) u120 120),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2657,Z7100,Z2657,Z2657⟩,Z3715⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z3980 u20 20) u76 76) u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1103,(R (R Z5066 u20 20) u84 84),Z1103,Z1103⟩,⟨Z2054,Z6741,Z2054,Z2054⟩,⟨(R u57 Z2936 57),Z7397,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4355 u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1374,(R (R (R Z5188 u20 20) u84 84) u117 117),Z1374,Z1374⟩,⟨(R Z2318 u61 61),(R Z6847 u28 28),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3335,(R Z7594 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z551,(R Z4682 u120 120),Z551,Z551⟩,⟨(R u65 Z1700 65),(R Z5604 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2547 121),Z6976,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3546,Z7800,Z3546,Z3546⟩⟩,⟨⟨Z784,(R (R Z4886 u76 76) u120 120),Z784,Z784⟩,⟨Z1928,(R Z5748 u117 117),Z1928,Z1928⟩,⟨Z2677,Z7160,Z2677,Z2677⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3826,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u90 Z899 90),Z4926,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1966,Z5826,Z1966,Z1966⟩,⟨Z2772,Z7219,Z2772,Z2772⟩⟩,⟨⟨Z194,Z4079,Z194,Z194⟩,⟨(R u7 Z1143 7),(R (R (R Z5123 u20 20) u84 84) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6779 u80 80),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R (R Z7447 u28 28) u80 80),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4487 u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R u93 (R Z1499 u89 89) 93) u125 125),Z5261,(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R u93 (R Z1499 u89 89) 93) u125 125)⟩,⟨(R u126 Z2380 126),Z6876,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3390,Z7665,Z3390,Z3390⟩⟩,⟨⟨Z657,(R (R (R Z4758 u20 20) u76 76) u84 84),Z657,Z657⟩,⟨(R Z1759 u100 100),(R (R Z5647 u117 117) u120 120),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2605,Z7029,Z2605,Z2605⟩,⟨Z3642,Z7846,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3868,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z958,(R Z5000 u100 100),Z958,Z958⟩,⟨(R u7 Z1993 7),Z6029,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2826,Z7267,Z2826,Z2826⟩⟩,⟨⟨Z288,(R (R Z4146 u20 20) u84 84),Z288,Z288⟩,⟨Z1184,(R (R Z5143 u20 20) u84 84),Z1184,Z1184⟩,⟨(R u108 Z2175 108),Z6804,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R Z3119 u122 122),(R Z7480 u80 80),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u65 Z428 65),Z4558,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1604 u127 127),(R Z5299 u117 117),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2429,Z6896,Z2429,Z2429⟩,⟨Z3446,Z7710,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4801 u76 76) u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1814 u100 100),(R (R Z5683 u100 100) u117 117),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2642,(R Z7071 u80 80),Z2642,Z2642⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3899,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1076,Z5040,Z1076,Z1076⟩,⟨Z2035,Z6726,Z2035,Z2035⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7305 u80 80),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4183 u20 20) u84 84),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R Z5172 u20 20) u84 84),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122)⟩,⟨(R u107 Z2233 107),Z6831,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 Z3303 126),Z7549,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z488 u76 76),Z4641,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1658 u80 80) u94 94),(R Z5485 u120 120),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R u108 Z2486 108),(R (R Z6936 u28 28) u80 80),(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3501,(R Z7753 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z764,(R Z4853 u76 76),Z764,Z764⟩,⟨Z1893,Z5715,Z1893,Z1893⟩,⟨Z2661,Z7123,Z2661,Z2661⟩,Z3738⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4006 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1109,(R (R (R Z5070 u20 20) u84 84) u120 120),Z1109,Z1109⟩,⟨(R (R Z2077 u100 100) u120 120),Z6746,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7409 u80 80),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z331 71),Z4427,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1384,(R Z5219 u120 120),Z1384,Z1384⟩,⟨(R Z2342 u125 125),Z6855,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3351,Z7605,Z3351,Z3351⟩⟩,⟨⟨Z599,(R (R Z4711 u117 117) u120 120),Z599,Z599⟩,⟨Z1706,Z5611,Z1706,Z1706⟩,⟨Z2572,Z6990,Z2572,Z2572⟩,⟨Z3579,Z7810,Z3579,Z3579⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4898 u76 76) u117 117) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1945,(R Z5764 u117 117),Z1945,Z1945⟩,⟨(R Z2689 u20 20),Z7172,(R Z2689 u20 20),(R Z2689 u20 20)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3831,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u90 Z910 90),(R Z4933 u117 117),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1972,(R Z5850 u120 120),Z1972,Z1972⟩,⟨(R u62 Z2781 62),Z7227,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4102,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1149 7),(R (R (R Z5128 u20 20) u84 84) u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2136,(R Z6785 u80 80),Z2136,Z2136⟩,⟨(R u121 (R u107 Z3060 107) 121),(R (R Z7452 u28 28) u80 80),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R Z386 u80 80),(R Z4494 u100 100),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1553,Z5266,Z1553,Z1553⟩,⟨(R u126 Z2388 126),Z6884,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3417,Z7675,Z3417,Z3417⟩⟩,⟨⟨Z677,(R (R (R Z4763 u20 20) u76 76) u84 84),Z677,Z677⟩,⟨(R Z1764 u100 100),(R Z5656 u100 100),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R Z2611 u122 122),Z7045,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3649⟩⟩,⟨⟨⟨Z35,Z3876,Z35,Z35⟩,⟨(R Z967 u84 84),Z5010,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2007 71),(R Z6493 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u63 Z2834 63),Z7273,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨Z292,(R (R Z4163 u20 20) u84 84),Z292,Z292⟩,⟨(R Z1203 u20 20),(R (R Z5149 u20 20) u84 84),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u108 (R u107 Z2216 107) 108),Z6813,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7488 u80 80),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z453,(R Z4575 u117 117),Z453,Z453⟩,⟨Z1614,(R Z5308 u117 117),Z1614,Z1614⟩,⟨Z2454,Z6903,Z2454,Z2454⟩,⟨Z3455,Z7732,Z3455,Z3455⟩⟩,⟨⟨(R u7 Z720 7),(R Z4811 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1824,(R Z5691 u100 100),Z1824,Z1824⟩,⟨Z2646,(R Z7077 u80 80),Z2646,Z2646⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3951,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1081,(R Z5047 u117 117),Z1081,Z1081⟩,⟨Z2042,Z6732,Z2042,Z2042⟩,⟨Z2894,Z7346,Z2894,Z2894⟩⟩,⟨⟨(R u7 Z317 7),Z4223,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R Z5178 u20 20) u84 84),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u108 (R u107 Z2274 107) 108),Z6837,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3318,Z7571,Z3318,Z3318⟩⟩,⟨⟨Z514,(R Z4659 u117 117),Z514,Z514⟩,⟨(R u1 Z1672 1),Z5497,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2504 u80 80),(R Z6941 u80 80),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3517,(R Z7768 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z774,(R Z4862 u76 76),Z774,Z774⟩,⟨Z1902,(R Z5729 u120 120),Z1902,Z1902⟩,⟨Z2665,Z7143,Z2665,Z2665⟩,Z3754⟩⟩,⟨⟨⟨Z156,(R Z4018 u76 76),Z156,Z156⟩,⟨Z1121,(R (R Z5095 u20 20) u84 84),Z1121,Z1121⟩,⟨(R (R Z2081 u100 100) u120 120),Z6753,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R Z7418 u80 80),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z335 7),Z4447,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1391 u89 89),Z5237,(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨Z2348,Z6860,Z2348,Z2348⟩,⟨Z3357,Z7612,Z3357,Z3357⟩⟩,⟨⟨(R u93 Z631 93),(R Z4734 u76 76),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1726,Z5625,Z1726,Z1726⟩,⟨Z2584,(R Z6996 u28 28),Z2584,Z2584⟩,⟨Z3614,Z7818,Z3614,Z3614⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4909 u20 20) u84 84) u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1951,Z5772,Z1951,Z1951⟩,⟨(R (R Z2713 u100 100) u120 120),(R Z7191 u80 80),(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3858,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z932,Z4981,Z932,Z932⟩,⟨Z1976,(R Z5858 u117 117),Z1976,Z1976⟩,⟨(R u62 Z2789 62),Z7243,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4131 u20 20) u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1165 71),(R (R (R Z5133 u20 20) u84 84) u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2160 u44 44),(R Z6790 u80 80),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7465 u80 80),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u1 Z395 1),Z4514,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u63 Z1571 63),(R Z5273 u117 117),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u126 Z2394 126),Z6888,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3427,(R Z7690 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z4771 u76 76),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R Z1787 u43 43),(R Z5661 u100 100),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2620,Z7051,Z2620,Z2620⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3880,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1044 u29 29),Z5019,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u71 Z2016 71),Z6715,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u63 Z2840 63),Z7281,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z296,(R (R Z4172 u20 20) u84 84),Z296,Z296⟩,⟨Z1222,(R (R (R Z5153 u20 20) u84 84) u117 117),Z1222,Z1222⟩,⟨(R u108 (R u107 Z2221 107) 108),Z6818,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),Z7514,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨(R Z465 u26 26),Z4621,(R Z465 u26 26),(R Z465 u26 26)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5452 u100 100),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R (R Z2475 u44 44) u64 64),Z6910,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3470,(R Z7743 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u71 Z742 71),(R Z4836 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1831,(R (R Z5698 u100 100) u117 117),Z1831,Z1831⟩,⟨Z2651,Z7084,Z2651,Z2651⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3967,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1098,(R (R (R Z5061 u20 20) u84 84) u100 100),Z1098,Z1098⟩,⟨Z2049,Z6737,Z2049,Z2049⟩,⟨(R Z2902 u64 64),Z7377,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4240 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1361,(R (R (R Z5183 u20 20) u84 84) u117 117),Z1361,Z1361⟩,⟨Z2297,(R Z6841 u28 28),Z2297,Z2297⟩,⟨Z3323,(R Z7589 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u107 Z535 107),Z4674,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u65 Z1692 65),(R (R Z5594 u100 100) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2518 57),(R Z6961 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3528,Z7776,Z3528,Z3528⟩⟩,⟨⟨Z779,(R Z4881 u76 76),Z779,Z779⟩,⟨(R Z1922 u117 117),(R Z5739 u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2669,Z7149,Z2669,Z2669⟩,Z3759⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4026 u76 76),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1127 u94 94),(R (R Z5100 u20 20) u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 Z2091 57),Z6759,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3018,(R Z7436 u80 80),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z339 7),Z4462,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1427,(R Z5243 u117 117),Z1427,Z1427⟩,⟨(R u62 Z2358 62),Z6864,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3375,Z7622,Z3375,Z3375⟩⟩,⟨⟨(R u93 Z641 93),(R Z4746 u76 76),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1736,Z5630,Z1736,Z1736⟩,⟨Z2589,Z7014,Z2589,Z2589⟩,⟨Z3618,Z7825,Z3618,Z3618⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4914 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1955,(R Z5779 u117 117),Z1955,Z1955⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),(R Z7197 u80 80),(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3823,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z888 u20 20) u26 26),(R (R Z4919 u20 20) u84 84),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1962,Z5823,Z1962,Z1962⟩,⟨(R Z2743 u61 61),Z7208,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R (R Z4051 u20 20) u84 84),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R u7 Z1137 7),(R (R Z5120 u20 20) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2117 121),(R Z6769 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R Z7444 u28 28) u80 80),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4475 u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R Z5254 u100 100) u117 117),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,⟨(R u62 Z2367 62),Z6871,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3385,Z7641,Z3385,Z3385⟩⟩,⟨⟨Z654,(R (R (R Z4755 u20 20) u76 76) u84 84),Z654,Z654⟩,⟨Z1756,(R Z5640 u120 120),Z1756,Z1756⟩,⟨Z2598,Z7024,Z2598,Z2598⟩,⟨Z3635,Z7835,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3863,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z942 u20 20),Z4989,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u7 Z1987 7),(R (R Z5869 u117 117) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z2818 126),(R Z7255 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z270,(R (R (R Z4142 u20 20) u84 84) u100 100),Z270,Z270⟩,⟨(R u71 Z1174 71),(R (R Z5140 u20 20) u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 Z2166 108),Z6798,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3115,(R Z7472 u80 80),Z3115,Z3115⟩⟩,⟨⟨(R u65 Z418 65),(R Z4539 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u93 Z1582 93),(R Z5289 u120 120),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u63 Z2415 63),Z6893,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3441,Z7705,Z3441,Z3441⟩⟩,⟨⟨Z705,(R (R Z4780 u76 76) u117 117),Z705,Z705⟩,⟨(R u107 Z1802 107),(R Z5670 u100 100),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2634,Z7065,Z2634,Z2634⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3885,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1054 93),Z5037,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u71 Z2023 71),(R Z6721 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z2874 u117 117) u120 120),(R (R Z7297 u28 28) u80 80),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4179 u20 20) u84 84) u120 120),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z5168 u20 20) u84 84) u117 117),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u107 Z2226 107),Z6827,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7541,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z484,(R Z4635 u117 117),Z484,Z484⟩,⟨(R (R Z1653 u80 80) u94 94),Z5471,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u108 Z2481 108),Z6924,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3493,(R Z7749 u28 28),Z3493,Z3493⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4846 u76 76) u100 100) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1871,Z5709,Z1871,Z1871⟩,⟨Z2658,Z7102,Z2658,Z2658⟩,Z3733⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3983 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1105,(R (R Z5067 u20 20) u84 84),Z1105,Z1105⟩,⟨Z2055,Z6742,Z2055,Z2055⟩,⟨(R u57 Z2939 57),(R Z7403 u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4359 u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1375,(R (R (R Z5190 u20 20) u84 84) u120 120),Z1375,Z1375⟩,⟨(R Z2319 u61 61),Z6851,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3337,(R Z7595 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z557,(R Z4683 u120 120),Z557,Z557⟩,⟨(R u65 Z1701 65),(R Z5605 u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2548 121),Z6980,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3547,Z7801,Z3547,Z3547⟩⟩,⟨⟨Z811,(R Z4887 u76 76),Z811,Z811⟩,⟨Z1931,(R Z5750 u120 120),Z1931,Z1931⟩,⟨Z2678,Z7164,Z2678,Z2678⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3827,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u90 Z907 90),Z4927,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1968,(R Z5833 u117 117),Z1968,Z1968⟩,⟨(R u62 Z2774 62),Z7220,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4083,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1145 7),(R (R (R Z5124 u20 20) u84 84) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6780 u80 80),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 Z3048 121),(R (R Z7448 u28 28) u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4490 u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u62 Z1515 62),Z5262,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u126 Z2382 126),Z6877,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3412,Z7667,Z3412,Z3412⟩⟩,⟨⟨Z663,(R (R (R Z4760 u20 20) u76 76) u84 84),Z663,Z663⟩,⟨(R Z1760 u100 100),(R Z5648 u117 117),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2607 u122 122),Z7036,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3644,Z7848,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3873,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z961,Z5006,Z961,Z961⟩,⟨(R u7 Z1995 7),Z6149,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u63 Z2827 63),Z7269,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨Z289,(R (R Z4150 u20 20) u84 84),Z289,Z289⟩,⟨Z1191,(R (R (R Z5144 u20 20) u84 84) u117 117),Z1191,Z1191⟩,⟨(R u108 Z2177 108),(R Z6808 u28 28),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u62 Z3191 62),(R Z7481 u80 80),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u65 Z431 65),Z4566,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1606,(R Z5300 u120 120),Z1606,Z1606⟩,⟨(R u107 Z2432 107),Z6898,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3449,Z7713,Z3449,Z3449⟩⟩,⟨⟨(R u7 Z714 7),(R Z4803 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1819,(R (R Z5684 u100 100) u120 120),Z1819,Z1819⟩,⟨Z2643,(R (R Z7072 u28 28) u80 80),Z2643,Z2643⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3903 u20 20) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1077,Z5042,Z1077,Z1077⟩,⟨Z2036,Z6728,Z2036,Z2036⟩,⟨Z2884,(R Z7322 u28 28),Z2884,Z2884⟩⟩,⟨⟨(R u7 Z314 7),Z4195,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R Z5174 u20 20) u84 84) u117 117),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨(R u107 Z2241 107),Z6832,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 Z3306 126),Z7558,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z493,Z4642,Z493,Z493⟩,⟨Z1659,Z5486,Z1659,Z1659⟩,⟨Z2488,(R Z6938 u80 80),Z2488,Z2488⟩,⟨Z3503,(R Z7754 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z765,(R (R Z4855 u76 76) u117 117),Z765,Z765⟩,⟨Z1894,Z5725,Z1894,Z1894⟩,⟨Z2662,(R Z7128 u28 28),Z2662,Z2662⟩,Z3739⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4007 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1114,(R (R Z5071 u20 20) u84 84),Z1114,Z1114⟩,⟨(R Z2078 u100 100),Z6747,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u121 Z2955 121),(R (R Z7413 u28 28) u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4431,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1386,Z5220,Z1386,Z1386⟩,⟨(R Z2344 u125 125),Z6856,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3352,Z7607,Z3352,Z3352⟩⟩,⟨⟨Z621,(R (R Z4712 u117 117) u120 120),Z621,Z621⟩,⟨Z1712,(R Z5613 u117 117),Z1712,Z1712⟩,⟨Z2576,(R Z6993 u28 28),Z2576,Z2576⟩,⟨Z3610,Z7811,Z3610,Z3610⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4899 u76 76) u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1947,Z5766,Z1947,Z1947⟩,⟨(R Z2690 u20 20),Z7180,(R Z2690 u20 20),(R Z2690 u20 20)⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3832,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z913 u84 84),(R Z4934 u120 120),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1973,(R Z5853 u117 117),Z1973,Z1973⟩,⟨(R u62 Z2783 62),(R Z7238 u28 28),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4107 u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1158 71),(R (R (R Z5130 u20 20) u84 84) u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2145,(R Z6786 u80 80),Z2145,Z2145⟩,⟨Z3071,(R Z7459 u80 80),Z3071,Z3071⟩⟩,⟨⟨Z387,(R (R Z4499 u100 100) u117 117),Z387,Z387⟩,⟨(R u63 Z1560 63),Z5269,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u126 Z2390 126),Z6885,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3422,Z7680,Z3422,Z3422⟩⟩,⟨⟨Z678,(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117),Z678,Z678⟩,⟨Z1765,(R Z5657 u100 100),Z1765,Z1765⟩,⟨(R Z2612 u122 122),Z7046,(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3877,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z968 u84 84),Z5015,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2010 71),Z6609,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u63 Z2836 63),Z7275,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z293,(R (R Z4166 u20 20) u84 84),Z293,Z293⟩,⟨(R Z1205 u20 20),(R (R Z5150 u20 20) u84 84),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z6815,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R u126 Z3201 126),(R Z7491 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z461 u26 26),(R Z4578 u120 120),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5310 u120 120),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2456,Z6905,Z2456,Z2456⟩,⟨Z3456,(R Z7739 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4826 u76 76) u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1825,(R (R Z5694 u100 100) u117 117),Z1825,Z1825⟩,⟨Z2647,(R Z7079 u80 80),Z2647,Z2647⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3955,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1082,(R (R Z5051 u117 117) u120 120),Z1082,Z1082⟩,⟨Z2044,(R Z6733 u80 80),Z2044,Z2044⟩,⟨Z2897,(R Z7355 u28 28),Z2897,Z2897⟩⟩,⟨⟨(R u71 Z318 71),Z4226,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1341,(R (R (R Z5179 u20 20) u84 84) u117 117),Z1341,Z1341⟩,⟨(R u108 Z2280 108),Z6838,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3319,(R Z7578 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R Z515 u43 43),(R Z4662 u120 120),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u1 Z1674 1),(R (R Z5503 u117 117) u120 120),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2507,(R Z6944 u80 80),Z2507,Z2507⟩,⟨Z3519,Z7769,Z3519,Z3519⟩⟩,⟨⟨Z775,(R (R Z4864 u76 76) u117 117),Z775,Z775⟩,⟨Z1919,Z5730,Z1919,Z1919⟩,⟨Z2666,Z7145,Z2666,Z2666⟩,Z3756⟩⟩,⟨⟨⟨Z159,(R Z4019 u76 76),Z159,Z159⟩,⟨(R Z1123 u94 94),(R (R Z5096 u20 20) u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z2082 u100 100) u120 120),(R Z6754 u28 28),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7421 u80 80),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4455 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1393 u89 89),Z5239,(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨(R u62 Z2351 62),Z6861,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3359,Z7613,Z3359,Z3359⟩⟩,⟨⟨Z632,(R (R Z4739 u76 76) u100 100),Z632,Z632⟩,⟨Z1729,Z5626,Z1729,Z1729⟩,⟨Z2585,(R Z6999 u28 28),Z2585,Z2585⟩,⟨Z3615,Z7820,Z3615,Z3615⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4910 u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1952,(R Z5775 u117 117),Z1952,Z1952⟩,⟨(R (R Z2714 u84 84) u120 120),(R (R Z7192 u28 28) u80 80),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3859,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z935,Z4985,Z935,Z935⟩,⟨Z1977,(R Z5860 u120 120),Z1977,Z1977⟩,⟨(R u62 Z2790 62),(R Z7248 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z247,(R (R Z4138 u20 20) u84 84),Z247,Z247⟩,⟨(R u71 Z1167 71),(R (R (R (R Z5134 u20 20) u84 84) u100 100) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2161,(R Z6791 u80 80),Z2161,Z2161⟩,⟨Z3102,(R Z7466 u80 80),Z3102,Z3102⟩⟩,⟨⟨(R u1 Z398 1),Z4523,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u63 Z1572 63),(R Z5274 u120 120),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2401,Z6889,Z2401,Z2401⟩,⟨Z3428,(R Z7692 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R Z4772 u76 76) u100 100),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1788,(R Z5664 u100 100),Z1788,Z1788⟩,⟨Z2623,(R Z7058 u28 28),Z2623,Z2623⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3881,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1046,Z5031,Z1046,Z1046⟩,⟨(R u71 Z2018 71),(R Z6716 u80 80),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u63 Z2843 63),Z7284,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨Z297,(R (R (R Z4175 u20 20) u84 84) u117 117),Z297,Z297⟩,⟨(R Z1229 u84 84),(R (R (R Z5154 u20 20) u84 84) u120 120),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z6819 u28 28),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨(R u63 Z3230 63),Z7520,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u90 Z472 90),Z4623,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1637,Z5466,Z1637,Z1637⟩,⟨(R (R Z2477 u44 44) u64 64),Z6911,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3471,(R Z7745 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4838 u76 76) u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1834,(R (R Z5699 u100 100) u120 120),Z1834,Z1834⟩,⟨Z2652,Z7090,Z2652,Z2652⟩,Z3710⟩⟩,⟨⟨⟨Z87,(R Z3974 u76 76),Z87,Z87⟩,⟨Z1100,(R (R Z5062 u20 20) u84 84),Z1100,Z1100⟩,⟨Z2050,(R Z6738 u28 28),Z2050,Z2050⟩,⟨(R Z2904 u64 64),Z7378,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4244 u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1364 u28 28),(R (R (R Z5184 u20 20) u84 84) u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2306,(R Z6843 u28 28),Z2306,Z2306⟩,⟨Z3326,(R Z7590 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R Z540 u76 76),(R Z4678 u117 117),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u65 Z1694 65),(R Z5596 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2535 121),Z6964,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3531,Z7777,Z3531,Z3531⟩⟩,⟨⟨Z780,(R Z4883 u76 76),Z780,Z780⟩,⟨(R Z1923 u117 117),(R Z5740 u120 120),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2671,Z7150,Z2671,Z2671⟩,Z3760⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4030 u76 76),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z1128 u94 94),(R (R (R Z5115 u20 20) u84 84) u100 100),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u57 Z2093 57),Z6761,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7437 u80 80),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4470 u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u90 Z1433 90),(R Z5244 u120 120),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u62 Z2360 62),Z6866,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3376,Z7625,Z3376,Z3376⟩⟩,⟨⟨(R u93 Z644 93),(R (R Z4747 u76 76) u117 117),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1743,Z5632,Z1743,Z1743⟩,⟨Z2590,Z7016,Z2590,Z2590⟩,⟨Z3619,Z7826,Z3619,Z3619⟩⟩,⟨⟨(R Z859 u89 89),(R (R Z4915 u20 20) u84 84),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨Z1956,(R Z5780 u120 120),Z1956,Z1956⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),(R Z7199 u80 80),(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩,Z3806⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35660 ok35660)
