import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s36387 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342703) (lf 57349) (lf 57349)) (node (lf 11611185315) (lf 963864884028997672) (lf 11611185315) (lf 11611185315)) (node (lf 14564270217) (lf 9150621013826612281444) (lf 14564270217) (lf 14564270217)) (node (lf 59930564976683) (lf 7453367388276404027404) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1155211) (lf 1116987274916986924) (lf 1155211) (lf 1155211)) (node (lf 90673421238059478307602444) (lf 7822239236948668891180) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 7449731147) (lf 1130517866014703642) (lf 7449731147) (lf 7449731147)) (node (lf 2023635) (lf 765696606027989018) (lf 2023635) (lf 2023635))) (node (node (lf 1204243) (lf 94561892663320) (lf 1204243) (lf 1204243)) (node (lf 34638307680295) (lf 8412634131997808754742) (lf 34638307680295) (lf 34638307680295)) (node (lf 14430134423) (lf 1130514569895690302) (lf 14430134423) (lf 14430134423)) (node (lf 3285391) (lf 7674755351953225105444) (lf 3285391) (lf 3285391))) (node (node (lf 10478164998020239958028) (lf 7822194192156302082076) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 15235326147) (lf 8486529204579442917448) (lf 15235326147) (lf 15235326147)) (node (lf 6376087631) (lf 828759097586614280) (lf 6376087631) (lf 6376087631)) (node (lf 3359031) (lf 1071961177267748926) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1204363) (lf 3375485) (lf 1204363) (lf 1204363)) (node (lf 88859811120685952352403462) (lf 109955995090984) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99740291233317385855918090) (lf 1130496974085505032) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1941613) (lf 828750302432985110) (lf 1941613) (lf 1941613))) (node (node (lf 112710479093893) (lf 125351036928011) (lf 112710479093893) (lf 112710479093893)) (node (lf 4228259887) (lf 7527172396562072010796) (lf 4228259887) (lf 4228259887)) (node (lf 1513254010252525584) (lf 137999447556128) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 8121147447) (lf 972862188887408666) (lf 8121147447) (lf 8121147447))) (node (node (lf 1286277) (lf 119852807700504) (lf 1286277) (lf 1286277)) (node (lf 105015642841239) (lf 128655075131446) (lf 105015642841239) (lf 105015642841239)) (node (lf 12691900403601495359512) (lf 1130534362313244752) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3260685) (lf 909828290939273254) (lf 3260685) (lf 3260685))) (node (node (lf 4228112411) (lf 9150404801462079504412) (lf 4228112411) (lf 4228112411)) (node (lf 112713432342723) (lf 125358016593996) (lf 112713432342723) (lf 112713432342723)) (node (lf 15772459235) (lf 7969876220142187741192) (lf 15772459235) (lf 15772459235)) (node (lf 3195205) (lf 130854232637544) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11074084997) (lf 85771235426332) (lf 11074084997) (lf 11074084997)) (node (lf 57727649128485) (lf 981896874993221672) (lf 57727649128485) (lf 57727649128485)) (node (lf 44535388921869) (lf 1130496974353940492) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906480301) (lf 909828289865531414) (lf 15906480301) (lf 15906480301))) (node (node (lf 1302673) (lf 14362001419) (lf 1302673) (lf 1302673)) (node (lf 16040452263) (lf 8486457131592242069548) (lf 16040452263) (lf 16040452263)) (node (lf 14295916739) (lf 1130511269750145062) (lf 14295916739) (lf 14295916739)) (node (lf 1693419988264583256) (lf 882793494874718240) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 117658348609682) (lf 1117009263874179096) (lf 117658348609682) (lf 117658348609682)) (node (lf 11584834534455804051482) (lf 1053954470104891450) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 52232909840411) (lf 828744803935240200) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244315) (lf 7969930279830390702118) (lf 3244315) (lf 3244315))) (node (node (lf 1318945) (lf 8633977032190565351452) (lf 1318945) (lf 1318945)) (node (lf 8412670170696942895236) (lf 125358553464916) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 107598678076773038304034852) (lf 6272568601973985820684) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3424597) (lf 972888577166475338) (lf 3424597) (lf 3424597)))) (node (node (node (lf 79791760533807327459983364) (lf 119856096297000) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1053937981860438154) (lf 1026940568519524392) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 114912724033677) (lf 1130507970141470742) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906513073) (lf 7010483408616565243930) (lf 15906513073) (lf 15906513073))) (node (node (lf 3288473609) (lf 1117021359777448042) (lf 3288473609) (lf 3288473609)) (node (lf 11879686289) (lf 9150611975841031946284) (lf 11879686289) (lf 11879686289)) (node (lf 121510599237829) (lf 1130534359763107882) (lf 121510599237829) (lf 121510599237829)) (node (lf 1941725) (lf 7453250307880231714852) (lf 1941725) (lf 1941725))) (node (node (lf 85232590831888008332066826) (lf 774704900767809564) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819308721) (lf 16643981370) (lf 12819308721) (lf 12819308721)) (node (lf 6241869909) (lf 7453223270889304653832) (lf 6241869909) (lf 6241869909)) (node (lf 3227943) (lf 909820590197129258) (lf 3227943) (lf 3227943))) (node (node (lf 11476967587) (lf 119857237147676) (lf 11476967587) (lf 11476967587)) (node (lf 1646665) (lf 9150621006130030886998) (lf 1646665) (lf 1646665)) (node (lf 135805726941351) (lf 828753600296828940) (lf 135805726941351) (lf 135805726941351)) (lf 3342687)))) (node (node (node (node (lf 548869) (lf 3424627) (lf 548869) (lf 548869)) (node (lf 15369347237) (lf 1035922479140667432) (lf 15369347237) (lf 15369347237)) (node (lf 119311039013001) (lf 137998776573974) (lf 119311039013001) (lf 119311039013001)) (node (lf 13355938164705535475786) (lf 7969903243938975268876) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 1155085) (lf 918834388870463542) (lf 1155085) (lf 1155085)) (node (lf 95119232770189) (lf 8633895976193365557292) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966989007) (lf 1130534358689366042) (lf 14966989007) (lf 14966989007)) (node (lf 2056371) (lf 936849887898239002) (lf 2056371) (lf 2056371))) (node (node (lf 1237139) (lf 963864884028997656) (lf 1237139) (lf 1237139)) (node (lf 65425170161687) (lf 116560447045686) (lf 65425170161687) (lf 65425170161687)) (node (lf 9076798002144061571222) (lf 138001460822078) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3514795) (lf 8191327236412815376420) (lf 3514795) (lf 3514795))) (node (node (lf 14832345243) (lf 8412490002516081475612) (lf 14832345243) (lf 14832345243)) (node (lf 14161633475) (lf 8412670172889455689804) (lf 14161633475) (lf 14161633475)) (node (lf 122610177982670) (lf 855785093397463048) (lf 122610177982670) (lf 122610177982670)) (node (lf 3391803) (lf 999906881764573252) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597587) (lf 3473789) (lf 1597587) (lf 1597587)) (node (lf 100067236438178) (lf 125351036928040) (lf 100067236438178) (lf 100067236438178)) (node (lf 129206375243971) (lf 1130511267736879112) (lf 129206375243971) (lf 129206375243971)) (node (lf 7315693645) (lf 6272631657866327261206) (lf 7315693645) (lf 7315693645))) (node (node (lf 7526974222789667537028) (lf 136348770959418) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7449468971) (lf 9150485875051465343020) (lf 7449468971) (lf 7449468971)) (node (lf 14027448521) (lf 1130500274499485732) (lf 14027448521) (lf 14027448521)) (node (lf 7986798647) (lf 7453232291282698944544) (lf 7986798647) (lf 7986798647))) (node (node (lf 1237015) (lf 136347495383064) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925142) (lf 9150611981338590085174) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136903762026697) (lf 1130534363252768862) (lf 136903762026697) (lf 136903762026697)) (node (lf 3211535) (lf 101166210678822) (lf 3211535) (lf 3211535))) (node (node (lf 6375858207) (lf 963856087936090140) (lf 6375858207) (lf 6375858207)) (node (lf 125908377182403) (lf 8486529206778466173004) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504007363) (lf 8191264170624869285896) (lf 15504007363) (lf 15504007363)) (node (lf 3195211) (lf 7969903271426765963326) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13221601413) (lf 981870490002604060) (lf 13221601413) (lf 13221601413)) (node (lf 58827026571307) (lf 1053954470104891432) (lf 58827026571307) (lf 58827026571307)) (node (lf 59928820162573) (lf 1130514566540247052) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449960527) (lf 1071957876451164182) (lf 7449960527) (lf 7449960527))) (node (node (lf 1433739) (lf 1026940571136852058) (lf 1433739) (lf 1433739)) (node (lf 26941189365801) (lf 8412679162496524402732) (lf 26941189365801) (lf 26941189365801)) (node (lf 14430134419) (lf 1130522264866586662) (lf 14430134419) (lf 14430134419)) (node (lf 136905708208312) (lf 8781559994178788212768) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 18143619768329) (lf 14630469656) (lf 18143619768329) (lf 18143619768329)) (node (lf 4094124077) (lf 1053958868151468090) (lf 4094124077) (lf 4094124077)) (node (lf 12765561280206010400794) (lf 5903651732698609958920) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3490077) (lf 7969786166841337839658) (lf 3490077) (lf 3490077))) (node (node (lf 1297054836638056464) (lf 8486421093999130017820) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 15503794371) (lf 8486529211176512684116) (lf 15503794371) (lf 15503794371)) (node (lf 129757741858980) (lf 6051225687487578062860) (lf 129757741858980) (lf 129757741858980)) (node (lf 3359063) (lf 1071975465952804952) (lf 3359063) (lf 3359063)))) (node (node (node (lf 110510650499205) (lf 125351036780555) (lf 110510650499205) (lf 110510650499205)) (node (lf 26941055131685) (lf 15301640232) (lf 26941055131685) (lf 26941055131685)) (node (lf 130305886822541) (lf 1130525562327777302) (lf 130305886822541) (lf 130305886822541)) (node (lf 15973613744) (lf 6493992588950267789338) (lf 15973613744) (lf 15973613744))) (node (node (lf 5436219409) (lf 900805692213133336) (lf 5436219409) (lf 5436219409)) (node (lf 3959840787) (lf 1026920777309962294) (lf 3959840787) (lf 3959840787)) (node (lf 990910679573217476) (lf 1130517867491098672) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 7986733119) (lf 7010555471708161441828) (lf 7986733119) (lf 7986733119))) (node (node (lf 120407060603027) (lf 918820090991149084) (lf 120407060603027) (lf 120407060603027)) (node (lf 104465954111648) (lf 1053968763756265530) (lf 104465954111648) (lf 104465954111648)) (node (lf 6241820701) (lf 6494001586253917896712) (lf 6241820701) (lf 6241820701)) (node (lf 3195179) (lf 972878686393663536) (lf 3195179) (lf 3195179))) (node (node (lf 12013854883) (lf 9150566931048665137180) (lf 12013854883) (lf 12013854883)) (node (lf 57730333745221) (lf 128657491050586) (lf 57730333745221) (lf 57730333745221)) (node (lf 66527500755045) (lf 7969759128750899150860) (lf 66527500755045) (lf 66527500755045)) (lf 3424613)))) (node (node (node (node (lf 286739) (lf 3408249) (lf 286739) (lf 286739)) (node (lf 1368103) (lf 918834384642424872) (lf 1368103) (lf 1368103)) (node (lf 58829174317131) (lf 138002266234954) (lf 58829174317131) (lf 58829174317131)) (node (lf 130307900137643) (lf 972854492306014220) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 42334217805837) (lf 12214951990) (lf 42334217805837) (lf 42334217805837)) (node (lf 792728653582860428) (lf 954857684640153644) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040714443) (lf 1130500274231050272) (lf 16040714443) (lf 16040714443)) (node (lf 1126035161941164210) (lf 8191210137324945391642) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 10403111059) (lf 1116987273641295896) (lf 10403111059) (lf 10403111059)) (node (lf 11437512780695877238806) (lf 8486466144289054965814) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 48934106603545) (lf 1130534361507938372) (lf 48934106603545) (lf 48934106603545)) (node (lf 3211529) (lf 7453250308979743342630) (lf 3211529) (lf 3211529))) (node (node (lf 14832345229) (lf 819740897981153308) (lf 14832345229) (lf 14832345229)) (node (lf 46734412161093) (lf 117661435084876) (lf 46734412161093) (lf 46734412161093)) (node (lf 122609909481630) (lf 972878683709308936) (lf 122609909481630) (lf 122609909481630)) (node (lf 3522875) (lf 999910180299456586) (lf 3522875) (lf 3522875)))) (node (node (node (lf 872488965) (lf 3383707) (lf 872488965) (lf 872488965)) (node (lf 1035927981531652258) (lf 918844280247222312) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8634004080183119200394) (lf 1130525561388253192) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906726117) (lf 828753600967917590) (lf 15906726117) (lf 15906726117))) (node (node (lf 253969) (lf 13691347020) (lf 253969) (lf 253969)) (node (lf 11879702699) (lf 112161729380396) (lf 11879702699) (lf 11879702699)) (node (lf 14027399313) (lf 1130525563267301412) (lf 14027399313) (lf 14027399313)) (node (lf 16712130743) (lf 909828290536620064) (lf 16712130743) (lf 16712130743))) (node (node (lf 84022336846697872777953286) (lf 963882476215304216) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1515703) (lf 981894675969933370) (lf 1515703) (lf 1515703)) (node (lf 1117012018962530504) (lf 7010393326728413020168) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3326223) (lf 7453367402570055188518) (lf 3326223) (lf 3326223))) (node (node (lf 14966595743) (lf 1035913683047759900) (lf 14966595743) (lf 14966595743)) (node (lf 125908377215173) (lf 117661971955796) (lf 125908377215173) (lf 125908377215173)) (node (lf 8634112179769926238370) (lf 936823496263729160) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3457357) (lf 909834883848290372) (lf 3457357) (lf 3457357)))) (node (node (node (lf 73735) (lf 1116978478823964700) (lf 73735) (lf 73735)) (node (lf 90068884478223274941366282) (lf 1026937269984591912) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912724082885) (lf 1130534357749841932) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040943823) (lf 7969876227838769135638) (lf 16040943823) (lf 16040943823))) (node (node (lf 1695919) (lf 15301959780) (lf 1695919) (lf 1695919)) (node (lf 1369121227842879504) (lf 8486484153190006341676) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1744981) (lf 1130500274902138922) (lf 1744981) (lf 1744981)) (node (lf 2056411) (lf 6494001601647080685604) (lf 2056411) (lf 2056411))) (node (node (lf 1269787) (lf 15301640216) (lf 1269787) (lf 1269787)) (node (lf 34638576148527) (lf 14630469690) (lf 34638576148527) (lf 34638576148527)) (node (lf 121510733373595) (lf 6272613635771236352008) (lf 121510733373595) (lf 121510733373595)) (node (lf 3244321) (lf 999900283755282474) (lf 3244321) (lf 3244321))) (node (node (lf 88521290514576) (lf 116558702215196) (lf 88521290514576) (lf 88521290514576)) (node (lf 14430101699) (lf 119861129461846) (lf 14430101699) (lf 14430101699)) (node (lf 1892455) (lf 7010456379322219577356) (lf 1892455) (lf 1892455)) (lf 3391835))) (node (node (node (lf 13422895236) (lf 819749693805658123) (lf 13422895236) (lf 13422895236)) (node (lf 33538124898341) (lf 1035953265466703912) (lf 33538124898341) (lf 33538124898341)) (node (lf 8707854109071898132620) (lf 1130493676758532122) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974931) (lf 6272640667264605274138) (lf 974931) (lf 974931))) (node (node (lf 14026940557) (lf 94560953106456) (lf 14026940557) (lf 14026940557)) (node (lf 12282388643) (lf 7822320307239519846454) (lf 12282388643) (lf 12282388643)) (node (lf 12618104419557713788950) (lf 1130534360165761072) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 210014640521278) (lf 855785095276511268) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 981870491076804746) (lf 10469310492) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 12349472928) (lf 8634031099575349706824) (lf 12349472928) (lf 12349472928)) (node (lf 14832853149) (lf 7674593206973476683784) (lf 14832853149) (lf 14832853149)) (node (lf 3326251) (lf 7969876242132420296752) (lf 3326251) (lf 3326251))) (node (node (lf 8338730055520019054755) (lf 136349911810076) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933703852041) (lf 9150612001129799385178) (lf 48933703852041) (lf 48933703852041)) (node (lf 66527500754985) (lf 792710507210866700) (lf 66527500754985) (lf 66527500754985)) (lf 3457383)))) (node (node (node (node (lf 1138821) (lf 3506553) (lf 1138821) (lf 1138821)) (node (lf 88858040197222780681601030) (lf 1026920777309929512) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 58829979639883) (lf 1130488177992351752) (lf 58829979639883) (lf 58829979639883)) (node (lf 9224444023324234498250) (lf 828747003898052630) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 95118293082253) (lf 112159514787898) (lf 95118293082253) (lf 95118293082253)) (node (lf 1062946280693858444) (lf 1026915279751823404) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1712209) (lf 1130514567882424352) (lf 1712209) (lf 1712209)) (node (lf 2023543) (lf 7969903251635556663322) (lf 2023543) (lf 2023543))) (node (node (lf 14161240211) (lf 12214255640) (lf 14161240211) (lf 14161240211)) (node (lf 105015777091751) (lf 8412697182392592056374) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526426865737) (lf 138002266128458) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326217) (lf 7969786164642314584102) (lf 3326217) (lf 3326217))) (node (node (lf 2214846487) (lf 8043600157037493141532) (lf 2214846487) (lf 2214846487)) (node (lf 55531042021381) (lf 8412697194487219961932) (lf 55531042021381) (lf 55531042021381)) (node (lf 7181475939) (lf 7453340364479616499720) (lf 7181475939) (lf 7181475939)) (node (lf 3309887) (lf 114361558171728) (lf 3309887) (lf 3309887)))) (node (node (node (lf 4630618117) (lf 9328607256) (lf 4630618117) (lf 4630618117)) (node (lf 26940786663433) (lf 1035937872303685672) (lf 26940786663433) (lf 26940786663433)) (node (lf 1679437) (lf 1130488178260787212) (lf 1679437) (lf 1679437)) (node (lf 1941709) (lf 6494019608349008805910) (lf 1941709) (lf 1941709))) (node (node (lf 647199) (lf 1117004867103031372) (lf 647199) (lf 647199)) (node (lf 11745452199) (lf 9150503889449974857772) (lf 11745452199) (lf 11745452199)) (node (lf 6107603027) (lf 1130500274633703462) (lf 6107603027) (lf 6107603027)) (node (lf 1117028512710705334) (lf 1071957877122252832) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 118208171532435) (lf 14227767320) (lf 118208171532435) (lf 118208171532435)) (node (lf 33539064422427) (lf 981896874993221690) (lf 33539064422427) (lf 33539064422427)) (node (lf 52233044189259) (lf 7969624018563054534664) (lf 52233044189259) (lf 52233044189259)) (node (lf 3293463) (lf 7674755353052736733222) (lf 3293463) (lf 3293463))) (node (node (lf 12819095703) (lf 7822320292945868685340) (lf 12819095703) (lf 12819095703)) (node (lf 125907840311429) (lf 9150548947436481200212) (lf 125907840311429) (lf 125907840311429)) (node (lf 57731139018789) (lf 1071931485487693832) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244369) (lf 972885278631592004) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13745036271621) (lf 100064886702120) (lf 13745036271621) (lf 13745036271621)) (node (lf 129204361732267) (lf 981902372551442472) (lf 129204361732267) (lf 129204361732267)) (node (lf 130305886871749) (lf 1130494776001740822) (lf 130305886871749) (lf 130305886871749)) (node (lf 1076488969238724782) (lf 909809595080851478) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 2214731789) (lf 16643981323) (lf 2214731789) (lf 2214731789)) (node (lf 11879702701) (lf 128654404042796) (lf 11879702701) (lf 11879702701)) (node (lf 12544308438262711230532) (lf 1130517867088445482) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 761917) (lf 7969741127546529169444) (lf 761917) (lf 761917))) (node (node (lf 50031738724379) (lf 1035953265466703896) (lf 50031738724379) (lf 50031738724379)) (node (lf 11732412989545260630046) (lf 1117012562409111610) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 9224371956933029609626) (lf 6125057697579801018376) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3195173) (lf 882798992432857130) (lf 3195173) (lf 3195173))) (node (node (lf 2886000675) (lf 9150539909450900865052) (lf 2886000675) (lf 2886000675)) (node (lf 126457663258818) (lf 126458199326806) (lf 126457663258818) (lf 126457663258818)) (node (lf 108203214782563847118798886) (lf 6272631652368769122316) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3162463))) (node (node (node (lf 106507) (lf 981879286095626284) (lf 106507) (lf 106507)) (node (lf 33538393350157) (lf 1117021358502264872) (lf 33538393350157) (lf 33538393350157)) (node (lf 5436465227) (lf 138001058578458) (lf 5436465227) (lf 5436465227)) (node (lf 679987) (lf 828755800259641370) (lf 679987) (lf 679987))) (node (node (lf 11879587985) (lf 116553870016536) (lf 11879587985) (lf 11879587985)) (node (lf 1466533) (lf 8633977046484216512566) (lf 1466533) (lf 1466533)) (node (lf 16577667287) (lf 138003608961118) (lf 16577667287) (lf 16577667287)) (node (lf 3219847) (lf 855774096133701668) (lf 3219847) (lf 3219847))) (node (node (lf 33537319477275) (lf 6715389547731715719196) (lf 33537319477275) (lf 33537319477275)) (node (lf 6644392003) (lf 125357748158536) (lf 6644392003) (lf 6644392003)) (node (lf 995415378645057692) (lf 7010528434717234380808) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 3211569) (lf 936853188446388286) (lf 3211569) (lf 3211569))) (node (node (lf 10773096719422698307588) (lf 94561892663336) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 14564270277) (lf 136354743648356) (lf 14564270277) (lf 14564270277)) (node (lf 57731139051561) (lf 936849886958714892) (lf 57731139051561) (lf 57731139051561)) (lf 3457387))))) (node (node (node (node (node (lf 90117) (lf 3482023) (lf 90117) (lf 90117)) (node (lf 125905692565667) (lf 981879282806915112) (lf 125905692565667) (lf 125905692565667)) (node (lf 119311039013061) (lf 9150639028225121796196) (lf 119311039013061) (lf 119311039013061)) (node (lf 61030076801067) (lf 7969876222341210996748) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1269899) (lf 100059450884103) (lf 1269899) (lf 1269899)) (node (lf 97318390292645) (lf 8043600165833586163756) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449862223) (lf 1130522264061280282) (lf 7449862223) (lf 7449862223)) (node (lf 2023603) (lf 7453277323980437848090) (lf 2023603) (lf 2023603))) (node (node (lf 1812127763) (lf 900814488306286616) (lf 1812127763) (lf 1812127763)) (node (lf 34638307680279) (lf 8633995060882726027318) (lf 34638307680279) (lf 34638307680279)) (node (lf 16577716439) (lf 1130517868430622782) (lf 16577716439) (lf 16577716439)) (node (lf 3293443) (lf 7969903257133114802212) (lf 3293443) (lf 3293443))) (node (node (lf 10805813403) (lf 7895981168451274506268) (lf 10805813403) (lf 10805813403)) (node (lf 1663171) (lf 9150611991234194735176) (lf 1663171) (lf 1663171)) (node (lf 6376087583) (lf 7453277314084833198088) (lf 6376087583) (lf 6376087583)) (node (lf 3408183) (lf 909834889216999492) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1335435) (lf 3391869) (lf 1335435) (lf 1335435)) (node (lf 127005338427555) (lf 116553870164008) (lf 127005338427555) (lf 127005338427555)) (node (lf 99740291233317385788735498) (lf 1130500272620437512) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315742821) (lf 7010483406417541988374) (lf 7315742821) (lf 7315742821))) (node (node (lf 112711552835717) (lf 125353654517818) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449485359) (lf 7822320301741961707564) (lf 7449485359) (lf 7449485359)) (node (lf 1513254010252492816) (lf 1130534359092019232) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 974951) (lf 6272631663363885400096) (lf 974951) (lf 974951))) (node (node (lf 1745053) (lf 475160) (lf 1745053) (lf 1745053)) (node (lf 105015642742935) (lf 136351656640566) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311441764553) (lf 1130525566756962392) (lf 119311441764553) (lf 119311441764553)) (node (lf 3293453) (lf 936849888703545382) (lf 3293453) (lf 3293453))) (node (node (lf 6375596059) (lf 900805692213379100) (lf 6375596059) (lf 6375596059)) (node (lf 117111478853827) (lf 126457528238156) (lf 117111478853827) (lf 117111478853827)) (node (lf 15369789635) (lf 882780300735184904) (lf 15369789635) (lf 15369789635)) (node (lf 3227973) (lf 7453367415764194721854) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221568645) (lf 819740903416971292) (lf 13221568645) (lf 13221568645)) (node (lf 57727112224777) (lf 13690830888) (lf 57727112224777) (lf 57727112224777)) (node (lf 42336231399437) (lf 1130500272888872972) (lf 42336231399437) (lf 42336231399437)) (node (lf 1957999) (lf 972878684648833046) (lf 1957999) (lf 1957999))) (node (node (lf 1433745) (lf 14362435670) (lf 1433745) (lf 1433745)) (node (lf 16040583343) (lf 8634031084182186917932) (lf 16040583343) (lf 16040583343)) (node (lf 14295916691) (lf 909818392046288934) (lf 14295916691) (lf 14295916691)) (node (lf 1693419988130267224) (lf 7674755349754201849888) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 117659959222418) (lf 14362001432) (lf 117659959222418) (lf 117659959222418)) (node (lf 11584834534455803985946) (lf 1117004865827602490) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 50033349713947) (lf 7453160220494521352200) (lf 50033349713947) (lf 50033349713947)) (node (lf 3277083) (lf 936839988938145830) (lf 3277083) (lf 3277083))) (node (node (lf 10625473221738958618640) (lf 8043699236229295472668) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 8412670172895966150788) (lf 126458065109076) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 130307497681061) (lf 6493929530858903093260) (lf 130307497681061) (lf 130307497681061)) (node (lf 3473749) (lf 8781623067663315697738) (lf 3473749) (lf 3473749)))) (node (node (node (lf 79791760605864921497911300) (lf 327687) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1053936882281627786) (lf 1035947767908483112) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 121510062301325) (lf 1130514567211335702) (lf 121510062301325) (lf 121510062301325)) (node (lf 15973843152) (lf 7453205266386399789082) (lf 15973843152) (lf 15973843152))) (node (node (lf 5435957257) (lf 85764591550488) (lf 5435957257) (lf 5435957257)) (node (lf 1450129) (lf 918834384642457654) (lf 1450129) (lf 1450129)) (node (lf 14832836821) (lf 138001058758704) (lf 14832836821) (lf 14832836821)) (node (lf 16779149532) (lf 7969759141945038684196) (lf 16779149532) (lf 16779149532))) (node (node (lf 85232590957989897477251082) (lf 819740897712603164) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12819308705) (lf 1035953265466703930) (lf 12819308705) (lf 12819308705)) (node (lf 6241869901) (lf 7969732104954111623176) (lf 6241869901) (lf 6241869901)) (node (lf 3260711) (lf 972870984980430890) (lf 3260711) (lf 3260711))) (node (node (lf 12013838499) (lf 8412697168098940895260) (lf 12013838499) (lf 12013838499)) (node (lf 48933703852101) (lf 9150639020528540401750) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040911015) (lf 7453232280287582666764) (lf 16040911015) (lf 16040911015)) (lf 3514795)))) (node (node (node (node (lf 286727) (lf 3506547) (lf 286727) (lf 286727)) (node (lf 125905692565637) (lf 1053936877918584872) (lf 125905692565637) (lf 125905692565637)) (node (lf 972891882211803272) (lf 137999716098084) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 13355938164705535475754) (lf 909804097522712588) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 24740152582149) (lf 981884783653765174) (lf 24740152582149) (lf 24740152582149)) (node (lf 97318390243469) (lf 9150404810258172526636) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040730831) (lf 1130493677161185312) (lf 16040730831) (lf 16040730831)) (node (lf 1859795) (lf 999900282681540634) (lf 1859795) (lf 1859795))) (node (node (lf 1269907) (lf 11543085080) (lf 1269907) (lf 1269907)) (node (lf 11437260579116744491030) (lf 9150539923744552026166) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1777753) (lf 1130534361105285182) (lf 1777753) (lf 1777753)) (node (lf 3547567) (lf 972867686445547556) (lf 3547567) (lf 3547567))) (node (node (lf 10805813389) (lf 8486276978811053899804) (lf 10805813389) (lf 10805813389)) (node (lf 15235375299) (lf 8486457149184428113996) (lf 15235375299) (lf 15235375299)) (node (lf 1004422578034032798) (lf 882806691161735176) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3440955) (lf 107764488405060) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597603) (lf 3506557) (lf 1597603) (lf 1597603)) (node (lf 126455515504802) (lf 126450682773544) (lf 126455515504802) (lf 126455515504802)) (node (lf 129207314784459) (lf 1130514566271811592) (lf 129207314784459) (lf 129207314784459)) (node (lf 7315693613) (lf 6493992586751244533782) (lf 7315693613) (lf 7315693613))) (node (node (lf 7527046280383705464964) (lf 13422362631) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228243495) (lf 7822338316140471222316) (lf 4228243495) (lf 4228243495)) (node (lf 14027432137) (lf 138001058660388) (lf 14027432137) (lf 14027432137)) (node (lf 7986667575) (lf 7674593220167616217120) (lf 7986667575) (lf 7986667575))) (node (node (lf 47832447000599) (lf 13422362648) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076626847213796245654) (lf 918844280247222330) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1117012018962530504) (lf 138004682096744) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3244303) (lf 1071957877524906022) (lf 3244303) (lf 3244303))) (node (node (lf 10805829787) (lf 981870486714007580) (lf 10805829787) (lf 10805829787)) (node (lf 117111747322053) (lf 8634103159368411021388) (lf 117111747322053) (lf 117111747322053)) (node (lf 15504007331) (lf 909801898499457032) (lf 15504007331) (lf 15504007331)) (node (lf 3244363) (lf 8191264200311683235902) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1351813) (lf 10470121500) (lf 1351813) (lf 1351813)) (node (lf 58827831877675) (lf 1117004865827602472) (lf 58827831877675) (lf 58827831877675)) (node (lf 51132458639373) (lf 1130517865075179532) (lf 51132458639373) (lf 51132458639373)) (node (lf 7449927759) (lf 7453340372176197894166) (lf 7449927759) (lf 7449927759))) (node (node (lf 1695883) (lf 1053962168901124186) (lf 1695883) (lf 1695883)) (node (lf 26941055115281) (lf 9150548925446248644652) (lf 26941055115281) (lf 26941055115281)) (node (lf 14698569923) (lf 1130525563401519142) (lf 14698569923) (lf 14698569923)) (node (lf 136905708208312) (lf 936836690403262496) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 48930482233367) (lf 1035947767908483096) (lf 48930482233367) (lf 48930482233367)) (node (lf 4094124061) (lf 1117009263874179130) (lf 4094124061) (lf 4094124061)) (node (lf 122610379350219) (lf 828747002958528520) (lf 122610379350219) (lf 122610379350219)) (node (lf 3522845) (lf 792726999885283370) (lf 3522845) (lf 3522845))) (node (node (lf 1297054836638023696) (lf 8633995046589074866204) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 14430101705) (lf 8634103163766457532500) (lf 14430101705) (lf 14430101705)) (node (lf 125909249589412) (lf 6125012663782550487052) (lf 125909249589412) (lf 125909249589412)) (lf 3424599))) (node (node (node (lf 9664798852) (lf 125353654517800) (lf 9664798852) (lf 9664798852)) (node (lf 33538393350187) (lf 15435874344) (lf 33538393350187) (lf 33538393350187)) (node (lf 8707854109071898132676) (lf 137998776467478) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15839396016) (lf 7010501423015074758682) (lf 15839396016) (lf 15839396016))) (node (node (lf 9731940489) (lf 954848888546885656) (lf 9731940489) (lf 9731940489)) (node (lf 1499315) (lf 1035927976698921014) (lf 1499315) (lf 1499315)) (node (lf 1761367) (lf 1130522265537675312) (lf 1761367) (lf 1761367)) (node (lf 7449862207) (lf 7453277329477995986980) (lf 7449862207) (lf 7449862207))) (node (node (lf 711654513434574986) (lf 954848888546983964) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 12752191664) (lf 112163608428616) (lf 12752191664) (lf 12752191664)) (node (lf 6241755165) (lf 828753600028393480) (lf 6241755165) (lf 6241755165)) (node (lf 3244331) (lf 999900284157935664) (lf 3244331) (lf 3244331))) (node (node (lf 15235080355) (lf 125354795368476) (lf 15235080355) (lf 15235080355)) (node (lf 48933166948361) (lf 136354072559706) (lf 48933166948361) (lf 48933166948361)) (node (lf 57731273498697) (lf 765688909446594572) (lf 57731273498697) (lf 57731273498697)) (lf 3457381)))) (node (node (node (node (lf 548883) (lf 3424633) (lf 548883) (lf 548883)) (node (lf 30239321546787) (lf 954863182198259752) (lf 30239321546787) (lf 30239321546787)) (node (lf 50032947060803) (lf 138003608412254) (lf 50032947060803) (lf 50032947060803)) (node (lf 131407411962059) (lf 5903651740395191353366) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 80999653353768227677749252) (lf 1026920777309929483) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1062946280693907620) (lf 963864884029112364) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1827023) (lf 138001058627616) (lf 1827023) (lf 1827023)) (node (lf 991349) (lf 7453367395972985421850) (lf 991349) (lf 991349))) (node (node (lf 12013723795) (lf 900819985864507416) (lf 12013723795) (lf 12013723795)) (node (lf 11437512784544503480342) (lf 8634040096878999814198) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 66526426882121) (lf 1130517869235929162) (lf 66526426882121) (lf 66526426882121)) (node (lf 3227913) (lf 765703203097755686) (lf 3227913) (lf 3227913))) (node (node (lf 990879889489084556) (lf 7379517370382741323804) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 55530505183301) (lf 8412679180088710447180) (lf 55530505183301) (lf 55530505183301)) (node (lf 1004422578034032798) (lf 999900281473581064) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3211583) (lf 111063023288394) (lf 3211583) (lf 3211583)))) (node (node (node (lf 2483101701) (lf 3408255) (lf 2483101701) (lf 2483101701)) (node (lf 26940786663461) (lf 954873077803057192) (lf 26940786663461) (lf 26940786663461)) (node (lf 8634058124478226456714) (lf 137997836943368) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 15906726093) (lf 7453232285785140805654) (lf 15906726093) (lf 15906726093))) (node (node (lf 385041) (lf 1026932874555457612) (lf 385041) (lf 385041)) (node (lf 11879702695) (lf 8412634126500250615852) (lf 11879702695) (lf 11879702695)) (node (lf 941365585509941392) (lf 137999715991588) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16577781975) (lf 972878685319921696) (lf 16577781975) (lf 16577781975))) (node (node (lf 84023517438318590189256710) (lf 13690830872) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16711622839) (lf 13422362682) (lf 16711622839) (lf 16711622839)) (node (lf 136354006221000) (lf 7231754255613330292744) (lf 136354006221000) (lf 136354006221000)) (node (lf 3162391) (lf 7674728331454972461094) (lf 3162391) (lf 3162391))) (node (node (lf 10671579287) (lf 1053928081825677340) (lf 10671579287) (lf 10671579287)) (node (lf 117111478853765) (lf 8412679184486756958292) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876069) (lf 8191327221019652587528) (lf 1876069) (lf 1876069)) (node (lf 3490125) (lf 7969930296323065118788) (lf 3490125) (lf 3490125)))) (node (node (node (lf 188423) (lf 94560953106439) (lf 188423) (lf 188423)) (node (lf 90068884532267570048622602) (lf 1035944469373550632) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 121510062301387) (lf 1130488178931875862) (lf 121510062301387) (lf 121510062301387)) (node (lf 16040943791) (lf 7674755344256643710998) (lf 16040943791) (lf 16040943791))) (node (node (lf 927837191354318986) (lf 15435874315) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 1369121227842846736) (lf 8634058105779951190060) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 102762974726248130400632900) (lf 138001058709546) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 958557) (lf 828753601907441700) (lf 958557) (lf 958557))) (node (node (lf 50029859676187) (lf 15435874328) (lf 50029859676187) (lf 50029859676187)) (node (lf 34638576148511) (lf 1026940568519524410) (lf 34638576148511) (lf 34638576148511)) (node (lf 122610245001371) (lf 828750301493461000) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277089) (lf 101166479114282) (lf 3277089) (lf 3277089))) (node (node (lf 1335331) (lf 8412670146501176623132) (lf 1335331) (lf 1335331)) (node (lf 15503909059) (lf 8634058128869695373398) (lf 15503909059) (lf 15503909059)) (node (lf 57731273482279) (lf 7453178237092054122508) (lf 57731273482279) (lf 57731273482279)) (lf 3440987))) (node (node (node (lf 13422952585) (lf 94561892663303) (lf 13422952585) (lf 13422952585)) (node (lf 24741897609229) (lf 1053967664244621352) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854107422429315212) (lf 1130494776270176282) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974899) (lf 828753601236353050) (lf 974899) (lf 974899))) (node (node (lf 10805715081) (lf 3892641816) (lf 10805715081) (lf 10805715081)) (node (lf 12282388627) (lf 7896107283534492270646) (lf 12282388627) (lf 12282388627)) (node (lf 14564384979) (lf 138001461477438) (lf 14564384979) (lf 14564384979)) (node (lf 3162371) (lf 909828290805055524) (lf 3162371) (lf 3162371))) (node (node (lf 981871590588432522) (lf 1026906483658653724) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1597507) (lf 117661166649416) (lf 1597507) (lf 1597507)) (node (lf 14832804045) (lf 7969741112153366380552) (lf 14832804045) (lf 14832804045)) (node (lf 3391789) (lf 7969903263730184568880) (lf 3391789) (lf 3391789))) (node (node (lf 1351717) (lf 8634103132980131954716) (lf 1351717) (lf 1351717)) (node (lf 57729796874249) (lf 8634112174264247173210) (lf 57729796874249) (lf 57729796874249)) (node (lf 57731273269289) (lf 855785093665898508) (lf 57731273269289) (lf 57731273269289)) (lf 3359083)))) (node (node (node (node (lf 1204357) (lf 3539321) (lf 1204357) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 1035927976698888232) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 58829979607107) (lf 1130491476527284232) (lf 58829979607107) (lf 58829979607107)) (node (lf 9224444023324234498218) (lf 7010456384819777716246) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 112710479126669) (lf 116557561364538) (lf 112710479126669) (lf 112710479126669)) (node (lf 1433647) (lf 1035922479140782124) (lf 1433647) (lf 1433647)) (node (lf 44535523156041) (lf 1130517866417356832) (lf 44535523156041) (lf 44535523156041)) (node (lf 991351) (lf 8191264180520473935898) (lf 991351) (lf 991351))) (node (node (lf 1286291) (lf 1116992771199516696) (lf 1286291) (lf 1286291)) (node (lf 105015777091735) (lf 9150566945342316298294) (lf 105015777091735) (lf 105015777091735)) (node (lf 48933972287513) (lf 1130534361910591562) (lf 48933972287513) (lf 48933972287513)) (node (lf 3178765) (lf 792724800862027814) (lf 3178765) (lf 3178765))) (node (node (lf 4228128799) (lf 100066027552796) (lf 4228128799) (lf 4228128799)) (node (lf 97926090784102505085681668) (lf 8486484170782192386124) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6778806307) (lf 855758702970912776) (lf 6778806307) (lf 6778806307)) (node (lf 3350935) (lf 118759604682840) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630814725) (lf 196619) (lf 4630814725) (lf 4630814725)) (node (lf 57727649128487) (lf 1117002666804314152) (lf 57727649128487) (lf 57727649128487)) (node (lf 44535388921925) (lf 1130491476795719692) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941677) (lf 7453250300183650320406) (lf 1941677) (lf 1941677))) (node (node (lf 647215) (lf 14228217940) (lf 647215) (lf 647215)) (node (lf 12819226795) (lf 7896161321232462676012) (lf 12819226795) (lf 12819226795)) (node (lf 6107619411) (lf 101166210785318) (lf 6107619411) (lf 6107619411)) (node (lf 2039929) (lf 7453340377673756033056) (lf 2039929) (lf 2039929))) (node (node (lf 118209782145171) (lf 1026937269984591896) (lf 118209782145171) (lf 118209782145171)) (node (lf 34638576050203) (lf 13690830906) (lf 34638576050203) (lf 34638576050203)) (node (lf 52233044189211) (lf 5682272789415183171592) (lf 52233044189211) (lf 52233044189211)) (node (lf 3326231) (lf 7969903258232626429990) (lf 3326231) (lf 3326231))) (node (node (lf 14966579351) (lf 8043681221830785957916) (lf 14966579351) (lf 14966579351)) (node (lf 8412670172896167502018) (lf 119860995244116) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 107598678076773038304280644) (lf 5682272791614206427148) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3260753) (lf 1071964470836527172) (lf 3260753) (lf 3260753)))) (node (node (node (lf 22541666230281) (lf 9328607272) (lf 22541666230281) (lf 22541666230281)) (node (lf 129204227498147) (lf 14362001448) (lf 129204227498147) (lf 129204227498147)) (node (lf 112713566560397) (lf 1130496975025029142) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040960209) (lf 8781559988681230073878) (lf 16040960209) (lf 16040960209))) (node (node (lf 3288473613) (lf 16644137080) (lf 3288473613) (lf 3288473613)) (node (lf 1450159) (lf 136350985551916) (lf 1450159) (lf 1450159)) (node (lf 14564368595) (lf 1130522265135022122) (lf 14564368595) (lf 14564368595)) (node (lf 1711431637323710524) (lf 747687705076613156) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 50031738740763) (lf 1053967664244621336) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819292335) (lf 15301640250) (lf 12819292335) (lf 12819292335)) (node (lf 9224362949183415074970) (lf 6493992579054663139336) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3227941) (lf 7674755355251759988778) (lf 3227941) (lf 3227941))) (node (node (lf 3422904355) (lf 8043744272225569259548) (lf 3422904355) (lf 3422904355)) (node (lf 126458200129730) (lf 128657222615126) (lf 126458200129730) (lf 126458200129730)) (node (lf 16040911075) (lf 7453223273088327909388) (lf 16040911075) (lf 16040911075)) (lf 3211615))) (node (node (node (lf 221195) (lf 11543863340) (lf 221195) (lf 221195)) (node (lf 90671650296583557193433100) (lf 819749694074175532) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 6376005711) (lf 1130507970409906202) (lf 6376005711) (lf 6376005711)) (node (lf 13651122103079349665842) (lf 7010528444612839030810) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 14027071633) (lf 327704) (lf 14027071633) (lf 14027071633)) (node (lf 1515685) (lf 7822338321638029361206) (lf 1515685) (lf 1515685)) (node (lf 14564384919) (lf 16845832296) (lf 14564384919) (lf 14564384919)) (node (lf 3227907) (lf 7453367401470543560740) (lf 3227907) (lf 3227907))) (node (node (lf 51129505521691) (lf 774704901707366428) (lf 51129505521691) (lf 51129505521691)) (node (lf 1614019) (lf 126457259802696) (lf 1614019) (lf 1614019)) (node (lf 1826911) (lf 7453250292487068925960) (lf 1826911) (lf 1826911)) (node (lf 3244337) (lf 972881985465417790) (lf 3244337) (lf 3244337))) (node (node (lf 88255274378863047984037892) (lf 900814488306286632) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13490495625) (lf 128658296356966) (lf 13490495625) (lf 13490495625)) (node (lf 66527500509225) (lf 101164465848332) (lf 66527500509225) (lf 66527500509225)) (lf 3162479))))) (node (node (node (node (node (lf 155653) (lf 3359091) (lf 155653) (lf 155653)) (node (lf 15369281699) (lf 11543085096) (lf 15369281699) (lf 15369281699)) (node (lf 114912455598217) (lf 137997837049864) (lf 114912455598217) (lf 114912455598217)) (node (lf 61030076604459) (lf 882782499758440460) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1400971) (lf 100064886734902) (lf 1400971) (lf 1400971)) (node (lf 97318390292621) (lf 100067101294636) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027448523) (lf 1130525562596212762) (lf 14027448523) (lf 14027448523)) (node (lf 2056419) (lf 882806692369694746) (lf 2056419) (lf 2056419))) (node (node (lf 3422773267) (lf 918828887084204056) (lf 3422773267) (lf 3422773267)) (node (lf 34638307581975) (lf 9150503894947532996662) (lf 34638307581975) (lf 34638307581975)) (node (lf 14967038103) (lf 1130522266477199422) (lf 14967038103) (lf 14967038103)) (node (lf 3318163) (lf 909817291662245924) (lf 3318163) (lf 3318163))) (node (node (lf 88521223397517) (lf 8043555121041219354652) (lf 88521223397517) (lf 88521223397517)) (node (lf 1728707) (lf 9150620998433449492552) (lf 1728707) (lf 1728707)) (node (lf 12913148743045081579550) (lf 7969786148149640167432) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3522871) (lf 936856486981271620) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597579) (lf 3416479) (lf 1597579) (lf 1597579)) (node (lf 127005875298467) (lf 119852807700520) (lf 127005875298467) (lf 127005875298467)) (node (lf 120410416455883) (lf 138001058430984) (lf 120410416455883) (lf 120410416455883)) (node (lf 7315742797) (lf 7453205264187376533526) (lf 7315742797) (lf 7315742797))) (node (node (lf 112711552966797) (lf 128649974464519) (lf 112711552966797) (lf 112711552966797)) (node (lf 3154468903) (lf 7896107278036934131756) (lf 3154468903) (lf 3154468903)) (node (lf 1513254010118275088) (lf 1130494776941264932) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 974935) (lf 7453223284083444187168) (lf 974935) (lf 974935))) (node (node (lf 1745029) (lf 125351036928024) (lf 1745029) (lf 1745029)) (node (lf 7010591510958326464662) (lf 8486529194683838267446) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136903762043093) (lf 1130534362850115672) (lf 136903762043093) (lf 136903762043093)) (node (lf 3326221) (lf 972878685722574886) (lf 3326221) (lf 3326221))) (node (node (lf 4228112407) (lf 918820090991296540) (lf 4228112407) (lf 4228112407)) (node (lf 125907571876035) (lf 128656551526476) (lf 125907571876035) (lf 125907571876035)) (node (lf 15369789603) (lf 7674755336560062316552) (lf 15369789603) (lf 15369789603)) (node (lf 3342661) (lf 7969876249829001691198) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1155205) (lf 85771235573788) (lf 1155205) (lf 1155205)) (node (lf 57727649128457) (lf 1026932871938015272) (lf 57727649128457) (lf 57727649128457)) (node (lf 44535388872717) (lf 138001058463756) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449960551) (lf 999900282413105174) (lf 7449960551) (lf 7449960551))) (node (node (lf 1695889) (lf 14630871130) (lf 1695889) (lf 1695889)) (node (lf 8781505959783715651750) (lf 9150539918246993887276) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698602707) (lf 1130514568285077542) (lf 14698602707) (lf 14698602707)) (node (lf 16712122584) (lf 8191264183819008819232) (lf 16712122584) (lf 16712122584))) (node (node (lf 117659959279767) (lf 1035945568885194776) (lf 117659959279767) (lf 117659959279767)) (node (lf 11584825526706189451290) (lf 14227767354) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 12765570287955625001034) (lf 7969669054559328321544) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3293467) (lf 972868785957175334) (lf 3293467) (lf 3293467))) (node (node (lf 10625473221738958618640) (lf 112160655638556) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 8412670172896167501956) (lf 128657088397396) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 130307497435301) (lf 828744804203675660) (lf 130307497435301) (lf 130307497435301)) (node (lf 3490133) (lf 972891875701358672) (lf 3490133) (lf 3490133)))) (node (node (node (lf 79791760605869319544422404) (lf 327691) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1053937981793255562) (lf 1053962166686400552) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 130306155323533) (lf 1130517865746268182) (lf 130306155323533) (lf 130306155323533)) (node (lf 15973843120) (lf 6125057707475405668378) (lf 15973843120) (lf 15973843120))) (node (node (lf 3288604689) (lf 774704900767711256) (lf 3288604689) (lf 3288604689)) (node (lf 1466419) (lf 981884780365168694) (lf 1466419) (lf 1466419)) (node (lf 14564368581) (lf 1130507971886301232) (lf 14564368581) (lf 14564368581)) (node (lf 7986864223) (lf 765702103586127908) (lf 7986864223) (lf 7986864223))) (node (node (lf 85232590957989897410068490) (lf 85765799608348) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12819243169) (lf 1053967664244621370) (lf 12819243169) (lf 12819243169)) (node (lf 6241869853) (lf 738665112659066888) (lf 6241869853) (lf 6241869853)) (node (lf 3309863) (lf 855785096081817648) (lf 3309863) (lf 3309863))) (node (node (lf 15235063971) (lf 8486484144393913319452) (lf 15235063971) (lf 15235063971)) (node (lf 57729796874309) (lf 125358956118106) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577781927) (lf 828755799320117260) (lf 16577781927) (lf 16577781927)) (lf 3375461)))) (node (node (node (node (lf 548871) (lf 3252619) (lf 548871) (lf 548871)) (node (lf 15369281669) (lf 1116987273641295912) (lf 15369281669) (lf 15369281669)) (node (lf 1663051) (lf 138000521404464) (lf 1663051) (lf 1663051)) (node (lf 13355929156955920744490) (lf 8781559983183671934988) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 42334217707533) (lf 12214255623) (lf 42334217707533) (lf 42334217707533)) (node (lf 130304007577741) (lf 900814488306401324) (lf 130304007577741) (lf 130304007577741)) (node (lf 1695947) (lf 1130494776672829472) (lf 1695947) (lf 1695947)) (node (lf 1859763) (lf 101165405372442) (lf 1859763) (lf 1859763))) (node (node (lf 1466515) (lf 1026915279751708696) (lf 1466515) (lf 1466515)) (node (lf 11437512784544503578662) (lf 8043744286519220420662) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 48934106603593) (lf 1130514570298343492) (lf 48934106603593) (lf 48934106603593)) (node (lf 3383707) (lf 8781623046772594769956) (lf 3383707) (lf 3383707))) (node (node (lf 14832378013) (lf 8633850931400998748188) (lf 14832378013) (lf 14832378013)) (node (lf 1613893) (lf 8634031101774372962380) (lf 1613893) (lf 1613893)) (node (lf 122610177982622) (lf 909828288926007304) (lf 122610177982622) (lf 122610177982622)) (node (lf 3473723) (lf 936859785516154954) (lf 3473723) (lf 3473723)))) (node (node (node (lf 873787397950750852) (lf 3539325) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 126456052375714) (lf 128649974464552) (lf 126456052375714) (lf 126456052375714)) (node (lf 129207314768067) (lf 1130517864806744072) (lf 129207314768067) (lf 129207314768067)) (node (lf 7315497005) (lf 7453223278585886048278) (lf 7315497005) (lf 7315497005))) (node (node (lf 7527046286980976582794) (lf 13422911560) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7449468967) (lf 7896125292435443646508) (lf 7449468967) (lf 7449468967)) (node (lf 114912724066449) (lf 1130507971080994852) (lf 114912724066449) (lf 114912724066449)) (node (lf 16712130791) (lf 7453250305681208459296) (lf 16712130791) (lf 16712130791))) (node (node (lf 47832446984211) (lf 1035937872303685656) (lf 47832446984211) (lf 47832446984211)) (node (lf 9076653869361651826838) (lf 954873077803057210) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311374647496) (lf 5682227753418909384712) (lf 119311374647496) (lf 119311374647496)) (node (lf 3260687) (lf 7453340380972290916390) (lf 3260687) (lf 3260687))) (node (node (lf 10805829783) (lf 10469457948) (lf 10805829783) (lf 10805829783)) (node (lf 125907840344261) (lf 9150611993433217990732) (lf 125907840344261) (lf 125907840344261)) (node (lf 15772442819) (lf 8781559980984648679432) (lf 15772442819) (lf 15772442819)) (node (lf 3260747) (lf 909831585313407038) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1613957) (lf 1026906486276390940) (lf 1613957) (lf 1613957)) (node (lf 58827831894059) (lf 981901273039798312) (lf 58827831894059) (lf 58827831894059)) (node (lf 100344827939107644646129676) (lf 1130525561656688652) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13503516619794991923246) (lf 8191210135125922136086) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1433759) (lf 1117012563684425818) (lf 1433759) (lf 1433759)) (node (lf 11215841098488869093392) (lf 119858310889516) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14698569875) (lf 137999850209318) (lf 14698569875) (lf 14698569875)) (node (lf 16711876792) (lf 972865487422292000) (lf 16711876792) (lf 16711876792))) (node (node (lf 48929945346057) (lf 1053962166686400536) (lf 48929945346057) (lf 48929945346057)) (node (lf 4094009373) (lf 14362001466) (lf 4094009373) (lf 4094009373)) (node (lf 122610379350171) (lf 7453178234893030866952) (lf 122610379350171) (lf 122610379350171)) (node (lf 3178785) (lf 855785095679164458) (lf 3178785) (lf 3178785))) (node (node (lf 10805829789) (lf 9150503880653881835548) (lf 10805829789) (lf 10805829789)) (node (lf 15503843529) (lf 9150611997831264501844) (lf 15503843529) (lf 15503843529)) (node (lf 1062975421309026468) (lf 6272586616372495335436) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3342681))) (node (node (node (lf 109960827576452) (lf 126453166161960) (lf 109960827576452) (lf 109960827576452)) (node (lf 26941055131661) (lf 15704342568) (lf 26941055131661) (lf 26941055131661)) (node (lf 8117504253868195217548) (lf 1130534358420930582) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 958547) (lf 7453223280784909303834) (lf 958547) (lf 958547))) (node (node (lf 10805715085) (lf 10469212184) (lf 10805715085) (lf 10805715085)) (node (lf 1466531) (lf 1053942375476838454) (lf 1466531) (lf 1466531)) (node (lf 52232775720983) (lf 1130525564072607792) (lf 52232775720983) (lf 52232775720983)) (node (lf 210014640652382) (lf 7969786163542802956324) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 8043492070650799079562) (lf 963856087935942684) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12752191648) (lf 8043735289215570313288) (lf 12752191648) (lf 12752191648)) (node (lf 14832853205) (lf 7231871349203642138632) (lf 14832853205) (lf 14832853205)) (node (lf 3260715) (lf 101166881767472) (lf 3260715) (lf 3260715))) (node (node (lf 12013887651) (lf 126454307012636) (lf 12013887651) (lf 12013887651)) (node (lf 57729259970569) (lf 8486529214475047567450) (lf 57729259970569) (lf 57729259970569)) (node (lf 57731273498665) (lf 7453277316283856453644) (lf 57731273498665) (lf 57731273498665)) (lf 3506533)))) (node (node (node (node (lf 548899) (lf 3449251) (lf 548899) (lf 548899)) (node (lf 30239724216359) (lf 981884780365135912) (lf 30239724216359) (lf 30239724216359)) (node (lf 58829040083011) (lf 1130480481410842632) (lf 58829040083011) (lf 58829040083011)) (node (lf 131407411765419) (lf 6051225692985136201750) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 81000833945388945089052676) (lf 1026920779927552054) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1062946280693907596) (lf 981879282807029804) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1958095) (lf 1130507970812559392) (lf 1958095) (lf 1958095)) (node (lf 958565) (lf 882790196339834906) (lf 958565) (lf 958565))) (node (node (lf 14161207443) (lf 918834384642424856) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091763) (lf 9150548930943806783542) (lf 105015777091763) (lf 105015777091763)) (node (lf 48934106505241) (lf 1130522267282505802) (lf 48934106505241) (lf 48934106505241)) (node (lf 3260681) (lf 828759099599880230) (lf 3260681) (lf 3260681))) (node (node (lf 1302559) (lf 7527091322972686172188) (lf 1302559) (lf 1302559)) (node (lf 55531042054213) (lf 9150548943038434689100) (lf 55531042054213) (lf 55531042054213)) (node (lf 1859683) (lf 101164197412872) (lf 1859683) (lf 1859683)) (node (lf 3244351) (lf 972891881070067792) (lf 3244351) (lf 3244351)))) (node (node (node (lf 4630585349) (lf 3441023) (lf 4630585349) (lf 4630585349)) (node (lf 22542605918217) (lf 13422362664) (lf 22542605918217) (lf 22542605918217)) (node (lf 8634058123378647646346) (lf 1130534357481406472) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 15906726061) (lf 7969741119849947774998) (lf 15906726061) (lf 15906726061))) (node (node (lf 385035) (lf 1053954470104891403) (lf 385035) (lf 385035)) (node (lf 12819243183) (lf 8486421102795223040044) (lf 12819243183) (lf 12819243183)) (node (lf 1728595) (lf 1130534359360454692) (lf 1728595) (lf 1728595)) (node (lf 16577781943) (lf 999900283084193824) (lf 16577781943) (lf 16577781943))) (node (node (lf 84023517546408279848181766) (lf 1035940071326973976) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 16711622839) (lf 1026930672914726970) (lf 16711622839) (lf 16711622839)) (node (lf 136354006204616) (lf 7453115184498247565320) (lf 136354006204616) (lf 136354006204616)) (node (lf 3227927) (lf 7969876236634862157862) (lf 3227927) (lf 3227927))) (node (node (lf 12819095707) (lf 1116978477548388380) (lf 12819095707) (lf 12819095707)) (node (lf 125907571875973) (lf 8486466160781729382484) (lf 125907571875973) (lf 125907571875973)) (node (lf 59930430972003) (lf 972852293282758664) (lf 59930430972003) (lf 59930430972003)) (node (lf 3178833) (lf 936856481612562500) (lf 3178833) (lf 3178833)))) (node (node (node (lf 319495) (lf 94560953106443) (lf 319495) (lf 319495)) (node (lf 90068884532266470469812234) (lf 1053958868151468072) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 114912724082829) (lf 1130491477466808342) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040911055) (lf 7969903249436533407766) (lf 16040911055) (lf 16040911055))) (node (node (lf 1187857) (lf 15704612970) (lf 1187857) (lf 1187857)) (node (lf 1369121227708629008) (lf 125355869110316) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 12544308438262711230546) (lf 1130507971483648042) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 893021) (lf 7010510435711887654948) (lf 893021) (lf 893021))) (node (node (lf 32437539397651) (lf 15704342552) (lf 32437539397651) (lf 32437539397651)) (node (lf 4228341815) (lf 1035947767908483130) (lf 4228341815) (lf 4228341815)) (node (lf 9224371956933029675210) (lf 7453205256490795139080) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326241) (lf 7453340383171314171946) (lf 3326241) (lf 3326241))) (node (node (lf 2617548835) (lf 8486457122796149047324) (lf 2617548835) (lf 2617548835)) (node (lf 15503909071) (lf 9150566962934502342742) (lf 15503909071) (lf 15503909071)) (node (lf 61029942616103) (lf 7010483400919983849484) (lf 61029942616103) (lf 61029942616103)) (lf 3473755))) (node (node (node (lf 109960827576452) (lf 94567328596012) (lf 109960827576452) (lf 109960827576452)) (node (lf 59926403964941) (lf 1117018059967332392) (lf 59926403964941) (lf 59926403964941)) (node (lf 8707854109071898083468) (lf 1130496975293464602) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 811091) (lf 7453232287984164061210) (lf 811091) (lf 811091))) (node (node (lf 11879456905) (lf 109955994943512) (lf 11879456905) (lf 11879456905)) (node (lf 12416606373) (lf 109963377180726) (lf 12416606373) (lf 12416606373)) (node (lf 14967054551) (lf 138002266783818) (lf 14967054551) (lf 14967054551)) (node (lf 3187075) (lf 101166076461092) (lf 3187075) (lf 3187075))) (node (node (lf 1286173) (lf 1035913683047612444) (lf 1286173) (lf 1286173)) (node (lf 5033730115) (lf 119860189937736) (lf 5033730115) (lf 5033730115)) (node (lf 14832803997) (lf 747672311913824264) (lf 14832803997) (lf 14832803997)) (node (lf 3457325) (lf 882809992917844030) (lf 3457325) (lf 3457325))) (node (node (lf 55528357404707) (lf 9150611967044938924060) (lf 55528357404707) (lf 55528357404707)) (node (lf 57730333745161) (lf 126459138850916) (lf 57730333745161) (lf 57730333745161)) (node (lf 66527500738633) (lf 882806691430170636) (lf 66527500738633) (lf 66527500738633)) (lf 3391851)))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 1335429) (lf 1335429)) (node (lf 88859811120682653817520134) (lf 1053942375476805672) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99739700883462732043010058) (lf 1130493675550572552) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9224444023324234301610) (lf 7453178242589612261398) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112711552868493) (lf 119856096297018) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288719403) (lf 1053936877918699564) (lf 3288719403) (lf 3288719403)) (node (lf 12396576851988690042896) (lf 1130522264463933472) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8121147495) (lf 909811794104107034) (lf 8121147495) (lf 8121147495))) (node (node (lf 14295474323) (lf 109955995090968) (lf 14295474323) (lf 14295474323)) (node (lf 135802102669479) (lf 125356540198966) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526426865689) (lf 1130525566220091472) (lf 66526426865689) (lf 66526426865689)) (node (lf 3195149) (lf 855785095410728998) (lf 3195149) (lf 3195149))) (node (node (lf 6375612447) (lf 8412535038512355262492) (lf 6375612447) (lf 6375612447)) (node (lf 97926681079912863791333380) (lf 8634058123372137234508) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7181492323) (lf 7453367386077380771848) (lf 7181492323) (lf 7181492323)) (node (lf 3547567) (lf 122058139566174) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9463472261) (lf 1138712) (lf 9463472261) (lf 9463472261)) (node (lf 57727112241161) (lf 954875276826345512) (lf 57727112241161) (lf 57727112241161)) (node (lf 51132727140427) (lf 1130493675819008012) (lf 51132727140427) (lf 51132727140427)) (node (lf 15906676941) (lf 765694407004733462) (lf 15906676941) (lf 15906676941))) (node (node (lf 81605370723245044590002182) (lf 1053958868151468043) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040452267) (lf 116559775957036) (lf 16040452267) (lf 16040452267)) (node (lf 14430150867) (lf 138001058676774) (lf 14430150867) (lf 14430150867)) (node (lf 13872496543863466164312) (lf 7674728328156437577760) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 118209782210711) (lf 1035944469373550616) (lf 118209782210711) (lf 118209782210711)) (node (lf 32439015923739) (lf 1026932871938015290) (lf 32439015923739) (lf 32439015923739)) (node (lf 51133398212635) (lf 5903633718300100444168) (lf 51133398212635) (lf 51133398212635)) (node (lf 3162395) (lf 8191264187117543702566) (lf 3162395) (lf 3162395))) (node (node (lf 14966841503) (lf 109961632350236) (lf 14966841503) (lf 14966841503)) (node (lf 7822338331541218279556) (lf 8634058127770183745620) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 107598678076773038304280612) (lf 6051207673089068548108) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3342673) (lf 7969930299621600002122) (lf 3342673) (lf 3342673)))) (node (node (node (lf 40134926082057) (lf 112155286634507) (lf 40134926082057) (lf 40134926082057)) (node (lf 783720904639398026) (lf 1117010363385823272) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 121510062301381) (lf 1130500273559961622) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040960177) (lf 972859989864153110) (lf 16040960177) (lf 16040960177))) (node (node (lf 5435957261) (lf 1035953267949748324) (lf 5435957261) (lf 5435957261)) (node (lf 11879686289) (lf 8486529189186280128556) (lf 11879686289) (lf 11879686289)) (node (lf 121510330785989) (lf 1130525563669954602) (lf 121510330785989) (lf 121510330785989)) (node (lf 2056429) (lf 6494019616045590200356) (lf 2056429) (lf 2056429))) (node (node (lf 50031738707987) (lf 1117018059967332376) (lf 50031738707987) (lf 50031738707987)) (node (lf 12819292319) (lf 15435874362) (lf 12819292319) (lf 12819292319)) (node (lf 9224371956382669815962) (lf 828752500516749320) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3162407) (lf 7969903260431649685546) (lf 3162407) (lf 3162407))) (node (node (lf 6644129827) (lf 117658213859356) (lf 6644129827) (lf 6644129827)) (node (lf 126458200178888) (lf 136353804124246) (lf 126458200178888) (lf 126458200178888)) (node (lf 15504007335) (lf 7969732107153134878732) (lf 15504007335) (lf 15504007335)) (lf 3277151))) (node (node (node (lf 352267) (lf 1026915282369413164) (lf 352267) (lf 352267)) (node (lf 90673421238059478307651620) (lf 7379517379178834346028) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7449747535) (lf 1130511268944838682) (lf 7449747535) (lf 7449747535)) (node (lf 2056439) (lf 7453250302382673575962) (lf 2056439) (lf 2056439))) (node (node (lf 14027202705) (lf 125351036780568) (lf 14027202705) (lf 14027202705)) (node (lf 12349489316) (lf 8043699250522946633782) (lf 12349489316) (lf 12349489316)) (node (lf 14967038163) (lf 138004682702958) (lf 14967038163) (lf 14967038163)) (node (lf 3252619) (lf 7969876235535350530084) (lf 3252619) (lf 3252619))) (node (node (lf 33537051025421) (lf 7379472334386467536924) (lf 33537051025421) (lf 33537051025421)) (node (lf 13624713411) (lf 128656283091016) (lf 13624713411) (lf 13624713411)) (node (lf 52232909938767) (lf 7969759126551875895304) (lf 52232909938767) (lf 52232909938767)) (node (lf 3260721) (lf 999903583229689918) (lf 3260721) (lf 3260721))) (node (node (lf 10773348921001831055364) (lf 918828887084204072) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14564335817) (lf 136354877866086) (lf 14564335817) (lf 14564335817)) (node (lf 1925227) (lf 7453340366678639755276) (lf 1925227) (lf 1925227)) (lf 3211631))))) (node (node (node (node (node (lf 286725) (lf 3391859) (lf 286725) (lf 286725)) (node (lf 11611185285) (lf 1026915279751708712) (lf 11611185285) (lf 11611185285)) (node (lf 119310502109321) (lf 137998105485324) (lf 119310502109321) (lf 119310502109321)) (node (lf 58830516477995) (lf 7674755338759085572108) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1663115) (lf 918834384642424843) (lf 1663115) (lf 1663115)) (node (lf 130304007577771) (lf 8412535047308448284716) (lf 130304007577771) (lf 130304007577771)) (node (lf 1712335) (lf 137999044902938) (lf 1712335) (lf 1712335)) (node (lf 2056403) (lf 909828290133966874) (lf 2056403) (lf 2056403))) (node (node (lf 5570256915) (lf 954857684640038936) (lf 5570256915) (lf 5570256915)) (node (lf 65425170161703) (lf 7896161326730020814902) (lf 65425170161703) (lf 65425170161703)) (node (lf 16577650839) (lf 1130525565012131902) (lf 16577650839) (lf 16577650839)) (node (lf 3416479) (lf 936838889426518052) (lf 3416479) (lf 3416479))) (node (node (lf 10537361549) (lf 94568469331996) (lf 10537361549) (lf 10537361549)) (node (lf 1859779) (lf 116561923440716) (lf 1859779) (lf 1859779)) (node (lf 122610245099679) (lf 792708308187611144) (lf 122610245099679) (lf 122610245099679)) (node (lf 3359035) (lf 972885284000301124) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335443) (lf 3441021) (lf 1335443) (lf 1335443)) (node (lf 127005875364007) (lf 475176) (lf 127005875364007) (lf 127005875364007)) (node (lf 120410282221763) (lf 1130507969201946632) (lf 120410282221763) (lf 120410282221763)) (node (lf 7315742765) (lf 6125057705276382412822) (lf 7315742765) (lf 7315742765))) (node (node (lf 6346382602072256233604) (lf 128652189450298) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228243499) (lf 109962706092076) (lf 4228243499) (lf 4228243499)) (node (lf 14027448525) (lf 1130496975964553252) (lf 14027448525) (lf 14027448525)) (node (lf 974903) (lf 828753601639006240) (lf 974903) (lf 974903))) (node (node (lf 116558702723204) (lf 128649974464536) (lf 116558702723204) (lf 116558702723204)) (node (lf 9076653869361651925158) (lf 8634103147273783115830) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136903762043081) (lf 138003608305758) (lf 136903762043081) (lf 136903762043081)) (node (lf 3162383) (lf 999900283486847014) (lf 3162383) (lf 3162383))) (node (node (lf 6375596055) (lf 954848888547131420) (lf 6375596055) (lf 6375596055)) (node (lf 125907840311491) (lf 136353133035596) (lf 125907840311491) (lf 125907840311491)) (node (lf 15772475619) (lf 7969903241739952013320) (lf 15772475619) (lf 15772475619)) (node (lf 3162443) (lf 7674755366246876266558) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11074117765) (lf 918820095219302428) (lf 11074117765) (lf 11074117765)) (node (lf 1400875) (lf 1035940071326973992) (lf 1400875) (lf 1400875)) (node (lf 51132727140365) (lf 1130507969470382092) (lf 51132727140365) (lf 51132727140365)) (node (lf 61030076833871) (lf 101165136936982) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1302667) (lf 1026940568519524363) (lf 1302667) (lf 1302667)) (node (lf 1450033) (lf 117659287601196) (lf 1450033) (lf 1450033)) (node (lf 14430134467) (lf 1130517866820010022) (lf 14430134467) (lf 14430134467)) (node (lf 16712122552) (lf 909815092638990368) (lf 16712122552) (lf 16712122552))) (node (node (lf 963870386419851410) (lf 1053959967663112216) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 11584834533905444192282) (lf 1035944469373550650) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 12765570287955625000986) (lf 675614717875765256) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3326235) (lf 7453277332776530870314) (lf 3326235) (lf 3326235))) (node (node (lf 1297054836638056472) (lf 8412634117704157593628) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 14430052547) (lf 136353669906516) (lf 14430052547) (lf 14430052547)) (node (lf 129757741859012) (lf 7453160222693544607756) (lf 129757741859012) (lf 129757741859012)) (node (lf 3539285) (lf 999917871512141912) (lf 3539285) (lf 3539285)))) (node (node (node (lf 79791760605869320014209030) (lf 1138728) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1417261) (lf 1117012562409111592) (lf 1417261) (lf 1417261)) (node (lf 121509793800333) (lf 1130522263792844822) (lf 121509793800333) (lf 121509793800333)) (node (lf 130857723101360) (lf 6272631660065350516762) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 5436088337) (lf 85765799510040) (lf 5436088337) (lf 5436088337)) (node (lf 3959873587) (lf 12214288438) (lf 3959873587) (lf 3959873587)) (node (lf 14832804037) (lf 1130514568956166192) (lf 14832804037) (lf 14832804037)) (node (lf 7986864191) (lf 828759099465662500) (lf 7986864191) (lf 7986864191))) (node (node (lf 120407194837147) (lf 900805692213231644) (lf 120407194837147) (lf 120407194837147)) (node (lf 12416589985) (lf 1117018059967332410) (lf 12416589985) (lf 12416589985)) (node (lf 6241820749) (lf 6272640657369000624136) (lf 6241820749) (lf 6241820749)) (node (lf 3162411) (lf 909828291610361904) (lf 3162411) (lf 3162411))) (node (node (lf 11476983971) (lf 8634058096983858167836) (lf 11476983971) (lf 11476983971)) (node (lf 44535120437257) (lf 126458467762266) (lf 44535120437257) (lf 44535120437257)) (node (lf 1108016365720846502) (lf 7453250294686092181516) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3391845)))) (node (node (node (node (lf 286731) (lf 3375481) (lf 286731) (lf 286731)) (node (lf 1026915284114751620) (lf 100059450884136) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 50033081294923) (lf 138001460928574) (lf 50033081294923) (lf 50033081294923)) (node (lf 131407546245323) (lf 936825695286984716) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 42334217674757) (lf 12214255627) (lf 42334217674757) (lf 42334217674757)) (node (lf 130303739076749) (lf 918828887084318764) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966972619) (lf 1130496975696117792) (lf 14966972619) (lf 14966972619)) (node (lf 1728691) (lf 7453340374375221149722) (lf 1728691) (lf 1728691))) (node (node (lf 1728659) (lf 1053936877918584856) (lf 1728659) (lf 1728659)) (node (lf 11437512784544503578646) (lf 117659958689846) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526426882133) (lf 1130525565414785092) (lf 66526426882133) (lf 66526426882133)) (node (lf 3178761) (lf 828755801064947750) (lf 3178761) (lf 3178761))) (node (node (lf 121506840682637) (lf 9150359765465805717532) (lf 121506840682637) (lf 121506840682637)) (node (lf 55531042021443) (lf 9150539935839179931724) (lf 55531042021443) (lf 55531042021443)) (node (lf 122610177917086) (lf 936849886690279432) (lf 122610177917086) (lf 122610177917086)) (node (lf 3506491) (lf 972888582535184458) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1089541) (lf 3359103) (lf 1089541) (lf 1089541)) (node (lf 126456052433063) (lf 136347495383080) (lf 126456052433063) (lf 126456052433063)) (node (lf 8043708269824413548682) (lf 1130522262853320712) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1941739) (lf 6272640665065582018582) (lf 1941739) (lf 1941739))) (node (node (lf 7527046286980775231620) (lf 981896878281670732) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449600047) (lf 8043699245025388494892) (lf 7449600047) (lf 7449600047)) (node (lf 14027432081) (lf 1130514568150859812) (lf 14027432081) (lf 14027432081)) (node (lf 16712130775) (lf 7453277327278972731424) (lf 16712130775) (lf 16712130775))) (node (node (lf 47832447049751) (lf 1117002666804314136) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653868811560468630) (lf 963880277192015930) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136354006221012) (lf 6272523563778688778248) (lf 136354006221012) (lf 136354006221012)) (node (lf 3293455) (lf 855775195645329446) (lf 3293455) (lf 3293455))) (node (node (lf 12819112095) (lf 1026906483658801180) (lf 12819112095) (lf 12819112095)) (node (lf 112713432342661) (lf 9150639015030982262860) (lf 112713432342661) (lf 112713432342661)) (node (lf 15772442787) (lf 7969930263337716285448) (lf 15772442787) (lf 15772442787)) (node (lf 3342667) (lf 8781560010671462629438) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13221798021) (lf 1053928084040663068) (lf 13221798021) (lf 13221798021)) (node (lf 90067113590792198824411146) (lf 14227767336) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 100344827939109294114897932) (lf 137998105378828) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040943847) (lf 7453367393773962166294) (lf 16040943847) (lf 16040943847))) (node (node (lf 1695903) (lf 15301640203) (lf 1695903) (lf 1695903)) (node (lf 11215841098488869093392) (lf 8412697176895033917484) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8043744303020015894674) (lf 1130534359494672422) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056427) (lf 6272640672762163413028) (lf 2056427) (lf 2056427))) (node (node (lf 48930482233353) (lf 1117012562409111576) (lf 48930482233353) (lf 48930482233353)) (node (lf 1564735) (lf 1117010363385823290) (lf 1564735) (lf 1564735)) (node (lf 121510733439179) (lf 7969687068957837836296) (lf 121510733439179) (lf 121510733439179)) (node (lf 3211553) (lf 909828291207708714) (lf 3211553) (lf 3211553))) (node (node (lf 10805813393) (lf 8043735265026314502172) (lf 10805813393) (lf 10805813393)) (node (lf 15503909065) (lf 9150621005030519259220) (lf 15503909065) (lf 15503909065)) (node (lf 129757741613220) (lf 828747003226963980) (lf 129757741613220) (lf 129757741613220)) (lf 3359067))) (node (node (node (lf 109960827576452) (lf 128652189450280) (lf 109960827576452) (lf 109960827576452)) (node (lf 59926672416811) (lf 16643981352) (lf 59926672416811) (lf 59926672416811)) (node (lf 8707800064226900869260) (lf 1130491477735243802) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 974947) (lf 738675008263716890) (lf 974947) (lf 974947))) (node (node (lf 11879456909) (lf 1116978477548142616) (lf 11879456909) (lf 11879456909)) (node (lf 1466515) (lf 1116992771199549494) (lf 1466515) (lf 1466515)) (node (lf 103367511432038939215151126) (lf 138000521297968) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 210014640652350) (lf 792723701350400036) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 981871590655615114) (lf 981870486713860124) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 12752126112) (lf 116561655005256) (lf 12752126112) (lf 12752126112)) (node (lf 14832853197) (lf 7453232278088559411208) (lf 14832853197) (lf 14832853197)) (node (lf 3309867) (lf 7453340386469849055280) (lf 3309867) (lf 3309867))) (node (node (lf 15235113123) (lf 128653330300956) (lf 15235113123) (lf 15235113123)) (node (lf 57730333810761) (lf 8634103167064992415834) (lf 57730333810761) (lf 57730333810761)) (node (lf 66527500755017) (lf 7969786150348663422988) (lf 66527500755017) (lf 66527500755017)) (lf 3408231)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473785) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56628540153895) (lf 12214255656) (lf 56628540153895) (lf 56628540153895)) (node (lf 58829979623499) (lf 1130485978969063432) (lf 58829979623499) (lf 58829979623499)) (node (lf 129207851638955) (lf 6272586621870053474326) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 81000834017446539126980612) (lf 1053942377691824182) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1062944631225090188) (lf 11543199788) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16040845519) (lf 1130511269347491872) (lf 16040845519) (lf 16040845519)) (node (lf 958549) (lf 7674755346455666966554) (lf 958549) (lf 958549))) (node (node (lf 12013756563) (lf 981884780365135896) (lf 12013756563) (lf 12013756563)) (node (lf 101717107957911) (lf 119858981978166) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526426882073) (lf 1130525565817438282) (lf 66526426882073) (lf 66526426882073)) (node (lf 3293449) (lf 7453277330577507614758) (lf 3293449) (lf 3293449))) (node (node (lf 2214846491) (lf 7822239228152575868956) (lf 2214846491) (lf 2214846491)) (node (lf 55531042086981) (lf 119860458373196) (lf 55531042086981) (lf 55531042086981)) (node (lf 6913040483) (lf 1071957875511640072) (lf 6913040483) (lf 6913040483)) (node (lf 3277119) (lf 999913478834339920) (lf 3277119) (lf 3277119)))) (node (node (node (lf 2483134469) (lf 85771235328007) (lf 2483134469) (lf 2483134469)) (node (lf 57727112241189) (lf 1026930672914726952) (lf 57727112241189) (lf 57727112241189)) (node (lf 8634058124478159274122) (lf 1130485979237498892) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1941733) (lf 8191102048734865047574) (lf 1941733) (lf 1941733))) (node (node (lf 385055) (lf 1053954472319729740) (lf 385055) (lf 385055)) (node (lf 16040468655) (lf 8633995055385167888428) (lf 16040468655) (lf 16040468655)) (node (lf 5839167571) (lf 1130496976098770982) (lf 5839167571) (lf 5839167571)) (node (lf 16577650871) (lf 101165808025632) (lf 16577650871) (lf 16577650871))) (node (node (lf 84023517546408279781031942) (lf 1117004865827602456) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 2039993) (lf 1053952271081603130) (lf 2039993) (lf 2039993)) (node (lf 1794139) (lf 7674476113383164837896) (lf 1794139) (lf 1794139)) (node (lf 3277079) (lf 882796793409601574) (lf 3277079) (lf 3277079))) (node (node (lf 14966579355) (lf 7527172387765978988572) (lf 14966579355) (lf 14966579355)) (node (lf 125908377247941) (lf 8634040113371674230868) (lf 125908377247941) (lf 125908377247941)) (node (lf 59930162520133) (lf 8781623031379431981064) (lf 59930162520133) (lf 59930162520133)) (node (lf 3211601) (lf 8191327254005001420868) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1122313) (lf 94567328481320) (lf 1122313) (lf 1122313)) (node (lf 90068884532267569981440010) (lf 1117009263874179112) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 121509793849541) (lf 1130493676490096662) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040911023) (lf 8191264178321450680342) (lf 16040911023) (lf 16040911023))) (node (node (lf 1140957193) (lf 16643981319) (lf 1140957193) (lf 1140957193)) (node (lf 11879702701) (lf 126455380754476) (lf 11879702701) (lf 11879702701)) (node (lf 12544308438262509879364) (lf 1130514568553513002) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 892989) (lf 7453232293481722200100) (lf 892989) (lf 892989))) (node (node (lf 50029725442067) (lf 16643981336) (lf 50029725442067) (lf 50029725442067)) (node (lf 4228341791) (lf 1053962166686400570) (lf 4228341791) (lf 4228341791)) (node (lf 9224371956933029675162) (lf 7969714090555602108424) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3178789) (lf 7453367404769078444074) (lf 3178789) (lf 3178789))) (node (node (lf 2885984291) (lf 8634031075386093895708) (lf 2885984291) (lf 2885984291)) (node (lf 117661570236610) (lf 125358687682646) (lf 117661570236610) (lf 117661570236610)) (node (lf 65427989127207) (lf 7453205258689818394636) (lf 65427989127207) (lf 65427989127207)) (lf 3490139))) (node (node (node (lf 1138699) (lf 981879282806915079) (lf 1138699) (lf 1138699)) (node (lf 26941055082509) (lf 1117019159478976552) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695823) (lf 1130500273828397082) (lf 1695823) (lf 1695823)) (node (lf 811059) (lf 6494019610548032061466) (lf 811059) (lf 811059))) (node (node (lf 14026940553) (lf 112155286634520) (lf 14026940553) (lf 14026940553)) (node (lf 1515699) (lf 8412616117599299239990) (lf 1515699) (lf 1515699)) (node (lf 122610110881943) (lf 138002669437008) (lf 122610110881943) (lf 122610110881943)) (node (lf 3195139) (lf 7453340379872779288612) (lf 3195139) (lf 3195139))) (node (node (lf 18143888236557) (lf 1116978477548240924) (lf 18143888236557) (lf 18143888236557)) (node (lf 5570650179) (lf 8634058121173113978952) (lf 5570650179) (lf 5570650179)) (node (lf 14832738461) (lf 6494019600652427411464) (lf 14832738461) (lf 14832738461)) (node (lf 3178801) (lf 909831590682116158) (lf 3178801) (lf 3178801))) (node (node (lf 55528357437477) (lf 819749693805658152) (lf 55528357437477) (lf 55528357437477)) (node (lf 14027399365) (lf 128658162139236) (lf 14027399365) (lf 14027399365)) (node (lf 66527500738601) (lf 909828289194442764) (lf 66527500738601) (lf 66527500738601)) (lf 3441003)))) (node (node (node (node (lf 1597573) (lf 3219847) (lf 1597573) (lf 1597573)) (node (lf 88859811120685952419553286) (lf 1116992771199516712) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 99740291179273090748661770) (lf 1130494775062216712) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9224435015574619766954) (lf 8191048005539336503318) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 95118293049477) (lf 1138746) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288719399) (lf 1116987273641410604) (lf 3288719399) (lf 3288719399)) (node (lf 12396576851988690042896) (lf 1130525562998865952) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8121147479) (lf 936833391868379162) (lf 8121147479) (lf 8121147479))) (node (node (lf 1745043) (lf 117653516009496) (lf 1745043) (lf 1745043)) (node (lf 135802102669463) (lf 126456051843126) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526426767385) (lf 138002668781648) (lf 66526426767385) (lf 66526426767385)) (node (lf 3244301) (lf 882806693175001126) (lf 3244301) (lf 3244301))) (node (node (lf 2080595991) (lf 8633895967397272535068) (lf 2080595991) (lf 2080595991)) (node (lf 97926681115943860034904068) (lf 9150566957436944203852) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15504023779) (lf 7674728314962298044424) (lf 15504023779) (lf 15504023779)) (node (lf 3178821) (lf 1071978769453793374) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1122437) (lf 85764591550475) (lf 1122437) (lf 1122437)) (node (lf 26940786647049) (lf 963882476215304232) (lf 26940786647049) (lf 26940786647049)) (node (lf 59928820162635) (lf 1130494775330652172) (lf 59928820162635) (lf 59928820162635)) (node (lf 15906676909) (lf 7453277321781414592534) (lf 15906676909) (lf 15906676909))) (node (node (lf 1187979) (lf 14362001415) (lf 1187979) (lf 1187979)) (node (lf 12819226791) (lf 8412670155297269645356) (lf 12819226791) (lf 12819226791)) (node (lf 14698586323) (lf 1130507971215212582) (lf 14698586323) (lf 14698586323)) (node (lf 1693419988264583272) (lf 7969876233336327274528) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 100066162565266) (lf 1053958868151468056) (lf 100066162565266) (lf 100066162565266)) (node (lf 11584834534455804051498) (lf 1035940071326974010) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 52232909905947) (lf 6272568599774962565128) (lf 52232909905947) (lf 52232909905947)) (node (lf 3195163) (lf 909818391173873702) (lf 3195163) (lf 3195163))) (node (node (lf 8191210140627843104918) (lf 8412616103305648078876) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8412634141899923931268) (lf 9150566961834990714964) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 107598678076771388835266596) (lf 6124994649384040972300) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3391829) (lf 8191327257303536304202) (lf 3391829) (lf 3391829)))) (node (node (node (lf 79790579942186610048679940) (lf 112159514787880) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8633859947400709554314) (lf 14630469672) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130306155323589) (lf 138001058545686) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040730801) (lf 8781623039076013375510) (lf 16040730801) (lf 16040730801))) (node (node (lf 2214731785) (lf 1053967666459263076) (lf 2214731785) (lf 2214731785)) (node (lf 1450157) (lf 8634103141776224976940) (lf 1450157) (lf 1450157)) (node (lf 14832804051) (lf 138000118644778) (lf 14832804051) (lf 14832804051)) (node (lf 2056413) (lf 7010528450110397169700) (lf 2056413) (lf 2056413))) (node (node (lf 85231410240267290920763402) (lf 1117019159478976536) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015575691422) (lf 15704342586) (lf 105015575691422) (lf 105015575691422)) (node (lf 1810525) (lf 7010501413119470108680) (lf 1810525) (lf 1810525)) (node (lf 3211559) (lf 8191264189316566958122) (lf 3211559) (lf 3211559))) (node (node (lf 11208532131) (lf 9150548916650155622428) (lf 11208532131) (lf 11208532131)) (node (lf 126458200178882) (lf 9150611998930776129622) (lf 126458200178882) (lf 126458200178882)) (node (lf 16577847527) (lf 738667311682322444) (lf 16577847527) (lf 16577847527)) (lf 3318163))) (node (node (node (lf 614411) (lf 1053936880133685292) (lf 614411) (lf 614411)) (node (lf 90673421238057828838834188) (lf 7527091331768779194412) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 6375989323) (lf 1130514567479771162) (lf 6375989323) (lf 6375989323)) (node (lf 2023651) (lf 7674611231267590848538) (lf 2023651) (lf 2023651))) (node (node (lf 7674638256168252833928) (lf 128649974317080) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1499191) (lf 112162400469046) (lf 1499191) (lf 1499191)) (node (lf 122609976631447) (lf 1130511271360757822) (lf 122609976631447) (lf 122609976631447)) (node (lf 3260675) (lf 882795693897973796) (lf 3260675) (lf 3260675))) (node (node (lf 10478164998020038606860) (lf 7527046286976412385308) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 14161584323) (lf 136352864600136) (lf 14161584323) (lf 14161584323)) (node (lf 6376087639) (lf 765686710423339016) (lf 6376087639) (lf 6376087639)) (node (lf 3309873) (lf 104465953521726) (lf 3309873) (lf 3309873))) (node (node (lf 10773348923201055662084) (lf 954857684640038952) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 14027399305) (lf 136355146301546) (lf 14027399305) (lf 14027399305)) (node (lf 61030211084331) (lf 855760901994168332) (lf 61030211084331) (lf 61030211084331)) (lf 3285391))))))
set_option maxRecDepth 524288 in
private def p36387 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42f4644807b2106416c0729094a1070aec86b808105ba11dc83c80d3037a34a282dc29f00aa421a82cd0d705ba093413382890516011c6708cf100fa0a7482c8195037a06e40d78d2918da328c83c805301ca416c66790bb210d416686b824d051633c41448ce1053a01f4133905902ea431464490df21060afc1af831906460dc463690e500a6067c61a80e12131420e67e908306c6328a841d0d7049a0a2c67890e5186a03841448ce1199e076402a90df20b205d48628c89008e0b7404080a9053a01f4133908f059a420c3bb8d210dea118422a86f30ece344468d824f006a0dd40aa8016a0ff41fc3ae50998da2420c8438d2120f2426286fd0d7049a0a2c678804705ba416c66790bb8472437a82dc2bf03be416c11450b7833e04c282cd059212942ce0c290c4a0b341648728c34a0b3435c126828919c242dc15f8ccf051633c414e90bb21ae09341458cf104720a2467081d9053a0bfc8599058a1cb435c02382dd00d5438e16690270431438640e875ca16f070486b824d051633c41448ce1008e0b741b890b721bf01ac61a50dd826242fe85f8732a1b7012c81650d9903e1cfa86bc24d215a435636e86cf219f0a5414c80850576434216ec24d0dba1b3c05f80c305ba433c14a90d3853243460f08264a19f093416e8cf120e6031405f82670da21b3c04e80f101da03ac2198d2119460dc461a8d1b211e0c64028807f199e0a7c11c9082a19b02f439386f521971ed424e50c98e7e1eb640f87288e03058439f87430df21c0439487ad017a003420e424d849a33f2863c7430ffe1eb2862c6d102df020c0b7507da0fa05dc0408c50a16f0144072908f053a01f485b81bd037234a463690790292430e05e90c18e4e42fe37a874d038942de14e835f06360c646368ccf029242da85ec1b520c142ee85b814918da42e6084813ea16f08e4072908f038642d63a987010efa0b4a859c05504321d7437a870f01c2423c8598149000a017a859c055029208e4098821921631cdc3ff8762a15f04c402f90a58e6641fe40e870e849b09348558ce106c233c413482fb1969093683f8cfd066209341af507fa14a41fa126c24d01860afc15a8ccf19e208e41198c35196a425e020806aa0ff1b4443c8877212e42ac67086cf018206f40dc81b5035e34a46368c89020641fc83b50ad86c233f2855c6cf2137021484d50a988aa10ca853c7050ec9429636886cf2149093636886cf14060934852c1bd036a34a464490a38a8241da84ecc35210300f403547f5904a1fd2126ccfd0d9e282c4fc8857213a3384126885310aa425c1b18361194633c4072908708ee4202850c31b027d427e3b280bd0e0a1cba844c6d121114276367909b8576098284ccff51a51425e847909599460d8c67e50938da2020c848c18302dd423e0ca86d1032e06646448c6d211b020c844508b83b2086282cd05918d942260888172a10f0b3405e8777210b207439350838da21b3c07482cd0eee1bd439380bd08f241da840c6d101ca0b343bb86f50e4e02f483c858f1a5141fe6448ca320fa41e403d86df0da21b3c2a08ad3152a09344c2816103261cfc3a1804501561be438084390e521eb420e80bd06ea039c68884611a4141f60ba817718a241ee02280a6a0f31b44367847f20ef40ac68d5075a0da32d2839c0c120e3030c1af506f857e41b60ef8228a0d70ccc3635069857e419e0ef822aa0cb03d41b8505d86f64172831c04308094186368905f810605ca7ebc69b1fad4176343867d07b20f6c2498508a0b70c6467e5059863633f282bc3ab0f0b15cc274470b8e161e120f5c1e903d61a4204dc5770135415629486c48d8313543e286c10e131c2440c470d901e1c3441790538d361bc281fd03f0f0d0cd635883350d9141460f1802ca09f1a9c378478190621e02826c0d10b21412e34986c0a09315bc371504782560c3a822c577208718e43714809901219ea3e0c8150f814106025820e8faf1f5c3f1878e8f9f20c43e7503f9062203a3e4c8310f9140f617182db01a5026e0e7809b032540ee09584eea0731a147f450378576097281ac2b904bd40ce2b9863d076e11aa818c5c70dc213a2817c01b00520ef2701ce0304ee3dc2816c0f500d53ffe1c18ffea057021c2468383086d40a616790278eba20743bb5025818203142c75015a02a1b2a811c49303764086282858aa03f031406781d0a03b0f6435983d6a03703cc0365019819600b23f4c6db0fd2205441341e383c607943485017891a0f5a80ac6af0b11404e07d840900d9404624b80d2899f043c267500f8cfe1a2c284500d8d5a1b2a805c479094140260d681d0a00f03cc03547d9903a1f62802c109024d400e07a806ea00320743da4fff810e12342174ffd985615046184ffb836207427fcc5090d663fde24383f70b1b0dec1ec45898b1a033c2c44ff5836212242c74ff3890e0ffc1ec440581ee10140364ff1890e0ffc1eb4fef898e132434782fd1fdb0834102802c9fd71a1c7f4c5770dc53f9e41888209fcb0af41304fe383ce09727f0c6930d7e16f47efc8110fcf20943f34fdd8db61dd440188289fb71a3c34081b3036a0ca27ecc563082e15227ebc6bf1fab1bbc7e9c80f1fa320c44174fcf8d261a7c28b86c0823304640b64fcd8d261a8436044c38982130c0164fcb8976151235ec6930d79) (ReplayFast.packedGroup 6 0xa48bc80c1019e06f432c84370ba2046c0da80a721e20bec8b090590da21b3c5018a0b210e106488f5179a2de0b0c8ba5177a2de0b0c0ca917586620d7a89fd13f18a6065c62a5173a056447a8b8c0550e5a1d8c05e864b044145be163913aa2db02f43d68768a2bf20743b34c3da2be30f4620516b8da21b3c8158cd6a2d3015415186f5817a1c9c37a877705a5459e04282bb0d9e0984133905aa2cb00c404a5163901a1d828b0c233047230728afc27704da329a8aec75122b7203438951598da21b3c8158c2aa217442c8a5c1b9063642e2885c7012216451c36e86d118b245640cc81a722963232885c6cf00ee01ec03e8c73196e06d4885514781aa451a8acc70118b2014c126914f054602f439386f50e9a45641b18c8ca2b3072c0a4814b183e33248abc03f22ab100403851538c0a33128a8c0eb00d5453e36886cf090245368158cc4a29743e4665514980a602f487f8136a28f038406d8c1f210230fa3c3c8310f0d43be07080db21de42a460a5145819e0d7a8a1c6d10d9e40aa8a0c0e501c2306a89fc199033e31ba89ec76921ce0b3a89dc6dd0cc92f4e2768bd2987b09a461e501b807e406a89cc6890cfa06bc1b1832b06bd44de40f871ca26b0bfc8454fe78cf61b6c7f38804a26720bc37850538d26414c417c6db1fce20ba898d10d1a3944be078912d808e029a88bc07f222e01540dc910d19ba068c84381b9221a33742a081a300fe015437c80bd222f035407480e119b2308437ec3ff222d1be6133807f00aa1ca439586f90dfa1cfc3d48761043e086c17f8011002a41cc1af8161083a03240ba8439012202b4620512b80fa01540ec910f22530944893c75f224b207c3b4512387fe01b287ed0fd0ec1448602a910ea21b124c886511f998a30ac88780e1205144760cb8177017a025488dc727103a1c6a88cc081007a029a88bc03f00d942a624290a8a22b1cac05e511383721c1c1af82ff05a61ddc37a87270eba02f410f815b18e544460e98264a21f076410d50a981021b4436790a8a21b1b44810510ba0c20aec884c02704c942268598c9099c71b4436784812056339a383c0832111002e03e826d01b6002a380c70121aa42ac126870719a60934380870719c60dc2849d02b18fd338e671824d0e021c1c86a82bf035e0d7c19190931889441e02f80050261424e62f9093033e014c06d826d055201f4883910901a611dc3bf51098dba03ec33351078d9e021c43f860519e9424e8498c78a1d3024c166871d21cf207c3bc4ce3849a1c043838ce2a1af00fc035509d810e12140694707a1aa42ac15f86df0da21b3c18c836320e60d7c11480c7019e06540de81b5003a00ac0e981df032610dc383909d192231dc6218ca919a233b467381770a8209cc4c2509d80a6416484e90e704d209b461e509d80a632bc874909ca0b31b7c0c986d11882329c63a8c8f19ae337413b81770a822612383c1b9018e42ac86b8c5a8e030afc38081df0e0e4164882c1af06e1440e87f80bca203203439a50ff8e6a43f6406872aa1f743fc6125059857e42b438081df008e020482c824d06be034c1b883232166439413390f1045643ec6718477090e0f340378c5f00a643f287fc24519f543f615190ef0eff02f439782d10e0b1c143bf50fb98be067c63c50f99fea199a87bd0f5190a069c62950f5833e068c634400b85461b4436782cd210e1ddc00580530dea316c3b3902b04a243ce3028c62a1e301ec03e8c74a1df03a40708c2ca1db31d40cf8c5aa1cb02040c5907aa177207439947018e020afc34490bb0451437e02990c2a18f014c01980df0292421602f80bd210a1c3a847c2bf0e0f0c6411447018dba0afc04090590526093436886cf003a009c01590bd0e0e439406080cf032a06f40d780ab014e10dc21c81750e0206e48474701804e42f40e9801d0dba0afc82c829300fa0aa486f80530e0243a463b8ced19ce040c24185410c0a10848638160a1d71ffc3a150e9847e09a4873806b1855439e154807d0da21b3c240860515a609443b486f90e5202f40728c6f0a82327a380cca918e2322c6588caf0206039438050e5857e0d7c18c90ad00d632ac671823f1849437e36e82bf20b20a4c86b835f06320c8c62f50d7804e42f401586d10d9e033c0de81b9086e317462b8c5318c631a413486050a822b4a847d08f18b51c1e12686890e0e42ee18c82fca15b03b41b848778d9e282c3228a088e0f009c85e802b003a1b7415f808120b20a4c10886d10d9e0d3c839835f0156029c0678195037a06e40d7843902ea10dc3838c5d18b631546348c5718a6318c151807d01ca120c2a0826910ee421a383c6dd05261b3c029908f213a18143838a1ca13b0aa403e8ce7195e326468b826901ca120c84347078da21b3c3028a0b145a29941a482e70d4e0c343c187070f120d042a08cb104d233b2847cc8f19a231d466e8cd701ca0a8c03d81030e03120c2a08700a0b31b3c847424d8dba1b3c12690d70102416416e82bf215a0a4c847c1e704c9420e0eb807d08c211546888d1b00760dd400b42dda0b232d486b82dd199e420c11a909ca107416465a8ccf03aa015412682670dba420c05880b7032a423c651836519e20a4c15d835f212b0bfc8715083a10642b46785083a0b2333c86b8081049a099c36e86cf058e0a4c15d8265004e)) (q (ReplayFast.packedGroup 6 0x41e2911d21d241202d4911921f244943f687e821ea44b02d438381b50d1219f4108832f0356033c06686cf0dd615fc65186590cbe328464d83f3161e0f3c57a5223a43a02d438381b50d1219f4108832f0da22852904c0b5036a06ac0ca80c700a21b448828c9501be052402f870f0e26207440687330ea2482290ec0cd035608d411e9213016a05448d381b7032a033c028921d0c8e1ffc0d5921f194148868158c98a43f1d4c39b920ea43b32cc90dd1db19bd48663758ce0a42f1ffc3cb5215991e476c645521381be3282907c195018e01443688149241304c40e18101241102d60da920f060a02d4908c23d1a11483e0d581b506de1c1c0db8c69240e06d463082ab0356315406f8151234e065406780cd018e014436886cf241602f4393881d0e36439461b8031021605c40ba8095012610e413384332306318c62d84410c0a4836632865f18d9482e03e807918b647bc61b52078da21b3c23f902b18c502d60d581b5019a031c02886d10d9e0c148828c9501be052402f870f0e22207440f87270e3a481c05a829f054a339466a918323de09941338c47004e024c904c17502e1481e0da81ab192a037c0db8d07032a014436886cf2056340403f847f0179481623f91431a01480e672830518b948060ca81c31915191e15281d900fa1b3c3968763017a08842e886470cb241e469451ff856a46123d6c017017a1eb437b51fd8e5e093c8fdc7df0edd43463678ca919a2021486851f9856e19628f9d1f31911476e0f091daa3ef1ed425151f5837613dc0a051f3867633828f8c43719cd1e8e40687a2a3df0204367828504c11e663cc91ed8fbe1d1288dd11b017947ae40f91e98e5202f2864c33b017a43240af51e788f6479605e900189464004393517f81be035c646917f187d478e0ca90c5227d4786668833b19c9477e04291b4a3bb05d40bb91b91889476e36780850506098a8ecc1750385423e8ae81c2993b077c8474c67993a319a8eac05101ae47528ebc0df01ae324464591b918754756049806123a7456c38f51d1820604c28e7c0f903564184013870701061a2433e8365065e0acc06991cd0455468634991a0a39b195436e91cca123020c3689090a39b121c3315091835642428e5c6dd0d9e0a6414b82b104c946d636791b4a3931cbc05e847f228632628d3d1950662469a3c4c8250f11437602880df033243728e3c7ff0ed9470e0859060a34f416c38391950d1219f48bb8328a32f0bec645505ba32a465c8e18c77234e416c60c823918f231cc18c836ea0b7470c82d51a7a34e30648e2c03f200d470e8c991a7183147061988328a37f1ef43cd8724a34f469c64351bd812646ee3b787df0e45469e8cb8243234e31e28dcc08101de0a2c89651b786ca31da8dac1e7057209928d9c76f002e46c63ef8702a35f1bac63651ad856608a28d5c6bf23531b6c40888251045327664e8c55029e305a64ec14d0296306a633cc67193a052461751a785f631c28d1c0c121ad46568d191950d9e0d5459046c18d2612e428e85610d811c2638487c4a34b0acc83651a38d9e2d7a8d0c69b0d7d46568ca82fb2341442e8858cb8a343465c34482fd234245dc1b08c7118ee090464351a1a32e1b4463d8cad0106042c0b89061024203040358c27048634223e8c8250fa146568ca8cf290272054409519f8e5e02f28cecc7b0e0e31828cdc36521a946663838c78a32f1b3c53647bf904a1efa8cad17718f1464e07a90d6a323099466a512983b244a4845518f8dd632128c6c0550d9e422c10c911118e9462e1b08c78a313095c3b4881f0ef20b4a8c3cd010902342a8c1c0830d9e460a8c2c1b506bd460e1318261004e0334830518187da00d4031517f835642ca8bec5e91fc1444e43b83708e0f06cc38350e581061b44872510581061b440188c4721cb042c0c3817094170b9c1aa834090ef03b48724853858e1a1433e8853049a1c0450585e710ed419663a860518fd282e16388530e02282c65e823b19f54166079906490a7282c163917d10a632f411982391956309402090589ffb3ff460c4853a156441433e868905860d7c505917d06561c1c8789147058e0dc436886cf13f2280c42b885322fe196406985d101aa073c88989610b1e16040ac8c84a2ff11dc248848b092e160c84380e91a3a344c2a08c808b07056c2c18c84a2fb0b0c882835f141642ac36783230bc6196411584770916125c01390bd21e243dc1af832318be014c6698cf7053a03a43bf510594160b1c88251798916034a8a3c29d053e32da88fc4970b1d282e1638a0b140a447c18c905b183e08fc17d8ca4a23f282c163910b140a45e4161836322f644fc85590f10da21b3c1af81bd223e316465b91471996014c14e877f229b11fc8a6511f858e08a400e81df20b2447c619823f196545ee0dc831b06bd45e6163910b058606d48ba511981d644628bbc10b2179447e120824505f6307283dc0c1018e41ea505ca0b058e416e01f90598dba01ac07b866a941745dc8b7836321564504505801b217a43c4850905b20b2012c8b04a0b9416447c850c1b92141447e8558a0b217a43c48b78363228245dc82d905905f6458282dcc21191e316c11c814911e14166161829f00aa1b3c82d84770cb21744814910e941745bc1618363228245dc14f821100aa42ac36886cf0042) (ReplayFast.packedGroup 6 0x30fc8d7817520f6483c8bf8cbd0dba0bec149520f84ce01448f7828919723294150823f00660b3402f9201a2b61dea8d7d197187e003c639814901be065406680c700a21b3c0e191050ea60d4419d87ff196e1df4132826123de07841338cb9194a08fc1665197801e31cc03d814901be065406680c700a21b3c0bb81c3220a1d4c19d87ff196e1c8413082670062024a8bfc2df20f54416081807b22fe057a881c1c10252003c0df814901be065402886d1060a31ec081910302ea44140e15103801e0c1463d807b01be04a40ca80c1018e01448b291971a06440c0178031006600d46238cad19fe029c05491b904ce116c9018d0104720a7c23c9086a207003c63d8103038204a40df814901be065402886d12205465e8b2800f18f6040c0e08129037e052406f819500a21b448cb910380c21c3c40e87332205465e06080c7005e00c401a8c47239233fa8c8c0cd018e1b3c0e981d9232145960e08129001e06fc36883e1232e340c8b28cff07d6341427a8588a32f0fc48cb84f51a0945960078c7b020601ec0e08129037e052406f8195019e030402891af02661ccc40e871b240212cc21c846122ca311a900c0c1018e05dc62380452393118405451af8da24392882d1050ea1465e1f080cf07ce33fc1bd83d6a2ff1b443a09105901a1cd4881c13321cb13ac2c4424980620922695c14901be08e414f90ae8e3b174432c424982ee024a118cce123b632d205ac195019e033436790d103b20a9405e822119c6174432c8cf0801f065406780cd018e1b4436781b70356003c8d780b5199632349198cb7230609941338027005605c421b8175198a01fc0a4923122fe070c3a987ff0e4243940498c3e816b033c06686cf23be34ac098922d016904c603e807f22d502d68ef81ab036a0654028813119aa323c06f80b5046202f205ad1df019e033436782af016a3382118d1af0356477c64780df0462483a098d1af035606d40ca80c700a21b4438e81310292324c64a9223054e00c408580bd02e21c9c0ba881d0e36024c139919682631c7411891af036a06540288249000a441409882a72205092638e8231235e06d40ca80cd018e0144368824902e2009c08081310e6e1ffc39680bd054e0aa411585e31a151c760d5805701be450406b9201192109260d58057049247240da8249247a05d40d5819500a202f43939227103a1c743a6826d038a324291ec2a7053a3392124c175036a065406780cd00a21b3c1249201244e02f415382a9016a342a913c1ab032a1c9c40e874d038a488a900c151234e06ac06f80e3193630ec8549227193109260ba8151234e06ac0da819500a2035c38e824904e602f4393881d0e9a480491bc2fb06d91c7606b8231235e06d40ca80cf00a2024c8ea871f0e3a0f84406881f0e6a1ca409a80bd09d60a9c1548d0b0bc60f72695d1df046246bc0d581b7036a06540288d07193e337406f807d054e34ac05e920f8e4e1cac40e880d0e9a1cd49074d2b836e1b443679238846346bc00781ab036e06d40ca86d10d9e0bfc1188ccb1a0e327c8ef8cdd00fa0a9c6958cb1246e431c91cd239247740ac68b5239819e03343678481016a34a291bc231036e0bfc0078ccb1a5632c41218d26a46b181468b4231a35e003c0d581b5032a033c06680c700a21b44367823122fe32fc6468149229a48c49198cb7230609941338027005607840b88437194a05d4662807f246a207c38e8093187e47bc65c82a1047e421a91ac74f038548ce0079231229a46bc0d58c8d029206d465f917f02a2469c0ca805100fa0a9c05e8727103a1c3c8a18cc50c0a333c666805f00c209141f98cb90cbe331a918c03121ca30fa917c051006a0fb4030514d8da21b3c8a64231819e03343678231245b120c05a9078a4570abc67052278c0a197c651520b8da21b3c8158cae846308c4905521fa0563402905d1df05fe46bc0d581b5032a033c06680c700a21b443678229004e00ac0b8843702ea32646808cd701be052403e82a7218508c68ef82ff235e05448d381ab036a065403f82310c0a335464782af1a5641b665390c70486337a695c0cd20d908c617f8d2b241608c42f1907585fe033483a4231819e033436782310cb2077c65a520b80fe477c8d781ab036a065406780cd0d9e02d46858ca319c20a9c8634d2b819a08a411781df0bc632d41218d2aa35f1c1c0db8c69036a31840078c59235e482606780cd0c8f1b3c05ac5e30cb1003e0d581b7036a1c1c0ca80cf019a014436780b5001e31546308c6901be0aac9038647241602f4395880d0ec2444411a8c5723b6316c0ec82210ba219648d75111819a031c367908b0432444462d4647836a06ac1b7400f8356015c00786472393037c8a08c908c8f003c05a8151234e06ac0db8195019e033402891c9047208d464890d10c8e1ffc90f51c9816a06ac0db819500a2482415590af0292327c8728c3b00f248743b287df2391487606680c70d9e422c10c9107a222323a857c051220e1f7c3b282190022001c857400f816a06ac0db8195019a031c02886cf243a48241559227001e327c0a491070fbe1d9484582192453444466e510780a21c5c39c9106a44f06ac06f80d72447439461d400fa43a482415580b5032a033c06680510d9e488c3ff872d0ec6086410f800f0ba202f432c92258906))) (q (q (ReplayFast.packedGroup 6 0x2d6005805918d2481c62c8703001e314c03d8195019e033402886cf054a1c7463686590ba202d410d87650fbe1cbc05e80e101c6317432f8c648e3b002c62c82a500b231a49038703001e314c03d8c09032a033402886d10d9e450c63185410c0a2d5c37286eb06720cf4630913918aa037c05e8729103e1cfc3b487a904a21084211817b8c5a004c1bb83791fce05ec0b04059801606ec62c8059016b08f46354059801606ec62c8703001e314c03d81bd18c20aac0d88c5501be065406780cd00a21b4436780590436174438e865918ba31b48158c63090202f43938729103a207c38d8769016a316c19d860504ad1c76163836e8e07033406386cf03a607641328c5a80b3014400581bb037a31840078c5318b206c462a80df00b20aac3ae881d0eee1c0c16992028e0706ec00581b118aa037c0078c5300f631640de8c610556065402887650fbe1cbc05e8761101a1dac39186d10d9e02d462d81d90676095c3248c6d0cbe3194815847918c502d600781bb18a601ec0d88c5501be033406386cf04c247bc1338249186d016603d82ab032a033c06680c70da21b3c88887650eba1d843ef881d101a1cbc3bb8795017a0d6419d8c5b04ca09840158267086e0b346318c5d090211e4906400b8d1219f409480b50efa002c1a78305065e1c0c38e805919e604a46508103060a0aac06780cd018e01443678ae70676426410f82190ba2074c32c8265243142660ca86d10eca1f7c39c81370afe2c5a655c6d10d9e12049104ca1869e003c0df8cf906ce33b202cc0b50efa002c18281290d1219f41a7832f0e061c74155805101c2328402c8cf3195634a2679c3050e06430438e4cab80f60aac6558cdd0676283a655c195019e033406386d10d9e0994130802b04ce10dc84384811a2d016602882ab060a1c0c0708ca10e3a01ec0078195019a031c02c8ae70dd61b3c84c91f304ce0982650c0cf019a1b3c32c85d10f2f409c10f471d8556003c06680c7198246343b2875d0fbe207439787170eee1bac644871d18ee0384169471d801e0654028865f1902321c071847b07e602f400180628e07003c11e8c87047a08d411c83050556065406780cd00a21b3c03d87031922484c90a81d906760d643ca8797101a1ffc3b0917104421c746514703846a08e418280cd15ce0cec868836719a6476c655400b8efa3284908800f194231ec05a8c950efa04a4344867d065e033490e92230e06002c67952318c0a3352913c2ad00a2038437a400b801e31ec03d9191032a030406680c700a21b3c0e683672406038414f91071a16120c843826704c233540058269188e44b46565107853e033c06686cf0cb2174410d9027a04e0b4a650c0cd025202d490e92230efa44e46509107053e0a946488c8f05be42aa883c00f18de01ec0ca80cf019a031c02886cf19260d8464880e1244e328c32c85d105a61dec40687610436443c883522f84ca323a913cc91090645a290ec1b1037a32528ebc3d907c2018a403c825100e19ea381c6d10d9e40ac6808541162d01660288103228632642a0847f00f604a40ca80cf00ae48743b287df0e5e1c0c39c8745017a474409b81612282038c02c8c6709d605d464d91d707fa07541eb8373002d488e6839139193d47c611e8d26a1830c1415590c0a32f099c12750c18362040c0ca80510da2162427581370e6e1ffc3b1921d194308f46504cc1990a06c4637477d816a32340d88ccb229a03340949139197e003c639807b032a031c02886cf0efa32dc130826705be32e407082a10efd1df60668129016a323489c8cbf054e06c4665914d039a1df465c8ca786ce32f23bec00f18e601ec0ca80c1018e0144070877f04ce09b41348c3f225a329210ac6eb197d02d665380b5042a0d8465e4215994e02d40a480df032a014436e8cb9199a19ac122918b00ce017c91783e107ea00bc0188cc1199230fc230837b09ca0ef205ac1bd0292037c0078195019e031c02886d10d9e02d48609197244e1d443a9880d0ffe1bec38987350ec21cb43be922300be08e410a821318ee33b403d8103017a005c23f837323e1488e0a480df032a014400180050266488c11c821519da02f423f922da286339a911c4eb0292037c06780cd00a2019c1f0922321a20a9488785d107b9488e06f9222a44f052406f81950395488e14f82d2a41f08e48eec23d19dd465e0a480df032a465a860c1bd0292037c0ca836119f243046559197a206462e389880d0ea2072a860c00f18f201ec0a480df032a01448ed91dd19a6430415280bd08fe450c67a40b5801e065469580b5188b462c63b40b5832a34ac0a480df00a201ec08191d121ba1ccc39b817502ee20743ff870f0e5a1d8c88180b506c23112881c051046a00cc02f4c45988a46e46554ca78292037c007819500a2440c8cb8d2b194e31ec672810323a24374399817502ee20748b28c470e1e01848dc80331959329e0ca9103232e052406f81c1019a031c02886cf055642bc11a823d241e0984911810323a2437439a817502ee20343ca836f06b20cec62091b9194d488e0078c86a41f07048d7c2df06dd465e88181c10252003c0df814901be0654066805118e632fc08191d1232e437439a8c3f02ea20343ca907b241e32dc153917f86760d62881c1c10252003c0df814901be03348818cbf232e) (ReplayFast.packedGroup 6 0x16412682a9017a1c9c40e874d2416437c6349219193d437e905800b23be49140078249037e016412682a9247243c40ca86d10d9e15048158c9918c6052486f520b801e002c8ef90f1247206540289245049206fc02c824d055202f4394881f0ed21b44367817502b249340ac8175001e002c8ef90f102f648e40ca8051248a09240df8059049a0aa405e8729103e1da436886cf0a8240ac64c8177189246e483d826724150926005923923be491400790f1032a014436886cf0372491c19d82a7017a492c394881f0e7e1da402c815f0022095c92482491a5148e606780cd0da21b3c32392252471492e0ba800b23be49140dc9247054e0cec00790f1032a014436886cf017a1ca440f876900b2492c694924d993e40ac0bb8d17189a181483d826704a5492e92392498a821bac83bc6d10d9e41da923c6d10d9e341c81585411a0149168b5854119b9490e0818c5aa48333541548d0aa1a34344872d0e5245d48fe06780c1018e1b7c36886dd0d9e029c056801f009210dc235520b801e002c8ef90f1049e094c0eb8cb50c0a482a91dd1d719c148ce8d282fb0651465e272853498af316c61b8c5720f6075c8cb522f80a20524099522b83ba076c914c62d1fcd489e00591df001e41968d390651911108e3028422a393030406391c8a443002c8ef81952441488e00591df191e003c63a8195188205dc3758cdd244306ec62d92198292070a90ac2a7245544160a49104a4270a9c8f2520d86c233e2904d15b0f71481e1a68fe6a3e70a9c19d8013002a059420d8256a3e31bac6764cab890232aa8cec6d10d9e48ea655c6d10d9e32ac241919ca3af1bac66e519d836248ea8c8c26f1fcd46360a490dca22305248e850d19a0e06ec6304cf38e4e02f23abd0a91a0105ee36e80590cc902d691e82a119a90166904800b801e06540288059016a06b43ab800b18e63234665914d00f6037c05e8727103a1ddc0bd8cb905a60914666417b816a06b40058c8d01be003c639807b0eae065402880591996453405e8727103a1ed40bd865f199a331c1f984a280171d5c06780cd0d9e05ec32c85d1016a06b402c800f018e01440058c85193e01ec06f911121a24634676910703a60764679518d8d9e1b4432f8d1d22e340ac23c8d16a223002c02c91f0a1a3065405e872b101a1d8406680c70d9e1c0c887922899e7099466e400b8eae033c06686cf02f619642e880b5035a003c0ca80c700a21b44679800b18de037c83c90c104ca00ac0e984370e0601fc63f50c1a1e231d40ec8702a0f31b44367847f2125002e6798757019e0334367817b0cb2174405a81ad032a0144368807b001641e4851870308fe4882851c0e101c6324432f8c9aa0f3033406386cf03a60764917400b80f633cc0058757019e0334367817b0cb217440ca80c700a21b4406f902b20f2074c00881d904ca45ac23f8541017a1ca4395881f101a1cfc3b0816506aa087a83cc703043611ec23f875d1a26207432f877705a6339a679c00b001e08e411a823d190e33bc36786d1196640ac8ed8d1919be15043bec33b16a1002e3ab80cf019a1b3c0bd86590ba202d40d681b900b2002c0ca8051233a32548c88d0700f6037c90292110e051d5e06680b5035a06e4005800f0dbe1df4155829f054a467464a8cd519ca47bc6848193188e08f43ab477d819a02d40d681b9001e1b7c6398c8d197e0a9c1508cb7197247bc8ed8ccd032630fc65282430eaf05dc4b8417b816a06e40bd8215842a0ab41578cbe842b333c1558d0a82f71df405a81ad037201640078195019a031c02886cf02f6333c6448ca31a1634a483c807b017a1c9c40e8757042a3384132826103a607841338cb5046a00cc0fc4215801e322403d819500a241e405e8729103e1da439f80c10da21b3c19d81d9049e099c83e90a302c505ee3be80b50372016400786d10d9e05ec6658d07190a085466e833b19e6427e240923a99e7085466e81d9001e321403d819500a21b4436780bd0e52207c3b482570493181491d4215801e321403d8195019e033406380510da21b3c132802b03a6078421b8cb11a2e08d4019848119e505ee3be80b5037209240bd909f042a03348608239046a4342860c483032a014403d80bd0e4e20743bb81b90dd6033406386cf19aa33941308267059d427e05a81b9001e1bac63d417b8492120c007819500fa05ec6398c770472489a124c4830efa003c36886cf0492469c639909f2056419284fc00f032a033c06680c700a21b3c13291ef23b600ac0e98c3918e201e4018823519e702f4650c7030e4e174440e870f23ad092605a81ad037209243758c948493120c3be819500a201ec05e817b0e4e207438d80b503721bac03d80cd018e1b3c66a826123de099c1248c4698d71bac66a417b89061df40ca805100f602f4394881f0f521da439f80b5035a06e436886cf205601ec24181950da21b3c38e86eb197e46446078d010a8218145ab82510842108c19c833d0dca05ea183c30706023f9a38ec6d10d9e1c7464a4c098c0a2d5a3bec0b5035a06e402c800f019a1b4436780df01c2035c0718c6f192a327c6518c911876326c8f790a9191e1c7664c833b0c0a15045ab40b58016003c629805918d2031c06786d10d9e033405a8c5b04ca00ac21b8c630a8231640f08c57046a297a381d09f0435)) (q (ReplayFast.packedGroup 6 0x2ddc0438491086610dc069837d05c642b423a4c5f8016034c077866a96ef34041618b7697a712bc0694b77a2f633d202cc54102b601ec00586dd0d9e0cec9228085236a0af4130826503a607841248059166f121c069865f0e3b03c414c4249810a1b3c15e826500561b44248843680b301443678d13198a32bc24a80e308f60aac11a86590ba21c0a007c72b22b6018a005c00f00b2038406b80e3001631dc61c8c812152197c913400b8016033c06686d10d9e09240d781b122861c743238b3716ee341c68b8d29067630225bbc71d0da22d4459b80cd019e002c323871d228609240d881af035a1b4433e86cf0d0e0cec6308d0b1a0218145bb850917a634125bbc249035e0334067800b00b2038c3238b370676342c06b91431a0218146238d030e3a030436886cf07fa2ddc259846119fe0fb46844b37819a033c0058647049206c40d791df24391c760679143049206c40d7800b019a491c323840f242a09240d880cd019e002c02c80d701c6191c20791df248a06bc923833b035a1c7436785410c0a2cdc691814d124d2cde02c80e30362347406b8c4d019e030436783fd166e12cc2308d0f07da349a62bd2151a351d5e6838d03188e15043ab471d995630dc8548c648493016407080df192209241b08c928493016406f80d71876038c64d90a91932002c8ef8c8f0492328c30286d10d9e325438e833b06ea2d5c64b841308c22d0238ec05901be035c61d80e3193642a464c800b23be323c1248ca30c0a038464880b3001e43c4344867d192a1c7419d8c9f037631540818c572466322a62bc0510066075c8d982568493016406f90a280b3002c06780cd0da21b3c02c902b0c8e489a02cc00f0016477c8788195019e0334028824900b206b40d781b121e648e405e8729103e1cfc3b487a90c8e315c0b0906d2485315e36786d1205648740bd8cd3020605941a5833b067a303c6838d010c0a108c210801506ee0de42b586e5245209420bdcc6d1a16040c19d816480b30924007800b23be43c40ca80cf019a014436886cf02f606f40dd90f300b2317c8158c5720da1cfc40f8729017a48648c3833b16ae44143248ca2a0db05840b181030676318262bc0cd019e002c0de90f3001e477c878819500a2482c62b80bc98bf01640bd81bb037a0924007800b23be43c40ca80510da21b3c0ba8c5f20da40ac90c918702060cec5ab81650c921d046519077101a05dc0a4847908221bec39a8c5123a2348459c908320e941b60ba8c5f00b20334067800b02f606f487981bb0492003c8ef90f1032a030402886d10d9e02f43938729103a207c387873f0ed21ea483e902b19a6040c0b2833b192a34048b28149084600240304cd398c2318c8f9842298bf016406680cf001605ec0de90f30376477c905906c82f7002c8ef8c5f00b2033406790f3049a0aa40bd836119a5317e02c800b02f648e4124800f23be43c40ca8051017a488c1b081b9049a003c00591df21e2065402880bd0e52207c3d482490da21b3c91a902b18be004c081842318c5317e91a8c930d9e1b44815800f0016477c878819500a202f4395880d0e6a1ca440f87a90e4e2074387824918be48bc0a484eb2482108c67a5241819e01441b9800907ae0f840305235801648ae8ef8cd2a4471ca440f87a90ed21cfc87881950da21b3c911816302c2004c90e833b1a1640ac2118d00a447065406080c70da21b3c0ba921d20fa488c64a902b02ee34046238605008a108421c80a8a4471b44367833b16ae40ac910c6eb246941f66518d0b20fa0cec13381650022093a90ed23b19a91cc639880bc8493003c00591df21e2065406780cd00a21b443678249035a06bc0d8924721e6491491c833b017a1ca440f873f0ed21ea402c902b081e32ac90e810302bd487686892158dd6345a868c565067618142a0854323e6094c12b841f18261b9c1a6922a995731a42a08c62881f34a42a090768493002c0ca80cf019a1b443678249037a06ec20790f321a248548158647230e0cec90c910519554866636848118c544160289104a42b477c323920aa1e743cc15382a90c8e342a879d1df19aa191c90a50d1881e09240dd800f0016477c8788195019e033402886d10d9e02f4394881f0e7e1da4815864718ae43440af80110206095c8798c6ca1a309242078c570e56203439a81bd0af60654368815d0676434464a4c578e4e20743a6800b23be4884647440f849206ec62b8059081e32ae6558ca2881f002c8ef920b0176055c0ac817502f6003c8788195019e03040288177081e12048a18c63189205248dc907b195e099c01981d7049e1dac40686fb0e261cd400b8061245e0dcc1f084eb07ad103e0bb80bb02ae0564367907720fa314423c8419081e099c1458d211682094c65a90830ed6203437d520ba2d612046704c57849206f400591df00b2315c86fd2152481315e12481bd037601640ac8175001e002c8ef90f1032a030406380510da21b3c05e87290e56207c406873f0ed21ea439a906d2056315c651921d193247cc302841f04a610e40488267015a30ea62bc15702b205d40dd817b001e002c8ef90f1032a1b440bb90e5186e46e462b506d801e002c8ef90f1032a014405e8727103a1d340bd8cd5191e316c6709223237241b2124c00f0016477c878819500a2491491c8249037e) (q (ReplayFast.packedGroup 6 0x68403d81568a7b014436786590cbe174438e8d1e83b70cec15381a100f61b3c2a1853d23e6181420f8257114e094c21c862d0022075c0ee81db04ce1b9c0af8175069a02447f38c071816011c0574c8b90661bb262fc00b18bb1b442c74c1380160144368910d092631642c9810309d613d4099814d199104d6028920319d631740a6813498231b44249858e84631cac406876119c202148da8ccf069e085400580510d9e08c4158823503aa099410c802705fe0c1409f8c6c97a7002c1354b69860a42ba59bc2a1055632e23aec6dd057a056c335426b8da2447a0abc103060a452202cc6d10d9e40ac02c826b1a52002c68b815701aa037c07080d701c6327c6768c4d1a3a0d940408d070b063374302833b0eba0acc3bdc48701a51d766948ccb0eba1754693475d8d0a19f436785e716d1160e15891ee82af01641358d291a2e12040ab8d070eba3374302858319964834380458380b209ac694807b02a21b3c9068ced047245a42c18a2c8ebb01ec00580510d9e02148da82bb2156332c132835f04ce0ab40e981e105fe32c411a82190eca1d743ef881d0e5e1ddc05e82cd032e33b41b28c9e82af01641358d29090201ec02881a1055e02f4394881f0e7e1da43d4815723be3374302833b21a2104e12b801102bd055e02c826b1a52120403d81a100a20abc05e8729103e1da4665815719ba181419d81d904ad055e1358ccb00b234a4240807b0342014415780bd02ae33b411c82af0de9055e0428729103e1bdc393881d0e3609ac03d80510d9e0ac48f7826104ca313413381d3006209bc049841302ae005a3b3d10b19791d5e043848501fa034a135c6cf0da240ac1354307849a342a137c031012d09ae2a08059244a068c03d8d1b04d609bc68082bf056a0c0459b426f8a820164137430181be03843ab8c9884d701642a08d1b04d6335c1549225034601ec0288301017a037c0708c9919ce0d943bd430180b2150468d826b19ae0aa40d1800b00a21cac40687350ec209bc680835f05fe0c0466287670e0109ae02c85411a3648940d1807b17a609ac1834bd381c2035c67391ef18912cde6628ce7047245a23bdc6eb1a011d9e19183651956444464c430780a21b3c04291b504ca331401581d303c20ab465780bd046a00cc650430180a2422c11c8cf506c2339a137c6eb1a3509ae06580590a82346c91281a300f6002c02886cf236a0994662802703a607841568caf017a08d4395880d0ec2086417f813f06be32ac1828d0080b31b44367902b00b105768ad876a82a712440ae40598602016403d8d1702a609ac14d82b705820b0c15e8ced1996341c66e80e103b208e40d0826f08324622137c051017a1c0c39385d1103a3fdc3878d0f2302349a135c15309160c0468b805900f6002c32f8ced02b6349c1228cdd04d6065c64f80fb10b6034a135c29d048a038436786590ba201443238ccb03b2443c3818761083220343b5825682a70c0468b853d0a86304c02c807b00a23474071847902a60a6c15b82c105860af46768ccb1a0e337411c81d9034202f4394872b103e20343b48761210e095c845826f04d6181c18341538602345c68e847901c6002c028849502a633743b380b7034243d40cb8d07193e0d7c1b282ff064633b466585d78472175a3b3c6cf0cb217441808d1708f2038c03d80510c8e332c69382a503b21c7611e870282a71b3c1808d1d01c6016403d800b00a21b7404291b504c20994665826703c2034c65882e1046a33b414c829f210e02640a989648baf409c84543018ef60b0c923871d0ef614ec29f854100b201ec36886cf20560c022e9c0e101ae310a180c2bd05820adc14d80511822335c6738cc501c2076411c86571a323fdc686803507da018c387881d0eba1d9c8878219049e175c2e9830104de09ac7f3471d8ef60b0c923877b05820adc14d853b0a7e15040d1805900f61b44367871d20562cda007c00f01792cde0288c111a26339c66280e308f6076411c80bd0e061c9c394872b103a207c40687770ed21d8416782570432189c135859d060d1c763bd82bd0e391dee2a0800b00a21b3c59b848b0cb2197c2e8815b02ba335c6738d1901c20a7412282d30ef620343b0910f0c8e331259bc49500b2002c3cb889f20791e5e36e866a8eaf0d94673471d8a8245aa0aec6d10d9e2f4a0adc6dd0d9e0214130826501a6078438e405982b605640ae879700b21d5c1618b371a0d1d5e634800b166e341c1af82ff231a327c1b18cf880b305640ad807b00a2016462f849919160a6c15b82c3057a1d5c66a920519ca035c018826d2236024a645cc5f0916002c36886cf19162f4e0438bd30865322e62f848b00b215043cb815d02b2002c6558d0106be0bfc8c68c990c8e44e262fc05918be0b0c9234c5f8dba1b3c64580870da2124421986df086e0df462f8474991701642a0879702ba05640058cab1a020b0c1af82ff231a32641b18cf48f2f056c3cb8b371a0e0b0c8bd8cf8966f01ec00586dd0d9e0cec66e8085236a0af4130824904ca332c68b81d303c20aac658823519162cdc68e4c8b80a21b3c07184790e062dde2e884950cb11e5e00580510da21b3c2a08059248e0b0c1af82ff06462ddc24586592056346432f85d1198a08f467380e1053e1e5a5bbc059248e0b0c005917b0a821b7c36886dd0d9e) (ReplayFast.packedGroup 6 0x2040bb8c408e3b01ec0288879115e0aa405e872b101a1cd424386e580a2326c8888c6486ef0ce40bd82b323be01640058c0f0c8e1c74372837718d51c76681830701fa1d5c38e80d286ef1b441bb4c6b98d63382607c493092a22bc3008c098dd610f2457c495090e348243cc48719b11ba605e8cb30e510dde19d889d0dd6034c07e8d20867305ec159800b0da21ba419c81a1033e349c1b2853d2042318219cc33906ee002c37480590da21b3c19e903d05be232c125887886731ba40bd800b0672325c3728c111a0d1c766828d008dcb477c02c800b0da2163c21e443f89d6014428284f518b6336c081814d026510f636886cf19ba34a4815833b1812345a19cc07b00a21ba40bd82b321e602f4394881f0f52477c02c86d10d9e10fc21e8c0f19aa0c1c81583391a0110fe374871d02f510f637590a286f31104457437782f60d84915433d8da22d4219cc605220a2d5c210837706f20cf419c86e5087a10fc7f346e9892a126467c453d8342068c683417b80161a2433e817b056a0d7c1b0832b0dd23174692910d0a79349615a824d244a12048988757221a345a62ec47718ba313a374c6e90016016436888c5207933de3498fd68dd31ba40bd8361090e33da374c17b00160d946928c110dd134960bd8495049a0d8465e8c9300160ad41af82ff1a49324e1b083651925349603d8051055a02f4393881d0f6a1d3402c86d10d9e2fa40e586451a22348e02e84a29a2343f405e46e98346065c64f4231854a422a0bdc6d10d9e05ec1188d030dd2197c81591868dd305ec1188d0300f6002c02886d10dd2341c64a8489032e197c2c9821509d602f4395910d101a318439a906c8dd305ec1188d0301fa303c65f805900f6002c02886d10d9e068c374865f042a0c1c05e8729103e1cfc3b487a92056340468280d3056233540ec860508462d5c128842100260ddc1bc833d06721b9431681610ad63f9a682c6d10d9e021491888ca8dd305ec1188601890e340a118c17b00161b4411884770b1e1b44367853d244a427c694453d8da21b3c815865f1a3a11fc68942319a2206840bd807b0c0214f487a81a100f605ec300853d042a016436886cf205608c4374833b24422d5a374c00b0c0f1bac68e8cdd01fa3412118c1a100f6014405e8729103e1ea43b4873f00b21b44690823120ee03f419d81d923e6107444e8163049e10e4048817504ce02b4628453d80160adc32f913f198e336415581d90a7918060bd8495090e34743758d20820f07648f98b5702c605941278105883a180430386e90ad6041c08292069a23002c6084cb3903e1ea20bdc17b00161b44659858e9a0b021415880d28867021c2194cb3892605ee02c807b00a21b443678d11189e05ec6838cbf034640ac6808cb3042a0c1c05e87270e521cac40e881f101a1c3c3d48735220a0dcc00980151a460f841f883d707b2341427585d109f61c0c630805d026532ce00582b7227e342466a83f3054a45a2627c6d10d9e11ec8b8417b9a22313c10a90f50d9e1b44815807b0342014405e8729103e1ea402c900107e241f465990ff034201ec02c8729103e1cfc19d81650202002c0bd8d2521a313ec0a0507d87c201ec0d08051017a1cac40687610e52207c39f805906e6004c00a83d920fa0592659c729103e1ea402c807b21a208c2627c1a100f6002c02886d10d9e0adc32c902b0ba244fc65991650342016403d800b00a21b4415580bd0e52207c3d4916907e6346466f841d08820cec627889d01de034a8b4c05123c932ce0d0807b00a232cc8b2cccd07e6484c65b513f8d9e021413082e185c2034a885c0f903a132ce00a81a100f6014415580bd0e061ca411e8235103e3464659873f0ed247cc90d4d1180b201ec02886d10d9e032c06884771a22341c60781a3205612546808215060e02f43938729103a207c38d873f0ed21ea48828009002600541bb837902ca05841a5910b19aa0cf4302825108421b94316843d1fcd442e367858304c2311c1338441012d4416211841d19aa11042c18c469a470144004921100c5344623b805900f6014436886cf0342125410a80bd0e52207c3d4902b1a22348c86890ff88464852868c6eb1a2e337420e858308823132691c05100b2125423b807b0342085405e8d1100161ca440f873f21ea43441f883e10e5620343b08373002600540b2833b1a4613ac1ed907d8ba20d541104d2388ee034406586cf02ae1bac6348cdd1a46099427d907c9a231ca440f87690e7e068403d9077046247cc68850f599961bac6674d118e52207c3d4873f034211dc06280cb00b201ec83b8231083a0cec21c843b0882058c6888c5102ea012405450d18e4e20743da84770945428e02c86d10efa08c2841cc470b06335283ec027028141d62208b96a0db040c9174d0b817a43fc099405980b21b440058d0b0b1d409e36e8666992b1b446818ff51929349e0a88197227e3254191835e9a3f1b447fa83651a05343e36886cf086f021c21b4d0b80b2125c2448cf98dba198a67ac2a3055a32e2675c3050c0a2bb2648c6d119223fd46744c3b8da233247fa8c8f0b0630ea664cc4b0b063362658cce10b0631420edc73f0ed21ea40ed4ca187ce127264bc2c10c8d302e368800b08ee163a603d18b00cd1c7615986468dcf44c4632454380a21744907870282af))))) (q (q (q (ReplayFast.packedGroup 6 0x2c02c801301c2035c071810702a61b4436780b5188e0c1c65f90a91a0218149088a64816b1b4402c80b502b7004c07080e3020e037c0ad817b992221e20adc01301ae420c00980d701be038c61d81071962002c303800b00b2004c07080d701c6041c24381538da21b3c6748d031a42332419d86eb16ae34743028d13091e0dda083c1530916197c00980e100161b4402c80e3020e02d467241538026038c06b80e100b21b446748d03199202d619d8a2500260164368805b1241004e02c800b02f6004c23b80bb02b602d4126870105ba175c8a78c0d241608e430040b582b6004c23b871d02f6016400580570da20b0c1af82ff016a1b940a9864906320dc407d8ff501a6191c87d88608c9302ec23b8c5f0c8e108c8a68cca8c8f339c23f8cec816b0b0c23b800b020e04d405a815319ae11fc62f8cdc82b7004c0bd80590da21b3c0ad8647244a175c37c833b16ae192437a46f98026191c9128c0b1a0d191e0098477192e1b9437c815b002602e405d84770e3a002c02880570da2191c9028cbf1a0e08e42c98c951fea141427a84eb18c2319c081922f0e661cdc40e87ff0e1e1d8c02f910f006a174460946478dca05ec36886470ece1b4402c815b06761be4665823914491d9e00986f9229a08e40ad833b00b21b44512475d84da2a5237cc17b0e3a33a400986d1245a11fc3238cec82b7004c0bd815b244a175c37c84811816467237cc6d10deb34a4323cff506dd175e00992250e3a302c68e42dd99c633c20adc01302f6002c09a916b08fe2f4c66e413588ee1d72083cce919a20af40ad401382f601640838013026a093438082dd0bae1d9c300c05100ae1b443678a2514ca1914125860522e5175e0bd8013026a1c0416e824d020e1c7402c807b02a2002c02886d10d9e02d42eb8c0d196e08e4532864522d6445c87680bd0df2421a2ebc0130e3a041c24380b599b20aec05a41358026041c0bd80590016015c36882c306be1e5c245813506320dc487d886101f6034a09ac17b020e04d414e85d70f2e122c03d805118be3334665824503461bd22ebc107026a0a740058013087f0b0c1af82ff084701442eb413580260b0c083871d016a122c3238107001605ec38e8013058602d42458c0d19be091436786590ba2054c66b835f05fe01ec0a88051196e317c8a38d11222e43da05ac00b06be0bfc02886cf19b202148da90ab04ca331c13381d304720a7c8714013820e1c740bd805900f6002c02886d10d9e329409a91df016a02f4394881f0e7e1da43d48601087e1ddc681830720563404682860508461084009801508720584128817504ce09b462380f101591dde05a8ca500f61b4419d889d02ca058c8138011020605d4127826704da09a48a1877719a61bac886843c8eef31448978cb4887f180438e8ca500f60144083817b026a477c05a80bd0e56203439a805900161b446708cd5181e10fc2c98c08887f338402c843f1811180609a817b0f2e122c64b41358e3a3294083805900f6014436886cf026a085405e87270e521cac40e881f101a1ddc3d487610c0222bc6818cbf060e40ac11c8d01221e108c2e8837518273fdc67f48af80b2085436886cf06762d5c8a18cef22a6333a300c71d194a01ec0288135042a02f4394881f0f521c9c40e870f020e05ec02c800b0da21b3c6098d030c0232fc66a902b02b608e468080c3115e3fdc67f803506ea018c20e83e1087212ca457c0850d9e17444574c138e3a329403d8051026a085405e872b101a1cd467a8ccf1826317267ac71d194a01ec0288135042a02f4393881d0eee33bc08348af8e06150e0e9826304ce421a09ac71d194a041c0bd807b00a222bc91e80bd0e4e20743878cf5026a32fc11c81d90a863fdc67f91811a1104d603d8051017a1ca440f87690e7e041c02c86d1067622740b28163002205d4127826704da09a409a8d1f80a202f4393881d0eee33ba67ac71d194a01ec028817b115e48f405e8727103a1ddc0838cef198d22be24a817b001622bc3ae8cd4915f1c746528495020e05ec03d8051054202f4393881d0eee22bc65b8cef84720b4a652c1a1032e325429e4135987e44bc65241078e3a05ec02c800b0da21b3c6748107026a33c43808cb9245a336e2438c0d19a218148ee8a64981b0aec0ad4135820e1c740bd8ce900f6002c02886cf09160b0c677815b06be196466882ff0ba2191c65c8c5f047a0a9467681a31a21041e0bd81070e3a33a443c848918bd041e0bd871d19d2122c64b871d02f633a42458ce50342303402c807b0016014436886cf166e32e405e87290e56207c406873f0ed21ea439a922d0eba04d466891e1020e33b2635c33b060a2b923b3c2390ecd31763758cca826b002c36885930a0a13ac27a8134915f002c3ae487999ca47c4678471d89321b960bd879685bb085467a82dc8673451c1528cb882f7016400586d10d9e05ec8ef82b3067211dc62e8647244a1b94183837701fa034c32488ca8dcb489402c8c0b08790dde368858f1a390ce60bd82b300160ce41bb81a11a4e0d9468f853c86ef0ce40bd82b323be016403d81510016014436f86d10d9e0ddc1b2835f05fe0c8c38e8647049a21e415480bd0e56203439a86e501fa1d5c06980811196064c3028849193205dc6244879801633646478c5b01fa052408180d321ba) (ReplayFast.packedGroup 6 0x181e07e877a8c0301b404286cf0562175e2eb8264820b002c61a8481183e015408245d781ea05ea2e9c00b186a164e3758c30887f01b424a82b1227d106e36e86df08e21b446558c65186e110459c835515f905ee00e806a820b002c60f8c2d183a3054155803708820374045d11b012d01b6036808b0ba631ea045c1a1033e14f48868c6080db43c4005806d020a41940bd808b06ef464c613408b8d1219f4197805b0da21b3c19d808b198a318c68d805503b2040c1828aed0dd6191468b82210926164c3b284eb02b71f7c39c813681170cec344867d065e016c36886cf067203d4045841b06ee2d5c0ad8605060a333a1bbc33b067203d404586d10b1e0dda20dc493087e0de61bb843d0dd60d9c67e43778a8232ac1828cca81170cec36886cf110622145728aed083215040ad86050836040c6678d29092607642c984eb02ae04dc39b87350ffe203437f876d0e82005c127815f005e022c1338175014e314219cc00b0d9e307c60b8ceb186905ee0828cd519c230448eb415388d60fec03741058d1219f4036832f00161b7c36e82b70cbe054c82d8c7b18fe30646398c53190203d4182849501a60204082817a82a701b40a984951822197c15b86890cfa0cbc36f86d10dba0c1c07a80d3010211c419c8d01248e340c1bc8c4686731b44367833b110a227445388991956105c1828cc4860f1a2433e832f00161b4460f8c17184e3ff463541538cbe0adc344867d065e002c36f86d10dba1b3c6108cd519ae32dc62d80f5060a12540698081112e222c082c471082e2222036c06d067241941bb810500da0ce4832910d06ee016c0a98d01049b491c18386050da21b3c5f44153a21a419487885d7049a0cec88681290da21b3c2408605114a2d5c2a081db193e207c39480bd01b2039c62686e707fe054a2ebd10d081e0b722a1c17718a10416344867d020910fe243843f08ee016c2a18d07199634a464f8d1d087a015407391eb03b5150e36886cf0a820b74183860517d110fe62b8d0086ef002c36886cf184e30ac61a833b0c0a2d5c8868ffc820b0d9c193813f0036401a009c7a90ed21cfc2a0800b183e309c60281d9067647cc12b801302ca04140b143398cbe0adc00586df0dba0ce482d8c7f1832320407a849501a602040bd8471082e22c219cc06d092a443415b800b06723ff492380f50676227c0694339856e002c368833d0676309c07a88c501a50c6668980e719310c062a082dd8da21df2083c00b1836039c616406d80da041a0a9c03d2005041e886921c80eb010c03a406d8016308407a86cf056e125432c80d30032008403683cf028102d601e915080b7016c15382a5197d016e0a98cd48027093c00881d902ca33142a08cca8017016c8bb805b05ba1b3c368902b016a0ddc08380b1016e016c009800b00a21b3c6398c7704720c0404290ab05760994133835f03a64252180c013020e02c405b805b00160c0421f8c74820f450c02d917700b6041c16ec00b057e0d7c18c801318f1041e02d86890cfa0b7419c8707020e47fc1b0832a8673038406f805b002646dc63742dd80b6002c36886890cfa1b3c2a1829b06be0bfc2eb80830e0e43140b99139065605d4013810106c2099419c82dc8baf016c0098c73053e31122a1c0b506ee004c63b8c7f18e6150c23b847f18be32122a1c239002631fc03f805b0016014405e91670e560c0463a880d05861d8489a835e86ef016c009800b0d1219f415a835f06c24664195405b8026016c05a8c7a80b71b3c368902b06ee016c8ef80b50601016e02d8377042a02d4009800b19120c0463b8c7f18e601fc24085430ba7069402c910d18a5150e11c80e1010a004c02886cf017a1cac40687610ba6314c18285430431174e009800b221a463a0adc15b18d90dde24a8c9700b6125405a8b370026002c3688c7718fe31cc070823906ee164c28284f518a6320c0d28305029a42ba1bbc01300fe31dc0708059190a41e468f41078016037c07090890ba502d636880830016041a02dc013234e1b4436780b506ee0c1c02d8605243d016e1bb805b056233521bbc0b50016470c009800b191230448c743018026419216ecc5b231a323a126c6eb2339056e3028c5a816b197c009800b0da2056c05a865f002605ec24a800b207905ee36f86d10dba020c0408087187211c41bc8c7e82a70aac65b40b58026002c36880b502a631ea05ac65f0026002c36880b502b7054c64040b58d9e1b4432f815b205602d4153807d0026002c0288c1100b2313c05e8727103a1ed40bd8d1907e645a20bdc65f02b6004c8d384172015056e009800b01be035c0718c9b189642cc64040b58cbe004c00586d1016a477c63a81538106041e085817280b7004c00586d10d9e31ec66a808300b502d605a82b70026002c24a913f22d6336465b8cdf00fe11e415583f3182201648b440b581ae038c664405ba21205ca02cc1a5035231a43838c848027002c36886cf00b2004c06a80e101c6016c05a85d319d202048548301020e09343808cdb1971041e1619178816b016c00980df1925016e00980e301c2037c083817b02b6002c02c801301c2035c071810702a61b4436782dd05661d5c05a83071a02181453280590026056c08380b5060e038c00582dd0566038406b81530eae340430286d10d9e016c4a642dd82b6)) (q (ReplayFast.packedGroup 6 0x2cdc344867d0d0e033c0d681b10cb20cbc2e8815b05ba19ac80985091fe10b760d881ad0016307c6189161182e015410d8103060a4262165c6dd00b61b3c0098085057a098413281e10532054c076849501a5087e02a910682b70074036c00b0dba01b461140138342016c344867d0d9e004c06680cf0cb2174410f8cc519ae0b2c0d681b1065e318c0ad8d168597335c0ec805519ce326407291070476346210fc6cf0026033c06686590182016c344867d0dba054c0d681b1065e0b7410f82cb060d087e0d881ad0ba22cdc6688cb719ba316c02a8103060a337c84c823b043d0b7602d82dd067a0c1c207831885bb1b7414a86890cfa0cbc00586d11842334465b8cdd18b6150418282dd15050b2e01e806da24619aa009c05b166e068403d800b002630ac6628cd700aa076419d836f067201b2127c0e908f602f2036ccd719ce002c61586df0da21b7414a8c4904da036c54a824f0ed2207c39480bd0b02345c7fa8d1308e22a3c24d8445151a0fec686401380b61b4403681531fea1014207833d06721b447fa805b166e068403d800b183e0c1c7fe8c3100aa076423f8013103e1ca43c980bd0676068403d86d122fe0bfc09f810102ca1d0c3ff876d049e0b2c512433d8676016c59b81a100f61b4436e86cf052a106c19e826d01b62a544398a9d0a82106466580bd03b247f220dc00b0da23ff43ae8c14881f0cec3688ff500161b746118ced0a8208541498ca9152a09cc43b8c42880b002c8e28c2084d71cb405e406d80b601b40a9826b06f30c6419cc03d200d0c6636f86d10dba0a54238831906760cf419c8ce91a3a09b42a08a94867b1b7414a86d1188631342a082dd15290ce63688441151e2ce4136854119d90c6636e82950da233446208cdd19b215042208aaf05bb30f410ac041200d054e02d836e80db002c0368c20811705d40af406d86761b4488f86e680b71b3c03680c7019a065402d8c7b18fe31cc03f80550556054c8328c8923b6160c1308265090231c461c8267003a00dc10a808b01b21bac660421580163064221844118fa1014640415398e60aac02a8c7f00fe065406780cd018e1b3c32f8659190e32042e88479042a476c2c1826518e230e40e9823702a5085663f865f190211e406680cf0d9e19642e88c8718e6002c60c8195042a03740828c38842b0aac02a800b1832430411b90db18e1054e06e870280b701b402d800b2346309a082c03d2059016e03680cd018e1a2433e805b02a6331410a832f18c60c140828d1b0d0a19f4367833b15da19142f38aea842b016c0a98d1b087e01b20a9c05b042a01b406680c70dbe1a24342867d0d9e054c19782dd03620ce48ed858304ca064c015833d063201ec00586d10d9e307c60b8c351836307460a8055060a120401b817701b2267c88e841713310cf602d8cf8867301b40a9805b0d1219f419791a306710b76344867d02a60cbc02d806d019a031c34286cf037e0b74132802b19f2174c18cc5e71fe50b7691d833b06f20b720a9c05b00da03040dd81530dfa174a180c6d124760cec180843d0dd626ac2a18ca286031b3c2a0840f193e3134302817713650b7636886cf15da2b94302840e82a701b40dd81ad00b608540ca80cd018e1b3c2e981530bae01ec367860106760c04694843d193e3474240860503b6039c40f8729114a02f20a9c0cf018204f4342867d00d6007c2f383de80b701ec0368195019e033406386cf0cbe19642e8805b198a346402a82ab02a6318c1828649020b1b3c0828cd682b70c1408182ab00aa1b4419d81d915ca08842bf815b0ec9054e6898195019e06b40dd8319189e02f4393881d0f6a128c1f083e507de343468a837b09f60f5a02dc06d0d9e0334063805b020b0b7c130405b8d1219f4082832f00da197c03d81950182031c00586df0dba016c16e81b1067a106c19d86e518b2307c6638c8d00a6040c01e847901ce02f4394881f0e7e057c0ba815301511b960d880c100161b941829081182d1b960ec8055019a033c36786590ba2197c0ca86df0da21b743728aed15ca088423584190eca01243ef872f017a041c1fd900288370304005908118410cf636f86dd08e2064c19e833b0dca106c1828cc7191a1bd461f441b98aa319437a8c36867b33646478cb71882316c2208177060a265216ec6890cfa0414197865f00da06fc16e865f039a0b7c91f42dd8dbe1b7420d847105ba0cec3728305194d0b763688cd9196e31049228441060a2bf2082c06d0d9e033432f80c1018e06b40dd82dd23b6160c132801d00d601ec0058c1f182a30c46168c1b020e307402a82ab08fe110408242dd80da06ec16e833d0c020cec37380c1210118063689245162e0d545a8433d8376197c36f81ad0dba11c40c9860106760cf46268c9f1a3a1bd60bb844113491b9e00586d11ffa2d42372c6d10d9e2bb4572841715c50b7602d806d0376197c36f80cd019e1b3c32c85d1032a030436e82ff05ba420423886e50c020c04665433d8a820cf216ec00b1ffa0b7461046e580aa1b7c36e84710c0219260ec82210ec2191e406879522fd18063688cd91882491483a443f8376485219cc00b18420cec19c4105806e4472036c06d0016180460c406d80da002c3008c2680db01ec21f806d0d9e0214158826104ce160c8ed81a10c0e180400581051855) (q (ReplayFast.packedGroup 6 0x1f419d805101c20684081849b067a0c24181868702ca057c29b856508363aa40a4817903ba3cf429f876b101a1cd4872453f80fa0a8432441dd820601f4661853f0afa095c12981dd2321106e0ba807d054203b4373841b1ff63cf220dc769103e1ca420d46e780fa020412b825303ae099c8968ed68afb1dac3b4880d103e1cd4394857d02651a1e19d807d05421d0c3ff876d0c93095c0eb864785f63b5a24dc1030342038419d807d0542126c0b2815f02ea164c79e864702923aa40768ffa8c8f068402882a123a2191c39a45938afe16048a4449b80a201f43a08743101a1ffc39a876d23a2094c0a4826710ee3aa20abc4050556055c1828e1d1c7e350c71d807b0472038419d81d92311055e155805502ae35347418e7d1c3a08e403e81d9034a34ac8458e630ec220343b5887704ce09420abc2ab00f606843738156881f0bec775415783420aac7a38e3b1af634ac11c80e11d5a42bc0768f4f029a3d740c58ffb02ae164a202c49b080a103c78b8f111ade39d46f182a100fa0cec070826d04a61da440f877905420b4220dc0e100a20a842c080bc881f0c142078e1c880b126c20d849b080a01ec0d086491e2e3c446f182a1067609b434382528c93068403d8055055619246c18f471c7e37b419d81d90206035c01882570ed61da4406881f0df61cd43b08729002e04dc11080bd0deb0dcc27585d108ee0f7a324c2ab034201ec32486e786760764372c2570d0f1da440f879322fd192615581a11c7635ec695823901c23ab4857814d02ae3d722a1c1d504ee07e20abc1570a863d7a2bec57d0179055e15585810afe055a24dcf2d1ede3a3c7aa8d991bfa0a7c03d81d904720384136843da27a0942202c43d080a106e73a8d4d1d06374c73e8055055608e403c826d2251101621e840500f6068420d81a100f60aac24d8f471c7e0cec0ec81030c0305942c1c41904ad126e15581a10b0608e40708379093634ac8578ead029a3d742c98543892606c42a181b1031a407c2ebc4f50b21174e155858f0b1211dc27581568b273d7450a855d098a12fc19b852e8b07068403d8d7b1a860cec8bf81030f3205922a1c58f0b2213142ad449b8556015403d8e3b1b8e0cec845826d224e094a21fc635052910f621e8e75060a387221ec07b0342103c20dcf171e2238cc6f182a10676040c136816504a610668e38742881f01ec15583051c7e350c71d8dc70472038419d81d904da44f412b44059d0e3ddc19e84051e410de61558055034245fc1bc908a880b0aac02a81a100f63d3c72083770676040c845816523da1d921bcc761101a1e521bbcf670472363219ecf21060a390218cc79b0f5d0c1e0ed836100250b76255846a82e7207439e410780f2036c13b80370125016600b91b10ec9004e009909106de041c00980830da201640d58173004e473c8d6405986da041c0098151066246548d6801d004e4184060806b020e477c0058c2b184201643028c34859700a41e141078026424408341db80163092083c10700160dda083c0130e0e1a2433e832f2326041a0a9c05300aa3162083c151232a1c1c041800b0d9e307c6158c1b182e0aac0cd8305020e30d43028c21056209940139061036e164a083c07f00aa002c36782b70cbe30b40838479017a1cac406876102a608840e981d904ca30820a9c2b70d9e2dda009c01323be054c02c906482a7054c0ed800b238a309a0a9c1db238a054c0ed801300b2002c36886dd186a43e4165415383b6004c0a9831901f20acc344867d05ba0d9c183431980161b4461a82cb1fea33e2183c01d003246b41158329239a0c060d680d285bb03e403541db8026076c02c913a849b077c10741db801609340ed82dd184d076e126800b03b60b7461541db8026477c878824d02a6076c16ec2dd091203d436f86dd07fe01bc01e804308e612ca16ec15319f1076e0d091df21be0acc00586d10d0a1b743678c3518421204302833b16ae22940ed881f0e521ff405e81070c9a30cc2e8822b1fee077c61485c7183a16e45b2424d8026477c16e8d0119aa016412642dd85ba002c8c98c2a85bb004c0a985d323be1b7c08281930601056e8b6825682a7004c02cc495192d004e009815300b20b74832800b02b6306216ec6d105b901660a9801318fe01fc02d8c7b18e62cdc63d805918ee015464290790016306410a8c7104660cf405a8c3882f702147f2401380b61b4436e80131a02054c18390f902f50c1e368817b05bb06c488f417b997e341c2a08ce50016309c10a8cad0466056c6728cad0da21b7466a829304d2280a036c2bd0cb1004e02d801302a601b436e86d121f1056e07980850d9e085418c806a80db054c009805b166e068403d800b00da30ac6628ce71a2e085402a9225195e08cc19e80b5189101b602d815300260b740368307010a1b74367815b01860b2c10a829902f6098a19ec27701b6421a165c00b0b2501b60368b37034201ec0058c351a52085491282cb016a3142165ccb501b609dc165406d810a002c3678c2301e608540368319803a00f48e5826285bb004c0a982dd060f0ce42e942dd80b6054c16e8013067a487216ec00b1846334420783788597333c65a80550466421a0adc0850dba1b3c869826080270b2c36e805b0d9e004c04282bd04c209940f0829902a603b40e9802b003a) (ReplayFast.packedGroup 6 0x1072210c07f0841025603c809489b31a5c26c44d78d2e135a26ac69709a9095e03e82568d7f1a4c35f46c38d261b0a269c69709a5170634a85c08b771a542dd45bd8d2a16f23ffc81510111f2e40a87ca8ff720944114773904a1dca00bc80d002d1d6e406875a8fc7207467946f3903a1bca3d3c81d0ff51e7640e87a68f231e743c8474b8f3a1d2a3e2c7e30f891ece3f187b28e931f8c3a447f990061fe23f8c8030fe11ec640187b08fd7200c3f546fb90621bea3f9c8310fe51e6e3cd88008fc31e6c3f047cd8f361f323dec79b0f791e963cd87a48fbb1ffc3ee47538ffe1d4a37bc81f0ded1e8640f87a08eb3207c3ac46db905a1b6a413c82b0db5208e41186da9043208436d480b90521b6a402c8270db519ee405867a8df7201433d40178df6005a37bc6f7002d1bce37980168ffb037c37fc0510dfd1f7e19d81a1054e0d62118c05504611ebe0818053216d1ea604290348f33021481b442f810e10ba057c081015d02ae04080aa8863021c2184435810e10d230dc6cf0c350996042826484bb021412e425f810a097a130c08504c11e5e0428fe284c7021413145578da2155a30fc6cf0c3d156636885588ab71b442ad45558da21552054c0810151029e04080a6815b0204056461d8d9e187230cc6cf0c310466041811882db020c0b6416b810605aa0b8c08302e11576368855c8f2b002c8ac477d8d5a1b123bdc383202d1dde02090028eeb002c618476f801630ba3b4c00b18551cfe0058c288e6f002c611473580163082394c00b183d1c8e0058c1c8e27002c60d47018016305a37cc00b18291a1e0058c18849f002c6134157801630ca045c15701163cb47b78e8f1eaa0a7c03d81d90e863aec072824f1bfa09b40bb82510ede1f7c3918093005e00c401c86871b31093e7b787431d763a3c0cb8f5500f602d46cc810901ca04fc0a181bb1f56093c373c2691dee0bec7bb424f8472076414f805504a244ac3b587690ba2203440f87130e52093c7d38ff709f63e8c39f8fa884a713ec7d4408b82ae1cd404582531d06360c78b8f471bda0aac0ec80d702123d9c39b8eaf02ee1c04139840e8943053c0e2425385421d0c1298e751a9a374c73e8e63047201e413681d904a2128437c4253854201ec12986e71af6379c75680e1047200c40bb90e904ee3b843a2c2fb1e9d1bfe847805e8dcf01ec150833b03b2042412b81430ed61da4406881f0e261de437382390dfe08e407087410e8a09b416747459bae053c27d8e088e830154881805f00621c9e17d8dda8dcf0a846aa87271a69094e03d82a11e2235bc7548de3067603840bb803104da094a045c73502ae022c7418d831e2e3d1c03d81a106760aac0ec82570ed2207c3a78f670e823abc08480df027e050c373817509f607140a78f728e8306b409f81010e81022e39a8157011639f47888d7b034208e43a187451d591d9e1f88c068ecb16b401647458212050c3a2814f09f63d723abc2fb1dc11d1607081cb01c20a8485a40bd90061dd2045c73502ae1d5c04581d9017a35347318109027e050c743819b01c201f415086e702ea1d1440f876904a209a43b0c2fb1cd91d163a781c3029e13ec74c46e781820114040907b01520bec39740bd83b2015403e82a10676095c3b4876f103e1f7c39487790e8a042409f8143017a038411c86e68e7f00d41f580628dcf0a8416940bd83760304084804503420a840408d551b52039412780bd1b4a16040b184fb0a0205d409380a923921e12045c07d054235bc73a8ea901c2068419d8109027e050c0608761103e1cfc3b482570dce004404547618e9e072c27d814f1e751d7620981c28eaf055c3a1c1ad21711d06076858302ea074239ec2451e7d1ce607681d08e6f06b409f47358e3a055a399c23b1ec11cbe32082928a4f149c396c6af0d891cae11d8e9c8e4f036c13681770e011bfe37f826d1bed1c7608491a3027d1c0603e833b04ae1dbc3ef87230b06001404946f985421be237fc769103e1de41508eb10df3039416646e584da09a46ed458380fa068419d858302bd104e03e87530e9e1ffc40f876d0e7e104a250d0e70ed1094e8de825282af055c2508f2d1ede3a3c7aa829f00f607643008ebb01ca02d46fe826d02ee09443b787df0e46024c01780390d0f3e8c324c3fb00e1180619c8dfd0c02085477b4601853e01ec0ec826d04a21da440f877901b608cc16744a189423a0c78b8f471c7e14fe03d81a106760aac0ec83050dc9128615080b5094214fc73e8e3b1bce0c1406d86011dc2010410a8ead02ee19240a591551eb919260d090bf0809180606d805503aa08cc13b90e28a7f0a8403e81d90a7e38746e381a10676036c13682570ed61dbc40687df0eb61c8c3a286011c4a05dc049800502bd180613681d9042a38b4119803703f114fe0ec807d054214fc6e980db04da09443b4881f0ef20b422becea505f63ac229fc305034a076403e82a106761b92250c2a11e2239d47198de300fa068419d810304da094c3b787df0e8a057c0bb91c51d51126e320846a880b068402a830523a1055e0ab8f2d1ede3a3c7aa8d99080a3dda20dc19f01c2423a202c0e103b201ec11c829f087a09a40ee4309849e11ec393881d06071ed425041dd85f63bda0bcc26710ed059603d860082af10140ab8f171e2235bc73a8e330542)))) (q (q (ReplayFast.packedGroup 6 0x1b9e06f81970dce1bde8a58e3e8dcf1b9c081807b0dee00cc20746f7854a076402a805f0deb1c3c85d90e10fc61bcc09986f52241086e24384b282f302d404581791e2239f46bd829f00f608e4070914b1c76067c08187391d5a1d5c0a4805503aa440c019881d0e1e1c4437b8477217643841b9813316ee086a0bcc0b50ebe2bb40bc457d81e2064423180a882f302d40458179114a15f40bc80e50ebe022c39e914b1826052444182690f25304e8a5804501e2222c6048267014e02ac0ba84610f26222c0728c13006a106c02f4c1385f63bea608c03500bd15f6045857d018603048ba4c0f86f60ef2606c2ff06bd302e01583be85a7035414e83f300ce0b4c38b4c0981ca220a2bec75f016a15f4576c239047636aa457c1e3041d15f605a808b02f215f4452cd4d229638740a4888b0ec115f60bc875f01161cf4022857c8f270bec716457da29615f472c814911160bec782457da296065c07281d900aa0a7403e80810f26052472983f310f2099c0558439219a11dc23e847b1cb615f472b4793a296039444588a504ce029c0ba82fb1e0238b41f9841b00cd05e604581790e72398a3afc3591ce91cf61ac808b0f26030c06080eb03b20a741af82ff04621d7c892873c8f270d641bb908101ca2b8c0ec8aec8e7b09441348ae28afb06f439e42d38e0a0b4a1bbc35902f208cc2be8239046647141bb477986f60f7a0bcc35903b205e407087790f2622ba603c05f006237da602cddb05f637da452c0e111051e4e1ac81d902f2022c3c9877906c637da3c9c0e111491de63bc8eb10ef20d643c9817897a7076413388788f27038444182690f252dde27585d107bd2cde8ad806295db09a443c4aeb892a1632541c0e107e2150a445c0e1053a09a40ae417986b2076444581791bae09b406d887882f32a0c07480db1a6a381c8318e0103b20a7410a86e51bb6094401d81789507076454188a51a692b8e17d8d60950703cc84b81d90dca21e2181c7e30605267e24383de929b119405549218c6a0a4a457cdd7114b09b443c488b911602d46aa4897895619aa445c08b016a0d8c6c648858c661b8a441c1d910f30a7489e825090630eb4416c63d105740e42e3473d8586034a1acc08b06b23aa4416873d1e42039414e80b51bc609b40bb88231dae01044188071229620ac7194831853a039405a8de304da05dc4118ed7008201c4418809300720fec7984831832e1c840e1c753038520b61ac8ea9011620b46b78f21229638cc41882690c8d21ce1f98f3e8837052420d4831853a03940a4864702bb075c019825102ba017a416c3591d5202d46f181771e420a7475480e51bc609b44118ed70082022c8a580711c6620a4415c14b08023cea414c8ff087e23c2411c03703ae207e04991bb04a10d663bc8359238a1cf639e8d6e86b30d64790480181f607421accde30c8e09b414e803706b11de60458739835e1ce23adc38106fe1a42147c047051e11a4055460183461f8a2a1c47d093d0d660eb825102f31dac3ad81f88117004c04582ff06b205e47b78e831e8e0b46153833b03420764411825682f305e41ac854305a23d3c6f38ead1cfa05dc3ab829f0466036c01b8277103d0b462a18359053e05e40ec8601224a1de44008e631ba6036413682d090030d64009808b05fe076414f81790c021dac8b1821904761db490b87df1f591e4e17d8ea48c0309443c9826d1ba5150e1ac86010a8608cc11c8ee1042a35ea2a1c01301160d6430081791bce0bfc4008d7b0a863d3a3b1c32d0281150e3b185430ead209607d84b28a8700c43af87590a851d8e14f82ff0ec5200640082151dc1200606d829f03aa09dc81482188c030d6414f81790026022c17f81d90c02374c13682510ed6458c10c8233047239b410a8d4c86ef358417d83768c03076414f87930ed61db48b19217043208e43ef86011b311e4e12b8251067609b46fe417986b2004c04582ff016a05e47b78e831e8e360c153833b03b2095c3b5916304321b9e11a840f1ecd05e6009808b02f21b9a3b1c21903aa1d5a373c3311e9d05e61ac829f016a004c04582ff03b205e43b18d99047208c43af91250dce09423b1c1d9053e0bfc3b182391a9a0cec3ef8257224a1e4a3b1c1d9053e0bfc118875f0ec644943a9825704a20cec13382691a9a398c73680e11002066c70e882502ea0722412c10920f60be40a082fb065b1adc193417983b20a7c17f832d1b3208e40bc432d85fe0cb40d6873983161ce2196c0ed03b20a7c19682391a9a350c19d81a10206095c2c181650ed605d488081370afe3fec6d4432d83b20a7c0bcc2310ebe44940bc8250864b0c94341832c86b339d479681a11e220a9c19d801301160bfc1ac8793224a095c0eb8ed705f63c82411c76d242e0d62184c0e90611164e0d485928ecf01443b3443d853a10f240fc07921d11c0e02a870288470a7c211481d8332431a2c1c2a70b0520560718ca0901b11ec251480980f24752401c199245d20060cc8d2a84df01e4137406380a2018a02fc05100bd0196028806480c30144030406780a2019a2dfc6950b7d057e03d815e8433015410c409780f2025a12ac07d04a9094603e825082c301ec0b0409380f2024a20fc07f083d058e03d8162843b015410e422180aa088210dc055043504de02981368267014c099441d80fe) (ReplayFast.packedGroup 6 0x55415281d90676095c3b69217051e00ba1bbc2351c5a0bec720415f9f5a0a940ec807d00aa0cec12b876b0eda449488090eb242e47a42028e590c8e1bd40af816302020cec1bb87df0b020bfc7628741837604fa37ac17523723c12323c18b23720d9c779400788ce05540178647000e068439387411bfa00c402f870f21c21bd4118474183421c9c152888310ed16360bb81c488d30a9403e80550ed644948ad916323d2017c033912108ee00d401883e10ba216347004007805e055423380070c8d0de6319861e800f0de400384691bfa0d6475d4469854a076419d82570ed6456c02f80310e8237da003c2a5000e3aec4418468800f0a940ec807d00aa0cec003825702ea1dac89291b922b6458c8f4910300be019c8908477006a0f842e8858d1df50de61b38f7706f21bd617f87428c8f0a940ec86471c960cec003825702ea1dac8ad910300be38b4018888a8c8f0a9432390af060a3ddc08186f503b922960c591b88deb0a940ec807d00aa00cc37a9102911746e46e3488384ce0a2c0ae8ef688d3002c02280a7015605d40c887fd0dc600d42348fa288cf00bc233888301ea21e2441d0d710f30d846c648738afa1b8a148c62f052120a600c806a904716842e3481f82ee3ac23aec197033e3892233c155054a00bc23380f501de03e46a68d991aaa34d4393833b02ee1d72233c46721ae35323c9c3671d0d119e0aa82a5005e119c3b387270f2620760bb90d71aa91d9e15281d9238a1cca233c155054a119c3b387270f27435c6cc8d5506761d723b3c155054a076401790d70e673664379c33b04ae1bcc3b64467805e055415281d900fa015423387330e4e435c6cc8d350676020412b876b224a44048f4840508ee350c06981bb1b5211ec2418da50ebf197c6d6473388ce055415281d900fa01543998d991a6a0cec0d0808104ae1dac892910123d2101423b83011a851cce0aa82a503b201f402a83391bfa0cec0d082570ed6449488091e9080a11dc6e381ad1072034a323c1a1033e392a233c155005e0adc3238d991a6a0cec37f828d08cd191e37e82b7054a076402a87330c8e381a399c17505b24462393c1a1032e3aea37fc1750c930114053464780fa37f4706833b034211f40ad4583a11e01820aac02f02aa0d8479041fb8cc21b8a0aac6491ade05546f180d71e2239d479682a70676160c0fd83771d5107ee3248d6f1e223cb415381551bc6035c2c180311cea07ec38780610e3602544398f3907c210e40d0805100f600bc323847704d61bce90b828e8c8f03e4259458382aa39d46f1802f02ee1c9c754428f86ce1f7c17f8743067905563248d6f1e420554147864688cf1874493428f84863cfa0aac02f01de19246b78e75198a3c443958ea902aa119c01980351dae3cc48dc828f03221b8a233c0df032e1bfa12ac5730dc5001e0fd870f00be0014003858283f70cec153817322be057c008825682ab037c077805100f605d48dc8ed7008a075c01980a70152017c133870f0e22457c3ac825503f605640aa86f3051a331437185730ade119c526838f1e61057e19d81a102bd1cae017872786ce3c82324ce75005e19248e28ea91e42378c06c81771e221c9c1b08f2c8e4f0a9c21e90db1dad1b9e31d82968c930414017441ba08a02aa169c1bd05a5103e29184bd20ad0dde0cb875c82f31944069402f82f23d9c0bc802f1e9d0d6601881770ff90b4e16190108523168430f408b8c5e187a017c1791d0e0d640ec829f011609b40bc837702ee1e4c148802f007236343248f82811705e474381791bee0ddc1ac8179011602d46c682d3029e05247c78e4103720c2608490d085a7065c169823901ca39040dc8109061203c47c6876721a23e3a184c239008a03940ec829f00aa0c247c68bd3014e02ac0ba84611f0600d43fe430982120114072807d10f2099c05380ab02ea10e41848f91081e47d47c7440f87e2423c03342d38472103c0788f8d05a63e4a207c239008a03942078f8f0dce302413380a7015605d4230841b18223e0a373c239032e039403e829f00aa3e346048267014e02ac0ba843908360c2402f80671f2200d41f08f8306f613d4372c49307ad103e11c804501ca220c13380a7015605d420d805f00ce00d41f88f8308c23e320e1cfc309063efa0bcc08b02f2070c78b8e831e8e37b415283631d5e05dc06c840f087b09cc41142918062035c40f41c382f2022c1ac875f038639f46e981d904da01f4072872b0879070e0e182911bce1b940a486e68dcb00c40bb8239032e039437f4291853e076414880310f250a4611c914b1b8e052444587268387070c6bd82910dce052c8ab8f5c8523070c3998290880f111404a42918386379c41482770ead070e0e18291103a229411d914b1cb10a4637280e5053e0a4469a826d02ee208c5714291829600bc1488039114a08ec0388fc1080e3ec2452c0e504da220a372c1d9053e1e4c69a86e5103b452c6e346e5853e07643c9803f02960a468aa8e08838707640cb80e5053e0a4411d8e0b04da05dc12881c30ed90a4617d82910dca23c23c9c0e502ee09b440f475f81161d7c1b18e628ebf022c1bb83631d591ce63f1870f00c61bde1f98f608dcf452c71d43599cea0d647884179811602d40bc8f171d063d1c6c187391d5e1bdc373473d890e0f5a37bc1490ded)) (q (ReplayFast.packedGroup 6 0x76402a8ebb1d8a016c24185d682c71c9c0ec80550fbe016c0b181490ec1058e19d82a503b201f471286fd1d8904de29f8727005e001c008815b06ee10f40dd87df026e053c0a48e5509ea05240ec82a50676095c3b690eb0376031c2c4853702ca058c080817502ee371c5af804520f60a3430f87658b5e1d9209bc1d9054a0cec12b876b220238940818305026e0594439c4eb0a6e162221ec43d0e57042439545d78cbe3b2221ec7270fbe10f42e9c14f0292395424485d6887b0764152833b1c4a040c0b285370ba50dde1bb8873037210f2439c377087a04248a58593828213ec2c9481d8212452c8fa85939d62053c7c7443d88ce05241b08e4086ef0a9402a807d0e4e10f41bb81090376164c7d38ebb1f56053c23d8fa9233e1f8c85387b51a461ff611882ff0ecf13ec0a1459383b2015402d82d10ece0bfc0a7814309f63ef423d8fbe86ef10f406782a503b21f7c0df833b04ae1dac8ad91630b26053c0a48e5509ea0ddc89087fd0ba200d41ef837b1c9d1ff6152912100c617441f083dc8f2700a4086810f07be1bfe2ed85df0d21164e0ec82a50676095c3b692170dfe389221ec43d021204fc0a082ff05a23aec0a78252887b1c9c15281d900aa01f43ef833b00b61e4c21e810302920c140b285931d891e4e3ef87270f251f7e75d81491c951e4e15281d900aa0cec02d825708ee1db490b87df060a38940a785d71ca91d9e761847b1d8914fe0178793005e14fc00847619cae1bce241864b8cbe396a29fc2a503b20d9429f45818b621a4229fc3670de63dda21ece5308f6395a0adc011005e16040ad8d551b1a35343b38761054a065c0ec80550676016c29f82571a861dac8b1864b08791d7e2ba86e28c97076415281090c9611dc07e808101a606ec6d484830ebd192e06682b7027e36b417f864b04411d866c68da50ec21d9e1b08d98887b34d40bb843d15c51d860cb81d900aa016c23d8da90a7e350c399c10903761cae28281408dff0c143ef458180220a940ec802f238a16046a646fd82060c142c981648b030d943994011800e00bc73a8cc502b635bc028872b1d52037c0a781491e423cec7198109229647d47968f3d002211dc23d8f3909f60ff40a183d708d30c5c18f841b870e075e1c2869080233aa40cb805b0022075c19c8ed702ea46e42c0440590ee01141468872867301f415390c882b7464c017405b80fa0a9c19d815a800f00bc003805b067235ec06f8ead067b0d9c7a7433980b6001c01783391d5a03640828de68673016c00383391bce03747ad83ff203502ce231818f0151016e00380d5005e016c00580e301ae02cc74b8dd302ab01140e388728167001c02d80d701be02cc0aa802f067a375c20283651bf910160ec833b04ae1dac8809163080a371c3a182ff046208d4602433d800e016c06f8155005e106c19e836508cf0d84758441b846a08f4763887705163c1219ec00700b6037c0aa80b3005e0cf475d833b11e50cf60ec887704ce09443b5916304620bfc3a18367067a3dda209c48707b1016e003802f00b6353406a81051ba6037437e8e9680b7001c017805b0826464c69a80d906ca3552209c10510f107e61fe83dc838f0a344a640b1816203640738e068163375c06e8ec280b7001c017815d00b6464c69a80d91aa9016e0ae805b000e02c4059802f020a35546cc833b0826071a0aec02f06ce47146c6405b82aa001c06a802f0ece207402d91931a69016e0178155000e1d9c02d80d50dfe0a3402291931aaa039c4398da4800f00bc003815d06c23d3a0aec0071e9e001c0aa815d005e07e411e8f6083f339f47aa81a105562da471d81f91bce106c17f846688371d0c1ac8eac83f33d5473e81a103f2106a233c75703aa440c83f821888370d9c75687fd00661d5a0fcc0ef02ea46e477081d50066440c3888759008a029c13381f886af0bac17e41dd880201ba0aec007005e464c6bd400782aa00bc233800702ba0d84743415d83ba05740cb8195056a0d5c1b28dd70062017c38790e1181a08c21abc15d06ca03bc04081a3032e0ad43ae8ec50926057a0aec15d03bb08f41b08f9282bb05741b281dc86a711ec3f141dd86c2301c38a87531bee1634758415d86ca0a940ae870f03b2457c12882670e2a1d4c1b08eb101de01148ec80a682bf06e4069415d81de002c88183611de646e414580470835001e2338155054a076401780071d1e05740ee815f0e1e457c1ab825682bf374c018815f00bd07762338007005e05540ae815f1ba60a940ec846904a209cc0ee415d9d1e05740af819b1cc60d4c3879103114a39b21a9c2a503b243848af823106a6095a0aec7931cc6057c0ae41dd9cda0bec743415d9d0e057484791030ec1057607782a503b205d48dc8e6d02ba440c1338711014e1d640248e931d3a00cc2dc81fc82bf08f474e400788ce0554017800701de03e40af8dfd03ba3aea445c23d1f59220e01883e7088a207e0308647a3a602520eecf77054a05dc21e81dc82bf1c9c15281d90676095c3b684690ea608d42c08647038a3a92003c46702aa001c11e815f03423eb237ac3f100c20a3e38c87bd0945057e2338155000e08f47d6802f02aa119c0038235047a057c15281d90676095c3b68753051e1604782864785f6071475845818b020bec40f8df68b03376c0bb8ea4851f) (q (ReplayFast.packedGroup 6 0x21044238411082a023404781990206084c3d64c798f1e22dc0648023045202141b086e30c6e05fc6288c7798ee31944214c5183ee219a0bfc0c9004608a40bf8894916f23cc125853e9113032c0638087010631442c885588a7f14fc6318c6c8f1f222412582670102006401180830dc618e43178637116e213c437820f0f1e237a444c0c9004608a40438081010a020c6e68e171ce239f417d8e6704ee39dc1b081fb0dc639ec31c8e7f060a11044444c6b8b3216f2633c35f06dd319604080851bb205dc75148cb8192031c043835f00251e3e04881f71b9105fe17d80bf21ae31b46318639010e02140bf83610c6e18bc45988c918d6237a0bfc63906de0d3c3178081010605fc125884f10de22dc29f809118ca372c11a8d2c82ff0b9c1a4833f0f1e1d2431b884d11920d2404280830aca05640bf8c6718c914fe465884e813702fc00c806b0192008c11480cb018e021c041853f116215dc04d82fb06ce0d8c00986e30c7a224443388d103ee31e263dc80510261b9229fcc7b0c5a0d243498123117620f4448851d0a7e201263dc567024622ea62ac087010a189c3158c5498f302146328c7706763b546af82391dd131de76f8e29060a3b3a63ac4170a8931ce25c84d498c7021c041856d18c531c6355904698df12dc28884d498db008400c812698d7092c20b8f551c760c147884c698b32092c20b860c98cf09dc73b4c65810202140418dc91cce09b47344c63897e156a630c6e10325317e73283051c293176018805e98b718ec14a478d8ff21e3262cc209052d315e187881b0d7d20be41786ee987f0d2461f4c55916e0a4445948cb82b2232a629c6a1061e412c40dc70b103531460438083189f13142ad4c4d806201848e9826e8e131c2426a4c4b8042031c09f46f38de620123fec7fd09a510f6349843c988f0ae40f3822a988b0fb412185b9146d137662181df235a1ad410786370b3e171c1b282eb0dc61a4419484dd031a4012621c2b320cd28ce5288a3d072628ca61fc627049620843c3833e987b07b40f786909877040c60a4c398ade2da261bc2451e5130d6190813e986706d40b54c3181f230be0d780d2985b03e4615c1b101a530a67c383e71f29309e24a83dc984b0ac414181e104b919ce35985a90bcd16fe7ef86be862716642df430b861619cc1894c238062110404a4c218a82107260fd0eb0e42025260ed209093d306e04282bb01a53066319861a982f0afc114446588ca18ec0554c1580a6342a609c04f005930462d48c0d8d6a1a42478c48d11e10a361468c0981de02aa603c36d031a1b8a602c3551f9a3f4c3784bd3856a0d7a5bbc5970b792da6262855695db042c0b54ae385be0dc2526c67d0dc5253625f9056924f12fc27448f38c5e1b8a478c38307b1229631d86e291171ff426c43c58c6e19aa1ddc3bb003e0f1243cc04908b620761be83bc8ffb1f1441343778c460dda3efc7bf0fce16ec33a84d28edb18dc371476b841217223b0c80b0ff218323aec3b70b991d5e2bd85568e73168430c47278ade10ac2aa46fd876240c237bc5a500591bce3e084d48dcb1a6c825464b873a1e843db45d78b4a168c01645d38fe620822c9c4bf0aa90b8616c82e08a7f204c7e644698abe1b8a233c2df0cd510f68d486bc8813078412f437780fe01f418f433d9026412a18fc5990c190c5e1738355068d0b4604080ed01a5026e2bb809b01a602040c942578ade156a129c37b07f20f5a118c0490151075e118819f03ad08c61188e1b034e3a42118c1a5034206a470f41d78346068472641c7806a038412283ed00c5070e2d3861882cb036c2218039012d058e01e80a882bb06cc088816a82ab19042394105822e05aa058c1b3027d016e08581ab030605aa017c37b0a0a1b92005c0dd0072111404b4007805e001c0058f11232635ec19e8ead029e05247a78f5d1c76016c084914b1eaa0aac06f8e7d032e01ec02a8cd70162379c0188105021247d47af847b0e7102c6084914b1eaa0aac73e819700f6015466b80b1020b05947ad40b1808a03bc08491f51ebe037c23d87310fc61ef438786f700c6127401984391dc20a2c055405b846a1d5a008c65d0dc5002e017801101aa016c06f80e301ae02c47618dd700160552058c0b106ce002c2028df681630d9c7c6405b82ba0044017805b01aa464c6aa80d91a6a01140e3857d23261da4371405b82ba004401780b100b604140738da482b71024039405b9aaa041405840118022001c0ad800b0a7e016c731814f02923a1c74c8e1d0212058c74b816589f60ff40a184690e79058e74381491c3a452c747819b029e3a6408491f51d360a940ec805500fa11ec8cf87e3214e47ec3da82571a460d54118405b8a7e056c0088007005e0ddc02d816302ca04248a581b90b25059615281d900fa1d740b281491cae396411e86f30e06175432541658eba0a940ec807d1d8a3b1c11e865f1d92120c2ea870282c720740de85d308cd04de0de859080b700bc003801102b614fc1bb800b054a015403e8727026e058c06781bf021205940a7805b1f523ddc7d581c3233e429c44587fc8387120c7d784fb07fa050c1ee873d063e0c5c2ed81d680b70ddc0b181bf021205940a7872703b2015402d82d105fe050c27d865f0385058e0b18109027e050417f8165029e0b4412941658e4e) (ReplayFast.packedGroup 6 0x35ee352857f226535e63eb83449aef009c014826501a210da69bc0cd019e34da6b7c4c700590c7e311831e9acf1a8435f4d6187160df42e34d5f83de07842e44d3784ca00ac21b48359a6e20d26aac3ad18bd35461c685c69a2b06cc088816c8fef1a6c68a87f6899f133c3484d4d89921a426a1c57f17b130a66148d909a831244333470d8e1a412a69fc3af08e934de40991a09a5f06ac0694d2d85be199a695c7fb10224682694c5991a4f1a6c7f04d2590221af23b0c6950ec1340e0f382b904c91d8631185990ec1113e2b5844e980b1a9c602433983420ce2670c0e31a0531fe2f48c7e991301e464444a181be12823c9c4950f25108e07084228627188c18944f18d3e13c201bc03719c131b63118c6c88cb03c4232440781ba101a618c2b51861348e0d88590912f18e444b488381ba220a406c0e710192026018880899e311e46784d21836e3392662c5771989347e0d68140992f044464b40b1822202c2059c0ed016509be06b826e9a3b03bc8564d1b80f61b3c368807f21253466368817100521b3c0b780cf086e06d400947398c621ce241bc62d106d15f6022857c8f2f0ae43cb4d17892613d41294d1590261afa689c52309d134462f681f70c562dda686c2b3045d342e0ef822c9a13168431885c89a0f1a3c1954d0581e202b24e1c497037a163a110c1d9044123ae2b088ea91df3e4c7d086051ea50c4e1cb831289e3143c25b84f091d715a42b389c291d323ac474851911dd0e561cb83951461340e1f884a284330754155821882c703ac0b14d0192fe26241cb898099ff07841074cfd897e155a67cc1b715d933d62d5802c99e70dec39e4cf186ea10ec20e47a983ce1ea2024c049014d33be2888517178d33b631485ba98ff1a742cb8c7f0d7d33ae3148fe0830b06140544ce98ac212e42694ce782ae1b8a672c55302d930560cc80e51829338e35b832e99c309dc04b4cdd8c6e317a66dc18d03a13366152912099af1c348d0470384661c0a66ac14b0332072a669cda5088634da668c56118e5333e8479102999b166431185bc9997167c2e44ca1994235d2664c69b0dd9331e2158618998b190405284749877067c61d4cc38ada1b8a660c6390c5e10c265fc6370b8d32e601a8061196f0e743d08710912b18ac44a4cb58d6241aa658c6af194d32be25b84d2995b08cc11a8d84859f48041674cab8f420e6a654cd9102963502653c3370d8d32960a48eb4994718e42594ca18466361a64fcebd07da3b2a64dc5710dc5326611c82351dcd1c0e14f870283e31a2c34781f0992f06cc8684b37966e1ee2037c03d00dd32563d187aa992740641ec4c91892a0f62647c0c501861962646c37d085d322615180db2229321e0f58228990b0e2c3484c838aa63ffa110c2a5044132060c38aec80df03ac037479b84a21dc43cd864c8c271a442488613071610c23eac7f90fa931fe40887e70b7531f625e8c798d6e1a424cfc99f081531de01f807098df14a482b4c6d872a31a62cc85ba889f0d342274c678dc231960c980450155317e2cf85c6903b17242e3804f1039113e316809110161ec42274c598c82029414a4c55874a0ed401642cb80360b2a628c049015d312e32285d891bb3c3c79086051e55232e0bf827584ea227a461c087010a19fc04548b78ad231ba2c5c5c90d1a0bf213ac2750b16236a44ac1f70b8122463108fe910b121fe3128c688b1702342c586c70d5e230a1acc19706b121b635686c68b1713ac448808d01960324063886d0b160d7c43f83551ef921fe2bf88c490db13ac04686c70196031c04380830d0216442ae467b83a20db213ac8911896023443d867b10da318c42588c50d26032404080850046020c2b2815905ce0d2473c8dcf1c3209d436d879106820c141148e7290db21ec046867b18d921ae1aa8c3e8cf7048c45d889105ce1a843498087010a20f428e886b0dc2157c2bb85711162231425c867b11aa092c20b8f4e8cf7021c04282910c3e23442ca83970cf61f14269486b917620f444886a111121b0446248598c5a3152421c7fb10221b0a046c08d02fe21ea420c6db0f22282a41bc087010a18a4312887d052221fa414c081010a18fc62c47ad90ea05fe040808505be316a04dc6e105290236046889e811f143c208408d866e236c6258081010a020c04d808d011e05fc4208c6d18c615cc430885f02b202446e6417f85f605fc06480230452021476787ad1dba08ec77247ad8106021473380c9004608a41b0836718ed05fe0648023045202143d6882902fe359c1218f1282ff0204042823502fe34fc697836106ce35e46a8830502ee210a414c0bf10511eb604280831ce208dc74044158d260d547eb408f811a1b84625833711b6008c133808701020064042824b011e0d8446a82910c3a083c3278415067614fc3c7c78f10d617a4436478f8be217dc46e453f9bfe09cc77c441584ce008c00c820f019208a40408083082a216444a85f703ee39ba20ac41504e6317c73544159b76372c1828dd0811f312c19b88db01360324063808f18cd104619e8804811b312c19b88db011a026c047417f846a08cc6bb408f818e02fc0e8408d98960cdc46d809b11960bec63c878f11e622dc06480230452021c0408077010a1b8c31c86370a7e05fc6288edd18ca3b846ec8ecf1d4638a414f8843106e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x408410a876f0e6e1be4481826d0e6a409e0f08262a0431b4436783652056004a80cc19322ee48da80bc2fb06e11bb62bb90070c6e083408d86ed041a303a376c5c70b461bb2808c1b520bd401e037863710f2401c37186cf0d0a173480881cf0a6a01cc3b786f90e46240c13b82730e6e1cd4809c2db04c140460c980831fe2042c8bb804d0026402e1be802ca00f15dc31b85c90b9e168c801c04d077940065278217178521e616f829880df048c037887903160824023863720021b8c17d81daa00302042bb80ab0186030406280ef1de645d41b74879832221e27fec2df05260dbc7f9c2bb04c921e631b8ccb00de1b8c34281db0b9a21e4009914b232e41727f8c02b004e1b4482f90bd019e3f9e68780129fcb0e242174fe386560c9c0dc81409d3b3ef47c38e9c9ed336447b482391e493f7e15f822a9cb7396c2ad4fd9858619627ebc49307b13f56647866890871a4c42148238c6e208a7e1c5a10c6e1ce430f81e11ee53efe17587629f7b0bac63c4faf8692282a7d6c42708d51d8e3b183249f5718dc10485ce9e03104c6488668999315c426681691992383673f855a999315c46648557086205a480c4bbf9e0238345df4fa982ce155a7d3cd4108653e8e08d8fec9f2b24441eb4f918d6a3d7c3484f8f8c6e08246654d8186f63d8264ccd811aba32647694115865604543484f878d6e35327b9c61f0ca609727b7c5c90b4616947b3c11b00593d8617682ef00593d7e1788f5e9e9f033c1ec4903920639926c0cf4f1b013d7e179802c9ebb19643344f5b858208aa733ce6716dd3a9634d8ea49eab19c42694e659cca2f1a7a7c23f046635aa6afcd5f04c93d1e6ca8f6d04723ca279fc6b709920bcc34848358af620d2671c9c30b1e16240dd8ce29e7b082414c4f3b976215fc5dd4f3992923c4e2bf89429b033c5464c8d80821b043408786909af71a6c789493f927e3c5411e8d8082ab15dc0aa4cc98ae215523b5c5a10c6a1daa5dbd0450dc615c42174ac594de085c5fe4abb8ac635ea4a3c4cd0aad24fe11d82451ad520d641a8cc8920f24fc287851d128d240e48385190a3a240a483caa30a3e241a484cabb0a1e14744844abb9576145c483493f976e145c49f49118d66179a3e5cac51596144448846ab8d5612ec20b85630afe3c5c3e585449e1b1a042744f039dc63c0c3028f0c9e630dec1ed4f178afe3c5a796c6b50bcd3c5e25d903a9c07380c77e451b8a362082789c6a50d4e2c52788c33706d93c1665987b69e0312e425d8bb89df7254428b8bd68fab1f547ec4ef79612158458b4ef3a07a0dc2775c56317493ba6359869119eb16a467a42dd8c720eac16e4ee19c8200b276fc51712713b7628e88fa9daf1a843f64ed5809e0efc764c02b041d37fe31181f71d911fb62cc86230fd91c3634d870c9b5336a42de4c6b8c4631aa3f6c5f71bfd0c4e1cb87ed06253b3e8df849c8e371e7438d47098e121b0a765c5e90bee29aa764c5f718d53b1e3158623158531ae35e8fdf18d53b1628e850f12853b0e3df84d484d709ac3ee85849d7b07dc5274ebb9486158c52f4017802e12043d5841c9d6316643054eaf842e17626e5c7d50c112ace5598dca9d5b106c1ef450d8a1a2dcc288892a9d5303142c84ea59faa412a751c0cf09653a762638fec9d3704540a14e37842e38da74cc48f08651fde26386908a7314e43fb451b8f9e151a286c50d0a36250a74bc6c70d9a1abc2964e93871a33a2748cc550b8d3a3e1da85ca9d071a042ad4c8b8ff6322a73fc48f086139f640786be9cf7078472a4e778b3e172a047c69f011d39d631b8cca9ce318dc2e74e6d9bda39b2737ce6f0c5a18945614e6f971a189c5554e6d970e158c5dd4c0d8b3e3032735ce6b0c4a189c5584e6b974a18b456c4e659cca255a734c5191ccf14744954e658a362dfa731c56117d5396e24785909cb3398c72d8e589cc72ec45e3851316dd396e287851916e539665bf850d17b9104634984109caf395c28b851f16e5395e495851312853956158825e9ca70df421846ed8b4a167c64945398bde4684695880f1fa214e43764e4f8bce355624a83d68fa718f46aa438b8716171a3e5c7cb0fa53936321866493e727cc315898c9c970acc3324e418d6a16ac3484e3f808a03bc0534e3b8afe2f72719c57f17ad37467ef86bc8fef17bc3fb8dd098f71a4c63d4e2d8d661a42712c6230c4e262270fc9f10ad62e9a70ec56b12e138665d0856b13d5385e31b86629a5b18ec6964c69977615944e845bf8c4616fc6344e158c561fea706c4b717a938262b48e089c1715845f44e098ac22782376c6450d461bb2703c4b90ff938061cb87de9bff07dc7f04dfd895633126f6c5610ace2e5a6f1c0910301369624886628fdb36943f64ddb8b2e1a748be46f78b9e17241dc86f69bb347e433547fd8d2e1ff2636c5f518d9375e25586629b0f1a746c34c85871232126e9c50f17ad2ace3118ab29ba3167432286089b97372c3158629156d372e56f862d17552ace3138625156537267ee827e8f67024441387b30899371e6e389d10ad62e1a6e3c5670ad227125c7c047015127664ec856b171d36ee3128623175936b607880a89b533f7c3614da58f8a13626a0c4851a81366624284309b0f17a435f4d858706123421847e98fd216f2538c5fb0bde29c26c1c57f0a89) (ReplayFast.packedGroup 6 0x7cc13886e710e9174e44f882910f6008400c8cdb0102008c0128f490aee44bc46288b104960d24010801919b6020401180251e9215dc414883711aa324c34985d319b6021c04284170102008400c8023004a3d242bb8829106e020c630860d0b2a1d142e4402199b644bc66d88d50042212c42c817f10ae1eb44248845109a211c427824b0692105c3b047ad8f5a324c349883710161fe442b885f10b6232445188a711bd216e64985f710c221bc43f885a90af324c43e85f710ad229e125886690b30214758885890970a440108829118a212c43d88a7113e092c3c748a79162219e0438081010a020c0488de71b9a105c0ac88a6804318e404380810042006443384710ae6049a3d6c34d06961eb2433c4ab192622b42fd886691ab020401280190046157c89788d51e92212a46ac56511891e3e649808511aa0a44758878ea26315cc1db847291670ec4689485f992622cc2fb885e8dcf020404286e690b31e3c649483790b220dc5584cdb91960ebc011817f0032083c66d817f017e021c040801900d618dc371801306ca1bb266dc0c7017e336a649cc9311b544be6318081004a008400c8023024e15c47a44dcb882e18946e585449baf18e46eb4c93819600940108019004644b4649852707bd44b619b886c9da319047f44245847a09141218ed09153092c4544c5b8102021462d512b810e02140455129898a157237bc63d0ded449e34182fca24b18f42e351238c4a15ac3fd51218bea31b288ecb510aca26b288dc6d116ad3bae2b589ac97d33bac5f44291810a021c1485119852e03bc054511793de15945f44461a1b60dc210ec1d5046a0872118c461046141e60719078965f0d5459751118a3a254a887c78110414436258866aa0ef195c83b51098cae1992883c6b5065d44163538355069620ba757c6a91d5d0b061608d0d0cc907a615f906f045207a417e510383ee333287fc2bf190d4226193832b0372045463e8140981700746055075808a02ba836d1ad234a3f9617682fc9f0f3e1c0164f1b892e41d240dc3550d4217c469e881b23413b6e24b848f038535962628fe49a7b085c8444ca19a7a32846b24d3d9a7a08e411a8eee9a7b3b6c11f8f1a859f067c0cb8d3c80bf017c11f82ce99871b446614c9586ea107c64a839c807b00f48364dd19fce0df40094c6d98da14646e850fd86aa0b9c19f4c75897631d2758c5a71d6143ee31e85ce928f042c4a34d13897a344a5f0c64f03852f3e04282bd20ed257e5f0895f0a222f3a740c07d00f63a0265bc03506ea110c65b90f981ae018a87bc2bd04c93db624383dc9dcf3b9c77a8f6d04663ca2773cee7048208dc78a4ee79dce08ec769405f8066017a87ac03300c132a6654814f0292390a18ec22f04560c740f550f38062024a878c103026543b661e825ca1d3123c2a98c8ca1cf123c64650e584da0a7416650e3987a1e6270dc19b1c35017e11f805e986705d46194cf387ee33ca86fc03100c1394e2428e5286830b9c1a050dd836e05aa869c1bb0289434603e807b1b99433649b8b9502562c120adc0f702b5432631f85c6a18f039c0e242b9933625c410b89ec83cf079c15c8228a033044480c448d891a0e0c1ef50c580960932860c37d1cfd423e318908ea17f18ec14942578856095a85ec10902850b06160822ea16f06e40a250b581c20b3c03150b388f2127a384c4b70a1e1c22857c48f085d42b634786830a1142a6485851d15791f2e48487ca8fb716140b090d90fb5429e5ad83551639428e2b98474a13f169c2f350998c8634b2824c2bb06bd33161a587fa98b31a4c1a5856b1a550ebe198835685c312ac31c82e118b2331405283af053207840164def8da241223ebc04f1bdd151e3eb8546a0fb143c83e86e4a12b300c3148baea12703a424f400f80a2003a40fc3eb0886207a0f7c26104ba07bc30c5091833a1282847c5a10c3533f62b68cfc9ef73c941828f7a994b39146528d92a1171854218508985ce0c322c1c0df0b05420e1d88cbea10318ec16f8664a0fb20443df8caea01718dc1d88c5e8433178c7ad405983aa016410c4eb18c5e402a0aac0a502a938263118eb085bb15cc16e4c699c1231a23aec63d0eb900de06d803682d315c40b442038c7e080a493c56d124d333e0848d1e88df037c667446d88de1b84236507987ce00d40304c3b80f630ea70ac6951c2940be026902f024d41de07d9178a0eb0adc6164dd99bb2198a239c081010e11ca7c3cf5f1f0d41b607580aaa0d7168c1d485c69c0f1584703506596de159c5b542038b4a080c2e4505f9a06179c82ec64f0cae099282dce3b17d51fde35b87f69e8b3c2c6da82351e89411e6478666a0770a5c14c82d904c92f8e61f8be29e93064c08d8f48a0730f4c1de4c1185d63042376c7370dda1be25a0c62d0c4e2d02805c64f0c3535363598d4c9e93020c0164ee3978e159c5d34def810e402a6f4c6d1207137766ee8f491bde09cc7764ddd9bba09a413b8de89bbb37741368ee2a0733d7c63c4c4f989e156481bc4890b2140d6488877a82d305a44a34c79898a31e2816c2b1056e186a814cc250c354086158825c9d470304751501983660502803cb7b0be228d2481c04f0b8d214e31b85c880df048c03746eda156214c1368734880f00e4203406f80de18dc80386ed0dc6082436790190a6a)) (q (ReplayFast.packedGroup 6 0x5a435a86811096051c097850f0d5a14bc491812b1cbd04b604785710d02155c0a88555025e143c372880f0f02005c09682ad0cfe3a9432182e1071e084460c830a871f40d41e483cd0fa62cec21885670c62354483e42e18a1e3a9432186e510221e2425b86930d320b9c3ef8807068e091c301908f12a90ab65ad87df12a1023e097812d0d661ad40478bc117ca374c2bf81f5a14e1c32047cf8f025e005c0fa808f159a15fc6028a96811f1acc00b81f5073204bc356808f1cca37b2047c6e50d2619fc83e838d0b8e18840478349071e2d420fac12f002e1acc2878398825f1acc5a6812d0d662f5c00b86ad0d320d5409788111066412c3778e590c86337431b83f70cc504be359801706aa04b45eb8bb10f123b1475286431f1e2b1c1a490fd048e092c8478bda825b1acc34c812d10221afc2fb8a5b0d32412c2878a4e825b005c0ba86930d661a643c487bf03ea2c8417082e706aa109428784b70dca314c3868ea5100e203c097812d0afe16642cd8781061a0ab420c86d904e1106687e8a0b04a210640b04425802e0b8435981f516421acc563801706aa3b14752864321010b86359801703ea2c843df8c6d169a055454b84b70ae222243598ec50dca203c3e480170d321a0459d89231cc604ac5af84ef224215ec08d8b330aaa212c212842705c131b63598b4d0d663b14372801718da31ce2bf8b5098db12dc40787c90d3213bc60cc12b12452c865d8888d968a24e43efc35505ce0c7e095851718a507d63c480170d6607d418f8b870732398c5e28757968a134e12582e706aa0d2419f439997622eec76f86990dca203c3e48f1712710c7e0fa8789002e1a0418f850f09a638542af839916761d5c6f64399863e07d42698e150abe143c3c480170d3219fc34087df1cc60e643abcfaf06aa05443ab870c8fbf15845a890fd06aa091c1258ea51c16190c60c44d38a1e1b9400b8349071e2cec34c8b511cc60e665138dff16bd0e3e40787c90d323c5c491431f83ea005c3598b91063e0d245a6431f8f121acc70a856117a2398c5ed8b4d049643f2174c5f714b507d63df86b303ea17dc52d8155149d07d631586b303ea2ec42b383971d8a1f7a0fad1a1101e18ac3df80170d32055449c8ebd1fc219dc3c0869902560c3c1aa8b44802f1acc35a8b0f1cce468440887bf09a62c740918b09002e05562878e52802f1ad457f84d3163a399c0aa91a110221acc58786930d322c2428784b703ea398c59080170b7d07d6584850f0f7e2c5c77b8c72802f0e3c1cc8a850fea1f9c446888f164216646668ec315ce201c0fa856104960ba418f80171c11055635a84d3163a399c8d088110fa21efc3598b0f0d32048c584850f1ca62bfc0aa8b2118da16fc57a838d1bf9055635a8b090c6a38b40aa8e93162d055631a86b50d662c3c58484b71c5a360c0aa44d38d5a01bc73391a110221efc35a86b3161e19fc3e98aff09a6048c5844e678d6a1ab433f8e671cd22c74841806e9cd31ad47344e678d6a1acc587867f1612143c37288110f7e134c57f8e671d672c74734c5f7142d360e58b8ef7081a360a733c6ad1ccb1f4c03744d3896e143c349856709a60e341cb8b1d0b8e188431f808f150a0d245734e638c6638b6359868104ae1c9c0b38e2c9ca712dc1cb856709a538b676d85909c57418c86d866a86f310ac1bc4e219cc62f1a6f3c68d0cfe0c9a0d4c47b03521f8a617c2c3185d1d1e077804701563fa48dc41dd807e077220ec47b01ba11042a081610e8e43ac18c8721083a002404a4dcd9b9a3d2c1398eee9b9b09dc1368ee486a7039c1a948a383be228a6e1c03507ce1e6a6b4c5050b2115362a6816c9abb3ac44784847806a0f9c4234d5b87e2356a458c0d3004a0f6210ec21d006622c20f5c1eb0455356e14780629ab316842e64d538c6a0a622f2c437086215bc2ab45dd8bba17943484d23a41203a266dc19d23cd0abe23e82af2229328606f8c95829e0182649c71918cf1ef44064c61a14a019a626c5a70c2a179a5c5c3f301c611ec0074b3781c6003a46fc49507bd235607c830091a311e41ba841e918b007c6aa48b1a0fe018a456c5a71f21229e0cd82a10fc5228e3ad8c12913706ec0a0479b81c6018a074c0e909450aa6154879a91230fec03a445188a2394a43ec4931a4521ee31c8c6690eb3994437ce671cd2147c49c48618096049a42fc51d1781216e27c84f30d2121667598d53029a388222bc4570dc5215e42b827304d2370a42bcdbd04da38aa427d0a915b5213609e86b70a11212e2b88fa8908f038c59b87fc908b10ec64a4219892a08642f1802b07bd20e602783c2906f035c62647fd887642ca37ac0e30de91fe6327909e8f5b1eb477a8f29046a36523d6c7ad047a08dc6ae47ad9da6090c6b5478f927e3d1a122c62d0ff507be0f7861c8483328412082450f1e328412082451ab509066508241048608dc6b4478f847635623b0c62f205a194c33247458c522a82373c81d0775183622b854b21cd174e2b4856b17150c4e25e8e2c84e312dc28784d4804318f489840198f1e008400c8cdb0102008c0128f490aee1b7c091912f11aa324c2e98271062622441a4869310161fe445888c510fe2342189c5d302fe215a138c019004a0f0c0438085113620e444e88991146147425c83970c520c4c20b8f570ffa) (q (ReplayFast.packedGroup 6 0x2aa45508155154944562b489bc954f3b94553511188f61272692ce011a4913c62b084f08b6f0de42db8ce88fff0b9c35087fe947317dc2f48a38a21b0d2484950f98eca1a427b3c1211ecd3cb61128f2c9a6704240a04395872a34ca379c4b70de543ce104863f0b1543c66128664a1d72f4c1b650a59e3a362411e8f7e9ef706345714c01866e1b325c2c0a50c820a625c1d0a51cd129de7bd8e42847f08fc6b9498f897e04622f9c3490696263a2f5c5eb0be630042fc8b848be717cc2f68b828bd728ec53a85eb14ed43961a4834b12f929ee30c861f057a43b24c8ca7b069a264237ec67f0d0214a437e50df90362a1286ac5a503be1722868c44104dd42fe4f0857f13b934be0418d2e877b0f041de863d19953f6e0418fdb182205ba5e6c6950d2e2f32859c479088212748df8096a1631aec20c4f878fee3e1a20cc425083142a62ae85789cc305d46904c118da21a44266c4cd099600b21c4c3891821388e020806b0186419c2f1804100d603dc86d86689c37143c52d4d4984ca0a52128c1d9054a094269dc3f911e10b3e1678d49033234ea630c14d18c204ca709ce13033e06640d28e609c27384c0cb81a11c45384e70d8e12a1271a4c8d5508b8922422a488d00f1221180603d86009f7713b47344fb1836a04127accfbb1eb218147d8508d9fae403a83fc4c50a1127664ec85690ace2732680c5691a0141461a68a90a05b06e4749c1ad06d90e861d08e929ffb395c5bf420b8c7e082c1018c549fbb1a0c34685e6809311c4024846a95732ae45d6862d15c12ae6315862915713eb631586291561182625d81590c113cde79b88109f5326f42b28b749ee71a742f886be9eaf1244217420b8416171a7a5c2471d61082e2eb820b0b9d3a461018e908a8f151c1a04f4980f6150423f826a98bb035c62e4f478902452279bc7bf19a13c5e34681ea85e71a341798e9099b314745c34a2d9782188c5e242ab9452188c51642a785560a9c787433f86820cfc73490b119b13c166ce855a9def0d5482740d9832e0362700c6291c0138a607d8e2898971a8c6254d6f806a35ba06dc0db21c931d62b18c749ddf11f48494cc9804e332261bc239186d00ce1f980329dcb19046f746eda1aa1bb2770c0d721bd3b7e16f90be9db700c487c48798c7621e22c9c56d0b2530ae0c58c2a989b060c6264ec58d9e446a5f0c62f17c13b0e03c90d09d7b06cc846423181e208c229cc6930a713abe31d8ffc822b0bcc08a4e9d8c5e3dca660c63b20752ede6608bb699c7125c6714cc980363322352c6a51e2d3a4e2b78fac9c830bc47204a718bea29c2747c3f70435061607681848b1b012c82840d981b21632734c19f21e11d1e14587469ccf11fc21d8cf11e0a2052732c26d21e5090e0f08798806700cc121879a8a9b06d460d4189836e042c0c4854c9cc70af430a84089a0f1a0468345258d5e1494362475f8c761d7a637cc6f0d02415269ec6a91a79397e22e86e29c930b8c31b910c9c7315d46894e358ef2102a638c2e718e11bce34b86f28a3715940ac851a9c03159c700459b8d2e166a695c6931a5538b62cb8eae9c53122c6174e09869a20126f8ceb91c9205246cb4c4b8b3a312a140c34d012215ac7ee82809b8316840378857875a32fa286c50d16de24e428a8bb08113022442b8dc08623085c095831083d70ca419582bf03d537b67538e31029235aa364c33705fa1a0c3644609882e1f543044d59897a13a402683bf86f60efa63cc2eb1d39201e3188d5886f30b9c403425786f21a2c12b465da07a0dba18ac23504863cda07fc2c3037a0d7c24b8137037a37c40c9810b202237b48bb8083092e0b0c779870d0dc60c5432c8c7919ea00fc32d865d01fd37fe17d832a9bfb06640e24df18ae2270a6f6c1bd05a6020c0c98571223d37ae34682f305e2377e62a8cbe9b9b0eb487d4dc9869a0d2c54f488b8d2e222a6cec16b02e206dc2aa43959b3e11046ce4391872a0e4452240898112215c71482771c7136b620d83d6946700740138126872328cc1ca8391146d0e561ca8a329b0711d42b7843708d935be1f58d51a12245746504cef829e2522610c47f18411e360878d6e8c17182c3c6833e99db30447704cc78c76330a654c5d7219131b60228dac989b042c0d5816c985703b460fc045015130667b08fe70d212b3e3168629159d2d463198cc6964300e406c8177183e058243dc63b10f526ee013801b041d01c60208070911b0d2c2084889a056313475848598bae172a425c57320851ece3178fff17c11c3636788f288cf18ec23341798ca605e2375c39719d91a662cf8e8e8c07193c6eb45e180960eba26ec2eb075e0cc41b5836d064e012c26e459b8ad21bca278c5691375109667784250a3a2ec2277d1111785109e043848f185509a66e68df11bbe09a46f5442599de2f7220cc9571d8a24e21ccc6810d1e0ca21c7c0cd04550c2e16f836a85c306ac0e842ad89ea124c09b4169995221620a3c34d0c5a1eca097c34d0c5a02442b58dc8825b18fc2e6408f8c86423a00bc123002e04bc4468017025e1a6428784b70dca203c7e887c9011e413c27783551831023e097850f0dca203c3e486810d6a1acc00b808f0d5a15ec0b4884b028e04b41aa82ad0bc20b8418284f085c314bc491812b1c690ab62bd812d0dd6005c1aa86b3011e) (ReplayFast.packedGroup 6 0x251431b80190bc20cc41d78205137a0edc5538deb98aa175c2e34aa7803200a40848e4b154e0c921dbc3af003237ac31b86b7076e0f1c7f646518ca23232754c7bf0ff613647374e4b91be198a115c22b1eb6392a726c4ef0be23b746fa4de78b4a08ac6f34df5978617c452749458d760b1419780190c6e317c73a83a51fda0fec80583cf0a5e10642cf86b51289374e18383c49b0f1ad432b82270bcd347605391b91fa90ede1988109076d0cbe19785ef200d338e17d8e7099832e3c14a4c65823e3fb2629c34f06c239347524c519fda168c63c4c0d9b0636942364bd78b4a16d23bbd0630eee0f125dacae300322e0684084671c520c2a1dbc32b076e0ca24decfdf18860daa257c5a32119129e25784a701a517be2fd85ef14d50ede86a8fde865f1aec1628cdd1cea013c2cf86b50c6e006419783b720d6393c11289bd239a0f5a1dbc3b719ba39d40278c0e876f337473a804f0b3e1ad400c83b7074e14ac72c8e4f044a388c01689458ede0432451c46708ba1db2197ccdd1cea013c2cf863700320f54197903920d612f47c88dd106ba40f43cb866b01ee03c4376432f99ba39d41db853510ea0cbc038876e865f006466e8e75009e0e9c7af859f1bd21ad41ea8637181a3cfc7c388a31e5a338c28086570656441c19780d306c22e02263c4c717ad00f6628803d081524f64a28bb50a2e24f24a2c51d0a1e25124e4c56713912e06257866a96ff00ac00f820e96fb15ac5c442c5858a2dae7658b6b14d12dee7198be4891f33f42478b3496eb159c5e04b6f999e0c925b6ce1d148d2dae2f88bf494e33fdc6894167839a15c40b38c649473148c25e8ff91a2528de27785f10bd2217c47e4a21839a0db23ffca71147229c45c08a3689bb1ffc51042c5858a137435a84a70c7212bc3cb835d109a0bac19883af218a0c9a426c35d07330cc418542c5858a0d7426e8ea306620c2c1cc44dd8d6a0b141ae84dd027a0bac8e044dd909a119c16291a306ba1ad435d85331cae1dbc26e4b35897e15b43b1cf050216156a162cb6b058a31dc5b687630d6a2dac59a8b6d8032420483b833115c50b1625484b1058a18ec3cb4b6b88ce213463b8b6b0ec71ad400c82eb06620ebc2f089bb218a33d43b1832b0bce0d6c28086550dfe034c81e8d1d0dd92dae35a8467166b0bac19883af218a2cce699832a909b119c1cc477185c619aa1ccc6b506620ebc2f090c5041e0f3c3b8432f827a0d7431c86b5109a41fc85684c91fd60e6419781710bc606fc1b386648f2f006481e910901a50b1600c8aa70d6a1e5c1628b328f2f3ac432787f921021e5a162c019154e12a435a89b9207a41dc11382c50bce16ac1314b338952006432e4b318ace290a595c0c11d512bd6317864f0cc52a9e1ae835b13712a8636884bf0d212a3652d85f717ad27061e485b4937f0c1c37649bd89863e424dcc4a90962034a174c2e9149e17dc5e042e99ba6143c17449b7803a081c0228cc09347049426145a98032179c2d585a90b6b04942da497d836e156a49dc9650bee26ba474c5fb0bea29a23ffc5f514511e2e5bc85f714691e0e37086648ee3009c1788fe28ce7042c0b845b78c5a0a022dac11f0059166e25b859a898f145c287893a896b1a2c2f3442182120caa18cc4c71dd1095e085812684a3001c5bf41d9835e005e83881d0800f005c3498af5000e0764599834b16f2095c3688cc7068209446fa882084af2dd41a5869302b22104314862316d6465442542518c4237bc3a241d9802e26f2003caf5002e001c4748b6d16f239640ec8b6f05ce0d5428586a10d2609445ba82570f062044419830f061a361c82786ef025208445bd857b0c86403c1ea86731f29095e8978cc5154e18a45b5425186961a4c25c81591082282c3c588130ffe16d48d0400795ea1a8400b86e51022203c3c4878104ae12d41aa82e7180a0d2c752830d141643f40a8815916f2001c0ecd11516dd001e0ec82470422120c350888d225e18a4311825105521dc42e88319084223c400344b5802e2bd412b86e510221efc59a8b2d0ad213c425a8a8c89e30d3470a44b58ad2334426c8b31072e3b9459542578dca20444df89a306aa3a94321908113721e24872897d141643f41258e1502a2091c4e084f104ae26da1bcc4b90b6d005e091887515ea2ccc1aa8ea50c860b9c6298129180a15ec37288110a6a2de41bc86e10ae215dc5b9900f1ffe186400b43798a6a0d5475282e718a604a4602857b0dca2044550870d002f1a843498b7d0b3219141bc8b7b096a005c2844aa196e61b443df88a50dc618e4832912f15422a8a898c5770e1944be1a48e1496e72dd42bf8b72a2431b44822434186aa3f443c3904f0af60d040a88cfc908305642b28840a06b079c81a48e9937214744744b6d965a147448e44f189e22db44dc46a78d4e1fec8998783106615ec186830f0dde0844094864312212db62b4856516d935e63bd81c2882f092c20b47d582b212ec3ea4417882e12ec0ac8d790a912e062f88b809beb212c6fa47d58faa21fa88fc62b0821446e25e8ee89beb26f42b58b6a9a6b06b40a24cd3a236334c220843b1be9334e7c184451bed0e561ca8cd30876111469a511b9bf23e342218f849e9f3d3c85c4aa981de02b219ec69f0a1e0cf2552c34908211d163158744936f15a42b389b69543)))) (q (q (ReplayFast.packedGroup 6 0x254201ec049007a3932024c03d106618dc0248663092a3762024c0070952126402488330c6e00f424b893b0dc615e47248dc70d260064629865d19c60e34228840302ba37d483e8bd90be2113a0aec4c50b0e15740ae8ff88cbb074432e493b8c6e1a144298cbf074a38ac49d44979c9218dc00c858b041a0814197802900d6042c087893b0dc615e44f986631bb2125c248855c93e712a46cc855d1ff63bcc0de836c92771a14368876f197e10d42018dd2906700f45b542ab8052007c0934223836a2bb2024c03d000e18e425588970cc637641718643092201242af82231b9a0eb48dc846c84473a941558223141d0aae419835512760d3450e4223855631ea01ec0170246088c73a800719ba0e9400b87d3007a00647368cc91fd9088e1118a11000d195657f8567161112d65988a4e8447001c1e682c5000e005c32a803d12c600641af8e6d02ce157c06985910cae12d4111801907923d9a25acd850969195600c82c5002e0d7c01e855f000e1aec31c86e3079e14bc86b876e82ab0bf40908f60807b005c0038019007a337473a83a51f4500f60038a11007a258c50988330d42412c40887bf0caa0d2459d8b4d168a05545ad44b58aaa1a0425a4963879e001a3cbc79718a623a60e6836e906723a41a48a0086bf030c06080c5039e0d7c32e46558c72005c0038dd7112e19547f4883306c20f247f348338d120bf486d81da8e93266c2b58afe88eb37443b64017800e005c3a4900b08ea38642fb87879c3a290a3a4c0170d4f1a9c6e346f98ad2159c4e346a78c7237bc6344017802e001c8058e7519ba0ed431b83cf0992081431b80071c920cbc35d806b083214bc3b7879284fb09f45438623151109f6313862b164d02f6025802c8113288c17e4017802e02f400b808904fa1be449d86a10822142c349882105ce0d541a090530d4e42fa37cc017011209f405e86a108220a06476851d13a109f671289f2817b24ec4b083490bee2622044c2c512c617dc4ce4017947e005a01eca050bee2b5200bc017017a001c52a84751566283c35084110a1600f417d811f024a0bdc5598693104e1d243fd88330d421044410828101120dbc0e091c504fa0602044c007069e428484d86ef20a60224321857b09da19a43c18a3915190a063498281104109f63c386930df2024487e824b068221045ce4017817a0dac1b881af058a005a05ec00714aa11d450782e3015a09f4539836706c20b1c55980bd023e1a843498821082204948c982f705021a4c41087870df243f41aa8341108209cc6ea8cef1a611be600c8b3b01221be488d880b969a145c491427d858e07cc05ecab30d26208440580bd04fa0a0650e834110822b3213ec693050209f459d824b149217dc5d54a7380320bf44e0c2ed138129565098a3f869a0d2c50e4a239376218250ec9f90bee2a62509ca0f000e284c5598dd70c862844155cea5058a0d5415585f7214d284e50786a1000e1044508c3cf05d1283e1628eb294030b1450785f715d111d631c84ab112e375c12a857307560b7417186551a1e11d400f80a693ef1e0c1b5866b1c520dc24c9cec7157e189c5e5496d92da2bec2b5899692db15a42b3899492d725ac2b48e1a91d30b1454385f713ed17be16e894d205500f6682803c800f17bc003900690df1a7c3508b108f170d344ba45ef800e17ba3bbc56317cd14ae6608292886f03b414a4007800e14ac21b878a87530ea417685b4886f10dc7c788e88e6b03c45c7444f940225b42278a3e8bf715ac2b28afc886f10dc003852b8c6e41ac73a801918c914664f18563138d13762b28b98886f10dc2fa85fb15ee3f3481f84dc886f147c2fa8950867b18f46f74007800e39d466e8637058a1a4c28c8437067a2bc43bb8aa316e22cb481382e706aa092c61f873508d110de7c78006867b21bc16280070c6e39d41028a110a3233741c686bb00de10dc76e867d0dc6157c26486430a560cf220bc2e7082d14ae83e8b2f1d490cf657c8a7d0c4e0cf2264ccf30cc510de16280070c6e39d41028a1119ba1ddc027859f00321acc4c983d307aa3cf46088fed086e13243488729060e08ec39b4519800e3e3c28c85fb000e39d466e82c5204e1a4c3bb8a1314aa27fc511835504960b9c39a8c3f0abe1db228cc5fb0a32264c0038e7519ba013c35d8637058a1ddc1028a111dba14ac3b786e3181e11742ef86629423469488482289327001c66e86bb00de18dc4c982df2102119c32b82311abe0a524c9c0071cea07cc66e838d0d7601bc31b82c51326006400386b31cea3374027838d0d7601bc2cf82051e7a30446348a6d0d4228444b084110c4e28124b0c34b06922582508c9f912ca2894313834d1c0d264e3498a1d13ee283c4b186270692092c703812f142a37bc5084007858a1aec00385fb1eb629a226eca0714e6134c26e433d8d262bc453e8af3132615a419e8e089eb70b1435d85f5000d3cfe35d800695ef0b1450c85fb15ed3cf600c83d31ec1226e084889a9e0b2af42b08acc874f0e9c8924ee5821a049a76ec59f06f6393a748c5a3098240c251ecba30ace2f0a4b5ca3d0ad625aa70dc56712d137ae31f8f3c9bcf168c5eb4aa78c7e3a420dcc67f0d1a1a1434581eb0212050406681b91bcd26f670d8a4e928b334c51843b7803241ac2da432f803237aa162c2c5065e) (ReplayFast.packedGroup 6 0x8a26c5cedf21ee42026bfc46710f215f44524d6380e20ebc5198913182e39642988eaf04c6358c1288cad118a35f6496866b0c720eec6b9c3911abd23160388c17075e0b8c4624d6380e218dc73a8f310b9d231651982631cb214c41288cad125a23141dd837b0c72355426448c58ef6357c1c8863908da198c46280a69abf3ee47d983f31b4132b67a285f9007a2d9c6018ae112ba092c02e8d7c982f0cdc89386c6922746b460b836e847f08fc6568d6304723bb211fcf19047e3b62304c04d07830aac1e040b3809a0f02038c0710c1202cc1b3892d122524be1988250925b0aac39e42078eda200422e8ea28167182405982070c6e0224176820f003e24b2103c2070166198c4978d55184e0dec66e492f81120bb4462820e840f02cc2968c011cb21dbc10386370cb61984044836b0d1e1a0c17590ff1fba3db2103c609016614b46008e590ede1b8c40080cd035e3a8c1b5845d0cbe081c66e8f6c840f39643b7808905d6258c7b640b38c120b7c2338201040e2e0419b85311cb21dbc05988a4925b407c1eb40b38166327c132809a923b1a0c04449138cd20aac6aa48f591ea24b4497891d1036244a304c04b024e00a41ed82fb05f2012c0938ae3011214b4286876f0c6e33743c984c8802f2acc7ee8643002e29d452e897714f228bc5258a670b3218226adcec11d2a38141ac8da2970305fc5c04d318ef635542ef83070835343e6878d729a3b012c0f186910b1a168c1074d0f9e6a0f9c7a04d0588a63662677c32f0879338e76483c099934694837836a99833ee46da83e71eda3f12302c6051f9132a61f3873d1f892236446834d1201327e06180cd03a10a0e1418e7a98cb0bac599c6b5064e0d7417586b51665314e6be8db70c0a369a0e5c0df039530fe6d58d7f0c0a36e2046c331011911be1f38c9f00ba383c7838f431d3e05dc2374bb5976a30fc1f983e51b1530fe6ca83e71f15303e5ef857f17e114564ab851517b930264ab8be782562c8a5ebc0d122892f3617e8bcb809640125dbc3b105f639da5dacf991b1e0fb47c24bab825638c22ddc3970b7514e629c8a408eef1ddc5d149e18ac615ac4f04981930215ac5554b8f971e15ac2b18984971f25fc2b28aae934b26942b585631355269659c8565134926be59e856b135d27162b2856313892e364f6856517cd2df64b8856514bd229e23d88a68bf717ec4ca856313312dd6246846a96e3266c2b28b1696d72f142b38ba486f31efc1bc45bb8fce1efc2dd867509ad0a5e0428081052d17fe20a85ff21f922ce2b688b296631b443b64b2f978215845f24b2d968a349459d4b278c4a2a3a588c56715611bde1d38fed0ded2bf625f8e0d19f92416313862512092be64ee856517a12bde1d8881e95e7012c67f4af1805600a42d18dde9547167c1894a9b842e312a188c2e706212a360fb8a8e94fb20a431f8a7c9513189c3128a7e94fb04847b7475d8eba00846f34a1d96822a7240fc11f024a28723ffc0d7103d12be2cf84ae8bd71ffc2f54a7381ae39920e4c0e703911bde1d386f68b5716ac7964a55836a05ba1d3c5a3074d28fe3498bcc94730144842405980aa01620a3c56b028d229e0718d5a903f00e440f47db83461f6a072c0e5114d0d4e0ce8352843b08d410e441d834610724afc5631b9524f649e895e80bf038402f4a2ba156438a0e4c19d0391288e6878bb6943b20a465449a7934e0d2c82849a7934e0d244c0491f923e0d341a489b294270d2c4bc491f953a0d2c4c6450f968a143c28e891e9423239c28b89a8891f2cd421880cf15da123a507c4191f3528063ad804d078527e67058bc493e7092c5a249ef86aa31c24e4c9ef0ad62e924dbc0071a552626003884292c325844b2834d13f1118610a8460924b24944d7834d153124961a4834b13111a6648683491249059e060816685170a2c60445d3828a42dc749451b897615fc28d4519841a1a6226ec5190ad61372262c4c50ba627224cec99d13ae159c4e5499d8ad215ac5c645a992e615ac5224497960215ac4ce420b86962102003c20b024600f42338007007a16a425884a9092d16a601e84670416048c01e800704160b1416f85a892c71a3c3418c871fb916a625884ab0c7614ac0f389b701520a64100905d0b521acc3c189630cfe16a24b1c3fd0bce33cc78647978956119a174c2011ecd082e01e8467041600f400384a9210201b476f820916d5082e00383cd007a119c01e8f8f041618ec00384b105be2ed450887968417001c10584b108ce00f2105c03d000e082c2548466841700f4003820b12c600f417490810c860b147528a8d214e17dc47d8a270fbe285a105c0190416006c101863b05be420423384ab0152274e87b829492c700f44b18f8f092d258e4b18b6a892f006424b90808ee312c43b8486f86d60db40e6903c8df318dc2558dcd075a215c44b91b90b46360a2c3c6f90b0d0cbe34e886e807b20cc01e8637000e00640908f6f040a0cbc0148fa29233246428e8b089363350c5f3498b8d1a0bb41778dde927724ec51485e9145524ee2fb85f116c5217e5ba8ba08cbb40f41b5458796fa274a262c5d313a9125e32c8fd9019a19721dbc637210641ac5eb403d9066001c01e90830b4a18dc1db444f889e262c1a58a9a889f0d341a489b088072b543138bf682bb011c68e404990be)) (q (ReplayFast.packedGroup 6 0x212a01dc33100b2327c19b803b0a6a21d45198315047e1dbc6bf8877025901661b7914b066e00ec29a8875066228cc18a823f0ede017c04680170c721b8c6f787831afe19ac16189c309160aac2be8453094e403c74e81b51e02407482f81b91bba00f4506403b85ee017c0468331002e047c09280a706c6327c80f87430452212c02d86870e7e3f9c39187370e02093c3948d1b02060dcc01d8233060a0162053c05f024a0dbc8a5836f0ae60cc431c884b0e1a37bc68c91e30e4641cc39b86ed17ae346c053914122de1cbc75782c3138619640f3824903a61dd42e887290ed211fc381428d800e29ba096c25d0639017e0468337002e017c1b18c9f203e2094096853509c6049408f84bd051908a6114822f00563f9c88d428d851a0b3e35983d319ea3062096c05f18560cc43a18c9f06c60cdc0968875146640bc18a823f059e37ac403825f063b377450242cf847e0e447d28e511e6a0c1450b412d80be407c4128c9f06c6023400b84bd023e049409685d70432139c23a421989d21b842e6412d824a047c00b82f7011a0cc4096822f04820864273828d8e1a3d7210cc3370662094402e816d843223ea096d11b0dbe356202fc33106de017c8398c1e80bf0cdc02f8535024a047c2718017097a465c1b782f7011a1bb4774828d08de17ac1b7870d10f20904502909b04d1017e1b7914b066e0cc400b816d10ea28cc8178315047e0b3c02280af04ce017c1c884af0259017e7288da11e6a3dc402f8ebe859f0cdc43a823f205e452c00b82cf072212bc2e542cf9ca2368479a8f711d7e380c02fcefd053e052402f416d824a05b40578c6d08cd05b6092811f002e12f41b7914b05ee023419b83310dda3ba40b684af10a50a3615f831c82db0dbc25e914b10f205b41df84e882db17ac370856d09ce0b0433582411d4605b40dc828d16f21d144fd428d843223f447b83931ab5086628f8a6e837336d472e8ecd1c223a840a48358802f31dc00b417b82460eea038c59f037101766af805d07ca0f9c6da405d9b5e0fb47e24017802e01c4600801702f6048c00b806f00ba39641dd876f208505ee02e80170aea15dc03783ba80bb017400b8071824614b202ec017180201bc02e8b8102f601c48628b7f18ca0f6a038c2cf002e300402e81231cb21dbc3718b8100de09d41288bb50c7201c20bdc2cf002e300402e81231cb21dbc371863917021c3403783af05fa094417682191abe39641c887ad02f60a3202ec2fb00b90a368d68668843318e47b6821b0cb6030c4b1405d802e30040918e59059e1c3403783310ede22943718251011a048472c877b0c7201c46af839102f619a4809828d195a46b40158859106617e402e417b82f6086465642cf802e15d42968017059e300403742cf8a662e0416786e116fe2c82299cc01059e005c2ba850d0aee15c436f86e1011a0bd42998b210c0e0e1437f42cf802e15d428685770ae21b7c37083af0d920b3c17e8b810d1e1a0c34682ed119609440c68c0706e21e6487f86070cbe14cc6358cad1ae50b3e37082f7059e19ac2e786628a6717ac6608d62859f02341d780170aee01c61af821a802f31dc0388017059e023419b85330a2a1dbc65484c186f616d218acd8f12250b3e00b82fb002e0cdc28a8017066e14cc16742359c2608d418a8b37072a30fc58142cf802e01c469882f7024a1c34198811f0286023451883370ede249c274884b114a13040578435124e2dcc26086810ede21646d6873d019e124c80f8d5f131e0fb41674d3180e2005c0468a31066e1b8436f85730a6635b4590860709820bdc37f46078dc21e0c33182db1d46181a5b9c5890a662dcc6b18fb71e1231146d94c6b8c9e2f8481a8eb09477247c6358924946328ec5184ca9909634e46054a3b8c6e16942e64a318c6e17342d185b493f728c44fd8a3b12ce15ac53ac34d1a5521667dc8ca91b6911be0928858862b11bc18a8efe80bb29d45d6895d00ba0e5211acef91e5e08d46cd4b379a8e0c146ba401798ee005c0388b370e1a138c27388071ada18bc3278d78984f1db46984801a372444a00bcb8100e22cdc1d782fd05da09d42da837b166e0bf4344807110962e041d7827505da1a343478d450d92249c27485150dc21734400866b0cc646b461387ad002e3e6a400cea3090e20047794d45982e14ca59bc0711afa14cc28a876f10962e0459b8ed51a73139c3b64b3780e235f429985150ede2e046b8812519ba09341078b7f03ca393c34084e90dc22c8639e8d550cc50b3e6a78d451b4e34e46d08db3166e0b3c6ab854102062c826bec6cd170201c4363867f09ca32fc5bf886d07b535c66b6812505f208146be8e911ae135f60dc90310d02130c84480c920cd35c646585b48a2b14547fe4d6d980217ac4938d630a2a33026b1cffd16e616247e34b8197022b8a698cbb504a1145672b8514966f368469c84451b5d0536792814d1c6124b659b800f01ae37e2139ce271c5e09cc6df48c5918a35c41f58f32918b0fc41f18d6c80e301c4317892d0cc62bd461345cf9a62309a2c5c2bd04b914c630d861d010e1d92103c33706e101c663b8d6300e2305c2988e590ede162c4628637078a081c2e748c580e20ebc5198c171ac6363c2c582411cb214c46be82508b1701c41d78a331ac6362c6c78367118a18dc2c54d8f993e) (q (ReplayFast.packedGroup 6 0x391a01dc5171721005e63b808d00b2048c00b8cb50159005e0468059002e32d4037401780760164046816d075e1784053801682db3dec4524017811a005c35b85e105d6016401d811b075e093468e85010655029e011820e811b016401d8017014e048c04680ad8a6a02b2053c0590076029c45282df15c60c2c0c7809b039a41220aac2e902a9029e02c803b002e029c046806e814f09d402c803b014e0dac1b881cf17ae30bc3328ca30cd1029e02c803b002e05b40dc82e30242338c0468251014e086c2bb81fa8373048c02c416d84ea016401d801702460bf40aa868305b60b8c1e883d3116221bc0af81bd215a1b1c29a40598076076c01d8017011a00ec5c0801702da17841d7805900761adc17581c302f62f340dc8ee4838712f408f81e31a3a0084107417b85d602220b6c059007618e4821816d02f627da0dac5f31b9226d20c4c9f517e22d9c1058b2882f7316c13a416d82f60b7c02c86391c7e05b40c48413074e2dfa0c4c8f1078211b20b6c2df1c7e05ec478827505b6016431c803b05fa1a3c341868d031243b453d85cd08da17ac32f816d036905ee01d82df04ea005c359817b00b238fc0e1801707a60f5435982df04ea0b6c31c82fd0d1e1a340c4823521da3ac46c1865f1f29070e17c808905f23fbc68e8691021206e629a84ae836b23bc536417b909601620b6c2fd0f5a0bb48d6405980b200ec00b808d8d5e1b1a02cc03b002e05ec16f82e300b20ebc2f082eb0d6e023429a8bcd011212bc772408d8d6e0bac25e8c7d023e078c68e820f019618dc55185a10966376202cc17b05c600ec02c80cf0cf601640678bd302f501660bd803b05be0b6c171827501a640b4046801700b20db429a8a33035630b4856808920423fbc3b6816d215101660bd82db05c60b7c13a80d3011a06e400b81bd036a070c89485790eda09441dd8058838735941c1816d203a28aa046c17b00760234067901f21d506260268d8082db35746c2408d82f600ec16f82db05c609d4069902d002e06e4046836d185a05b425e90ad201e142417e901d16fe0dec65f408d823e04940bd803b05be0b6c171827501a640b48368017097a06e45548365037a070c046816d859e138c613408da15a05a42848ee911ea40741bd8189185205b40ec808d0729076648a82171269070e0da81bd19fa3ffa0dcc17b05c63a8c0e8817b1d4600ec8754189918a343a0bdc03b06d60dc40d781d1017e005c0bd83af0bc20bac35b8189200a04ec19184bd21120e1c2c641898d6e0cac0ef878d08361774780417b80760dac0ec837082db05b44a2408d87d60fc47c2405d832e066434387070e0100ee02e803b066e0234056c12310ea1dba02ec03b208a0172053c12300b314d402c405d8076017419b806e80bb00ec0bd803b00ba0cdc046c1230a69017601d83370662048c046887500ba0942046c21b00760234198835e807700ec1b080a72286004a053c08d002e029c0568189038606e481986f70c7a0ee451982ef07b506e605381b90159070e22c84568373212c304418988be397a056c0a7007602b41d3833d104643ec89291b90b3e40ac209846c815b00ec16f80ad014e0cdc12440ad85f6029c01d8361066e0cc400b82f7015a02c485c85010a0e141406680cf0f0a08d420d8c3904a243b41ec80591d62197c4448875195a29b47818c53031200f462283151f4906267e086051ec502b619b833106b200ec07e8649007607ec01d80a706ce0cdc19880170dc2114c2b98a3310ea0aac32f89130826070c4888e550312094465681b9007a29ba053c0a7046602b419b82b30b8a1b8c2708534856708cc05382b301590b3e272902e8567214c3b685a309c2400a119c0ad014e023400b82b305ea0834102823309f2216c20d85c30826324433142b39ce202b605380ad09ca0eea056c03b05be00ec19880ad234a0bd400b80a7063a02344dd8b7f09f213cc27d84f510b6078c1598c910b6218bc33142b386c20d9c3fc83d50dfe361481e8663037e1b846ce40ad80760b7c05642358566321a056c31d0722029c01d801709f213cc27d84f5059e23c419b85eb0a6a164c08f833105b6321c17180ad06c20d9c046833705ee138c092841b0e1a00440168c3d0ce608d4536831314d20e4c7ac42cf80760d840468337002e0f5429a811f024a0b3a1c8c337125d0c7601d808d03f6197c30340a7811a005c1c8831d077e029c17a820d040a17141edc23307832bac33140a787220cc400b8637014d0efe18e839100760234198801703f61b8405382f5041a08141198ff6814f172466580a6863b0c7400b808d06620e441df82f5040a08341198637197e198c2d18c90877f172c73b80a6872302341c883bb181613021c8c31d06620cdc1acc05904a10c7601d80fd04350c664e389cb12fe273476b8994862b28bc1aa8a1e862725845238a4913fa292c313853880770bec01d424f802610343ca4249909614d202cc05900ba0fd41f483ef1b3d04b636785a7025908ce2cf812c845318bc33541d38b4e31aa096cd4d063200b202fc6cf0b4e0c4a02cc05d00b20fac1f18db080b3368c1f88fb480770cdc02f803b0eba14d443a876f0c7a0cdc3ae85350662005c73a80a700b21732053c5a31e9e12ba02cc6390dc61174335403b807601341e0803b00be029c1b1901f1ba2) (ReplayFast.packedGroup 6 0x394c30d820a846b26d45a58b4f116e24a20fac03b007a2ae40da81f50d2a2fe20face1f10422d840c483411645043e503862d148900f601d803d021e08d434d81f504c60c7413987cb0fda241a139c2731b8e1042139c5f7134e349418c4263846a25ac4b09093063a001a11ac31d1565043e08781f5046a13144b5896d1bb6206c0fb8358846b1a6c11a89a7078214e211ac411212617a449e41f5924a161c2638c7a821f1a6c11a84191f5a043a092c81b14fd043e36a841714d100f601e80271382005a01ec02700760bb41778143045a0bdc34d803d021e1b6429c892512c2113c6ed8217098207dc71884a70256206c549410f8d3602bc16787870e92386413483410bee39f2057d09308223bec2fb84ae807b18846618fad1df63eb45bd81f48077009c4c58016804f00ec01e810f13b206d400d80af02120c44084801b015e009c68482631cea08b41398a6e821f1a6c01e803b003602bc014810f05fa0cbc165831d024a0c7c2af83d0859700f401d801b00520cbc1658dc70d360c7c35c83be878325842278c7f1bb6206c1cb8a8c877f1b3c00b852f0a110cbe68480070d36214c342876d1ce2157c1c684190d7a20443df84d9134e39bc21e403d823e00ee01d803d065e27640da9075028639d4188cab90622106451f86db077e1c2c1d443bf8de6222c23a8bde875325045dc89ef16150cbe01e803b0d36049c00b8519063a001c18f899d12d6161c2df87ed1a02260218fc0070d7e20445599093134e24944b085bb06310c762d38eb10ec214b201ec03d063a15b436886e30c5e3612134ceeb167500f60a19075007a09a40da8ab903120c4657789b512522d9c5a78a9f168628bc09581f7012236f20c4c533031227d44f489a113be273434a8355157506266bd81890d2a20843c08311162a146c58d431185ce0d5442083d5061d06260c48b2917e2303c336835502b2151a134c03b007a0bf483a87b3024b001c559869b0d7e203c3e482690a7224944b0891f063204943f68c5905ce0d54472831f130509a635f88110f12424c2fd8b8f134a43f41aa82470a7e0d841344125824a28441a689010a2e2a4a092c6d9024a22341a68a950d4a2a4a092c8e713521a944d5403d8076005c5db82fc80771ae401d803d0da204945008017024e0aac01f852f133d049635c803b007a18f400b403d8da204945508765077d00ee35c841b007615e42978419024e00fc3b788f3075100ee20d86b9024a130c18884af007600f45fc431195660cbc34d85b1000e1af4407878109160f0418844c38e1a137c36790f888371ae415f8017146614bc09382ab18aa00fc4cf42bf824a175c00b83b1100e173436e8691057e130c0f882612026426c20d463d9466315473846098eb61602303cad90c462b52302c90511fd0b3e3c38e19059e07dc5c745098a12267a25cc4b915b517e606784308a1301ac0628eac8233046468a8508895f12bc53745eb891a17aa2f9ca5119d229822f5c8df0c3916060f1858085172b741a48b62808f011c14545e59a22213a2eec5c31639117647d8a4f0a3a11722e7cbc31a4a2e8a2e5c6a11659170e5848d2515fd16c62578a27140a3aec55245699b764252191c3232125158e28e89228a8b1a841738c568a7326441a48a1288c7085c5aa42d98c76030c16c82bb0a560a54231866688eb11d45dc45338a6627a42b189cc8a6715ac2b28b9e887b1a4c402843d0f8219c434f86a109aa2c1a18cc319069a0d2c547452d9466097228fcb15134222dc48d44f9845a342c7f244e189c223b2273c2fd040216d2270c51713b9133e4dc8d2c882f412c40887bf04e2105c5648aad0bee380220bc62b0c5a2e4a1edc20508ad09ce56d8b2317fa0f6c139431192162b5c5638a8506222a5a1e0c0070d7a20443f381f71a2233345fd432f95b60f0420b81f7065d00ee01d84c19df607dc25cc90b0a2e2b1a257ca5b0a2e23ea253c88d11c9122e00389251c32210a15fcd0d045e0afc20d4475872e2e521e0c1b509ba0f02139c21704e5105e0da8417141911be4de8a6e88bb29a45218a4f1d96349222bc5d71bbd105e53389770aca299c53c897714ba287c51784171495114e2b790428837327c1b743e99046001a01ec3e915b500ee01e8efb082633343f287f30076248c485893310fe252201dc03b0a2e2b1c5a6887f17a1104e5ed851712a90cbe55982cf065e06d456d83c107d32f745b08beb17fe27c43ea8ba6865f2acc197803d147633ba167ce1f059e38621edcc0917b90f565ea812b129d0ea61558a3307510f4e2498e3487a31d8c2188e7f019e2bb42ab43c1975a300c5b389f516522fc4570841717bd0efe2478c8516690eee12d82488773186c30e85ad085d0ea62d884ce872b14bc507439382f2186a1c8c66f03710d664bd856915210cf62a28fcb09722eca191c69d0d422c7a18ec4bf0ada048c3b143158ace2d12189c1030fb50bd65678b9885d318e425582db8756428a167cddb0eed0ace5b3895d165231c45ef42518da2326a11ac2350c5218ac5554249a2320a4a11acabf0c5a2e220ecc55f03b2371a119c8a91101082e5a78be31595077e2ab855d0dc234146d285e483b31b3c44241c38d1a1a3c1d4821883731a543f4416d96de0da20a4cb6506922b7a056ce5b0aad02364ea834d158101666ca8eb70292))))) (q (q (q (ReplayFast.packedGroup 6 0x1b0448542f7897e02be5a887270c8620d2046c0af004e0c7c05783130119002e767800a811b16cc0468a4315fe2e8c40d8b3a815f16cc04680af0bd217dc003803d148d02be2d9808d015e009c0f985b315660c7417b8188863b009c0f98d29139102be2d9803d011a3eb401381f31bb62e8a046c08d015e001c1898eca815f02342fb85e9000e02bc01e83198f1609ca057c017011a17dc3c38629142e1a8435d80af079e3b2a046c08d06320c7218fc2df0c76080423390810e6a274a18ec2df0c76009c100862903e61a6c6ed8ceb0b322fec23390810e6a195c6a44319862618a401381f31bb627b462c8b5c8627193c840408d811a009c31481f30d3633ac2cc89c9123e34aa046c70d0abe18bc01381f30c5246846958ddb10221f9c2e08397011a330c3d9844e811b00f404642f7804e07cc34d82f71fc20d342cc8ab6848f1034123861e82a3054481d43119e6e1b0a187c39709ad0bde34d89cb12d21fb44bf42f3858a34aa178c99b06962b9a177c5ed1c590b962b68afc859f1b4422942cb841229f215fc6fd20a90ace3478fda851714442cd4281a30643b213ac1a31e91098e0738cda84830f3c53841e785e20bca0b1c19302164042013c02702c609040f3810f0bee17a400383af0d261e1c84086430c9e24ec4ba8a47143618a48824241804e0b7c31d866510f2190c67b834f185646ba0b1c02704c6058c0f3c00710f206443864163858a009c08782df1dbe21e40f38163048229a2131c3af021e2e840138263004e21e405a819102ae2292131c87902c63b7c0f3824705be043c1318275048225ca13acedf03ce0b7c0878c59048228a2131c6d7021e4684408878904c643f458e4263821e2d6a0c4c391212504962b383971eaa3492013c3af024a009c003803d8b4e3ac431787b30ec2330c128852c804f009c01e41298c5e330c3d9403d824a04a40c484b5021e005c01e828b0692289a0c4c129096a043c503803d069228a2094c275024a04a40c48263170e468440887e703122254315869b0fda07dc3b982810db22dac2258f4b04fd0a068d0881103121a6c3f68281225e2d2431782510f650a060fb80171b8e13c414089d715ea0ff47854263a34220443f388950f120e5c131817505660afc32a856112662cec20a8c050fbe3ebc1aa854509060c4a15fd1a1102244bc59d42b38a3a24ca0c4cabd0d76213c34d8d25156104a60c4810f10be0acc58081291a560d2459e42b3821e18b41598d2a8313043c56a41298dae2acc0948188851727f44ff869b1a4a0f3c4844273940e17a45044125824a009e35d82750246009a092c69b021e049422e80070d9e18bc371855f021e17dc2f88add17522f244ac862d0a3a0a2c63d41258d36043c22e91a110221f9c08786bb024a01242f284ee824b46844088273024a1f9c15f8ac1168e28f489742bf9a222a0440d8a90824b46844088e010fce049451e8ab5225e2cfa092cd11024a2a3a139c10f10be1a6c139832305160aa4159c34916b50aa6543881b153109ce8d0880f0f02043c85381890bba34f45fa42698dca20443df82690bd217dc5318ce914a509a62f985f1179233a45f642638d76009a0f5c13b03d5092606e90b282a301140a842358c5a34aa10cc5a10c62187c328908e84271a2c3428f1684172cd4493837d091d043e01d8829021e00ec00b88791c92373460f41518492307c0618264821f043c429403b807639c2087c5a30b4a3d9a01dc3af007609d400b83b50236175c429403b875e09d435d80271b9a005a013c0270076043c0a885f70be2005c0fac3cf17e90546087801703ea054410583cf0469082e8d088110fce005c1e7844f1a222a5a0a8c1f5234220443c4869b0416424c13487490d36424c2af91a110221e243f38355141643f440d8cd702a214ec123857b16d223ac5c787ed112a0e3468984c51d622ef2105cab30c5218ac5478a7f21fa206c1238eb1156907d68d0880f0d3624941059093156606240948a870c5a2c02094c35503e9043e00b869312c2084c01e810f104208642f4826304e604a41e78a1a82531a4c36d87910e1631ec34d835520a604a44174273879e24ea131c0170d260f3c49d8975143621041a08a6284331a4c36d87910e16208463d869b145228644b9884106aa44145309053068204a62bd81288427005c36a855f12d616a4689838d079e31fc5b6420b89ba26bc2c38341092d07d68d0880f0f0220443c48cf719ae120c34d85fd10360b9c87e830d048e084c75882a90c5a2ea20c4cb3d0c5a2a62094c50b0c8613ac173830d061e08442ea8129067e244428e8a52821f3eb4087403d8d3646848498811021e385431489fc8077009c01d81f5031200f41058219046a34ac4b6881b098908d629c881b089d08666848e6a84171a6c01e86bf102e1fc44088027007607d40c486931a12070c6e387fb0a72247c54d844e83eb005c359859f1996146436e8ee4838728745a08b26831325ac4b0803d0d361a4c35f8d2b102234247388e6f071a3aa428e8604807b3424003403b802e12f41d8811f0a460f3c10c81c30cfe0afa013c03d007607d401381b5147e2ae44ec88270f8a08d434682e50d1e06d451f8ab913b2209c3e286db0f221c2c6bd81890752147c1aa90fd141644cc417830f0566091c0a8857b0c8643342ab84190dc2) (ReplayFast.packedGroup 6 0xb9c35482170df60de42b384b717210de649c8bab17610c56353912100750bf601d86d10d4e411418a403b863a099c2af8379075e0e2c17e8e21024a00ec59742fd866e1b8c34482fc871718e473643799cda18e41bc8b2f0d4e39b400b83ad10550de62af83791c420cdc371846103b50de61c7831d0abe1a6c3f6870d13f10cb6867836a863b0cb418e83790abe39b436888a486cf46847714333858a335a18ac31516750cb63538f0522420de2194cf5f065909a6342826880bb017438942839a6e418210ccdc10432208a134c20910a505b668182eb06620ebc0f0828304d23fcc35b816c849b0ccc3588017196221b41e8824c860b154c857430186ea110c610871b012903fe169808101fd077e3a790d90ea244040818e6910e605820ecc4411bf506fe23a8852837b001c67b4181837a306a09cc643082d037e104810e808f0d543054011810e18dc06f8d61002210d421780c5019e0ca2008c0df078a18dc36880110aa21b8a008c637008e172400880478c6e358434585a11cfe077a008c6371ac2037c0438cbf009e130424884310716330c57a881d207a060400880df0c6e3584023819507c2310c6128ec3010e436c0ec8139214a0c0209cc367037e04e47f643019b123df47a68f1d1be63de4152803108f624b20ecc6371c95060657a86371bd2392a008c0870c6e358406f86d1197e0e3402784c107160944661849108620764008854f15ea2074724903d1fda30642338c43056e011c20690db098a133c788833703820c04182853915fe130c58484d90f861f1c3d8874b089a06043168978860b0d5418289ad152e024459d44cf98860e340f982c70d7204e40df81c106ce133c69d8a76899f14e4267899716162a0457d86930b6d133e26c87c70f8a1d2c40c86e513422a2c6f18b04898b142c71a872d098a246459144c586aa0c645b043059b8a0c146f044c393360244542413f828237a409f44c18c6e037c331438b8a962cc206fc4c10c6e037c1c544c18c6e0e2c411837d090a1b3c2d08d09191a1b9c25f84c119fa407434881e3022e1f5a1c5cd9908a20e2a260c8230d9e18343b640df87ee208a033c0df00cd12be21d87fd06ea192a253c75b0b19125e4118d84845308a47ae44718102021c238448f9b1a364c2a08d4a89170b140c4447595e6005c04281e1204e208c08d8c5488bb078412e8c25204e194c317866488a70eb403742958c760b7c14a8edf1a5a187422a8734889f23ec28e8a4e8897140c27e81e2887b169c81444378d5e1b2a0a2c479087620520a1c03500c241e406f8eaa8037050c0a2801b018201aa210ca170256296a20dc0c10209105e1628cf6846708cc4704411810a23bc47043d5a0b201aa1e0c04b040a0f0463c42138cfe084a1e8c52906690f0634586850b4607ae35b8f5f03d600b21dfc4370a550d662468592864f0eb4418882307961be2183cb81218904f635b82eb064e0d6409e8ae30c76062c0c6919b0dc504f609e82eb0d6e0c9c19583af08c217841078cff16fe07946f483bf078210d41e88307137e062c1b843d18a023ef21e0c62f03de0e4e1718392877f15dc31c8ce686b30bac35b832b02760c9c1d78461002e17845e684c30a4612f42078b81041622bc83a8358864b0c94667836c875325dc1a58a2e865318bc0bc8662849b0bac126832904020d5a1c7ca4f0ac2297a126c2eb071e048617583570242046c1268fe2871f28cc194c3291fbe10847f1432986520c9c1c78d3283df0e441b8836b039e0d6c0f7413d86ba04f4192439791ee0e5c47c41ef8c5e034c0bc8d4103dd0e461ae8a2086f32c4455e40ad8ada02b21a0c9e1068102b625f80ac86b340ac4df4341938a2e5a197c62f07250c8e36788ac863f0214040829484e705e426742699fe6340c19340a18aee028469f412584aa16cc09285e90bee001c38685710aea15dc3d98a3714a6291c1cb8268824b0954091812504e6009c0f9831f0c52376c1914273802e0c6448c82b90829049612a812304aa0cbc01381f3024a1c342b887b30d361af440887e7068209cc3148b870d2a0d641bc85ca86b32e6c59c881b14810d065bb85ce824b0954197802703e61a6c35e88110fce1efc666812517890cbe2bb904311960d7c86b8156824b04945d243238d76005c20c83cf09dd05a617d8168863f336449943198ac62d12139c69b0b85095612a8007011a005c36785f70bd217d42d982cf063e180c4258c690d3628dc1398319223d0c7e16f88971e7d095612a808d063b1e5c00b42f1a1321052177c79d2195095612a91a110221e2404686950b660b3c177831d05e233142788606863b4684408911d09e22a5a177c08d059e09548d088110f121a6c17782f1225e261a178d1170646134c5b842ef936625ec3f689648573190c6eb4255802e023418f91a1102e1fc4255860304aa34b432182b90696289c17882ef16b90ae634d89ed0b2e0ae42ec4255863e0234367863304aa005c30191a1065e0d341a0831d15790d068d0808d059e0c7c00b8603065e0d3419fc34b15290cbe40887e7130e25c468889ec86472b342b28986863f1b3c8d088170fe2204404682cf2086005c2af857309563854301831f1a5a190c191841516ba0bbc513432392322c248d088110f7e334458b431f811a0b3c36790430ae62af4566831d8d36)) (q (ReplayFast.packedGroup 6 0x4304306860f02c904fe06080bf009a042409f4165997a1b8a07dc16f1ad600c408c8f250066036c0178f231942053c38887150e3244dc3a987bd01b239cc0e38f1f01f610e4220816481f7036c0178f2301aa030404a849d08f203ea0e3c16f1ad60464792803101b6328438c87bd0e2244dc0178f2300660304203814501f505be01980db005e3c8c06a80c101d603cc6f08ea704863c7c222824902ea05dc73981c702de3c8429b847905de33c2124c0eb1bc200bc79182431e3e111406d80d5080e1c943de84a4848703d4019802f018a32f41bd83fb1fae0f5c27e86ff0cd107ae7398165a1d23c8208cc03309ea0446595803281fb036c0178f2301aa307403440f1a2b601a205ec439088a422c1be8f1e813b0a74131406189d64062019c02f1e463c9c23d806100663c841c180631bc203ac0778d6b1e2a0a8c14e801b1e563c3c3dc908b22b6027422d8e631e3e32646e140639e4e00bc791847b00c61c943de801a80c73c9c03080331e420e0c05f80631ad603d478a82a3053a3cac787908b0c2a10e481580370ade3b4c4a381e10179018e0198f21005e3c8c23d80f11e2a03e403140f18706036c151829d00363cac78787b92116456c21c8edb059209ba031c02f1e4611ec06d80d5051e018a074c1771ce5018e753803100ae036c06080e8806700bc791847b01b6030403187b90f6e456c659913700663c5407780f901ea37847538d6b006203a67708ca1022100ce06d802f1e4632f415082a3053a3c747958f0f0066378422080371da607840788f1f009e01a40748d6a81e333c420385370a8205d452a8e7281d3031405f837b07f600b41ec901d0bb60432034cc371db500ce787802f1e4603ac6b58f2900663b4c144824280c7036c0178f2301aa12742208de101de03a478a4061805e3c8c793847b0002378407580ed003635ac0288ea7005e3c8c23d80db01aa1ed40308601029e37b47398c971e49018602887b90f6a456c1a9800300c1006e06d802f1e4603542514001805e3c8c793847b01b603540628079000238c402981a70fc61cc43da87e1093a10e422284411e3e3c847ff85370b0a003627584ed04a63c92000c02f1e463c9c23d80db01aa031406180bf00023a9c07988d51ad63c54018800d1a46018a006c1191ad5000603c802f1e463c9c23d80db018601a427580f10f3a0d4c0288001001a35ac07a8f1500363c842208249083e099c13b826d0bfa3b4c2048f0e803701446b5877b091a100400d8f29201a0b1446b40f181b600bc79180d5018a1c3c3da849d088a110478f8f2104a61dec79283fb1ad600c464a40699e4e067403c802f1e4611ec06d80d500d21f8c13587b50a6e127421c844101e101a606d80bf197a01446b580f5115601a443188bf1dce0f3c1e385070a02078c0f5871c81b700bc79180db1e4a0fbc79440fb838e3c8206dc3e1005e3c8c06280bf197a3ca41f983e51ad63c7c07a80eb01e6010c1bd82531a2e3c546f08ea707b213ac27d84f31e4e0674718805301f60a8c79585db1f22036a07dc02f1e4611ec03c80d5060609ac21c84410a6e03c67ff8f2081b70a848398f1c805f03f407880f71e2a37846b580fb005e30dc62e402f805e3cac07b8d6b017e32f406d83e102ca3c9416684e51fee0dec679804d0bbe176c1de84f306290b3678f83ed1e5105961fa8f2881b7036c0b241c782ea05dc739810b19c9036e07b80fd01b61e3c51a40db87061c5c382802f1e5603dc0788de101fa3c54256878f2116036c78741658e2244dc07b8d6b01e2378407e8f151e42071c1fb878f1e3e110c0b28cb7006e099c13685b31da62bcc78741c781ee35ac07e8f15186e28d207dc0f71ad603ec75380c1029e04466f683091e49024e6f684f7113500be0498f25005e3c9c27a8b2a805f00bc78f80fd1e2a03dc6b5805101e2378407d8ea709060674644915b038e3ca2049c02f1e3e03f478a82a301ee35ac02880f11bc200c403c80fb1d4e03541f58ca10e1e024c7938483033a1f8a049c0d501fa03dc0788de101f63a9c0178f1f1ad600c41f58ca1059a1c4489b814f1e2a030c0888e7302ee1ffc53980931e423c3c13384090096185c30885c719fd044638891370e1e00bc78f80fd1e2a0a8c07b8d6b00a203c46f0803100f203ec75380d5063a03943f18f1d033238c4088836708863c842a98ebc86cf30cc04a431d89023c842a99024862b04342c642cd8e2e1c1478a82a319323b4c13b82cc823330dc78a402f81fa3c5415180f71ad603c46f0803100f203ec75380d5018a02fc65e83f706f633cc80e84eb005e345c27d84f31e4e38c46f68483033a28e460a8c990202078c609402f99e60fdc062837b203a3fdc07e8f150546190c07b8d6b01e23784018807901f63a9c65e8f25029e04640178e31062a1204790909f08a10c560cc84eb06f6035405f8a39182a3264080844b1825046607b8d6b01f63a9c792814f09d603f478a82a300a203c46f0807901aa03047938483033a430c135817502ee14dc08c8e7285fb42e46f641678f6a338201dc31502ce1aec01d86d1063a157c3b6885f024a0b141b388110fce1c3425a910316d5059e01d8167059e3b8a0b3c2fd00761b442af83150eda0cdc4368a3d19621a9c01d831d04ce046c0b38141096a1b4c42f824d0b2e344432a84f90fca) (q (ReplayFast.packedGroup 6 0x3ca400c800f006f0dfc1c08fbc801f01341b28328801b00040058f1f112235ac00683f31e51003600781751bc200040058f1f112235ac0188f15001a3b4c64c810723a61e6a006c00f02ea3784000800b1e3e22446b58f15001a3c84043837d00d21c4489b8a73006e3c3a006c00f02ea3784000800b1e3e22446b58031088211e4006403783c23d9a007cf290002002c78f88911ad63c546f080dd00063a9c49f800f07e601a44b387170e321c143de8ffb1e4e11ec24f809105a9003e0058f1f1bc235ac49f803107f235ac0018ea71e4a05344538f27001e333a006c0dd0085002e000800b07c20f9c0398d6a80173784222838d0932000c753800d006e002c1b280628017000c753802f088a037403382670015019e0018ea7005e111406e806702ea02ea033c0031d4e00bc6b5844501ba127c3dc87bd22b63b6c0018ea706ca3c746b5805100f2442c0ca8731054e11743d640639e3a020c04280871ce63c3c236833b113100de0068d6b1e2a378407884450e3e1eac3dc826f006e3bbc133826d1da63cac78781e11cc60af412f8f210bfa2342017c47d08f63cac78d8f268007000c00dcd6b001b000486b40038382015c0a78ded1e4a04240498f27000613ec3b3814120322ccc0678e730ef212341ee8f1f1e420ff42a08e671e45000e02b81c1029e3c946f6810905d61d9a000c0c1003600040318de101d6025c0318de101d635ac0778f1500063c9c0008ea7005e3c8c06d809d1e1e00341448c991926019a04ec05100fa0272006c01b0186003204bc2eb05f9018e001806280873b3c04a400d83da0972000c00100063c9c00d8c4d1ce6068c17c80c1018603141688de100f203cc6b5803101f23c540178f2300063c9c23d80db01aa32647698edb125a09dc38882a3053a44dc7958f0f21a2025c05e8f208003000c00d868f005e3c8c29b8001001a39cc2ab86e10ade010c6f081771d4e03cc07c8f15016e012c0268c991da60a6478f8277088a27f205bc01b0a6e0004006800319fa05d43468683197a3b92021c00300361a3c29b800d0aae15bc370855d000205d405f804520ea0be47b082ed085a0542006c01b000205d420d400180863784001800d016e0002006c0d5005e3c8c06d80031e4e11ec0218de101723a9c07a80ed1e3e006c2c284eb001a38c40898d1e81eb1f743dd84a2801b000c79380c5001903b622280bb9d9e101a05cc0031e4e00bc79181c900063c9c0178f2301b601866338754808700bc79180031e4e11ec00d80d5018203ac07780ed1ad63c547538051033a010c05c8f1d054207243a687d90c0216140308e728173044c61a404381da3a9c07580d51c6237b46fe875122b6010a019c161020638c2001cb2b003600bc79184eb00063c7c05c80bb1ad641e438787150e3242ec3ce87530f7a13d42828f251c6200cc7348f1d1ce6069408b80f51d4e313429b855319e23c8207ac4a1028a05d46908f20817702e40018f1f09d6006c06a80c101d603cc6f08ea70a0a38c405d871f0e4244043a98e691bfa39cc0ba8104817700bc791840702ea05dc67c8e72817302e40798ea709ea1414792814b1c6102e66b5800f89ea14140a6400389d600bc7918003017602e423c8f211a2e14147928e31001e03d46b5814d01f503d607a80f306d103ee00d86830d1e036c06a80c50182030c05f8d6b01f63a9c1688c2d1bc23c543c7803118c242d4081826704da39cc1408f0e81f735ac021870f0e2a42ec3a988031cd212840808e611ce5010e6b580db1dc2019c6f080ef0f1d003e2828e311a2e3c9406a80431ad6053400780331d4e44043a88cd48007000c27a8f248007000c00d850b008635ac07d814f029a3a9c19087428087006c05f804306f63d7c83940fb8006006c6b580fb1c620c8483940fb805e3c8c01980fd0e7500ce0078ea7033213ac06d80d510060014019400f89d6006c06d80c50182030c1688de11dc21c3c85d800f1c6239a473981cf1f61003e00d832102261d02001c0c5018602fc78e80031bc203ec75380f3185a3c54150800f034a0442007cd6b006201e400d80db01aa003c17c8c9881f73c740e080fb1ad603d41b441118a0a38c207dc19b0006378406d80d5006213d40198f248007036c0178f2301aa03ac07780ed1ad63c54753819b09ea3c94019800301c900ce0a7918b1941006e0178f23006603ec6f0801b1e3e044408c8cbd08fa11e47958f2109fa140c22d8612823303ec6f081191e4a05bc6b580ed1d4e053c0178f230dea001408884eb01f637840768ea701de05bc6b581191e4a00cc06d80d50a0a38c43c7819918c1039602880e502cd03f63de8ce080370464792816f1ad603ec6f080ed1d4e053c01780db02861c5438c87530f7a006c05c81ca81f704fc05f80c50066030c07d8ea7185a3c540b78d6b02323c9406d802f1e46059477088370e32099c13b826d0f7a3b4c7878a8308123cac30a80fd08f23c820b2c03302de35ac08c80c10e56053209fc0bf018a00cc06180fb1d4e30b478a816f1ad601e4028857b01b600bc79180d5197610e42208447089211147908f1f06fa430487383050bfa39cc0b28f2b08fa0a8c09f8ee10e1e1e9c3f1864d03421a8c899827902fa202209fc16f1ad6046405f814d009a04fc084876482cb10e4019802f1e46110479084451e3e) (ReplayFast.packedGroup 6 0x6c400d8f1f1e46003c001800107f6124c7948d6b0032038c069829b1876016c739400580363c7c00783fb1e463a9c01b8f2700363c7c02680511e4a003c1f08d6b000a00240348de08013039c00180010102192460f843908b63c8403f8479093a1ee43db915b1966328487a80091da6107c8dc828911ba3c5416980e51e3900166b58f231d4e00dc793801b1e3e003c1f0800302ea00c46f081871ce6065c863800503be38c2018c0e7000600c477087110e2a44dc3a980951846036421c81ea800b05d46b580371e4e01447928f23001e0f8400181871ce6065c86387510e9e456c86c8ca1000a058429b9022806f01447928f23001e0004031817521ae35ac01b80611d4d00de00580431c620424031857b00363c7c0268003197a060c0c68743199e39cc5b4883d06ae00dc628894907861b8c2a084591e4101861f080612121010e03181751e4611ec0288f25001e0f8400181a709da010c6b58073217601d40998ea7000a3542021c01b0085018e791847b00a23c9400d8f1f009a003c00580631d4e4014718807500e60fec6b5407387c201ca03ac4ed034e000c85d87d91f7616147398537189901ce071847b23ed01a6005800304ae03a447640639e46003c1f0800121ae35ac406819d00061eec3a981ca803701447928f230006000400d8f2708f6018c75390d71ad641e46b7871902ea1ef4049881480c70004034801b1e4e01447928f2300c638c4276847b071a003c1f0800b0006068c7dd873b0f9a1f8429085850a6e1504790902b12863ca41e78823146d018e00081ad21ae018a00dc01b1d4e4714000801b1d4e06c479180639ad6018c0e8401b80361ccc718401b80363c8c073800f07c2000c83c87150e321d4c3de8dfd02ea024c25240519e460004028806700e63c7c75380e7001e0f8400190790e321ef403a8093011a44447934093800210e42228c1f1bc102360018f1f20f21c643de80e7001e0f84000808d0126378460f84390949024e27a81771ce6124c0db8590811b000c4764075800601cc78f90790e2a1d4c75380e702ea220c6f081871ce6065c0e2407387f2003a028cf23001e01441fc8f1e80a301448e28d6a80a3000c000805101c641e438790bb00c63fec0e88f27035a06ac0d7847b1c6239cc78e87af0c020d444914063800605d40c5806280d339cc0c182e0801f002c74b800e80c7220c6f0403390f61b8a007c00f001614d2007cf25001621d421b8f250a1a002e001800f1e4600cc792800b125600041f183f11e3e01d46b540539cd238c2005cf290066003c001805300c60ec403483fb001625444ab82c502460232005d00d00160f4c1ac4069806610dc007805300c60ec47948003079e25444a985e912ad018e79180031e3e249c7ff8f21087624ca029c033081e25340054033801e3c8c268800109ca136c78f80630a4600cc21c805300cf435c6b5405380a6000c65e80e3006a41e438887190f421ef41cd839f06e60dd47908f29010e12342a185b91e563b4c3c985df0b19018e0078f2309ca3c7c02980031255014e00083e703ba35aa019c03309ca3c7c0078f23000600042918931088a37840918c1e8067003c79184eb00a614a41f084e51e3e136c2688003000210046b58f2901c600d483c80190e1e1c4438c81730f421ef40318445087637847908c2b008a307c7ff83831b0a12347538175030e047429b83231ce633f43a081970065018e0018937073e150c00385e91e56193c49a405389ca3c7c0078f2309a2000c00081dd0ef635ac79083e7006a41e421d837519561c42007c001001e086c03180671e4201a40298927001501a61f08f1f06ea13440018d130afa378401c844307361e9438c8ee10019014e03384db09c6148c00580530b25019e0078001090a12cc03383fd1e49002e00185890015019e00780630a16249c7ff4063801e0004747405392fa40da007ccbd109500361ff8d6a80173ce47934003997a000c753800b1e46003c6b580531e4a05343a1800d066a21d4243884b104900360018ea7001e35ac029814d035a1d0c0848fbf00063a9c0078d6b00a600040a681ad03a2060c739818d02ea333c3a186b7001a378401880d700163c8c65e835b06421b8c84e8c4f1e423fd4793824106023c7c22f8a010b8a0d5a029c00b1e460ff400b400f80064714753400d80063a9c0c580031d4e00040e880b51ad601440058f2304623c7c0018ea7197a06540d581b1035e39cc7938f1d00f610146158f150872115407082a11e420dd423f86e91841002e00580b50016000c753818b0002402400580031d4e21dc133818b1ad6003478f803501c601440008e311ff63c9c794847b034e07440d581af1ce63c7403d800f1e2a1e3c1509086801f46e414287ad054e2e2a006c00b00063a9c000837b031621dc0e881ad029a0fe427290f30165002e0018ea700163c7c007800d018e033c0d780531ad6053402684e506f60fe412980b3203a0f64279859f1831014e00580439e3e0004448400d801e002c78f80031d4e00340a68d6b07f6406a006c00d00063a9c0078e310002002c78f83651e3a014c6f080dd197a07440ba8183180e39cc0818d171e4e11ec20e83391e423c3c30882b1050e0982007c0031d4e333c0018ea7035a003c85c4037997a00da007c00b1e3e00340018ea7197a)))) (q (q (ReplayFast.packedGroup 6 0x48c31180b7000e34ac270834b101502de06080bf0182142c35d8515016e00ea060c123007502fe2858af90a263ea41a085ef007502f65438125151502ee00b83e10b0502e61758331075e1ad44dd83071fc502de25f9057041502ce1008298816333741fc8016815f1b44141409d8ace0c3a04bd12b065d025616182d8812708341ed4091829a35aa046c0bf06bd00261a48008810f0b148d0404180823422042cac5164500de01b812f048e051a041c62f0b4206fc128821880eb18bc1d783310bc211d41c881ef02361d941c9404380ea2d840218b5b024a0ebc0f98a270bee468440887e7199a2d7c4078fd10f7e0cc434d889f060e1c34317813d0abe2d341928271069e002c3788cc318e5010e03a8b61002e227c02182c5076e00ba021c07516c2043c102801701062d741e78b4d0fa62cec5738069152e1a4c44f892310163f3c0958813008626b409190bd023614bc62a83e91cb9010e1a68042810701d45b08a2715ce043c10285d1042e08b417d800080eb289c896833716ba32d4573807389f2006a034c0170c7e082416582031a1237340a840678f021f92032cb4f125204ac577406397ce2f72030c7752085015e72085b480a70ec41f440518762208a026cd35216e0dba025c9030b91011e3138d2a808715ac3168804808318bc878908e807f03bc8234039800e055a01bc38d07d1006e10b8000802b18dc65f83871c95002e00a8b09003640040058337006313e4000401ba25a002a00accb50017002c5e08bc7001a0492005cbc70016037c55e400d978e0b140058abd1176003400a86cf168a0d2c4e8833105d605542d687f7072900565a2800b157a0b7c31d834b13a2003e1988ae303160cb2006cbc7058a002c55e803b1a5600345e1831300162af45e28a2d0c4a33745c38269114500365e382c5001a00bc516400d8d3a0b142e8800b157a0b7c45d86cf01be229419883af0bc22f04183836b06e206340f990050b2e33ac09e834f1a0e084c5c38333015e3cea004c59d0c8a0022005c03b149e00345e0862b03ee002c5e381250036122a005c00d1782293c8968337002e2f0c36385ed0d62002c0078b08801b18dc00a8cb5161244b480082c1001900565e38015058a00be00b833100060e5200ac015178e1a6c133803b002e1f4c5c3803d0c5a001c849801b86922d1200aca4f178e2c245e1881b1689003e3569001001b0cdc000400b8d5a0b0458482110c5e18ec5e28abd00161ab45e18c4b0fde1e243ab400b8c722e1c317863b0f522af45e286e11612149c5d886c50a1624e4355812b1776002c4f98e3c801702c48698e9b0aad0026313824b05ce011a001c3cf0012000c0ed83c10016000417f800309d6020c04280770102021c00c8dfb1b2a3d4c7c98e8d01ae0a94007800d1c8e3e840cf81031e8d003e001800b0002021400c8f53054a36540408dfb01ae020c74680871f260154275850504ea3e72006c291019603241e7865880170f3c00480031a16419c06481db078100261e58e751a1239c431b8ff71bb100167c88c868007000c1fd8e7080070fec1e7804100d6436c07b88231fa90006001800f07c200140048f1f003600040ba800b087211546f08039001a3b8406b86468017001400d80151bc200040048f1f001e002c0018cbd005e3a9c0c1818d006247143668f25197a07ec73983e1000635ac3c78ee11ffe11bc38784eb16d2141485d8052806307ec0ad84970f1e00c2017c0050036005400080091e3e003c0e0817507fa0ffc7ff8f251ad615c46b78f271906064a00ac005197a01142be84650dc5000600d80050002005422a8c1e802b00040338de1002a00bc007800300123c7c002801b001612ac24b8031872e23f2017c10b1ce6003c1f080031dc21c3c85d81091c6239a4275802900ae001400d84850f1e1eb4255865f0cc210c421e848c802b015c005801510c21eb200acf291bc2003c1f080031dc21c443ac80d700123c7c01c800b024e012c76988e30b7207fc0fe8091002a32e200dc01b00623c9200dc0091e3e000486b8d6b006a003c1f080371bc2006c650802f03163a9a00dc0371bc2000400d90d71ad6002478f8f2106ea1c3c38a879d0ea600fc0dd81ad03663c9c7538e73212230840ba8439183d00fe01b8de10016006c01f8001000a006c86b8009090e00dc6f08d6b1e3e05d40c58ea71ade35a4793403f808a401201bcf290002002c00d90d70012003c6b58f1f1e420dd41f080030ffe035c2218175197216e45e58ed280373c840048f1f001e0f8479480311e4a006c022803f009637846b58ed30f5a16e465b4031800a0ff4007401b9c620014007800b003613ac2768f2709120ffc018850b0556106480683de806335ac2858f2100123c7c002800b000605d43ff8de10afa061c20c90151d061b2a00dc005001e0ffc7188f2100123c7c00783e10016000c6b58035003600bc38790bb1cd2095c739402f9ad6000c0328ee10f1e1eb48dc8de08037002478f8035001e0f8400181750ffe37840c581871d4e39cc5c18ca0801300141fb800e800b00dc793801b1e3e0144791800f0006000465e8005006238c4004847d08f23cac79083fb010e109c794802f0f1e1b34329828c806304243a18ccf107a1adc175835709fe129a004c0371e4e001400484eb10f9002600280371e4e) (ReplayFast.packedGroup 6 0x21c40887e70bfa001c0f98ccd16a6037c54a40478bfa001c1a4804681d3032c5f2400f85be18ec00740cb8bfa049434d80070d7e20443f380cb1999025619880170dc60c2c04a834f06ba105c4dc909881cf0bd4567862b155d03962638bf881672434313895a816332d460080170a4e02c460b88cb012600a405940b181621df2059c8df07fa385a054c8471b11007629590f7003a02a4059407d80fa268a06ec3311701013e02781a881b7013c1574081809e1cc2025c04f0efd00660279086800b167c65f86b506ae0fec0ed83a5000a00642cf810d1fd900160028cfb0b3e1ad41e485e3022a012c1488fed1a11012e2cf804b07f232fa025c0db000a1f4c6c28f9300963e6467d86b50b3e178c08a900d01ba2a9c04081d91171037666e85d107f636541f080050bc6000417f804b1f32038c10e8ef50b8a0ec47cd900d079e33ec2cf8d87084a11bc204878f1ea61d1c1108dfb21c21c3c770404b8b3e012a002c0db19f6167c35a85e70b56089c00280dd00970fdc65f40058792167c2f387d30c620a4439c804b000a13347ff40dd9f32167c2f387d31b0a03941fc83fb01b903967c987d30b3e43247c587a9087623bc4368bae81bb167c67d900d081610440868c5481b7000c06e859f021e33ec3e986b5079a0f242f180db022a3e6407280b705223fb2072c3e10b663e6c1fc840110463e2c6ca8431006a038c2578f9281bb167c08787d307c216cc35a8fa10bce16ac71183cd0792036c6ca8f9908fa03747cd83f92192208c7c587a9086200d447788451f25037628580b7081618c41488739076a079c6088ffe81b70ff41fb8f9b104602da06bc461182d0356070876c818b15fc587407f999a2fcc5698d1114c901f6100822504b607c203dc337225a00c203cc537007e416c29b803f0b120564745834b0aca00fc1988bdd164612ec1aa854680432bdc09183b718c6008444088510522233445c823310cd01de36885711149005625583270fa60eb400a404f818a013c03e8077000e01ec03f8d67112501de02780c500f201f403b804f018a01fc05788d31ee621a2057c1d30c061eca03ec0dd111e005c062883b10ca010c3ef807d064e230203bc01700f60b3c03b807d818a013c8d08f73000e234c189803c80ef0314349807700fa21a442e80df021e024c42a81f3023604bc41f407f809e021c062407b809e031403cc0870249013e062807700f601e440887e70f7e1fd406d807f059e233c0928377058a0cc41d78307015e18bc128813d01ae0c9402782890446373a057c0c5024a0ebc0f985e1058a1b4445a8629013a02bc5bb88bd041e234c25f8e4080ff20443e887890fce031403f83af01a901fe062807f01ca0356092889301aa2282072c07b00f201f4198816d1bca39e40c3867280ff010c062807f024a0354449407f8e1a157c0f980c500ee01ec03f807d058a0cc4183813d064a0d3c1a183470dae19dc33c85bd0a92231a070c5a100a2215c2bc40dd81ba031206dc0c51022036c06ec2c5002e178406f83af040a01dc22b810b08ba3a0206dc0c501be1e243b98043018a005c08781f301b6035443840db80f601e403e8349068a09fc13d82e70c5a0b1c44b888681ab01ec03e8316815f02bc06282c500ee01ec03f80790bc20cc417583af040207cc5bb85bd11a6165435a8691005a3a1c6fb8187056502be36780af01a900b635a810d071200b206bc5b300f601e403e85e106620ebc67f8de51cf232040c3907a815f01fc03c807d0da2346c06b8c41015e312206bcd1b1fe21b4405281311fe6099400980d1086502be6bb80ae81ab346468d40c591b20cdc8968cb509f22194469801b111d017e06a812301b6049404388110fce0b1406a80c50c56099c2d9802703e6376c2e0838d002e0cc417590c513da2ccc02f80d681b7049406a80c50c56099c2d980db075e005c19882eb03e643142078ddb166627b206dc12301a903661a4804281ab049413385b3075e0cc40f990c505d60b1406a803b0c561a6c0438d2b1fc2376c40883490cea1efc28784d516662d1a06ac03b0c56049416283af002e07cc06a8ddb06920c643618da9102219d43df84d5079e2d1a06ac2c5007618ac69540c582ea095406280cb83e60eba062c17504aa0b141a6862b04ce16cc0c480c50ad60bac00b83310bc2431410781e51a4e00ec2af82551bb60b1433785990d7e20443f385c1071a344c5998b8d17460bdc5fd40c5875e0952027c63b05be0efc571403f809e232c062804f1196048c01f83b30746103c2da80cb0c6a0eea065c123081e21e460f83cf191e34b41fb803f9a261b8416f831f007e031617c82fb078e139a01fc2df1a261b8414b8e39081e0f3c2918927053215f41e3803f018a16d201fc299007e307a062c02b0c6a16bc12d80c6809f031417580cb075e005c20780d707460364368843500260f3c35b90691bfe013c09d80d506360f5206cc3af018a0bac065801701ae1adc25e83cf0c11035e35b84bd1a261b7c1e783c70b010356368902b03b6428400940cb85d609a463e863f04120a5c6f340c78c363d5c30f40c58d9e12f47de85ad0b5e05fc2da40c3824a012204ec6eb0cea0272060c0b5212e0a6205fc0c3018a12c41718228816f02dc00386bb216202fc2098efb0246037c27084b90c4e29d205fc4132162)) (q (ReplayFast.packedGroup 6 0x5c02b810f005e005435d88cb00720d0402340398da222cc59a820505f216d435c8c84805f003c003900b002d001e00780df00ba003c017803900be1a6c00b83cf016e1f4c00386bf10221efc01d89890c42070c7378c5f071a014c6578b1280bf003c01c859f005e00ec003805d234234ac4088789002e215c0e185ff15110176021800f007200bc0038349002e2a14029ccdd0c6e105432183cf099100e6029800f01be005c418803880a700bc01d800f002a01a4023c69b008639ac0298bfb008e2b5a029c007221a437a017c00f000e1aec017400f802e017c02e8053001e015c0138b7f00d60184172406b808a001c02b8ab309ba34aa030c05300ba015c007802713764374029800f00ba015c01389bb00c2164c0b8406180a6003c02e8057004e2dfc4dd8431019e05aa02fc053001e0114492405d801e0174029803b008a001c4928d2a80bb014c0228402805b0b3c016405380a601145fb4053808a003c4f580072342204434980430696448c5d080dd000e011400b8b1d09560bc2011c17f0129003e00b8023002a003c02580c30c76094400d80450dca203c7e88781214e2c7402180611a7a07d47194023808a005c01180530c422acc13e80b31bde015c350801b0d82264a029c023011a005c0038053004e18e425580a1208a01ac0ab40538046005c35d8045000e0054091803b009234ac3728149102e1fc402982fb079e0e52029c0450d76014c1a480bd10362b72029cae915362d8a011c12300a6021c40886bb008a001c00a8693007601243fd8699075e1784198811b218a083c1c884611f7e008c09e852f02823da41b2816880a7005c0038621156615dc2558471075e0cc452690c5027a0482008cfc300220d3c3cc808f0ddd00e601b8016802b005c0228a69021e01a47248015140a425c52180390c5a157c06c869b212631ec029844e8097004c3af4045824a037402f8125058a16cc1d785e1066243144dd820f19fe008c022862f0a62190c09e8417069e0c92022c1250b66005c06582c5153a012c5618123008a26345598c59156d012e092869b0196021c40887bf0fce0b1404e8ab7059e006c360890e8033155400d401380961b7416f8299016a012c36e82df0526477c14c809f170a099c39b81db0e461ca402a829f22c20754009805d228245bc00c821f0269004e36886cf06c60614009868708663a64877853d08ee0062025c04b21b61b7c368821506de02d40b1404b83b6093c36f86d10dba1b3c133836302c60d8464e914b00ba026405282890e6e054c8a3916f228203fc3ba8fa7009611fc3b4407d9f123e0c2a08e8480af31bc02b406180863bdc58e405782460eac02b881f006d015e17480b5059e103c2c480450ae6018482d812516f5011625580450c820eac207857316ea011432082db014602d42b983ab08e6126c02b807f09d201f4815407f823e0bac26d8ced0662076a02bc0450c8215cc1d584730da212fc1d08056808b0114174840f024641ec64080ac80df0bac1988b32808b011481582dc808b0eac2b9863308d610a416d847300fe415c022806e80ff0eac31982db016a136c205406f86460eac2b9840f07fa2dd2016c3110037005c0168527005a02c4016824d066e44b427c807f00de2c3452c801b17b101fe016912d11f6245c076894a80df2c5c27c8589025602bc52f801b136100b603780e117d604942e8808710221f9c16285b3005a0ebc0f98ddb01d201fc89880e681d30cc4016800f1ef61c32070cbeb00de049406e8beb00de04942d9802d002e038435a8331079e0482070cbeb00de017c568406f802e00b4070806f1b8201bc070802d01d20a4457885a10c6206fc063406f81c2010c5f58007234220440748693005a01bc41880eb15a62fa45ce8349048903ae074802d17d6043c23a8637159a092c0238cdf08d103a606f8bea81c32d4c5f5802d01c20b7c0748bef0d9e1c348228027031a405a070c8c914c22fac01680e917de1b3c03a904516321ecc40d8bec815f174c722402d815e005c01680e1066e300429480890d06329a070c02d066e2e02016c02d17d502be01680b117d500de31b8dcd0956215c3e983ad074e16840ae8c0c805b03ac0168017095600dc08788570fa60eb42d0815d205611b201bc03705d6005c01680eb06620ebc40082e9011100de0168255006e03845a98017057202ba070c02d002a005a01bc255005a03ac3498a251406285453082e716fa21ac53285a110ae005a016c34101c2009c0f980eb0d2600b417989b71a56095431787b301de29844b78a031482168401b40ef8d9e09542f88bed01aa005a070c01701d6039c0138e49212e00e40708e6a80731db43868038815f2c6440d8bed06aa02bc0de40eb81be037412a8be4805b03cc07a834b144a00b45ac824d00f644b42318ae4805b03d41a58a2501e62d4c44e80f101de1b5c34d82550bee0ebc2f081f301d608047f08ddb16ae3b142ca8b550c6a0e64016834f0272186207ac0f101e61b6436b884912de278c07a89e90d3609542fb808705d60ebc2f0881103e608043f38fe11bb633342ca89e513ce04b435a86cf13b61a4438489a3139d03d64b780f3049a01ec8968999042e2792079c0f101be0824079834b182e27a2079cc1716b103c6077833f130903be1a4834d135503b610b807a81d7) (q (ReplayFast.packedGroup 6 0x3140038f7d05763d440f48001056a3dac00584231b25002e06b8002800f000c8968cb1091a002c00180171802001c29486c717022472005c003069e0dac1b680f9001a03446588005056e0b5c14d912d0016232c00b8c010ba60fe400e840107be305c014801f06e60e141c38b7f0dee02ac2d985c70dc2016c01381d700f6334c247807d00ca015401a804d01c61e7c3d1804f01b63e7a006c003069e0db40e6912d0016232c658801718020dac07c80d308ee124c1fc801d0802305c612805b031a062c02280031962005c00585d3069e075c89684f900f60a9c669848f00ca015407180810f7a012a005ccb5000500262bf8a5a800f02c4001c003007e005c02b8015000e1a5400583af0662178409181f30026004405c8061218a2dfc67f806b010e00043518597001a002400785d500be322a007c06b002606e2006c03f0c5e17aa005c011002e000c01f800b002a35ec024400b8006002c00b80570251002e001801700ae003c00880150246004c003869500fe01ac41087cf00160f24004400b800600fc02f808e80130084006801a800b03348264003801200140018419075e000c04690bd0a5e018c7214005808200240028cc90002002c001852f08c200bc1ca400b80061062002c0030832000c01d8011001600f40208051000a12dc00390c509aa1f0c3f58d1100de021a002c0170006014c31b820501260014084822b011a14bc2308395005e0242001c003002200c41d782eb218a1adc23090410656076c28081e2806300c400b4003802e000c018c3cf010a00c2004c00b00120cc404680510072004401e803b0d2e00dc0218349221e27ba004c0110662005c02e800f007a010c01c8009079e021a02ec331002e0f3c04386a300220bec6848049800e021c01e804300720214020835505ce0c340338d10806f017401b862d007900de01b804880bb00dc02486290c4a001c3b5800e806f004401b80070c5600f201bc05d006e005a02ec453105900de1d68fab006d006e02e80271cfe006a02ec10b1b3a17e4576403f802e00541e78525007e048c0358525000e0174292803f008207dc01e405d8a4a048c0098007010e165c02b803f00c201740dc40659f1a3e5c2a08e8880bb17b4020404d87c20e72025c3e1093d011e29b858e8037155c00d40458ab2006a013c55b0035008e2b8801a804315b400d401d890e07e200ac2bf0041004e02e803b00ae005a008c01705be004c0078313010e0074036825900ea033c623884d0022331c025803f00361624038804d008a46bc69780150046009c0328e36808b1534021801580f20112008c01108ce12ac024401180d2001c31484390026003c189806d188e007412c8075019e1c3416f863b00ee15e404a91af061634bc0d8808d01820264297841900220bec11f4011808e0044041828b00290256009800f0e1a15e400e806d04b201d4067831302fe0b7c31d818102be15340d780c1012a025c04cd1290c2a420204bc08d0a5e05a46368d52812b199c30a855d2252132c1ef40778026003c00e806d04b201d438682df039a0dc417d81911aa501d60bf827280db0b7c009800f124201b4067801d02fe18ec03a84ab0cce01dc17d830a80ef30bc80b40758026003c16f843f003a1c3431d81910a5501b600e8013001e1c340bf863b02f2025c14a8d2d0c3a16b403b8577095210ba00ec63b0ee1004e16f8897210200742fe82df0c7619ac16f863b09523f648d7801300da0efa009c0130dc623a40c78bcf0135007603480070b320b7c84088970c8600740258077079e006c038807512be012200ec63b0ee2420416f88970bfa0072047c05118ea0122003c00717f1018e003806280f3001c03c4021800e0082046c00712ad0216003808480cb001c0324087800e2ff2041c007075101fe003856880eb001c5df4071800e416a035c007036901860038ab880bf001c71d405d800e387a029c00711b501460038bdc8093001c5d34047800e25da022c00713e101060038a6e807b001c56d4039800e2c8a013c00715dd008e0038a2e802b001c52e4011800e295a007c00717fd003625f801a800f003c233800f05be001c367800d1da2009c31a817f04a2005c25480111372073480b40118c6a096432983b8801f00f40118011001a003c00386cf002a011401c8ae9164a0d242f8870d208a157c11a8b008073008c007804517ea00e400a403d804600440078015008a0aa456e4023801a001c35d80828023003400386bb0106003400385e1075e029c03a400d8022001c367862f004600f4003862f001a009c00882c50d9e1aec19886e30ada010414885a118f20e52020c17b002100f6003862f001a009c00880170d9e178406a8b7f19fe083c2d780c6805b00a40498b7e801b005c02b8011058a011435d803d006e0124016800c807b0374008c017000e005434d803d021e037c0088f73101e3f441028040802300f4087820501be001c007869b002e00dc02884ef0dca3f4c0084041806e004201ec00f008a2fd40228015163a00e640d8042801f0104007803d000d003e0078045002e001c35d80570072039437288110fa22f8401d840d0856006c5bd833c80830c4c0034039879e005a017c23d1b21003e003864f0081001e0178007001e005c1989083000601c2017c00f01be001c091800f000e) (ReplayFast.packedGroup 4 0x3066e000c65a8003000a005c00080b10a4e21b436686c7216e14a433e8683002a2f5c09b88cb182e02fc5c0846101a600b40449185032a06bc0ba8033208a288c0118839091e01f400680351d6a329405d4001800a004c1178001000e002c0098a6b002e000c293800300121b32006c0110189002600285d1045e003c85e800d055a0022006c001000e3e042ea800d0011003e00285d1045e001c00c80010ba2003a00cc0030ba200143638bd700321964258865f118630bc103401980060014363867f092a123446f8659045200ac012808b18622b8c2c5400f801612341fc801d08023ddc7ba80a91ef1003600382ad1efd00262e8848d0002001c1fc801d080200240068f810baa3dfa006c001001e17540068eb6801f3ae4006c3650cd100260e080090baa365c6f8823d11f500260e08f9d1f163e4c6ca80591f323c4c73340058006003415a80091962081c0028c9f0006008c8968cb10d8e1a042468018801b034406680c90cb9002e7bf8211046e08ec8528ef121b63d92004c003225a003c004800b001a01cc6a14015800213e4009c86d00050026005800f0011004600482171a85002e00180cd01a2011c0038f7d056a07a47b580011962174c0058e451b2608e421088fa801b0034007ccb10005003606680d1008e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36387 : (runProg 6 (evenMask 217) (s36387,get4 s36387 0) p36387).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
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
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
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
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h48 h63 h64 h74 h76 h84 h90 h93 h94 h96 h99 h112 h116 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u35 := (R u99 Z1765 99)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u120 (R u96 Z3305 96) 120) 126)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s36387 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3825,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u90 Z895 90),(R Z5064 u84 84),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u99 Z1853 99),Z5855,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨Z2729,Z7010,Z2729,Z2729⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4248,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1102,Z5212,Z1102,Z1102⟩,⟨(R u7 Z1993 7),Z6276,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2956 121),(R Z7341 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z387,(R (R Z4770 u76 76) u93 93),Z387,Z387⟩,⟨Z1352,Z5458,Z1352,Z1352⟩,⟨(R u99 Z2230 99),Z6580,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3324,Z7552,Z3324,Z3324⟩⟩,⟨⟨(R Z678 u10 10),Z4927,(R Z678 u10 10),(R Z678 u10 10)⟩,⟨(R u65 Z1695 65),Z5693,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u63 Z2415 63),(R Z6829 u28 28),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3572,(R Z7740 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3873,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z943,(R (R Z5103 u84 84) u93 93),Z943,Z943⟩,⟨Z1895,Z5984,Z1895,Z1895⟩,⟨Z2772,(R Z7192 u28 28),Z2772,Z2772⟩⟩,⟨⟨Z291,(R Z4399 u93 93),Z291,Z291⟩,⟨(R u7 Z1137 7),Z5247,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2054 u48 48) u56 56),(R Z6344 u116 116),(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨(R u57 Z3022 57),(R Z7393 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u90 (R u74 Z483 74) 90),(R (R Z4818 u76 76) u93 93),(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,⟨Z1379,(R (R Z5490 u48 48) u112 112),Z1379,Z1379⟩,⟨(R Z2267 u48 48),Z6688,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3376,(R Z7591 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z719 7),Z4964,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1739,(R (R Z5732 u48 48) u112 112),Z1739,Z1739⟩,⟨(R u121 Z2538 121),Z6859,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3633,(R (R Z7768 u28 28) u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4052 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z983,(R Z5140 u84 84),Z983,Z983⟩,⟨Z1928,Z6056,Z1928,Z1928⟩,⟨(R u126 Z2818 126),(R Z7251 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4595 u48 48) u112 112),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1174 71),Z5272,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2117 121),Z6420,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7466 u116 116),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R Z4866 u76 76),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨(R Z1470 u61 61),(R Z5538 u93 93),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2310,(R Z6754 u28 28),Z2310,Z2310⟩,⟨Z3445,Z7623,Z3445,Z3445⟩⟩,⟨⟨Z758,Z4998,Z758,Z758⟩,⟨Z1762,(R (R Z5768 u48 48) u112 112),Z1762,Z1762⟩,⟨Z2586,Z6905,Z2586,Z2586⟩,⟨Z3710,(R Z7838 u116 116),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z163,(R Z4160 u84 84),Z163,Z163⟩,⟨(R Z1073 u93 93),(R Z5166 u84 84),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z1963,Z6200,Z1963,Z1963⟩,⟨(R u120 Z2920 120),Z7298,(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R u7 Z340 7),Z4716,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u120 Z1224 120),Z5301,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2173,Z6492,Z2173,Z2173⟩,⟨(R u126 Z3207 126),Z7506,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z621,(R Z4904 u84 84),Z621,Z621⟩,⟨(R u96 Z1637 96),(R (R (R Z5570 u48 48) u93 93) u112 112),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u62 Z2354 62),Z6800,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3501,(R Z7676 u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5029 u48 48) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1818,Z5809,Z1818,Z1818⟩,⟨Z2657,(R Z6961 u28 28),Z2657,Z2657⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3837,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u90 Z908 90),(R Z5068 u84 84),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1862,Z5886,Z1862,Z1862⟩,⟨(R Z2740 u61 61),Z7023,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨Z247,Z4328,Z247,Z247⟩,⟨Z1108,Z5218,Z1108,Z1108⟩,⟨(R u71 Z2012 71),Z6292,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2960 121),(R Z7357 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z4775 u76 76),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1360,(R (R Z5466 u48 48) u112 112),Z1360,Z1360⟩,⟨Z2238,(R Z6596 u116 116),Z2238,Z2238⟩,⟨Z3337,Z7561,Z3337,Z3337⟩⟩,⟨⟨(R u74 Z685 74),Z4931,(R u74 Z685 74),(R u74 Z685 74)⟩,⟨(R u65 Z1703 65),Z5711,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2448 u112 112) u127 127),(R Z6839 u28 28),(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,⟨Z3591,(R Z7745 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3877,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z964 u67 67) u84 84),(R (R Z5109 u84 84) u93 93),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1903,Z6000,Z1903,Z1903⟩,⟨(R u62 Z2789 62),Z7203,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z295,(R Z4416 u93 93),Z295,Z295⟩,⟨(R u7 Z1145 7),Z5256,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u120 Z2062 120),Z6360,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z3033 57),Z7417,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z493,(R (R Z4824 u76 76) u93 93),Z493,Z493⟩,⟨Z1390,Z5497,Z1390,Z1390⟩,⟨Z2282,Z6708,Z2282,Z2282⟩,⟨Z3384,(R (R Z7595 u28 28) u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z725 7),(R Z4970 u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1746,Z5738,Z1746,Z1746⟩,⟨(R u121 Z2547 121),Z6871,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3663,Z7783,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4092,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1027,(R Z5144 u84 84),Z1027,Z1027⟩,⟨Z1940,Z6080,Z1940,Z1940⟩,⟨(R u63 Z2839 63),(R Z7256 u28 28),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u71 Z325 71),Z4628,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1183,Z5279,Z1183,Z1183⟩,⟨(R u121 Z2125 121),Z6436,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3120 u122 122) u128 128),Z7478,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨Z551,(R (R (R Z4876 u48 48) u76 76) u112 112),Z551,Z551⟩,⟨(R u62 Z1509 62),(R Z5547 u93 93),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2320 u61 61),Z6764,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3456,Z7639,Z3456,Z3456⟩⟩,⟨⟨(R (R Z782 u32 32) u48 48),Z5007,(R (R Z782 u32 32) u48 48),(R (R Z782 u32 32) u48 48)⟩,⟨(R u99 Z1794 99),Z5774,(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R (R Z2608 u116 116) u122 122),Z6918,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3716,(R Z7851 u116 116),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z180,(R Z4167 u84 84),Z180,Z180⟩,⟨Z1077,(R (R (R Z5172 u48 48) u84 84) u112 112),Z1077,Z1077⟩,⟨Z1969,Z6224,Z1969,Z1969⟩,⟨(R (R u120 (R Z2929 u116 116) 120) u128 128),Z7309,(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4739 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1254 57),(R Z5425 u93 93),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2183 u122 122),Z6516,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u63 Z3230 63),Z7513,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z632,(R Z4910 u84 84),Z632,Z632⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z5577 u93 93),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R u62 Z2367 62),Z6807,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3519,(R Z7693 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z851 65),Z5034,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1832,(R (R Z5819 u48 48) u112 112),Z1832,Z1832⟩,⟨Z2668,Z6978,Z2668,Z2668⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3859,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z917,(R Z5091 u84 84),Z917,Z917⟩,⟨Z1874,Z5930,Z1874,Z1874⟩,⟨Z2755,(R Z7032 u116 116),Z2755,Z2755⟩⟩,⟨⟨Z267,(R (R Z4344 u48 48) u112 112),Z267,Z267⟩,⟨(R Z1123 u94 94),(R Z5225 u93 93),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2019 71),Z6308,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u121 Z2964 121) u122 122),Z7367,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4782 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1365 u28 28),Z5476,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2246,Z6628,Z2246,Z2246⟩,⟨Z3352,Z7572,Z3352,Z3352⟩⟩,⟨⟨(R u74 Z696 74),(R Z4952 u93 93),(R u74 Z696 74),(R u74 Z696 74)⟩,⟨Z1723,(R (R Z5718 u48 48) u112 112),Z1723,Z1723⟩,⟨(R (R Z2452 u112 112) u127 127),(R Z6844 u28 28),(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,⟨Z3596,(R Z7756 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3881,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z969 u67 67),(R Z5127 u84 84),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1920,Z6020,Z1920,Z1920⟩,⟨(R u126 Z2803 126),(R Z7217 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4528 u48 48) u112 112),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1158 71),(R (R Z5261 u48 48) u112 112),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u120 Z2075 120),Z6392,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u121 Z3048 121),(R Z7447 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z514,(R Z4850 u76 76),Z514,Z514⟩,⟨(R u96 (R u90 Z1421 90) 96),(R Z5524 u93 93),(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩,⟨(R Z2292 u76 76),Z6722,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3390,Z7606,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z740 71),(R Z4974 u93 93),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1752,(R (R Z5754 u48 48) u112 112),Z1752,Z1752⟩,⟨Z2556,(R Z6876 u116 116),Z2556,Z2556⟩,⟨Z3675,(R Z7806 u116 116),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4116,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1046,(R Z5151 u84 84),Z1046,Z1046⟩,⟨Z1951,Z6100,Z1951,Z1951⟩,⟨(R u120 Z2854 120),Z7268,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4652 u48 48) u112 112),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1206 u32 32) u56 56),Z5287,(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨Z2136,Z6452,Z2136,Z2136⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7490,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z599,(R (R (R Z4883 u48 48) u76 76) u112 112),Z599,Z599⟩,⟨Z1564,(R (R (R Z5559 u48 48) u93 93) u112 112),Z1564,Z1564⟩,⟨Z2330,Z6781,Z2330,Z2330⟩,⟨Z3471,(R Z7649 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R (R Z5014 u48 48) u112 112),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨(R u99 Z1802 99),(R (R Z5789 u48 48) u112 112),(R u99 Z1802 99),(R u99 Z1802 99)⟩,⟨Z2613,Z6923,Z2613,Z2613⟩,Z3735⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z4195,(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z1081,(R Z5178 u84 84),Z1081,Z1081⟩,⟨Z1974,Z6240,Z1974,Z1974⟩,⟨(R u57 Z2940 57),Z7320,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4751 u76 76) u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1276 121),Z5444,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2213 u35 35),Z6532,(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7522 u28 28),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z650 u93 93),(R (R (R Z4914 u48 48) u84 84) u112 112),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),Z5668,(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨(R u126 Z2384 126),Z6813,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3525,Z7708,Z3525,Z3525⟩⟩,⟨⟨Z859,(R (R Z5040 u48 48) u112 112),Z859,Z859⟩,⟨Z1836,Z5826,Z1836,Z1836⟩,⟨Z2675,(R Z6990 u116 116),Z2675,Z2675⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3863,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z938,(R Z5096 u84 84),Z938,Z938⟩,⟨Z1885,Z5968,Z1885,Z1885⟩,⟨Z2766,(R Z7178 u28 28),Z2766,Z2766⟩⟩,⟨⟨Z287,(R Z4380 u93 93),Z287,Z287⟩,⟨(R Z1128 u94 94),(R Z5229 u93 93),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2030,Z6328,Z2030,Z2030⟩,⟨Z3018,Z7384,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4806 u48 48) u76 76) u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1372,Z5482,Z1372,Z1372⟩,⟨Z2256,(R Z6668 u116 116),Z2256,Z2256⟩,⟨Z3359,Z7584,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z710 7),Z4958,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1732,Z5726,Z1732,Z1732⟩,⟨(R u57 Z2512 57),Z6850,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3611,(R (R Z7761 u28 28) u116 116),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z3996 u76 76) u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z976,(R Z5133 u84 84),Z976,Z976⟩,⟨Z1924,Z6040,Z1924,Z1924⟩,⟨(R u126 (R u120 Z2812 120) 126),Z7227,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R u7 Z315 7),Z4548,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1167 71),Z5266,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2089 57),Z6408,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3069 u127 127),(R Z7452 u28 28),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z532,(R (R (R Z4861 u48 48) u76 76) u112 112),Z532,Z532⟩,⟨Z1455,(R Z5534 u93 93),Z1455,Z1455⟩,⟨Z2297,Z6727,Z2297,Z2297⟩,⟨Z3428,Z7618,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z748 71),Z4992,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1757,Z5759,Z1757,Z1757⟩,⟨Z2576,(R Z6883 u116 116),Z2576,Z2576⟩,⟨Z3691,(R Z7813 u116 116),Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z152,(R Z4132 u84 84),Z152,Z152⟩,⟨Z1053,(R Z5157 u84 84),Z1053,Z1053⟩,⟨Z1956,Z6184,Z1956,Z1956⟩,⟨(R Z2877 u127 127),(R Z7281 u116 116),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4667 u48 48) u112 112),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u120 Z1212 120),(R (R Z5294 u48 48) u112 112),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2162 u10 10),Z6476,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R u62 Z3193 62),Z7497,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z609,(R Z4889 u76 76),Z609,Z609⟩,⟨(R Z1574 u32 32),(R Z5564 u93 93),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2345,Z6793,Z2345,Z2345⟩,⟨Z3489,(R Z7665 u116 116),Z3489,Z3489⟩⟩,⟨⟨(R u1 Z823 1),Z5019,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R (R Z5797 u48 48) u112 112),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2635,Z6947,Z2635,Z2635⟩,Z3750⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4224,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1090,(R Z5188 u84 84),Z1090,Z1090⟩,⟨(R u7 Z1981 7),(R Z6256 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2947 57),(R Z7333 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4758 u76 76) u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u90 (R u74 Z1322 74) 90),Z5450,(R u90 (R u74 Z1322 74) 90),(R u90 (R u74 Z1322 74) 90)⟩,⟨(R u99 Z2223 99),(R Z6560 u28 28),(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z3320,(R Z7537 u116 116),Z3320,Z3320⟩⟩,⟨⟨Z655,Z4922,Z655,Z655⟩,⟨(R u1 Z1678 1),(R (R Z5687 u48 48) u112 112),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2396 u112 112),Z6820,(R Z2396 u112 112),(R Z2396 u112 112)⟩,⟨Z3546,(R Z7736 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R Z885 u26 26),(R (R Z5059 u84 84) u93 93),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u99 Z1846 99),(R (R Z5841 u48 48) u112 112),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨Z2682,(R Z6996 u28 28),Z2682,Z2682⟩,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3830,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z897,(R Z5065 u84 84),Z897,Z897⟩,⟨Z1855,Z5858,Z1855,Z1855⟩,⟨Z2732,Z7012,Z2732,Z2732⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4313 u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1103,Z5214,Z1103,Z1103⟩,⟨(R u7 Z1997 7),Z6280,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2957 121),Z7347,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4772 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1353,Z5460,Z1353,Z1353⟩,⟨(R u99 Z2232 99),Z6584,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3325,Z7553,Z3325,Z3325⟩⟩,⟨⟨(R u74 Z679 74),Z4928,(R u74 Z679 74),(R u74 Z679 74)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5696,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u63 Z2417 63),Z6833,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3574,(R Z7742 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3874,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z956,(R (R Z5105 u84 84) u93 93),Z956,Z956⟩,⟨Z1897,Z5988,Z1897,Z1897⟩,⟨(R u62 Z2777 62),Z7193,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z292,(R Z4400 u93 93),Z292,Z292⟩,⟨(R u7 Z1139 7),Z5248,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2055 u48 48) u56 56),Z6348,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7399,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u90 (R u74 Z485 74) 90),(R (R (R (R Z4819 u48 48) u76 76) u93 93) u112 112),(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,⟨Z1384,(R (R Z5492 u48 48) u112 112),Z1384,Z1384⟩,⟨Z2270,Z6692,Z2270,Z2270⟩,⟨Z3378,(R Z7592 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z720 7),(R Z4967 u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1740,(R (R Z5733 u48 48) u112 112),Z1740,Z1740⟩,⟨(R u121 Z2541 121),(R Z6861 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3635,Z7770,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4064,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z986,(R (R (R Z5141 u48 48) u84 84) u112 112),Z986,Z986⟩,⟨Z1931,Z6060,Z1931,Z1931⟩,⟨Z2825,(R Z7253 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4596 u48 48) u112 112),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1175 71),Z5273,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2119 121),Z6425,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3097 u28 28) u64 64),Z7474,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R (R (R Z4869 u48 48) u76 76) u112 112),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R Z1471 u61 61),(R Z5540 u93 93),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2313,Z6758,Z2313,Z2313⟩,⟨Z3446,(R Z7625 u116 116),Z3446,Z3446⟩⟩,⟨⟨(R Z779 u32 32),Z5004,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1763,(R (R Z5769 u48 48) u112 112),Z1763,Z1763⟩,⟨Z2593,Z6906,Z2593,Z2593⟩,⟨Z3712,Z7839,Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z164,(R (R (R Z4161 u48 48) u84 84) u112 112),Z164,Z164⟩,⟨(R Z1074 u93 93),(R Z5167 u84 84),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z1965,Z6212,Z1965,Z1965⟩,⟨(R (R u120 (R Z2925 u116 116) 120) u128 128),Z7301,(R (R u120 (R Z2925 u116 116) 120) u128 128),(R (R u120 (R Z2925 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4733 u76 76) u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u120 (R u96 Z1228 96) 120),(R Z5420 u93 93),(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨(R u74 Z2175 74),(R Z6496 u28 28),(R u74 Z2175 74),(R u74 Z2175 74)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),Z7508,(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128)⟩⟩,⟨⟨Z623,(R Z4906 u84 84),Z623,Z623⟩,⟨(R u96 Z1638 96),(R Z5572 u93 93),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u62 Z2356 62),Z6802,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3503,(R Z7683 u116 116),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z845 65),Z5030,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1829,Z5812,Z1829,Z1829⟩,⟨(R u99 Z2658 99),Z6965,(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3840,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z909,(R Z5069 u84 84),Z909,Z909⟩,⟨(R Z1870 u116 116),Z5898,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R Z2741 u61 61),(R Z7025 u116 116),(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨Z259,Z4340,Z259,Z259⟩,⟨Z1114,Z5220,Z1114,Z1114⟩,⟨(R u71 Z2013 71),Z6296,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2961 121),(R Z7359 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R (R (R Z4777 u48 48) u76 76) u112 112),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R Z1362 u28 28),Z5471,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2242,Z6600,Z2242,Z2242⟩,⟨Z3339,(R Z7562 u116 116),Z3339,Z3339⟩⟩,⟨⟨(R u74 Z689 74),Z4932,(R u74 Z689 74),(R u74 Z689 74)⟩,⟨(R u65 Z1704 65),Z5712,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2449 u112 112),(R Z6840 u28 28),(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3593,(R (R Z7746 u28 28) u116 116),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3878,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z966 u67 67) u84 84),(R (R Z5110 u84 84) u93 93),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1905,Z6008,Z1905,Z1905⟩,⟨(R u62 Z2790 62),Z7204,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z296,(R (R Z4485 u48 48) u112 112),Z296,Z296⟩,⟨(R u7 Z1146 7),Z5258,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u120 Z2068 120),(R Z6364 u28 28),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u57 Z3034 57),Z7418,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z503,(R (R (R Z4842 u48 48) u76 76) u112 112),Z503,Z503⟩,⟨Z1391,(R Z5521 u93 93),Z1391,Z1391⟩,⟨(R Z2289 u112 112),(R Z6712 u116 116),(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨Z3385,(R Z7596 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z733 71),(R Z4971 u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1749,Z5739,Z1749,Z1749⟩,⟨(R u121 Z2548 121),(R Z6872 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3665,Z7784,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R (R Z4096 u48 48) u112 112),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1032,(R Z5146 u84 84),Z1032,Z1032⟩,⟨Z1942,Z6084,Z1942,Z1942⟩,⟨(R u63 Z2842 63),Z7259,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u71 Z326 71),Z4636,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1194,Z5283,Z1194,Z1194⟩,⟨(R u121 Z2126 121),Z6440,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3121 u116 116) u122 122),(R Z7481 u116 116),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨Z553,(R Z4878 u76 76),Z553,Z553⟩,⟨(R u62 Z1510 62),(R Z5549 u93 93),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2323,(R Z6769 u28 28),Z2323,Z2323⟩,⟨Z3458,(R Z7641 u116 116),Z3458,Z3458⟩⟩,⟨⟨(R (R Z783 u32 32) u48 48),Z5008,(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨(R u99 Z1796 99),Z5775,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R (R Z2610 u116 116) u122 122),Z6919,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3719⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R Z4168 u84 84),(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨Z1078,(R (R (R Z5173 u48 48) u84 84) u112 112),Z1078,Z1078⟩,⟨Z1971,(R Z6228 u116 116),Z1971,Z1971⟩,⟨(R (R u120 (R Z2930 u116 116) 120) u128 128),Z7311,(R (R u120 (R Z2930 u116 116) 120) u128 128),(R (R u120 (R Z2930 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4741 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5426 u93 93),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2189,Z6520,Z2189,Z2189⟩,⟨(R u63 Z3231 63),Z7516,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R Z646 u93 93),(R Z4911 u84 84),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R Z5656 u48 48) u112 112),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R u62 Z2368 62),(R Z6808 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3521,(R Z7694 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5036 u48 48) u112 112),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1833,(R (R Z5821 u48 48) u112 112),Z1833,Z1833⟩,⟨Z2669,(R Z6980 u116 116),Z2669,Z2669⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3860,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z919,(R Z5092 u84 84),Z919,Z919⟩,⟨Z1876,Z5942,Z1876,Z1876⟩,⟨Z2757,Z7173,Z2757,Z2757⟩⟩,⟨⟨Z268,Z4347,Z268,Z268⟩,⟨(R Z1124 u94 94),(R Z5226 u93 93),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z6312 u28 28),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7371,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4801 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1366 u28 28),Z5477,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2250,Z6656,Z2250,Z2250⟩,⟨Z3353,(R Z7576 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R Z702 u94 94),Z4954,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1724,Z5719,Z1724,Z1724⟩,⟨(R Z2453 u127 127),(R Z6845 u28 28),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3608,(R (R Z7757 u28 28) u116 116),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3882,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z971,(R Z5128 u84 84),Z971,Z971⟩,⟨Z1921,(R Z6024 u116 116),Z1921,Z1921⟩,⟨(R u126 Z2806 126),Z7221,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z305 7),Z4532,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1161 71),Z5262,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2078 u112 112),(R Z6396 u116 116),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u121 Z3058 121),(R Z7449 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z515,(R (R (R Z4852 u48 48) u76 76) u112 112),Z515,Z515⟩,⟨(R u90 Z1424 90),(R (R (R Z5525 u48 48) u93 93) u112 112),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R (R Z2293 u76 76) u112 112),Z6723,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3422,Z7607,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z742 71),(R Z4975 u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1753,Z5755,Z1753,Z1753⟩,⟨Z2560,Z6878,Z2560,Z2560⟩,⟨Z3677,Z7808,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4121 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1047,(R Z5152 u84 84),Z1047,Z1047⟩,⟨Z1952,Z6172,Z1952,Z1952⟩,⟨(R u120 Z2855 120),Z7278,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z4655 u48 48) u112 112),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R (R Z1207 u32 32) u56 56),Z5288,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2157,(R Z6456 u28 28),Z2157,Z2157⟩,⟨(R u62 Z3189 62),(R Z7491 u28 28),(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨Z603,(R (R (R Z4884 u48 48) u76 76) u112 112),Z603,Z603⟩,⟨Z1565,(R Z5560 u93 93),Z1565,Z1565⟩,⟨Z2336,(R Z6783 u28 28),Z2336,Z2336⟩,⟨Z3472,(R (R Z7650 u28 28) u116 116),Z3472,Z3472⟩⟩,⟨⟨Z811,Z5015,Z811,Z811⟩,⟨(R u99 Z1805 99),Z5792,(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨Z2617,Z6926,Z2617,Z2617⟩,Z3737⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R Z4197 u93 93),(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨Z1082,(R Z5179 u84 84),Z1082,Z1082⟩,⟨Z1975,Z6244,Z1975,Z1975⟩,⟨(R u57 Z2941 57),(R Z7322 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4754 u76 76) u84 84) u93 93),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1277 121),Z5445,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u99 Z2217 99),(R Z6536 u28 28),(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z3317,(R Z7525 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R Z651 u93 93),(R Z4915 u84 84),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1659,(R (R Z5673 u48 48) u112 112),Z1659,Z1659⟩,⟨(R u126 Z2391 126),Z6814,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3528,Z7719,Z3528,Z3528⟩⟩,⟨⟨Z864,Z5043,Z864,Z864⟩,⟨Z1837,Z5828,Z1837,Z1837⟩,⟨Z2676,(R Z6992 u28 28),Z2676,Z2676⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3864,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z940,(R Z5097 u84 84),Z940,Z940⟩,⟨Z1888,Z5972,Z1888,Z1888⟩,⟨Z2767,Z7179,Z2767,Z2767⟩⟩,⟨⟨Z288,(R Z4384 u93 93),Z288,Z288⟩,⟨Z1129,(R Z5230 u93 93),Z1129,Z1129⟩,⟨Z2031,Z6332,Z2031,Z2031⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7385,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u90 (R u74 Z472 74) 90),(R Z4811 u76 76),(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,⟨Z1373,Z5486,Z1373,Z1373⟩,⟨Z2257,Z6672,Z2257,Z2257⟩,⟨Z3372,(R Z7586 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4959 u48 48) u112 112),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1734,Z5727,Z1734,Z1734⟩,⟨(R u57 Z2516 57),(R Z6854 u116 116),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3613,(R (R Z7764 u28 28) u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4023 u48 48) u76 76) u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z977,(R Z5136 u84 84),Z977,Z977⟩,⟨Z1925,Z6044,Z1925,Z1925⟩,⟨(R u126 (R u120 Z2813 120) 126),Z7232,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4564 u48 48) u112 112),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1169 71),Z5268,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2095 57),(R Z6409 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3071,Z7455,Z3071,Z3071⟩⟩,⟨⟨Z535,(R Z4862 u76 76),Z535,Z535⟩,⟨Z1461,(R (R (R Z5535 u48 48) u93 93) u112 112),Z1461,Z1461⟩,⟨Z2299,Z6748,Z2299,Z2299⟩,⟨Z3430,Z7619,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z749 71),Z4994,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1759,(R (R Z5761 u48 48) u112 112),Z1759,Z1759⟩,⟨Z2581,Z6901,Z2581,Z2581⟩,⟨Z3692,(R Z7817 u116 116),Z3692,Z3692⟩⟩⟩,⟨⟨⟨Z158,(R (R Z4136 u84 84) u93 93),Z158,Z158⟩,⟨Z1056,(R (R (R Z5158 u48 48) u84 84) u112 112),Z1056,Z1056⟩,⟨Z1957,Z6188,Z1957,Z1957⟩,⟨(R u120 Z2907 120),Z7282,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4668 u48 48) u112 112),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u120 (R u96 Z1217 96) 120),(R (R Z5296 u48 48) u112 112),(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨(R u74 Z2166 74),Z6480,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7499 u116 116),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z615,(R Z4890 u76 76),Z615,Z615⟩,⟨(R u96 Z1584 96),(R (R (R Z5566 u48 48) u93 93) u112 112),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2346,Z6795,Z2346,Z2346⟩,⟨Z3491,Z7673,Z3491,Z3491⟩⟩,⟨⟨(R u1 Z828 1),Z5021,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u99 (R Z1815 u67 67) 99),(R (R Z5798 u48 48) u112 112),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R u99 Z2651 99),Z6953,(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3752⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4228 u48 48) u112 112),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1097,(R Z5208 u93 93),Z1097,Z1097⟩,⟨(R u7 Z1986 7),Z6260,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7334,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R (R Z4761 u48 48) u76 76) u84 84) u112 112),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u90 (R u74 Z1328 74) 90),Z5454,(R u90 (R u74 Z1328 74) 90),(R u90 (R u74 Z1328 74) 90)⟩,⟨(R u99 Z2224 99),(R (R Z6564 u28 28) u116 116),(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨Z3321,Z7540,Z3321,Z3321⟩⟩,⟨⟨Z656,(R Z4923 u93 93),Z656,Z656⟩,⟨(R u99 (R u65 Z1689 65) 99),(R (R Z5688 u48 48) u112 112),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2401,Z6823,Z2401,Z2401⟩,⟨Z3547,(R Z7737 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z887,(R Z5061 u84 84),Z887,Z887⟩,⟨(R u99 Z1848 99),(R (R Z5843 u48 48) u112 112),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2686,(R (R Z6999 u28 28) u116 116),Z2686,Z2686⟩,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3833,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u90 Z899 90),(R (R (R Z5066 u48 48) u84 84) u112 112),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1857,Z5874,Z1857,Z1857⟩,⟨Z2735,(R Z7014 u116 116),Z2735,Z2735⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4316 u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1105,(R (R Z5215 u48 48) u112 112),Z1105,Z1105⟩,⟨(R u71 Z2007 71),Z6284,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2958 121),(R Z7354 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4773 u76 76),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1358,Z5462,Z1358,Z1358⟩,⟨(R u99 Z2233 99),Z6588,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3326,(R Z7555 u116 116),Z3326,Z3326⟩⟩,⟨⟨Z680,Z4929,Z680,Z680⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5700,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R Z2423 u48 48),Z6835,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3579,(R Z7743 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3875,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z958,(R (R Z5107 u84 84) u93 93),Z958,Z958⟩,⟨Z1899,(R Z5992 u28 28),Z1899,Z1899⟩,⟨(R u62 Z2780 62),Z7196,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z293,(R Z4405 u93 93),Z293,Z293⟩,⟨(R u7 Z1141 7),Z5249,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2056 u48 48) u56 56),Z6352,(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7405,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u90 (R u74 Z486 74) 90),(R (R Z4820 u76 76) u93 93),(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,⟨Z1388,Z5494,Z1388,Z1388⟩,⟨Z2271,Z6700,Z2271,Z2271⟩,⟨Z3380,(R Z7593 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u7 Z722 7),(R Z4968 u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1741,(R (R Z5734 u48 48) u112 112),Z1741,Z1741⟩,⟨(R u121 Z2542 121),Z6869,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3641,Z7772,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z4068 u93 93),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z989,(R Z5142 u84 84),Z989,Z989⟩,⟨Z1937,(R Z6064 u28 28),Z1937,Z1937⟩,⟨(R u63 Z2836 63),(R Z7254 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4624 u48 48) u112 112),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1177,Z5275,Z1177,Z1177⟩,⟨(R u121 Z2121 121),Z6428,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),Z7476,(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R (R Z544 u67 67) u76 76),(R Z4871 u76 76),(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨(R Z1472 u61 61),(R (R (R Z5544 u48 48) u93 93) u112 112),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R Z2316 u61 61),Z6760,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3447,(R Z7628 u116 116),Z3447,Z3447⟩⟩,⟨⟨(R Z780 u48 48),(R (R Z5005 u48 48) u112 112),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1764,(R (R Z5770 u48 48) u112 112),Z1764,Z1764⟩,⟨Z2605,(R Z6907 u28 28),Z2605,Z2605⟩,⟨Z3713,(R Z7844 u116 116),Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z165,(R (R (R Z4163 u48 48) u84 84) u112 112),Z165,Z165⟩,⟨(R Z1075 u93 93),(R Z5168 u84 84),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z1966,Z6216,Z1966,Z1966⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z7307,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4734 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1235,(R Z5423 u93 93),Z1235,Z1235⟩,⟨(R u74 Z2177 74),Z6500,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R u63 Z3228 63),(R Z7510 u116 116),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z625,(R (R Z4907 u84 84) u93 93),Z625,Z625⟩,⟨(R u96 Z1640 96),(R Z5573 u93 93),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u62 Z2358 62),(R Z6804 u116 116),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3505,(R Z7688 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z847 65),Z5031,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1830,(R (R Z5817 u48 48) u112 112),Z1830,Z1830⟩,⟨(R u99 Z2659 99),(R Z6972 u28 28),(R u99 Z2659 99),(R u99 Z2659 99)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3854,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u90 Z910 90),(R Z5071 u84 84),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1871,Z5910,Z1871,Z1871⟩,⟨(R Z2744 u61 61),Z7026,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨Z263,(R (R Z4341 u48 48) u112 112),Z263,Z263⟩,⟨Z1118,(R Z5223 u93 93),Z1118,Z1118⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6300,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u121 Z2962 121),(R (R Z7360 u28 28) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R Z4778 u76 76),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R Z1363 u28 28),Z5473,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2244,Z6608,Z2244,Z2244⟩,⟨Z3341,Z7563,Z3341,Z3341⟩⟩,⟨⟨(R u74 Z691 74),Z4933,(R u74 Z691 74),(R u74 Z691 74)⟩,⟨Z1712,Z5713,Z1712,Z1712⟩,⟨(R (R Z2450 u112 112) u127 127),(R Z6842 u28 28),(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,⟨Z3594,(R Z7754 u28 28),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3879,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R (R Z967 u67 67) u84 84),(R (R Z5111 u84 84) u93 93),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1914,Z6012,Z1914,Z1914⟩,⟨(R u62 Z2792 62),Z7209,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z297,(R (R Z4488 u48 48) u112 112),Z297,Z297⟩,⟨(R u7 Z1148 7),Z5259,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2069,Z6368,Z2069,Z2069⟩,⟨(R u121 Z3046 121),Z7428,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z509,(R Z4844 u76 76),Z509,Z509⟩,⟨Z1392,(R Z5522 u93 93),Z1392,Z1392⟩,⟨(R (R Z2290 u76 76) u112 112),Z6715,(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,⟨Z3386,Z7599,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4972 u48 48) u93 93) u112 112),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1750,Z5741,Z1750,Z1750⟩,⟨(R u121 Z2550 121),Z6873,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3666,(R Z7785 u116 116),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4100,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1038,(R Z5149 u84 84),Z1038,Z1038⟩,⟨Z1949,Z6092,Z1949,Z1949⟩,⟨(R Z2848 u56 56),Z7262,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z330 71),Z4644,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1203 u32 32),(R (R Z5285 u48 48) u112 112),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 Z2128 121),(R Z6444 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),(R Z7484 u116 116),(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z555,(R Z4879 u76 76),Z555,Z555⟩,⟨(R u62 Z1520 62),(R (R (R Z5552 u48 48) u93 93) u112 112),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2325,Z6773,Z2325,Z2325⟩,⟨Z3469,(R Z7643 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u96 Z787 96),Z5010,(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R u99 Z1797 99),Z5777,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R Z2611 u122 122),Z6920,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3732⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R Z4172 u84 84),(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨Z1079,(R (R (R Z5174 u48 48) u84 84) u112 112),Z1079,Z1079⟩,⟨Z1972,Z6232,Z1972,Z1972⟩,⟨(R u57 Z2936 57),Z7314,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4744 u48 48) u76 76) u112 112),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5427 u93 93),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2196,Z6524,Z2196,Z2196⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7518,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z647,(R Z4912 u84 84),Z647,Z647⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),Z5664,(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨(R u126 Z2380 126),Z6810,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3522,(R (R Z7695 u28 28) u116 116),Z3522,Z3522⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5037 u48 48) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1834,Z5823,Z1834,Z1834⟩,⟨Z2670,Z6986,Z2670,Z2670⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3861,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z922,(R Z5094 u84 84),Z922,Z922⟩,⟨Z1877,Z5956,Z1877,Z1877⟩,⟨Z2761,Z7174,Z2761,Z2761⟩⟩,⟨⟨Z269,Z4348,Z269,Z269⟩,⟨(R Z1126 u94 94),(R Z5227 u93 93),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6316,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7375 u116 116),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4802 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1368,Z5479,Z1368,Z1368⟩,⟨Z2251,Z6660,Z2251,Z2251⟩,⟨Z3355,(R Z7578 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z705,Z4955,Z705,Z705⟩,⟨Z1726,Z5723,Z1726,Z1726⟩,⟨Z2507,(R (R Z6846 u28 28) u116 116),Z2507,Z2507⟩,⟨Z3609,(R Z7759 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3883,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z973,(R (R (R Z5131 u48 48) u84 84) u112 112),Z973,Z973⟩,⟨Z1922,Z6028,Z1922,Z1922⟩,⟨(R u126 Z2807 126),Z7223,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z309 7),Z4539,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1163 71),Z5263,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2083,Z6400,Z2083,Z2083⟩,⟨(R u121 Z3059 121),(R Z7450 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z518,(R Z4854 u76 76),Z518,Z518⟩,⟨(R u96 Z1427 96),(R Z5526 u93 93),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R (R Z2294 u76 76) u112 112),Z6725,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3425,Z7608,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z745 71),(R Z4977 u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1754,Z5756,Z1754,Z1754⟩,⟨Z2561,(R Z6879 u116 116),Z2561,Z2561⟩,⟨Z3689,(R Z7810 u116 116),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4123 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1048,(R Z5153 u84 84),Z1048,Z1048⟩,⟨Z1954,Z6176,Z1954,Z1954⟩,⟨(R u120 Z2857 120),Z7279,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨Z334,(R (R Z4660 u48 48) u112 112),Z334,Z334⟩,⟨(R (R Z1208 u32 32) u56 56),(R (R Z5292 u48 48) u112 112),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R Z2159 u10 10),Z6460,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R u62 Z3191 62),Z7492,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z605,(R (R (R Z4885 u48 48) u76 76) u112 112),Z605,Z605⟩,⟨(R u63 Z1566 63),(R Z5561 u93 93),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2342,Z6787,Z2342,Z2342⟩,⟨Z3475,Z7654,Z3475,Z3475⟩⟩,⟨⟨(R u1 Z814 1),Z5016,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u99 Z1808 99),Z5794,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨Z2620,Z6937,Z2620,Z2620⟩,Z3738⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z4200 u93 93),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1086,(R Z5181 u84 84),Z1086,Z1086⟩,⟨Z1976,Z6248,Z1976,Z1976⟩,⟨(R u57 Z2945 57),Z7326,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4756 u76 76) u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u90 Z1316 90),(R (R Z5447 u48 48) u112 112),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u99 Z2220 99),(R Z6548 u28 28),(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨Z3318,(R (R Z7529 u28 28) u116 116),Z3318,Z3318⟩⟩,⟨⟨Z652,(R Z4916 u84 84),Z652,Z652⟩,⟨(R u1 Z1666 1),(R (R Z5680 u48 48) u112 112),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2393 126),(R Z6816 u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3531,(R Z7733 u28 28),Z3531,Z3531⟩⟩,⟨⟨Z871,Z5045,Z871,Z871⟩,⟨Z1838,(R (R Z5838 u48 48) u112 112),Z1838,Z1838⟩,⟨Z2680,(R Z6993 u28 28),Z2680,Z2680⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3866,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z941,(R Z5098 u84 84),Z941,Z941⟩,⟨Z1893,Z5976,Z1893,Z1893⟩,⟨Z2769,Z7182,Z2769,Z2769⟩⟩,⟨⟨Z289,(R Z4392 u93 93),Z289,Z289⟩,⟨(R u7 Z1132 7),(R Z5231 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2052 u48 48),Z6336,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z3020 57),(R Z7386 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u74 Z473 74),(R (R Z4814 u76 76) u93 93),(R u74 Z473 74),(R u74 Z473 74)⟩,⟨Z1376,(R (R Z5488 u48 48) u112 112),Z1376,Z1376⟩,⟨Z2258,Z6680,Z2258,Z2258⟩,⟨Z3373,(R Z7588 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z714 7),Z4960,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1735,Z5728,Z1735,Z1735⟩,⟨(R u57 Z2518 57),Z6857,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3620,(R (R Z7766 u28 28) u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4024 u48 48) u76 76) u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z980,(R Z5138 u84 84),Z980,Z980⟩,⟨Z1926,Z6048,Z1926,Z1926⟩,⟨(R u126 Z2815 126),(R Z7236 u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z317 7),Z4575,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1171 71),(R (R Z5270 u48 48) u112 112),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2112 121),(R Z6412 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z3092 u64 64),Z7463,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z538,(R Z4863 u76 76),Z538,Z538⟩,⟨Z1464,(R Z5536 u93 93),Z1464,Z1464⟩,⟨Z2304,Z6749,Z2304,Z2304⟩,⟨Z3441,Z7620,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4995 u48 48) u112 112),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1760,Z5764,Z1760,Z1760⟩,⟨Z2582,Z6903,Z2582,Z2582⟩,⟨Z3696,Z7833,Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z161,(R Z4147 u84 84),Z161,Z161⟩,⟨(R Z1070 u93 93),(R Z5163 u84 84),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1961,Z6192,Z1961,Z1961⟩,⟨(R u120 Z2908 120),(R Z7288 u116 116),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u7 Z338 7),Z4676,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u96 Z1222 96),Z5298,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2167,Z6484,Z2167,Z2167⟩,⟨(R u126 Z3197 126),Z7501,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z618,(R Z4892 u76 76),Z618,Z618⟩,⟨(R u96 Z1585 96),(R (R (R Z5567 u48 48) u93 93) u112 112),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2347,(R Z6796 u28 28),Z2347,Z2347⟩,⟨Z3498,Z7674,Z3498,Z3498⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z5022 u48 48) u112 112),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u99 (R Z1816 u67 67) 99),(R (R Z5800 u48 48) u112 112),(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨(R u99 Z2655 99),Z6955,(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z3754⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4232,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1098,Z5210,Z1098,Z1098⟩,⟨(R u7 Z1987 7),Z6264,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2954 121),Z7337,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4762 u76 76) u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5456,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u99 Z2226 99),(R Z6568 u28 28),(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3322,Z7542,Z3322,Z3322⟩⟩,⟨⟨Z660,Z4925,Z660,Z660⟩,⟨(R u65 Z1692 65),(R (R Z5689 u48 48) u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2412,Z6825,Z2412,Z2412⟩,⟨Z3548,(R Z7738 u28 28),Z3548,Z3548⟩⟩,⟨⟨(R Z888 u26 26),(R Z5062 u84 84),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u99 Z1849 99),(R (R Z5845 u48 48) u112 112),(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨Z2719,Z7003,Z2719,Z2719⟩,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3835,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u90 Z907 90),(R Z5067 u84 84),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1859,Z5878,Z1859,Z1859⟩,⟨Z2738,Z7022,Z2738,Z2738⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4327,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1106,Z5216,Z1106,Z1106⟩,⟨(R u99 (R u71 Z2010 71) 99),(R Z6288 u116 116),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u121 Z2959 121),(R Z7356 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4774 u76 76),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1359,Z5464,Z1359,Z1359⟩,⟨(R u99 Z2235 99),Z6592,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z3331,(R Z7559 u116 116),Z3331,Z3331⟩⟩,⟨⟨(R u74 Z683 74),(R (R Z4930 u48 48) u112 112),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R (R Z5710 u48 48) u112 112),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2440,(R Z6837 u116 116),Z2440,Z2440⟩,⟨Z3589,(R Z7744 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3876,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z961,(R (R (R (R Z5108 u48 48) u84 84) u93 93) u112 112),Z961,Z961⟩,⟨Z1902,Z5996,Z1902,Z1902⟩,⟨(R u62 Z2781 62),Z7202,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z294,(R Z4408 u93 93),Z294,Z294⟩,⟨(R u7 Z1143 7),(R (R Z5251 u48 48) u112 112),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u120 Z2059 120),Z6356,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7413 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R (R u74 Z488 74) u76 76),(R (R Z4822 u76 76) u93 93),(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨Z1389,Z5495,Z1389,Z1389⟩,⟨Z2276,(R Z6704 u116 116),Z2276,Z2276⟩,⟨Z3382,(R Z7594 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z723 7),(R Z4969 u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1744,(R (R Z5736 u48 48) u112 112),Z1744,Z1744⟩,⟨(R u121 Z2544 121),Z6870,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3661,Z7782,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4080,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1023,(R Z5143 u84 84),Z1023,Z1023⟩,⟨Z1939,Z6068,Z1939,Z1939⟩,⟨Z2837,(R (R Z7255 u28 28) u116 116),Z2837,Z2837⟩⟩,⟨⟨(R u71 Z324 71),Z4627,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1182,(R (R Z5278 u48 48) u112 112),Z1182,Z1182⟩,⟨(R u121 Z2123 121),Z6432,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),(R Z7477 u116 116),(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R Z545 u67 67),(R Z4872 u76 76),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R Z1473 u61 61),(R Z5546 u93 93),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R Z2318 u61 61),(R Z6762 u116 116),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3449,Z7637,Z3449,Z3449⟩⟩,⟨⟨(R (R Z781 u32 32) u48 48),Z5006,(R (R Z781 u32 32) u48 48),(R (R Z781 u32 32) u48 48)⟩,⟨(R u99 Z1793 99),(R (R Z5772 u48 48) u112 112),(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨(R (R Z2607 u116 116) u122 122),Z6911,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3715,(R Z7849 u116 116),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z166,(R (R (R Z4164 u48 48) u84 84) u112 112),Z166,Z166⟩,⟨Z1076,(R Z5170 u84 84),Z1076,Z1076⟩,⟨Z1968,Z6220,Z1968,Z1968⟩,⟨(R (R u120 Z2928 120) u128 128),Z7308,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4737 u76 76) u93 93),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1248 57),(R (R (R Z5424 u48 48) u93 93) u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u74 Z2180 74),Z6512,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R u63 Z3229 63),(R Z7512 u28 28),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z629,(R Z4909 u84 84),Z629,Z629⟩,⟨(R u96 Z1649 96),(R Z5575 u93 93),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u62 Z2365 62),Z6806,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3517,(R Z7691 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u65 Z849 65),Z5032,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1831,(R (R Z5818 u48 48) u112 112),Z1831,Z1831⟩,⟨(R Z2661 u116 116),Z6976,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3858,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z913 u84 84),(R (R Z5088 u84 84) u93 93),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1873,Z5918,Z1873,Z1873⟩,⟨Z2748,(R Z7029 u116 116),Z2748,Z2748⟩⟩,⟨⟨Z266,(R (R Z4343 u48 48) u112 112),Z266,Z266⟩,⟨Z1121,(R Z5224 u93 93),Z1121,Z1121⟩,⟨(R u71 Z2018 71),Z6304,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2963 121),Z7364,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R Z4780 u76 76),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R Z1364 u28 28),(R (R Z5474 u48 48) u112 112),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2245,Z6620,Z2245,Z2245⟩,⟨Z3351,(R Z7568 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z693,Z4935,Z693,Z693⟩,⟨Z1720,Z5715,Z1720,Z1720⟩,⟨(R (R Z2451 u112 112) u127 127),(R Z6843 u28 28),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3595,(R Z7755 u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z35,Z3880,Z35,Z35⟩,⟨(R (R Z968 u67 67) u84 84),(R (R Z5113 u84 84) u93 93),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1919,Z6016,Z1919,Z1919⟩,⟨(R u126 (R u120 Z2800 120) 126),Z7215,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨Z298,Z4524,Z298,Z298⟩,⟨(R u7 Z1149 7),Z5260,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u120 Z2072 120),Z6380,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 Z3047 121),Z7438,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z512,(R Z4847 u76 76),Z512,Z512⟩,⟨Z1393,(R Z5523 u93 93),Z1393,Z1393⟩,⟨(R (R Z2291 u76 76) u112 112),Z6719,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3388,(R Z7603 u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z739 71),(R Z4973 u93 93),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1751,Z5748,Z1751,Z1751⟩,⟨(R u121 Z2551 121),Z6874,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3670,Z7786,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4108,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1044,(R (R (R Z5150 u48 48) u84 84) u112 112),Z1044,Z1044⟩,⟨Z1950,(R Z6096 u116 116),Z1950,Z1950⟩,⟨(R u120 Z2852 120),Z7266,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4651 u48 48) u112 112),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1205 u56 56),Z5286,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2131,Z6448,Z2131,Z2131⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7489,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z564,(R Z4881 u76 76),Z564,Z564⟩,⟨Z1553,(R Z5557 u93 93),Z1553,Z1553⟩,⟨Z2326,Z6775,Z2326,Z2326⟩,⟨Z3470,(R Z7646 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u96 Z798 96),Z5013,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R u99 Z1799 99),Z5781,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z6922 u28 28),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,Z3733⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R Z4176 u84 84),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z1080,(R (R (R Z5176 u48 48) u84 84) u112 112),Z1080,Z1080⟩,⟨Z1973,Z6236,Z1973,Z1973⟩,⟨(R u57 Z2939 57),(R Z7318 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4749 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5429 u93 93),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2212,(R Z6528 u116 116),Z2212,Z2212⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7520 u116 116),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z649 u93 93),(R Z4913 u84 84),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R Z5665 u48 48) u112 112),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨(R u126 Z2382 126),Z6812,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3524,Z7699,Z3524,Z3524⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5038 u48 48) u112 112),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1835,Z5824,Z1835,Z1835⟩,⟨Z2674,Z6988,Z2674,Z2674⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3862,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z926,(R (R (R Z5095 u48 48) u84 84) u112 112),Z926,Z926⟩,⟨Z1879,Z5964,Z1879,Z1879⟩,⟨Z2764,Z7176,Z2764,Z2764⟩⟩,⟨⟨Z270,Z4356,Z270,Z270⟩,⟨(R Z1127 u94 94),(R (R (R Z5228 u48 48) u93 93) u112 112),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2023 71),Z6320,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7383,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4805 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1370,(R (R Z5481 u48 48) u112 112),Z1370,Z1370⟩,⟨Z2252,Z6664,Z2252,Z2252⟩,⟨Z3357,Z7582,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z707 7),Z4956,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1729,(R (R Z5725 u48 48) u112 112),Z1729,Z1729⟩,⟨(R u57 Z2509 57),(R Z6847 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3610,(R Z7760 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3898,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z974,(R Z5132 u84 84),Z974,Z974⟩,⟨Z1923,Z6036,Z1923,Z1923⟩,⟨(R u126 (R u120 Z2809 120) 126),Z7224,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u7 Z314 7),Z4540,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1165 71),Z5264,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2086 57),Z6404,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3060 121),(R (R Z7451 u28 28) u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z519,(R Z4857 u76 76),Z519,Z519⟩,⟨(R u96 (R u90 Z1433 90) 96),(R Z5528 u93 93),(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,⟨Z2295,Z6726,Z2295,Z2295⟩,⟨Z3427,(R Z7610 u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z746 71),Z4991,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1755,Z5757,Z1755,Z1755⟩,⟨Z2566,Z6880,Z2566,Z2566⟩,⟨Z3690,Z7812,Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z141,(R Z4124 u84 84),Z141,Z141⟩,⟨Z1049,(R Z5155 u84 84),Z1049,Z1049⟩,⟨Z1955,Z6180,Z1955,Z1955⟩,⟨(R u120 Z2858 120),Z7280,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4665 u48 48) u112 112),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u96 Z1210 96),(R (R Z5293 u48 48) u112 112),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R Z2161 u10 10),Z6472,(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨(R u62 Z3192 62),Z7495,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z606,(R (R (R Z4887 u48 48) u76 76) u112 112),Z606,Z606⟩,⟨(R u63 Z1569 63),(R Z5562 u93 93),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2344,Z6789,Z2344,Z2344⟩,⟨Z3488,Z7661,Z3488,Z3488⟩⟩,⟨⟨(R u1 Z817 1),Z5017,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u99 (R Z1813 u67 67) 99),(R (R Z5796 u48 48) u112 112),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨Z2622,Z6940,Z2622,Z2622⟩,Z3739⟩⟩,⟨⟨⟨Z194,Z4221,Z194,Z194⟩,⟨Z1088,(R Z5185 u84 84),Z1088,Z1088⟩,⟨Z1977,Z6252,Z1977,Z1977⟩,⟨(R u57 Z2946 57),Z7332,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4757 u76 76) u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u90 (R u74 Z1317 74) 90),Z5448,(R u90 (R u74 Z1317 74) 90),(R u90 (R u74 Z1317 74) 90)⟩,⟨Z2222,(R Z6552 u28 28),Z2222,Z2222⟩,⟨Z3319,Z7533,Z3319,Z3319⟩⟩,⟨⟨Z654,(R Z4919 u84 84),Z654,Z654⟩,⟨(R u1 Z1677 1),Z5683,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u126 Z2394 126),Z6818,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3545,(R Z7735 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z877,(R Z5058 u84 84),Z877,Z877⟩,⟨(R u99 Z1845 99),(R (R Z5839 u48 48) u112 112),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2681,(R Z6995 u28 28),Z2681,Z2681⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3868,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z942,(R Z5100 u84 84),Z942,Z942⟩,⟨Z1894,Z5980,Z1894,Z1894⟩,⟨Z2770,Z7185,Z2770,Z2770⟩⟩,⟨⟨Z290,(R (R (R Z4396 u48 48) u93 93) u112 112),Z290,Z290⟩,⟨(R u7 Z1135 7),(R Z5233 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2053 u56 56),Z6340,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z3021 57),(R Z7390 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u90 (R u74 Z476 74) 90),(R (R Z4817 u76 76) u93 93),(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,⟨Z1377,(R (R Z5489 u48 48) u112 112),Z1377,Z1377⟩,⟨Z2262,(R Z6684 u116 116),Z2262,Z2262⟩,⟨Z3375,(R Z7589 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z716 7),Z4962,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1738,Z5730,Z1738,Z1738⟩,⟨(R u121 Z2535 121),Z6858,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3632,(R Z7767 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z4051 u84 84),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z982,(R Z5139 u84 84),Z982,Z982⟩,⟨Z1927,Z6052,Z1927,Z1927⟩,⟨(R u126 Z2816 126),Z7242,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4593 u48 48) u112 112),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1172 71),Z5271,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2115 121),Z6416,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7464,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R Z4864 u76 76),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R Z1469 u61 61),(R Z5537 u93 93),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2308,Z6752,Z2308,Z2308⟩,⟨Z3443,(R Z7621 u116 116),Z3443,Z3443⟩⟩,⟨⟨Z754,Z4996,Z754,Z754⟩,⟨Z1761,Z5766,Z1761,Z1761⟩,⟨Z2585,Z6904,Z2585,Z2585⟩,⟨Z3708,Z7837,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z162,(R Z4148 u84 84),Z162,Z162⟩,⟨Z1072,(R (R (R Z5165 u48 48) u84 84) u112 112),Z1072,Z1072⟩,⟨Z1962,(R Z6196 u28 28),Z1962,Z1962⟩,⟨(R u120 Z2914 120),Z7289,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u7 Z339 7),Z4680,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u120 (R u96 Z1223 96) 120),Z5299,(R u120 (R u96 Z1223 96) 120),(R u120 (R u96 Z1223 96) 120)⟩,⟨(R u74 Z2169 74),(R Z6488 u116 116),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R u126 Z3198 126),Z7503,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z620,(R Z4896 u76 76),Z620,Z620⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R (R Z5568 u48 48) u93 93) u112 112),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2348,Z6797,Z2348,Z2348⟩,⟨Z3500,Z7675,Z3500,Z3500⟩⟩,⟨⟨(R u65 Z840 65),Z5027,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u99 (R Z1817 u67 67) 99),Z5805,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R u99 Z2656 99),(R Z6957 u116 116),(R u99 Z2656 99),(R u99 Z2656 99)⟩,Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4240,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1101,Z5211,Z1101,Z1101⟩,⟨(R u7 Z1992 7),Z6272,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2955 121),Z7338,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z386,(R (R Z4764 u76 76) u84 84),Z386,Z386⟩,⟨Z1341,(R (R Z5457 u48 48) u112 112),Z1341,Z1341⟩,⟨Z2228,Z6572,Z2228,Z2228⟩,⟨Z3323,(R Z7544 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R Z677 u10 10),Z4926,(R Z677 u10 10),(R Z677 u10 10)⟩,⟨(R u65 Z1694 65),(R (R Z5691 u48 48) u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u63 Z2413 63),(R Z6827 u116 116),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3550,(R (R Z7739 u28 28) u116 116),Z3550,Z3550⟩⟩,⟨⟨(R Z890 u26 26),(R Z5063 u84 84),(R Z890 u26 26),(R Z890 u26 26)⟩,⟨(R u99 Z1851 99),(R (R Z5848 u48 48) u112 112),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2723,(R Z7007 u116 116),Z2723,Z2723⟩,Z3823⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36387 ok36387)
