import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1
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
private def s16002 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 864791189650931766) (lf 90117) (lf 90117)) (lf 12349489316) (lf 136354878750920) (lf 100062001020939)) (node (node (lf 253963) (lf 7969687071156861091852) (lf 253963) (lf 253963)) (lf 860289795624386718) (lf 7449862207) (lf 102266124582956)) (node (node (lf 4228128799) (lf 891817192172601406) (lf 4228128799) (lf 4228128799)) (lf 1663051) (lf 3473719) (lf 136354743648356)) (node (lf 1035927981061849222) (lf 66526963769429) (lf 3539321) (lf 102259682132008))) (node (node (node (lf 1597575) (lf 8412580091001303466042) (lf 1597575) (lf 1597575)) (lf 101717107859607) (lf 7315693613) (lf 963880280480464968)) (node (node (lf 7600842271574581133446) (lf 7969741119849947774998) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 13356277955) (lf 3326217) (lf 128655075131446)) (node (lf 14966841503) (lf 1695943) (lf 3162439) (lf 1116987273641295900)) (node (lf 8633913990596238000266) (lf 6510338135) (lf 1105931) (lf 128649974612008))) (node (node (node (lf 11074117765) (lf 8486529200181396406336) (lf 11074117765) (lf 11074117765)) (lf 34638576050203) (lf 2023603) (lf 128649974775819)) (node (node (lf 10403111059) (lf 828753601907441700) (lf 10403111059) (lf 10403111059)) (lf 1026930679425286276) (lf 3162395) (lf 126456722931776)) (node (lf 2885984291) (lf 12544308436063486623812) (lf 3318163) (lf 105558753935388)) (node (lf 3288719403) (lf 15772475619) (lf 1106004) (lf 8486340038001930223660))) (node (node (node (lf 1155211) (lf 76973665845260) (lf 1155211) (lf 1155211)) (lf 4362575901) (lf 16712130775) (lf 15435874332)) (node (node (lf 963857191810515078) (lf 7231979452087373643814) (lf 963857191810515078) (lf 963857191810515078)) (lf 8486466157489772093574) (lf 3309863) (lf 16643981388)) (node (lf 15369281699) (lf 122609976533143) (lf 3457387) (lf 125351037239324)) (node (lf 11215841098488869093392) (lf 13208400238163494748198) (lf 117653515763723) (lf 9150548925446248644652)))) (node (node (node (node (lf 155659) (lf 900819986669961270) (lf 155659) (lf 155659)) (lf 1499191) (lf 13355938164705535475754) (lf 1026922976333217803)) (node (node (lf 1187975) (lf 7969741114352389636108) (lf 1187975) (lf 1187975)) (lf 1441187619047702560) (lf 3187075) (lf 11543412780)) (node (node (lf 6375596059) (lf 7969885257028256448574) (lf 6375596059) (lf 6375596059)) (lf 42336231399437) (lf 3473723) (lf 102258474024988)) (node (lf 3288670245) (lf 136354006221000) (lf 3391869) (lf 105558217064488))) (node (node (node (lf 1597587) (lf 102261024456762) (lf 1597587) (lf 1597587)) (lf 105015642742935) (lf 7449927727) (lf 6443073547)) (node (node (lf 3288473613) (lf 972878684648833046) (lf 3288473613) (lf 3288473613)) (lf 13624729795) (lf 3211535) (lf 12482871354)) (node (lf 35736342732817) (lf 14966972615) (lf 3293511) (lf 100061195714588)) (node (lf 26941055131661) (lf 122609909481630) (lf 327691) (lf 1035945568885194792))) (node (node (node (lf 1368199) (lf 125351037239372) (lf 1368199) (lf 1368199)) (lf 11584834533905444192282) (lf 135255098540210) (lf 1117018059967332363)) (node (node (lf 14161240211) (lf 972867685371478052) (lf 14161240211) (lf 14161240211)) (lf 56629748359235) (lf 3375389) (lf 13422461000)) (node (lf 12013838499) (lf 52232775721031) (lf 3490145) (lf 1035933474257109020)) (node (lf 4228243499) (lf 15772442787) (lf 15301927012) (lf 864785692898099244))) (node (node (node (lf 1155085) (lf 738667307118788620) (lf 1155085) (lf 1155085)) (lf 4362592315) (lf 16577650871) (lf 12214255656)) (node (node (lf 10404098780955983101962) (lf 8191246172719034187814) (lf 10404098780955983101962) (lf 10404098780955983101962)) (lf 4899528773) (lf 3244331) (lf 15435874388)) (node (lf 15369281669) (lf 9076798002144061571222) (lf 3309935) (lf 864785690750451752)) (node (lf 3959873587) (lf 16577781959) (lf 136347495137291) (lf 8634103141776224976940)))) (node (node (node (node (lf 548883) (lf 1053942375476985910) (lf 548883) (lf 548883)) (lf 11437260579116744491030) (lf 15772434634) (lf 105558217064459)) (node (node (lf 1302667) (lf 972862187813158932) (lf 1302667) (lf 1302667)) (lf 12953567416) (lf 3318163) (lf 136350985551916)) (node (node (lf 10805829783) (lf 972886378545872966) (lf 10805829783) (lf 10805829783)) (lf 1695823) (lf 3309887) (lf 819749693805658140)) (node (lf 90068884478223274941366282) (lf 16644776136) (lf 3506557) (lf 109956263641128))) (node (node (node (lf 106501) (lf 1035930175722389562) (lf 106501) (lf 106501)) (lf 9076626847213796245654) (lf 974931) (lf 128652189450316)) (node (node (lf 10805715085) (lf 7969876230037792391194) (lf 10805715085) (lf 10805715085)) (lf 46734412161093) (lf 3326223) (lf 126456320278586)) (node (lf 10625756950164884652048) (lf 1728595) (lf 3342667) (lf 102259682131996)) (node (lf 90673421238059478307651620) (lf 193520556818464) (lf 12483354682) (lf 7084369473998944649260))) (node (node (node (lf 145140366835716) (lf 1053967664244621388) (lf 145140366835716) (lf 145140366835716)) (lf 104466155454634) (lf 991351) (lf 12214255644)) (node (node (lf 1237015) (lf 972868784883105830) (lf 1237015) (lf 1237015)) (lf 12027736546106405347394) (lf 3522845) (lf 126457259802696)) (node (lf 15235080355) (lf 52232641372183) (lf 3424613) (lf 5637767196)) (node (lf 7449600047) (lf 107598678076771388835266596) (lf 16644104312) (lf 94564443062316))) (node (node (node (lf 81000834017446539126980612) (lf 101164465160204) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 106115691405487) (lf 1693419988264583256) (lf 688168)) (node (node (lf 18143888236565) (lf 118759604551728) (lf 18143888236565) (lf 18143888236565)) (lf 119310502125765) (lf 3457325) (lf 125358687682646)) (node (lf 56628540153895) (lf 1777753) (lf 3391859) (lf 1116987273641295912)) (node (lf 1532083) (lf 1892581) (lf 5100601355) (lf 7379535399074901999670)))) (node (node (node (node (lf 1204357) (lf 7379562422871689527354) (lf 1204357) (lf 1204357)) (lf 101717107957927) (lf 7315742821) (lf 1026926274868150283)) (node (node (lf 1695879) (lf 972881979022753812) (lf 1695879) (lf 1695879)) (lf 5033730115) (lf 3211529) (lf 12214435894)) (node (lf 12819095707) (lf 6375989319) (lf 3440961) (lf 94563637493788)) (node (lf 129205167022243) (lf 14966939803) (lf 3408255) (lf 117653516156968))) (node (node (node (lf 1409392645) (lf 105559559340096) (lf 1409392645) (lf 1409392645)) (lf 16711622839) (lf 679987) (lf 128649974677515)) (node (node (lf 1543675923) (lf 972878685319921696) (lf 1543675923) (lf 1543675923)) (lf 125907571876035) (lf 3227927) (lf 12885524544)) (node (lf 12886220958) (lf 14430134419) (lf 3490125) (lf 1035930175722176540)) (node (lf 11611226276) (lf 7181475939) (lf 13422878792) (lf 7084387488397454164012))) (node (node (node (lf 106507) (lf 1053968763756265556) (lf 106507) (lf 106507)) (lf 4362575931) (lf 974951) (lf 622620)) (node (node (lf 1252047979033116695) (lf 909828290939273254) (lf 1252047979033116695) (lf 1252047979033116695)) (lf 127008023060679) (lf 3277089) (lf 786508)) (node (lf 24741763391493) (lf 119311441649815) (lf 3539303) (lf 128649974611996)) (node (lf 35737416622121) (lf 125909249589412) (lf 102258473926667) (lf 1116987273641558060))) (node (node (node (lf 94567463469188) (lf 909804095509004300) (lf 94567463469188) (lf 94567463469188)) (lf 864796144299327662) (lf 16711884985) (lf 15435874344)) (node (node (lf 10478020867438799962124) (lf 972885277557686320) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 14564270279) (lf 3309873) (lf 15704342624)) (node (lf 10847144912193109418018) (lf 53332287348809) (lf 3424633) (lf 100061195714600)) (node (lf 12282388643) (lf 1892553) (lf 94564442800139) (lf 8486340043499488362550))))) (node (node (node (node (node (lf 155653) (lf 8412580088802280210486) (lf 155653) (lf 155653)) (lf 1507506) (lf 1925227) (lf 1026920777309929483)) (node (node (lf 647199) (lf 7969714092754625363980) (lf 647199) (lf 647199)) (lf 1581121) (lf 210014640652382) (lf 105564659515436)) (node (node (lf 6375612447) (lf 972881985465417790) (lf 6375612447) (lf 6375612447)) (lf 12175328513094792527882) (lf 3522871) (lf 136354877866086)) (node (lf 8486322024707295297670) (lf 66526426865737) (lf 3187075) (lf 102260219002920))) (node (node (node (lf 1204363) (lf 8486367067296275890234) (lf 1204363) (lf 1204363)) (lf 135802102669479) (lf 7315497005) (lf 109960223260744)) (node (node (lf 1187857) (lf 8191102048734865047574) (lf 1187857) (lf 1187857)) (lf 13624713411) (lf 3195149) (lf 136351656640566)) (node (lf 35736342749213) (lf 1827023) (lf 3211591) (lf 837769590141796380)) (node (lf 8633913991695749628042) (lf 6510338127) (lf 1105948) (lf 117653516222504))) (node (node (node (lf 13221601413) (lf 125351037141068) (lf 13221601413) (lf 13221601413)) (lf 11584834534455804051498) (lf 1859795) (lf 136348502524000)) (node (node (lf 12013723795) (lf 7969741127546529169444) (lf 12013723795) (lf 12013723795)) (lf 1026930679425286276) (lf 3195163) (lf 128655746220096)) (node (lf 2886000675) (lf 12544308436063486623764) (lf 3375457) (lf 963875879145439260)) (node (lf 3288719399) (lf 15504007363) (lf 14362402902) (lf 9150422824656682041388))) (node (node (node (lf 1269899) (lf 675616911396077580) (lf 1269899) (lf 1269899)) (lf 4094009373) (lf 16712130743) (lf 15704342556)) (node (node (lf 963870386419851398) (lf 7969849215037097885734) (lf 963870386419851398) (lf 963870386419851398)) (lf 8486466157489704943750) (lf 3326247) (lf 14362001492)) (node (lf 11611185285) (lf 135804653068439) (lf 3506539) (lf 1035953265466703900)) (node (lf 11215908654132681342992) (lf 13208400242012120989734) (lf 6442680331) (lf 1026915279752134700)))) (node (node (node (node (lf 286731) (lf 100062001201206) (lf 286731) (lf 286731)) (lf 34638307680295) (lf 13355929156955920744490) (lf 1053944574500093963)) (node (node (lf 1302673) (lf 7969759128750899150860) (lf 1302673) (lf 1302673)) (lf 1441187619047604256) (lf 3195139) (lf 11543511084)) (node (node (lf 4228112407) (lf 8191327254005001420868) (lf 4228112407) (lf 4228112407)) (lf 1495254455082893324) (lf 3506491) (lf 105557411561500)) (node (lf 1333091880732508196) (lf 14564376776) (lf 3416479) (lf 105558753935400))) (node (node (node (lf 1597603) (lf 1026922976333365306) (lf 1597603) (lf 1597603)) (lf 135802505322663) (lf 13503516619794991923246) (lf 9328918604)) (node (node (lf 270353) (lf 7305766419586253045782) (lf 270353) (lf 270353)) (lf 14161600707) (lf 3244303) (lf 117660227125306)) (node (lf 53330676293661) (lf 1695945) (lf 3342663) (lf 1026920777309929500)) (node (lf 24741897609229) (lf 53332690018337) (lf 11543830572) (lf 125351037239336))) (node (node (node (lf 1630343) (lf 126450683084876) (lf 1630343) (lf 1630343)) (lf 105015911276715) (lf 991349) (lf 1117021358502264843)) (node (node (lf 945853788618670227) (lf 855785095276511268) (lf 945853788618670227) (lf 945853788618670227)) (lf 47834058006599) (lf 3391773) (lf 117661166649416)) (node (lf 15235063971) (lf 52232775720983) (lf 3514795) (lf 109956263641116)) (node (lf 7449468971) (lf 1876069) (lf 15436144742) (lf 8412580083304722071596))) (node (node (node (lf 42334217805837) (lf 747674506507747340) (lf 42334217805837) (lf 42334217805837)) (lf 4362592311) (lf 2039929) (lf 12482723880)) (node (node (lf 10404224882845061103626) (lf 8191327237512327004198) (lf 10404224882845061103626) (lf 10404224882845061103626)) (lf 5973286983) (lf 3260715) (lf 15704342612)) (node (lf 1026915284114751620) (lf 9076770979996205891734) (lf 3342703) (lf 94563100622888)) (node (lf 3691405347) (lf 15503777959) (lf 100059182333963) (lf 9150611975841031946284)))) (node (node (node (node (lf 548899) (lf 1035927976699134006) (lf 548899) (lf 548899)) (lf 11437512784544503578662) (lf 15772434602) (lf 105558753935371)) (node (node (lf 1433739) (lf 972865486348091412) (lf 1433739) (lf 1433739)) (lf 12953567392) (lf 3547567) (lf 102266795671606)) (node (lf 12819112095) (lf 5302214727) (lf 3350935) (lf 837764092583575580)) (node (lf 90068884532267569981440010) (lf 1663131) (lf 3539325) (lf 109956800512040))) (node (node (node (lf 172037) (lf 9150548933142830039098) (lf 172037) (lf 172037)) (lf 9076653869361651826838) (lf 974899) (lf 136347495530507)) (node (node (lf 1187981) (lf 828753601639006240) (lf 1187981) (lf 1187981)) (lf 55530505183301) (lf 3195157) (lf 128655343566906)) (node (lf 10625756967207516225552) (lf 5839167571) (lf 3375437) (lf 102260219002908)) (node (lf 90673421238057828838834188) (lf 193520556769312) (lf 12483387450) (lf 819749695282135084))) (node (node (node (lf 1188989886728896516) (lf 1117018059967332428) (lf 1188989886728896516) (lf 1188989886728896516)) (lf 104466155454618) (lf 8121147495) (lf 12482723868)) (node (node (lf 1252030385236402194) (lf 855785095410728998) (lf 1252030385236402194) (lf 1252030385236402194)) (lf 12027736550504451858498) (lf 3178785) (lf 128656283091016)) (node (lf 12013887651) (lf 119311441748167) (lf 3506533) (lf 6443073564)) (node (lf 11745452199) (lf 13134604257418382180388) (lf 16643981323) (lf 1026915279751970860))) (node (node (node (lf 774698310208405636) (lf 855760899175251980) (lf 774698310208405636) (lf 774698310208405636)) (lf 106115691405471) (lf 206716307144792) (lf 14362001448)) (node (node (lf 18143888236557) (lf 882809985133166640) (lf 18143888236557) (lf 18143888236557)) (lf 13490512069) (lf 3522861) (lf 136353804124246)) (node (lf 10846928735012546469922) (lf 53332287348821) (lf 3252619) (lf 837769590141796392)) (node (lf 1466531) (lf 16711999717) (lf 6442778635) (lf 837769591349788726)))) (node (node (node (node (lf 1335429) (lf 864793388137316410) (lf 1335429) (lf 1335429)) (lf 101717107957911) (lf 7315742797) (lf 1053947873035026443)) (node (node (lf 1433759) (lf 972885277557686292) (lf 1433759) (lf 1433759)) (lf 5033746499) (lf 3227913) (lf 12214501430)) (node (lf 14966579355) (lf 7449731143) (lf 3506497) (lf 94564442800156)) (node (lf 6862972516324592599178) (lf 14161633435) (lf 3441023) (lf 6443073576))) (node (node (node (lf 2483134469) (lf 1026926274868248640) (lf 2483134469) (lf 2483134469)) (lf 16711688377) (lf 13651122103079349665842) (lf 125353386082400)) (node (node (lf 1812111379) (lf 7969849211738563002400) (lf 1812111379) (lf 1812111379)) (lf 125907571875973) (lf 3277079) (lf 12885590080)) (node (lf 105563922088080) (lf 1728707) (lf 3391829) (lf 1116994970222805020)) (node (lf 11611226252) (lf 7181492323) (lf 13422362635) (lf 837764093791649836))) (node (node (node (lf 221195) (lf 8634112172065223917654) (lf 221195) (lf 221195)) (lf 4094124077) (lf 974935) (lf 688156)) (node (node (lf 10256777044239291965458) (lf 972878685722574886) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 7896134315035445444742) (lf 3162407) (lf 15301640268)) (node (lf 55528357437477) (lf 122609976631495) (lf 3359083) (lf 125351037141020)) (node (lf 35737416605737) (lf 1892455) (lf 105557411463179) (lf 1026915279752036396))) (node (node (node (lf 253969) (lf 972854491231715340) (lf 253969) (lf 253969)) (lf 864796144299327646) (lf 136905708208312) (lf 15704342568)) (node (node (lf 1302559) (lf 972886377069330480) (lf 1302559) (lf 1302559)) (lf 14564270277) (lf 3359031) (lf 16643981408)) (node (lf 127005875298467) (lf 66526963769431) (lf 3449251) (lf 100062001020968)) (node (lf 12282388627) (lf 2040037) (lf 1026915279751708683) (lf 9150422830154240180278))))) (node (node (node (node (node (lf 286725) (lf 8486367065097252634678) (lf 286725) (lf 286725)) (lf 1458340) (lf 61030076604459) (lf 864793387331960843)) (node (node (lf 9961593105864873607178) (lf 7969732107153134878732) (lf 9961593105864873607178) (lf 9961593105864873607178)) (lf 35738356162593) (lf 210014640652350) (lf 109962706092076)) (node (node (lf 2080595991) (lf 7305793463174249873470) (lf 2080595991) (lf 2080595991)) (lf 15772246211) (lf 3359035) (lf 136355146301546)) (node (lf 2751782949) (lf 66526963769417) (lf 3219847) (lf 102261024309288))) (node (node (node (lf 1597579) (lf 9150449853951027707962) (lf 1597579) (lf 1597579)) (lf 105015642841255) (lf 7449960551) (lf 1035937874518523976)) (node (node (lf 139277) (lf 999881586956959766) (lf 139277) (lf 139277)) (lf 14161584323) (lf 3244301) (lf 105565599039546)) (node (lf 53328528793629) (lf 13893198023) (lf 3227975) (lf 864791188308672540)) (node (lf 1417261) (lf 6510338079) (lf 229387) (lf 6443139112))) (node (node (node (lf 13221798021) (lf 126450682986572) (lf 13221798021) (lf 13221798021)) (lf 11584834534455804051482) (lf 1859763) (lf 136347495694347)) (node (node (lf 14161207443) (lf 7969759141945038684196) (lf 14161207443) (lf 14161207443)) (lf 125357748953220) (lf 3244315) (lf 136352327729216)) (node (lf 11208532131) (lf 12544308436063486509076) (lf 3408225) (lf 105559559241756)) (node (lf 4228259887) (lf 15504007331) (lf 1106016) (lf 864785691555921964))) (node (node (node (lf 1400971) (lf 693631310173995020) (lf 1400971) (lf 1400971)) (lf 1564735) (lf 16577781975) (lf 16643981340)) (node (node (lf 7896026205551422750854) (lf 7969876236634862157862) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1646665) (lf 3424553) (lf 786516)) (node (lf 15369347237) (lf 9076798002144061571270) (lf 3539307) (lf 819749693805658152)) (node (lf 11215908654132681310224) (lf 15504007367) (lf 125351036682251) (lf 1035922479141093420)))) (node (node (node (node (lf 548875) (lf 1026920777310109750) (lf 548875) (lf 548875)) (lf 34638307581975) (lf 13355938164155175485482) (lf 1116994970222805003)) (node (node (lf 1433745) (lf 972854491231944716) (lf 1433745) (lf 1433745)) (lf 1441187618913386528) (lf 3227907) (lf 125355869110316)) (node (node (lf 6375596055) (lf 972885279034245188) (lf 6375596055) (lf 6375596055)) (lf 12249124496039062568972) (lf 3522875) (lf 5100601372)) (node (lf 1400875) (lf 16644776150) (lf 3441021) (lf 105559559241768))) (node (node (node (lf 7158066364012550996100) (lf 1053944574500241466) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 135801968320663) (lf 958563) (lf 125351037075467)) (node (node (lf 401425) (lf 7969714100451206758426) (lf 401425) (lf 401425)) (lf 15235342531) (lf 3260687) (lf 12483035194)) (node (lf 53330676293649) (lf 1646737) (lf 3162443) (lf 864793387331960860)) (node (lf 26941055082509) (lf 193520556818520) (lf 11543085067) (lf 126450683084840))) (node (node (node (lf 4899282961) (lf 128649974775884) (lf 4899282961) (lf 4899282961)) (lf 105015911276699) (lf 958565) (lf 327708)) (node (node (lf 1243008891726479364) (lf 828755801064947750) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 56630687899719) (lf 3473693) (lf 13422559304)) (node (lf 11476983971) (lf 48934106488855) (lf 3375461) (lf 109956800512028)) (node (lf 4228243495) (lf 13134604257418382426180) (lf 15435874315) (lf 8486367059599694495788))) (node (node (node (lf 80999653353768227677749252) (lf 765688905285664780) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 4228341815) (lf 1693419988264583256) (lf 12885426216)) (node (node (lf 12550627475) (lf 972870983906361386) (lf 12550627475) (lf 12550627475)) (lf 5973286981) (lf 3326251) (lf 16643981396)) (node (lf 1368103) (lf 9076798002144061472918) (lf 3482023) (lf 94564442800168)) (node (lf 3691405331) (lf 127008828350631) (lf 102263909990440) (lf 8634112148975479734316)))) (node (node (node (node (lf 9518817198302440800260) (lf 1026920777310273590) (lf 9518817198302440800260) (lf 9518817198302440800260)) (lf 11437512784544503578646) (lf 15772237994) (lf 963875879145439243)) (node (node (lf 1302663) (lf 101166210138132) (lf 1302663) (lf 1302663)) (lf 12953518240) (lf 3383707) (lf 105565330604086)) (node (lf 14966595743) (lf 6375989323) (lf 3375425) (lf 864785690750451740)) (node (lf 129204361732267) (lf 14967005387) (lf 3359103) (lf 1026930672914726952))) (node (node (node (lf 303109) (lf 1026922976333529146) (lf 303109) (lf 303109)) (lf 9076653868811560468630) (lf 811091) (lf 9060483156)) (node (node (lf 1319057) (lf 7969741125347505913888) (lf 1319057) (lf 1319057)) (lf 55531042054213) (lf 3227925) (lf 136351925076026)) (node (lf 105563922088080) (lf 1761491) (lf 3391821) (lf 963872580610506780)) (node (lf 90673421238059478307602444) (lf 1859683) (lf 12886007872) (lf 819749696624312364))) (node (node (node (lf 145140367032336) (lf 1053968763756265548) (lf 145140367032336) (lf 145140367032336)) (lf 102816283967642) (lf 8121147479) (lf 12885426204)) (node (node (lf 1252047977422446610) (lf 882806693175001126) (lf 1252047977422446610) (lf 1252047977422446610)) (lf 12027736550504854519879) (lf 3211553) (lf 136352864600136)) (node (lf 15235113123) (lf 122610110881991) (lf 3424615) (lf 125351037075484)) (node (lf 12819226795) (lf 15369789605) (lf 16644137080) (lf 1035922479140929580))) (node (node (node (lf 79174300680324) (lf 882782497342128140) (lf 79174300680324) (lf 79174300680324)) (lf 106115691372703) (lf 16712130777) (lf 786472)) (node (node (lf 15944730714125) (lf 972881979022753840) (lf 15944730714125) (lf 15944730714125)) (lf 14564270279) (lf 3178801) (lf 15301640288)) (node (lf 10847144907794660253730) (lf 48934106603593) (lf 3375481) (lf 864791188308672552)) (node (lf 1466515) (lf 15504023753) (lf 128652189450280) (lf 837769591886659638)))) (node (node (node (node (lf 1597573) (lf 864793388674187322) (lf 1597573) (lf 1597573)) (lf 105015777091751) (lf 7315742765) (lf 1116998268757737483)) (node (node (lf 1695903) (lf 828750302432985110) (lf 1695903) (lf 1695903)) (lf 5570617411) (lf 3260681) (lf 125356540198966)) (node (lf 12819095703) (lf 7449862223) (lf 3522881) (lf 1026915279751708700)) (node (lf 8633859947400709554314) (lf 122059885199514) (lf 3506559) (lf 125351037075496))) (node (node (node (lf 4630618117) (lf 1035933474257207360) (lf 4630618117) (lf 4630618117)) (lf 136352328261814) (lf 2023651) (lf 125351037239307)) (node (node (lf 1812127763) (lf 7969876233336327274528) (lf 1812127763) (lf 1812127763)) (lf 125357748953282) (lf 3293463) (lf 12885688384)) (node (lf 12886220944) (lf 1728659) (lf 3490133) (lf 900825483422728220)) (node (lf 11611177100) (lf 15772459235) (lf 13422911560) (lf 837764094328520748))) (node (node (node (lf 352267) (lf 9150639020528540401750) (lf 352267) (lf 352267)) (lf 4094124061) (lf 974903) (lf 786460)) (node (node (lf 118209782145171) (lf 999900283486847014) (lf 118209782145171) (lf 118209782145171)) (lf 8486430125394151096454) (lf 3227943) (lf 15435874380)) (node (lf 11611185315) (lf 122609976631447) (lf 3391851) (lf 126450682986524)) (node (lf 35737416572945) (lf 61029808136231) (lf 5100503051) (lf 1035922479140995116))) (node (node (node (lf 385041) (lf 999876089398591500) (lf 385041) (lf 385041)) (lf 864796144299262110) (lf 892989) (lf 16643981352)) (node (node (lf 2214846491) (lf 999907975236206640) (lf 2214846491) (lf 2214846491)) (lf 1646789) (lf 3408183) (lf 126459138850916)) (node (lf 819750800901554310) (lf 66526426882121) (lf 3473785) (lf 1026920777309929512)) (node (lf 12550824083) (lf 1876169) (lf 1116987273641295883) (lf 7379562420672666271798))))) (node (node (node (node (node (lf 548869) (lf 9150449851752004452406) (lf 548869) (lf 548869)) (lf 1507492) (lf 13355938164705535475786) (lf 102259682131979)) (node (node (lf 1187979) (lf 828753600296828940) (lf 1187979) (lf 1187979)) (lf 1441187619047702576) (lf 210014640521278) (lf 11543347244)) (node (node (lf 4228112411) (lf 7969876249829001691198) (lf 4228112411) (lf 4228112411)) (lf 1053955576127045770) (lf 3391803) (lf 94560953106460)) (node (lf 3288670247) (lf 136903762043081) (lf 3375485) (lf 1026922976333217832))) (node (node (node (lf 1335443) (lf 102260219150394) (lf 1335443) (lf 1335443)) (lf 105015642841239) (lf 7449927759) (lf 9060483148)) (node (node (lf 2214731789) (lf 855785094336987158) (lf 2214731789) (lf 2214731789)) (lf 15235326147) (lf 3162383) (lf 109963645616186)) (node (lf 53330676293663) (lf 14966972619) (lf 3260743) (lf 100060658843676)) (node (lf 26941055131685) (lf 12913153249393488019486) (lf 1105960) (lf 125351037141032))) (node (node (node (lf 1237127) (lf 1053959967663112268) (lf 1237127) (lf 1237127)) (lf 11584834534455803985946) (lf 1728691) (lf 1053967664244621323)) (node (node (lf 12013756563) (lf 101166076002340) (lf 12013756563) (lf 12013756563)) (lf 1630279) (lf 3277083) (lf 13422395464)) (node (lf 11476967587) (lf 1761367) (lf 3440993) (lf 1026926274868150300)) (node (lf 7449485359) (lf 15772442819) (lf 786443) (lf 864785692092792876))) (node (node (node (lf 1663115) (lf 720652908340871180) (lf 1663115) (lf 1663115)) (lf 35738356244535) (lf 16577781943) (lf 11543085096)) (node (node (lf 1269787) (lf 7969885243834116915238) (lf 1269787) (lf 1269787)) (lf 48933166964805) (lf 3457321) (lf 15301640276)) (node (lf 125905692565637) (lf 8191327264458147414166) (lf 3285391) (lf 837764092583575592)) (node (lf 1466419) (lf 15504007335) (lf 128649974218763) (lf 8486529189186280128556)))) (node (node (node (node (lf 286739) (lf 1035927976699068470) (lf 286739) (lf 286739)) (lf 65425170161703) (lf 129207851638955) (lf 900825483422728203)) (node (node (lf 1695889) (lf 7969876222341210996748) (lf 1695889) (lf 1695889)) (lf 106115691389089) (lf 3260675) (lf 126455380754476)) (node (node (lf 6375858207) (lf 8191327255104513048646) (lf 6375858207) (lf 6375858207)) (lf 1495254455082844172) (lf 3244351) (lf 125351036780572)) (node (lf 58827831877675) (lf 136354006221000) (lf 3473789) (lf 1026926274868150312))) (node (node (node (lf 1089541) (lf 1026922976333430842) (lf 1089541) (lf 1089541)) (lf 7010591510958326464662) (lf 974947) (lf 128649974611979)) (node (node (lf 3288604689) (lf 828753601236353050) (lf 3288604689) (lf 3288604689)) (lf 1613893) (lf 3293455) (lf 125356808634426)) (node (lf 10625612834976808796176) (lf 13826064528) (lf 3195211) (lf 900822184887795740)) (node (lf 90671650296583557193433100) (lf 1585320401457315872) (lf 12214919222) (lf 6863008545114027376684))) (node (node (node (lf 145138219352068) (lf 1035953265466703948) (lf 145138219352068) (lf 145138219352068)) (lf 105015911211163) (lf 958549) (lf 11543085084)) (node (node (lf 10182981046450943836164) (lf 101166210220070) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 12027664488512367419458) (lf 3490077) (lf 125357748158536)) (node (lf 12013854883) (lf 52232641470535) (lf 3391845) (lf 1026930672914726940)) (node (lf 7449468967) (lf 13134604257418382426148) (lf 15704580202) (lf 94563637755948))) (node (node (node (lf 81000833945388945089052676) (lf 76969035333644) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 96111964126363120197550110) (lf 206716307161204) (lf 622632)) (node (node (lf 837756402512576650) (lf 104465953177648) (lf 837756402512576650) (lf 837756402512576650)) (lf 13490512069) (lf 3391789) (lf 14362083414)) (node (lf 30239321546787) (lf 9076798001593970114710) (lf 3359091) (lf 1026915279751708712)) (node (lf 1499315) (lf 1108012517094375590) (lf 109960223064104) (lf 7084387493895012302902)))) (node (node (node (node (lf 1106053) (lf 8486529194683838267446) (lf 1106053) (lf 1106053)) (lf 11437512784544503480342) (lf 129207784521898) (lf 105559559241739)) (node (node (lf 1433735) (lf 972868784883023892) (lf 1433735) (lf 1433735)) (lf 4765294659) (lf 3178761) (lf 109963377180726)) (node (lf 10671579287) (lf 7449731147) (lf 3408193) (lf 94563100622876)) (node (lf 129205167038635) (lf 14967005339) (lf 3383707) (lf 5637767208))) (node (node (node (lf 565253) (lf 900825484228100160) (lf 565253) (lf 565253)) (lf 12953526455) (lf 811059) (lf 125351037141003)) (node (node (lf 1204243) (lf 891813892027105312) (lf 1204243) (lf 1204243)) (lf 55531042086981) (lf 3162391) (lf 109964048269376)) (node (lf 10805821584) (lf 14430134467) (lf 3457357) (lf 1026922976333217820)) (node (lf 95119232770189) (lf 6913040483) (lf 12885426187) (lf 8412535047308448284716))) (node (node (node (lf 1138699) (lf 1117018059967332436) (lf 1138699) (lf 1138699)) (lf 855786745484361882) (lf 8121147447) (lf 13422362652)) (node (node (lf 1252047979033059346) (lf 891813892429758502) (lf 1252047979033059346) (lf 1252047979033059346)) (lf 12027736550504854511682) (lf 3244321) (lf 688204)) (node (lf 1351717) (lf 122610110881943) (lf 3457383) (lf 126450682920988)) (node (lf 12819226791) (lf 15369543845) (lf 94560953008139) (lf 1053936877918847020))) (node (node (node (lf 94567664820362) (lf 891789696731086860) (lf 94567664820362) (lf 94567664820362)) (lf 7084410014100092207262) (lf 16712130745) (lf 15301640232)) (node (node (lf 18143888187405) (lf 891820483057057840) (lf 18143888187405) (lf 18143888187405)) (lf 1646791) (lf 3244337) (lf 15435874400)) (node (lf 10847144912193109426215) (lf 66526426882133) (lf 3408249) (lf 100060658843688)) (node (lf 12550856883) (lf 2040039) (lf 94563100622859) (lf 8412553067204515938358)))) (node (node (node (node (lf 1204359) (lf 7896071256936496496698) (lf 1204359) (lf 1204359)) (lf 105015777091735) (lf 7315693645) (lf 109956800512011)) (node (node (lf 1695919) (lf 828753600967917590) (lf 1695919) (lf 1695919)) (lf 6644359235) (lf 3293449) (lf 126456051843126)) (node (lf 14966579351) (lf 1695947) (lf 3547567) (lf 1035922479140667420)) (node (lf 8633913991695816810634) (lf 1826911) (lf 3539327) (lf 126450682921000))) (node (node (node (lf 4630683653) (lf 1026926274868412480) (lf 4630683653) (lf 4630683653)) (lf 1531963) (lf 2023635) (lf 126452897726560)) (node (node (lf 3422740499) (lf 7969885240535582031904) (lf 3422740499) (lf 3422740499)) (lf 109964384813188) (lf 3326231) (lf 125357211287616)) (node (lf 1335331) (lf 48933972254741) (lf 3277151) (lf 105558217064476)) (node (lf 1433647) (lf 15369789603) (lf 1105996) (lf 8412553061706957799468))) (node (node (node (lf 614411) (lf 8634112179761805312100) (lf 614411) (lf 614411)) (lf 4362575917) (lf 7986798647) (lf 15301640220)) (node (node (lf 819742003734659206) (lf 101166210727974) (lf 819742003734659206) (lf 819742003734659206)) (lf 8486466154191170060422) (lf 3260711) (lf 15704342604)) (node (lf 125905692565667) (lf 135804653068487) (lf 3441003) (lf 128649974677532)) (node (lf 91880723694654925561987088) (lf 13208400242012121219110) (lf 5637373963) (lf 8486466138791496826924))) (node (node (node (lf 647185) (lf 76973196083212) (lf 647185) (lf 647185)) (lf 864796144030826654) (lf 208914994790460) (lf 100067101294636)) (node (node (lf 2214846487) (lf 999917870841004080) (lf 2214846487) (lf 2214846487)) (lf 1777865) (lf 3424567) (lf 128658162139236)) (node (lf 1035923583015338118) (lf 53332287332425) (lf 3506553) (lf 864793387331960872)) (node (lf 12416606373) (lf 2040009) (lf 900819990092513334) (lf 864791189114060854))))))
set_option maxRecDepth 524288 in
private def p16002 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x23ec17688f6938b0ba417588f8930f045c06f458f85420d842c743c98792261a4e1c2ad055611224e0c32105b926fe0f78200937b08fc14044a586520b8a037c051094a01ba4ddc11f01bd26e64a18286936f027c19749b583ee09524d9c297059d26c61a380e0935f0a9416149ad877a105a2c7c32905b512d624d84b512ee163c02849a186420b6a00ac0d5125e00524cec321065d25f61a880da92c314b44b0496381aa258c074497b86ae038a4afc1f104a916462c880de8b2f044c2c9c28f02690bce17982c28b23030c101458f819e0dd406a458b816a04da153c47f0a3a0a22152c2a7054a11222c4c04f12ba259a2c2c4c301d1160e24f84f903c908be1178441046512ae02484aa87d3012c1f4457b838a257a2b9c05f134115b602f85848ad70c544be40cd817603322b4c0ff01a9159e07f897a87a311341e8407180b201c20c8c05d032103a602d80e881d7016c075406d80b201b2037c05900dd0d1622783448687113c1a1419380ba064a181c05f060511be225846e88e7112c2394341889e0d021e9c44d07a50f3622683cc879f11341e745558af6155227fc57b09fd13962bd84e48a97162c2c445358b1614d2277c58b09dd132e2c584ca891b15cc24644b58ae612d2296c5831339147e2c1852c8a3b147c28e450d8a3e1432279c51f09e5134628f84d08a93152c2a4453d8a9614f229cc54b0a71133e2a584ce8ac315b42b045578ada155a29bc56d0a6d10ee2cb843a8ab7165c2ad45138a2615aa2a0c5410ad114fe2b3853e89b3159c26c447f8b2611fa2c6c59108fd16262c4847e8b0f161c23f456f8b1e11fa247c58d08fd10ee2b7843a802b123c00a448d891a00520e4c241020e0724137496d81fa25b24b3c0bd12cd24fe032893e80f3018403c417d809205f2183c067060d060e0248182830301240c0417f809205fa0d1c0650345066e032819a833b01940ce419f80ca067a0d0c06503410b7602582dc81bf011c06f40e3808e038a072c04701c901ce030807280ef018403b40e1808e0382077c06301dd0b7e02582de85c3012c17042db80960b6a09ec2a90279261e1e3802c92db02b4078898712d913c62b684f080eb018403a49ab808e044406f42e380960b8a288c5410a2126a620b8443073914c628985308983160c260499f80b202a40d6803b00d912b616c836a810b12b404244b986460282255c085095615cc25c899f01a5269e29084968b0b0a6c4d0427b889609ea248c4910109148e291852f8b0a14ba253c085094e160c24b8053000a254a4bac08512ea0352292c085094e12ac2c18573092e14940288007059d269610684e093470214255849b00a512c6258808493431014181499f841205f24cec4a70109254e4a981748ae3162c2b8843a933709a43b94999893613da4bdc0ab030e070c270495f850a0792270c4bd0a8213840b9800f000a257a25ec49f097a25ea248c49102ed258e4bb84c4891700540428963091514ae289852a895312a404240cd806602ac0788051096603324cbc9910519261e4c3812e92d305144b444a58936129228ac44b0a29265612f81db0519264e12c8269050d141e2c58506932315e428c498f82ae08124c6c46f131311fc2bb858b0b11139e2b684e68a2b11442374505931214142cb85148af315ec2bc44af895e021229dc58b0a75116e22d83a1090d262e08c8280931307a41368244896712cc2c2849892ab011c08e895489bb15cc26e498789ae126e2b9849a92db061c4b64985810a25d406d49838b2e14124b9c09d050125b6019804e89471614251494f929e0782492c44b129a165623f89250b29136e48d854c892325cc26e448989b613842448491092e14a44b64981895602124b6c96d00a525fe2b9852492fb0a6c1a882d692f7013c00180d292f3019c18f80a092e325c404249778ae612e24bac4b912e715cc2554971895a24bc069496f815a078e04284af03c613e624884f892db001c16844b78b0612da4b5c04f123b021448e849692d3075c024821d02f9131e2b384c692cf041406949658b06136a261c585098514862c1852092c71614254496189a604c225dc4bb0ace137a4afc0d3009e257625b8583092d256e09780cd09aa16142594959892213824abc5990abb162c2ae4955843e037a4a9c4e1010a1244257495183be253e04284f5123b160c25345038092075c0a2817c84f7114448e427984f6026c13c44938926140a0a8c14f02a2112228ac515051112562ba84950b2a2536228848692832504282494b83de080a4a4c515092a16544a24947828e01040b5494588ba121a4a1c51509f7165c27d49418b2e15d249fc1d5033524f623683ad127715e42bd8546927311741358212926f113c1ba83330681032e1b0835b019524d6047809d026d24ce02582dd08ca0b6a498c527125f159c25d43e985ba0f961f283e9089115460f8820086db11341e9814b88fe15442bd858c829305240a58448827b012c19282da827304f4045813886cf0db421f8366925b0c84495c04b05de0a8416e492988fe0a1c2c4858b0a2d249e0b48161005924962cb85869247112c23783cf124315dc2a7c58b0a9d247e23f84f10ada163a48ec46f090a15d448dc5970b292466225838508e511c6225845708e1245e0f48267122b0964121491382e2062a236c44b08d9) (q (ReplayFast.packedGroup 6 0xdf6366837d0ddd283e1dd8425141e288a1e2c467078a11220bdc443087e05ea0cec25504a607540ce417b82f60fba4abc44b147525264a482888907076c494425783ee095a203c40712ae120a51ec4210a95154e51e855295470d444ba43d1883e0adc1e84483884a11642414aa1856e27fa54fc15b1245280e1db8453124516761d0859c87a3113c501430f861a0c3c1e84a9d88a611ba54dc4191535101e1dd8425080d2146035830c8faf2144210841f0fad21463f4842310a12a6e20e841b0fa50afe1ec83fd057d17fe2dc85fe9533010403a4a9782560a9a4edc26b051101a6268826104aa039c4ed806903752a5605980749527248423949f393fe27ca4fac41b13e92a460a583ce951f04ac37a46638256198a2a3c547075d265e4cb846c951b1174135848494e7110c21e8364855f055c15783d88abf1144539855e93eb0eec4fa433986721122545c42504f5125624a846c881b0eec212840c8b3b116c2ce83ae951304ac543c9eb08e12a162a58a00949f11345274a83829a074c0d14a8186fe0dcc3654a7f86f61b8a527c419077227d2517c059149d04c605581309263043449848838832220a01dc03b145d29f608480ea944f0c6c5134a7b822a0ea24e5c039139515ee057857a8ae70c5c2b9456d862615b253cc26b1289261e060898694ef0f7423142f186520d541784a75849e0a4a539c57908dd29c60a2817c8a4b056c2108a0688671494000800d086529be0a2818094db111c1184a1b92ba0142244c1f104a5118e23184889413282412c825d0e8122b612c825d0e85220e15b8a1a9103220444188ac85bf11a423382de8f230adc15a879094d70f140164a6985422682533c19703710f3620f83cc949b114c1db8a4d08dd171620f892288eb17141c084750ba1294e1ee8a5294cb0f5c531c1ef0409298607f80af12e9297e1048a12910303dc078888094bb04341a880d494b70254044813694af05942e44a2f835a01c24e7c04b008e110c21e836e934b111c220836e91ff02b40c381c30a5a25d424b8003009d23f60a1895291d7125428a48e989ba05d2468c52712fe24bc4c0800901a9230e1dc8419079d22961db83cc914707344d24185914606140c488d09147230c0c388c88b730b940104543868e0ea225dc269129911d61ff85b888c7004c00289ce86cf1084517409988c608e452b401786ce11d400b8099012a012c0238233075111d604c809508c20ea21b3c01706ce012447585a7030e23fa1b3c367008e012445185a7030e22921b3c367069a169c024804b11d2061c47e4367808e005c02583670b8508ce19a836a81b705e425d80da8043022404c832e802f0ffc52d847508f20dc402480470042005c2e285b90b8211641d685431236121c13282330b5e0fec2d385c9058605c415a88d494b70fdc2e54a5984d62514143851d0b3d231e0c38185118d295e024804703de08c24e4c10113911226244817494ab0a5c17382ce94a7073c0ba4a5187d628a2527c1c7015226020a8c15102f9258e08280bd01e2258a276c19109da144c2154093812610aa526c5770a9e0f32525c4690891292620f82b30799291e0898a18861f14e42a942bb8ade14dc18742b985720aec0164a458842097c0ad81db036928761358a1c9487235417488d6948310941ef4a2f82b60f4a1c3c387145d28f629e834080c3018403281ba895b119425640938a8212ba048c093012228f40488087026d28fe1dc83ce947b0a041494a3b891e28e62bc8472881315842044a37842a28c423745958b2a12122c3c25b0b0d28ce22b8a32946b141c27e4a33842a11b4518c4930b0128be230847a9407280c1a0498988962622441c0f5110528b60e9814d02fd01ce4ae80d28087010c03947938f4e1e5c159879294570ca41f44587883a063c2c389830485054e0a98155089128a60a2817e8a470c4c14d82d70a460c0a513c3dd05a9289608c824f01dd288e22c8484944304540504a1f828e066a50ec25f0511085e023821694370ee41e848fb808a26ba219c8fb059d085e0258366842308442198216943301940ea80a0867f075c0be40cf85da0cfc0678050896702e405e8864819f12cc0674a17808a00b250ac3c308ce11221a2c3250689284e08c824f03aa09da508c24f127d283e2048a0d84ca06341284a0b82e2234a504c73304c22072503c3b7079d16762a4859c940b075413f424784b2091a1a2c2a905b90b165018344857b0af400e82c4940714f42c64a018aee14524ebc41913ad27fe29d854f079a10d41a049fd856e0c32123c269048d27ee0b2820493f307c410249f787420dec1d749f58ade158420549f38aee11ca4f8c19704a927be1de84108a670c2c205855b0a65276629d83a10a8a0eb22a3c9d90a8d09f60ea827c93db15dc23649eb93220a224f4c197082526264c4846c93cf065c12849e5832e278e0f8825093af017c02e89d693c315e42af49df80b601644eec26113b704ac07c49d98af211b24ebc3b9081509260f4826d0491262e0ea824f131514a6294897f12b22604005817493ab017c18b852c93a7018405880a085e30a8417882da93a3010c03a49cf85a2269c02949cd822a02d425c493186a215ac49880da939703dc03649c9838a0a1413749c7878210424e2c1c5050a12bc288826e91f7269c02848f7938a) (ReplayFast.packedGroup 6 0x21dc1a8887f07b603ec10480d9097e14ac16a82d7009a0034008897103a2072c1f688729663218c08e8873023e28ea57ec31b063a0c5c43b887d10f20bd457e42d586a20b52597c209029f026c0a7817c965b29c459540bd817a2cae4348b29831221ba05ec0ab10e6026c0a28a5110ee21fc0e8831b017a219408d8a3a8957053402e886c817b02f402d80fb013612aa58dc20902f90fb658d886c8753120443f4229813e026c24083a910f9036e12080ea801f042c10680db1302261426e800f02f1036e004800b01b5078607f81010383218c1148872834f07040d381e0872f037c43140e5868e0d440724225849e0e5c09081d5050228b4233822507da1122593c39910f12c960078174942f08fc07741c58202071429642a5854a285a017c04915de013c434802f028a00dc01682a510e92c8e438822110c52c860e3887e81cb0394431414f828a053c1024b1f844221c258eca7110d113b60e584ec9637053410ec21d10e123f602e88fc92a7284c432493f81f6040c07f887d10c60c8c1ab83a88a830f7418d897f09ba0b440098a52827f070c4a984af129e04fc0a18541034a21b42158a11127e100c125819c9633165c4384b17831221a22cbcb1710ce26ac0608865020e21cc1478ab30b2d2c5e07e898710c92a9e1b08a3b890221f2412ca3b104a2a9c58ac3850dc9197632d865d07021992589c68d1623108c36d4805883e1a1a3fbc7f7100609b441047f784d609a43fb47f9900a09ac13487f895af2b5c3d8826d0f712c3e1db83e0961b0c7429648d192ea234400882ce84a3095408c82508d271a4c34a4b0b8846152a584c6750cda04ac3264b07818e03ba3f8c26b0fe126a621181b28e5f098412c872e92830cd41b7489188e2250448b488191022242032c06700ca018c4d449b580ca018c4da495f80ca018c4af439d866a0e72582c41b0a9529d653a81ba83fb065c0fe80ed04a926b6032806713592c0e131854a960302e408680d4955b124c2ac49a7934e2ab2476c45711d908d623382348333065c0cc816a9537117c54d4aff922e06340dc4abb95762ad257ec355027927fe4ff89ec82a3075c10e815083f707ec0164a3184da115c31d8a310a2927ce158841f13e518ee0b8863a95f709b40f4824295f30f042094805904609b44024a77863629da57bc32105c1224e227854a912321ec44880f311252bbe01a8aee95eb061c26f4af3806201b2578c3e708912bbe0c4804e95db0bbc5344aeb80620142122c1e904892ba608f80e295cf235c1068900829b05340e9817c92db03044b64ae5864a0aa41714ae3801a004c4a94a3986f628e2570c1f10891276e13089da95bf111c22083688d131a2c1c0868895bb08dc4a54adb84ba152a56cc44b04ba2a12568c237137d1026226840894ab0c6452a4acd80ca074c0504aad86260a6c1674a3d85de163a0cfc0bb01fa03a2037c2ed061201ba0aac19f0336055420841318756040c09840cf8066033a4bec10d12f9190e1de84128c7f0f044f4463b83d2084a31ac3a10b85189e28382428c47052c1e645478702151a21ec8d706a22372118c049008e111421e8230815302a432185b907fe188a054c5b90c460ff431d8627083e02a431f8a4d056e18d2054c5b907f2188a01dc0a90075272e05389ca938b04044e249eb81fe22c226fc4df093a013c00281749217113451e48ed93d611ba464c12b075d23161b58ad106d107ee0fd8acc911b130c24c469384d21a4a1dfc31f065d0afe1df82be911705c441e485d88d22ab22c3c58710b90ce62328338910b242c48341ab910a23b444681ab1191221644281a7035a222a442c8850352231256bc26b04d21eba486c3230751242e48584811219292e19a8a4a813b022c04e496d822e038247cc1f104050afe00d802b057d22c605c80d4913722f447288f9113625b44584ad583720a4c569c1d50345249e4cd8acd124d2a9612f8aa491e323c40c388da95a30ca416e4acf87b211141024a2384b209a4144499b83de292a403c46703f611223fdc7fb100d1fc613487f0918f02e407f89748eff07cc10247758efe266c3ba481d903a231c460437d94460df2566c46906712b2e0f981f5005907ee0fc81fa903b062440e41fb83f600b2564c323065d2b1e0b28ac28eff09ac136877e904b1b241c086cc900f20941368806958b099c12c8a869587081c10281ef04792a060b281bc922b09a448a437995020de240ec8c7119d200640e826d10011fee13582690ff52b0627f859a957f07a455ec17112712aee061836a957309a413d4ab7889a2a121bac6ed0daa0dd43794ab586d626ec1b24ab3811a022c13f455183e21542535c46508920f0e1e18a6a9557055c4914a9388ae2a4a54fc02b02d52a4e1dc8419153d12562288494879f2a4c1e74a3988b628e42cd4a3f84be2aaa490c41908da248451f46ef86ee1bba2a8c23d040514fe11e8550874f021429f83a695630edc2b844098ade0ee42044a9b82e20f7a3ebca9b0fad0de61bc86c88dc71b8c3664aaf811e0ea204ec09d065d249e19b89268a2f145c4ca4aad866e11224ecc23912951b8e1ba86ee86f30de4371493786fe276449b4a0584aa28141294aab83b62962554c327060d2a9e1c083830d99204e22b845310252a960ed828694771bec36a837f0dd9288e1bd83850d95))) (q (q (ReplayFast.packedGroup 6 0x43403f887706a2031443280c9018e004405b802712fa12fc29580d7130a017402f800d10da21e416b824f07b62a0c0c1840f0456112206bc02701ae0f6c0bf413f875221ca082c10510dd047e1ee818701b5041605680c310c6043403f887706a2004407dc18701d7036c071c3dd10fd036e2948ae305ad031643f814f00fe21dc18d80c510d6030c431810500b60044257895910de061c529800512d5035e03f88770186218c05b801f0046002405180a106460c7c43e893110f1035605e8876818b009c06281d7043a05f2062c14f10de030c431887310fe031403f887706360414008805b016e26141a38229004e035c43680d5047e066c0d2807f10ee0c6c0618863020a016c008826903c50356061886300b6041400884af0a22271406a826e81af030c431805b020a00442578511048207244e280d5850604e443340c580fe21dc43f831b0186218c082805b002202dc104886f015a0534254886d0986036a03fc0d707b6031410480c310c6004401480d510d60834439887100fe01ec08680ff020a21f4433886506520a3c06380c9142621b44378143030e05d44b284970416015203fc0d510d621bc00880ad00fe035c1ed818711fa21b40618863018a0834439820910fe04fc071805b0506254a071c0ad027e079400588e909ed03561f580d680ff01fc06b83eb07d901fe071807f01060c4406b83db0186218c00880b70052015417282db068e035449784df023d038e0148311016e020c0618863092e12dc06a834705ee0b6a06bc02901970c8407540c5864221bc056802905ee0b741ed82db002203144978af5023d03160618863016e0d1c06b40c390fe21bc065886b10e2030c0628027044213d40c040cb830e02b40c9887d063a05e4060886500b600444c0897f095e256400480cb10ee0f7452984910026082416b834701c5032e0bc80c110ca016c00880cb013e0314061802901f6082e17283e881f7129c4d183db006e03ea0c9c02903260c6c43b836103f1064e05681790182219402d80111302032c04f80290012064c43b83dd0a821244175820912f621ea0c9c36105c60b6c1ed82e5094d05e6065809f011a030443280c501860044014807b0212041c43e887303ae21fc437886b030e05e443b8a7705ca2b220bcc36107ca0b8a065c023003e00240bc80a10346082c43b887f0046007c0048179014200a4065831d10fa0d8419689a08197030443280fd02f2082c43b802901960f6c075c2f705b9032e1a5886b0182219402d80110046007c00481790142028c04284c70326032c43980b701d61242105c87f0326008c00f800902f2028405180cb10e60d2c43580c110ca016c00880b707ba0c6c05a886701fa021424884c701d708244de80ea834702d4433419386960fb20bcc34b10d60b540a7817910da0c441a5886b018221940088321064621dc43f887d07ba042447e4179819621cc0bc8871043e165a0bcc31f0182219402d80110622021426380b7004e05e40d1823f14fa0c8c43e417990f20c4402d8011096214c420189ef062200a400c830305360a6443b82f310e9032e00f8023001221fc06580a301420c8c51d40cb90fe03044328107069621ac02d801110c2064c06584af130225644bf84a5068e2a9c43b83dd144e0b5c009829f053a05e4107820b10e210ec2ba82eb08da21ec23c8702894b28ec0658029094a21dc574834b10d60f74060886500b60044083820905aa1242065c0c301820c7418d831710fa21dc43c80cb15c9064e004819308ca119c071419390fe0304432810704ca0d2c435805b018a030c00880b7004e11241e0858910da050c12084eb0326101443c8a1b1256021250dc02906220c1a275c0b709d624ae26380ea8b13094c0d1434b963e0d2a27ac00901c61194578434b804e05f2008c34b037e009c0be834b10fe074400843c5801203820fcc2f7134105ee0fc817b078903be05b80ef09650fb616a886a85cf00dc14b831b05ce0f6c168852b094221bc0568050839b02ac0284153945a21aa08fc3eb10d503ee49588748013002443580fb023e21cc089811d02320484433886310ca12cc43e80ab00b6054c0e6887709ea0fb44978569068e29a443788750386061c01b896a87db047c439812110fa04640898867015613d4432805b01f60fb404244f5863a21fa1f6c009069721ac0e1886e839b047c439811910ca016c090887d023a218c004886b01f60c641a888ff10dd054e17282fd05ee21d443b80371436297208fc86f02a6218c08888670156045c432805b023e21f4004886b030e002443581cd01f615ec43f8b0d09e9054e004886b02a60b560c3886e82a7002443580fb1146053e056886e8237054c0d140d9838e0792004c009163e053a004cb2f0011004610e88728013218c00880fb01360b54055800910f6046c06c892f093a015402782eb006a21dc528886885ab219c0898873022a0ea443e400990fe02ac07d8afd165e0024000800312e2071c437400980222cbc05580fb05aa013c004807285ab004407d80ab165e16244b5886503a20464439411b8022026c43d834b069a21f443b811b022a219443380ab14a22cbc2c4803510d102f618d887e8023026c0088a291655004643f8b3110fe0fac43b831b05aa004443e8121022a02f216ac09b165902f605e88668023) (ReplayFast.packedGroup 6 0x13c00982f7000621d44968a6907b60d1c57a892f0ad100260048007011a2c74437800701462bbc24f84f910de002400380a310fe03642bd8283156621ca002c86f0002001458b400980020824004886b001a218c00380b510ce159c43740098412020c0068863000e028c0028869016a219c4378189003e12f401784b309f221fc003886f016a219c05e8877063a15ec43e822510e50016003808d14a20352000c009000221ac002821d0a062caa002c073001200044358005001a218c00380a312d6000c01a897110d208240294005801e017402d801110d9000616a8007014621bc00582830b060b5400380a3009e01cc000800480170b54004800d10c6001c0058055000901ce003800d10c6015607f81a2800b21bc16a800d10c6001c051808f0a5a26044b588ff092e1374002834700aa05d417282cd07b60b8443b400b801a218c00380a300ba016c040886d10ca297c270400990de00240058189030e01cc434814510d5002e00380a3001a218c439810b0016228c435400b8012002c01a886900a70514003808d02f9002e006886310e6042c00380a3001625aa009c03700a5002e0048873001a218c003808d00ba0004005886d002621a40a3807300a6125c4b2807f14e221aa03fc20d02e501ce003808d030e05f44354053800e028c02740138012003443188730312004c435820d0bd5004e255800990e6004c004886a803f034c4ae8aee8013002402d886500be21e402e886d145a21c41f3846704320e6c224400984120034431810b000e028c4c08977001a218c00380a3001e002405a886710de259c4e28a1710c9004e006886310e6042c00380a305aa228a006c0d7001a21dc1ac887b10de01cc43581c3030e001c051801f002601fc26c83db09bd007e437807310d6031426b801381ae003443b836110fa0d6443d886f000e028c05a886702060eac099887105060a14439821f15650036437807310d6070c0c380d7068e007c24b852112ca0034071817500260b4a006c01f092e21bc039886b0386035c1a382eb10f6038c1ab800d10f9007e007800901be21bc039886b030e035c1a3800701460224043800f08d2032443e835d06ae21ec17580c700a621a401b801f02920a9443a40c98386061c00383190192040c0d140c9800e028c0754073801e002458f80de801b0c64290800701460b5c00680b5019214b2003c073000e267443b4073800e043a00fc00f0012037c10d8870800f003c00480070106032a003c00f0012001c104839701de001c0398873001203fc433859310e1001e00f886b01c621bc0c381c302ee259424b84e30a5603bc056846305d621ec0078009009e001c49f82d710ce0d1c0708863021a21f41918a7a81df003c00480cb819626c407d831901de21f207dc86f003e21ac0e180ad01f503be19180ef05ca0cba077c86f003e21ac0e18187015a29dc43f40cb90fe21bc00f886b10c6070c05680090636047c1a38351121a21f2039c10b01dd007e03981d310da21fc43780ad01960b94082886910e20bdc17f82fd10ee21ec43a82e7003d043e17b8876820b00d40c48053093e13e40d340e593b21002065c9b700e7012443780ad001225e443c805f019621dc039831305360624434887110fe28a44b48a710442071c1ed887310c6042c4c0897f05a20b5c17282eb068e21ec23c8388819701240048321014200941f580ca80e70124004830100e621f41918acd014221b443f8405082a17d2039c86f001e002443f8073038e0a6c189805f015a003c004898112fe04142b580e505ad04160e380ad13aa125c1ed8a2915de21a2039c073021a0e5a077c2091632218a072cb2301c9036e0e3898081af003c1e240c98206219a039c10d021e0702017c1e1041221bc056800f0012087443980d7019221c411082230432218c01780ef00e5035e439886d00c6219412b82410bd903260f08209015a003c11f81f71392143c288849b097a00bc1168862818f00d40518b2900a503160c380ad0936015200fc31b10f6071c05682eb003e21b402e80c510d6061c53b40c590f60bac4b48a6f10e60884431834d0216234200fc1c7015a007c516818710d5030e17b834513820ab4208407f85d60bb443b892d10e9008e1de83d8803f0bac53b815280232894432400f80fe21dc0628865001e0c641898b2710f9003e43f886f00fe21dc064886b07ba031c43e800f01ae041406188630022007c011818701b603fc4e68866801f21fc0a780c510ca031c43e839910f20414064886b00fe21dc061886300220f74007852310e610140ea886c820b053c0618863068e031c43e801f0046041407f8867139a027c53d4105827e032443581050412050c439807f10ee00444c0849b02f20b54064886b018a2194008802711fa21b45088a13034a0a0c4a8886e82f305c416680548287030c43180c910d60834082413f818e21f4062813f10c90416063887d018a2194082813f80be2c9a082c86f019221ac008898109ba21fc03f887700220f740c381768193031c43e80c903a621b443f805d002221bc05680c310c6075c439810b096214c4062886500fe21dc1cc856d10f103260628865019200a400c801f0046009c0be817f07ce201a06bc01f0046002405184b8818f009c082886b027e075c58d810510d604fc0eb80c310c6)) (q (ReplayFast.packedGroup 6 0xdd432a82630d050e3639282630f610e1e3f7825d0e490df632a825d0d490de6456881e86eb097c130864e86e71f1c131874086c30d8439f82630f890d8612f82610e2d0d2e1a5881b04ba1cfa1a5c26104b21cc21a1c7f708422b5a19ec15712410b4e169870904c61d9a19dc33b0e6e098c3df433b84b6097438e427f84fe1cdc130882084ff096412e874684a3278c128827e865b000c481432b931210c422b84531026203c1e8881685c70ae4171874686530ca438f825d0f810ca6131825b0e710b6e16d870b04be1c1a18cc3190e3e097c3a4431984c2098c3e6416b805600740b58204801f003c34a431184b61a0a117c4471575080e1178202820b04143a1400f8d861a0c00786a4861f04ac4ca42f38846106c3f642c5858a06e2173c0b315310b8e13187ca85b7098c130876885ab1dd424242d384ba096c38342d182560eca166c71f08461d5a162ca9903750aee1d088c884cf099c37842b984be098438e406b8cbe1b6c035868c854f107c20c885484ef1bd41c086e68107020c13b825d04c61ee2152c02b003a05aa0aac1550829022e0458aae853f098439a428b86560cb4050427784c2020a082c3a10209036e21180da84df076c4c9426786ee1b9a12bc2611125090e19b8242849f098c485424d883e03ba114c7f10ffa1fc41368818825b1cbc0968818802f005c1144225802e08920fdc01703f502c600b80b08027005c0094245802e0f0a121c01714d508d600b82a48463005c40340cb802e032a117c0171595085e00b82b8841b005c52341d3802e28620e7c01713a5028600b80a0805b005c0164047808e27a209fc2b70e9504ee3138576825b096412e873c824f0adc04a842f0862154c1e6411f831e27b2054c457043d02660ab89f88097011c224404982561b32023c0170791008615b8836802f0124010823b0b72008400b839f0152026402580470c4211844a040a9813200841c385c2813302a401083a1002d008601085d101320b9452d80490b8211d424a826505250266228844b01520e7c31a821701320dc42e085bf0b4611b4102857701ae16ac0c78a568133012c02389a4812f1204109404980420ffc02485d1047a07bc28a85751236025c4a6839f0132170c4e78a4a812f01242e880970b92169c28a8575123615dc2ae854f047a07bc2da826504d208d42d885cb13c614942d581970b9e106450740998ba228e4054409787fa008203dc07b00a1025620f811e8113107c1db86228093170404c85d1015202240238049045e0994118813f133628e42e14089812e090c1c085b5012a02240258049008e168409d85af113a22dc459845708e208342a385810632043428e88ff0515025e12183810b6a04b409385af08e215dc2ba853b123613ec04b88f90b6209640e940978b5e008417285b5012e02540258343087209fc53c8a8d074609ac49c81cf08662402121c3810132025c04a8047068e16bc1c688f9115209dc121804b00922b9c106834d11b5090e0238243114e0d344814099813216d404b809507fe09fc12283f704d616e40248625141617ba121c04b0092011c121424587fe17fa121cae71155031609580c4848306644f142358092011c11e81ef046908fe12d825d0e4108b63d782630e4508ae226844f10ad07ee42e81fa84531124112c33d067600b2111c26b04c20a9a110c175111a086210fc44b1319046608c824d160d087619a83688437098c3de4219806602ac027420f841e214c21187ea841f108420f87d881930324144420b84ce26e455f41a7834e28d455f420184ce14120f0c803083e1ffa0ebc2690391074e13381e908e22a1c51985770a0e258c12241c98512264428a41c184d625220dbc26904da1c920dac12b13b5069e133824480ff224c2a2844f05620dfc03f83b301ee0aea0d1c12b1445067e22283ee81c7038c239413382661be208dc441088e046a0c9c26d08b5063e20f8aa081bf116406f418388a62c3a0bfc1b7128d05e60528aea82ef0d2452a417581e2067a0b9c0b313a1054e20c8ab6829f02e425a414b883e0c3a0a2c37d06e9050e0d48af2827f10fc536413d931e0f4a099c6630d85047e15b838113fd043e27f82128217117c31d410588aa0e0449e40fb886e084a077c44b150903ae22683b7083e052c52440e39322288a070c38313e5037e1dd8a4081b7098c035891f0369036619a844881af108c58140d586f21b8c37240d3847226fa067c23b0402110423d401f876e007a065c1ef124d03264a18212818f155454d40c586e6167205ec3b5082502c61e484168107020c38a82590e25020e12f825b0e590206131825d0f8501fe22782c480e701cc3ce879300e60ac43ca40738f221e4a02ac0b100ed014e17b899c806b02ec06740278c762ab454d4019804e00640b5402f8832102200fc2b70799004e03383271441004600886fb0dda0dcc379401180221bbc3724011870229fa007c18f03d209b412d8242801b09ac552400b86660adc1a04009832e105a003c1630409001605780da80071a4c135826d0d4900060008b2110dd00060038003016a0002001c86f030e001443540018002001c005887910ce02f443b800d10c600244358003092e12dc4b2832d027a0d141a383db164a15a2005c31710fd000e433800910d60034431800710de000405e88770146) (ReplayFast.packedGroup 6 0x1aa2044c2b701110806095820085030dec355425388da15d427d821302e22104544876284871eac3cd811f0f49066e50f82bf033508fe27d810a8477208441a812b0e6d08be12e8a4e816300b418280b0843b10bc09b42078656242c20f87ba8407107c23f41f983c22bec410841f1035079620f84210fa1073e20f84210d0d04764c38a05023a094a0d0c44105b208ba0b0c1610cc9027e1a281a1013d04fe3a6813f0e9d04660e782ed0231073e48282eb120d05561c781548387070c136826b1035070e3f982690ffd06ae36282590d6906861e38410821f1174242810f0b35067e0cf841f08421f3a0cfc7db0846210a0cec80104d209ac3fa417d9066161c3f0416b878a0dca0b4c4211621058637d812b0d8905560a289028093012435b4137889a2a4204fc2dd068a027c0aa411985d22422089c75d04c61f7206dc36905f20dba06cc44105fe0bdc11740cf93860daa040c20702c6080a03cc42312ad013e11f80810e75000656e800105220a54089809b0502000447c40198782054200bc67707ba19f2000c1c3019e04640ff8157073608ec11b804f003205a40b0816507aa01e40a88a6f0526099400b8001130e25541b1819d00520e741c6830680030004412839105060b0c06d80d9009a228445a88890812225a06cc13701b205c433040db8cfa19e4545867a81b304dc0c3819f01b205c422580db0db903663818171026d0066067811903fe08ec11b804f080211941498503072220941dd8019054a255419a821d14562ad2067c1c3023207fc11d8237009e0a0c06c816902ca01541eb8079052620941c8816b019d054619c82430059036620084650782036208cc23b072208140f981f513f208ec11b804f104a04640a8809b126a26ac0be8adf030a0e7c08a81cf1502066c0d587650eda06843b84151809e08dc11d820503ea20941498441088e25540a88adf030a0e7c33e86690cea068622b893c8233209408c81c30525046615e8441088e0a0c147811902a2226c0c2807282fb05f419f417f83f20fba0a3c26301dd01560a68642809f013c0a3805503c9051e02781470efe0a54149826504760e3c0a28ad1067e0614067818d040a27e40f386730c9a19f4335845508da097409d4147809e051c0bf8055847602d402a83bf13de10020bfc1e5028f013c14a823b071e05141498969046e0a0c067814702fe05940b483d714222a541e8417f819e05141c7817f057a05ae4c583d0819f2be4321840080ab0efc4e3404f809e27e40b583ed009e1dfc56881a10716033c0a2817d030a05143338055035505f604d817c867f0cfc149419f8d1e05c433f416b809e27e40b5804f0efe0a4c207823b071e05141f681a1159e05cc0d5820502322204327416b809e27e4207829304760e3c0a283ed009e1dfc0d0819f03f205ac00e8119152a22040d5864e833f103c11d8401009e2b443bf8293067e105c220819e882f013c102440f809e081a1f6c1c3009e1dfc4fc8ad482d7268419082e107e205aa0f2c2910226162a027c04f038702d449a832e826f1a8c3508651038619fa027c295047605141c78283052625a41dd804f003a011402081370585013e14a823b071e05141498969077607941418a9505860fb41f88af7009d102607f80f70172256a1f6c29504760e3c0a28a9503fe0a4c4b483bb03ca0a0c0b581379342013e027813687770a4c0ae81630776058c0b28283152a29d415e83d087772b4c54a81ba85871b4c32b86850daa070e13183ec809f23dc0e1804f00620eea0f2c3d70585013e056818703ca266402742c3953e0b0a1e8c8811136195c32d82b10cb10f0e47b8187026f239417488e68137023404d8136800300cc0188000877700dc447439b846e02464af8090871b027c4b9424582ca081a118ca15048a08c21c3c385076624ec48c437787860e1a19ec3bb0719054e1bb811e80430acc010400f801e0cf437583810df102a613083d0801f0cf400781530d3a1a6c1c180a882a7003c34a865104c2054a054c3fd0d2d003e19e84570152003c1ba8689083a087a007c33d073602a4341841d0a2a15dc2ba85070aba246c00781f1141e1b0433683f515261afa202c41d08361a1a054c46b158e0cf4235865d04ee10641f3826101510f9e35d83810d790f4613588ec867b0cf4350833d0d860f44359813315890cf619e869507ce19fc12f83ed883a255a1f3c33d0d2a11ac328826107ce2b1c34e43e78832255a1eec671023e19ba19ec3ed07ba11ac11e833d158e115c2368577027210141c883e7117110161f6846b067a2b1c22b846d0b021474202800d0c9d101622b846d0b0214745848a1d0e0d0fb6235823d067a2b1c22b83ed0d0610744c440df82e2037a1f6c8f901050f9e095868b0dca107412b43dd87fa0cf619e86bf08ae11ac23685810a3a08f41d488f904fe1fdc14443d9830e23ba1e8c46b0aa10f260ad87ba867b11ac11e8457067a081a1e2c26104be1c621e1c26104b21c8a1ddc26104be1c42115c41d160500f6052803c834f09640d341278702049a0a1c0a5028501be225822a804f117c013403d807a01ba0a7c033029d071605781c48753197c54786be84370ea412e821a87531ccc12d871886f30974388429f915a0a7c1bc43a384be0964340439b8d760e0c35b437d86fa098412c8652872f)))) (q (q (ReplayFast.packedGroup 6 0x7e40e48287020602bc0e3842b0a26020c05f83ab0e4e224439840838c5212c200bc47d0a2a15f4273800b07960084008800f00de038413d88eb063a06940ab8017074a020c05f87890c221ffc41e8171085225bc0c540bf82560722041c8eb074a28e428a857509f615f4273827b063a002c0ab87270bba1c343ab873f122605c42148abd03ba084405f8974802f14542ba84fb0afa155c273800b07960084008800f00de038413d88eb063a055c314879b0ea6202c4258839122605c421488ed157a07740c18211024602fc55140118022002c0ab801708fa280c1e5806f02c60574010844d08a2145449185770afe0ed41dc81550a9218c4426885503e2054442383a106f60eb200bc00b02ae067c141806f034a0f2c00581570042106400887a108a218bc42688110eb20b7423782a70afa15fc0b883b709ce155c2a483df0316109c21480ad03c60e9409283b0802300041fc801701060f2c0058a6f000201bc01080110d321b5c28a800b07021b742bf854902e20b9c17f83b3111203dc44b401180c2000400581630e4e1d5c51880110e61005e0418451079611ac01087970702005a041c3cb0002002c0378163004218ac3cd880b109628c4414801182fa0042037c3cb0016055c010806f06c2073c0cf406f87960b7401080830016055c23e8a0300dd020e0b480ee8043020c007841f0016055c0cf802108a2107c2e2846f0aee153c1e982b701362822010c41f0016055c041819f14060c641fc80208137065c05e40838226026c005841f02ae114428a8a030b8a15dc1dc854f07a60adc04180008137107c00581570a2a03bc50185770a9e0f4c15b800107f20184000809b03e205f44f341138016055c20f851501de280c2bb854f07a60adc00083f9022503860b182650022070a037c7d504c61d5a010c41f0016055c501800f080614542bb854f07a60adc1598021027e0f1430f806f1011026e3ae825d1061020e1fc88588017020c0058a63001d020e04d808281b30b8c07740838016013c04189f904fe03ba04dca63009e002c041809b08fa27e406c87f7039204ac11d87ab02de205206cc7f70ec21cac3ad870f0e6e0e0422b81e91122094c0c68af88137002c02780830d7d025622a81528107298c0058083012a27e41a540958106002c23580950a7e098412c8a0908fa0adc0708a4d025a0fe439c4095801611ac29f800b01060254504845708fa0adc0708153023e2934096829f06e20814223809b04ba06dc15f874901a212b204dc3f9104502564fc8376810702541268083001611ac28a80ef0b02147404d853f0a2a15dc283804f02da2bfc354409b8e4e27e43f981a310150256005824d0ffe020c007804f0a2a03bc2bb850713f2206c0fc8a31031a2be441e4093831a2452041c0ef049a1ddc22b800b0f1211bc02780830aee141c4fc8aff0f0101be225822304d624a4091812900de24940e3831d0125006e42484230fc500460b282408017063c0058011037a02cc0dc807513f2081400d811b01362b52008c00b0002299c28a857512362b44228804f08d60bfc1fc820503ce0364008818504860254149828f03261e8a0c7cad10016000402781b9031a27e40f0818f0e1e1cac39b8a3107f21d8a0c7c04f0a2a15dc56c818e83c311f402785150aee141c0f08afb0d390786027818f906a20bc1c0818e833f087410f400b95a2002a0cdc2b707a502461c283ac8017024423589f9001505f61398271051505b623e819b02f9020e041819e82d32c4c0b4880482ab1d6456d882c80df112c2288594809f11ac10281ef009e0ff40008244809f013c568846b1585013e027846b052a14fa027c46b001626b4048800e8017002c027806e8107107c210876a80df020c2288155000214542ba84fb02fa078411681f300de09b40f4846505b223ac15f8213073e03440b6836f08860fba0f9c5150aee153c10d868104c60d9c15b873083c305f428a85770a0e114410f819b8fae107c21087bb0f662bec518818d15f21f520bec4510676087c3eb819b02de1edc211880c82df09b40b7415585a60552041c17d03c2020c07741e18686020c0e785150b021474007819b03c205be28a857509f615dc283827b11d60c742288403146207a457d8213031a05bc57c84ed0846213a0f0c1e1154a1eda0cdc82b08461efa0bec08302ab114428a821f0aee067c485841f0ed501be1168a310651013e14a800f0c860ff40cd8023811a26da005c02302aa081435a844503ce013c037820f0b1a14f423f850d0dda1a8c1368afb0e02063437080110016104c0be415580460a5413c823d0ff60ff40aa419f8ede108c3ce4023840a008c56182dd03ce067c0f98451043e086c17c822c83e70cec1338956833f114423e819f002211b42bb8b13083e1084103828f0faa28c43d94023840a0a540fa81f304f2003c11e8023042e0e3c0a2832c85f30b4c1948a4d140628c415b83c885bb0fe400042c584c22a5a0c2c1b9029a0612149c2930ef90b0e161878e812b1dcc3c3845701290b0e3c4878d024e1e2a04ac7830f0a02543c042bf88ae07a451b422d845a096c1bc41d5811a0754162428185021ab20c2c8f103fe061214ac3fd0001091611e8244847f229411f854c85271de43bd81270eed0a3e225811f08da1e643cf857706662ac20c7c6af031e) (q (ReplayFast.packedGroup 6 0x1b6055801311b200cc18a810300be00c41d580c100da05ba038c0390026236401983150206017c03888d700ea020c1d0816e80eb020c00988d9053602ac01983150206017c09f84a912fe14bc16b8303084a237a038c35915d9014e05588950072004c46c8033062a040c02f822102ea131c260808509a604bc021c1d9119d010657688d68073225407b8173110d00ce00988d900660c5c46f403391be00cc46981010026236402f889503a201c44438039014e014c44a8071110e03dc053804311aa00cc46981d10202010446d88dd0026236402f82e505d6260446b814f0b1e227a038c04302e62352029c91d0399010e01988d303a2040402088db0026236402f803785da02ac48e80368067010446d88dd0026236401881210646074c466803311aa0a641768037092e147c2b988de8067237409080310646074c466804111b6004c46c805f112a02ac01982eb11ae237c5768a3d03960d1c463889e8067225401988dd024200c419181d3119a073424c84a302e6221c07b80868083237417f80b480770fdc1c4403594ba0d4425f852b1365004e050801311ba0c0402980ad119d004e01a8887006201dc44a803b11aa00fc1c988af0176016c01a888711b600c40d28043003a010455488c108060bb406688b3002606fc0ca88cd02820644274848d052e031446b4043806a221c0188074807700d40218886806b03a446e803b006a22cc44a80f7017603f4046808e806b236c01a88d705d605e4040830101aa01c201ac30101aa237446d803b014a225407a8035011602dc46a40e9860203560528052818b00c417b8325065d014e46c8895006600c418f832f05ca014424b852105fa00c446d88d502ee014c46b40c1912a00cc18f832111b2235c1758349134e0142045c1790732020604588ae80cf22541a383591602227a021c03100ce0a8c0408042816f0b941a283f1057902d60188ac88117225407a80bb092e126426084a301d2225407a80310212041c46e88d3064e083404540a380622674564843c81430c7c01882ff065d023e44a80f111b6225404780ab026200d446e88d5147a235c17580cc811f03f444a80bb113e02ac0a784c501d102362c284d4806f00dc0e6408b919a021e0a188ce8107237c0e388ce80e30e6446e406d837e0282024c3230a8501160248656807b0bac1a689a702f100ee1cc88ae8063237c05988870062028c022803b1486014401d88d7063600f446e88cf038e02cc4438059016a22cc051849700e214b407e88ae807700ec46d803d11ba0d54045403d919e071c05988870062016405a88b301460c7408184a90a5a128c269896b112a03dc4e581db025d00ee02288d5119e071c05988870062016405a88b301460bb40e684970076237418e81030a5900ee05180b3110e02d4459804511aa00c417681cd0076127426c84990946126c467808f011a01c445780f301fa00f40a1806d025e28bc46c88cd034a0a1418d8395143e234c46b824b05520bdc1f440718932128c24b804511aa233c0e380b3110e00c402c80b51166028c04381c50a5a234c07f889f018201c4184808280e301c40d48a251199021e18b80838732236201dc49f09f21264251849b119e071c40e88c10076267c0d6830901e6077c46c88af024628bc1cc831d11b9011646781c70166221c0188059016a22cc051808311ae0c6c02288db05d6073424b8499093e071429684a309f2234c08180fd01fe2374457889f010e23044cf81ad024620740ef40878182021c4dd896d08d2089c06a8234808b020c46b831b119e071c059888700b202d445980a305f602dc06284a90946011402c8031103a25aa062c0b51166040c04588dc816f02d445980b7020603fc46e8357113d02de04188d70636233c0e380b3110e00c402c80a30952128c4b582fb0166221c05a88b3103a01161eb804505820a940d289cb1129020e46781c70166221c0188059016a22cc051808f010e0bbc1508aed12660d1c06282f106b20d4c46e889f063a040c4b58a61103a02dc0a48082818b2bb41a382ef119e071c05988870062016405a88b30306163c44f80c5062e23641cc88af12c62252062c0ff068e0a84051808712d6298440e80b7018a020a0c1c0b51166236c1a388cf038e02cc4438059014623741d5831d02060e9a0bec255016303b4058416f815625820b6c23711f1059622e8213158225120aac165009d054e136810a82a3000411e413f80be0c4c4c0412d91ea061c47141298fc604ac3e540bd84be120a00dc1e50035024e21b809301790496227856e8237113458540e18ce20e0433a40d586ba0d8c0a440c586be0d6c0a44089800208f41fb8001047a11e404481ff01c2000411e80c5008a11dc4d740c5811229bc000813901aa031457b811307862c22062c6cd0cae1b2434b86b70d9609ac0624113917a0ba445f40898112038400089f907160af457b8112811327e40008279045204b409c80d50716226445d80cd0111044e13c80030231038600083fb0479022634b86cd0d6e1a9c100865680ff108c03f4083808a00b2037c66f056e19c2010c44d0111005e0cb8250802301bc008800f0796002c0ab802108a2005c491809b0696067a00bc5150b0214742bb850700160f2c0108011001e01bc070827b11d60c74201847d002e0f6c31f8af9031a) (ReplayFast.packedGroup 6 0x2b8203bc05f00b215942b184d10a72277c18585dc80a30124035805f00b2017430d86110836184c30b81f100a21854230833508920ed4299405180d6012402883ff0c1d01262f4806b0c3a19144ef84cd0ac21344130805f00ba18cc03d86490092192c20d8074809318cc264898300ee1834266853709e201ac30e85e904c2017c02c805d00120ef42fe842303660abc024407b8bd201ac30e864513be18cc2678261089a107c2c6407780d6187402d805d048d01d6205842d08fd01be1fb85cc80d700c42e940398072276438140398a2a1b7400585810a3a15fc2a4857715ba01bc18c806b089626d401c854b08460bcc16687e5077a04ac065828d00ee076c3ef80750fc901de3d487ad00eb0dec15d406f936a07bc005815702ba058c03a845108de15dc2a788c300de01c442a406f8016055c03a845108de15dc2a788c302aa07bc2e283b5149601bc04d885a80eb002c0b1815d02aa01ac4da81ef0ec6213c13080ef083601d201cc00b00ee114403581ef02ae00e43f387df14960ed42e287d4807300e437e407780de14542bc806b00ee1a3c01cc0390a2901de22587e7109e00d43b1406f8a2a15dc035844b136a07bc005815d02c601bc3b1884f04c22c1403ac85f00e3065c05889f080df145400581570aee153c03782a711860f4c42a82b710b101be228809b13ca099451c800b02ae1714425406b95ba1b02034c03700de01a4035825f0e8a04143a0406f80222b74035825f07ce01ac12f83cb058600440f7842102b60f3c1da8a4a80d71144210821e80d310840a340678016055c033841f00d201ac131819e80d701a4033806b0e8a097c28a811b0aed01ae0058157083e049c0b5819e80d3019c20f80690e361144093816b043d01a620f800b02ae067c130868280cf0b8c033871d0fc61f2c09483870d9e01a40d182890f7e099428a84890aee039c265806b13b901a628c8579153a0fe43f3406788460362031c14d0371014e1eb88fa808b193c341812b0d1500fe01d803f06fa0fec1ff83f70d5e00b435880eb0d5100fe018803b80761aac35a803f0afe1524356828107420eb201dc03f0aee1aa401d86af0d6a112c32980d702aa1a0201fc5150d6900ee35a85150aee153c2d98653002207bc354800b083e093c0ab86811186281c0ae81630d660064358402f805e106420d840502aa1b6a017c02f1402153c4618157001500be500802f00761a34225854b052a0e5a01dc1550a2a15d448d8a010896152c2ae865f15b6098435786bf03e2000450783f90df900be20e844b005e096c2a5402f889608ac329802f089610740d2854b02da0e5a017c44b0456194420185150afa155c008800f089608ac000804101be19841fa865e805b00fc36a80010d6e00b434b8657008a02a2016c04100021adc01f86d5005e1b4c01d86cf077a16f40aa804f019601141ba8685028a1144016403f807e00ee03180530daa019c03483b7007604dc20f86c680db0edc09b403b82ae014c36a8283079600bc36980410076034c34b801707ee1a9c36882590312082a029c3cb0a2a014c2ba858102ae246c28e804113f211ac01785bb0d4e09640eb899309762ae40ec81dd063a040c258851308560f6c20040538a2a15dc2838451005e1b4c02986a7012617143634053879611ac28a80390d0a00bc369863f080100e612f8038805f014c017842500cf0fdc368402f80ce000435b802f0d4e09a43678419089a195c16286cc805f000435b802f00d3098432b402f8d9a01b403380010d6e1b3c20c844d005e152c23f818d0b322a3434b81f700d2195a036c00100ce1b3c22680410d6e1a1432b80450456145a033c3fb00a5018e00086b680a7195c36a844b00021adc13085150aee2c14363404180c60fdc02080530cee19f4077841f0cdd018e338804100a619dc33c80210cdd0106338806308fa014c33b80670cfa1144337806f012a047c33983710a2a15dc2a7801f0cf2010409e406787fe018e000866d04c21932029c3fb0cfa038433e866f00a6055433340538cfa11cc2bb844b01ae1932004c9ad0011014615889368093108c4284043866e033a020c1ef034100fe1fd86ce802f07c44f281d5002d00f607186ac80130024533403b8d9e056c342403584c600d201cc90b0aed00de56e8010806b108c247402d83b6265a004c3bd0012057c0b381fd060a00b2019c119110a0ba44878481122100c61ff8000802700c417b80128063004c018899c8027004c01a8033116604442c84035806622cc018801302222b7409a4013912a227c05c801311b2235c1898033116600dc46a8a43006a237408a8049007e26cc293852b125e128403d88b0806f227c46b8173110e004c46c8037007a236a01bc0a5112a02e400988d90626017c01882fb1592028c46e810d010625d2019c0330206004c46c88950072235401f8083006e00ec17282f511ae02ac028849b027d00ee01b8083112a00e446a803f0026236401983150206017c0558981093625dc0288a430642019c01d82e0806f004c46c805f0072235401983150206020c01b88da807300cc08188950072014c44f804113d625dc49784d7093a018c03e812f00860862031c03300a6227c02088950172004c46c83150206017c055897480830d1c1a8804080a700e402988af00c6045c036807111b5))) (q (q (ReplayFast.packedGroup 6 0x4c01a888b0f1100d61c185150afe15242ba84fb0afa155c2bb853b0af2112c1588341086a10e403a80350ed21f3403787c880eb14542bf85490aea13ec2be85570e161d243a2806f82e22a6c04b809080db1ffc3d8833d00f101ae3d98727061e202a031c00f02aa000401682db008a255c03184230eca1db40da870680c71ddc38681b50f35017e2358150801f0044007401d815e0072007c001001e1a7202ec0190111016e15a802c808f0184023403987f200e202cc3e307c2120407d404988a2026c55589f8808f08dc00c829103aa09d41454017801605a40b1895f03de005c011c9f101da011a00bc5150aee153c00581571186107c36f400f8412003c0248023002220ec00b806680930824008802304fe20840f48209001e115c3c787f71462210457c818d027611ba011c04904d60824008800f08ae11bc13d88eb0aee160428e8023050e0ae413f82610c7e1d8a011c50700461c3c0ed871d0ec62be40c6863f122e1cda011c1c7063a100c4ed8103015e10ac28980228093082400883db08ae11ac23785810a3a01640da800b0e1e29bc024405988ae11bc2c0851d0aea13ec2be855704d609ec21388eb0ec209844ed8287024600144bb87ab02e22af4108843703da29741f04057815e040c00e4053889a108405e405180020064007404982e20122022c38316290056236857f0a9201143da80150e210116135817106321f9405f871e802b0e14168400980120052002c009000900ce004848a805300245304023801212c200ec009129d0066016894b04722094022801d0052298c000802302720144584801907e228a41e14019808a00a400e894b14c608e4000813900a2058423985770a9e0274173815703de0ea42008021118605ec0b18061037604cc00c819904fa24340194051805200740894045929608e41c8402983de00a4102846703de014a014ca6501c900960b08021808a01a41d4401d804200a4156801d03de009401581fb055608c457b402180a20b7c0f789c100420f92028c3eb1381013e53780628043110c19a817e803f013c010803f003e1b1413481ab00ae1474370807d158e1c02027c01f0d8a0104010803f0d2209bc28e81ab0dc2108c376844f08fd007e00f82dd0e05007e14a87010dc2008401f8041009e2b44351815309fa153c00f86ec809f008401f804f04ba1992027c2950e021b8420f815700d9008637086ed00b21c040288691009e0b74332870304c60082027c0510d22016438086e103e20104362804f04be01f2028c9f903e217540ae816300a201c4382405182ae016c37080590e02107c37681f11106153448d855b141e014202dc6ed0dc2016438082b7083e000436289f902ae0db4130866480b307c44fd86fb0dc21bb4348866504c601fc1fe86d480af1994362816104c20a22028c3f90e05013e0ad842104be076c28e84f304de0a1c0d88a0d007d012611e8012801300242bb807480130024024807b0a0e0144035805700b601740ae8163048e181c0cb81f102f9012602780490bee055c277806b00b2017412f81af03b617c2027c62d09de01ac02c85f7148a17c2004c00900d6112c02f807700de013c2fd825f161501be277815700de132c03585d713be17e203bc07700f7002c00440778a0e0144035800900ae016c02e815502c6091c30481fd008d01be035805900ba097c4d4405f801214d4037841f01de01ac13085de80a3017c028862f00ea15dc29a806f0c71014602f80510011017e004806b00be14542bb84cb0c82277c2f3405f8012157c004806b00be17341f8862d0a2a106c2bb863704ae179202fc05f00ba1032035c06b00eb1454004406b8b6e00242bb8295006e141c03a860900d62b743014075801218b42ae844b03e201dc32380750bca035c2fd40778002017c02e840d07f21732037c05f00b2107c4fe406b80b6017412440518a2a27844eb4049809e002603585b7009200242d640498b521694130805b00b2012407c84cf0a362652024c5a50256171a004c06b00de176c02486130c220024302825d00a20fec30c405180be016420f82b7024a14dc186400980de01ac02886110c26017c02c80090c7e18642e682b7076e02640a5406f80de014402d805d0b4a09844ef84c909a2260c123807b00fa020403b860881030fec024407d889a080a03ac19700e901ee3038077832e27a4222807593e20e4c20a406f80d6185c028806f001218a431e841f0bc60984226805f00b215bc29b830d056e1b92037c6ad0092016c2f989d90c020fdc0d385cc80a301ac02d805d00a201bc03a860b0c36091c28584cf13be190203ac05100de0124035807700f60fec02d805d00fa01d412384190c1101f602f805d0c0a08bc30c407b80b6017435682470c2d01de028806f00be0174284850b0ac2133c4eb840d0b9a012403583f30c32277c31e406f8092017c02e85e700de14242b089d7081a01dc2f2406f80d6016c02e85d9048e176a028c051009201bc2f3862f04c2190431c89df089e134423f841f07f6191a037c06f0c52012402f805d0bc61b94130844f149e27d431e807787e61732037c04900be01dc03d80750bc20e84203806e80eb017c02e826113be1334268856100e901ee03d804880ef012403b807b883610641fd862c80ef0cd4024846100be017403b840b076a) (ReplayFast.packedGroup 5 0x34400e839f06d200ea00ec1c114b203fc00e4013892613fc2cf8519090e0a2402b8286800f001c0094051806a0002012c02505a9013601287f880070094001400788ee001a025c0250d7501260128278808f009435c4045804a1afa021c0250d8100f601286948037006c3944033804a00d4001401f800e11e400940098066007c004403b80ba004a01cc013005a017200dc01b005e1b9a01ac9d9000d00c600383fb0f4d006e3728007004a1aec095844d04c227641ff8019033a0b14144841f0a3213fc34d800707ee21143cb8153104d004e00389d9000e004c1ff80018002006413c4013800e006c0208031002600d41fb8a6e806301041ec801b800e00c400389d90006005e01c80068023005c00d80111211005e4838017120900e61ff8018806f0fdc0034035919606244774019800e006423c88f8803307c40008019023a001c0f888f900ba11dc02183f7066a2312017c3fb000d00b61ff8006804b00c4003402385ca0b3a010c2c90059007e165802c80370ba4016401785d600b200ac04d00590046176802c801f0dfc016400b81662672003c01f0046005c023800b002e057401181ef000e008400789b500e1003e008801702aa002c0ae802303de001c28a857f0a92003c01083a904ee00541d7839f00ca089400d84690096037406d401b802227dc37840178a2a160428e8041002200bc00b802500ce006c3e98755061e20ea017c023046e252c011c017005e0084030803503e2001c0114035806a010400886af002228c434e4035802200ec37e402f82d2004428a85770d1a00442258b030cbd009600880d88043005c008802f0dfd005e1fe800e8023004428a85770a9e15e4010844b15ba298c0ab88c3004a1aec00b841f091e282413080490ebd005e01286e515ba009435d875104c2114428a85810a3a0f2c0d1821f002e209a012ca630a2a15dc2a78157006a00dc01c80250cb100e656e8a630a2a15dc2a78157006a1ae201bca630a2a15dc2a78157006a1b62012c57f0a920e041684021806e00f41e5806900ce1eec1e58069007211ac0108715004a075a010c0210a2a160428e806903461a0a010c03d00720f2c03487c90d5a00840eb403d8796004400b803901dd00ee1fc800e807311ac01c803b07460c4201cc46b1586004423e8157001e280c01c4035883e066a00ac03d107d003e00c803500be01440078155000200b41f8805508a2145402280130b0214740358063001a0052035c00f02aa000419e803500a20fc428a85810a3a017c02a8013005a011422880ef00c60054211806a806b0004228802d001e055435d838300be01441f8805500da)) (q (ReplayFast.packedGroup 4 0xac0c3818111c1002e00480350d390016374803500320134227802f0dfa1a7c36e800508ba107c01f82590b290026000817104d62a34087859b086e031a003c3b7004d001600080370dfa00140168019009a010402180530d1d001600b86f7009e0124026802d003e0104374800f02590006016802f006a001400f80190002000c15e8010800b0f6c2128005006a030c3504005800a00b4017801900820824001804b008a00fc02d823f083e011a002c429000a01041358459147e00340b881db0a32139427f8555157a08440f581ed021a244c02c8159005a00540108008800b001412c802d003200fa002c02f084a0014020802d003200fc0168019007605c400f826b07b607a4085816509fa0e7c2838afb031a001c3f4809f14e6104a003c209005a000400f81bb057a002c0084005808200140b8826b003a084401c844d076e004c0f6817104d6109c2148459068e001c1f085590a3a0a1c0148288800f0344003801f058e08ca00ec171000e007c22c85010926155c2cf8b0f14f20b1c1cf8039066a0d92009c4590ae213f455e4005800e007c1358427085211641988439002605c455e81650192140427f839f0206155c28c8b0f050e0b1c14e834f000a0d944bf80230075004e21c826b08b200740098214803b00b41988007003e) (ReplayFast.packedGroup 2 0x168003003200d40178037000a01040228043007e000401e4005803200ca001c0370005000600080068007006401a8005000600bc00480310ef201cc3cb83b708be00041e684db0049002601a80090035000e0028019006a000c01782bd00a200d4020800b00b6007c00889c111e6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16002 : (runProg 6 (evenMask 217) (s16002,get4 s16002 0) p16002).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  intro h4 h12 h28 h63 h64 h74 h76 h84 h90 h94 h104 h109 h116 h120 h127
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u119 := (R u120 (R u116 (R u104 Z2910 104) 116) 120)
  have u118 := (R u120 (R u116 (R u104 Z2916 104) 116) 120)
  have u128 := (R u120 (R u116 (R u104 Z2921 104) 116) 120)
  have u88 := (R u120 (R u116 (R u104 Z2923 104) 116) 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have u110 := (R (R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126) u128 128)
  have u46 := (R u110 Z2348 110)
  have u112 := (R u126 (R u110 (R u109 Z2377 109) 110) 126)
  have u106 := (R u126 (R u110 (R u109 Z2380 109) 110) 126)
  have u102 := (R u126 (R u110 (R u109 Z2382 109) 110) 126)
  have u78 := (R u126 (R u110 (R u109 Z2384 109) 110) 126)
  have good : Claims4 f s16002 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5433 u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,(R (R (R u90 Z1336 90) u94 94) u122 122),(R u116 (R Z2716 u84 84) 116),(R Z4343 u112 112)⟩,⟨⟨(R u7 Z308 7),Z6928,(R u7 Z308 7),(R u7 Z308 7)⟩,(R Z1605 u127 127),(R u63 Z3231 63),(R (R Z4770 u12 12) u76 76)⟩,⟨⟨(R u7 Z713 7),(R Z7734 u28 28),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1871,Z3577,(R (R Z4892 u12 12) u76 76)⟩,⟨(R Z967 u84 84),Z2254,Z3864,(R (R Z5104 u84 84) u102 102)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z5515,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1375,(R u62 Z2790 62),Z4478⟩,⟨⟨(R u71 Z333 71),Z7223,(R u71 Z333 71),(R u71 Z333 71)⟩,(R u65 Z1689 65),Z3359,(R (R Z4809 u12 12) u76 76)⟩,⟨(R u71 Z751 71),(R u104 (R u71 Z2010 71) 104),Z3642,(R Z4935 u78 78)⟩,⟨Z1074,(R u63 Z2407 63),(R (R Z3895 u12 12) u76 76),(R (R Z5144 u84 84) u102 102)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5638,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1461,(R u121 Z2957 121),(R Z4659 u112 112)⟩,⟨⟨(R u65 Z424 65),(R Z7491 u28 28),(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1761 u102 102),Z3441,(R (R Z4833 u12 12) u76 76)⟩,⟨(R u1 Z817 1),(R Z2157 u46 46),Z3756,(R (R Z4981 u78 78) u106 106)⟩,⟨(R u7 Z1132 7),(R u121 Z2544 121),(R (R (R Z4010 u12 12) u76 76) u106 106),Z5230⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z6029 u74 74),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R u62 Z1516 62),(R u121 Z3047 121),(R (R (R Z4746 u12 12) u76 76) u78 78)⟩,⟨⟨(R Z541 u76 76),Z7597,(R Z541 u76 76),(R Z541 u76 76)⟩,Z1816,Z3505,(R (R (R Z4857 u12 12) u76 76) u102 102)⟩,⟨(R u90 Z899 90),Z2233,Z3806,(R (R Z5036 u78 78) u112 112)⟩,⟨(R Z1205 u56 56),(R Z2637 u52 52),(R Z4087 u78 78),Z5283⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5444 u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,Z1341,(R Z2741 u61 61),Z4399⟩,⟨⟨(R u71 Z319 71),Z6967,(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R Z1629 u28 28) u64 64),Z3318,(R (R (R Z4774 u12 12) u76 76) u106 106)⟩,⟨⟨(R u7 Z720 7),Z7778,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1931,Z3594,(R (R Z4907 u78 78) u84 84)⟩,⟨(R u4 Z982 4),(R (R Z2289 u106 106) u112 112),Z3874,(R (R Z5116 u84 84) u102 102)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5535 u102 102) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1384,(R u63 Z2843 63),(R (R Z4527 u102 102) u112 112)⟩,⟨⟨(R u7 Z337 7),(R Z7253 u28 28),(R u7 Z337 7),(R u7 Z337 7)⟩,(R u65 Z1698 65),Z3384,(R (R (R Z4815 u12 12) u76 76) u102 102)⟩,⟨Z772,(R u71 Z2021 71),Z3649,(R (R Z4956 u78 78) u106 106)⟩,⟨Z1079,(R (R Z2452 u112 112) u127 127),(R (R (R Z3979 u12 12) u76 76) u84 84),(R Z5160 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5732 u102 102) u112 112),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1473 u61 61),(R (R (R u121 Z2964 121) u122 122) u125 125),Z4687⟩,⟨⟨(R u65 Z431 65),(R Z7518 u88 88),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1768,Z3451,(R (R (R Z4839 u12 12) u76 76) u106 106)⟩,⟨(R u65 Z845 65),Z2194,Z3762,(R Z4986 u78 78)⟩,⟨(R u7 Z1143 7),(R u121 Z2551 121),(R (R Z4026 u12 12) u76 76),(R Z5240 u112 112)⟩⟩,⟨⟨⟨Z247,(R Z6887 u74 74),Z247,Z247⟩,(R u63 Z1557 63),(R u121 Z3060 121),(R (R (R Z4753 u12 12) u76 76) u84 84)⟩,⟨⟨(R Z621 u45 45),Z7615,(R Z621 u45 45),(R Z621 u45 45)⟩,(R u4 Z1822 4),Z3521,(R (R (R Z4863 u12 12) u76 76) u106 106)⟩,⟨(R u90 Z910 90),Z2238,Z3824,(R Z5060 u84 84)⟩,⟨(R u57 Z1248 57),(R u116 Z2647 116),(R Z4115 u78 78),Z5299⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5460 u102 102),(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z1362 u28 28),(R (R (R Z2766 u118 118) u119 119) u125 125),(R Z4427 u102 102)⟩,⟨⟨(R u71 Z324 71),(R Z7064 u74 74),(R u71 Z324 71),(R u71 Z324 71)⟩,(R (R (R Z1654 u88 88) u94 94) u128 128),Z3326,(R (R Z4782 u12 12) u76 76)⟩,⟨⟨(R u71 Z736 71),(R Z7829 u119 119),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1977,Z3611,(R Z4922 u78 78)⟩,⟨Z1046,(R (R (R Z2294 u76 76) u106 106) u112 112),Z3878,(R (R Z5127 u84 84) u102 102)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z5546 u106 106),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,Z1391,(R u57 Z2940 57),(R Z4540 u102 102)⟩,⟨⟨(R u71 Z362 71),Z7373,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1723,Z3390,(R (R Z4821 u12 12) u76 76)⟩,⟨(R Z780 u12 12),Z2083,Z3670,(R (R Z4968 u78 78) u102 102)⟩,⟨Z1098,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R Z3994 u12 12) u76 76),Z5209⟩⟩,⟨⟨⟨(R (R u4 (R Z163 u3 3) 4) u12 12),(R Z5739 u102 102),(R (R u4 (R Z163 u3 3) 4) u12 12),(R (R u4 (R Z163 u3 3) 4) u12 12)⟩,(R (R Z1495 u94 94) u125 125),(R u63 (R u57 Z3019 57) 63),(R (R (R Z4736 u12 12) u76 76) u78 78)⟩,⟨⟨Z493,(R Z7584 u88 88),Z493,Z493⟩,(R Z1788 u3 3),Z3458,(R (R Z4844 u12 12) u76 76)⟩,⟨(R u65 Z853 65),Z2207,Z3778,(R (R (R Z5002 u78 78) u102 102) u106 106)⟩,⟨(R u7 Z1149 7),Z2585,(R (R Z4042 u12 12) u76 76),(R (R Z5261 u102 102) u112 112)⟩⟩,⟨⟨⟨Z270,(R (R Z6891 u28 28) u74 74),Z270,Z270⟩,Z1581,(R (R Z3094 u28 28) u64 64),(R (R (R (R Z4758 u12 12) u76 76) u84 84) u106 106)⟩,⟨⟨Z653,(R (R Z7693 u28 28) u88 88),Z653,Z653⟩,Z1846,Z3531,(R (R Z4870 u12 12) u76 76)⟩,⟨Z926,Z2242,Z3835,(R Z5071 u84 84)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R u120 (R u116 Z2693 116) 120),(R (R Z4147 u84 84) u102 102),Z5419⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5509,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1369,(R u62 Z2777 62),Z4447⟩,⟨⟨(R u71 Z329 71),(R Z7141 u74 74),(R u71 Z329 71),(R u71 Z329 71)⟩,(R u1 Z1666 1),Z3352,(R (R (R Z4802 u12 12) u76 76) u102 102)⟩,⟨(R u71 Z745 71),(R u7 Z1995 7),Z3616,(R (R Z4927 u78 78) u106 106)⟩,⟨Z1067,(R u109 Z2336 109),Z3882,(R (R Z5139 u84 84) u102 102)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5601 u102 102) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u90 Z1424 90),(R u57 Z2947 57),(R Z4575 u106 106)⟩,⟨⟨(R u1 Z389 1),(R Z7449 u28 28),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1741,Z3425,(R (R (R Z4827 u12 12) u76 76) u102 102)⟩,⟨(R (R (R Z807 u76 76) u78 78) u112 112),(R u121 Z2125 121),Z3677,(R Z4974 u78 78)⟩,⟨(R (R (R Z1124 u88 88) u94 94) u118 118),(R u57 Z2512 57),(R (R Z4002 u12 12) u76 76),Z5222⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5779 u106 106),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u62 Z1504 62),(R u63 (R u57 Z3029 57) 63),(R (R (R (R Z4740 u12 12) u76 76) u78 78) u102 102)⟩,⟨⟨(R (R Z518 u3 3) u12 12),(R Z7591 u28 28),(R (R Z518 u3 3) u12 12),(R (R Z518 u3 3) u12 12)⟩,Z1799,Z3472,(R (R (R (R Z4852 u12 12) u76 76) u102 102) u112 112)⟩,⟨Z876,Z2224,Z3792,(R (R Z5008 u78 78) u102 102)⟩,⟨Z1187,(R (R Z2611 u118 118) u122 122),(R Z4067 u78 78),(R Z5266 u102 102)⟩⟩,⟨⟨⟨(R (R Z298 u78 78) u102 102),(R Z6895 u74 74),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,(R Z1601 u127 127),(R u116 Z3117 116),(R (R (R Z4763 u12 12) u76 76) u84 84)⟩,⟨⟨(R Z676 u46 46),(R Z7708 u88 88),(R Z676 u46 46),(R Z676 u46 46)⟩,(R u116 Z1852 116),Z3550,(R (R (R Z4885 u12 12) u76 76) u112 112)⟩,⟨(R Z943 u3 3),Z2247,Z3860,(R (R Z5092 u84 84) u106 106)⟩,⟨(R u121 Z1276 121),(R u120 (R u116 Z2698 116) 120),(R Z4227 u112 112),Z5426⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5437,(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),Z2719,Z4347⟩,⟨⟨(R u7 Z315 7),Z6942,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1606,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z4771 u12 12) u76 76)⟩,⟨⟨(R u7 Z714 7),(R Z7737 u28 28),(R u7 Z714 7),(R u7 Z714 7)⟩,(R Z1897 u45 45),Z3579,(R (R Z4896 u12 12) u76 76)⟩,⟨Z969,Z2256,Z3866,(R (R Z5105 u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z5516,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1376,(R u62 Z2792 62),(R Z4486 u112 112)⟩,⟨⟨Z334,Z7224,Z334,Z334⟩,(R u65 Z1692 65),Z3373,(R (R Z4811 u12 12) u76 76)⟩,⟨Z761,(R u104 (R u71 Z2012 71) 104),Z3644,(R Z4952 u78 78)⟩,⟨Z1075,(R u63 Z2409 63),(R (R (R Z3974 u12 12) u76 76) u78 78),(R (R Z5148 u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5711 u102 102) u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1469 u61 61),(R u121 Z2961 121),(R Z4666 u112 112)⟩,⟨⟨(R u65 Z427 65),Z7497,(R u65 Z427 65),(R u65 Z427 65)⟩,(R Z1762 u106 106),Z3443,(R (R Z4834 u12 12) u76 76)⟩,⟨(R u1 Z823 1),(R Z2159 u46 46),Z3758,(R Z4982 u78 78)⟩,⟨(R u7 Z1135 7),(R u121 Z2547 121),(R (R Z4014 u12 12) u76 76),Z5233⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z6884 u74 74),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R u62 Z1520 62),(R u121 Z3048 121),(R (R (R Z4747 u12 12) u76 76) u78 78)⟩,⟨⟨(R Z544 u76 76),Z7601,(R Z544 u76 76),(R Z544 u76 76)⟩,Z1817,Z3506,(R (R (R Z4859 u12 12) u76 76) u106 106)⟩,⟨(R u90 Z907 90),Z2234,Z3808,(R Z5042 u78 78)⟩,⟨(R Z1206 u56 56),(R Z2638 u52 52),(R (R Z4095 u78 78) u112 112),(R Z5292 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5457 u102 102) u112 112),(R u1 Z13 1),(R u1 Z13 1)⟩,Z1352,(R Z2744 u61 61),Z4407⟩,⟨⟨(R u71 Z320 71),Z6978,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R Z1631 u28 28) u64 64),Z3319,(R (R (R Z4777 u12 12) u76 76) u112 112)⟩,⟨⟨(R u7 Z722 7),Z7812,(R u7 Z722 7),(R u7 Z722 7)⟩,(R (R Z1948 u40 40) u46 46),Z3595,(R (R Z4908 u78 78) u84 84)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R (R Z2290 u76 76) u106 106) u112 112),Z3875,(R (R Z5117 u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5536 u102 102),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1385,(R Z2848 u56 56),(R (R Z4528 u102 102) u112 112)⟩,⟨⟨(R u7 (R u4 Z339 4) 7),Z7258,(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,(R u65 Z1700 65),Z3385,(R (R Z4817 u12 12) u76 76)⟩,⟨Z774,(R u120 (R u104 Z2062 104) 120),Z3651,(R Z4960 u78 78)⟩,⟨Z1082,Z2461,(R (R Z3982 u12 12) u76 76),(R (R Z5172 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5733 u102 102) u112 112),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1484,(R u62 (R u57 Z2966 57) 62),Z4715⟩,⟨⟨(R Z436 u74 74),(R Z7522 u28 28),(R Z436 u74 74),(R Z436 u74 74)⟩,Z1770,Z3452,(R (R Z4840 u12 12) u76 76)⟩,⟨(R u65 Z847 65),Z2196,Z3763,(R (R Z4991 u78 78) u102 102)⟩,⟨(R u7 Z1145 7),Z2560,(R (R Z4030 u12 12) u76 76),Z5241⟩⟩,⟨⟨⟨Z267,(R Z6888 u74 74),Z267,Z267⟩,(R u63 Z1560 63),Z3071,(R (R (R Z4754 u12 12) u76 76) u84 84)⟩,⟨⟨(R Z625 u45 45),Z7627,(R Z625 u45 45),(R Z625 u45 45)⟩,(R u4 Z1827 4),Z3522,(R (R (R Z4864 u12 12) u76 76) u106 106)⟩,⟨(R Z913 u84 84),Z2239,Z3825,(R (R Z5062 u84 84) u102 102)⟩,⟨(R u57 Z1250 57),(R u116 Z2649 116),(R Z4131 u84 84),Z5301⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5468 u106 106),(R u1 Z17 1),(R u1 Z17 1)⟩,(R Z1363 u28 28),(R (R (R Z2767 u118 118) u119 119) u125 125),(R Z4431 u106 106)⟩,⟨⟨(R u71 Z325 71),(R Z7078 u74 74),(R u71 Z325 71),(R u71 Z325 71)⟩,(R (R (R Z1656 u88 88) u94 94) u128 128),Z3339,(R (R Z4799 u12 12) u76 76)⟩,⟨(R u71 Z739 71),(R u7 Z1990 7),Z3613,(R Z4923 u78 78)⟩,⟨Z1049,(R u110 (R u109 Z2330 109) 110),Z3879,(R (R Z5128 u84 84) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z5557,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,Z1392,(R u57 Z2941 57),(R Z4547 u102 102)⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z7413 u28 28),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,Z1724,Z3413,(R (R Z4822 u12 12) u76 76)⟩,⟨(R Z783 u12 12),(R u57 Z2086 57),Z3671,(R (R Z4969 u78 78) u106 106)⟩,⟨Z1101,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R Z3996 u12 12) u76 76),(R Z5211 u102 102)⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),(R Z5741 u102 102),(R u4 (R Z164 u3 3) 4),(R u4 (R Z164 u3 3) 4)⟩,(R (R Z1496 u94 94) u125 125),(R u57 Z3020 57),(R (R (R Z4737 u12 12) u76 76) u78 78)⟩,⟨⟨(R (R Z514 u3 3) u12 12),(R Z7588 u28 28),(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,(R Z1789 u3 3),Z3469,(R (R Z4845 u12 12) u76 76)⟩,⟨(R u65 Z854 65),Z2217,Z3782,(R (R (R Z5005 u78 78) u102 102) u112 112)⟩,⟨(R u71 Z1167 71),(R Z2586 u52 52),(R (R Z4043 u12 12) u76 76),(R Z5262 u102 102)⟩⟩,⟨⟨⟨(R Z294 u78 78),(R Z6892 u74 74),(R Z294 u78 78),(R Z294 u78 78)⟩,Z1582,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z4759 u12 12) u76 76) u84 84)⟩,⟨⟨Z654,(R Z7697 u88 88),Z654,Z654⟩,(R u116 Z1847 116),Z3534,(R (R Z4874 u12 12) u76 76)⟩,⟨(R Z938 u3 3),Z2243,Z3854,(R Z5088 u84 84)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R u116 Z2694 116),(R (R Z4163 u84 84) u112 112),(R Z5420 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5510 u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1370,(R u62 Z2780 62),Z4455⟩,⟨⟨(R u71 Z330 71),(R Z7148 u74 74),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u1 Z1672 1),Z3353,(R (R (R Z4803 u12 12) u76 76) u106 106)⟩,⟨(R u71 Z746 71),(R u7 Z1996 7),Z3618,(R (R Z4930 u78 78) u112 112)⟩,⟨Z1070,(R u109 Z2339 109),Z3883,(R (R (R Z5141 u84 84) u102 102) u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5602 u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u90 Z1433 90),(R (R u57 Z2948 57) u61 61),(R Z4650 u112 112)⟩,⟨⟨(R u1 Z392 1),Z7457,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1754,Z3427,(R (R (R Z4828 u12 12) u76 76) u106 106)⟩,⟨(R (R Z809 u76 76) u112 112),(R u121 (R u109 Z2126 109) 121),Z3708,(R Z4977 u78 78)⟩,⟨(R (R (R Z1126 u88 88) u94 94) u118 118),(R u57 Z2518 57),(R (R Z4003 u12 12) u76 76),(R Z5224 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5807,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u62 Z1509 62),(R u63 (R u57 Z3030 57) 63),(R (R (R (R Z4741 u12 12) u76 76) u78 78) u106 106)⟩,⟨⟨(R Z519 u3 3),(R Z7593 u28 28),(R Z519 u3 3),(R Z519 u3 3)⟩,Z1813,Z3498,(R (R (R Z4853 u12 12) u76 76) u102 102)⟩,⟨Z877,Z2226,Z3801,(R (R Z5015 u78 78) u106 106)⟩,⟨Z1193,Z2613,(R Z4071 u78 78),(R Z5271 u106 106)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z6897 u74 74),(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1602 u127 127),(R (R Z3120 u122 122) u128 128),(R (R (R Z4764 u12 12) u76 76) u84 84)⟩,⟨⟨Z705,(R Z7714 u88 88),Z705,Z705⟩,(R u104 Z1855 104),Z3572,(R (R (R Z4887 u12 12) u76 76) u112 112)⟩,⟨Z958,Z2248,Z3861,(R (R Z5095 u84 84) u112 112)⟩,⟨(R u121 Z1277 121),(R u120 (R u116 Z2703 116) 120),Z4231,Z5429⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5438,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),Z2735,Z4371⟩,⟨⟨(R u7 (R Z317 u3 3) 7),Z6955,(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,Z1614,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z4772 u12 12) u76 76)⟩,⟨⟨(R u7 Z716 7),Z7769,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u109 Z1914 109),Z3589,(R (R Z4899 u12 12) u76 76)⟩,⟨(R u4 Z973 4),Z2259,Z3868,(R (R Z5108 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5519,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1378,(R u63 Z2836 63),Z4494⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R Z7245 u88 88),(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,(R u65 Z1694 65),Z3375,(R (R Z4813 u12 12) u76 76)⟩,⟨Z762,(R u71 Z2016 71),Z3645,(R Z4953 u78 78)⟩,⟨Z1076,(R u63 Z2411 63),(R (R (R Z3975 u12 12) u76 76) u78 78),(R (R (R Z5150 u84 84) u106 106) u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5712 u102 102) u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1470 u61 61),(R u121 Z2962 121),(R Z4667 u112 112)⟩,⟨⟨(R u65 Z428 65),Z7508,(R u65 Z428 65),(R u65 Z428 65)⟩,(R (R Z1764 u102 102) u106 106),Z3445,(R (R Z4836 u12 12) u76 76)⟩,⟨(R u65 Z840 65),(R Z2162 u46 46),Z3759,(R (R Z4984 u78 78) u112 112)⟩,⟨(R u7 Z1137 7),(R u121 Z2548 121),(R (R (R Z4022 u12 12) u76 76) u112 112),(R Z5236 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z6885 u74 74),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,Z1553,(R u121 Z3058 121),(R (R (R Z4749 u12 12) u76 76) u78 78)⟩,⟨⟨Z545,Z7608,Z545,Z545⟩,Z1818,Z3510,(R (R (R (R Z4861 u12 12) u76 76) u106 106) u112 112)⟩,⟨(R u90 Z908 90),Z2236,Z3809,(R Z5058 u84 84)⟩,⟨(R Z1207 u56 56),(R u116 Z2642 116),(R Z4099 u78 78),(R Z5293 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5458 u102 102),(R u1 Z14 1),(R u1 Z14 1)⟩,Z1358,(R Z2745 u61 61),Z4415⟩,⟨⟨(R u71 Z321 71),(R Z6988 u88 88),(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R Z1632 u28 28) u64 64),Z3321,(R (R Z4778 u12 12) u76 76)⟩,⟨⟨(R u7 Z723 7),(R Z7814 u119 119),(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z1949 u46 46),Z3596,(R (R (R Z4910 u78 78) u84 84) u102 102)⟩,⟨Z1023,(R (R (R Z2291 u76 76) u106 106) u112 112),Z3876,(R (R Z5120 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5538 u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1387,(R u57 Z2935 57),(R Z4531 u102 102)⟩,⟨⟨(R u7 (R u4 Z340 4) 7),Z7303,(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,(R u65 Z1701 65),Z3386,(R (R (R Z4819 u12 12) u76 76) u112 112)⟩,⟨Z778,(R u120 (R u104 Z2075 104) 120),Z3661,(R Z4966 u78 78)⟩,⟨Z1088,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R Z3983 u12 12) u76 76),(R (R Z5173 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u4 Z160 4),(R (R Z5734 u102 102) u112 112),(R u4 Z160 4),(R u4 Z160 4)⟩,Z1485,(R u62 (R u57 Z2970 57) 62),(R (R (R (R Z4733 u12 12) u76 76) u78 78) u84 84)⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R Z7568 u28 28),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,Z1773,Z3455,(R (R (R Z4842 u12 12) u76 76) u112 112)⟩,⟨(R u65 Z849 65),Z2198,Z3775,(R (R Z4992 u78 78) u106 106)⟩,⟨(R u7 Z1146 7),(R Z2581 u52 52),(R (R Z4031 u12 12) u76 76),Z5242⟩⟩,⟨⟨⟨Z268,(R Z6889 u74 74),Z268,Z268⟩,(R u63 Z1566 63),(R (R Z3092 u52 52) u64 64),(R (R (R Z4755 u12 12) u76 76) u84 84)⟩,⟨⟨(R u109 Z644 109),(R Z7639 u88 88),(R u109 Z644 109),(R u109 Z644 109)⟩,(R u4 Z1833 4),Z3525,(R (R (R Z4866 u12 12) u76 76) u106 106)⟩,⟨Z917,Z2240,Z3830,(R (R Z5066 u84 84) u112 112)⟩,⟨(R u57 Z1251 57),Z2655,(R Z4136 u84 84),Z5303⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R Z5488 u112 112),(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,(R Z1364 u28 28),(R (R (R Z2769 u118 118) u119 119) u125 125),Z4435⟩,⟨⟨(R u71 Z327 71),(R (R Z7097 u28 28) u74 74),(R u71 Z327 71),(R u71 Z327 71)⟩,(R (R (R Z1658 u88 88) u94 94) u128 128),Z3341,(R (R Z4800 u12 12) u76 76)⟩,⟨(R u71 Z740 71),(R u7 Z1992 7),Z3614,(R Z4924 u78 78)⟩,⟨Z1053,(R u109 Z2332 109),Z3880,(R Z5132 u84 84)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z5566 u112 112),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,Z1393,(R u57 Z2945 57),(R (R Z4562 u106 106) u112 112)⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z7419,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,Z1726,Z3415,(R (R Z4824 u12 12) u76 76)⟩,⟨(R (R Z805 u76 76) u78 78),(R u121 (R u109 Z2121 109) 121),Z3672,(R Z4970 u78 78)⟩,⟨Z1102,Z2507,(R (R Z3998 u12 12) u76 76),(R Z5215 u112 112)⟩⟩,⟨⟨⟨(R (R u4 (R Z166 u3 3) 4) u12 12),(R Z5743 u102 102),(R (R u4 (R Z166 u3 3) 4) u12 12),(R (R u4 (R Z166 u3 3) 4) u12 12)⟩,(R (R Z1498 u94 94) u125 125),(R u57 Z3021 57),(R (R (R Z4738 u12 12) u76 76) u78 78)⟩,⟨⟨(R (R Z515 u3 3) u12 12),(R Z7589 u28 28),(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,(R Z1790 u3 3),Z3470,(R (R Z4847 u12 12) u76 76)⟩,⟨(R u65 Z856 65),Z2220,Z3787,(R (R Z5006 u78 78) u102 102)⟩,⟨(R u71 Z1169 71),(R u116 Z2590 116),(R (R Z4044 u12 12) u76 76),(R Z5263 u102 102)⟩⟩,⟨⟨⟨(R (R Z295 u78 78) u102 102),(R Z6893 u74 74),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,Z1585,(R u116 Z3105 116),(R (R (R (R Z4761 u12 12) u76 76) u84 84) u112 112)⟩,⟨⟨Z657,(R Z7701 u88 88),Z657,Z657⟩,(R u104 Z1849 104),Z3545,(R (R (R Z4883 u12 12) u76 76) u112 112)⟩,⟨(R Z940 u3 3),Z2244,Z3858,(R Z5089 u84 84)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R u116 Z2695 116),(R Z4176 u84 84),(R Z5421 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5511 u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1372,(R u62 Z2781 62),Z4463⟩,⟨⟨(R u71 Z331 71),(R Z7192 u28 28),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u1 Z1674 1),Z3355,(R (R Z4807 u12 12) u76 76)⟩,⟨(R u71 Z748 71),(R u7 Z1997 7),Z3619,(R Z4931 u78 78)⟩,⟨Z1072,(R (R u109 Z2347 109) u125 125),Z3885,(R (R Z5142 u84 84) u102 102)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5603 u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R Z1445 u76 76) u84 84),(R u121 Z2955 121),(R Z4651 u112 112)⟩,⟨⟨(R u1 Z398 1),Z7464,(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R Z1759 u102 102) u106 106),Z3428,(R (R (R Z4831 u12 12) u76 76) u112 112)⟩,⟨(R (R (R Z810 u76 76) u78 78) u112 112),(R u121 (R u109 Z2128 109) 121),Z3713,(R Z4979 u78 78)⟩,⟨(R (R (R Z1128 u88 88) u94 94) u118 118),(R u121 Z2538 121),(R (R Z4004 u12 12) u76 76),(R Z5225 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5812,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u62 Z1510 62),(R u63 (R u57 Z3031 57) 63),(R (R (R (R Z4744 u12 12) u76 76) u78 78) u112 112)⟩,⟨⟨Z535,(R Z7594 u28 28),Z535,Z535⟩,Z1814,Z3501,(R (R (R Z4854 u12 12) u76 76) u102 102)⟩,⟨(R u90 Z895 90),Z2228,Z3803,(R (R Z5016 u78 78) u106 106)⟩,⟨Z1199,Z2632,(R (R Z4079 u78 78) u102 102),(R Z5272 u106 106)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z6898 u74 74),(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1603 u127 127),(R u62 Z3192 62),(R (R (R Z4766 u12 12) u76 76) u84 84)⟩,⟨⟨(R u7 Z707 7),(R Z7715 u88 88),(R u7 Z707 7),(R u7 Z707 7)⟩,(R u116 (R u104 Z1856 104) 116),Z3574,(R (R Z4889 u12 12) u76 76)⟩,⟨(R Z964 u84 84),Z2250,Z3862,(R Z5096 u84 84)⟩,⟨(R u121 Z1280 121),(R u120 (R u116 Z2704 116) 120),Z4247,Z5431⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5441,(R u1 Z7 1),(R u1 Z7 1)⟩,(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R Z2740 u61 61),(R Z4379 u102 102)⟩,⟨⟨(R u71 Z318 71),(R Z6961 u28 28),(R u71 Z318 71),(R u71 Z318 71)⟩,(R (R Z1628 u28 28) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R (R Z4773 u12 12) u76 76) u102 102)⟩,⟨⟨(R u7 Z719 7),Z7772,(R u7 Z719 7),(R u7 Z719 7)⟩,(R Z1920 u102 102),Z3591,(R (R Z4904 u78 78) u84 84)⟩,⟨(R u4 Z976 4),Z2276,Z3873,(R Z5109 u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5532 u102 102) u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1379,(R u63 Z2842 63),(R (R Z4526 u102 102) u112 112)⟩,⟨⟨(R u7 Z336 7),(R Z7248 u28 28),(R u7 Z336 7),(R u7 Z336 7)⟩,(R u65 Z1695 65),Z3382,(R (R Z4814 u12 12) u76 76)⟩,⟨Z768,(R u71 Z2018 71),Z3647,(R (R Z4955 u78 78) u102 102)⟩,⟨Z1077,(R Z2423 u45 45),(R (R (R Z3978 u12 12) u76 76) u84 84),(R (R Z5151 u84 84) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5721 u102 102),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1471 u61 61),(R u121 Z2963 121),Z4679⟩,⟨⟨(R u65 Z430 65),(R (R Z7512 u28 28) u88 88),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1765,Z3446,(R (R (R Z4838 u12 12) u76 76) u102 102)⟩,⟨(R u65 Z843 65),Z2189,Z3760,(R Z4985 u78 78)⟩,⟨(R u7 Z1139 7),(R u121 Z2550 121),(R (R (R Z4023 u12 12) u76 76) u112 112),(R Z5237 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z6886 u74 74),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,Z1554,(R u121 Z3059 121),(R (R (R Z4751 u12 12) u76 76) u84 84)⟩,⟨⟨Z599,Z7614,Z599,Z599⟩,Z1820,Z3512,(R (R (R Z4862 u12 12) u76 76) u106 106)⟩,⟨Z909,Z2237,Z3823,(R Z5059 u84 84)⟩,⟨Z1235,(R u116 Z2643 116),(R Z4107 u78 78),Z5298⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5459 u102 102),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1359,Z2764,Z4423⟩,⟨⟨(R u71 Z322 71),Z7012,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1638,Z3323,(R (R Z4779 u12 12) u76 76)⟩,⟨⟨(R u7 Z725 7),Z7827,(R u7 Z725 7),(R u7 Z725 7)⟩,(R (R Z1950 u40 40) u46 46),Z3609,(R (R Z4915 u78 78) u84 84)⟩,⟨Z1032,(R (R Z2292 u76 76) u106 106),Z3877,(R Z5121 u84 84)⟩⟩,⟨⟨⟨Z35,(R Z5545 u106 106),Z35,Z35⟩,Z1388,(R u57 Z2939 57),(R Z4539 u102 102)⟩,⟨⟨(R u7 Z342 7),(R Z7322 u28 28),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1712,Z3388,(R (R Z4820 u12 12) u76 76)⟩,⟨(R Z779 u12 12),(R (R u104 (R Z2078 u102 102) 104) u112 112),Z3663,(R Z4967 u78 78)⟩,⟨Z1097,(R (R Z2477 u46 46) u64 64),(R (R Z3990 u12 12) u76 76),Z5208⟩⟩,⟨⟨⟨(R (R u4 (R Z162 u3 3) 4) u12 12),(R Z5738 u102 102),(R (R u4 (R Z162 u3 3) 4) u12 12),(R (R u4 (R Z162 u3 3) 4) u12 12)⟩,Z1487,(R u62 (R u57 Z2971 57) 62),(R (R (R Z4734 u12 12) u76 76) u78 78)⟩,⟨⟨(R Z462 u12 12),(R (R Z7578 u28 28) u88 88),(R Z462 u12 12),(R Z462 u12 12)⟩,(R Z1787 u3 3),Z3456,(R (R Z4843 u12 12) u76 76)⟩,⟨(R u65 Z851 65),Z2200,Z3776,(R Z4996 u78 78)⟩,⟨(R u7 Z1148 7),(R Z2582 u52 52),(R (R Z4034 u12 12) u76 76),(R (R Z5258 u102 102) u106 106)⟩⟩,⟨⟨⟨Z269,(R (R Z6890 u74 74) u88 88),Z269,Z269⟩,Z1574,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R (R Z4757 u12 12) u76 76) u84 84) u102 102)⟩,⟨⟨(R Z646 u78 78),(R (R Z7688 u28 28) u88 88),(R Z646 u78 78),(R Z646 u78 78)⟩,(R u104 Z1845 104),Z3528,(R (R (R Z4869 u12 12) u76 76) u112 112)⟩,⟨Z919,Z2241,Z3833,(R Z5067 u84 84)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z2665 u119 119),(R Z4142 u84 84),Z5418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5494,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1366 u28 28),(R (R Z2770 u118 118) u125 125),(R Z4443 u112 112)⟩,⟨⟨(R u71 Z328 71),(R Z7103 u74 74),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u1 Z1663 1),Z3351,(R (R Z4801 u12 12) u76 76)⟩,⟨(R u71 Z742 71),(R u7 Z1993 7),Z3615,(R (R Z4926 u78 78) u102 102)⟩,⟨Z1058,(R u109 Z2334 109),Z3881,(R (R (R Z5138 u84 84) u102 102) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z5588 u106 106),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,(R u90 Z1421 90),(R u57 Z2946 57),(R Z4567 u106 106)⟩,⟨⟨Z387,(R Z7446 u28 28),Z387,Z387⟩,Z1729,Z3422,(R (R Z4826 u12 12) u76 76)⟩,⟨(R (R (R Z806 u76 76) u78 78) u112 112),(R u121 Z2123 121),Z3675,(R Z4973 u78 78)⟩,⟨Z1108,(R u57 Z2509 57),(R (R Z3999 u12 12) u76 76),Z5216⟩⟩,⟨⟨⟨Z194,(R Z5777 u106 106),Z194,Z194⟩,(R Z1499 u125 125),(R u57 Z3022 57),(R (R (R Z4739 u12 12) u76 76) u78 78)⟩,⟨⟨(R (R Z517 u3 3) u12 12),(R Z7590 u28 28),(R (R Z517 u3 3) u12 12),(R (R Z517 u3 3) u12 12)⟩,(R Z1791 u3 3),Z3471,(R (R (R (R Z4849 u12 12) u76 76) u102 102) u106 106)⟩,⟨Z864,Z2222,Z3789,(R (R Z5007 u78 78) u102 102)⟩,⟨(R u71 Z1172 71),(R u116 Z2602 116),(R Z4055 u78 78),(R Z5264 u102 102)⟩⟩,⟨⟨⟨(R (R Z297 u78 78) u102 102),(R Z6894 u74 74),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,Z1600,(R u116 Z3106 116),(R (R (R Z4762 u12 12) u76 76) u84 84)⟩,⟨⟨Z663,(R Z7705 u88 88),Z663,Z663⟩,(R u116 (R u104 Z1850 104) 116),Z3547,(R (R (R Z4884 u12 12) u76 76) u112 112)⟩,⟨(R Z942 u3 3),Z2245,Z3859,(R (R Z5091 u84 84) u102 102)⟩,⟨(R u121 Z1274 121),(R u120 (R u116 Z2697 116) 120),(R Z4211 u102 102),Z5425⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5512,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1373,(R u62 Z2789 62),(R Z4475 u106 106)⟩,⟨⟨(R u71 Z332 71),(R Z7217 u28 28),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u1 Z1675 1),Z3357,(R (R Z4808 u12 12) u76 76)⟩,⟨(R u71 Z749 71),(R u104 (R u71 Z2007 71) 104),Z3620,(R Z4932 u78 78)⟩,⟨Z1073,Z2401,Z3886,(R (R Z5143 u84 84) u102 102)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5632 u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1447,(R u121 Z2956 121),(R Z4654 u112 112)⟩,⟨⟨(R u1 Z401 1),Z7470,(R u1 Z401 1),(R u1 Z401 1)⟩,(R (R Z1760 u102 102) u106 106),Z3430,(R (R Z4832 u12 12) u76 76)⟩,⟨Z811,Z2151,Z3754,(R (R Z4980 u78 78) u102 102)⟩,⟨Z1129,(R u121 Z2542 121),(R (R (R Z4006 u12 12) u76 76) u102 102),Z5229⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5853,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u62 Z1515 62),(R u57 Z3033 57),(R (R (R Z4745 u12 12) u76 76) u78 78)⟩,⟨⟨(R Z540 u76 76),(R (R Z7596 u28 28) u119 119),(R Z540 u76 76),(R Z540 u76 76)⟩,Z1815,Z3503,(R (R (R Z4855 u12 12) u76 76) u102 102)⟩,⟨Z897,Z2232,Z3805,(R (R Z5017 u78 78) u106 106)⟩,⟨Z1203,(R Z2635 u52 52),(R (R Z4083 u78 78) u106 106),Z5280⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z6900 u74 74) u119 119),(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1604 u127 127),(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),(R (R Z4769 u12 12) u76 76)⟩,⟨⟨(R u7 Z710 7),(R Z7727 u88 88),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u116 (R u104 Z1861 104) 116),Z3575,(R (R Z4890 u12 12) u76 76)⟩,⟨(R Z966 u84 84),Z2253,Z3863,(R Z5102 u84 84)⟩,⟨(R u90 Z1316 90),(R u120 (R u116 Z2709 116) 120),Z4322,(R Z5432 u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16002 ok16002)
