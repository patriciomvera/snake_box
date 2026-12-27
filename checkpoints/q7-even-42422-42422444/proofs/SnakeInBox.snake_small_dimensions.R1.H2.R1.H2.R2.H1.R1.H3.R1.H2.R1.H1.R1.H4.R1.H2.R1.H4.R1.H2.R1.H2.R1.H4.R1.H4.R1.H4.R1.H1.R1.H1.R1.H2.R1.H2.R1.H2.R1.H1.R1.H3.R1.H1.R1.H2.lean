import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s39190 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3375457) (lf 6125057710773940551712) (lf 155653)) (node (lf 123156108132508) (lf 123151745286168) (lf 123156108132508) (lf 123156108132508)) (node (lf 6778560579) (lf 1026920777310011446) (lf 6778560579) (lf 6778560579)) (node (lf 131407546245347) (lf 828753600028393480) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 109960357789828) (lf 2684551175) (lf 108862657576996) (lf 109960357789828)) (node (lf 90068884532267569981440010) (lf 8264961085922410414108) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436432397) (lf 9150566947541339553850) (lf 5436432397) (lf 5436432397)) (node (lf 132507057660081) (lf 6051252709085342334988) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1204243) (lf 1116992772206690358) (lf 909831590682116158) (lf 1204243)) (node (lf 62125695672361) (lf 981884780365135912) (lf 62125695672361) (lf 62125695672361)) (node (lf 14698569875) (lf 8634103157169387765832) (lf 14698569875) (lf 14698569875)) (node (lf 3227907) (lf 7231817312605183361044) (lf 3227907) (lf 3227907))) (node (node (lf 1286173) (lf 1080992562489983082) (lf 1286173) (lf 1286173)) (node (lf 1531963) (lf 8633895976193365557292) (lf 1531963) (lf 1531963)) (node (lf 123710025212065) (lf 101165137092630) (lf 123710025212065) (lf 123710025212065)) (node (lf 3244331) (lf 6494001593950499291158) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1335443) (lf 3539303) (lf 7453277327278972731424) (lf 1335443)) (node (lf 12013887651) (lf 125351037157400) (lf 12013887651) (lf 12013887651)) (node (lf 43435608825923) (lf 1035927976699150390) (lf 43435608825923) (lf 43435608825923)) (node (lf 893035) (lf 891813890416492552) (lf 893035) (lf 893035))) (node (node (lf 6346382602072256233604) (lf 126452897726488) (lf 7305793449980110340134) (lf 6346382602072256233604)) (node (lf 59926672416811) (lf 1026906483658850332) (lf 59926672416811) (lf 59926672416811)) (node (lf 7449731147) (lf 1008916274136809536) (lf 7449731147) (lf 7449731147)) (node (lf 13651140118577370775602) (lf 7305658327697637818380) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 1677893651) (lf 123151745286151) (lf 107764890763326) (lf 1677893651)) (node (lf 3959873587) (lf 109955995140136) (lf 3959873587) (lf 3959873587)) (node (lf 2031840) (lf 1053965465221333078) (lf 2031840) (lf 2031840)) (node (lf 3244301) (lf 6493992585651732906004) (lf 3244301) (lf 3244301))) (node (node (lf 121506572230805) (lf 1080949679992307736) (lf 121506572230805) (lf 121506572230805)) (node (lf 102816283967642) (lf 1026915279751872556) (lf 102816283967642) (lf 102816283967642)) (node (lf 15772459235) (lf 1507451) (lf 15772459235) (lf 15772459235)) (node (lf 3359035) (lf 909828289865531414) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10000343173) (lf 3539313) (lf 8191237162221244547104) (lf 10000343173)) (node (lf 1368103) (lf 1117018059967332376) (lf 1368103) (lf 1368103)) (node (lf 1035941177416278150) (lf 9150611981338590085174) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 62129856929895) (lf 122054918258696) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1302667) (lf 9060220968) (lf 7305703380186586021930) (lf 1302667)) (node (lf 97318390243469) (lf 1080949679992782876) (lf 97318390243469) (lf 97318390243469)) (node (lf 6510223439) (lf 1080983764853276736) (lf 6510223439) (lf 6510223439)) (node (lf 16712130791) (lf 936849886958714892) (lf 16712130791) (lf 16712130791))) (node (node (lf 86871553228934) (lf 1008916276754251848) (lf 8191264204709729747014) (lf 86871553228934)) (node (lf 12349489316) (lf 119852807929896) (lf 12349489316) (lf 12349489316)) (node (lf 122610245001371) (lf 8634103167064992415834) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293463) (lf 107762072190996) (lf 3293463) (lf 3293463))) (node (node (lf 2080595991) (lf 94562295316504) (lf 2080595991) (lf 2080595991)) (node (lf 11732412989545260630046) (lf 1053936877918928940) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 130307497435301) (lf 76974940848136) (lf 130307497435301) (lf 130307497435301)) (node (lf 3522881) (lf 111060741341206) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1237127) (lf 3219847) (lf 7453250307880231714852) (lf 1237127)) (node (lf 26940786663461) (lf 1080949679992406044) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912455598217) (lf 8265042167208377647162) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040943847) (lf 6493929530858903093260) (lf 16040943847) (lf 16040943847))) (node (node (lf 3288473609) (lf 900814492802809900) (lf 882806693846089776) (lf 3288473609)) (node (lf 4228243495) (lf 9150666010240467468316) (lf 4228243495) (lf 4228243495)) (node (lf 132505178546321) (lf 981894675970048072) (lf 132505178546321) (lf 132505178546321)) (node (lf 1007677) (lf 8781559983183671934988) (lf 1007677) (lf 1007677))) (node (node (lf 85231410240267290920763402) (lf 1008926169741606923) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015777091735) (lf 1035953265466703912) (lf 105015777091735) (lf 105015777091735)) (node (lf 12913153249393488019486) (lf 9150621013826612281444) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3211553) (lf 6493974572352735019030) (lf 3211553) (lf 3211553))) (node (node (lf 8191210140627843104918) (lf 1053942375476805656) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1597507) (lf 8855473077860397006892) (lf 1597507) (lf 1597507)) (node (lf 135805726941383) (lf 828747002958528520) (lf 135805726941383) (lf 135805726941383)) (node (lf 3490133) (lf 7453232287984164061210) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1106053) (lf 3490145) (lf 6272640670563140157472) (lf 1106053)) (node (lf 2617548835) (lf 131948912050200) (lf 2617548835) (lf 2617548835)) (node (lf 6778593349) (lf 1116992771199598646) (lf 6778593349) (lf 6778593349)) (node (lf 131407411962059) (lf 7674593206973476683784) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 352267) (lf 94567060045848) (lf 122056797306916) (lf 352267)) (node (lf 129205167038635) (lf 9150404801462079504412) (lf 129205167038635) (lf 129205167038635)) (node (lf 5436383245) (lf 8855446063959214129210) (lf 5436383245) (lf 5436383245)) (node (lf 132507124760752) (lf 828750301761896460) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 5570256915) (lf 1008908577555300359) (lf 13154844740) (lf 5570256915)) (node (lf 91880723694654925561987088) (lf 1080963973643681832) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 22817685524) (lf 8855473093253559795784) (lf 22817685524) (lf 22817685524)) (node (lf 3482023) (lf 6051252713483388846100) (lf 3482023) (lf 3482023))) (node (node (lf 15944730714125) (lf 1117024658312331376) (lf 15944730714125) (lf 15944730714125)) (node (lf 34638576050203) (lf 7379535393577343860780) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101305041) (lf 909811795379175450) (lf 15101305041) (lf 15101305041)) (node (lf 3375405) (lf 6494019608349008805910) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1089541) (lf 3457387) (lf 855785095008075808) (lf 1089541)) (node (lf 55528088969251) (lf 1026940568519524376) (lf 55528088969251) (lf 55528088969251)) (node (lf 56630687899719) (lf 8412697182392592056374) (lf 56630687899719) (lf 56630687899719)) (node (lf 7584194605) (lf 7453340364479616499720) (lf 7584194605) (lf 7584194605))) (node (node (lf 774704907278172292) (lf 131950455947288) (lf 7674737338654227218470) (lf 774704907278172292)) (node (lf 59926403964941) (lf 1116978477548437532) (lf 59926403964941) (lf 59926403964941)) (node (lf 14027448523) (lf 1080973869248479296) (lf 14027448523) (lf 14027448523)) (node (lf 1859795) (lf 828755799320117260) (lf 1859795) (lf 1859795))) (node (node (lf 10537312403) (lf 125353654517824) (lf 7674755366246876266558) (lf 10537312403)) (node (lf 1532083) (lf 125351036977192) (lf 1532083) (lf 1532083)) (node (lf 1794139) (lf 1117018059967332438) (lf 1794139) (lf 1794139)) (node (lf 3211535) (lf 7453232284685629177876) (lf 3211535) (lf 3211535))) (node (node (lf 121506840682637) (lf 102258474024984) (lf 121506840682637) (lf 121506840682637)) (node (lf 4094124061) (lf 1116987273641459756) (lf 4094124061) (lf 4094124061)) (node (lf 15504007363) (lf 936859781422514250) (lf 15504007363) (lf 15504007363)) (node (lf 3506491) (lf 104463671476246) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11074117765) (lf 3473779) (lf 108862389141536) (lf 11074117765)) (node (lf 56628540153895) (lf 1080992560946429976) (lf 56628540153895) (lf 56628540153895)) (node (lf 40136939708425) (lf 9150639002936354357302) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129856897071) (lf 6272559594774731063308) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1433735) (lf 119855827861544) (lf 12349423658) (lf 1433735)) (node (lf 792728653582860428) (lf 9150566931048665137180) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 62128917192783) (lf 1053965465221333056) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577781943) (lf 7674701295563557027852) (lf 16577781943) (lf 16577781943))) (node (node (lf 18143619768341) (lf 1053952273028038728) (lf 8191291228506517274698) (lf 18143619768341)) (node (lf 12349374612) (lf 131948912230440) (lf 12349374612) (lf 12349374612)) (node (lf 990912328639266970) (lf 8855491117547673960538) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3522841) (lf 7674755343157132083220) (lf 3522841) (lf 3522841))) (node (node (lf 6375596055) (lf 1008900880973791256) (lf 6375596055) (lf 6375596055)) (node (lf 12819292335) (lf 8412697176895033917484) (lf 12819292335) (lf 12819292335)) (node (lf 1062975421309026468) (lf 828743704423596040) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3227975) (lf 6051252716781923729434) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13745036271621) (lf 3441021) (lf 96768029491236) (lf 13745036271621)) (node (lf 1333091880732508196) (lf 774704902110019612) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1663051) (lf 8855337977568157040698) (lf 1663051) (lf 1663051)) (node (lf 16040911023) (lf 7453160222693544607756) (lf 16040911023) (lf 16040911023))) (node (node (lf 5436219409) (lf 1026915282369413164) (lf 7305766433879904206896) (lf 5436219409)) (node (lf 11879702695) (lf 900814488306286632) (lf 11879702695) (lf 11879702695)) (node (lf 1080978823360086160) (lf 1053952271081717832) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 1933532) (lf 5903633724897170210836) (lf 1933532) (lf 1933532))) (node (node (lf 87421711769747) (lf 1026943869403299936) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015642841255) (lf 1080990361923141672) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101321375) (lf 9150639029324633423974) (lf 15101321375) (lf 15101321375)) (node (lf 3195173) (lf 7305631311597431685142) (lf 3195173) (lf 3195173))) (node (node (lf 53328528777241) (lf 900822184887795736) (lf 53328528777241) (lf 53328528777241)) (node (lf 13356277955) (lf 9150666019036560490540) (lf 13356277955) (lf 13356277955)) (node (lf 1108016365720846534) (lf 6493974564656153624584) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3424599) (lf 828759098794573850) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1597573) (lf 3391845) (lf 7453232291282698944544) (lf 1597573)) (node (lf 6644097059) (lf 1008916274136809496) (lf 6644097059) (lf 6644097059)) (node (lf 125907571875973) (lf 8412616117599299239990) (lf 125907571875973) (lf 125907571875973)) (node (lf 1071986469458690250) (lf 7305676339897124077576) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1400971) (lf 102263909990424) (lf 828759099599880230) (lf 1400971)) (node (lf 8633859947400709554314) (lf 8264979100320919928860) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1495254455284170764) (lf 8855464078357723643962) (lf 1495254455284170764) (lf 1495254455284170764)) (node (lf 974931) (lf 7453205258689818394636) (lf 974931) (lf 974931))) (node (node (lf 14161191059) (lf 1026922978950807610) (lf 13289062470) (lf 14161191059)) (node (lf 132503030833297) (lf 102260353220648) (lf 132503030833297) (lf 132503030833297)) (node (lf 65427317907527) (lf 9150666034429723279432) (lf 65427317907527) (lf 65427317907527)) (node (lf 3178761) (lf 828750302298767380) (lf 3178761) (lf 3178761))) (node (node (lf 33537319477269) (lf 837755296490422296) (lf 33537319477269) (lf 33537319477269)) (node (lf 94905178115550791936065562) (lf 8412553061706957799468) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1013431976714698912) (lf 10738425888) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3178801) (lf 828759098526138390) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4630585349) (lf 3309935) (lf 999900283084193824) (lf 4630585349)) (node (lf 88255274378863047984037892) (lf 1026943867054456856) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 56630687948871) (lf 8412724203990356328502) (lf 56630687948871) (lf 56630687948871)) (node (lf 16175177963) (lf 107761266884616) (lf 16175177963) (lf 16175177963))) (node (node (lf 647185) (lf 85770966990876) (lf 8191264187117543702566) (lf 647185)) (node (lf 90673421238059478307651620) (lf 8412616103305648078876) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13893198023) (lf 125351037157440) (lf 13893198023) (lf 13893198023)) (node (lf 2023543) (lf 93467883945996) (lf 2023543) (lf 2023543))) (node (node (lf 47830433718291) (lf 131950455947328) (lf 8191246189211708604484) (lf 47830433718291)) (node (lf 12282388643) (lf 136347495432232) (lf 12282388643) (lf 12282388643)) (node (lf 12765696389844702937114) (lf 1117021358502264918) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3326223) (lf 7453250299084138692628) (lf 3326223) (lf 3326223))) (node (node (lf 990879889489084556) (lf 119852807553048) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1564735) (lf 8486403088396713525292) (lf 1564735) (lf 1564735)) (node (lf 8634112179769926238370) (lf 5903588682303826657288) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3277119) (lf 8191237156723686408214) (lf 3277119) (lf 3277119)))) (node (node (node (lf 13221798021) (lf 3375481) (lf 8781559994178788212768) (lf 13221798021)) (node (lf 88859811120685952419553286) (lf 819740897712603164) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1477224663142137864) (lf 981886979388473402) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 132507192090855) (lf 7453151215494289850380) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1695919) (lf 126452897726504) (lf 7453376411968333201450) (lf 1695919)) (node (lf 1062946280693858444) (lf 8855446047466539712540) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7583965201) (lf 1053967664244621376) (lf 7583965201) (lf 7583965201)) (node (lf 25233924214) (lf 107761535320076) (lf 25233924214) (lf 25233924214))) (node (node (lf 1261025489527685140) (lf 119856096297046) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 11437512784544503578662) (lf 1053962166686400552) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101304989) (lf 8634103170363527299168) (lf 15101304989) (lf 15101304989)) (node (lf 3277083) (lf 114359142055956) (lf 3277083) (lf 3277083))) (node (node (lf 12819112095) (lf 1116987273641295896) (lf 12819112095) (lf 12819112095)) (node (lf 35738356260897) (lf 8412724198492798189612) (lf 35738356260897) (lf 35738356260897)) (node (lf 65428391780423) (lf 6493929528659879837704) (lf 65428391780423) (lf 65428391780423)) (node (lf 3457357) (lf 7010483408616565243930) (lf 3457357) (lf 3457357)))) (node (node (node (lf 79790579942186610048679940) (lf 3383707) (lf 7453340379872779288612) (lf 79790579942186610048679940)) (node (lf 32438613270563) (lf 8412490002516081475612) (lf 32438613270563) (lf 32438613270563)) (node (lf 129207314768067) (lf 1026922976333447226) (lf 129207314768067) (lf 129207314768067)) (node (lf 62129722499121) (lf 6125012663782550487052) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 14026940557) (lf 1116987274916986924) (lf 7453376415266868084784) (lf 14026940557)) (node (lf 12819226795) (lf 1026915279751708712) (lf 12819226795) (lf 12819226795)) (node (lf 1728595) (lf 8486484168583169130568) (lf 1728595) (lf 1728595)) (node (lf 16040845503) (lf 7453160227091591118868) (lf 16040845503) (lf 16040845503))) (node (node (lf 120407060603027) (lf 1117015861950873696) (lf 120407060603027) (lf 120407060603027)) (node (lf 7010591510958326464662) (lf 1117024657037197352) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1843297) (lf 792708309462679560) (lf 1843297) (lf 1843297)) (node (lf 3227943) (lf 6272631657866327261206) (lf 3227943) (lf 3227943))) (node (node (lf 53330676293649) (lf 1026922976333217816) (lf 53330676293649) (lf 53330676293649)) (node (lf 13624729795) (lf 8412553067204515938358) (lf 13624729795) (lf 13624729795)) (node (lf 1108016365720617126) (lf 87970057289736) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3440987) (lf 7453340374375221149722) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1597575) (lf 3539301) (lf 8781397864592202580000) (lf 1597575)) (node (lf 15235063971) (lf 1080973869248479256) (lf 15235063971) (lf 15235063971)) (node (lf 1026930679425286276) (lf 9150485880549023481910) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1071985919098699946) (lf 7453277314084833198088) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 80999653353768227677749252) (lf 119855827861528) (lf 909828290939273254) (lf 80999653353768227677749252)) (node (lf 1417261) (lf 9150422815860589019164) (lf 1417261) (lf 1417261)) (node (lf 6376005711) (lf 9150639005135377612858) (lf 6376005711) (lf 6376005711)) (node (lf 1007667) (lf 7010501415318493364236) (lf 1007667) (lf 1007667))) (node (node (lf 12013756563) (lf 109960223064128) (lf 1071967774337515594) (lf 12013756563)) (node (lf 1080961229026328720) (lf 1035930175722176552) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 12618104419007622332438) (lf 1053962166686400598) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3293449) (lf 7453205263087864905748) (lf 3293449) (lf 3293449))) (node (node (lf 88521223397525) (lf 981870486713761816) (lf 88521223397525) (lf 88521223397525)) (node (lf 102816351084699) (lf 900814488306450476) (lf 102816351084699) (lf 102816351084699)) (node (lf 7181492323) (lf 909820591472197674) (lf 7181492323) (lf 7181492323)) (node (lf 3359031) (lf 96767089967126) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483200005) (lf 3441009) (lf 104464342564896) (lf 2483200005)) (node (lf 11611185285) (lf 1117015860944044056) (lf 11611185285) (lf 11611185285)) (node (lf 127007486189767) (lf 9150593966940080570422) (lf 127007486189767) (lf 127007486189767)) (node (lf 16175177901) (lf 8191264170624869285896) (lf 16175177901) (lf 16175177901))) (node (node (lf 1187975) (lf 1053928084040663068) (lf 114360350015526) (lf 1187975)) (node (lf 97318390292645) (lf 9150485866255372320796) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714439) (lf 136347495612480) (lf 16040714439) (lf 16040714439)) (node (lf 7986798679) (lf 7453277316283856453644) (lf 7986798679) (lf 7986798679))) (node (node (lf 84022336846697872777953286) (lf 109960223178824) (lf 114362363281476) (lf 84022336846697872777953286)) (node (lf 12416606373) (lf 1035937872303685672) (lf 12416606373) (lf 12416606373)) (node (lf 122610379350171) (lf 8634085152666482901082) (lf 122610379350171) (lf 122610379350171)) (node (lf 3162391) (lf 7453340371076686266388) (lf 3162391) (lf 3162391))) (node (node (lf 2214846491) (lf 131948911853592) (lf 2214846491) (lf 2214846491)) (node (lf 34638576148527) (lf 981879282807259180) (lf 34638576148527) (lf 34638576148527)) (node (lf 13134568224772871192612) (lf 6493884492663606050824) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3408193) (lf 8191246163922941165590) (lf 3408193) (lf 3408193)))) (node (node (node (lf 188423) (lf 3473785) (lf 130852622024736) (lf 188423)) (node (lf 1035923583015338118) (lf 85767678656540) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14027399367) (lf 1080966172667019322) (lf 14027399367) (lf 14027399367)) (node (lf 16175194343) (lf 5903633720499123699724) (lf 16175194343) (lf 16175194343))) (node (node (lf 2214731789) (lf 136348502523944) (lf 111062083518506) (lf 2214731789)) (node (lf 7449485359) (lf 9150611967044938924060) (lf 7449485359) (lf 7449485359)) (node (lf 132505178595529) (lf 1117019159478976576) (lf 132505178595529) (lf 132505178595529)) (node (lf 1007723) (lf 108861046964236) (lf 1007723) (lf 1007723))) (node (node (lf 32437673631771) (lf 136348502523990) (lf 32437673631771) (lf 32437673631771)) (node (lf 105015777091763) (lf 1035951066443415592) (lf 105015777091763) (lf 105015777091763)) (node (lf 53332690034767) (lf 9150621011627589025888) (lf 53332690034767) (lf 53332690034767)) (node (lf 3440925) (lf 7010456384819777716246) (lf 3440925) (lf 3440925))) (node (node (lf 14966579355) (lf 981884780365135896) (lf 14966579355) (lf 14966579355)) (node (lf 1441187619047702576) (lf 9150593961442522431532) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 13208400242012121219110) (lf 7453160220494521352200) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3375445) (lf 7674566195271317061658) (lf 3375445) (lf 3375445)))) (node (node (node (lf 79791760605869320014209030) (lf 123154362793995) (lf 7674728330355460833316) (lf 79791760605869320014209030)) (node (lf 58827831861283) (lf 9150359765465805717532) (lf 58827831861283) (lf 58827831861283)) (node (lf 1053962173196812426) (lf 8265123232001670463546) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1657386792527724592) (lf 7231817308207136849932) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 11879587985) (lf 1008906381149601846) (lf 111062486171696) (lf 11879587985)) (node (lf 16040583343) (lf 837769590141796392) (lf 16040583343) (lf 16040583343)) (node (lf 679955) (lf 8412724213885960978504) (lf 679955) (lf 679955)) (node (lf 15973728446) (lf 6125012668180596998164) (lf 15973728446) (lf 15973728446))) (node (node (lf 8043492070650799079562) (lf 1053967666459263076) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9076653869361651826838) (lf 819749695953223724) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1585320401457250336) (lf 9127813128) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3457321) (lf 7453223278585886048278) (lf 3457321) (lf 3457321))) (node (node (lf 123705863954589) (lf 1116994970222805016) (lf 123705863954589) (lf 123705863954589)) (node (lf 15235375299) (lf 9150422830154240180278) (lf 15235375299) (lf 15235375299)) (node (lf 109412288176133265261609034) (lf 7453223270889304653832) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3244383) (lf 7674755346455666966554) (lf 3244383) (lf 3244383)))))) (node (node (node (node (node (lf 286725) (lf 3408225) (lf 6493992592248802672672) (lf 286725)) (node (lf 1008894837821505680) (lf 125351036977176) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 6778560579) (lf 1035927976698970166) (lf 6778560579) (lf 6778560579)) (node (lf 131407546245323) (lf 7231871349203642138632) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 109960827576454) (lf 9060024344) (lf 7674755351953225105444) (lf 109960827576454)) (node (lf 102816082665643) (lf 8412535038512355262492) (lf 102816082665643) (lf 102816082665643)) (node (lf 7315480645) (lf 8412724206189379584058) (lf 7315480645) (lf 7315480645)) (node (lf 132507124990160) (lf 6125039685380314759180) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 1543675923) (lf 1116992772475125814) (lf 891820490707484740) (lf 1543675923)) (node (lf 62126769446957) (lf 1008906378532012072) (lf 62126769446957) (lf 62126769446957)) (node (lf 119860928987282) (lf 8855464086054305038408) (lf 119860928987282) (lf 119860928987282)) (node (lf 3293443) (lf 7305604288900155785236) (lf 3293443) (lf 3293443))) (node (node (lf 18143888236565) (lf 1117021359509012586) (lf 18143888236565) (lf 18143888236565)) (node (lf 33539064422427) (lf 8855256905078282829868) (lf 33539064422427) (lf 33539064422427)) (node (lf 15101321425) (lf 882787998591647766) (lf 15101321425) (lf 15101321425)) (node (lf 3260715) (lf 828753600967917590) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1597587) (lf 3359083) (lf 7674638256163890004000) (lf 1597587)) (node (lf 15235113123) (lf 128649974693912) (lf 15235113123) (lf 15235113123)) (node (lf 56629748359235) (lf 1053942375477067830) (lf 56629748359235) (lf 56629748359235)) (node (lf 7315742765) (lf 909828288926007304) (lf 7315742765) (lf 7315742765))) (node (node (lf 702640716170477700) (lf 128649974185991) (lf 7674728331454972461094) (lf 702640716170477700)) (node (lf 33538124898341) (lf 1035913683047809052) (lf 33538124898341) (lf 33538124898341)) (node (lf 6375989319) (lf 1026930672914726976) (lf 6375989319) (lf 6375989319)) (node (lf 2023651) (lf 7453232280287582666764) (lf 2023651) (lf 2023651))) (node (node (lf 1946361877) (lf 123154362794048) (lf 7453376422963449479230) (lf 1946361877)) (node (lf 3691405331) (lf 5771886632) (lf 3691405331) (lf 3691405331)) (node (lf 2031816) (lf 1035953265466703958) (lf 2031816) (lf 2031816)) (node (lf 3260685) (lf 7453223277486374420500) (lf 3260685) (lf 3260685))) (node (node (lf 121506572230797) (lf 1116978477548142616) (lf 121506572230797) (lf 121506572230797)) (node (lf 855786745484361882) (lf 1035922479140831276) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15369789635) (lf 909831586588475454) (lf 15369789635) (lf 15369789635)) (node (lf 3391803) (lf 999900282413105174) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11074084997) (lf 3359091) (lf 107762877497376) (lf 11074084997)) (node (lf 30239321546787) (lf 1053968763756265496) (lf 30239321546787) (lf 30239321546787)) (node (lf 1035941177349128326) (lf 8634112154473037873206) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129856929871) (lf 130851011411976) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1433739) (lf 9328656424) (lf 7453277332776530870314) (lf 1433739)) (node (lf 130304007577765) (lf 1116978477548617756) (lf 130304007577765) (lf 130304007577765)) (node (lf 7583965263) (lf 1117012562409111616) (lf 7583965263) (lf 7583965263)) (node (lf 16712130743) (lf 12349177868) (lf 16712130743) (lf 16712130743))) (node (node (lf 100065692762246) (lf 1026930672914726919) (lf 8191291226307494019142) (lf 100065692762246)) (node (lf 12349489300) (lf 123151745466408) (lf 12349489300) (lf 12349489300)) (node (lf 999920078253867210) (lf 8855464095949909688410) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3408153) (lf 7453376399873705295892) (lf 3408153) (lf 3408153))) (node (node (lf 4228112411) (lf 900814488306286616) (lf 4228112411) (lf 4228112411)) (node (lf 12819325111) (lf 1080958476085805100) (lf 12819325111) (lf 12819325111)) (node (lf 129757741859012) (lf 5682263782215928414216) (lf 129757741859012) (lf 129757741859012)) (node (lf 3547567) (lf 8781559988681230073878) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1368199) (lf 3375485) (lf 93469494558756) (lf 1368199)) (node (lf 22542605918217) (lf 1116978477548240924) (lf 22542605918217) (lf 22542605918217)) (node (lf 13490495625) (lf 8412616119798322495546) (lf 13490495625) (lf 13490495625)) (node (lf 16040943823) (lf 828744804203675660) (lf 16040943823) (lf 16040943823))) (node (node (lf 5435957257) (lf 94567060389932) (lf 909828291610361904) (lf 5435957257)) (node (lf 7449468967) (lf 819749693805658152) (lf 7449468967) (lf 7449468967)) (node (lf 132506252353681) (lf 1008916274136924232) (lf 132506252353681) (lf 132506252353681)) (node (lf 892989) (lf 114358605185036) (lf 892989) (lf 892989))) (node (node (lf 85232590831888008332066826) (lf 1053962168632688730) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 135802505339063) (lf 1053967664244621352) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101321435) (lf 8855491123045232099428) (lf 15101321435) (lf 15101321435)) (node (lf 3244321) (lf 828750302432985110) (lf 3244321) (lf 3244321))) (node (node (lf 1318945) (lf 1080963973643681816) (lf 1318945) (lf 1318945)) (node (lf 4765294659) (lf 9150620983040286703660) (lf 4765294659) (lf 4765294659)) (node (lf 135805726941351) (lf 7453178234893030866952) (lf 135805726941351) (lf 135805726941351)) (node (lf 3539285) (lf 8191102050933888303130) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 6494001599448057430048) (lf 1138821)) (node (lf 2885984291) (lf 136347495432216) (lf 2885984291) (lf 2885984291)) (node (lf 827461) (lf 900819986804178998) (lf 827461) (lf 827461)) (node (lf 131407411962027) (lf 8191102041038283653128) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 614411) (lf 100064618266648) (lf 130852890460196) (lf 614411)) (node (lf 129205167055019) (lf 837755296893321244) (lf 129205167055019) (lf 129205167055019)) (node (lf 1495254455284219972) (lf 9150593969139103825978) (lf 1495254455284219972) (lf 1495254455284219972)) (node (lf 132506990543024) (lf 7010483400919983849484) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 10134659219) (lf 1008908580172857402) (lf 1071964475802632260) (lf 10134659219)) (node (lf 91882494582086001678942224) (lf 1116992771199516712) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 186922480205844) (lf 9150620998433449492552) (lf 186922480205844) (lf 186922480205844)) (node (lf 3514795) (lf 6125039689778361270292) (lf 3514795) (lf 3514795))) (node (node (lf 33537051025429) (lf 85764591550488) (lf 33537051025429) (lf 33537051025429)) (node (lf 32439015923739) (lf 837764094462738476) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101304993) (lf 792721503602212896) (lf 15101304993) (lf 15101304993)) (node (lf 3391789) (lf 828755799991205910) (lf 3391789) (lf 3391789)))) (node (node (node (lf 872488965) (lf 3539307) (lf 891813892027105312) (lf 872488965)) (node (lf 55528357437477) (lf 1053962166686400536) (lf 55528357437477) (lf 55528357437477)) (node (lf 47834057990211) (lf 8634058111277509328950) (lf 47834057990211) (lf 47834057990211)) (node (lf 893029) (lf 104462731952136) (lf 893029) (lf 893029))) (node (node (lf 139275) (lf 131950724382744) (lf 8191246172719034187814) (lf 139275)) (node (lf 26941055082509) (lf 900805693153017884) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448519) (lf 1117002666804314176) (lf 14027448519) (lf 14027448519)) (node (lf 1859763) (lf 7010528436916257636364) (lf 1859763) (lf 1859763))) (node (node (lf 10537312389) (lf 126452897726528) (lf 8191264200311683235902) (lf 10537312389)) (node (lf 1466531) (lf 126450682822696) (lf 1466531) (lf 1466531)) (node (lf 52232909840411) (lf 1080990361923141718) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244303) (lf 8191102047635353419796) (lf 3244303) (lf 3244303))) (node (node (lf 121506572181645) (lf 4295295000) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362575917) (lf 900814489246040108) (lf 4362575917) (lf 4362575917)) (node (lf 15504007331) (lf 13556998218) (lf 15504007331) (lf 15504007331)) (node (lf 3522875) (lf 7305793441184017317910) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221601413) (lf 3506547) (lf 7674755349754201849888) (lf 13221601413)) (node (lf 56628003266595) (lf 1117021358502264856) (lf 56628003266595) (lf 56628003266595)) (node (lf 44535120453641) (lf 9150666024534118629430) (lf 44535120453641) (lf 44535120453641)) (node (lf 110620845065368920025317422) (lf 7010429357724455305228) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1695879) (lf 123154362794024) (lf 7453340383171314171946) (lf 1695879)) (node (lf 1062946280693907620) (lf 8412724189696705167388) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6510223433) (lf 1080987063388209216) (lf 6510223433) (lf 6510223433)) (node (lf 2039929) (lf 104463000387596) (lf 2039929) (lf 2039929))) (node (node (lf 13745439023113) (lf 1080973870792310856) (lf 122059347443786) (lf 13745439023113)) (node (lf 1499191) (lf 136347495612456) (lf 1499191) (lf 1499191)) (node (lf 999919527894007962) (lf 9150639022727563657306) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3162395) (lf 8191264177221939052564) (lf 3162395) (lf 3162395))) (node (node (lf 6375858207) (lf 1026915279751708696) (lf 6375858207) (lf 6375858207)) (node (lf 12819292319) (lf 8634058105779951190060) (lf 12819292319) (lf 12819292319)) (node (lf 129757741613220) (lf 7453151213295266594824) (lf 129757741613220) (lf 129757741613220)) (node (lf 3293511) (lf 6125039693076896153626) (lf 3293511) (lf 3293511)))) (node (node (node (lf 22541666164741) (lf 3473789) (lf 909828290805055524) (lf 22541666164741)) (node (lf 1333088032240467976) (lf 7379472334386467536924) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 6107553867) (lf 9150485882748046737466) (lf 6107553867) (lf 6107553867)) (node (lf 8855513644349823500462) (lf 7674521151578461880332) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9731940489) (lf 1053936879865249836) (lf 7453340386469849055280) (lf 9731940489)) (node (lf 12819243183) (lf 94563771711528) (lf 12819243183) (lf 12819243183)) (node (lf 1080987069898670224) (lf 1080973869248593992) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16577847519) (lf 6493929535256949604372) (lf 16577847519) (lf 16577847519))) (node (node (lf 102815008792731) (lf 1035951068658057312) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015642841239) (lf 1117019159478976552) (lf 105015642841239) (lf 105015642841239)) (node (lf 14967070927) (lf 9150666050922397696102) (lf 14967070927) (lf 14967070927)) (node (lf 3227941) (lf 7453205264187376533526) (lf 3227941) (lf 3227941))) (node (node (lf 53330676293661) (lf 102260353220632) (lf 53330676293661) (lf 53330676293661)) (node (lf 13624713411) (lf 837769590544482358) (lf 13624713411) (lf 13624713411)) (node (lf 1108016365720846502) (lf 828750301493461000) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3490135) (lf 7453277323980437848090) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1138823) (lf 3424613) (lf 7674593220167616217120) (lf 1138823)) (node (lf 11208532131) (lf 1026930672914726936) (lf 11208532131) (lf 11208532131)) (node (lf 125357748953282) (lf 8486403093894271664182) (lf 125357748953282) (lf 125357748953282)) (node (lf 1071986469458690218) (lf 7453250292487068925960) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1663115) (lf 9060220952) (lf 7305703377987562766374) (lf 1663115)) (node (lf 8633913991695816810634) (lf 8412553052910864777244) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1695823) (lf 9150611983537613340730) (lf 1695823) (lf 1695823)) (node (lf 974899) (lf 7674566187574735667212) (lf 974899) (lf 974899))) (node (node (lf 10403111059) (lf 1053944576715079738) (lf 936859785516154954) (lf 10403111059)) (node (lf 97318457409680) (lf 981886979388424232) (lf 97318457409680) (lf 97318457409680)) (node (lf 52232641372183) (lf 1008926169741606998) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211529) (lf 7010483405318030360596) (lf 3211529) (lf 3211529))) (node (node (lf 33537319477261) (lf 85766202163224) (lf 33537319477261) (lf 33537319477261)) (node (lf 105015911276715) (lf 8633913990591875072044) (lf 105015911276715) (lf 105015911276715)) (node (lf 1859683) (lf 909817292937314340) (lf 1859683) (lf 1859683)) (node (lf 3211569) (lf 7231916392896497319958) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1409392645) (lf 3342703) (lf 12349341728) (lf 1409392645)) (node (lf 11611185315) (lf 1035951066443415576) (lf 11611185315) (lf 11611185315)) (node (lf 98530627489893313900199942) (lf 8486511180285328752694) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906726117) (lf 7453376393276635529224) (lf 15906726117) (lf 15906726117))) (node (node (lf 647199) (lf 85770967187484) (lf 111061815083046) (lf 647199)) (node (lf 90673421238059478307651596) (lf 8486403079600620503068) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14966972619) (lf 126450683002944) (lf 14966972619) (lf 14966972619)) (node (lf 8121147495) (lf 828759097855049740) (lf 8121147495) (lf 8121147495))) (node (node (lf 47830836387863) (lf 131950724382784) (lf 108864805060676) (lf 47830836387863)) (node (lf 12282388627) (lf 109956934729768) (lf 12282388627) (lf 12282388627)) (node (lf 12765696388194831515674) (lf 1117024657037197398) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3178773) (lf 7453277320681902964756) (lf 3178773) (lf 3178773))) (node (node (lf 990878240020267148) (lf 123151745089560) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 35738356244535) (lf 8633977040986658373676) (lf 35738356244535) (lf 35738356244535)) (node (lf 1876069) (lf 6051162634893771505672) (lf 1876069) (lf 1876069)) (node (lf 3309887) (lf 107762206408726) (lf 3309887) (lf 3309887)))) (node (node (node (lf 7231862348606289805445) (lf 3408249) (lf 8191291205416773091360) (lf 7231862348606289805445)) (node (lf 88859811120685952352403462) (lf 837755296490520604) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912455614661) (lf 1008908577555349562) (lf 114912455614661) (lf 114912455614661)) (node (lf 16175194347) (lf 7674512144379207122956) (lf 16175194347) (lf 16175194347))) (node (node (lf 7600842271574581133446) (lf 128651921014824) (lf 7674737340853250474026) (lf 7600842271574581133446)) (node (lf 3288719403) (lf 8486529180390187106332) (lf 3288719403) (lf 3288719403)) (node (lf 62128917192777) (lf 1080989262411497536) (lf 62128917192777) (lf 62128917192777)) (node (lf 3080313) (lf 8781532961585907662860) (lf 3080313) (lf 3080313))) (node (node (lf 1261021641035644936) (lf 123154362794070) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 11437512784544503578646) (lf 1080983764853276712) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123160135155868) (lf 8855464099248444571744) (lf 123160135155868) (lf 123160135155868)) (node (lf 3293467) (lf 122055723565076) (lf 3293467) (lf 3293467))) (node (node (lf 14966595743) (lf 100059853537304) (lf 14966595743) (lf 14966595743)) (node (lf 35738356162593) (lf 8486511174787770613804) (lf 35738356162593) (lf 35738356162593)) (node (lf 65428391780391) (lf 828744803935240200) (lf 65428391780391) (lf 65428391780391)) (node (lf 3490125) (lf 7231844337501482516506) (lf 3490125) (lf 3490125)))) (node (node (node (lf 79791760533807327459983364) (lf 9059893259) (lf 7674701308757696561188) (lf 79791760533807327459983364)) (node (lf 58826892337187) (lf 8486276978811053899804) (lf 58826892337187) (lf 58826892337187)) (node (lf 981897982089117834) (lf 1053944574500323386) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1657386792662171728) (lf 6272586616372495335436) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 10805715081) (lf 100064618348598) (lf 7674737344151785357360) (lf 10805715081)) (node (lf 16040452267) (lf 1053936877918584872) (lf 16040452267) (lf 16040452267)) (node (lf 712787) (lf 8634058121173113978952) (lf 712787) (lf 712787)) (node (lf 16510730462) (lf 82473304375316) (lf 16510730462) (lf 16510730462))) (node (node (lf 120409073885339) (lf 1053967664244621319) (lf 120409073885339) (lf 120409073885339)) (node (lf 9076653869361651925158) (lf 6863008545114027376684) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332689952801) (lf 891787501265010696) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260711) (lf 6493992586751244533782) (lf 3260711) (lf 3260711))) (node (node (lf 87045020344130017658339344) (lf 1035930175722176536) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 14161600707) (lf 8486340043499488362550) (lf 14161600707) (lf 14161600707)) (node (lf 9076870067985174806694) (lf 6125057697579801018376) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3473755) (lf 107762474844186) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1204363) (lf 3359079) (lf 7453250305681208459296) (lf 1204363)) (node (lf 11476983971) (lf 1117002666804314136) (lf 11476983971) (lf 11476983971)) (node (lf 125357547602052) (lf 981884780365398070) (lf 125357547602052) (lf 125357547602052)) (node (lf 1941613) (lf 7674638242969750470664) (lf 1941613) (lf 1941613))) (node (node (lf 95117487743109) (lf 123154362794008) (lf 12349390886) (lf 95117487743109)) (node (lf 26941055131685) (lf 900805692213428252) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449747535) (lf 9150666026733141884986) (lf 7449747535) (lf 7449747535)) (node (lf 811091) (lf 7453223273088327909388) (lf 811091) (lf 811091))) (node (node (lf 14161240211) (lf 109960491499584) (lf 13960151120) (lf 14161240211)) (node (lf 131953275027600) (lf 1053944574500093992) (lf 131953275027600) (lf 131953275027600)) (node (lf 16711950537) (lf 1080983764853276758) (lf 16711950537) (lf 16711950537)) (node (lf 3326217) (lf 7674566191972782178324) (lf 3326217) (lf 3326217))) (node (node (lf 88521223397517) (lf 1026906483658555416) (lf 88521223397517) (lf 88521223397517)) (node (lf 104466155454634) (lf 94563771875372) (lf 104466155454634) (lf 104466155454634)) (node (lf 6913024067) (lf 101166881923120) (lf 6913024067) (lf 6913024067)) (node (lf 3408183) (lf 8781442895090918227990) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630683653) (lf 3457393) (lf 7305793446681575456800) (lf 4630683653)) (node (lf 15369347237) (lf 1035953265466703896) (lf 15369347237) (lf 15369347237)) (node (lf 927851487757353094) (lf 8486529194683838267446) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 15906676909) (lf 111059801817096) (lf 15906676909) (lf 15906676909))) (node (node (lf 1302673) (lf 1116978478823964700) (lf 122056931524646) (lf 1302673)) (node (lf 97318390292621) (lf 981870486714236956) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040845519) (lf 1008926169741606976) (lf 16040845519) (lf 16040845519)) (node (lf 7986798647) (lf 7674638245168773726220) (lf 7986798647) (lf 7986798647))) (node (node (lf 84023517438318590189256710) (lf 981894675969933319) (lf 122058944790596) (lf 84023517438318590189256710)) (node (lf 12416606357) (lf 1053952271081603112) (lf 12416606357) (lf 12416606357)) (node (lf 121510733373595) (lf 8855446081551400173658) (lf 121510733373595) (lf 121510733373595)) (node (lf 3211543) (lf 104463537258516) (lf 3211543) (lf 3211543))) (node (node (lf 2214846487) (lf 136347495235608) (lf 2214846487) (lf 2214846487)) (node (lf 96111964126363120197550110) (lf 1008900880974135340) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1603340847750348836) (lf 7231754255613330292744) (lf 1603340847750348836) (lf 1603340847750348836)) (node (lf 3440961) (lf 108861718052886) (lf 3440961) (lf 3440961)))) (node (node (node (lf 319495) (lf 3506553) (lf 7453232293481722200100) (lf 319495)) (node (lf 1035927981061849222) (lf 1008892084880736284) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912455614601) (lf 1116994970222854202) (lf 114912455614601) (lf 114912455614601)) (node (lf 132507192058031) (lf 6051207673089068548108) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 3288473613) (lf 819749699241558060) (lf 8781559999676346351658) (lf 3288473613)) (node (lf 3154468903) (lf 9150620974244193681436) (lf 3154468903) (lf 3154468903)) (node (lf 132506252353743) (lf 1080992560946430016) (lf 132506252353743) (lf 132506252353743)) (node (lf 1007707) (lf 7674755338759085572108) (lf 1007707) (lf 1007707))) (node (node (lf 50031738724379) (lf 136348770959446) (lf 50031738724379) (lf 50031738724379)) (node (lf 101717107957927) (lf 1053965465221333032) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232909938767) (lf 8855491120846208843872) (lf 52232909938767) (lf 52232909938767)) (node (lf 3490077) (lf 7305604289999667413014) (lf 3490077) (lf 3490077))) (node (node (lf 12819095703) (lf 1008906378532012056) (lf 12819095703) (lf 12819095703)) (node (lf 1441187619047702560) (lf 8634103141776224976940) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 131407143526599) (lf 7674521149379438624776) (lf 131407143526599) (lf 131407143526599)) (node (lf 3391829) (lf 7453223280784909303834) (lf 3391829) (lf 3391829)))) (node (node (node (lf 79174032212100) (lf 136348502523915) (lf 107763145932836) (lf 79174032212100)) (node (lf 90067113590792198824411146) (lf 6863008536317934354460) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8634058124478159274122) (lf 8412697184591615311930) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132507192107217) (lf 7305604284502109274124) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14027071633) (lf 1026920779927552054) (lf 114361021104176) (lf 14027071633)) (node (lf 1450033) (lf 100059853537320) (lf 1450033) (lf 1450033)) (node (lf 6107619411) (lf 8486511190180933402696) (lf 6107619411) (lf 6107619411)) (node (lf 135255903944894) (lf 6272586620770541846548) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 8043618172539944263818) (lf 1080989263955099748) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 9076653868811560468630) (lf 8043600165833586163756) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1585320401457250336) (lf 747674512212148236) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3522857) (lf 7674584207470803320854) (lf 3522857) (lf 3522857))) (node (node (lf 123705863938193) (lf 109955995140120) (lf 123705863938193) (lf 123705863938193)) (node (lf 1613893) (lf 900819985864589366) (lf 1613893) (lf 1613893)) (node (lf 109412288176133265261609002) (lf 90169080578056) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3277151) (lf 8191264180520473935898) (lf 3277151) (lf 3277151)))))) (node (node (node (node (node (lf 286739) (lf 3440993) (lf 7453223284083444187168) (lf 286739)) (node (lf 123156108132496) (lf 126450682822680) (lf 123156108132496) (lf 123156108132496)) (node (lf 598085) (lf 1053942375476887606) (lf 598085) (lf 598085)) (node (lf 131407546245291) (lf 7305658325498614562824) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 106507) (lf 2684551179) (lf 111061680865316) (lf 106507)) (node (lf 129204361732267) (lf 8633895967397272535068) (lf 129204361732267) (lf 129204361732267)) (node (lf 5033730061) (lf 8486511182484352008250) (lf 5033730061) (lf 5033730061)) (node (lf 132507124990128) (lf 6272613637970259607564) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1812111379) (lf 102263641784378) (lf 909834889216999492) (lf 1812111379)) (node (lf 35737416572945) (lf 1026920777309929512) (lf 35737416572945) (lf 35737416572945)) (node (lf 5570600981) (lf 9150611991234194735176) (lf 5570600981) (lf 5570600981)) (node (lf 3318163) (lf 7453178241490100633620) (lf 3318163) (lf 3318163))) (node (node (lf 18143888236557) (lf 1117021359777448042) (lf 18143888236557) (lf 18143888236557)) (node (lf 34638576115755) (lf 9150404810258172526636) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101321377) (lf 909809596355919894) (lf 15101321377) (lf 15101321377)) (node (lf 3309867) (lf 7453232285785140805654) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597603) (lf 3391851) (lf 8191147090228696973344) (lf 1597603)) (node (lf 8338730055520019054755) (lf 131948912230424) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 47834058006599) (lf 1080963973643943990) (lf 47834058006599) (lf 47834058006599)) (node (lf 7584194661) (lf 999900281473581064) (lf 7584194661) (lf 7584194661))) (node (node (lf 774698310208405636) (lf 128651921014808) (lf 107763280150566) (lf 774698310208405636)) (node (lf 24741897609229) (lf 1053928081825726492) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731143) (lf 1035937872303685696) (lf 7449731143) (lf 7449731143)) (node (lf 2023635) (lf 8191102043237306908684) (lf 2023635) (lf 2023635))) (node (node (lf 1677893637) (lf 123154631229504) (lf 7674737351848366751806) (lf 1677893637)) (node (lf 11289668611578869858322) (lf 119852807749672) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 16644833480) (lf 1053967664244621398) (lf 16644833480) (lf 16644833480)) (node (lf 3293453) (lf 90169885884436) (lf 3293453) (lf 3293453))) (node (node (lf 88521223348365) (lf 94560953106456) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362575931) (lf 1053936877918748716) (lf 4362575931) (lf 4362575931)) (node (lf 15369789603) (lf 936856482887630916) (lf 15369789603) (lf 15369789603)) (node (lf 3440955) (lf 12349259798) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13221568645) (lf 3391859) (lf 7453376406470775062560) (lf 13221568645)) (node (lf 30239724216359) (lf 1080990361923141656) (lf 30239724216359) (lf 30239724216359)) (node (lf 1646665) (lf 9150620988537844842550) (lf 1646665) (lf 1646665)) (node (lf 62129856929839) (lf 6051198665889813790732) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1695883) (lf 109960223064104) (lf 96768432144426) (lf 1695883)) (node (lf 130304007577741) (lf 8412697168098940895260) (lf 130304007577741) (lf 130304007577741)) (node (lf 53331750412361) (lf 1026943867054456896) (lf 53331750412361) (lf 53331750412361)) (node (lf 2023655) (lf 1071957875780075532) (lf 2023655) (lf 2023655))) (node (node (lf 100066162565254) (lf 1026930672914726923) (lf 114362497499206) (lf 100066162565254)) (node (lf 101167016476820) (lf 125351037157416) (lf 101167016476820) (lf 101167016476820)) (node (lf 999920078253867162) (lf 9150612001129799385178) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3424537) (lf 7674737328758622568468) (lf 3424537) (lf 3424537))) (node (node (lf 6375596059) (lf 94563771711512) (lf 6375596059) (lf 6375596059)) (node (lf 12819325103) (lf 1116987273641639980) (lf 12819325103) (lf 12819325103)) (node (lf 129757741858980) (lf 5903624711100845686792) (lf 129757741858980) (lf 129757741858980)) (node (lf 3391811) (lf 114359276273686) (lf 3391811) (lf 3391811)))) (node (node (node (lf 1630343) (lf 3391869) (lf 7010555471708161441828) (lf 1630343)) (node (lf 26940786663433) (lf 6715389547731715719196) (lf 26940786663433) (lf 26940786663433)) (node (lf 14027399305) (lf 8486403096093294919738) (lf 14027399305) (lf 14027399305)) (node (lf 16040943791) (lf 7231799293808627335180) (lf 16040943791) (lf 16040943791))) (node (node (lf 3288604689) (lf 981879285827190828) (lf 936849889374634032) (lf 3288604689)) (node (lf 7449600047) (lf 837764092583575592) (lf 7449600047) (lf 7449600047)) (node (lf 1080987069898670280) (lf 1026930672914841672) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 208915397443644) (lf 122055186694156) (lf 208915397443644) (lf 208915397443644))) (node (node (lf 85232590957989897477251082) (lf 1117012563415990362) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 101717107859607) (lf 1080989262411497512) (lf 101717107859607) (lf 101717107859607)) (node (lf 123710025195679) (lf 9150639028225121796196) (lf 123710025195679) (lf 123710025195679)) (node (lf 3277089) (lf 7010483406417541988374) (lf 3277089) (lf 3277089))) (node (node (lf 35736342749209) (lf 1116992771199516696) (lf 35736342749209) (lf 35736342749209)) (node (lf 5033746499) (lf 8855491092258906521644) (lf 5033746499) (lf 5033746499)) (node (lf 131407143297191) (lf 6051252706886319079432) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359063) (lf 6494019610548032061466) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1204357) (lf 3539297) (lf 828753601639006240) (lf 1204357)) (node (lf 2886000675) (lf 109956934729752) (lf 2886000675) (lf 2886000675)) (node (lf 565253) (lf 8043681236124437119030) (lf 565253) (lf 565253)) (node (lf 131407411765419) (lf 91268592222216) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1155211) (lf 100064886702104) (lf 7453250308979743342630) (lf 1155211)) (node (lf 129205167022243) (lf 7379535384781250838556) (lf 129205167022243) (lf 129205167022243)) (node (lf 1495254455284219916) (lf 8486529196882861523002) (lf 1495254455284219916) (lf 1495254455284219916)) (node (lf 1007735) (lf 7231844329804901122060) (lf 1007735) (lf 1007735))) (node (node (lf 10403094675) (lf 1008908577555300363) (lf 909835988728627270) (lf 10403094675)) (node (lf 91882494649641645491159056) (lf 102258876825640) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 186922480205844) (lf 8855491107652069310536) (lf 186922480205844) (lf 186922480205844)) (node (lf 3547567) (lf 6272613642368306118676) (lf 3547567) (lf 3547567))) (node (node (lf 33537051025421) (lf 774704900767711256) (lf 33537051025421) (lf 33537051025421)) (node (lf 94905178124558541550665770) (lf 8043618180232095678508) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123709890896033) (lf 882793496149786656) (lf 123709890896033) (lf 123709890896033)) (node (lf 3457325) (lf 7453250300183650320406) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1409359877) (lf 3244399) (lf 909828290536620064) (lf 1409359877)) (node (lf 55528088969221) (lf 1080983764853276696) (lf 55528088969221) (lf 55528088969221)) (node (lf 56630151012419) (lf 8855419040162426601526) (lf 56630151012419) (lf 56630151012419)) (node (lf 7315693613) (lf 7453367386077380771848) (lf 7315693613) (lf 7315693613))) (node (node (lf 253969) (lf 136348502523928) (lf 108862791794726) (lf 253969)) (node (lf 33538393350157) (lf 8043681221830785957916) (lf 33538393350157) (lf 33538393350157)) (node (lf 14966989007) (lf 119852807929920) (lf 14966989007) (lf 14966989007)) (node (lf 1728691) (lf 7231889365801174908940) (lf 1728691) (lf 1728691))) (node (node (lf 85771907383428) (lf 126453166161984) (lf 111063425695806) (lf 85771907383428)) (node (lf 1466515) (lf 128649974513704) (lf 1466515) (lf 1466515)) (node (lf 12765696389844703002698) (lf 1117019159478976598) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3260687) (lf 91269397528596) (lf 3260687) (lf 3260687))) (node (node (lf 720662262378037388) (lf 109955994943512) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4362575901) (lf 8043681230626878980140) (lf 4362575901) (lf 4362575901)) (node (lf 15772442819) (lf 5460866824533992112136) (lf 15772442819) (lf 15772442819)) (node (lf 3211583) (lf 7453367393773962166294) (lf 3211583) (lf 3211583)))) (node (node (node (lf 11074183301) (lf 3539315) (lf 8191264183819008819232) (lf 11074183301)) (node (lf 88858040197222780681601030) (lf 1117024657037197336) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535120437257) (lf 900822184887844922) (lf 44535120437257) (lf 44535120437257)) (node (lf 13503521126143666798638) (lf 7231790286609372577804) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1433759) (lf 123154631229480) (lf 7453367404769078444074) (lf 1433759)) (node (lf 1062946280693907596) (lf 8486511165991677591580) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7583965257) (lf 1117015860944044096) (lf 7583965257) (lf 7583965257)) (node (lf 25233924214) (lf 7305793435686459179020) (lf 25233924214) (lf 25233924214))) (node (node (lf 18143619768329) (lf 1080973871060746312) (lf 18143619768329) (lf 18143619768329)) (node (lf 34638307581975) (lf 1008926169741606952) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101305051) (lf 9150666044325327929434) (lf 15101305051) (lf 15101305051)) (node (lf 3195163) (lf 111060607123476) (lf 3195163) (lf 3195163))) (node (node (lf 10805829787) (lf 1053936877918584856) (lf 10805829787) (lf 10805829787)) (node (lf 860289795624386718) (lf 8855419034664868462636) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1892455) (lf 81372987424776) (lf 1892455) (lf 1892455)) (node (lf 3408201) (lf 6272613645666841002010) (lf 3408201) (lf 3408201)))) (node (node (node (lf 22541666230281) (lf 3506557) (lf 12349374500) (lf 22541666230281)) (node (lf 1333091880732491784) (lf 774704903586414620) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 6107521091) (lf 981886979388653626) (lf 6107521091) (lf 6107521091)) (node (lf 1974385) (lf 82472767504396) (lf 1974385) (lf 1974385))) (node (node (lf 10805715085) (lf 1053936880133685292) (lf 104465416306736) (lf 10805715085)) (node (lf 16040468655) (lf 981879282806915112) (lf 16040468655) (lf 16040468655)) (node (lf 8855446076609906933904) (lf 8265123239698251857992) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16577847487) (lf 828744804740546580) (lf 16577847487) (lf 16577847487))) (node (node (lf 120407194837147) (lf 1053965467167572064) (lf 120407194837147) (lf 120407194837147)) (node (lf 100617327796375) (lf 1080992560946429992) (lf 100617327796375) (lf 100617327796375)) (node (lf 14967070879) (lf 9150666053121420951658) (lf 14967070879) (lf 14967070879)) (node (lf 3162407) (lf 87970996813846) (lf 3162407) (lf 3162407))) (node (node (lf 35736342700049) (lf 981886979388424216) (lf 35736342700049) (lf 35736342700049)) (node (lf 14161584323) (lf 7379535399074901999670) (lf 14161584323) (lf 14161584323)) (node (lf 1071983720075411622) (lf 7231844327605877866504) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3359067) (lf 96767358402586) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1204359) (lf 3457381) (lf 8191102054232423186464) (lf 1204359)) (node (lf 11476967587) (lf 1035937872303685656) (lf 11476967587) (lf 11476967587)) (node (lf 109964384813188) (lf 8633977046484216512566) (lf 109964384813188) (lf 109964384813188)) (node (lf 1071986469458493610) (lf 93467615510536) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1155085) (lf 109960223064088) (lf 7453277330577507614758) (lf 1155085)) (node (lf 8633913990596238000266) (lf 8633913981795782049820) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5436465227) (lf 9150620990736868098106) (lf 5436465227) (lf 5436465227)) (node (lf 1007715) (lf 8191075021639542636556) (lf 1007715) (lf 1007715))) (node (node (lf 12013723795) (lf 1116994971229945914) (lf 999910180299456586) (lf 12013723795)) (node (lf 131953275027628) (lf 1008908577555300392) (lf 131953275027628) (lf 131953275027628)) (node (lf 12618104422856248672326) (lf 1026940568519524438) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3227913) (lf 7231844334202947633172) (lf 3227913) (lf 3227913))) (node (node (lf 10478020867438799962132) (lf 900805692213133336) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 105015911276699) (lf 8855274919476792344620) (lf 105015911276699) (lf 105015911276699)) (node (lf 6913040483) (lf 792724802137096230) (lf 6913040483) (lf 6913040483)) (node (lf 3244337) (lf 7453277321781414592534) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2483134469) (lf 3375473) (lf 7453340377673756033056) (lf 2483134469)) (node (lf 125905692565667) (lf 1053965465221333016) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217785703672605851654) (lf 8634085132875273601078) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906726061) (lf 108860778528776) (lf 15906726061) (lf 15906726061))) (node (node (lf 81605370723245044590002182) (lf 85771235622940) (lf 8781559997477323096102) (lf 81605370723245044590002182)) (node (lf 90673421238057828838834188) (lf 8633977032190565351452) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16040714443) (lf 128649974693952) (lf 16040714443) (lf 16040714443)) (node (lf 8121147479) (lf 7010555458514021908492) (lf 8121147479) (lf 8121147479))) (node (node (lf 47832447000599) (lf 136348502523968) (lf 111063828348996) (lf 47832447000599)) (node (lf 12550824099) (lf 981894675969933352) (lf 12550824099) (lf 12550824099)) (node (lf 122610379350227) (lf 8412724223781565628506) (lf 122610379350227) (lf 122610379350227)) (node (lf 3195157) (lf 96766955749396) (lf 3195157) (lf 3195157))) (node (node (lf 990879889489035404) (lf 125351036780568) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 35738356211759) (lf 8855337969871575646252) (lf 35738356211759) (lf 35738356211759)) (node (lf 1603340847750594628) (lf 6124949611188743929864) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3350935) (lf 7453376400973216923670) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1105927) (lf 3424633) (lf 114359947362336) (lf 1105927)) (node (lf 127005875298467) (lf 85766202261532) (lf 127005875298467) (lf 127005875298467)) (node (lf 13490512069) (lf 1026922976333267002) (lf 13490512069) (lf 13490512069)) (node (lf 132507192090831) (lf 81373255860236) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1187857) (lf 131950455947304) (lf 7674755355251759988778) (lf 1187857)) (node (lf 3288719399) (lf 8634103132980131954716) (lf 3288719399) (lf 3288719399)) (node (lf 101553901350691461298454544) (lf 1117018059967332416) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16712130745) (lf 7453376395475658784780) (lf 16712130745) (lf 16712130745))) (node (node (lf 1261025489527685128) (lf 126452897726550) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 11437512780695877238806) (lf 1117012562409111592) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1826911) (lf 9150612004428334268512) (lf 1826911) (lf 1826911)) (node (lf 3375389) (lf 5903651740395191353366) (lf 3375389) (lf 3375389))) (node (node (lf 10671579287) (lf 900819985864507416) (lf 10671579287) (lf 10671579287)) (node (lf 35738221944865) (lf 8634085127377715462188) (lf 35738221944865) (lf 35738221944865)) (node (lf 61029808136231) (lf 7231799291609604079624) (lf 61029808136231) (lf 61029808136231)) (node (lf 3178833) (lf 7305631313796454940698) (lf 3178833) (lf 3178833)))) (node (node (node (lf 79791760605864921497911300) (lf 9060024331) (lf 7305793448880598712356) (lf 79791760605864921497911300)) (node (lf 58827831877675) (lf 8633850931400998748188) (lf 58827831877675) (lf 58827831877675)) (node (lf 1053955576127045770) (lf 1080966172667199546) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1657386792662171696) (lf 6493947545257412608012) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 11879456905) (lf 100064618528822) (lf 108863462883376) (lf 11879456905)) (node (lf 12819226791) (lf 1080958476085461032) (lf 12819226791) (lf 12819226791)) (node (lf 745555) (lf 8855419050058031251528) (lf 745555) (lf 745555)) (node (lf 16510730430) (lf 5903651739295679725588) (lf 16510730430) (lf 16510730430))) (node (node (lf 120409073868947) (lf 1053967666190827620) (lf 120409073868947) (lf 120409073868947)) (node (lf 9076653869361651925142) (lf 819749694476828716) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 193520556818512) (lf 909801899774525448) (lf 193520556818512) (lf 193520556818512)) (node (lf 3309863) (lf 7231862349700968775702) (lf 3309863) (lf 3309863))) (node (node (lf 87046200935750735069642768) (lf 1053944574500093976) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 15235342531) (lf 8633913996089433210934) (lf 15235342531) (lf 15235342531)) (node (lf 1925227) (lf 6272631650169745866760) (lf 1925227) (lf 1925227)) (node (lf 3490139) (lf 7453376403172240179226) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1335435) (lf 3408231) (lf 7674611234566125731872) (lf 1335435)) (node (lf 12013854883) (lf 119852807929880) (lf 12013854883) (lf 12013854883)) (node (lf 125357748953220) (lf 1008906378532274230) (lf 125357748953220) (lf 125357748953220)) (node (lf 7584194667) (lf 96766150443016) (lf 7584194667) (lf 7584194667))) (node (node (lf 95118293082253) (lf 123154631229464) (lf 7453340380972290916390) (lf 95118293082253)) (node (lf 33538393350187) (lf 85767678853148) (lf 33538393350187) (lf 33538393350187)) (node (lf 5302214727) (lf 109956934729792) (lf 5302214727) (lf 5302214727)) (node (lf 811059) (lf 90169349013516) (lf 811059) (lf 811059))) (node (node (lf 7748434236364146507923) (lf 9060401216) (lf 15973417070) (lf 7748434236364146507923)) (node (lf 131953275011216) (lf 1080966172666970152) (lf 131953275011216) (lf 131953275011216)) (node (lf 16644833480) (lf 1117012562409111638) (lf 16644833480) (lf 16644833480)) (node (lf 3178765) (lf 87970862596116) (lf 3178765) (lf 3178765))) (node (node (lf 121506840682651) (lf 1035913683047514136) (lf 121506840682651) (lf 121506840682651)) (node (lf 104466155454618) (lf 981879282807078956) (lf 104466155454618) (lf 104466155454618)) (node (lf 7181459523) (lf 882802292242808880) (lf 7181459523) (lf 7181459523)) (node (lf 3424567) (lf 855785094336987158) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630814725) (lf 3482023) (lf 7453367399271520305184) (lf 4630814725)) (node (lf 15369281669) (lf 1053967664244621336) (lf 15369281669) (lf 15369281669)) (node (lf 8486430125394151096454) (lf 8634103147273783115830) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1080994218402152620) (lf 8781559980984648679432) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1433745) (lf 94567328481320) (lf 130853024677926) (lf 1433745)) (node (lf 95119232770189) (lf 1008892084881113116) (lf 95119232770189) (lf 95119232770189)) (node (lf 1712209) (lf 1026940568519524416) (lf 1712209) (lf 1712209)) (node (lf 7986667575) (lf 96766418878476) (lf 7986667575) (lf 7986667575))) (node (node (lf 84023517546408279781031942) (lf 981894675969933323) (lf 130855037943876) (lf 84023517546408279781031942)) (node (lf 12013838485) (lf 1080973869248479272) (lf 12013838485) (lf 12013838485)) (node (lf 122610245066955) (lf 9150593986731289870426) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227927) (lf 7453367392674450538516) (lf 3227927) (lf 3227927))) (node (node (lf 4228128799) (lf 819749693805658136) (lf 4228128799) (lf 4228128799)) (node (lf 11732417495893935505438) (lf 1026915279752052780) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 130307497681061) (lf 7453115184498247565320) (lf 130307497681061) (lf 130307497681061)) (node (lf 3473729) (lf 7674755344256643710998) (lf 3473729) (lf 3473729)))) (node (node (node (lf 581639) (lf 3539321) (lf 91270471270436) (lf 581639)) (node (lf 1035927981531652230) (lf 1026906483658653724) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13490512009) (lf 900822185827434554) (lf 13490512009) (lf 13490512009)) (node (lf 16175194319) (lf 6124994649384040972300) (lf 16175194319) (lf 16175194319))) (node (node (lf 5435957261) (lf 94567060209708) (lf 114360618450986) (lf 5435957261)) (node (lf 4228243499) (lf 8855491083462813499420) (lf 4228243499) (lf 4228243499)) (node (lf 132506252353737) (lf 1117021358502264896) (lf 132506252353737) (lf 132506252353737)) (node (lf 1007675) (lf 8191264172823892541452) (lf 1007675) (lf 1007675))) (node (node (lf 50031738740763) (lf 1008926169741606919) (lf 50031738740763) (lf 50031738740763)) (node (lf 101717107957911) (lf 1080987063388209192) (lf 101717107957911) (lf 101717107957911)) (node (lf 105784551419033653416149022) (lf 9150639026026098540640) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3522845) (lf 7453178242589612261398) (lf 3522845) (lf 3522845))) (node (node (lf 14966579351) (lf 1026920777309929496) (lf 14966579351) (lf 14966579351)) (node (lf 1441187619047604256) (lf 8855464070661142249516) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 131407143526567) (lf 82472499068936) (lf 131407143526567) (lf 131407143526567)) (node (lf 3424597) (lf 828753601236353050) (lf 3424597) (lf 3424597)))) (node (node (node (lf 900799099506311300) (lf 85770966892568) (lf 7453376408669798318116) (lf 900799099506311300)) (node (lf 90068884478223274941366282) (lf 819740898383806492) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436432453) (lf 8634058113476532584506) (lf 5436432453) (lf 5436432453)) (node (lf 132507192107185) (lf 7453178237092054122508) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14027202705) (lf 1053942377423388726) (lf 122057602613296) (lf 14027202705)) (node (lf 62126769446959) (lf 900819985864507432) (lf 62126769446959) (lf 62126769446959)) (node (lf 6107586627) (lf 8634085142770878251080) (lf 6107586627) (lf 6107586627)) (node (lf 3162371) (lf 6493947549655459119124) (lf 3162371) (lf 3162371))) (node (node (lf 8043618171440365453450) (lf 1117018060974129252) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16711622839) (lf 8264961094718503436332) (lf 16711622839) (lf 16711622839)) (node (lf 193520556703776) (lf 909804098797781004) (lf 193520556703776) (lf 193520556703776)) (node (lf 3162411) (lf 90170020102166) (lf 3162411) (lf 3162411))) (node (node (lf 88521290514576) (lf 5771886616) (lf 88521290514576) (lf 88521290514576)) (node (lf 4899512387) (lf 981884780365217846) (lf 4899512387) (lf 4899512387)) (node (lf 109412288176133265261412394) (lf 6272640657369000624136) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3318163) (lf 111061009776666) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3473761) (lf 90170691190816) (lf 77978150488493595035746308)) (node (lf 123156108116112) (lf 128649974513688) (lf 123156108116112) (lf 123156108116112)) (node (lf 6778593349) (lf 1080963973643763766) (lf 6778593349) (lf 6778593349)) (node (lf 130307900137643) (lf 7453232278088559411208) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 221195) (lf 9328459800) (lf 114360215797796) (lf 221195)) (node (lf 102815948431523) (lf 8855256896282189807644) (lf 102815948431523) (lf 102815948431523)) (node (lf 7315529797) (lf 8634085135074296856634) (lf 7315529797) (lf 7315529797)) (node (lf 1085498367919390896) (lf 6493974566855176880140) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1812127763) (lf 981886982677020730) (lf 936856486981271620) (lf 1812127763)) (node (lf 62126769446953) (lf 1053942375476805672) (lf 62126769446953) (lf 62126769446953)) (node (lf 22817685572) (lf 8634112164368642523208) (lf 22817685572) (lf 22817685572)) (node (lf 3449251) (lf 7674539170375017906196) (lf 3449251) (lf 3449251))) (node (node (lf 33537319477275) (lf 1117024658043895920) (lf 33537319477275) (lf 33537319477275)) (node (lf 34638576115739) (lf 837764092986343468) (lf 34638576115739) (lf 34638576115739)) (node (lf 123710025113761) (lf 10067337238) (lf 123710025113761) (lf 123710025113761)) (node (lf 3326251) (lf 91269531746326) (lf 3326251) (lf 3326251)))) (node (node (node (lf 7158066364012550996100) (lf 3441003) (lf 96767761055776) (lf 7158066364012550996100)) (node (lf 1351717) (lf 136347495612440) (lf 1351717) (lf 1351717)) (node (lf 56630151028807) (lf 1116992771199778870) (lf 56630151028807) (lf 56630151028807)) (node (lf 925805) (lf 12349145096) (lf 925805) (lf 925805))) (node (node (lf 774704907479523466) (lf 128652189450264) (lf 7453376409769309945894) (lf 774704907479523466)) (node (lf 33538124898317) (lf 1080949679992602652) (lf 33538124898317) (lf 33538124898317)) (node (lf 7449862223) (lf 1053952271081603136) (lf 7449862223) (lf 7449862223)) (node (lf 2023603) (lf 91268860657676) (lf 2023603) (lf 2023603))) (node (node (lf 10182728842672787832836) (lf 125353386082368) (lf 108864402407486) (lf 10182728842672787832836)) (node (lf 1499315) (lf 123151745286184) (lf 1499315) (lf 1499315)) (node (lf 16644833480) (lf 1080989262411497558) (lf 16644833480) (lf 16644833480)) (node (lf 3162383) (lf 7305658332095684329492) (lf 3162383) (lf 3162383))) (node (node (lf 121506840682645) (lf 100059182333976) (lf 121506840682645) (lf 121506840682645)) (node (lf 4094124077) (lf 1080958476085624876) (lf 4094124077) (lf 4094124077)) (node (lf 15772475619) (lf 13288562758) (lf 15772475619) (lf 15772475619)) (node (lf 3473723) (lf 7453340372176197894166) (lf 3473723) (lf 3473723)))) (node (node (node (lf 10000375941) (lf 3424627) (lf 7674737335355692335136) (lf 10000375941)) (node (lf 56628003282983) (lf 1117019159478976536) (lf 56628003282983) (lf 56628003282983)) (node (lf 44535120453701) (lf 8855491097756464660534) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129856897103) (lf 6124985642184786214924) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1302663) (lf 9060401192) (lf 909828291207708714) (lf 1302663)) (node (lf 130303739076749) (lf 8855419025868775440412) (lf 130303739076749) (lf 130303739076749)) (node (lf 62127843434569) (lf 1035951066443415616) (lf 62127843434569) (lf 62127843434569)) (node (lf 2023607) (lf 7453340366678639755276) (lf 2023607) (lf 2023607))) (node (node (lf 819742003734659206) (lf 1026930675532202056) (lf 122059079008326) (lf 819742003734659206)) (node (lf 11946721428) (lf 128649974693928) (lf 11946721428) (lf 11946721428)) (node (lf 999920078253801626) (lf 9150621008329054142554) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3490073) (lf 108861583835156) (lf 3490073) (lf 3490073))) (node (node (lf 4228112407) (lf 981879282806915096) (lf 4228112407) (lf 4228112407)) (node (lf 12819325087) (lf 8265123224305089069100) (lf 12819325087) (lf 12819325087)) (node (lf 125909249589412) (lf 6493920521460625080328) (lf 125909249589412) (lf 125909249589412)) (node (lf 3162439) (lf 122055857782806) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1122313) (lf 3416479) (lf 7453277329477995986980) (lf 1122313)) (node (lf 26940786647049) (lf 6862963500321660567580) (lf 26940786647049) (lf 26940786647049)) (node (lf 936859236700815496) (lf 8633977048683239768122) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040911055) (lf 7305586270103599759372) (lf 16040911055) (lf 16040911055))) (node (node (lf 5436088337) (lf 1008900883591462956) (lf 12349472816) (lf 5436088337)) (node (lf 11879702699) (lf 94562295316520) (lf 11879702699) (lf 11879702699)) (node (lf 1008921229322158224) (lf 1035937872303800392) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1941725) (lf 5682272796012252938260) (lf 1941725) (lf 1941725))) (node (node (lf 85232590957989897410068490) (lf 1117012563684425818) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 135802102669463) (lf 1117018059967332392) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101321423) (lf 9150666049822886068324) (lf 15101321423) (lf 15101321423)) (node (lf 3178789) (lf 7231844335302459260950) (lf 3178789) (lf 3178789))) (node (node (lf 35736342732825) (lf 102258876825624) (lf 35736342732825) (lf 35736342732825)) (node (lf 97322144410151951708749891) (lf 9150638997438796218412) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 135805189808295) (lf 6125039683181291503624) (lf 135805189808295) (lf 135805189808295)) (node (lf 3408215) (lf 7453250302382673575962) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1335429) (lf 3375461) (lf 7305658338692754096160) (lf 1335429)) (node (lf 3422871587) (lf 981894675969933336) (lf 3422871587) (lf 3422871587)) (node (lf 125907571876035) (lf 8265042165009354391606) (lf 125907571876035) (lf 125907571876035)) (node (lf 129207851638955) (lf 6494019600652427411464) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1269899) (lf 102263641554968) (lf 93469628776486) (lf 1269899)) (node (lf 6862972516324592599178) (lf 8043618171436002656284) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1495254454881517580) (lf 8634103149472806371386) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 974947) (lf 7305631306099873546252) (lf 974947) (lf 974947))) (node (node (lf 12013707411) (lf 1008908580441292858) (lf 936857586492899398) (lf 12013707411)) (node (lf 132503030849709) (lf 900822184887795752) (lf 132503030849709) (lf 132503030849709)) (node (lf 22817570836) (lf 9150639012831959007304) (lf 22817570836) (lf 22817570836)) (node (lf 3383707) (lf 6493974571253223391252) (lf 3383707) (lf 3383707))) (node (node (lf 18143888187405) (lf 819740897712504856) (lf 18143888187405) (lf 18143888187405)) (node (lf 94905178124558541550665754) (lf 8264979109117012951084) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101206689) (lf 909815093914058784) (lf 15101206689) (lf 15101206689)) (node (lf 3522861) (lf 93468555034646) (lf 3522861) (lf 3522861)))) (node (node (node (lf 2483101701) (lf 3285391) (lf 936849888300892192) (lf 2483101701)) (node (lf 10773096719422698307588) (lf 1117012562409111576) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 56630687883331) (lf 9150566945342316298294) (lf 56630687883331) (lf 56630687883331)) (node (lf 892973) (lf 7674728314962298044424) (lf 892973) (lf 892973))) (node (node (lf 385041) (lf 136348770959384) (lf 7674755353052736733222) (lf 385041)) (node (lf 59926672416781) (lf 8265042150715703230492) (lf 59926672416781) (lf 59926672416781)) (node (lf 16040730831) (lf 123151745466432) (lf 16040730831) (lf 16040730831)) (node (lf 135255098540210) (lf 7453250294686092181516) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1237015) (lf 128651921014848) (lf 114361960628286) (lf 1237015)) (node (lf 12550856883) (lf 131948912050216) (lf 12550856883) (lf 12550856883)) (node (lf 12765696389844703002650) (lf 1080992560946430038) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3293455) (lf 6494019607249497178132) (lf 3293455) (lf 3293455))) (node (node (lf 990879889489084564) (lf 5771690008) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 4094009373) (lf 8412616112101741101100) (lf 4094009373) (lf 4094009373)) (node (lf 15772442787) (lf 5682227753418909384712) (lf 15772442787) (lf 15772442787)) (node (lf 3244351) (lf 7674728322658879438870) (lf 3244351) (lf 3244351)))) (node (node (node (lf 13221666949) (lf 3252619) (lf 111061412429856) (lf 13221666949)) (node (lf 88859811084653856798556166) (lf 774704900767809564) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1477224663142154308) (lf 102260353269818) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 13503516619794991923246) (lf 7305577262904345001996) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1695903) (lf 125353386082344) (lf 107763548586026) (lf 1695903)) (node (lf 1062944631225090188) (lf 8634085118581622439964) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7584096337) (lf 1035953265466703936) (lf 7584096337) (lf 7584096337)) (node (lf 25233924214) (lf 7453367388276404027404) (lf 25233924214) (lf 25233924214))) (node (node (lf 18143619751945) (lf 119855827861590) (lf 18143619751945) (lf 18143619751945)) (node (lf 11437260579116744491030) (lf 1026940568519524392) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14832853149) (lf 8486529217773582450784) (lf 14832853149) (lf 14832853149)) (node (lf 3244315) (lf 8781559987581718446100) (lf 3244315) (lf 3244315))) (node (node (lf 10805829783) (lf 1080958476085461016) (lf 10805829783) (lf 10805829783)) (node (lf 35738356260913) (lf 9150566939844758159404) (lf 35738356260913) (lf 35738356260913)) (node (lf 61029808365607) (lf 5903633718300100444168) (lf 61029808365607) (lf 61029808365607)) (node (lf 3457353) (lf 6493974574551758274586) (lf 3457353) (lf 3457353)))) (node (node (node (lf 40134926082057) (lf 3539325) (lf 7231979450987862016036) (lf 40134926082057)) (node (lf 1400875) (lf 8264916049926136627228) (lf 1400875) (lf 1400875)) (node (lf 7181393995) (lf 1008908577555529786) (lf 7181393995) (lf 7181393995)) (node (lf 62129856716849) (lf 6051225687487578062860) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 11879456909) (lf 1116987274648551468) (lf 107763951239216) (lf 11879456909)) (node (lf 11745452199) (lf 1008900880973791272) (lf 11745452199) (lf 11745452199)) (node (lf 1080987069898621072) (lf 8412697192288196706376) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 16577716415) (lf 7305586274501646270484) (lf 16577716415) (lf 16577716415))) (node (node (lf 102814874558611) (lf 1080987064931844192) (lf 102814874558611) (lf 102814874558611)) (node (lf 135802505322647) (lf 1117021358502264872) (lf 135802505322647) (lf 135802505322647)) (node (lf 1008928926708908190) (lf 720650715424620552) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3211559) (lf 6125057705276382412822) (lf 3211559) (lf 3211559))) (node (node (lf 53330676293657) (lf 1008908577555300376) (lf 53330676293657) (lf 53330676293657)) (node (lf 15235326147) (lf 8264979114614571089974) (lf 15235326147) (lf 15235326147)) (node (lf 1108012517094375590) (lf 7453205256490795139080) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3391835) (lf 909828290133966874) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1335431) (lf 3506533) (lf 91270202834976) (lf 1335431)) (node (lf 12013838499) (lf 1053952271081603096) (lf 12013838499) (lf 12013838499)) (node (lf 1026930679425286276) (lf 8855337975369133785142) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1062978719843958954) (lf 7231916385199915925512) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 3020136461) (lf 9060401176) (lf 96768163708966) (lf 3020136461)) (node (lf 8633913991695749628042) (lf 8855274910680699322396) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5436465223) (lf 8855491099955487916090) (lf 5436465223) (lf 5436465223)) (node (lf 1007699) (lf 87970325725196) (lf 1007699) (lf 1007699))) (node (node (lf 14161207443) (lf 1116994971498381370) (lf 13557497930) (lf 14161207443)) (node (lf 1080961229026328720) (lf 1026922976333217832) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 12618104422856248672278) (lf 1035947767908483158) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3260681) (lf 7305631310497920057364) (lf 3260681) (lf 3260681))) (node (node (lf 10478020867438799912972) (lf 85767678558232) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 105015911211163) (lf 9150422824656682041388) (lf 105015911211163) (lf 105015911211163)) (node (lf 7181475939) (lf 11141079078) (lf 7181475939) (lf 7181475939)) (node (lf 3195187) (lf 7674638250666331865110) (lf 3195187) (lf 3195187)))) (node (node (node (lf 4630618117) (lf 3408241) (lf 7674701306558673305632) (lf 4630618117)) (node (lf 15369281699) (lf 1080987063388209176) (lf 15369281699) (lf 15369281699)) (node (lf 127007083520195) (lf 8855446061760190873654) (lf 127007083520195) (lf 127007083520195)) (node (lf 16175177957) (lf 7674755336560062316552) (lf 16175177957) (lf 16175177957))) (node (node (lf 1187979) (lf 900805696441352220) (lf 8191291208715307974694) (lf 1187979)) (node (lf 90673421238059478307602444) (lf 8855337961075482624028) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14966972615) (lf 131948912230464) (lf 14966972615) (lf 14966972615)) (node (lf 8121147447) (lf 7231916387398939181068) (lf 8121147447) (lf 8121147447))) (node (node (lf 47832447049751) (lf 136348770959424) (lf 8191291225207982391364) (lf 47832447049751)) (node (lf 12550824083) (lf 1026930672914726952) (lf 12550824083) (lf 12550824083)) (node (lf 122610379350219) (lf 8486511200076538052698) (lf 122610379350219) (lf 122610379350219)) (node (lf 3227925) (lf 909828289731313684) (lf 3227925) (lf 3227925))) (node (node (lf 1302559) (lf 128649974317080) (lf 1302559) (lf 1302559)) (node (lf 35738356211743) (lf 9150485875051465343020) (lf 35738356211743) (lf 35738356211743)) (node (lf 1603340847750594596) (lf 6272523563778688778248) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3375425) (lf 7674737329858134196246) (lf 3375425) (lf 3375425)))) (node (node (node (lf 73735) (lf 3449251) (lf 122056528871456) (lf 73735)) (node (lf 819750800901554310) (lf 900805692213231644) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 110514274869385) (lf 1053944574500143162) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507192090799) (lf 5682272791614206427148) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1140957193) (lf 131950724382760) (lf 8191264189316566958122) (lf 1140957193)) (node (lf 4228259887) (lf 8855464061865049227292) (lf 4228259887) (lf 4228259887)) (node (lf 123709085573321) (lf 1080990361923141696) (lf 123709085573321) (lf 123709085573321)) (node (lf 16712122552) (lf 7674737324360576057356) (lf 16712122552) (lf 16712122552))) (node (node (lf 1269787) (lf 131950455947350) (lf 1269787) (lf 1269787)) (node (lf 11437512784544503480342) (lf 1026943867054456872) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 53332690034775) (lf 8855473106447699329120) (lf 53332690034775) (lf 53332690034775)) (node (lf 3391773) (lf 828747003898052630) (lf 3391773) (lf 3391773))) (node (node (lf 12819095707) (lf 100061329932312) (lf 12819095707) (lf 12819095707)) (node (lf 11806208975238779502624) (lf 8855446056262632734764) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 13208400242012121219142) (lf 7305586267904576503816) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3342673) (lf 7453205266386399789082) (lf 3342673) (lf 3342673)))) (node (node (node (lf 79791760605869319544422404) (lf 9060401163) (lf 7453367401470543560740) (lf 79791760605869319544422404)) (node (lf 58827831894059) (lf 8855211860285916020764) (lf 58827831894059) (lf 58827831894059)) (node (lf 1053962173398212746) (lf 1116994970223034426) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 13577312605488510795824) (lf 7010456379322219577356) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14026940553) (lf 981884783385329718) (lf 7674755358550294872112) (lf 14026940553)) (node (lf 16040452263) (lf 1116987273641295912) (lf 16040452263) (lf 16040452263)) (node (lf 680003) (lf 9150566955237920948296) (lf 680003) (lf 680003)) (node (lf 16510599358) (lf 6051225691885624573972) (lf 16510599358) (lf 16510599358))) (node (node (lf 6862900449933387776138) (lf 1053967664244621323) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 9076626847213796245654) (lf 7379517379178834346028) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 193520556818464) (lf 999873892322099208) (lf 193520556818464) (lf 193520556818464)) (node (lf 3408169) (lf 7305649325995941199894) (lf 3408169) (lf 3408169))) (node (node (lf 87046201075363972919787536) (lf 1080966172666970136) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 14161633475) (lf 8855274924974350483510) (lf 14161633475) (lf 14161633475)) (node (lf 61030076604459) (lf 6493992579054663139336) (lf 61030076604459) (lf 61030076604459)) (node (lf 3162463) (lf 7674737332057157451802) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 1597579) (lf 3457383) (lf 7305703374689027883040) (lf 1597579)) (node (lf 15235080355) (lf 123151745466392) (lf 15235080355) (lf 15235080355)) (node (lf 1630279) (lf 1026920777310191670) (lf 1630279) (lf 1630279)) (node (lf 7315742821) (lf 855785093397463048) (lf 7315742821) (lf 7315742821))) (node (node (lf 95118293049477) (lf 125353386082328) (lf 104464745218086) (lf 95118293049477)) (node (lf 26941055131661) (lf 1008892084880932892) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989323) (lf 981894675969933376) (lf 6375989323) (lf 6375989323)) (node (lf 679987) (lf 6494001588452941152268) (lf 679987) (lf 679987))) (node (node (lf 1220629) (lf 119855827861568) (lf 7453367415764194721854) (lf 1220629)) (node (lf 1466419) (lf 1116994970222805032) (lf 1466419) (lf 1466419)) (node (lf 1835208) (lf 1026943867054456918) (lf 1835208) (lf 1835208)) (node (lf 3195149) (lf 6272631656766815633428) (lf 3195149) (lf 3195149))) (node (node (lf 86322065875085) (lf 1053928081825431576) (lf 86322065875085) (lf 86322065875085)) (node (lf 104466155389082) (lf 1008900880973955116) (lf 104466155389082) (lf 104466155389082)) (node (lf 15504023779) (lf 11812167728) (lf 15504023779) (lf 15504023779)) (node (lf 3522871) (lf 891813891356016662) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9463472261) (lf 3506545) (lf 7674728328156437577760) (lf 9463472261)) (node (lf 1026915284114751620) (lf 1080989262411497496) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1035937878814244998) (lf 8855464076158700388406) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1957999) (lf 114358336749576) (lf 1957999) (lf 1957999))) (node (node (lf 1695889) (lf 100064618266664) (lf 7010555475006696325162) (lf 1695889)) (node (lf 130303739125925) (lf 1026906483659030556) (lf 130303739125925) (lf 130303739125925)) (node (lf 5436465225) (lf 1053962166686400576) (lf 5436465225) (lf 5436465225)) (node (lf 2040055) (lf 909828289194442764) (lf 2040055) (lf 2040055))) (node (node (lf 819742003734659206) (lf 981894679258415176) (lf 7674755370644922777670) (lf 819742003734659206)) (node (lf 12416491669) (lf 1117002666804314152) (lf 12416491669) (lf 12416491669)) (node (lf 122610245066907) (lf 8486529214475047567450) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277079) (lf 7674728321559367811092) (lf 3277079) (lf 3277079))) (node (node (lf 6375612447) (lf 837764092583575576) (lf 6375612447) (lf 6375612447)) (node (lf 11732417495893667069982) (lf 1035922479141011500) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 125909316706469) (lf 7674476113383164837896) (lf 125909316706469) (lf 125909316706469)) (node (lf 3506497) (lf 8191264178321450680342) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1122439) (lf 3187075) (lf 828755800930730020) (lf 1122439)) (node (lf 8486322024707295297670) (lf 1053928081825529884) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14027399365) (lf 8043681238323460374586) (lf 14027399365) (lf 14027399365)) (node (lf 16175194287) (lf 6272568601973985820684) (lf 16175194287) (lf 16175194287))) (node (node (lf 2214731785) (lf 900814492534374444) (lf 855785096081817648) (lf 2214731785)) (node (lf 7449468971) (lf 9150638988642703196188) (lf 7449468971) (lf 7449468971)) (node (lf 123709085524113) (lf 1117024657037197376) (lf 123709085524113) (lf 123709085524113)) (node (lf 1007725) (lf 111060070252556) (lf 1007725) (lf 1007725))) (node (node (lf 50031738707987) (lf 1008926172358901850) (lf 50031738707987) (lf 50031738707987)) (node (lf 105015777091751) (lf 1117015860944044072) (lf 105015777091751) (lf 105015777091751)) (node (lf 12913153249393756454942) (lf 9150666047623862812768) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3178785) (lf 6125039690877872898070) (lf 3178785) (lf 3178785))) (node (node (lf 14966841503) (lf 1035927976698888216) (lf 14966841503) (lf 14966841503)) (node (lf 1441187618913386528) (lf 9150611975841031946284) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 127008828350631) (lf 5903651732698609958920) (lf 127008828350631) (lf 127008828350631)) (node (lf 3473749) (lf 7305658335394219212826) (lf 3473749) (lf 3473749)))) (node (node (node (lf 900799099506311300) (lf 85771235328024) (lf 7674737337554715590692) (lf 900799099506311300)) (node (lf 90068884532267570048622602) (lf 7379517370382741323804) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7315529803) (lf 8855419042361449857082) (lf 7315529803) (lf 7315529803)) (node (lf 132507191877809) (lf 7674539165976971395084) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7674638256168252833928) (lf 1053942377691824182) (lf 130853695766576) (lf 7674638256168252833928)) (node (lf 35737416605737) (lf 100061329932328) (lf 35737416605737) (lf 35737416605737)) (node (lf 14698569923) (lf 8486529204579442917448) (lf 14698569923) (lf 14698569923)) (node (lf 3195139) (lf 7010456383720266088468) (lf 3195139) (lf 3195139))) (node (node (lf 8043618172539877081226) (lf 1117018061242564708) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16644513974) (lf 8412535047308448284716) (lf 16644513974) (lf 16644513974)) (node (lf 15101321437) (lf 720658412006014998) (lf 15101321437) (lf 15101321437)) (node (lf 3195179) (lf 6272640665065582018582) (lf 3195179) (lf 3195179))) (node (node (lf 1008894837821505680) (lf 119852807749656) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 565315) (lf 1008906378532094006) (lf 565315) (lf 565315)) (node (lf 109412288167125515646877738) (lf 6494001586253917896712) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3342687) (lf 8781559990880253329434) (lf 3342687) (lf 3342687)))))))
set_option maxRecDepth 524288 in
private def p39190 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d2978c2db242111de0498476a5df0c440695243816a490c09d52ed81de4baa23dc09308f54bae03182e901a549d60e1808724e94ba61a6921ea4eb041c1a69274a5cf0a040028160a5cb02fc18d52e3a4ee1e02395c0b50e5649dc03a47318e6202d2970c057029a04ea96fc72701694b4e96980b4908b219c42286a0a5bb0fa420a52db80ae098c0178070a5b30e241dd52d7a4ee1e5296ad20f00f110ee1f4843aa49f053406f826505aa487a186c3d3061949062b984d4a43f015c38c87fd0eea09340028003243d1c6602b87190e82493a128d24104a14b4e39687b1905e1ec2968c29906254b3e08381c101120e241a68161256a49143a75229800e02d491486fea59b1ff43c252cb80c207740a052c982164a22963c7b3258b1ff43a952c38e5202d2915c389016a48ac0b052c185da1a0a39ac735024d4afe94f83dea57b03bc18952bb881e461295cd27903e548de1099236a56f015c06b809900e649dc39052b5820e04e213dc38904f54ace27d85570a5d48260319208a563022413d52af84d21de442c52ad87560bfc1ef47a390ce1e8a955d2450ec54aa64178782a54f0264952c7850ffa1c92951c0ef05820c4a950c08d01de0b04932529f90aa1eea94ec227068d4a6e17482568d9f1b3c94cc6e510a6219c4324779907a1de294bc0bb018e491a94ac4f524011c2e38587e0a4130ba4904529389de15da3f7c8670fdd4a4618383d88f6f49143c047a18f4221c43db485590ae2152947c72f01691f6e43387daa3631df48d88308a4c3083493092108e1f0f6438787a0a51b03b490647358e6a2184389528b895e034a92cc0eb24b14a2603081db06c204fa943c0f303f94a1613e9283816a48a43bf528190be1df293fc0eb00f549f610685d504a549ee4278770a4f31d8c93bc84f0e2949ae02d826524d549d602c80b5248604f2939c8710f4149c607d926f8b1e0812936c77f24920c2a935c02d00e11c7e430871ea2fb1a84372917d108549a6393877d016a057414052178d42485c407526781e2499602480a0a4c7022402d820d24a2498613e925f8ede4976430877ea48349043b8525b80b6494292cc08d007e028292bc72b01691f2642787c8a4ab1db492852538eea1ff43e55251841a093a927c071000204e2926c1990685492e04c83090e3e49264308792a48f010403d523fa47e02d2922c84f0e79490e39e9241909e1caa91fc72d235604e2906c08d034a483291ec85f0e7148ee02c802f01be053491cc071241f02d49078710a46f0bd4031835f04ad48d64178750a4670d7c1a05231838204e2917c85f0ed948b6430874c8f8f217c3e3522b8e9a48a64308728a44f1d7c0fa417b811e05ea912c0bb0625488e085813ea4431cfc4178772a43f04e4038873910be1c4290ec1f32437049c3b0921990c21cd290bc8711085484e04892128e0b1c143ba5215807e01ea412c8671049484e1788292a4230834126520f90be1c9a906c0470141482e03182f52413084c12b520780be0202902c06305ea084c12c483b8cea1c26384883aa4070114230479f81e601ea0bfc08f02fd1c3632c86f4843f1c343cf421d843a087c35752018a121b463f086d10e171c2c42d47b78f6e0f6a8ffc6b30d9947f60ad8194a3ab47543d0470790aa1c1c3dd83d8a3cb0c9c1a145798dca15e48f28864a3f7202438587bf07b547e610c80268e1f1c3c3db51f78aee47d6279880523e71f7428451f18492402a8f7c30717b947b610a8049047d47ae1ed835323d31edc3ccc8710f31479e3ed91e590ce200a8f1c69f06a5478627991c6a3bf04d41a94847908e1a828eec7590fbb215c3ee51db8d7e1bd23a3c70b0e8d47663fa880b0f51475e3ec87ed90e21fb28eac87110a1474e07c8312a3a315440d845158a2a473e3ec87e590e21f928e6c6af2397008401185b0a393088c1798290a38f1af48e2c1350a2d470e178828ea3830bbc14851bf8d9a15d4277c85510ae2012272c4e5017e13ba8dec4f30a0d46ee00680230829085e10b8215074146e61ce83a1236f024410a82f1052146d625b9196a367017c07a807aa31f0fc48c751b190be1e428d7c4b703ba15ba8d6c065087546ae417873ea3530ca41a051a7818a032c01351a58b76468e372881310ae21a210cc21704321aba8d0c065096210ea03ec05f01f6119403e519f81e646760e781fca33704442815199895a465e0e9856ea32b03cc8c9c05f00f51fde42f87f6840f042c0964201840e02ec100519181f20c6a8c7c093096211ca2c6c58d0dd146360e981ff0b021ba28c5c09307d6462a229c4ab00ca114c1f4843c88c3017c07b846100f9462e2548472a31312ac22d843aa30f1b941ec886510ce1ee28c2c23d046e009a8c1c6db08de18848c0c52d22ff1b943f6917d90e2218a8bdc60522f30bcc149517784360a3a8bac6db0c4211bc2fe51738d9e16dc8b8c8531023219c408516f8db618bc8b6c2b122d71b943c6883d10d545a636d846f0a65135e26b84df01a5459e35a86d0a2cb046c0bc51638d521a942f785e905ee095a8b0c6b70da1457e8af83a5075a2a5a8afcaa7075231628aec3ad075e2e9a8adcaa7075629da8acc62316d9455e31483030cf1455636e832107660e941c6515384360bbc12f51518db6155c27d852ca29f189c245514d849209a2227c429089d) (ReplayFast.packedGroup 6 0x704212814d029640d479c80ed07f9109621281c101c20834043826505aa016c39e84428e73041c0e080e1010e1c4438a885f109e1ce43a5877d0ec64b840b0827d03ea0e0c150917f22a11cf608380e1041a021c13282d500b600b4935871110be1bf43b69269000e093c24983e1085a448c032843a884b0704070820d010e099416a805b241a40d40a684250306110e79c844324c609f42e687810efe213c43087150e521e4c0388079016a0c2c01884272635110e14d92748877016c21d84430e22173442f9254887701c403c8031088a10ec88f4425829a041c0e0808700b6058c3a7874d109e218438a873d0ee21ca43b0807100f24b8412780b503ea00c421285cd098a4c5a906c1c1041a021c16a805b01da49940a58f3907fb069490683fd053244ac13e877f10c21ca498390f12251499608381c101c2083404382d524ca09f43c0884f0e2a49ac96d8f3924eb0cfc838526581da0384043808d05320a6c94690711e72012493580a10e22060442f874b02c51d4604392c48e33094493a9095211a381c7f08f8505ae02241c481c3020e059c989871902c21d4480883d303063ca4932932f8efe2184979c7ad0779499604482d70502082c930c33f20b51d460c0808905ae03b439f87510f5f0ff485847518efe218439492608e7f0224046828104fe082c14c926520b510863c0877f109e218439e8729084204ea38cc107038603841c4808905ae1d3c3a68751109e218441787370ec21e0c140827f0006082c14c905b0e3240440a683d303e6060c19f8f288e33012404680ed251a028479481810296049a0b3c1070386038402b838901120b5c997816702c2060499890b10e32053480880ed07f91c660e180e100ae0e2404482d7256a1ce439f873d10be20bc42787110e321e0c3d7827f05fe4b6238cc05701121c643fe878525e60a02998d331027a1d0498fd31f07814cc62ad92d3a5a60f02997c05701121d3c3a8884f105e1cf43c192b504fe05340a5829920224a34794527584a249d41a68fc0a65b0f4c1de5327810e06040d28161020a3bc293ac2e100b649d46f18feb1fce3d740708265011208340e3924f2422487c7eb87710296213c7828781251a0a6413e527585c2021c0e1927503860b8404690c31f1a384c927826501c2406c90f80ed02963cc40d2804701454c861008c2d8b161ba21fec1d30b0a07fa128c3fd04a230b484a908d1c0e3f8475182d701120e2407081c300560a7c13f877f0f0a21843fe87290e4a02640c081852022498412990b0a4c3015c16b9307215e43c62c78200985b0d349908f5c84a30ff493083fd185a021c0e18251212a423475182d707120a7c3b3827e84a7161410042518386021c02d82e104a238648618f951d720e24106810701ae00ac14087810efe213c43087010ee21ca40038253016a0f8421685cd092643c4992c0650885094617081c3010e094493ac389041a1ece14087678efe21843d683c084a30b840e180870a523e347098eaf249e0994070901b04a2070c17080e104ca487c0a58f31218e493c80d802b00b6021c86b87b30b1e43549838727067e217c830876704120aac11747b3a1ae1ecc170805b0386021c1008181264a49d424985590946126461a90d121aa4ca407d845909d94c962ad8557016a30d4393932910be30dc38e8303013109460e9858504a215ba3d9c10705c2016c0e18087077e1ebc3d9884f0ffa1cf4397813d0843156c05a43fda13a43ac7f890cb1c523e9c763805b05aa021c106826501c20704083802b053e09f493187810efe173442788610e021c543948793000e01d405a830b07fa108498dc4c7262f447c8918453225130b69938c2d24c33f846f18feb1cfa3f9c02d82e104ca021414f9260985b4c9c04381c3264a070c04382e1185a430c7ca8389041a041c962c16724bf4aa4140425180b6124c25b84bb04a243442ea90da985b0b840e18087185a4b1498b82652636497c083924f20361614100818102c61d34991c8610f5a0efa98bce1307120e7c5f552c585c2016c0e1808707a64c5c92f8107258a384c757901b01c200ac0e98585040208140c080fb02c643543a7874d109e218438a872900ea12fc05a52c585c2016c0e1808707124b1292fc2e100b6021c7c68e690712484414f925f04fd4c5e17081c3010e099417f8e131bb20e240839322985b4c5c6158bfd265230b41818b7b265718d416653298ca61be2993d3271fc20d347ae5327810e070c9909325a12a42347c28ea305ae0e24083829f2647059c13f92a9a5521d42990c1c3010e016c170834d1f2a37647c68e6904ca03841c4820d00560a7c14087810efe1e1442788610ffa1c5439487930e4a01c403a80b506160c2404c81e7088a124c33684c71ed63ef407d84e8a63f1ff43d9531b85c2016c0e192d926364842962d21102ce4b143ba531d87824c6e3b8884f0f5d4c6687182651c454c5e2a593158d4a1bda989d099069a3e828d9c04323654c4642f874aa61f040c0a48138a61b11742f4530b839e034a984c213047d4a0e9418280a2f302448bc530781d2126405a5305807e4652396c72d01694c0e0219194a60306040b052cf80b64b3a97fc0fd0956034a97ec4fb23054bee07e92f9895a034a97bc13f001a1e7a97ac18103f94aae95581f6a5e7000c038425184a2)) (q (ReplayFast.packedGroup 6 0xb741dd47b380ae06e4070814f04ca00b40c192548f3f016c9784785820e0164918477f80c64a6a3bec6db25651db60e892868e9b02448e4474b81224702397c09123851ca62c291b48e3301948c44473812611ca054c08d0151029604680a484af018c12b4475812611d223cc09308f1097e031825e84b7018c12d425980c6096212ec06304b90a5e0488296851f0244147429181220a42149c091052513f60489176852b024414a4461812245ea21ec0650879051e03081468107017c04140a1811a0282053c08d014d0506030814080ff017c03f4441811e45920bcc08f02f105de047817682fb023c0be443f80ca10fa128c065088102d61f891a08103018c8a9407b84a201ec84e90eb1fe2432c02d82d5010e08349349035037203942308ec7053e061413e877f0f0a21843fe87290e4a02d404c8029005600dc0408e2888c343ac93490351fe2432c6d1879f1c5207dc3ca8f3888af46c413e4309853641c419f910083ef099407281b9041a021c16a805b020a053c0c1874d005a49ac1ea871110be1bf43a5876d0efa001c953816324a2484413e859b09fa0e2c35d82a122f9050e030872e80f7094403d81f702863fac70c909521863ae404381c305c20e2410680d705021e143fe875308c2438c3d99021030a4a9c9248f33054a0cfc833414385ae49a40a18fe11bc639f47f38fd704ca021414f820d04fa1c64184414385ae021c0e184570286384c757901b01c2099401583d3030a1d349258f310556418419f90c6a4ab4ae4038414385ae0184106925502854b9e01592e1867e3a6a22bc08705ae423470390111d460e24070818500560a7c22b472781c200b40828726a5b3372c0c48dbca58b073c911c061244507de12881f71fd64254861808703860e24170820d05021e143fe8753027e408495387951e654a9e04381050306058209fc061039e04fc0068101014507de03d825103ee3f9c8468e13038649a480d83d30e9a1e5479852678b5a009a3cac10b0f1b01840a14771867e41823a6c0e1029e060c95c926a8e7f0384393c73524d51c5641e878c83ef01ec12892a700c21cfc3a68de31fae07dc9628f0489930cfc7ed430d808e1e4a0fbc3d3037a0994070820d00b6022416b808d029e49ac388871510be213c393877d0ec61e5405a827d03ee07cc1868299053613240c08fdb24ce3fe23a6c0610ee21d34962c10b02851dc616b8089041a0e24140877f10c21ca43c0884f0ee21c5438081c300b6041486681831bde0384132802d016a49440038075092617341f08423088a10f4822474d85ae0224106838905021dfc43087ad03864cb478c473f81120b5c0308e071fc2404407081c307120f4c95a8f29021604fc05d92f310c21d343bf82810e7e001498052b5829e060c3b081f2a54f49a4128527f81c249aa934c1cf028b01840a240a381da023486681810145497e0768793811a028a03dc25100c201ec7f590952186021c0e1838905c2083414087850ffa1d4c3cf8eb908c21ecc8108185219a04143c98f328f6701840e7813e88c3021c080810b02c20624799407b84a20b5c3d9807b1fce021c230901b01ca0f4c3cf8eaf030a497c932c0290086418413082ab2495497e03087408f274a5c09f47418e823aba03dc4610f3e3ff410682d700f63afc81680db053e0614924407b85ae083492a80610f26098409f80bb252e01ec8bf8043219a041479152558202042c866917fa2fe06140c18e50a2ff3a440c48f188f270b5c044820d07120a043bf88610f5a070c3c9829f265a3a423c9c2d701120e24140877f10c21e4c3c0884f0ed60c2474880db22fe4926044838905021e143fe8725219a000404c430985ae0c228bfce9103123c6419f917f20090c2607283d30611483613e87850ffa1c9497a8098a3330a7c14d8e9aa19b02240e1838924be05823d9c2d7211a3f8404481c30712118480880e50f3e3a8c14f818504fe1e143fe87250ea648323b0c0890eca1d8441788610f061d34973479f807e018493f4719a4921dfa230c061039e4bda22bd2a704fd094612887192259020688f805f0102118422b9129092e448a3a7d30320e11cbe01f879e8e331c647f5909521863e5404381c307120b84106834d0f651c6616b83fd0e321d3c7f38f8d1d5e021c0e18107069a1cbc3c8d06100861dd602f874180f6020407b846321aa1224866472f81b6016c02f820904c20aac01a824d0eea1db43fe885f0e5e1c0c3a08791016a001c09e830b07c210ac26190d1231243523a7c2d7011208343a78f5d1cd2070c1c480db053e0a043c08785109e1ff43b587250ea646647b58185241b02640008160a3330a7c10693031ef209848bfc035045d1d3e106808905ae071c1a6873d0e9e39f47eb829f07a609f4991877e8e9f0d340e3820d0112016c16b8389020e0a043c0877f0f0a213c43087fd0ee21eb43a9921125b2058413083d3200a3a448168189067e3c6239ec34d041a022402d82d70e7a39f414f827d0f02213c3b8921104c246540218fda8e7b0d340e3820d01120b5c1c487b28e330b5c02f908d1fc23e14751808903860e24083829f04fe1e143fe875302c206140c490111e5203cc92344438386016c1a692b4884b161c8cc43fd807e03ac8c9425184a21c6484e90eb1fe2432c7148fa700b60b540439101041a) (q (ReplayFast.packedGroup 6 0x4b3439291930052010404c8e51242a3a6a39ac73524a14a6e24b9044a29f453c3c0473580f61cd407483fd1c6e03b4943c1d124dd21b617c86f28e6b03b403d90b307fa0c246e592151bf201243d6804901da074410682d304fa493c3c0927b040a09341a58e230e6a38dc436858c8e6b19bc71e82f90e6a0f3293ec64d1c7949b613e8457249e4b343928035200a495419f902ca4d7076c91152559d2245fc92a8f18846336f496c92551b9500d613e87810ed645dc01a818d0462189483052698f821b92932c4dd0d15498e0e890caa4bf07440fe525580660262929c1a503f949461fe8deea49f0b4c936827ca497124c32380d305f24142924c6251015485610682d30536485413e52478932126c71c86f11c79490670c86e8a42b08343c0876b242948ee08a8342a4431e7c9108784a4630be40695215807208ba3f5c7eb0f8948463998126a41f1fb429651c986c2470e0ed8144a38302643908737024d46d63f685590a591ce607880a484e3041c0a681b905a61c44988816302c209c439c51b1841600bc8d0c27d25c601c2262c4c503e946264db932b134945de01a820b22cb0264952827ca1d707f4865c2050aa206ca861c3610289418637287c107b50fbe1f783ed0d5d3fae0e287c29c330124436c2c701491cd619c83a082cf1cd403840a38f021dac117407b80f60d2c0b380a31fd51d06079873d8082464a1dfc18906f1028e05181670e7a0efc8658741218d1ece43188090ae91d06757901b07a63f9c0c2886d20c21d0470987b321d51d06757901b07a63f9c0c280db010e0b5402f92650e8121b616a826101b600d4155886c877f1cf40b382d5014601ec1a5820d21861e0c3d88e19077e3fc270cc16700f60d2c10682d50146430c3c0927b049a09843c187b10e7a38648169165220138668bb912d01b60a7c70c886f07a645fc8bdc33f200945de7488ec722cb0f4c70c50c384fa430c14f8e7c8e7b1cf486c515da41e49fa8adc7d310c5454e2028506a1d70cfc798473d82ce0b54051807b0696083439e90eb1cfa0a7c13e878124f6093413082651fb64c0c6f150eb841a0b5486187810f0649ec3d8824d04c20994875874f1c5143ae1328261041a386417f830521d636f46fc931910de0cfc96c50eba33e46540c0804310de3a6a39ec167041a0b54051807b069643ac7f88e7d1eba0a7c39e827d1bc61e04132914fa4f61e7a875c20d05aa430c3c187b1225a0b541c481c30781430e140827d07120a7c76340a382ce01ec051834b1fd743ac7f581c32186368e1c482dd041a0eea051c0a321b121c622285248f5b0a640524309808e069492f40a382ce0b541fe807b0696083405187ad1c52368c7f8903504ca07dc3cf8f390ede4974184827c8f5b083416a834b10e209946f78de307a60e2470c828124ba1eb2438c20d05aa0d2c3cf876f0ee649743d8828107120efe7eb83d3037a0efa051c20d05aa0d2c07680a31c5209943cf876f24ba09f414c829b0ece41c2051c20d05aa0d2c438826104ca37e46f1804924be069405181051b9521c6076820d05aa1e7c3b7925d050209f41c4829905363f6c3b3c04901490eee3b3828086f30414434437186e21a9c1bc427fa4a610d20b3c07b06963f8484e908d212a0e2416e81c302ce3a8c14f876704fd059e7f0909d0386423416e8389212a01ec1a583fd1c0e03840b3901107a60eec43887ad1e524974140820b20b60cfc84c41679fc2059c7c281cf22a6453c0d28f28a29f3f840b38f85039e453c8a9c0ed03f9453e7f0810503860b741c4818102c24c7c3a950cd83964cc2438c1b9256910860e4842088af0b4c22b486f85ba4922436c085249521ae0dd923a90d30b74866427b811209ea433c4992481219602e927c90c3021495b485f83764c3a42bc0f52429213e03292fe909b06ec927484785b6498a03ac05700e901c602b807080ef015c03b407380ae01ca03cc05700f117f636c85fc8bff1b642ff45fb8db217ea2fcc6d90bf114c636d85308a5b1b6c2964161810e0582126c05b049909f6044827c82c7021c0b1443580ba10d204cc085013110ce02e843282cb021c0b2424f80b6093a09ec059027904ee02c813a8273016409c483d899e453a140c08905010e3636e838c8a671b6c299452f8db614ba1c8c6dd07210e3e36e838e84ff022413f4833a2ba456a418c061248d20be42b88468fd3215c3f4479d90ae1e723a2c8570e89204e42b88129017219c42643e790ce0f9a3c5c8670f151d5e43387568e03213c380476b909e1daa39bc84f0e6d1f0e42f92de8dfb217c37e47c18f861f023d5c7c30f551e3e3e1878e8ef71f0c3bd475d8f861d723a4c7c30e91202640588088feb202c3fa47eb90161faa3f0c80b0fc11f4e40587d28eb7202c3ad4829907a20a240fc83d103d1f4641e87d08f9f20f43e74815907a2052381c8710e05208e4388822903721c440d47b58f6a20ca3ffc7b50ffd1f5e3da87d68ffb1ff441847fb905e1fea3b2c82f0ec90c9643083248dff218437f476990c21da2372c86f0dc9218e43686e4909b2194372484b90c61b92424c86b0dc9210e43486e48d43213435047c590961a823cbc8490d411c0e42186a087cf1f141f343258f2e0c92003c703000d1c0638080068dff1bfc00346fd8dfa001a833c0df00ae495270cc3890386) (ReplayFast.packedGroup 6 0x9f4927878124ba49dc96184c700e9489e106805b067e1cd40dc80e521061eb490dc2d3011209f4927878124ba49dc96184c700f146868d0814f029a472477851a18372039410682d30112023444191a1242b1eb413e51a180b61e0492e9277258649fc12940a38e6a028c0c18f229b5736ac0fb8f4ca33342cc1fe807b006a378c7eb81d103fa0c240c08f05218600b47ae814b02061cfa8bdd23d0e6538663e1922688a7126422981df21ad114e249849b01a60be486d418d8f561a8201ec159216601ec0c6803d01d603c471b80e50372083402d82d30112491c8bd403d80f642cc0ac818d1c3203940dc820d00b60b4c044917b233238dc9648dd9020e4acc249820d00b60b4c044829b108e09f492785cd0f02191c71e86f11c72128c719845308b238b421e803d07c21c028ccc08d041a016c16980891e9e45ee94792cd04fa0a6c9594f4f8926126424b849b1c7238cc71e81df00ca48c270cc0472325363e90d81f490db06e43c1925d246a1d94961816303ea124c29485590ae238e40ef856e8ecf497492392c284a7124c7a4849909363d2c7a781df246106360dc820d05a6063405d80eb1b96060c082923b0702094c22bc14921863762129c0bb017a0f341a5836124423762118c0bb017a0b4c916875e831b0834169818d04a608c21f3c86d0799094e10682d30f0249ec126834b07fa372c0a491c31bb1063610682d3031a08c613e829b05320ff43b38df8831b03940dc805b05a602243c1925d246a1d9496183fd1b96060c08281f502c648542ac8df91c7238643788615136d0566859820d05a601ec01a826102b206347489005205a0a7c06d827d259a1c9419f9254831b0994130820d031a1d046fc833f26310636169818d04fa4b34392823101b63b7a118c231232a4c0c3b6802907ce3a6a0c6c29f23324c0c6de415984ca4944132826103a203b41fe81fd1bf206a4920413d86520e8201ad0b3041a0b4c044807b076200d4070813d02b2363c748829f005609f422b924f259a1c9404c8627031a41820acc13d006a42cc03d8159017a03ec070820d05a645ec12991131d7e0a7c015827d249e1e0493b84cd00e9094e8d081d101c20834169808907624b24916871d0e22094c14f802b0132115c92780750c4e063426683db1b5249a2129c1d1041a016c0448edb1cd20704083825307020f341a5879f0e0a4a3c875c499093643ac76e425381120a043c1925d246a4b0c0b084990302094c76e51a1841a0b4c9538ebf053e4684940827ca54f074410682d3245a4684728814b218639a28d0c7110e3a038414f802b0132493c03a8189099a3d228bdc0e1041a0b4c8bd91a0a49701c40158ebea2f71cd40e880e105a648b4388807125ce45ea916c20d245e4a04906c24d05020d2c1c083cca2f7038493f8071005639420acc13d006a42cc03d917b02b1468675f829f005646828bdc1d101c20834169872722f63afc0e8820d00b6022496482051cd215c40e0858f0b0a3b6c76e8499251e1cb438287fb049a04d42b0517b841a074439387351d360cfc75f50eb8de23b820acc07b027a0562393c0e105a6022414f802b24190f9e0c0809882b30744875413d806a0384859807b07ce05649538f19205a04f4078872720951dce294922c8e4f4b247b581c122f6083402d82d3011209f4927925d0cde1c9c961413d87ce01ec859803502b24a9c78c92c91ed6070409e80cf03be1dcc826522d8302058a3b9c04701c20294106805b05a6022414c827d249e497433692c309461264822904b0ab71164274413da5923dac08381c1008e0384106805b05a60224925834b0f3e1dbc3b98705245a49748d5928f04fa04f42498299014206040b185290ab64134378856f20a2160c24d904aa4974b247b5808d01c20c340c0924b22f70a6c8bd52b7871645f2925c1070382083402d82d30112211c13e924f0f06497491a92c302c2492c1c080c907994a9e0a58f6b239240b20acc3e7006a0564953902ca5530f8c82252a78e6a45ea91dc16125520a020acc3e7006a1cd4802804901c242cc106805b05a6022403d8f19020a49fc01687110e264a0490c827d05020a64093818102b202843e180f123c7412c24d872789324144378904c87cf00d4859807b03a203b439383e724a63cdc0a58fa103a248ec1b5834287cf03b40e8820503fa15441f380ed24813d0e0e092c3093216147a543e783a203b40fe81a5041a0b4c1f38711245e4a04126827d06960a6c791814b028a3de21f3c1d101da07f40d282050b1e03841d88f43020a00b40a58075254e11341f3829b21863de21f3c20d00b60b4c044884704fa493c3c0927b0e0209342cd84230d7619bc2eb881d10420f9c10f91e2a54f48548414f4381c208347918f49053600bc423924f00ea17343378445089a112c7a78f3d1e8612e4936c3e9087948ee91d81468e6b0384169829b23611c9e07681d1040a07f42a88181034a4904051c0a305361c9c79140a381c2083416991b104fa3c8c3c0927724fd00d6859820d05a6022403d83b10e6a00d46c78e91053e036c9364035806a03a406d8dbd1db6480c767820d05a64c0c8cc8e9b04fa00f40514035841a0b4c04483b1254e36f46ba829f04fa115c92792cd0e4a08c401a92b59c464ace19f8df8a54f03cc10682d326061db48cc818104fa)))) (q (q (ReplayFast.packedGroup 6 0x35f6859820d1afa434286bc45b2166083486b8e291b7a21a496781051bb2372c0e79252a1af116c859820d260a43467638869259e041473488311ca1116e01a90b30302116c8688dbd1bde060c1868dcaa1a30b6c106877122ba3b1a22dc45b21660b6c106808900b643447148dbd0712070c04682810f02497492292c30886124c6ec80612615434685982db041a022402d805f260a3b1c1c481c305021e0492e92452586110c2498e69039e034c1cf8890a0cf070c0e08fa688b70604859803505da435c22d8e291b7a0e2486d82c5073e419a22dd16505da0b6c106808900b643448bb8ec71dc245fc1c480410502497496184a51daa116c03f50d185da0b6c106805b22ee434476d5177830243528b2c1c3037240d28aed17f071220c41408e690f02491422150db830249640508def008e060c6e550d7819a07f286ac03f0f2543460448ec71dc20e240e1849b2505423634086e8a037406c18950678c2a27d280dc2c50dd13f9e0ef83cc9f1b3e3438880710002000c4344f8d87120b7498892811b5600141404f3181de384e02487909b570e240e181609b330c4c18d8d938c720b3a6bec771006921ae16186170d560d0a423c2eb03be4bea3c8c2c101491dd6096810f06811dce1f184328ee3017c42b476787de106239fc02b030a419a39ac4b72649161e25b825088a7168430b4035806a445a212c1db0613042c0a042afa4f207d201ac03521f107de152917682b345ec09340e58056035c8b2407b8312041401580d702cd00d601a807b216605647fe842503ee3abc072814f029a3cc49648f8c81cb00ac0c28d9904ca06e4072906700e20f54388871326221c7c90c8099055e1b943d583091e624b247c68107109a45540b04309820a049a0fbc2d5041a07dc015830883ef09946be81f71ca24b24734814d0e6a4b82212c4251d5e384c22985871f1a4a2400687748b0f052479880410ee9114e2128eaf1c26114c130879088a71094757818503c63abc4c581ad23120aac3b84425884a114c2c38edf00663d349648fc08e4f4b24728458788a6039416a81490b0e36f46e5829f030a45dc959458780523b7c01b920708c644d2263c463240d114e16a820d08a5109610681b9010e039416a805b08a6131c2128edf053e0614019803704fa1e0c92e8765258607d42608f4d25923eb49018fbc898f016c16a820d08a600040dc808701ca3b7c14f818504fa1e043c1925d248a48d43b292c30276058c0fa842109f614b426084578fda20042ba445386123b7a212cdbd1bb200cc9648dca861303940c2829f22c9056685982d5006a01ec0ac8fe71cfa3f5c106829f01b6074413e878124ee0c246f18265005601d492784cd0e4e03ec7fc4309a6061db47ed818122ed05660ac90d8806b00d487c42a1895646b201ec3390d5d00d61fe807b006a42347f38e1305aa021c13280e1007a3cc49648f8d0382041c184901b0ee2053402d820925b600bc43587110e261bfc249923d245e0f8409d824f085e173499290d0807b3f9c082802d007a406c0c1814f0e7d00f601e90d501e23f9c08280e1010e0b5402d808d03a2028c7c681c1029649fc38893110f860a8486d84a721ae161c212877304050a8624982f901a6019437890d10946435a01ec0e11fce021c16a805b007a406c0dc814f24fe1c443e1849b0932436c37890d6807b03847f3808705aa016c04680ed007a028c7c681c102964572051c1d1218500f6229849700ca434201ac3fd00f642cc02d820d006a00f413082651bf2378c0ac833f014509c616386e8846303c40d587928147372c051814923923762051c2d31bc6372c0c1810501ca37e402480f1011221b490a403d806a03c485983fd00f60ec48cc9227006a03c48cc90b300f600f46d592c9014603a60a68fc08147011c0dc80f10f5a0394078820d00b60b4c044827d249e1e0492e866d24ee4b0c03c8493088a13a201ad0b3041a016c1fe807b01d202ec06a80ed006a09841328df91bc638dc6f780a3067e372a051c1b90306115c16980890ece09f417f81f30ebe491c3e1403581d203b485983fd00f600d40518d891bc6490410682d30762053c93f8711245e4a04126827d05020a741508321071e49cc42540a381d203b401a90b300f600f40dc80d5041a016c05192c9098e028c964804701aa211c118921b03020cfc39a8f791b2609c4038807900621114225907725ba41f290dc2992343011c0544da98f6a1932118c735067e420a051c0bb1b52028c0a7814d21863bc2051c1b901aa083402d82d30112028c90d8299234208c40fa84c109964b528d0c049030202a201ac0351fad211e0dc80e5041a016c169808904fa211c90d878124ba173493b92c300f2124c213844504a244fa6d4cda903ee3d22074d0b3041a016c169808907fa023403d91a104c209946fc8de31c6e01240ac81b901d23d3c94792cd2429494610c823ea34342cc1fe807b076246648d092279bc6489c920cf0525923d740a687350991489e10682d3029e00b493f87350e221c4c7ed922f25024864024824d24b609f414086bb05320a7419080a1071e06043d281270f3a040c1a951a1a33242cc03d803d2342003402380492512028c0a7814d1de146860dc80e5041a016c8d092c9244e131e0a68fbd098e48c619f8f78898f0b4c044829b005e) (ReplayFast.packedGroup 6 0x41f69168711249541de10682db00f209f414c828107020bac1b08313017648b41e68711069601c4910802b1cd13e367c6871105b60834940827d053203bc833c2eb06253e3617592db09811316798906a89834a8c842407b9ffa00dc859803500f603bc07c80fd225a459416d820d0112016c1c482810f021e0c92e807924ee48d43b292c304c6059c6d58001020a01cc2608f8d067e40b426291129f1b4014262908289833c642628f4882cf13048bf407b80f606dc0e181c522ca44ac2c2820480f744b401a90b3006e01ec131816705b60834044805b07120a043c0878324ba49dc91a87652586124c7c69067098236ac0008073088a421419f902d03ea132c2b884e72225130683b833f09823afa83bce9b030a4012833d17f1b56000408280731e3211140fa84cb0ae2139c7a44f8da1660b6c106838905021e0492284430f061ec401a803700f6098c0b387911c263b5686b92c49c27098c7bc833f1f411e46151876d839e432c8ce442d9c263afa215ce9b077e3c8a151ce69077e3bc20b3c42b05b608341c482810f021e0c922923508863f040b382a31b5604147a680470f224212213c1dd028d0a8e0c092a1200a060c1868f2282cf46740c08dab020a06947a6407b80f6070c896407ba16600dc16d820d00f601e41408389225901e616d808900b61e0492e927724f64b0c038807924b6124c018802b088a109c2e68ecf24da3b5203dc035216600dc03d8f8d22023e3416d876d085a40d409782fb02ce3ce44d5927505b608348d892db05461c4491792810f3e496c14086bb07160d4c21dd1e907b1059e082802d0306059a216c06105b60834044805b251a3ce4082802d00e21c4491787c30dfa496c24983e1085a10ec8914f8d85b60834044805b07123e3414081810f024974950927724f64b0c96d807100f2496c2498031088a109c2e6907724da41f2709c3bf1e6d01ee16d820d00f63e9c1c48f8d050206043c0927725b601c47bc802b232910ae709907080f70b6c833921f069a4404083842b20e2384c763807b067e3ce2215c2db243e0d34106808900b600bc96d8711247a48bc3e186fd0276496c24983e1085617349929122a32b4a84734476d85320b048d8907088b7011c0524037a16600d422d80371bc603d43b68f5d236a3fba45cc6630de51db607a82eb0eda03d402f82eb05b60834044805b06260c6c14c863904fa1e0492e92452586124c8ca91ab1ff6077c4188fd71e0a22e41a5885ea357129c24c8fff0cfe3fe245ccf051fae034c1e6808d074239f40d686ab031e185c45c519581ea017c17581d123551db60dd8fd70eda4654210809f062546ae069800b232920c607a873c806f0b6c1068037017603d407780f901fa36f46f78e37030a06e441891899bb2388c96483611b960e04082923a906306e417582db041a022402d810724760e041e6834b0f0a46ac923872c806f00dc418886d9bb247247114831820e0bac16d820d0112016c4188dbd21b637bc0c2886ca1b707447a7d2f50e7520c608382eb05b60834044805b106237bc7a7886d90da46ba7a7c8311bde02340e082db041a022402d90db03060a641628dcb04fa011c92e92c31e9e38dc435c2310dd120c60e082eb05b60834044805b0e7606043b081d1011a0bac24980d3028700243c9403785d6050c04a9189006e076c8da920d106206b443581b9205921ae16d81f700be0834044805b20d60c4c14c886b04fa22e492e80d309264b0a906c4c1236b4a240069192806f462416d820d00b6457401b47618ec24b0a8d7d2d104f946662d085c2898306148164037812a0bac044873d062645fc14c827d0f064974966876525861c9492a809903ea00cc01b84c11e7a480c7a45189812a108617593031b31050e16d820d028610843b88e91037220c48bf8e51020a48ec1c08ebf06c3076c1758361079945ee3188edd8ca61852210c2db041a016c8ae83fd1cd2041c175808906260a6413e8781248a1e141a5873d22fe48ec21083811fce3b72210c783246a041c2108162a2bb06e40e08f6a828745740a18ebf232a0034944517785b60834044805b24ae4a3c93d92cd241945763b681810e7635d69828e688e77074417582db041a0704083923b07020f341a587850e761d86189925d053209f222dd0b305b60834044805b006a116c07a80ef01f203f46f18e291bde36f48b28e37071206143b0828103ea497426092c288b7116c7fe474f80b6217c01c810302b1116e85982db041a022402d803508b61d3c8b2915d22ee35d47148def071221a443787610502042415382a903ea1e0c92e92352586212c8da8164a2ef0b6c0fb9177236641c28bbc2db03ee08341df92cf22ee20c48d98f22a2ef46cc7bc515d812a0b6c106818522fe37bc81a838905021e04922844310623daa3a7c2db041a38f43a78e290712070c1df92cf0502372c6ec8783258a1ec486bc34b0781434617683128e9f0b6c0fb874f041a0efc8d987411e4538f616d820d030206246be8e2907120a043c09245088646746ec4d7d9afa1d0479c4d7d85b608341c482810f024914221919f0e823bc222dd0b305b60834044805b006a116c86b91651afa38a46de8def07124b3c0468761050237640fa878324ba01842b892352586059424985290ab238e40ee91af01a638cc17684a51c79)) (q (ReplayFast.packedGroup 6 0x15440c086e906de416c161831286df0bac0fb82df216a19f48c8436b85823a8c07c909d24c2070c16e820b03ee02ac0c084990f5d0b0607c928d034a00e416282c1231a07f4100909d0b1a416c85881b7215e082c0e2c499015502c607c80571fc204140a590991f0a073c8ce82050302163c2c290af2162071424c80af21864272057c08905ba48aa03cc035106201e2055c08905ba0e249414079806a001c8d9905b041603d47f08f29020a01e48088149030642647c28869236a427203cc0352366416c7948fe1041603d49828ea3077e108484e4077816206a2003d0d9000e3ff201bc047016221aa003c037000e035c76f8037000e037c06a90b3006a01dc05580790072413a055c26306d64a34160908480f301dc01b800701c6037c85980af006a01e481a83890f6d01e6106928d034a0a64162827d0f02491493d879f06964b1403c858d040101e689484431f7901de01b8007216600d403c807704c602aa1b5cf31200902ae17584c080ef037c82780e3015a02bc06a80ab1e6e444c17581d1011a213c057922d0e2200b403b8445020a083405680d50846060439d923b1f420e0488683cd08920dbc1b587872209108e0e880d50b1e080a055c2eb03a248b4388808d014602ac0168077084620b40c084c4905b0bac0e8808d109e1114082820d0e7648ec7da838108920f347d6836306b21e1e025864b87de1052262c2eb03a2080c18d867f0d02136c30a88d301a5108e05181d11e9e3ef2055c1d11e9e3bc203cc037000e038c06f90b3041a02ac05680af00b600d403c90351e32412c1c48105005a0a0491d8781030249dc93d870125420f84802826300ee496c22284230b9a192c8224079800e42cc01b80af01aa00d403c8263098a04143c38f3120e11e1e106838905021e04922844310d20604950919d1ef113167988f2280f300dc00390b3006a035405780e300f213140e782050b1a0b14340831c827f08341c4813f05020d2c8a744c581aa02bc071807901561314082802d0f0e44b20d4c1a90dd11e1e106805b07120a043c09277248a49ec38080770886496c1f08445084617347da864b895610f2262cf39098a3bc203cc20d22523d241c48105050221a43c08181248a110c8ce8fbc800f3ff401b80d5216600d403c800720ee20c46de80d91bde388c96490db1bb102c616280a48073069492f400781aa00e400392d91b7a03646f7873b10d9001e00380b10c951d3e3a780d901ce3b6a3a7ce9101ba412a325cebf01b240b2058c00701aa074405890cb233d02c60e880d525ea1cec7d0400785d6083405880af01aa016c8da842106360c4c8bf84bf035a19b414c8639020a09f43c08787259a49143da874f000e03640738e691db61e1433f82490c963b82003c0ab1d220374019904b000e0ffc901903c8e9f3b7452f403981aa1dc46e5907d0b02388c06a80af015a02ac83e8def01ce38dc082820d24760e04175805b23924a8c6ec8df90e9e00e41a583cd019e077c71c882d248a1c0409d83e10a2638cc22c91ac905b02c405780d50f0220b413e8299063219b433f927ca0fb388c0e880a31e9e3762151c82f0fe214b203cc037006a0a8c03c907d106236f406c8deea0fb00d483bc7711c7536a61a5878c8f6f0e7c4d44079854600d48598037015e03543db80789afb1d047114079815e03544188e291b7a35f41c480dd039e38dc102839f0b1a01e44fa47b7812a06943db42a3a166083401b80af01aa00d46d48e3d05461dc47c6c4bf020a21a476380d9206912fe78c80d91ca110b6880820d08590a8e859820d006a00dc06a80af1b5238f41519305097e073c8654e3d9c520de46e542a3815e35f4982912d041a4b3c15144bf81aa020c10680af097e1edc0fe8201077e037406691291c27137418d4da99b5245fc3b885809b53060471e87b7841a46746be93051d8e1edc7344d7d841a38a46ec87b78712110c3db82808e4f453c14045819b96060c6f744c5869a488225fcd7d1b9502ce32e86f280f70c9c1a04037806e436203cc6350c620c7201bd0b3006a00dc03d8ffd05d60b6c1068079036e06e40e281c10e4e098c25f80b320d640b488a8ebf01f20c4c14c82c301ca1ba40c08581040502ce03c81b903821c9c13184bf038a02cc17582db041a13148ae8e91209a059c1b080e507020a643788281062a41443c3866d1b51131603c81b903821c9c13184bf036e0bac07c83130532430c10682db1cd2384c07281891de112fe25f84c48e4f3e343938079036e0bac16d907c9f1b1c9c03c84c5036e0bac16d92db245a1c42393c079038206e40db82eb05b648b438892db00e200ac01684bf0e4e39a225fc2eb25463de4051900480f30b6c106805b1f1a01e4131911707620bec83b80bb01fa420c86b90eb0056061425f80e500e60a9c15487110e2e4a043b2828103e61b748c3508385d602249479257259a4914140838106c20f341a587851f8112fe83b80fd01760bac86b90eb030a12fc8419123020a3ef491d838106c1448e083923b07020f34908834b247a217a841d083067e3d22875c0fd01f2478a86bd0eb1db541de175831305323b7c072818124be061482740799f1a435c03c473f8e2212643e14079841a0b6c03c827d20ee0a041d886dd07060bec75f902d0e7e0aa48c350d79f1a41dc17582db03a2) (q (ReplayFast.packedGroup 6 0x1f5413e82990edb1db46d4879e8edb01bc18b866d09a91d466d48da28bc3178424c84a3227d17868a484972281176e8b285d301d21c92215c5db0bc21aba084c30902110aa6313867483ef0e241dd4109a2ca0b6c106805b0112174c1c480ab02121e1c083814d069a1d44866904c8213083416d85d307120a043c1923522ca016c05584930aaa07dc392814d03ce0f447de8d85098a21a40b2849705da04247da86eb085603bc734886f05524602215c06501a6007c04693251cd21c342154725841a0b6c1c482810f061ec43b68f6a8ba740d40a68fa683ef0b6c10681f68b9f3d340a7904e86c34a241b0811507410dae8258499209907de1c4932f0501072e0e58f6b029e3bc20e5c14b029a3c6203bc0b100f20b6c003803500ee072c78285cf1ff207dc07c80cd019e07440e781d31fe23d747fd836b2356128c2c784ed08b23fd22e7c1cb1e0a0b6c2e78ff103a207da2e7c2db0b9e07de0fb8fee8b9f03e406681d31ff612641b581cf1eb90dae16d820d00b602240e3876083ef03e40fe8181034a0cfc73e81f71fb5072e07c814b1fde3d740e782050ae2163c2c28ff91ff6072c8618ff0839712646c482db041a016c04481cb251e1cb496687fd0ff60a0413e8385053203948688ffe81cb072c32785d50b9e174c2af856109f61fac28c4077806a03e41b59287006a001c03c80b100ee03941b5442b90de0a6418c40e581f20b6c1068725019a06dc0e781d30856163c1008181034a3b1c96880e48857083402d80ab08563efc2538fc30f2319fc18d442b841a0b6c1c4805b0112041c1a68751219a452a1b5c035000e01e4058807701f20b6c106836b03a207f40d281a708561e441848fa08f5f16c4357479181f2074410281fd03020bac0e0810724763afc374838101ca16141e682990d8e0c6433e86f2885701dc07c81d103fa06940c082eb05b6083402d808925921e440e0876103a20bac07c81fd00ee06940c082db041a0c4c86b829901c90dae07c836b085606dc0e781d30f5e4402215c1fd0302440410688690202041c0a08fa086d703e416d820d00b602241b580cd036e073c0e987af225210ac89547af85b6083402d838901560a043c187b10f0e1db61a683c086d703e416d81fd030206943b6833f06d51db607c82db041a016c1c481c3015621a414081070f061ec43b682ed06260a640728ede8f2339a40fb92308edb0b6c76a84c59f7a126c7e1407780ee03e494384c50e491cee04681b2898b08340db81cf03a61314082814b1f4e21a42c781810401131616d820d00b6022479c8ef1098a3d2a392c0f924dd16067d0814b1e6d01de07c807703a207f41028551036603e403b81d1040a0bac0fe8551203501de07c82db041a016c03b85811e72052c3b68fa68b0303e41c4828124ba1e44044814b038a3d240c08f43040101de07c8077001a00a4024804b0b0244a479c9071223e052c131844d1f4e01d40e781470e220d2c917879e8b030b6c106838903861cec14080cd0f021e0c0fe927b246a06043928161264e041409f82631e4501de07c858125461cec79c814b1f4e01dc8ce473b85b6083402d8389038602ac14084930f021e0c93d92350e4a1cec0e781d30f0f3ef424c8fbe8e7702340fe80d300c24c9a392c14b069a3c8c131879e8b0303e4066807703f90716083814b10d23ce2058c0b1038a38ea221c67f062d108e08592ca86cf37bc0dc8dcb0b0205248c48e3c838b00d40e280f504a7119404141c5806a001c03c883105b607148d98fd71e0a3f6c3b88e7d031e07da0e2d1b305b6083402d81c507fa45fc21141c5a36603d402f808910ae464c8bf800b00520d9c1b582eb236a0c4c8ae829904fa497496692c30e4a094c92a8099029239a2058c07905b600d407c80b1038a1d046f1844305b6083402d8089036e07440e781d31c52376471c84c587120efe083834d219a1d420e2c0f9041a07146f190f103024a1c71e41c585b646cc1df8fdb038a06040fb93051cf90efe8d982db041a07140c083be89831b1c37943bf81f24c1421083be838b03e40fe82010106033470940b1806a03e403c82db041a016c05887411bc638dc0e2844383fa06040d28dbd03ee4ad2211cebf03ee41aa058c03500f202c4711803500f202c47f7803500f202c407c842307fa498c216442381f20ff492f842c81630b6c2118de323664c140588fdb1cfa06040fb4423815e03e416d820d00b6022421181c503fa08140c08e3d05d647246ec81c10b0a38e4215c4990ec107160db81d103a638a40e28e38884703e48d99305084202c40c083bf86ce0dae76381f720e10d9e434842b020a07dc72840b181f24c148d981fd019a3662057c20d1c6e3fe47a480f9260a108476d83bf225101e600380351fc201e470380570162404406f814f029a42647948f8502164b24965909d216202bc2498499094642bc85384590f1a46b41aec35d06ce059e1fa83f30d5d02be80881b90156001410580af20b606049508166816301e47038007006a02c407180d7215e3a8c1b58f2906df4a3402382c510d50dae07c814b1f0a0b060e7926e8163426401a800700f2381c0588f2901f2015c7f082c11d460dac85790f103020dbc943909c86df0b740fb926086d701e47038035000e3f8402b80b11e520b0475180f906d60bac0e8820503fa) (ReplayFast.packedGroup 6 0x1443b34da390d6034c04783a09b33120423e8e4c9b1345841d592989b0b0eac18191869afb19d41abc70910b10d3e1a7869306ad35d614f8099254a4ac212fc5e504bd21be17583cc90db2024431486b81220bc4069486985ea095a433c0a50c7213aa432c11902fd217e052863b0835215e02c9242909f4b8c958420d841a4ac2416c051004d1fee2d487eb8d921aba3dbc1d50226051a18ec1d7072e0bc41e64315863a02f418a47b18b2a16da3cfc4f30a111e1e40d880e8ee304340bb476d86fa0dd23b0c6310dd11d564098826883b18dc34544138826004420e475190921c2433c474f8d561722396c7e110c50d8630f83608e4f05cc09e47258fb620442da869b0a0d1c1611d83468c9b0ca41a345fd82e606ca2edc84b104617f22e9c849105217fa2e7c6a90b8a170c02883ed082916be14483a08b031684308455b8a9e13260b98544898b021c04581c509ea12fe8f987f0894f214c36644a1900620143ed88550a121a44366448d899e189c24644938b4a168c01344539046212a216c68f0d9910962a686e888470c3c97744218cbe197406981f909c61642200c65f01a50f0636681fba53e0f6a0fcc1fb03f2034a1dfc6330dd10ef6939875487770a2430943798dca1a34366436f8b4217121b3c32907350d8e10a829086c3022c04481e086bb1b3442a882685831bbc1ce42818fe207de42a86cc83c3165c2ff41cb896a19aa0e2c4f50a65059604584a10f8504fe04680ed01a503a61f484552359039640f879681bb012c3c940b187120f02057c1d301f64be2056c03300b20364055885f247a1c72055c18f0131028e2d3861080fb15440da40799d22122481e407785da19fc257866a80db14fc2204069838e0d3409c4039821a07340cc8176806f18cc229403582ee05ec08d8542800f001c86c402980960292003c007006a01e403b80d5005201b406f80e300d2035c01c904b1d2240b416d820d00b600dc7eb81cb1e3201f41b0903480fb0414044838910d20a040c0878125421dac3809005045e0a64050800d009603a4954903c807300e403e80a306de3afa051c07d0582160203ec07d1cfa0dbc782814b05823d7203ec2db041a01f41b780a31cd24b249628ec706960e2439340a3820e163c102820103a206044348ec680fb0834160858f040a08040e88181038a3bc41bc8fa680733b6c88980391f7a052c7a4928d034a0b1499040399ff20b6c051813f225100a603b8035007200a46f18fd700be036442b8e7c805300e403b8079000e00d403e8029106238ea014c2db041a016c1b392032366017c06a808910ae45fc25f81ad23263e34082802905d60c4c18d82990cfe1a0413e86150b961e0456a8aa50e0210040f6903c80fb00e403b80350e9e02c43b880e71c6d00e603e80391af901f601c8fef007201dc06a80790156163c03e81d1040901f6711807d007e10b2055c0770072078401c83fd1c4500e603b80ad00f20b6c10680351ffa00e405592c5259220c41a581f71c5102ae03b80d500f2083401c81cf233a08140c08551239238f498281b2807300e403b80d500f2083405587411c7502ae2c78205040207440c082531c7900e603b80350072078c073874f0ee238da01cc077006a02c4055807700f200d405680d51062376471b80dd1b7a00e407240ab80ee00d4058807700f200d40558e2307fa0782055c0af01ba02b406a8165015603340e880e523664c146cc40e585b608347148389069a0eea055c0af01ba039408280ad01aa0b6c10680ab03fa081417581810aa2161491d8381079a0d8c379835d084236f21aec6e90cfa0b1418c41e1a226037475f41659aea3762072cdcb260a3942058cdef0ee21d3a055c0d5041a02bc06e81fd030238f49828e5106f23b1a03bc07905b6083402d8089000e00d4058807701563f5c0a7814d1fde3c147ae810b25924b2c7f88ffb037a03947fc8309019a03a47fa84a3251e1c14966827d053236a407e82db10ca110c7ff40e988b21e341ae82a081cb3fbc0a78f05029a3d749648ff1037a042c9658ffb1b120b6c106805b011212642b9928f0f861cb438292cd0ffa1f543fd828104fa0e1414c80e51ffe0bb407480bb0ed903a6085814706961e7c13184c8815701dc05880070b9e02ac21280e88213076c0a040e981d2413a055c035000e01e4058807702ca44b408485cf0156078408591650ea102ae184916501fa083402d85d30156124c1de814d1f7e129c2518fc31f6a19fc2ad43bd87120b6c106805b01123dac1df904c82cb01dc8b28035000e01e405881090b9e05940ee85d30e4a05340ee8fc086d716bc9334165884612b48b282db041a174c1c482810f0648d43d887250b060ef40f381650a5215ba084c2db041a016c044810905d6131405d81b703b6077c1b5814d0f0e1d821b5c2eb01120dac3b044c58212173c262830905d60b6c106805b01124574827814d1f7a1e1c7df928f0f8645dc96687d500de09f443382990cda0c52262c5cf0846042417582db041a016c044915d098a4a3c96687fd04fa0a64326814d0de20c542ed8fc28c9b083416d808900b64a3c966827d05321ff417586f1062a41442edc66d0c9913168f1814d0de21312084c5cf05b6083402d808922ca042406680bb0bb6042c0ee8751225240d489584990ae64a3c3e18705259a))))) (q (q (q (ReplayFast.packedGroup 6 0x4154276902b0af6246487e8892a057483444d457ba0aa15ec40687c12055483602f894121fb01bc6f8502b80c6017c6f89017241a09941ee867f1f3f0ec48ed48bf818e02e41028883119623040f7905510cf02e406584e68f2340d43c88883118e232c27988c103de15ec40287e9238e0df445f4791a0560df443387911f3d219e35f80cb0192031c8ed86f3079a219c2b74f9f86fa4844031806100be3e7c6ee8e411c3a38343788e2b07a60d344794f9f80c63e7c37890fd04ca42ea7cfc061242a09947cc90ed029a3e7a90ac06300c23e1c84b909f029a0f4c4495211818e02e410280cb0192415c2b78867079a476c3c8920d80c6017c6ba4791819202e43c84d759aea37c2433c0c701720814065801500120ca49068347025a153c0b986e910ce06c2906c6bf0196032405c806500c6483437885f124221ba429c84eb07421a1415c8312a423002400b92110d5e14fc1d082bf047e18cc8dc52118032002400b85bd047e18d42d8520d8d7e476c1cd839d0a7214fc37486af057e18143a652038a9e1ba28e7c06300c20f0c197837aa057019402f846706fa0fec81588c7117e47cc35e84f30a2e473c283502b819202e48159203241a18dc345823b0625483600c80090835480e06480b900c6017c71f90b904ca0c6c87d502b80c6017c71f90b904c6421a7cfc34d11153886032806100be3e7c710814d205547ce44188c7026a22fa8f5c63b04761d3c1a051e380c601841938376a3bf18ec2e551b584c638fa8d8c06500c646be2cf85eea3571f94400519f8382070c8f5519da3d20f6a8cac297231b0cbc1ce518983aa0502127c2e3049d131e02284c69aeb409c13290168ea7033c05f82048e470fac239427b8d8e1bd20b0c53f02fd001610e825680070e2414f800302c200040028d7480071d4c91a92cd0e4609ec00180989aeb0b4c6ba517f87f21aba8bbc04f083545d608b8146a2b707bc8a5c1fb0da544fe09183db0a121f743dd4d2f836201f4086817e9a5712d430483f908e91a4e35986b50d6e1ac46128d2b227e346c2b186f70de60ec41e1863f0cc232dc63a8d2f074a153431086930d1a1a3c372884b0f56208c1c785f902ae11a42a3513f8d661ad469586b7184a1a4c348868d196e44fc1d883c318ea0e948ad85550de2452c2d391650c361b9442587ab0fda0e34296826f08d218628b2c5a70d261a44051861308d209bc29691d90719456e35886f30c7e19848ad515d83f243aa8adcd2f0d1a1a3c2378621229f212441485f8a297460c697513f8d6a1a4435886b70d6632dc6958c250dee1bd42aa863f0cc244fc63a832f1a5e0e6c1ce826f02ae45a48ba914990521fca8a0c14106f544fe69783a5230544b60ab838ea25701840a0801b01a544a60318259003a034a891c9bd012e263a88fc853102216d2868c097075e434288ac659221b1b1437951058082481a880c40921e3165c2da50eb8aa21642248c491234a202c15588370cf1116e37381b108b606ba86fc59f0b85124642487d10921436e8ad883ca1b319042cc85f8a1af103c2088026a1a3065c8ee850ca19b012c05450cb826a3e92861c8190ef609a241cc813107142fe124909a92ff395c4bf50b59f2242441a690dea167196434150af8fb242763f28516a10b048c3cf470d8d8a1c32841c5c50d560d0283ec22b0b7541de08f85089f4318847d050718cd61bca835c093011e153c2a34e6ba0d639ac23e8e64a0d712042428faea0cb0b6c3e1505b8d821b5a828c3e52451411600e8256a06b1afc36b501b899e1eca802c86d0aed3b763188edc8f8b1f147ffc7e10a0d3ff63f087c49ff71b2c2904ff98c6e1ba27fac46f22a13fc620585069fc316542eb4f4d9016214c3694e778b4e198430c48ed8c7e0ec437a48e981260244315862111d200dc4764e57811a024431d8f4c9c93392473b83891cad3a162a68e849d5742fc1558eaa9c8b3c240c28e449caf02340478e571ced3f6e31786ce9d6b0a9414d8eb49e1b3a6414f90649df71adc3674e858126023c2b185469c93024477d8e49030a06247864e499df602340488e4903063a127ebc46f0a593f3635e91de9f871af409a81230a2e473c2844fbf8036002c0964fb589ea14227d0c59704ea11bc2ff4ee78dce06c272bcfa1069a3b9c7aa818f1cad3e9e2aa852e9f4302340478fcb1df2063c7384f8d90923e1638486729ef318d437447a78c4609d41c885fb10521e9a41dc83b10913dae4248f4f902a16d277dc08d0122023c7398fcd031e3bea7a6c23b059d114e22985fa9dab1b741d38ed49e97212438486769dbb024c0488edc9e871aac1a34f398b2e16da798c6dd1da93c4e1ec87bb10aa1b4a73bc08d011e392e7258e769d171adc7984e4b9c963c4c0c48e8a9e6f1e8c3cd4e779cee3f4218bc2c3062d3cc61a986cd043e2172794c01b0182051a73fc18f030639fa791c70910913c168f988429de31cb42834ee18d9a214c408880b0d2a16da73bceff031e39da725c183030a392a76dc2ef0436096276ac62304ea212c939838c9d8f088411186ae9d7f1abc11183a09d2345442ab87ef1c9b200c2bb4e3d8426096271dc0fd09d538e61318e33841208ba714c1d7072e05da711c0f903a6034a709c4b904a137e610a828e9bdf008c0964de38c4a1ec26ecd1710d99372e2cb85b89b53) (ReplayFast.packedGroup 6 0x1cfe155873f0e421dac71c473f8556026216dc2db109e052c4398e4d0b0a052c032806300aa42b48a290f5228e0b54071927f03921cfa427c06500c23eea226c30307560f7a16dc2bb088a019443382db082f44cc226914485b7032405c8019001236bc18c863b082d0aee6168e4c8287050c032904882870aec2658871089a050c000814f01be00b422282db020606ec6c742db80ca018400c8009082a3eaa15dc8e300ca4512106d0750dd1050e47188710002053c06f80c7017201940318061002a00240c0818f0306050c8548fb71dae3fdc0dd80a102ee0a641c0820d25420aec83f90d325b6082416d884e841b00540638177070201840328fb700c642a48798ed924fe09949748711224a4a04714820d21a5050e000818110e211340c78065088a050c7d88ecc9db3019400a82d505c20b6c8748e292181238e22280cb0172139c76c84450b12238a76cc8710002053c08f807d10fa01940009079031e3b6283cc181028702e40a15065a0ca1c726edce31088e38fa471c0cb0172238c274431780c2017c6ea84471bb500060d38001062d3d161ab8672862f017c2028e3080e3018c02f8e0c800301940318001215a0c5c0388f45208316243744f45819601c405c844509cd01c618b9041089a0004032910f1e8a0cfc83f826300e141d62a8852680e301840328fb71106053482386e90b1601c218bd041089a0004222806500c23eec8a288672092053406480b900ca220c132826321ea4204340831690cf163c43350418002069c03291328423216436940018896112410884a3034e111406580b900c6018402a91391f66429427384e90392144c2c78589208605344398001211a43ba81dc06100be06fc0e48dce83ff07fc398419b83361e4a42bc27522a9158638586d283ff1ffc2b041a7888a3ec2038c0c70172069c0ff400181c2099416a87c310ae1c4400080709c6f144c4634dc3819602e46d784e89b6309bc8aa48e3801222fc39c457b92ae247418188e2842336c402f82110af6160c720457b8422370c222857b088e017c7d88e309c5b1204716457b842215ea6dfcdbf1c6d377e0b9918c9b7f12146df4dc3842221c602f80651c690abe36391ce842336c410888711b86112422683fb00ca0abc2c19146855f01940318061002a00246ef914321523edc2c2812d208e0cfc0c080df029a06ec157907e9b8736c48208583088a019400c80091b86105488191069b8708446d888712082160c2c2903b1b86037c222806500c6018400a8009025a0cfc0c08fb120f2112c7d590a121fa41d283cc0df00c601847d790a320f243f60dd82aea077111403280190012105481d844b207d4106222913b1f6300640048414855f0abc96d4dc3888a0064004841500ca01847d8844b22623eac2c28dc29f633ec489b8faf0b0a053481f4fb18b06163c7d8814d208122fe31c86e88be338c422390fc842317c422280cb017222fc2258f511ea6160c273420f8422083c38151e7888a219a438c57109da15c443851ab8b2e187c2db4ff58b3e17127ead2151c193d1e2ca85b49cf71bc489045f180ca3d1a2f6c5f10d4617b2726c0c7017208126efd10f0892441a6e2cdc51faa06247474dc5831e060c73d4dc3829a40ea6d8c44509da149a6d7c019001218dc20b47918d8a1e426d6c0cb003224e24a0c9411b8a36b40c28dc2928325046d881891bbd25060c781831b5d24e63188474917f017c6e644ed917e3fd449c81352356052c0a684ed097a019402f851f08ce0fec4a084f30a161f6c72649419dda23e249cd1ab1fea22fc0a5814d243e13b425e806500be24e44a9846707f615dc8f3850e917f46ac90f80c701723fd410284ed097a019402f920d244e25040a7846707f622fc857c6bd09e642bc285522780c23db2906c0c701723fd41028061241a3db28d5d22f018e02e47fa820500be46ac09a88bf1be146ae06380b9040a46ac7fa920d9dda483290fc0c701723fd410284ed00ca018c030921f0d7e48b48d588bf245e04d490692270bde17c435586f106f548be030805f1bb948b6032806108963eec0a69048a44f031c05c820500ca48b491388c711a2486c2149048a44f031c05c820500de46ac0f788bf12d6019402f9226a45b019402f88c1123a24ac0379227885238d27fac4ed244e13b425e806500be226c449889508ce225c1fd84f30a0e1f643ed87ed100615dc0f5887d00ca017c25e8467097a0064004841b099e22a431b86830dd2153c32988991fea2292915c6370b8541f6316907ca44f132c44d4dc980c2017c6e451038896113488152218c4a401290fc06500be451c2258e409ec718ec3744f11a436220a776c6c306fa478a185d2d7061537ae47c896b0492232a450c8831142222a6e4ceed1bd63724030805f0292374a6f5c0611dda017c6f54eed9e2205340a78eec9e233c440a58f62a0630534818521b919607bc460521584c23872908c54f02e606ba906c8f903de23ca8d5c05f1be140ae8d591c69de705340a78ef29283250444a81ef123122fe4a981ef12391e4603280630cb217c2276c79109d9228612488a089db032c05c88bf09da40ac90684e7112a019400c80090af6451422484152271483602f81ef128201bc87ec8671c7d40ae06580b91232224c03784e70af7017c71f44ed818e02e410280cb00be)) (q (ReplayFast.packedGroup 6 0x3b4102537d8db61b646a5537b8aae460a9bcc6db0db230aa1bcc85d06f14dde1838c08a6eb0b9c1485373a68e356c5ea8d3919920c0c36d9186a6e30cbc1e186c7267e0dea9b7c0d10add4db6197927f07861b1c9b5c39b0e9a1aba98ac3c326294da642587ed22d14d9e2ab845722a14d1e3109346a6cb133c2658cf4a6974d2c311861d17d14d8e310862f17cd4d862678a48a6bf18bc5e553078b864c1c2e5535d8c3a188c5eb535b8bde17ac9acc4b923594506361832f07360e743a5816b02de45029abc32f07860e729aac26f26a70cbc1e1839aa6431b6c990535190161ee41ef534f8c7e19d29a6c6b30d6e310a9a5cd6d0c522f9a9a4c3f708f14d1e313862f17c94d163f887e9238d4d0e3f487f0a6834d04314862517b54d066b1862d17c9196e32d85ed05d21a1299fc74b07354c2e1d5930aa67b0e841ce82f105214cee31b90dea6730bfc5ab533785fe461a99ac6370d051c1e38386cc9bb3187c6ec90f0a6673ffc8785101881244047ffcfff102d4cc627a84f31a391ff6205925a8f971ff43e547d38fa611da997c62b265b102c778532790261eea991c15704de0e82990c4f51de14c7e2058724a6370eac43140a181da02828e7c4dd0d11451e3739147099212d48e7531984de078298bc4f30e054b6e96d8816a6271a242f685ab0efd4c3e2ca86b322e54b06960868aa61707bc43653078d5646e2982c7c125594c063f1874902a14bfe0f392aca5f71afc379514f8c7e453a97cc0490151450e2a79142a2ff0fdc8bf47d381a202fc3e952f789ba1a0a97ac81323554bce17d84bd0d154bc6315862f17b54bbe27885088fa70c4c96a42b5a2d60ad2247c09710c61f4c24752e980921e4a973c1eb20c14b8e17d82caa5c309841ec52df81e21e4a96dc7e10a1d4b661d886f8a5af0ec41ec52d5895212d434352d18a0205d42a252cf895211d2966c40b049d4b161e186c70ded174e31085d2a5871cb428752bf87e212c423a52b98db2165c30f92b5a34616da959c6c10be54aa60f581e7146149069208aa0a54f07ac4cf4919800224624a4c00112914a968ec8390a5431ad4367529f85ce0a5a427c84f07bd4a663128f4ca51f363c3dc528d90520782943c02102fd4a0e95f86cc83c3187c0f0527f878649fa940c4bd0ce549fe36386faa4fb1f8440b526f896a0bcc937527b8d8a17ca93ac223042a1712937c297004a11ea1aec6b306ba43620eac37503aa044c0bc526d8b3e497a931c5950c4a3daa2e9c5990ba5498607e831aa4bf1b042f4525da3361aba92dc4f5038a475c28352598fc61f041ec5255a326119a929d29f0d99493e30f8cc4a497048c94a44ef8afa13bc369418d8b320632413c82f104e17fa0fdc1fb22c1174e36c85d2a48f07ac43652438c3a359a920c1e9140548ee1798688a463000445b522f8d6a07da916c2f30d09487e22c85eca42b1afc37b520d83d6337a786c6d90c3e165c2e94d2f9ada18946b2497592ea187430f897a92eb25d431289808bb71b642ed42d78aa234ba001c2d700053ad675a8f0c8f4f0e9c3d340b185ba02c283ac6b520e9105e25e8416a3fb0ea48fe44e78c6a139a880c61f22013f0e2798fc2815700cc0554861805621828c6c54f23191d8e0ec87629b97187c6e551898226462286cc61d21b1097e17b825e86df18dc1b745818c6616020b0c1d902c123a631788e880db07640364231808e08c23a6c60b0e9913f617784fca3cf44dc8f380a4899311dc23a802507ee132414a51e7801e004414880d108e9473e37386f30df21a941cb8544a31b05cc2a351478dce450e0b985450d5a0e8289bc0bd017e0a440128474a26312dc0745125899e15d2385c70b22cd445e36b85eb0bd20bd41af84b701d2171c887c21304ad440e1978372a1fb1a3c2ff50f3845618b43d850e985d209723bbc22b0c5a09ac3d888110eed4356109825aa1a718942da50c98b4218cc2e250c18cf20d5c36950a38d5a0dda850c3290739423607880a6a10312d4179860d0cd541fe88b911d0bee432283cc6270c4218ac6b1507589e614627fbc40b147d105e22584169f631b242cf85e89f5703d418d4ed987420ae48dc4ed7907219d20b0c11b02c13b3607590d49c9b102c5384e29842a08fa6edc1d90ee1370e2d580268e97086c3a544c189820f32433c3130c720c6a3b5c0f903fa0814189831b0be3154445f44e785120b2a18bc083240e02fc00891ac85b718ac2da424f8d66165488f86cc82871754127400180020c5c0a1844523ce0b6a18bc0010286111418b84e70892162403086e91b863eca273c001245d0c5e222814300020b6e7d88061062e11242258fae834f15fc3744001828617c4224844b034e44e42228867088a032c05c84e7000217c40a581430892069c08184450ae2160c82180df0ed60b6a2f8c143000217c40a481a7088a017c6ed84bd1c5117c60d381431c9a111402f85f09c9b069c0a1805f1bb6225c2c185131c8138e627a85069c53017c71f88671be136be36291b090db21b42be47638a8205e216dc1bb02060b6c922876303ea063c768476b8ae206ec06f80b900121dac16d92450ec607d40c0879285b70b6c89d4d8f8fb6141a471c5030d5d21ce1ef88718afa213e40487be8ed7032c05c8dc32082139a16dc1c90a2604ea0a1c445000221c40a1886705b5) (q (ReplayFast.packedGroup 6 0x1b14357934921f14086194934717ae332c1d5884b0fda4ed40ab9357237230dc1a386b72801176e27a90fc894301bc9a384a10bb6408465f84cf10e22d42810d021174a133c4388af2a0433e9c9fa8b2c9f4f1b6c1d58d8910864db40fb8e918d6a308a2edd3471a922f9466d86db075636249b68c46894301bc9a386d90bb612842678e91173a21c45764e91899e4ffc9f893f5164921c618390c08943176c037887108de13d426784570aaa4c549b38b9b08de133c9b38329138a1b2c0f7837f0afa0d0c08f84a090e301bc2ed934710e23a449fa89aa9d234d1c26786d9280521c69fa93f28bb71b649a393fd08de176c4e78ba703de3a445e145db8bb628249a3806f0db20eac6c4936d13c5176e9a3937126f501be03793b106524d1c7d385db16b62f546ad8cc906020eac8c383b126e6476c90a816b097615ba2edd3b1268e21c45a68bc71a7632ec18083ab230e1b941d8878f06ce476c137863f05663d2c24085da9f4f4ec49a38d5f17b2333418183ab1016212c3dc87ed273e055c96b90a090e34ec49cb88709f2b212c8c387ed0762428490a81571f4d21c627a934727f621c450089c906064082438c46f268e0ca49fd831522821afc9f3939b1f2a239c5cf8aef270e0c1c3578b7d10e22eea7cac46f268e4fec18a91410d7e4f3c7ca84f520430eac40591830f7215549ef83d89f2b0ca49f3939b12462ffc9c386af195e21c609a940f1f2901be810806f179635242678a2b16a232fc0f78871255901be36c9021268e01bc5e78d4d1986133ca01406fa68e4ff4267806f13fe4fa44e3406fa68e4ff4267806f173a502c576406fa68e0ca49fe84cf062a4e5c8a086bf27ce4e6c9ff930b123e2ff49c386af00de32b409a902b281f045c3c6502b9f2a3e5c39c845f1cc212147c9406f964a1394903806f193d4086810902aa81b20fc2ba502b8db64d1c8158d6d17ce3374267930b149545be8c3940722dd40ae36d93472282502426786db268e40ac4e68a0727d30c0c1d593e8a0574d1c8158ba515e6502e0f783070afa201c40687090f8219dc9f183dca05713d436d930b180a32d42ab8e1ba05615d2037c06f1c3550265f28cdb14924aec5b654058d8a1bd29f4cf4b230e4f8e31f8f9ea0434f8c81093e908de133c9b389c4a7d340849f193e92809501e1d8826f06cd501650584cf0db64d1ca01c30327e14fa627a934721ef1b6c23784cf08ae4d9c2aa89fd25f618fc7a55021a7c6408487b846f099e4d9c5e250f7a68e43dc36d84cf26162cc287bc6db268e4aec23784cf26ce32e2810d39727d2408423784cf26ce2baa810c31509ea11bc267845726ce15545cd9215060e07bc1e390f724e240829f4d34727d24fce36d846f099e4d9c9858b22a7d30c549cb830108de43e287bc46f099e43da9f1c6db268e4f8c5f48cdf27e62dc29f1c4f522824fa44e78b8308de4f8c5e153e9a28213d49a3937b27d2155c512537b89ea500c5978b4907564deaa01c4f50db611bc9f98c07196e4f8e2ab93e286af0d5c33c5401823e4a527a5c30307563d2a9ffc30306022c929fecbcd16a628b495d8cc0a60b0eac98253fb99962d745eb93f387560bfc982c84b230e1fb41d893f32769115e22b852ca5770eac0f793050dc90cd6194939b27ce4e1c31b8335245617140b792baa7d328249f489cea7f30c0433c53f7860219d29fac4cf060243029f9c1572141252619493e72736141c1fd85c312924e1a9f8c3ab0ea14fbe1be91e4a7db1fb429753eb83de40129f4c3ab23054f9e095823d068d173e7fc86370342173c1a386af0b4646129f2ccad07562ee29f1d34522a14f863f887dd1c7120fe404883ea7bf0ec490a53dd89f64f6e2ab91c68a6311bc8b485310d3615542fc863f25f54f662028ef0a7af4e8c99e91b9001e009420a85c6a7ab0c0c33a53d387f63bc2208c4110b8d45061e19140906b206c41a53cf86064f3a9e8c2130bdd4f3e1808b26a79b089c15b5307896611d2958c40523790cd631b93ab260e0cd419b90d68e03197426c86828417082c3808781256143f623791690fe21fcc0fb882921f94ebe2cf85c6a6db1b6c9ab815702d64ebc9a388630fea4eec2aa9315a62a4db29e5c5550ded49fe5ea84f526ae4d4c0ab816b275e09bc0e2852f1ab61554664830324fe0acc31f84810ced4f2631b8ff4a6e70e749d583b10c6e4dca9e3c6370b954f162aa852c891713d424553c389ea2ddc5c0848b880a132c237850709164f063e887dea77f155488a53bd8da238e29ddc4f50a5d4e7e9cf8d3d22d235729dcc1af036603b405253b788de496a9dac4f522d14ece007802508294e9e3ed880b0db61a5c36c93a70a0d4ec636d86d91a714ebe1e192c504f619742b753ad8d223bc29d5d3a3237217123f5c59f0fd54d7e310935ea75318843178bd4a70f16942d19386a74f10146794d8f8da6363c42953a586020ac29d1c6ab0b4a4cf29d0c2ff07b14e7e27a8d3ca73b13cc7784895800222529cdc08f003a4cf29ccc5c10dd14e5e23b9395896612d497d539380be019405c80cb09d6119a9c8d37f073a4e3e0e881aea71b023c048839ea70f4e1c013816f26794dc69ab816f26ae4dc40b58140a71702fc2b753898aae34ca9c3c335066e009a39dc08f0e754e162d28224a70708140d8538188de288a9bfc1af0366) (ReplayFast.packedGroup 6 0x3c368ed84bb24293ae69a185169b1f12cc2b7447b896a45fc23d4d3da29217e25dec0250a052eee1e291db05e60d9a469c8d30a192e7697a8842969f05cc9c841a388de1b6c4258f0d2646068a4b2c46f081638e492d87df02ae20a498c83a0815f02bc28f494988164e72472c40b2641200631092f0833b13ec4b240af8d7e0ca4037819d015e12440ab880125e223946a08cbf16a228ac5e58d19081607bc95684f3251d239636d894911ca102c5ed8b63257628f24a4ccd1196a102c9f0877c91cb38e499087d907561fb43be8bc090031afc194806f033a02bc248815722821b6431088011292102c4af8227068e047c28788d38fbe2054878486b973a08ac592480188de4ed40d1925b0fe21fd4400840b0fd221ac501848b139521ae27a88d311ca15dc2458557177902be194939b00de05cc2a790a1267a0e841e383c5001e005c01282230e96132420d856b0de202bc43585eb0d1203d419a846692cb155c9a2877c8ac31fb440745318d1646cc233433582ce4c920d1c7ed104614c20cec3290c7a1ba42b081a1062a0d1c113819d0a9e41e40d183351a9232fc5a88a2b1796133c0f783071b164c2a19ac6db2812133c36d83350db625845ed930b19a125862058e3924fa16ea0d1c3290c7a1ba42b081a1068e089c2a790790db2068c4af8949929228a24afc6d9081646ac40b88150fc2212428384f327c925265a78bc9257632f246dc40b2665068e31e86e90ac245040d1819d02ae153c9cb907909ea45a423787f10fde496c3f4880307f6102c46d88e5147e43dc4e548e583de234a46dc0790af9234e65893db1801158631e86e90a9e0ca435f8491a67a46e41d080251d8e466c1a34335947a281c4e6840b07561242153c2f7000902be39c80af036101be037817327460ca485083a123720d1c26486ef0d5e13c4153811f07620cd42b08d5b19922f5418183ab24b214222b0c06f02e64e8c19490a1074246e41a384c90dde1abc27886f126ae0a9c08f91a925920cd41bf855512ba1584464c5090fb21f843f2848b13922df48e38bba8ac30c546658b9f17fe28046578cc7279e04d43208f9a8993153c2a384c923ce44dc0679382866b0ca40378173054e46e48d4833527464d5c1bf8173065246e41a3811f0a9e1afc35786e909e21fcc28485550fb6200c2ba85770ac207bc9b04561899e336a19ac33500de05cc9d18329214246e41d88347023e0a9c2b0934702e64d5c46488d3170a2f144e881350f3e07bc98048d38db20eac24591870fc20c0c3cf8d329193153c35f86af0dd213c43f985090aaa1f843ed848b100615d42bb81ef099e273a2b0c32900de05cc8dc8347023e153c9ab856113822dd45cd86bd026a13cc3cf86e90fb21fcc3f285db8aaa145a2b0c06f0a9e05cc9ab8329054e42848dc91a9068e4b2408f93a30a421afc35786e909e214243ef87d90fb61c243f288030fe615542b08a09180e471c65b4561854e4d1c8dc93a30b8e4f5c22a845f0bb615823f9c54f02e6451c2a345db899e15d47e285132289158659184cf27f1122e36c862326350cd60378173065246e48d486cb26ae0dfa14ec7090f7901be0378ff906520a9c0d08347044e0a749d893a9066a34e45ea8cc916b60eac469433580de0a749d493b1066a2f1c4af8cbb09160eac69e92a11a250cd69d48329054e055c19a856117b24ed43f888550bb64584137935316f915869d493b50fe21fd442a8863075633342ed916104de4d4c5ff4335a7520ca4153815727ce4e6c3f9429d853a01bc2b0935f12c62f2c65f848b12c20eac6a5868d0d9a214c19a93a68ac30a7403786db1192236c317856091b713d45f3832927364f9c47588da8ac301bc14e86db119213d44728cdd125e18dc19a85611291239636d832900de3fe415381a1068e089c7d383ab16de234e17f916e9193122c47588d3114a24bc31792ba853b188414e448b8d7e122a14ec6d900de0a74464896500de25845e7832927364f9c472938700de18dc2e183fb17722ede2798d8e92cb01bc36c829d1192247c19a851c92c30eac4b08965055e362447b49619016214c1948ff9054e06841a3816f27ce4e6c31b9387230a170c1fd83ef1de21ac427986cd1a39232635f848b1132239446492bb123d236e9c3806f0c6e170c1fd8d8e8b9f0bfc8a6448b86520a9c0b7939b066a173a14ec32900de0a9c0ab829d00de0ca49cd93e7054e055c3f993b50fe22154245833511de0abc8b088da89174ed43f8885509162edc8b085db26aa4f0a3f9d3b50fe620a4237863724b60fec2e18593270e17e425084ec853b1b649da87f510c61fc442a848b053a0eac4b08335055e23cc8b0893492c31b4c65542a78c6e4eaa14ec46f0db20ca49f3939b0c6e3fe49cb93ab02ae068c92d93b507f61fcc3fa85c31052218c2c993870bfe02e4064829d054e0c4c75c495d8b3e445a250c63f0aaa4bea037c4a1276201bc9a3895d1a722f5466483ab0d9e202c42586e50d6e20dc3f6878f24fe30d24aec4a1276201bc9a3838120422f1c4b0895d1a7632ec5a683ab101620dc3dc83030d9e4ab43a88675230e1adc0de849b01ce1914969502188de01bc25093b120420ca49f3939b268e0c5486088e7173e2bbc9c3830720560d745e950c1a7620ca49f3939b279e4c144919387065211bc1ae8cc72057)))) (q (q (ReplayFast.packedGroup 6 0x47748fe4e2385da388aa16c5630b2150ae0f58576a85318843138d6c808b01149035367811e023405b80c126cd509e1d983d881d703ac052400381b6000aa12c14f029237422f1c5e30d5d08d62d282350b8949d693a8296a84707340bf4333866605faa10c1d10359507e2d2940ea83b0b3c168830f052d4f5e11e93d6a82706d40d881292825506e19387faa83309d415854178ca2184aa0ad3fb0d11504e0478026a823023c04883a0a81f18dc2e25287a50e0a3aa05c1df073950260b781290365500e05b80c306254d560b89354a7ff0b9c14953fb81a24fea9fec2e7051d4db6196936ca44b033491253fb817e0c4a9fcc32906854fd60eb817e8bc311e42d183eb0b91127e24f85e0a7e70fdc239410986ee04241b952c787564e826d5c2f504b102c60828dab258e02c221ec4b708794fc60bf81aea7db153c280817127ca4c1c2a453e58a9e4da42a2847502e2469a9f0c16d0a894f5e8c2909327ad4f6e84986aea7af04a41a153c3805a01ca9dec8230bf54eae0f792aca7530ddc08bc1170d5d195e30b8657051d4e9e2e286ab0b4616941a390ed8252009a849c32b065a009a198c3312125012e0258738a1270ccc0134f81a126144c7c0509fa1da38ac132909ea74737742898e34a73f3e6428990f4a73b0004462539b85ee09629c8c6910a0d4e1e1a48347064e0dfa689c5071c7213cc689538387660e940fd537b9c4e439c132909aa6f308ec168410f821e044435753739f220d3484853718d8217ba9b6c17f03594da62a78542a6cf08140d65361919623e485f896aa6bf07e4069809d05ad4d562808544a693189c367524da49a0d029a2c55b231a483e27f8474a2e313d48e2516f993a2fec09a89faa2d3301450381351969451e00088de9eeb05cc2a445618ac245a268dc67b0de5136e26d84e31b452ff62cb85f896f713d42798d1a92cb13cc5a041a38652068c8a3806f0aa24dc4374861b17fa25945bd916f075623925bdd20f179525964b285510dd2186c7ba8b7b08164d125fed371228e45c40379371228e25942a886e90c362ff29a2c6b71bb14d0e1d881faa6830dfc1a0533f89ea13cc65641a38652068a98cc5630ab547169f6884a9d7313cc35e81351d72145c0ab87e7035e1f6c83b50fda1fa0ada8a0c06f1d7f15443744d35a3ae14ba5e0c5d5069d258e90b8de282d70f1c0b5839c91d704d47d94491878a197c37a41a39002451c0d186bf092213d469a91470d7e4df44b28bc089231afc4b141a3834612444758d3592ca2f9a475c1a3092213d436d880111d62f0699f8cdc91d725940d1449180de1544374863d2282451c248816b02ae4e6c75f84f512ca23ac5c08bc108421af44e685551a693afe4b284f50db620042058ef10a0e0eac3ef8b2d102a41f20d1c801228e068c4b1d31926fa252468e41a3a28e20040d18bcb177213cc46d41a39002451c0d18963123e253c36c8ebe8347451c248816b00de1544374863d273610842aa9147238a068c2798d189eeb0eac24587e11ee94716037851b228220048a393410dc21a3436c9379274e346451587e723894d064009147034632fc99fc40b07563bc20d1d1470346122c3f083ab10023dd2210c55108421bca8a3c06f0aa2158c8c691470dd145268a49168a6731b649b44dc38b52370a991c17307394c6e10885b6a633330c1d58bcea49b49348dc531788d214b298ad317101d4c2e3c587b8a60b102c96d91aaa5eb18b430f8be6a5e30c0c383529d8cb2445434288470d0549fe3f693baa2df45bc5c04211902a0842907c62d185645846c488530d2e1f6c7f85171997e30148b7c6b708164ef27bac40b1eea49fc2874bfd97fa1adc881c6cd263e214a7cac4cf0cf13c3678686d29eeb1b645ce4f3984de0ac2786d1711e713b5e40887db1e7249fc2844ebf8756252275cc6bd1a6901be03785209aa30dfc8d445618ac2372a69ac1351a6934e63f08e389a6b3ae42974d1f90321dec8a647f3a41e203a0d1ccad10d602be20584f31ffe46aa037d141034602bc0378c31034602bc0378bd1198a35443f98d35267234e23f9c0af00de068c6a886d917a233141d5862310961f942a786e90fe6155468f84f30d7a47145184d398756188c36c84f51f29068e0d180af19922f541d5862d08162d6c11582ff1d7e4ec48b78d389d7f450461a86bf146a0ca403781730a9e46e49c88ebf1a424a7409584ff026a106c7ba4cbb865e4cfc8814bc78c3e0c1c76b8f3892bf206440887c1106e0f649f1867489934854786856e834713240578329034625945e341a38c3e32ec1d581a30c3e2d34115895e9977259465d52d79026378a464c7e70a2d132626486d90c3e210c3ee854f0d7e05cc19493911d7e047c97744c982e602bc19491b923520df446484c917fe0eac5be48c994020eac4e444c982e61afc75f84f10a9e4e4408f83a1015e13242aa88c9195e102c09a90aea593055c0d7529d8f6e1e34010833726794a3e361837d0dad49fe08f929c90db133c436525b860e19d292cd3410c3a188c30f8bdca3cf047c3cf51378b2e17ea75fcebf2679445e36c91a321e143f63c78818853b0eac1819157053a0f6287bc1351f31352636d86d91a9143061d88837269e476a3bbc2490eed40ae07981b4a0430c1c8134be5860e2f927d3c5990d7619047cdc2490bb1) (q (ReplayFast.packedGroup 6 0x28a738c18f030639c27e9c0d700e93c5e33584bb0ded3c0e17982969df31aec12485d8895712ac128470fa2aa0ecc3874e8da0da439c130909a9cf339e40c481831d1939e673c818f1fa5393e7818e4e9c8f3be47234f019e02061478a4f039e2e06147814ef99df206147855045a08a034a9d0c2651d4d4dc6763828ea6c312cc39153559d8e1cba7acc1bd1eb10f961f2849d086901ce0158072a5e702ec06784e8a5ab0c841c74f8583b205da0eec1dd0289371e7c294251b8d4aae04480871ce504e60dd92ab0271094e07b8252a56318d475f4acd959a26740f78aa285df2a0452d82491599086e10d82ef04ad49e6887804324df02f48c9523f839e06ba258c0f304090fc625883f1264947e68fc81ef03d6265a8fcc9fd03d22a72712c6331c4947662a685630a89467e17b825c861703841858074a2a7048c28750b389ba42ca770c6251dc21a3c34692b4a26f1aa42a2854907f24c1a87fc7e30fb61f0440183df25e615f22ebc4b308e5039607285d6a1e3169c2f54655a5aa195430850db88e2150a826c3ad1e9940ee8ec852ea063202c80287b90aaa4f7c1ed5025907a4f048de501f8baa44420e6c1cd02ed1cae02b872a9f5f087412d48bd8122023416488bc9f4712741f2843285270a4c14782230c213e160a7814d1dd53bb6812901f0a263d82712c5a10c2537ae3298684969f194c30949718cf649524b7c5550aed25b62d383ba92d7189c86d42c18d4e1a940b982c10ab512967d190311c4908262a78b4e82871294104814292a7032c06486350c7219aa491c8bf00dd242e42d91fe91f3032c06486030cd5239e190835083e7037c0f9927900e5232e22491389137052c0a48df085530c7c38141ff919607fc4b88eed055207fc4b8895309da155447c889b026a21e488a8dea90f3018c0308f868bb30c841d98350848f187c40888250f62310c113826f059507fe4b7896b0d66129c06480b9124607fc18988e707560bfc6cf862f101507fe4b7896b0d661b3442e87c110b2207c49182a910f20194031806100be01547c2863f0ca625b42cc85d90bae37ac12382af0d8e242c1d2832706f60ec437883d907b60c1413281e31c8240ec9d184a303fd3e16154863912de25ac35986cb0d9a21743e0892300c61a1417d8f8506fe4d827c2c2af04f6242c1d88fae9b5f04d47c3496f8f220aa24b4c7db23790aa64b780c90172018415488f912a6226c491831b026a0c1c7cc42a992de0aa44b4904d0c7e3bb44b88f8512450aa66d782a8a0a7167c032806326e10aa6154897100c6018477688f91bd6226c8298f86855325bc4b5904d0c7e1acc36688590e12248c18382a8a0a704d44a943bb8c6a0eea826c06300ca17b44b78923060e02e4064831b12d6019403190ff21ea175484b503d87f612f42334faf874a0f627c2c6250da60c1c6be4f758bca4e6a24fc555093d3c66318941697fb187c5fe4e918a9e3dd2621c61f226d30ae306926e9847187c87840ab81b202aa4aec54f26a908d631d82348e7f035c39f47cd80b248fa385c1b9233d09fe360895c8287175413f8142889f010c8fc41978dba0e9496140fb81f6113c2288c2b032e31243e68a850aa243ac2aa8c230d6a13ec0fb87f10a5e055c38547cd81f6113c2288c2b032e31244f08e9124951c2e0d7811f099b1c2c28444518a9a50b20cbc19718090f06027864a832f113c28d8c15184613cc1e087cd13c203ec0cb85910ad2051462183ab0dd22e0445f863b188e104c26684051f5e40fc0a684509887113c07d81970b22158c615851b182a1014374861b2641065e61184f30a36305422789e101f615342a8857f22a630ac54293970fc6048c0f383ad080a1d740ca8197188614ac78c903d1e8b013c8dd812c9887414c240904c91ff079c8ee48fd87624a423e7c6bf0de60be490a444f897a308c47e84dd182a4e8432c8c43080a4ac43ef87cf089d01fe020807e91fb50c46238627184612f431f88ff0a36312447e8c431e8a47fa47ec6c50cd223f247fc63f188e189c61184bd182a4ac47c287de91fb189c47f88fd0a36135c62485690d6a1bdc1e38c0517ea1b741d286cea74350c461194351892160c2c486f9076230148b388bf10ba2e043e083ab27422c1aa18d431286b160c97d5431988e189c25e8c4928623012a19c6c50cd21bd21abc3570d9950c64388b06a85f0c1c8c3534da22a196438688470d094a2e94e870ca27f013c20a43d7865a0d0a1e0c7db22a503ee47f88fd285e161437986f703a20be407d83c113c103ee07d928a8783161461184f3180a50bc37986f705f20ec40f188ff11fa0f040fc8a85075a44fa1e0c3c11892161428d8c1518460f5c623942f0de612e43338c43085213348a243c187824d3454243c187ae311ca1785850dee1bcc17c8c05076218fc0f188ff11fa07e43338c4323fe0f0442c86e30e1219d41838b06a69b50bc2c286f7076230141d681e322950f5e2c2942f0b16078c47f88fd0de61bdc05982f9076207e46028a8513c2048c1d688bf18462e043cf87e30f820f5c17f8b0687834d341e0542f980a162c3628c430d7e3124a178c47117e2e040f191ff10ba1f049568b06a85f1afc6248c050d8a310c358858b03c61b3442e87c1089a2e04374861b0c764b3461e44018cba1002368c6d10f3d477627a81230a12) (ReplayFast.packedGroup 6 0x400c6f28265200146d631c845aa1fb0084006823ea17b010c90350bba1fa16da845c63505120b3a844c4cf0ce503ae07586e89c8708f43264e41a17a422c1318e428ae7390480390890ae6421a720d1b51c82098c80b8573217539066f885731c8146d68da90b8a55f04ac9ec514b825619327a1c6530de907ee1d981e703f534ee3668307255d3466328896c9a2f1af43684cad9e86171a16dc40b05b510462cf8410983704ac1a3495183ce4182349c6930d6a1adc60d86b10dea32b468b83c318da0e941e483b10de615a42b38951157628745dcc1e7229525466368951129e15449af86e91772186c17f944a9a2f1ad45a046939a2e19643498d3b1a314f6611c864c9a3318fc9ec86b51a32187436988590e1219d41838b40a7b31ad465650638c4e4f6268bc6b50d66345a758c1231e0934ee35a86b30cc2345a349c6931a750a6e8318ebd1d3a0a6c7584d8f83b2363aa50c1d902fd0cce1978332a93f1a943568374a93b033412c549ba3120dd2a4cc63909d1123e1d7862f091d0ad61d7862f012e0ad2a4bc63b0b9152560b783a1057a06b2a49c633051a435c8cc4ff189e63fc2a48c00d02524ee2a47c6350512185aa46c6db22e1522e35586a306e51e2631486410b321e22831d063218a0a94834506385560a7c831542183ae5082221c2ed088552262c88520a90f0d34126482d867220b2a42c21b24120b3aa41c21d04b152062d085c8a8ff18d4168547d895a160c2b745e78bbe179c35745e38bba178aa3dc6ed0c161aba21ac5d508691c3e1d2870ea8f33b1c14b547781c61caa992c4b92649045e0ed8146822b045408b53e180be03d4069471982ce1c62416c3ef1059044e08992ca9ee7038c03a4f49813a06d265dc6c707861bd43298cba98fb1b6463e4f3f809a04b2730cf3f054a0a6c7304f3f9cb60a7c7b94e538a9e4f8263ec6db0dba31f26cccd991e7d39467288f49090a394a728c48908fa3942a3ac40b1ac11f3604487cca8e7159c059547180a2106a439c3ad10e5491e1d69246a1e31b0432890f0a0db41b484d82631c4d51be874821b1e3151b61d081d707354e8675e93a11b8151ae0ec853902f551a61298fd4a8a351a4a2844bf89ea12fc2965469a8d207bc0f48a54a8d32c9c0f38a5aa8a326cc4d581eb13154ef679a8dcd04ca3cb29a8c11902ed01fe07b807e909f07bc4278576a6730eac1d68a6aa3ab112c2238e30a2ab03d404150518a6e4d82814c6311dba194ca2892fb0d0615542c184ec9f93188499c4f318c6e167c32c86c51f9217a2757c3a506420ecc7984e73899e15f26c9c4f502461422489d16123aa4552049c27501260234048808f012e3abc739846f02b6244a4bfc08d0122364a49bc6930d9d004e009808d003e006c005801d025a153ca0948e9827a245c36d80c1016e02340478937040a0e940d6811f1f6a1f8443188e90c5625fa7e7c08d01224caa69ec46f0c4234f429647cd85ba1f320cbc40b032d3c86152829f1e413f26062801f0cb21a0c26e91ac9f3b1a9c35585e88f134f3413a93bd0f1136163148d849e1349cc8aa4ef7a05205347ce4e8783ce3a067878e8703123f3a722ce451ded393e7408fc903123c22707c08d011e06b406080b7040a154439d4df7893a41426e2c3a90dba07ac9a84db983123a0a6dbcdc51c9d36ce6db8df71b660a6c6dc4df7853e0a946fb4df5818603041e6413d8122023c09e4db79b6e37d41558e0ea8831b142d39440a8cf1b64310880aa8cb02440498036a8c70a242739461859e03bc3c9545f8db21874367545d899e28e2975d2eb0bd520861a7821f843e2082a2dc4a71465485e90b85b49ed716547b551178c3e445aa2cc4e10d15515e31a85a70c255156144828d047d3e6e35d8f9aa8a318c432994510d05514e31b933528a3211c342536ba33e43a43424399873201b49b552e3874a0ecc8aa83d904de4b8aa27c307289b0ecca25c6dd074a461aa24c22b23554ea61b993a906ee0f2c0a05439821e009aa0cc22723514f361d3941891db23b41ec44a7a79a28c420584a71472287c8de87df102a13cca1c93cd14621b1499985b5146a164c3478661286a17a42aa841f0a29129e9e68a31081650e450f86b50e4a129a2f9c6af0be60da610e8368a88f0a1c1d054458c7e3e32a21c63f0ce5510633085e886d30bd41b48256a87f0bd41af8004842308ac10891aaa8734f343158a30a79b4f3451c81ff113a388c51b94390c4e50dc4e48a01062a0eac6cf8f4ca87b0cac1a053cda87207fc44e8e23146e189c2cf827f143e18fc33084f3146a1b64a1e943713924f341d58a00a79b3bc442483fb09121c549e685c6a87b19dc41b87db0a0e0fec86f863b13923d2c500543ba86e0c52a1cc1ff113a388c51b89b306022724a1bc63b04763fd29a6c63b0b8909fe8ed827f25f5388e32c8637269a1a0a25dc4bb1c4550d633092faa8170764a0548e78d8a19842f541a98492239a014c1a90c7600a27ead05d1faa37ea82ed05d04ca098c834505da0ba099c84b4dd780ae016402e8dd6a86309847064847a5f6211c8ed542d8d6a155c8df40eb8a9a15440bc403f807e03aaa12c0490e711fce27a859708160b6c23787f28a2b46f42798514a82f13ec7eb47638c6a0a241cf839b0d5604643b186169e33169c78c53df821a04442a253c18ca2))) (q (ReplayFast.packedGroup 6 0x118c8f285df0b5217a27d6c4891f79177e93c8043232602f471e86c901ee02fc05b83fd0426407c2d38fc51cd611d47d684891cd10cc693c8043232602f471e86c9016e084c02f85df086e0cc480f8342820b0524082551196e22bdc1818b30a4df126c33784d48f9b49bc12c41c7838e1f32a87c10b252e05021b2c36524f141263648fb10b3e059c80f4fd1a0b241242ea90169f2b189c7ca4f658b32190469e453ba91e0a2431a85af28da1ba429d86bf08821aba7acc0cf08e53d562718686838738743378e3e837306e40e081bb038e3f420dccf550372070c7b24f559eb23d52a1cc58309c94cae144932aa6a305d492bc50102393fae0438feaa383075c1ca9350890f121c88ec47d0bf137663598dd8a1bb44f486785f7226906fe0df81c91ed9016e02c805b1f0d407e02f804128713c8688e901f21351e167f88ac089773c8472a429fa1ba3b8c14f90fa820b00cc06d829f020a06248e042d38dea12ec37b4159820605643c2408981120b4c92b50bb875618b417f822b21754b6e20592db05b5543635386ab0bd54bd697a8bdf0c463592a85c4fb02b6530aa84c6271095541e36385630ded54162aa9182a3d347a41ed550382b653daa80c3b308763be2a7fd4f729c33cdc77c549f89ea1b7478247a187661e84a7b52d58aaa50aa051c66101453bfea7082d09dfb07441f34ef59dfe3bf41e98ef4a147096476d82e9059140ee0ad84f520764b5217ad49f05ea428aa7ec11d1b8553ee36e8f4ca9f30c6c16454f787664b52a7acf1d29e7226c7b651cda6a247340bb54f183d64012a77ca310c3e28d2927d24f19912a460f781e7152153b661f861f188d53a6a748a3f0c3e2922a75c1d707cd53a6312861d1479539e9538cc9159e079c51a54e5946e28240f589a0a41b357c9068ae0a90f34ac2a154798d4e1ab4a3c4e2f9c5e1522a18c11902f94f5631493d49f07169c7c1531f8c564c7a9f6c2e1290d4f3631193cca5db099ca1846558c6219522d9c02127d9068e2d981a2a53b4a7438640038386000a349c5710d2547b615e91ec9fa7010c984444381fa110a473c08d25d9035e2d388e680e7035c0394dad80563f4a47ccdad11f12d3e3188b4ea9c7119403f51998c6646629e0c63127814aae04292aaa9c303c406e53498d664d22227c05f089d195e3188656a83b18e4a0e4f4b8c523d2a999c61f2665537e36085eaa7db00349f640b1838602c2926c329249925863158960a53b1e4494e419b81da066a6c7c5411b1d4a1e1cb80bb017a4fd4943810d1e91428e35290a2a9bb0bd412e536b8b2a4daa953d2a703d207bc55252a7a54e281aa6dc4f528ef218c99087f528ee14b29d6d3ad0d9d13be1ea84eea9b30bf4324867490e707ac43954d78b2a49f67f8927d05b5248e2a78922a8b30ecca6752938c6e51622b5d29322cd02ce2b580b2a9ab1b0493691af1fea0bdc887536ba6d646f2a69c715056d4c9e8799327255942263139088a9a307bc2bb425584aa0892a67c3211f9907563639357065e0f0c0ea51c582b647126becd7d0d994b2627a8fb50a5e047c96454cd82464802a65c5951f35531e1d786291085242e3f0890aa9070eb4a17543f875a210a9d2cfcd0f321f629b5d27d0b694a1609184cca2d7092485650d1881613cc09190d0a27f158c97d4ef78c524e9270fcef71c3d40361d7809722d60ada7c1c6610146186431a84fc9ee31b1c0844e618a4213742914e5f84764e1a470c0892509106602784188ecf3dc47308e5e81f303e4102421fa992087a32dc37506ee0bd4a41421f9f061b54a63821f0d52503c80690291765087ea638f830676087c35786370b96168c89f421f975e531c7c18b7715d2087c19d87670d5e196c5d8824911bf102c852465b95d244147ea93fb0b5219648d685ec843f047ca638f830daa087c9e4821b023e1b5410f8f1917660cec47088df201a1abc2f3943f000a4daca568367019a196c27a87710dce44dc5d6536b8436047c10f8f191766236c5d7500d975e13c446dc61f11b5087e9b5861b0c6e18c47d78baf176613c410f4f8386821a9c36b4e01a01a3e0c0a68e00a98f270ca648b99176a2ba418a8307298d53261be807aa98f2eac5bb879521ed47f61d48f04877b056c1d481e7076647f41de92d4a98b0c1c87354c388de45242fc51d782b64b5223fc4fb08fe121c29691d72379510ea218580a9831fd43f78863100606442bb51e9a3d20d42a40c633290152fe36e83211089133627984cca97b165435c86a095171b142b386670de5299e5458a69074a299a545c3ab074e2a2aa5dc3af075a2e7aa5cc3af07522e5a717c17702fa07642a14e2d9c5a38baa5bce6b1f593dc604a8e611ee20aac7c454b582ce46b2a59c00f004204b2a58c2f51fcd52be2058405166d52b609581291b851d9e0278766a7234e4436650098d8a1bda1f3c3e70ded3a0e8008e83054a4022a55cc6103de3132254c4a908e551de23e84830f6548e6170826328ed37de02680490365234e0458df680af015c13282d52471080e05b80c10405087e20588d2835306a410f8f9aa95304340bc54a79d2e121482152df808e4b7aa52d04b090a3a4aa51c167087d1d3e3a78346807b00f436b53d98a0213fc8c250038c6218d418c45658aca394a6f2cde5200637a4131900aa007099c1308de69bcb) (q (ReplayFast.packedGroup 6 0x22cc08f93f0978339bc49a891d0d6a1b3442d8809178244940ff4e6f9782246428d84ec90430ec431f837d11e6224c09a8f9b049220825e0cbc1126a247433680c901720194030805f11260df4460831b11e64e7c09a93a304ca21e2727c06500c6169c330927a97832f0449586c50cda0194031806100be035c2f691af0bde18fc49389750b26247435a93a322e635f413388c086b324ac362806500c624748b388530fb6393c47983590d5217ba727c6cb1cdd0d661ac87eb1c9d39be1a5837e9783155435986cd10a21e643f28e6f0c7e1bcc37c891d0d8e0ec44798893026a2f0483a4e758ae21482737c91d0b9a19b406480cb1cde19ac35986cd10b21c2442987db211207fc4499085116615447f883bf124d39be36585550de61b1c1bf4e698aa23fe4727cff1124d391628d89189a6b1ab41b2828d0741330635a86b711e9232e1d383a914f1105e20b8e3f11964512153c6ab0d4e1ab42f782a71f3920d6308861705e64dc23fec2f128f1105e20b91d51c69132e26584cf18d11f36330827e8eab07748e192148daf046c9dc46c99f4e17a641a8674890f190424386728a7b308c3aa8bfc88c7118c72244b3896606240c28f1a896739540c18e92890b410c7f981831e81118e727818f030639ba198d0551dc602b47a842d98f1e4f32109cfc720ae3b940568f5283434664a2a41659982332c2ab8cb682b302140458e7c82731abc02cc53d09664fca001c0430426118c001874124f2464c05e8e3d067a0cfc22e91b30d920cc4097837502724c2406a80bf016e4a5c1fe8465088a05642b881a10f9a1b5c31f85e90b5211d4242805921c21224759405989360b6493787d500b205940dd87fd205905960b287c3010e3fba242d113220e121476047fd9d12120481747cd8d92017c2d3932b06da1f3480f46d7866204bc001821308c6010c8c980bd1c7a0cfc93c86c902b21d0419e845d06ea04e498483fd017e02dc94b805f0dae17741b6901f07861f369af8dee8daf17a42d484752232442c2428ec482b3010c0019279232602f471e833f0d921b5c29041398d9202dc23290df20921b9c37886d72911000e109800300861f32001cfbd04260ce491b93030086017c001938d06ce0e7410d837d23260ff405d813902b1071e23787fc82b3086c36486f482731b242ee85e306da110403e852080f3529c8274003a4f21b247de92372796010c3648fbd04260ce473a86af09e2017c8c980b706da4c0c1fe837d0a4201f409c80031416316c6618aa91b26056c69a400380861b241988fbd246e084c23191b302b20ce473a86af09e2017c8c980b706da02ec05f8e6926060ff41be80030a4201f406a834b0272089c77a80791fa6466499d81c71d035444725c2ff060e2fa20e3d37d1d0e0eac0e38ac923062b7a0e3ce4b1b6e3a0424b81e7038e0ad2743ca791d0e274203ccfbd246e0cc498184632366000c14c80789ceb3ef49818331025e0ff41be8003097a010c8c980b70a4201f405d833900be39ac228817a82b33ef491b82130d923dd437a41398086408c98482990272000c7de821308c60ce491b9303066204bc02f91b324f2464c1fe834b0d9202dc05f8fad1cd60db43578079a7e601e472a8f3b02b21204799415987a63c7203cc0791d963a5c1e981491d6e39d401d818302b101e6056848100f13eb602f804304263ef491b833924f2464c05b80bb0d9239a42ee86f49cd30db47344ef58d92040408181071b863bd47d685e8a047118c86f86e71f7a4c0c109823b007e06d430d919902720ce4021805f24f2464c3f580b706ca31f48268a671e9940761838303149d04e698182270482019c7fd83fd00fa04e27d8ca0919b6330455381231d9311bc25f4ebb82464c1209cc6d310a621643ed877904d626ac591908514a9000e7de8463008646cc93c837d00064cec984863924ca1482001c043232603dc06a80bb016e3ef4231927906fa0ff48d98339246e4c0c198805f08ba1484364834b042615c403e8ebb0bba178c1b68441214204e481f8f1b1d2640dc8118fd90312000c80e8c2b294904e67a88103027239fc0a489a11316268c4c9862910e13aee364834b0bd23ec46e1930902020a6482a8f510273052405681391d920f4c75d4e699cd205fa7dec343064e49e22f2cf6d1f520f4c7cc43f78752527a1b6c6af06cb140427f802686b7312c66f83b319350cc6198927906da0d94a878342866349e4947927906620d6c0219193017a38f407b80bf016e0ff4231805f0bca177c10986c91f7a0fdca0d4fbd804e11d408d85a70d5d3eb62f1811b0a4201f40bb45e5a4f20cc41ad8043232602f471e86c901ee02dc1fe84630426017c7d685e50bc64a1c01384ff1f794a1e2318043232603dc05e8e3d1f5a179493c833106b60cfc1fe86c924ae3ef28e8cfb31f8a12247364fbda88211ec2ef4fad80be010c8c980b7017a38f493c833106b60cfc73586c9261939ae35494fc9cd3008c08d93da8bbf39aca5b8fad1cd10cc619881a1a4f20c9c93c8043232602f471e86c9016e017c1ba81a11b8604341a141a18086464c93c80bd1c7a1b2405d80b72606084c35783430236407c09684ff03424a1c9a9817e866349e40219193017a38f436483fd26060cc42ee83270686043c09691d10a410cc619892790086464c05e8e3d0d92) (ReplayFast.packedGroup 6 0xd6446c806500c2053c0aa84c500ea00bc1178eef067e3dda117c431118d01d69ce81ff11b2064435986cd10b21c2442a88b10302000403080750e261c7c3b4824b045e1cfc3a384a30862253c2b18fc68e8f0d6403280611dde0cfc7198f768e7f02e400487ac898b1acc94a424b81320eac31788b300ca01847dd85d508624f544a7895709ba1142117c0611cd905560ff88d903221acc366885d0f8222c40c0800100c20554117824b098a39b403a87130e3e021439f80990e560eac17083d8898b01847be424b86b222c419f807c845f0d64030802f0056395419f8e5a82ab236435986cd10a61f6c0aa80310a1d055646c86b30d9a21443f2800100ea1c4438987f70ed205543958877098a13cc2af851682ab0d6446c81910d661b3442e87c10192018417082d504960f641d5822f1efa0cfc9518eea805323640c886b30d9a21743e0885b0e8e216438488b10302000406380b900ca018402a800902a2055401680291ed2081493885850ae23edc7dc80e309323dcc38887130e361c7c3eb84d5089a189c04c94d91cce3fac0cd8f5a805323640c886b30d9a216c3a3815102aa00b442e87c1116206049ce8001018e02e4032806100be00640049227040a49c42b88fc508ce038c24b8f730e261c6c38f87d708361354014844d013239b2479c08b010e3d7246cc8d9273a146c46acf11018e02e4102835900c214841be91f31ed922c64588015001204b406380b903fa4e7446a81ff0a36220c463928511b123561ac819100c215c40f5852106fa47cc44188cf82463ba2462c3b10d8e0dea3c8c0a5035919ce00088c506b2031c05c80610f220814339837d23e6220c90d8f6c8ce719cc46c47918ce6146c46c4673918e0004462806300ca17b431f916710b21c2442988110f22393c36291b10bde25d42c988d5119e019402f85b5207a19ca477c61d22f92306359861d0c8235f2459c6db1085224e31d8ebe9117106c9c9487b876218fca02484d844e1932368c62b220515ee3158f6a894b0e94a7b43718c561b3a1acc359206a0dc445643d18fbe16547a7437186b2224c0c880c700c6018400a800907a207fc252857b07620dc444583b3111e4fe419491a921420d9c096932301d60afc44c861b11121b6c6c4457b818e018c030805f002a002444b91670af6214c42e87a30fb61f04368812d10fa4fe41d6888f02ee0f643cf81831bc253dc7ee884d1ead1b460ff889722ce214c3f787db0aa21b4437485910c3612f426e88a910e2220a368c5510aaa158c9648898894b0d640c880c70172078c0fe84a5112e15ee8b3885d0f8213341ed811f074a4fe444744a580c601841d8837111160ecc44793f9033242821e8c571206a14821acc3d106b2372408f806100be40d4031857b094a21ec1b886d090f70d6402f80610af612941e88dc9023e40d437791e30da3148466085630d9a4a544a7885111ee13cc09a909c8c070ca4991457b802a00241ac8dc9025a40d429085510aaa0f4408f889300c61ba487584dd0af60c9c7b8457b8192031c00c8009002e3304366929510a61f6c2bd86d126324f949b483cd0c061be2368c79f129d15ee063806500c6006400a86a50d52140c1f386f30bde4634840914287a340d4290903506b2372408f89590f3e1f7c40a8015001204b42a886d1044e1ba41e889870ec23fe44c191ab12f90f4630d903506b2372408f89590f3e1f8c3a487df0e2a1f7400a8009025a1544368833d0322018c2bd81b107a221ec7b8890090f70ec40c8903506b2372408f879f0fc61d243ec87e509e621ec00a8009025a0604030805f1c42018c700805506961af409a831d1b02374c0a88e630a2e3e2c6c280df03ca00ac04c84a320c90f466e4811f00c2017c0318e0106e2387c480834d1b0205441e888428da30d6481a81910192031c030805f00f646a448083cd122a0ecc70f457b812a186c11382c711de0eac18182b686b340d42bd8959206a15ec459811f0da204d41ac89008da3078c0a888c10e8515ee06380b903fa22cc0cc811f040a15440f1819101921b4435b86e90d9a23cc42d885d065246a41ce83a10e8e1f041d882bf06c605441ee8631026a15ea479c6b70d9a216c3a38151026a4e0c48246d19166047c1ac8cc10da223d246ec85311831f6c3cf48b3818e02e410293f923ca0d0c2c286a707cd224e81a85229043047c7da43598d8e478a0c8c3590322032405c806300be230418d937a86b30d643c8892a86b306441ac806500c63c821acc35911e60644030806306e21bb48f143598322018c85f88c083230d6449887911256247435c819103fe391449a88930d9a214c3ed8e69210a22ca0c8c91d06b224c43c8892b0ae2064449a84ed2052155449788c1242a4bec2cc8820832324748b3885b1012214c3ed835912622464065806500be00645e089270c6e23742e1846723321aa425e892f08ea50b42ba857d0db2188448f85551e9a4da445984f3032214225e0c91d22ce214c3ed8ff092a7187c76b435986b2230246ec3fb23790d6673783591cea07fa1accbc11cde24d448e86b50d9a214c3ed806300c2224c1bf90850d8e0c9c1bd88b30de6154431f86e90c3635f418088dd06b217344a94bc19cde24d448e86b50d9a214c3ed8bc10ac6247c49a86b5018e00542bf858511260dfc8429295055e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21743e082bb0c7e1bcc37a83b107b20c961818bad0c6a0a241dd861505fb16b42eb42bb8d1a1b6c64f86df1afa0abe1838b34850f09246cb424d8c6237aa107c6dd041e3132125c83f211108be40882da841f1b7436c8c670db6317c346820f18d608bc2a7824b0dd21d8431a8c691712494c226424b8dba2c3c0f186db0dba317c117854f041e31ac36c8c670dbe27a4a55876108a231a425e8870845f1b74546822f03ce27a2117c6e10dba083c63586df0db6317c1178c6106f21f042b186d918ce1a3494183db07624ca46348307161d08be2b88527041f1b741178c610db2319c36d8c5f0496153c1df820e84971b744f4822f295608046c8422f8dba1b6463386db18be15341178f79171108be36e86db18be158c89f86d918ce194c6349215076218fc370830307b21ef438493d4841f1b7463185710db2319c3b084cb09ca104c2058da483ff47ec2be41ed8002450c2ad828706c9072636290090de60ec431f838d0d3a17ea0e0c66122190696a1181b4832306f46be835705ca126c07392d282ab158c50841438db64602099c001025643b208ac115028104c67168dba81970f8c0a140c98d1a1a5c90040c789e63c1205cc23b0c76420a045c46f06b901d623e84891dbd019627994be80c704d42ef40618aae0ea48e2405f875240ea02ac321048a0ee41a840298da64c7c429401782464b6a00ac4f30f8900262a986e88003002402f80b9019200a4000831300c60d647ea833f277a01540988d7480130054014800100c6017c05c80c906263f5400b8009047e032c063806524e2162c9cc8466802b017c05c80c900520004189806306b23f5419f93bd00aa06448a382ff00e9000602a80c9000200a4063876b002a022c0998f1d00c2017ca794133867e0d62045c06300be00668038df104c6405a00ac19100aa07bc0ff81e7011618e4032805f003200540048ebf025a48c426e851b08ce397c20d4001811618e402a802900020644031805f01964994345858d1aea079c75f88b6811701540148359019202e4031805f06363f54045833f277a04c415d8d748263018402f8149029e3772071cd75031e4e82065c0550052064406380b900c6017c0ff820503de35d2045c06300be00a406480b906363f5402a83590322186c31d8635067e4ef4045897b060e01d2045c02906b2018c02f80c901720c6c7ea833f044e00040c880cb060e252c4c0859701164c6c4c340cb80be032401480b90636018c9de805500eb018402f8e1d02963e6202ac0290322032c06480b900c6017c00c8009002e015444f807510ce3f54113823f057e18e431a88a9114a11d41838bc721f217dc862408b8032002428d888a80eb01d402a889f0322031c05c80190012225c04581ff040a13b42ab86e91132153c20d887d09e6102c1d681eb0c563634778408b912a146c03ac35906fe015444f88ad03220abc44786dd074a225c35a837080e318ac7a6405580aa07fc1ac80290322032406380b900ca018c030889700e215542ab889900ea22b4829921506fa0f34450808b11120c4c17f8f8081170ca400a80090e0a18ec901812c80eb225c0c883590052018c030805f0d96459c1bf885d064e0abc36387c1111e0dec1d283b107b24b1c17d888904763f52038c05509da148202ac8950a36225c45686b50d9a214c3ed91e706b2225428d88ad0322225c35a86cd10ba1f04014837f064e018c0308e5f1112231496340299106231c0148055029219cc46c88dd00e9015601488c7026204cc09a88d90d6a022c33988d500ea214c42888b10aa201c402a84f3099a052c09288d102aa070410793ed0ede069443a86ff085e1ba407183810192019402f8017063e0e141a38e11052e18d46fc41c180ca017c6b78d730b0a144c6bb41a585c24c749f641558ce600a4468819111b201c403a885110a621743e088c7026a133409284f302621ad402a83db07ba1b841d282d5041e09343b78325108a166c43a86fe81c7166c422408b918e236408f84cc80eb1b348b386b312a901c646c86cb0a4200a4063806500c601d4938858300e20534807822f202901d601480750ae22364339800103220194031805f011605240f2814d1c0a038c2898955121607b2071c05f00c600a4045814d1c12078c4588551019602e400c8e0b0dd2038c703847508e618d42a0845a81c702e4031805f0032002423e84811c06217c6da408b805201d445885510ae2236433983590002064403181c9045e092c0a5815520263c2c071833f0dd2400430d802f1ee61c4438d87c70fae13540d290111f4604cc04541a58196032405c8063003223e423a9019200619bc805408b81160f9439586b305fa19246be41558302032c03180190b0a42dc7958199034a3f8c75281c1020e36b4388848126220554858424b80c6017c6f385851c1508be71b802883db3ed42ae87f90f921dcc21984f70a1507260c080cb00ca018c02f801921523814807814b0b0a3c9c8558199034a07247ef8ea1020e36b42408711214e4c440aac4730a52058a03ac06500c6017c03a8155092e126470290ab029a1614807415580ca018c02f8e092152053425190130b0a42da03ac0c700ca018c938858300ea053480784a3202901d6032806300be382c2518e04805321e433988d100c2017c6ee8191005207bc0f281ed03c6) (ReplayFast.packedGroup 6 0x1acc2ca921685c703ac0408c63175e341467f83a70d661b3a15dc3a92691083e17886e90c6a4dc435f852283ef44ec89a852b1fe50556939950881d7189c3158d028103083c04081550d7e07dc07582bb23b648542b1892306ce428429c88bf07310aee37086d903ee329c1d882bb19fa083c040815501d6248c55a81eb07b61efc40482e325aa4bea171c20f0db207dc15d8cfd078630541d881550d7e020407580b3194e1a6434686e10de219646839345156a07ac8f4824916750aee36c81f7041e0f0c60a83c701d602042b1854d25a205046748a171ff204d468084130816360a075c155010203ac90a85630a3d07de0aa902903ee055435f8081041e0ca40759323073a0e6c8ed8763073107de0aa80eb2429055636c82e301020d440fb8d070d8a19640aa41f786a21b641718d0f194e0204346835d0aaa158c67e82bb1a0207dc7fc88050a9e50ac55a42bb88160aea1aec6d905c6343c653820f0d2e4b1460a916110a621643ed87790a12047c1ae8d010652193438282271766173c59d435d823e083c36f884d261d0d4604083510ac614721a8c35d0d8a0d421aec2e30db2343c6538081041e341c8ff885b0192202408f835d0aaa158c67e942b0aee2ad40f1921086bb03ac28e8081041e153437b86f90d4a1a9c2a1908107350d662058d0485c70b8c28e435181d61bda192c00106ca436c01342e58a9a158c35486a30a86182409b42e3810215342b1820f0ec21ba407583670c0a1be215dc6df0d2a447c8ff42af8d5e0646000836a81d7083c1e383c301d645bc0a28d8682ab04dc28e40eb81d6083c1e186cb06fe3682075c191041e0f141e180eb0d461b1435f86ed04ba342c60c8d11167e0eec1248307062a3652075c191041e0f0c1d886990d1a1b840758c191a222cfc18383d90f761e741a882410492035c68540eb8322083c0aa8b3d01d6198413f896d1a060c545da840b05fe104c6ce40eb967a083c1e18c1703220ca41e383b10d321a343708d0904920d448f4879b0f3a28643ab87bb03de4b1c0758bb482ab02040c8820f07860ec434c868d0dc20abc4ea89ad060e0f643dd87bd0f3a1c241a88f95049205540e08a14855f020410783c307621b7c37082af060e0f643dd87bd0f3a1c2415d82e3181e4d3c89f42e38762020434c868d06a23f341248ce319ce158ca1a42bb8dc20ec418383d90f7a1c247ca40eb8102083c37086350b5e055c0b9817501d62abc0f3812303290abe0008081041e04f419482af05f60c0c57484e70b5e08e4119817524ce0db2157c20f07862bf41d886990dc20f643dd879d1f9a2cca145c66112d9064610783c307621b6434c86e1194e30546868ce916760c1c1ec87bb0f3a3f3450b41378ac61bca065d2af03d9020636d86d919e604dc67a8631019602046768c9f0d1a1b7c3708deb0d0640a417d84bd19ee0de48df87c10aaa4b641ec41378db6327c065813725f6064436d86d919e60c9410741918db6032c09b91db076219b40408ced193e1b7c37083d90f7a1c249b28678826f1b6c67b868d0d9a21743e086db193e24f449d86dd0dbe1b8409b8cf1166a0c1c1ec83df1b3e06441a5824921d2365a09bc66d01961b6c64f86d919e6083c4b68bad06060c546cf40cb8db6327c36c8cf3041e18fc330865319e233d40658cf7026e0f0c15740cb8db61b640658cf2826f04dc36d86d919e6194c67a866119e2199431f808119da327c10782bb0176074c0ec82e305120a2c5d6831902d60c0c6c581eb15590b8e1cf820e85770204264428b8db6083c19782ae826f1b6c36c8cf30ca633d431f9215057633da040c6db0db233cc09b86bf19ee0204065c63f0ca60aec67a4081826e1a9c36d86d919e6083c04083c505160e6a040c0010db61b64679820f026e1a8c1dd8bad193e1afc67b86c7181a1b146788ce10d4e15c449e893b127e1a3436f86e106b209441ae86f90ad2034c06a838106060b8c15d86cd06ae0b941db864710a621743e1878b0f821d7c1ef83850c660e6c6778081049e3b841158da70196365a1c2c6df0dc21844309872308e609bc01182b3028e025c2448d83026a07d21c0c00106b21b6c49f835d0df215a406981370d8a1b64679820f0d460eec5d68cf10d8e303467a86311d7e2d3c7aa8aad010203bc59a8249012e35ea1aec00106b21b6c36c8cf3041e04dc35183bb175a327c35f8cf7127e1a3437083b1078e0b8c0698cf509c618c41ae868686b31b6c36c8cf3041e04dc35183bb175a327c35f8cf7017e159c37c83b105c633d4189865485c71a3437092f0826f1b6c36c8cf3041e0b8c09b856711710b8e1e282878cca1bd209bc6db06b233dc1438136855f303459a86df0d2a0c1c2f48f9a850f1b6c36c8cf30cc233c481a837d181a2cd48cf8286826f000436d838119ea0d6467b893f25f6476c2b480d301aa1b6c10783c3181a0ec46708c9f055e1b6c64f893d12761b6434c868d0dbe1b841ec87bb0f7a1e74384835306a219d433c813705c6126c3988b350f6a0924327438180021b6c64f86d919e624fc10786990d1a1b8432986311e864a2c59a83b107860f1c6788c0d01a609247aa835105f610ea1acc0010db6327c36c8cf3127e083c34686e106b233d432986311e860ec41e380d31eaa0d7617d870686b31b6c64f86d919e6083c34686e10d9a)) (q (ReplayFast.packedGroup 6 0x33bc64f862b074a210c3ee83688393046404581c904ee0a0488a855503ee1fcc653428188160a046558ca71bb232920e3c59708de13d420581c71fe21f143ef838b25190a061d284f5081618ac04082e308de165c3f98c230502155440788150c7e1bcc3f688230d624ed42ff838b0f2d0b8e0408f6b1a0d0a06237853c84ef022c32982770d8a169c9e0870d04f3463c1c285f284ef0724205862b04ee32949b58c9c84ef04640fbc3a5081618ac99041c98232022c0408d05194613d41d281c91a0218842378fc92306155488a8cff0d66166495b85d2839334141d284f50ca618c40e48cff222a4f04386855508d20ec429691650501072635981c90ca613d48ff88530f461f6c3f78e39090614b42aa86f30d461b1c5a78db1182107261d280810d9d04660458c6318d6317c27a840b0232057e46d8c668233317c71c87e110b647fc8b08c6517da1b142d393c101b70c9c1c286ae8117046406d808b08160daa045c08b01b6025406d811920f2022c0fb8081081613d40aecef1074a329a06dc11920f2022c0fb8d01077233bc23784f51a0625144a180812a1221247e4918324e6208c3e8870902b605740af855521b22ac497d8cff0c7e072417185f904f209dc67c859d12d615642468f95081a036c91441f798ce318c62f8095881611bc3f984a10a79022e08c808b03ee025420582f906d733cc1b58c2285f3046404581f7012a41e41c082f887071adc368438181020e944248843102a21542058c2305b610b468742f989ea236c6534095a0f234046518d0319de11bc27a8081074a3f24424884310c6460c0ab815b0fa21f74404855515620b8c67c8fb51ce6123408f81e3012a06b2171c001128e1b148868a8b0dee0be48ae81f925e613a407882d6841f0004362910d15161bdc31f82f9250245720fbcc6718c6317c0a1c4f511b5022e83c808b0816050c67b824f19e1050e27a843111b6341a045ccef1a023414681808b19fd0466075814303ee083c171840b023210ba1b5c8170fc20da67f88ce082330b8c205814303ee1afc0ab84f51c721f643f6852f0aaa4bec90a93f503ae046408d817b0d5e18041a8cebf0a3d0b8e07582e3028607dc0ab8cef1a060ee4040884b22e24c843f68555038a4bec23e944485c7050c0fb8351041f1afca1a85a702c2076443286ae83ef083c07581f708160b8c6788d0b07120b6c34786d085c7102c7a3881510b20e248ff8cf683ef07dc1c182e283ef03ac6318c6b259a31920a1c1430d5207dc1c283690cc23e0ca6f4369828607dc1c2836906a203ac27883e508160dac68483d10a0d0dae2058351010210f41b5436983ee050c1c283811ef20da21b5ccf105c2327a1b4c36b23b61cbc1aec02117790d4621d8c6283ef07dc107d44101ae463c7c141f7828603ac10786a909e2104c1b486e70706102c7f9838506ba184467a83511cf607da1c2c6a527e6016445c4383810210d46774369828603ac10784f105c6102c1b480811de10da607583a5194632ac9668ca4841f0e14631414382861b9c10783830b4e028c8c78368870703ac219840b07060eec67a43838866102c0758383085f10bc678438388660e0c20580eb26410e0e27a8143041e10cc21d840b082610f42348ff3070638e486787d90c1a1fb49e292fa887b102c075841303ee50e42bf8e3922721f7c26788151e8e33ea21dc40b01d60efe1df8c5e8867083c63183e58772328c67f8d03010254243cc8b37206a3be41be8c1087730e94651420f82861b9c10786c50b4e198405186f5070f463c2f9420f828603ac209843b08163fcc21983b908160f940ad820f070d10ee0408cef18c610d66828d0319fe4d246818d0507522ac42a88cf9099e50b467243b99a220ee4684435d86ba10ce67b8cf107731acc368435d88163fcc89a852b070a056c1ae4387956615442728cfb099e44e21aec40b0102083c5598ca50aa20e94a6d8cfa841f02047a382e1102a32ac42c91fe8287083c8c7835d272a11cc1fc814306d31afc357866125660da48ed414381d602040a18c5f19de33c42058f4710263de41dc8bac828703ac219814308160e1c1ddc3bb1a110e1e20580eb1ef20e1a0a1c0eb1a063de40a18bae886703ac1f28c628863102c1dd435d841e463ca2080eb041e0d746778cf1081610be9b58ce086bb0d74075841305c6102c7f990cf07ca0e0c99043e588160efe63283bb9e8e0e2669c881685c73de4171435d8c0e1ba2107c20f06ba0e0673b8f7901020e0473b838901d6102c0408e390fbe1f7440a8f4718ca2ec41dcc3a710850e1e1c3839f0102498c8d28bb104562ce21cfc3a7074a2e621c3cb89189a0eac1c3438981d6318c5d78d030287328c1d3808127d2202c41b88630fc213d49ea863f25f61554672814308fa46f21c3c08124c631921aec20f1ef239dc2098081070203ac17185f5010213d420590cf03ee3fcc89a846b070a0e241c591210de2186489e85930b5a0b7c90b843d226617441ae83e4870b102c632936b18b90b861d29262841f083c17091db06d7181437442e1841e3de41b5808105c20e0662f8cef19ea33c45d6840b074e498a170c2e106d71b1433086f485c3104c17184fd0bea102c890913503ee4294235846d05c21ba4302913d0b0e44cc2ea843506bb1f2c3274351810231a46888d09070e) (q (ReplayFast.packedGroup 6 0x4fe432682bf26a60dfa04ec09d03da32a4651836b0a4507b604e8ca90a46328c04589fb086207b45cc840b08661f7c40a907d164107b64fd8ca3081610cc3ef881503da308c6534433a2a62a6a218cca30c4a3274279840b1fe2236c3ef8ca7102a4ac42dd8b9904562c82217c1eb089910b61838f9487cb0ca41e3940b242903ae09a8f6c813b027404580eb14322adc675812303ce0eb43cf87e30e921d740ca815702a24d5c09a8c1681d7027407586250102102c21681f710c6210c3f0881307c910b6291809d01d6102c0458625010210b41d6943f10261f740f69117237a33a20f6c32903d910b6291808b0652102c55584f3237a236c3ef8ab5102a07b629d859305b503ae5588a1301d60eb4040880b0f722cdc0e4c30702bf0eb40f383de813b147c04585230392104c04e840b19d63afc194816b1432057c31e81ed182e0514475415f929a057a04ec09d0a4507b61e193530c0a476a04ec09d039207b475f861b0102218c42187e11026102c1f2d1bd175641f459941ed80024ac4045832902d62eec09e85511d7e186c04088630fc207b42b18567086607e406991e71e9107b6040808b1d7e186c95792b1027a48540f683b1086613cc778942f295d057e95892af1a1a02540af8cf4813b022c35f8329085a022c194816b075607242098145013a2eac5bb842f13850276045832902d605140e492b107ca0004958808b065205ac5dd813d0aa210c42aa85630ace10cc0fc80d309e61af47a4809d023e06c428481570fb21fb43f2852f0a2e04d4507443181164abc958813d03da10cc2798431086b236c50b443399d202546704431882610be09a840b1f650f9660582fd01f507260458d0307ca339404586bf065207242168c108393022c5098bbb1d7e186c2069215076202040e4918687cb0eac5d783290d7e0f94216c3c306fa526c9ab43e599ca284c194816b255e2eec6088145026a0f94206c001128e15442aa85630ace33bc0fc8eb887cb4ac4680894703da4e5c677846f1f810efe1d68950873f0dfc9fc438b8aae15aa0fbd33915360ebc5cc415f8ac607b2045c08b073e057c04581f70a46147c89f865307150eee0f59030873f153428f438b8d7e02cc2b186f7222a062c0eb81770a0247320c5c56323b2483c2a3415f83ee148c045854f02be0eec1df838b0a9e22fc0c5839f081a020442187dd1fe2327467483e516650e2e000808b02be07dc29183bb0a9e0efc45f839f010218c476e928b0c56103442188130fba0e2c87994af1e8d1036315808112922eaa1f2c22b05fe04621dfc8bf0102328c67c8baf0ec234043118b372576284a1ddc0010a9e1afc05985631d0a0e0437b84210f9e075c2b2915d0a8e13fc96743b985e23d0a1c7c54f0ec10e2e7f88ce68713102c9b543818ca6158c09b82e526521a943638b4f063a47621b4c5950d72258a01ac0350a8d07de0af808103ee0da465480eb074a210c3ee8ff119d50da60af852303ee022c1b485630aaa0204312838110861f7440588031fe244946714381874a0dae17c8ca086d3022c0af852303ee0da4040862525f618fc1b5880b106e0e048448ca08703022c0af852303ee4bec31f836906d6189404088490fa2212c93988430fba48541d8840b1de2143c278869f071e055c2a5854508d2153c830883d03062aba1b5c625074a0e7c1d48ca11536102c2a786e90c6a329c2cb85b5107242221b4c54d06d248541d886250102212c939932d09e21a7c89691d886d30e941cf86e9193a18d420584f32666329a0fbc52302be022c0408d03194603ac1d2880b100607dc2aa8563224a33e20fbc081074a03ac68188430fba54243cc92150762339450984f303ee533c60842e388161b4434786911ffe434a0afcc6302be0b8c0458c4d263e20741b48c61161e0e041b5928f17d90e0698f88030aaa50ac62e8a8d09e6153c46d876118cd0dae97d91150c7e532c6324369a27e194c6338c5d05fb13cc46d415f85c6318c0458c6902be318417cc40b0c4a1c944018837224a1284844415f881618942b18c5d09e646f43ef88151e8e3194a1a815e85c7318c0148c6a85b309248f442a38d4e1aac1958f430e5e2d3a14bc5991ff90a4e14b8f0305e21bd20c5c62d0c3e2eca0c3c55703163ed48fb87d9030e49fa0c5c18b29824eea08cc11923550a061d992e683ef41dc9f741c9860e2cda0aed0f304560bfc08cc2d91031036e1788293070a4d52045c1190116072406d81f702ba327c1d28cf304ef102c88b415d881618ac04084f5012a05720fbcc5f012a319a06dc40b0c561afc329863103ee3d0c97d83b103be09e413782f1079a0efc06d880f102e0e2493987e1193e0e941c6869f0a0d036e16d859301b618420e4ccef18c6328c27a83a5039244540fb8555230634020e4cc6319460e9467784f519fe0724680859904ee541497d427788de18841d28081229d072667f8cef0ca64bec13c826f1db6072435c8ce48393194c97d85550d7e3d0c0ef83b10c62318c65183a509ea020413b828103920e342c987a90c221fd498b42818aaa13d418f837d06ee04bc67285170fce1f6c284811f23c909e68bd82fd169d09de1d88c6319460e940408c11079a0c8417881c90b262d3a0fbc70d0cb21b142d382792781072641782a30f4a11a41c6826f22f5046608c80810392) (ReplayFast.packedGroup 6 0x1aac195832d11f3108c915489989ea3f5a3b1c76311322a8243ec87d14aa0eac52748f791ee29cc1d58aa291ef0eb41d78ba291eb0cdc9a848eb874e314a46ec341069204ac21e48d982660d1a46ac133087a0d0a468d2090bd9231e46383ab074a2dca463cbeb074e2dd2462c15b276d22de19488b7235122e61758688916f0d8c1cd48b186820d0c87e8f3e8a170cac28548ada7a207522fac3210be922a635a86b71841225e04b8896908b153442247698ed20b2a422c6a3108922962b191c10ded228607892e8913f2e84668827518a922661d78ba0912f048c72a48958ad605b42b183e6911f223c1d283ab1729223e5d383a718b1222e36e86d9192d22263118d8891074eb434b850690fb0ebc1d68ae690f30c8429948778a9a38ba34dc3a704ea3bc434d845290eb0ea41d38a4e90cf0e941d58b9090bf09d4489484d89ae17aa39cc82d0e7206d23dac7b50839211e36e86d91725072e2b181370a9a0d940e5854286674624199837a908b1aa42b19487026d20fe39c8ee68e6b4c9439a86f2907b0b3c16580ef061920e671280370cc611ca324c6c707864d4c76d8648905f043c096482d809201340da48278b3e46bc1f4935a844b0d7c11247f98d8e17cc3fc86f4902f1b7436c8c568ff30bdc1bd47f78792197c13d47f58db636123ebca490c46273a3e8c63b26f11dbe35186ab0d52196c0858141019a076c3b747cba2b22bd23e4c0bd01a213aa001c0030b8d1f1e2c685908f7b1664a8547b59dfe172a3d6c1690e351ea614882e724751e963ed850e8f2f4c943414773a64a119a3b7c5a504b2522a3b6cacd03ce07ac5194769a5d20b32058c1890161008636393530e9600822b2c6c7079615923b1c3ab075a29c23afc4f3265d1d762b686f68eaf2e841d38c548e8f0f4434546df94ce1b7c1d483af170d1cfe0128011047d183636e860c8e571d0423347259c5e04342a4471f875a519a001c00308cd1c6e26c84e101a5179e21b85030bcd1c468bb84668a8f0eac5c7450189fe140423a81cd0a8d1c1e0088dee8dff462485046fb8d0602fc43346df875a299a34fc6e70b121a0a347c6e70d0919ce21c85ec8cab0eb4a7843a38c5e4032197c4f31d61008619783c3258a0dec2b4918902820e8c01091948c9f189c4594649865e0e748c4837a8c8f0f0c6ef417182e2495a306c6d9191d0dde08583768c130eb44054607821a04b2302c2631bb914ce13a853286d726b409a8b3282274b141e1836b0226428206dc6530c62036c7a146019a3e43ca2e7d1150b9e1c322ffc56f07cd17d613a882684f3056c27d82788a6711bc27d815b254a14ca13cd1491f41036e06d82788be73c5c37a45e98cc23e7a2eac555076240222e9d4191e19174636284d70d5d173e0ef936f079916d62c892f307cd167636286610df5166e761911b091244222c6c0bf019e07f2098c1311b7e11f42448dbc8ad74fd40bf85658ad21bda0d2c1a5036514ee331853a8abb0f24a19455b876607bc8ce94ce8ab309d4387454b87ce508437b454181de0c6a29ec11506f514ee26d81f901a603c403e441b87de106a295c1d7271d14a6a12807c8a1b033c335450ba9660d1a27bc179295243f432640a781de029a276c595012e42ea045c08b0a3d00060008d3486db00041b6436580020d92274c0011cd50b4e00082d289cf0004a4944e380024f6226dc00122b9135e0008dc289970004a5644c5800220b2249c001092512860008e228937000442344998002514a24bc001208910060008400891b00049d3446d8002504a22dc00127ad10860008420887b0004849443b8002136a21ac00126bd108e00090d6881b00046d143d18002108a09fc001027d07e600081f8849f00048c240d38002034a0fbc00109ad009e000802683ab00048b1412f8ca60a24127409d8c724a72045c12f13f6022c04e8ca303ee10ec54d8123193a13cc28487df102a18ac205800112361afca39849106520f94a5a80d31e8e138c21e8ca4825f04bc045809d03ee103431580010d7e51cc09e849107ca034c2718329296a10f40ea8ce7141a2aac2ca812303ce0eb420585b5102e1d6c3f081950a1a055c27884f523b233820eac0010d7e51cc09e849107ca034c2718329296a10f422d846d0aaa158c1e8837d03a90f4620583d1205210d21e8cfc3237a0f44609446d86524bec31f865308d9120640e8f9a88db0eb420584350246079c8de87df0fc62054414875d032a055c1d0826f18863d1c683443589e610d222dc389156510f632c925f251e4c4a097c08b013a07dc2068ab11426048c0f3812f19c910ce412881c825f1e7c3f1874902a204bc09a836b1821103621d800119ca251c2f886bf09220f945098421081a30441be8cba83ef027404581f7194610ec54d89fb081618ac64e936b194a4454386855507863f0c5fd424f84f21bca0fbc09d011610cc21d808103ee286c4ca83ad0c56210c9178a0c83ef10cc04e808b03ee18ac040886310861d6c3f08855049e0d6455c812303ce14340ca84f109ea055c8ec8cf6849f102c9c841f78dc607dc1d688bf157215342058aad049e38e455987df1a3220546118ab4887715442f88761034510ce68284331562284c9428ce48867341404e855101021d8445f8801175e0eac9508ce488632024739436b86521afc1e1876c83db)))) (q (q (ReplayFast.packedGroup 6 0xc0449a8f9091270c4c365837f1186116c01186cb06fe1e348658b2291131b2c1bf893308b6008c365837f196e1e34865471f9ff6224c1894717846e4d02304c30117350c4e03286b70d9a215436c86cb06fe3fec18983830c1253a44cd943f1405182635b86cd10ba1f04428879910b21c2440f88530db21c7c38b861d0c120c1c7d3815f0cea2b4c31f86c5026e2a8c562940127f118263048a5c8e3f1adc36688530fb62a8409189468e2f1adc36688530e3e2b5a2edd04d13410f5e53081fb16390c4e38b86b71112517c30e838306263fec35b86cd10a21f9442c8709103e214c3f783a5162e24447d38c8d07ae176a444c6cb06fe4fe408f83831ff61adc36688530fb61e7c4a5471787060c4c03286b70d9a214c3ed86cb06fe1b6431086cf074a32449fc811f0f3e349a189cffb00ca1adc3668859103e214c36c838319a62ca430e8fa7199e0c4c40543d78ac6083a189c9290aa21adc36688590e12214c3ed83d706261d5c10782710ad2158c2c282d686271b2c1bf831327f10f5e36593870627047c4a341f3859e4a7c16840658d96019429140c98dbe01ce49d832923524fe459c933c80cb1b2c1bf806514522c3c31b86b70d9a214c22280c903e615c426e926525824894a0193fb07ae474c18993e1206603540778e2703763b0c0a680730e2e1d9438f81f483e71b2c1bf86b70d9a214c36c8201206607cc0f381eb1392188c30441f38db207cc0f78889131907ce36c888914dd0326365837f00ca11145148b0f0c6e032426e926525824894a0193fb06260f5c8e993e101de40cc7138ec30376053401581f3012e2702064c0650d960dfc5148b0f0d6e1b6445a80c9141a270431186ce81931b2c1bf820120661adc366885303d2261c5cf8623019122d631b86d9116a29a448086230d9e1b7c841834323722ce611e8606961f08ec5874b378c423d32514c0650c6e2c824a2c3a507562b9242fc37f1cae08ec72f845b1aa23fe401281ab28390e364d4885f134901961c18065071a1d8c36c8a28871b019435b86cb07061b3442987db0db20dfc1c68ffb128a250c514c6211df525168d493f9117e08e408f854d025a043485083b11f6a2b14514889f875a2ee2185c2650615220e905821b06cd0e3635b86cd10a61f6c5508a03071a364c65e84498a9a22fa1c6c6cb06fe0804498903280cb1b2c1c186d906fe019459a838d08921d5c36c8ebf0c363bea224c6b70d961b3442987db1aa20ca49fc91412372047c30d81731b123ed45e4438d8d6e1b3442e87c110a61e8c03789450892220c5c88b172756320a032c6b70d960e0c36688530fb61e8c1bf8b35166e1d5c62a889f06420e341d8870d196201946674b379aa20ca49fc91b9023e05cc7da8cbc966b18e4590cebf1ff52c3e9c3834123520caca0e80470f262bb631c80bd062251e41654ad595aa28f40fd8c8e95d307bc9c140c9824603244054ab980de205c4be86ce956f1b4456a4ab58da2323a558c6230c3a2e9a557c64d28f20d1a441c85f0766456c5e844499396215c4f8407f80fe112471345c58c5e1014441448d9cae18ec2e286ab09192ab698f8b7e87af0f5c7d24791828a1edc3ca923e891b4f9c24641cf828a1edc3ca80bb039e1e4253dc3ad074a29ea532c3ad07562992551c99b157e2a84a2c8a92950f2a9c0f78ad092632a1c95492411989234e74289308ab70e942ad48a5874a53fa065d06b01951ff635388a48bfb153c2fe43ed87da466a2d9cf310941056601185b2810f021c0ac439387261ff2229c6dd238906a636c8452805f00bc91c40e18d7606a202ec05d11a5015e070805683f70e940fd4a9f8c42530a273c09109cd0cde19b9494953718d4a31445b88b6237254bd4ed0c4a187461e4a8da9ce187c54392a92482493a543caa1133607bc5654a6794fa07a45ff4a1ba2124444223911a8eeb013c3ba43d78f2a0f5c3c64a1187560e944df498193020eb41d28990941b264c1d789c093d329f41d78b74930f52ec54f42a98b2e0aa24c1cbeb075229f24c0c9930752279a154c4f30552254a4bec97b174a0e9c62b497b87560e945c9491d923a2e941d78aa4923b0eac1d68a748bb71b8c4888bf118e2176c48e820e92eb0eb41d28a9492db03247a6495592aa3d32452c6ad114a47624b5c3ef22ed258e669860915ad23b642e87c110b21c2418188ed27a90d561908354920f12bc23345db98da27b448384f3026a176c10743998d8a0d9c850900907321bd2206c3c7078a10324acc56308a2255e77e86f692ab1b7434686970db22a54a6689f488470cfc21193ae92a30e9c4d4494f95c62bac9ee8aec90eb21d452983af15c91b5e37386af021e1b5a4a6c4f50f89000e0fb800292971adc36688530fb6142494a84f1263234524a1c94315260eb462a4949a5de1aba4a3c79f19612516037875692870e941d48aa0927f05b41f3493d8d8a0db249dc2370a15247e362891e926b008c3c649318ac62a2c886866909b50fce01283f303a924be011847492572a1c56e8a77154e215c54b4927847a1042491c06d0d5d247e33485ea923b1554a0b44ad895a12bc379491b96f6141a48cc6b50d6e3092185c2d5061501962cc80648f4b1e9442949159c8e39c46dc8fca9217166423785f490cf1b7436c8b1a8eaf219c3ab49058d9e22a635988a89203) (q (ReplayFast.packedGroup 6 0x21743e0806b140e26dc02a89cd05fe4b1c1d883b313ea46a444188b706ce428417387b721690156032806b140e26dc35b86cd10ba1f0442987a30d960dfc02a899f075a03244fa83b3094a4e0c1ec815b29ce0c1c515844914910326032806b0d960dfc9fc811f1a2e288a02ac29911461adc366885d0f8221443cc88530fde1e8c0c080c913ea0e9419083b3094a4e0c2ec891300aa0d4c1ec870b048609f408383050f021e0c4709245246a1d9409d816303ea11ac8a840c98d6e1b3442991a904764c7c51e406b8d6e1b3442e87c100ca1b2c1bf806b0192247407381c907620ecc0d1807303f5068e0d18a9525fe2e4a0fdc6cb06fe46a49fc836703cb013471441c9913e0f6452f82ff14e9039e03580650d6e1b3442987db154a421465a40c980d61adc366885d0f82214c03286cb06fe032407381a303922c3c98f8ad4839325d40e483b303f60f641838adc83932a540e48c9683472c6c0fd8a5e81cf032403586b700ca1b2c1bf91a927f208ec11c812d021a42841d8889f156d032603586b70d9a214c3ed80650d960dfc55281230a1e0fec8f580c880d71adc366885d0f820194365837f01ce01ac0d1820f12f607941228211062a08341d98b93192e0bfc3148d9b0d9d091635b86cd10ba1f0412292ad258e07bc1d98c86848b2e4c5748bd483cb25ec35b86cd10ba1f0458d81e5076608448ad8b5a841f1b2c1bf806b0346039c35b86cd10ba1f04032806f065246a444193f92372084408f87b702e60c5410783ab048a083417f9372848b4a545a8420fa52a2f2a106d2c717ca0f620f2caf316da2c6c181942683471b2c1bf80650d6e1b34429885d0f82039c03581a30f16200498f8b6317b60bfc96383b10766176c64741a392f60eac0d18bda80d71adc36688530fb61b2c1bf889300ca039c59a806b0d6e1b3442e87c110aa41e41c18b631ac622cc1838d411df608341ec406b8d960dfc03286b70d9a2cd437180e7074a21743e088590ef20e0c5b1897712e625e46b18c8f060e21c48d493f903ca134426182270466047c0998d3b04da48041f08243048a01ac27c9228841b0ec4301860c81cf1adc03286cb06fe2cb41068ba5041e039c18a8cdb060218a46cd8f4c81cf2e9407382110c5e2ae2108c6371d7d083e4be832923524fe48dc811f02e64a5465f420d80ca1adc36688530fb61b2c1bf88930d6e039e366885301934c7c668406580ca03244e980e7137a188c36c85d281cf019406489d30da621544d386d90d960dfc07389e30c3a0834a1f898e841b1b4c42c8709060e187433a863f1182277c438802913ba18ec75f831313b6134c4ea40e780ca03244e986cb06fe039c4c783ad041a2c3c4ee420d8db2187c7a640e780ca0324365885f00522772064c0650192039c1068a65041d083603280c901ce27a436c821116e9039e06480650d960dfc10683d701ce0c54488840e8bb746a41b382271e71103ea628b8281cf188436c80e70db2103c2e9c3ab1e99103e3698aad10a50f5e36c8ae3075608463118f4c841b032403286cb06fe2bec5ba820d180e0c5449d420d95f62dd431186d904223004073c6372282231c7a640c98d960dfc06486430d960dfc03280c901ce0834107c6d9166d083637183ad14f6174c54140e781920194365837f0da6214c40880e72352260ca3340e7844e08ec8d58c0081931b2c1bf80c90c76395c8f5845b081e0832064c0e70da6216438488530fde019406485db152e0f5c0148c3f11f60c1c43888c1097a30ec469820f18521554a0b8c1e87af1b2c1bf83d68bb71b2c1bf86391d7e18841ebc6d310b6202442987db0db200a46188f4d29a20e942aa8bf101964fe44108c2881931b2c582861f0b2e0322073c0650d960dfc36980e710a630043ed889281cf165c30f86cb01934c6c1139387023e4b6a032c6d900ca039c06488b507ae176c30e904d0c3a1adc366885d0f822164384901d131626344608675258e21ec4ce45db8fae176a1ebc6b70d9a215436c89931412531c4e04313a1be3fd4a62845511a103261eb80e706261adc365837f116a0324a2f47758b0a443238fc1e9173d0f5e073831300ca1adc366885d0f82214c3d186cb06fe22d438f80731256079c0fd83d7255a2e5238fc0e700ca22d441986b70db22ac4367464586fe190e11d8e5f0eea47aa1c6c1e7150d039e18980650d960dfc3c888890e3e24d418a94c503021adc366885d0f8221643848885071a22044d2806f0756113418193d522ae15c41ec80e70c8a190c1db8e18929718ec4a3cebf0a411c7e444879100ca1b2c1bf89ab0e3e0c544e0893b8602439a49ac63b164122263c8831300ca1b2c1bf8a091372222418a89cf12230bfc873488994121adc366885d0f82214c3d1863b047646a497189f68f230194365837f1112244438f8315298a1e420f2c3b703ca0f723c8cffb1112244438f8065062a1544365837f0f22439c7d28303126704d457549298606439a488c065111222d47fd855112220c54365837f125124b617f8bc292531e448738fa505fe04d45e149118db22bd43e58d88916b0c4c35b86cd10a61f6c365837f1127397c8f5811f07f6143a444c31300ca1adc3668859103e1b2c1bf871f062a22244498fa70d9622d42918927039e439c7d28301118704d45cd48b5996624b45d1813508b6) (ReplayFast.packedGroup 6 0xfdc6614b6d99160ecc61c4b63875a0e9454c4b51912a476254dcd8515364182439c4cf10e506766aa8d451a5229040ce8c40850f0a3c39782868e9b1cbc3a686f4967f33541ab8cd8967b1b9483087c1089a2e5c1d98b8496772ea45cb89d1170a29e41de8bce93d327a46aa48fb86b623ea59ccaa914160d8466c4ae995d21be259bd2890ded11ae8e4846a966b05ec0eb81d90ded2ba639782f1079a00947ac49e593f20ecc4f24a9b95d227422d7c3290c9a16bc0cf908a951f2a6c023908a92c33f9c37949379b8e3c3c6f4814b1ec123b63158d5291c74d1c7a644a98952164241ac4bb1e3d1bae1f788e2819f1ab4353883507d61ff42399361019e0f9a2ebc6eb0bae1842392c1110a9a1c9235ace6108cd1ace3638f7123964ea2349c6b50d661a4c4b08d22916f16c492e46578c62194c32b80db0d0e1a8c9fe8b4e903715bc994465781b612a432b44c18bae11cc37c80cf09811dc62b790708eaf206c425468d83de22da0e5ce850395171636986df1182215442186db0dba245462888ed1719053e346814e89bf198436281c129621bd2217c6dd0db624545c68c51151e10bc63c43799aa618a45e843198d9e3bec3598bf280731dc401c92f308a1036e32980db0de5053e460875729f627c462a8bf119222e4435b9161060636241bc885325061b6c34b87c10fb6078c63d83d90b8a142422885630762022c0a7846509be1be418c8d708d1b23043ab89370d1a1b4249bd299126d1d5e44782e30ead2c8665e8ccf19a61b6c9a443258ac615344bc832496371b3436788530d2e1f6c2844a6f8d8a169c92e48b783ce29ba459c8b3116d27a65208c411926156c694497792ee27a45d442238192088c587d33d11c252a24f4c97713d12386066829128d91d8e36686cf10a620cc3b188e111ed2c1e2798a28910322044c14ae983ce29e2551caa322bd04c643881310296177a56ac14d1f512b4e3b3814b1b652ae65208d4519262b6447f8cd495470b8c4a1497592ea2932440ccdd075a2b7a3c8c8810f22373254acaa315292ac670984ab0d05284e2058a128c5b18b43128bd68e4b4f7c98387248f8f1f1c12848b3916618944e54aad82ce469c19a40a5814a069241fc58f107d029605280bb02fd2a8e1d383ab18b52a5e0638d3293bf275c4ef94d713b92a565cb83a517512a1688b8d6894f7337c1d28c9a94eb189c3158d6694cb3b2c897848922410c66176831891d323a44b34a29874a4cba506c2cf03561ba24f4c3ad14f126f6715912f0896449a4c3d4610595195e351865693071d7c69849798a9a4b424bbc3af07562aa24bacc4b026a34ca4b9c6270c5628fa035c06b1419195e31886570c2125263db926b073924f68d58de31ad109e652589a3144e28bc4fc8a4104f2274249dd3311e0916ee20585ba926b1b6c36e8c8092571b6c36e8c7a922b1b6c36e8c7e922735b495c8d66922329345708d4d23ba326a47dcc4b15c2353481d8c9a91d738ec23348e19022378a46acde3148123467da8d429197359c1ab8d6a9183189c315862f17b922de45989ce916b35a41ab8d64916718a43168a3e915b43ec85c8261210d228e46e82330472235244fc8cb29722a6244dc12902560cec24986ae91271c1411d88898d564d32442d2cb0ded0ba6174800488c7118c4a0441988322dba440cef329e9038e07193bc90f738fc2448e3090e339446cc8f3c90db410c718814d1f651dbe2cf876e90bf171c65685a50b4604ca1a8c63706a120868e4811c8faf160c68d479191363772277c9bb09de2c2a3c1c1350ecd118e231826312291e069ac8688881f133c20742a59ede3dfc1528e5c8dff472437f47658cc238923a7c04f105d1a0634090408e1728f44b08a2a8cf32b7c64c903b1a9519d62208ed88ce3013c3034643823e0cec4a4460d8c8219d2301c13d06520db22fbcead1d9e17dc76945db8c7a41022e9c2a51b69151e35486a51159143e54591ac89f3161c70992fa89df04d45a544d3826a310225ad1c308d7077437b441988de2d5202fcad91926310402f8d44881f503433c42978f3e13cc35e8321052d03862cc864101c1081e1a08343009a081a1fcc2ed0cd50f860f486dd075221b21ebc6dd23f90e4e0278def083101de03b849a87070924700436182460d5e2ca92da86a7153c7b140358aca1b1c2a683530ac604dc01a84b508ea062c011817686a70f0ca8343138d8e04da182cad702b6350a16fc6b30d6a32ca13eca7b1305091653289e884231b647a6420f8a9e05cc89b420d81220234167420b9f6a38e408f83fb0e9d01c603883a50a8d07ee1d992e10bb1041e371810683eb1a9c196889483c3167c49e41c986c22ff40f082df0415068e3538f0307261bd20b1c15906ca3a44160836d07f2009a09dd2c717a1041e26784ef06ad039e36c8597242d03261d0946d295101c64758b9e80d70eb41d5898c80cb0eb4537405580ca01545838c0513c21b4c42e87c100d62e0495681ef01f630d2035c06500aa27845838c050da621743e086cb06fe03245fa86dd074a01ac542815f060e311c5878071187901ae0328055180a03245fa83a50dba2784369885d0f82216c40488530d9603ec61a81ef1e9a15f41ef8671188e217c03540c980ca015436988530d960dfc8d4823b00d74c7c61e405580ca1b2c1bf86b70d9a))) (q (ReplayFast.packedGroup 6 0x92415245bb913e21e20aec055166e4bd42ac815d050115165cb8ba886b7435411388c125f21d8c5dc85450dba212440a8b1306b616ec6b34b1396d62d9ca6b8b4a8ec723044548da10ec52b865898c9b18960c845704b1397da2ea466c8c5b162633725f6d34b060e21cc59e45018a022aa21adc315060e2fa41ad8b3c97b30c1c6cd487990f22bda217c42f16e12e5e6048cd91972316c19086bb0b2a4c54879415d85fe05740f58dc5264e32520aecc8b02ba3572140c6df170a2e5c53c8ba905022f625b6cb6716962c7c27986dd265d23e624988f88ab329e417f85588e1f1c3c54048fb80aa219c5b78b3115ee188c47d4a8980aa302466c8cdf1f4e3372439c055166e4d2c5d6920d03d62db4a4145019752316c66f83010dba0e8a1adcbe910e60d6c64d85011abd21ce183887317b230e45fe8d5882bb35640ae8d54918b10a48b5481b8ca6093434193fb244a03f4833881a8ab32a64544855915bd21e65aa8b6f14c62d2c5858879163d17866028c98880b18dca0f85e104b61012299c93515922b0c54c8adb15122b7c27a846f0d722fb2202cbb305fe029c2028321180a215ca708532880b30646178c49080a2312602cd4b17f635a2053cc9517f2320464c824908de025c84a80a71d452ece53b8af691f72dbc5858b1f04ea2eca1b4c935198633545988ba91812336465c8c5b19be13ec1158368845f22a436686cf10a61a54117892a87ef0fdc3c4cd4d11f64e246af43f787ee2ea4314806087ef1e241838a770c520fdc59eca99289a2a221fbc629126a1b7c1fb8849167a063ca694a77970a2f8c5cb8a7917f62f3a3c4cb5f14c62bdc58f95110c523712217cb6f16d62bdc58f95110f11018649a8cc3155232e462d8ccd267e01821c5c6df0d9a21743e0842f0d9e189c317838b17ae2e9c0f58a7697fb092404b8e9e97f7056c4524bf5860235f229bc5370de52fce212852097db16642fa4beb86fe0d0a5f4c62f0c4e2fa25c8cb910c5e189c4e74b918d9a214c3ed862f0c4e2f0c8428a76828b470c0ee814496270c043c449059aae43cc5eb424b849639ca43ac875120a1b6c36e8b12871718bc5e18bcd07162f5a525c0552696225a505c93517211df661c877d184d225e59b8a9510c61f845058b37112e24421decc9901f6292c56f83bd1a952d8e5b18aa90752316a5c3c66128ae0704a028285170d2f9664c80fb14965164698418b95161b140c54bdd88160c845e5c6bd09e6165c3e24bc1966e302465c8c5b198633740e3c6bd038d2e465c88cd4972732645258cdd1a6231242ad8d5c89bf137c06b418b8ac615340c594eb20110de6316837896e7539c320876c912b22d444a81ae96a31b6c36e89ec969f34bc30f924295c3326c5f4835b1daa35b249ec9351275244e49e8912916f1c1ca5988b6831b24d466a8c931ac231045e08d6526621aec190818c8fbb2f7466a43f787ee2d8c3ee8c5a87ef24d41fb8842949b1b8c31288d48fbb2dcc55446eb8dd617221fbc7dd149a0fdc54dc79f15850fde1fb879f1a3929363cf8c7691ab24d46b58d331936359c62588d509e62e4a46acae119360d6c62591d71a99017e66a8bdd00bd1ec649a8ab9234623543d88c9519b22b6c47f8d469223337c5708a4d03ce244250dd2d71085282e5058b5080ff4444884807f1435279666e8adf1932352c47f8a4a87732e041dc86a4912f1b7c5d68a9b109627943cc889694172aa40918a0a930b1f3c335495792ae1142485d36312164cc428487df0fb220549398bcb178107d62a8834303ea4ee24b0c3a1169e0e6a1acc40506b114ce2998c948d4b194c4b08f428a8b325463b94d7192500e62b1854d00721514352898497bf325456d8d472a0631121b4c32106d12f7664983b318812f4666a8d65192631047578bde9797102c5c44bc1978231025e4cd6519262b646208d4517be21e4694453395b634b46a3853317c52f066b28c9310ae2f7a034d23d00d12ef636d86dd18a12ee666a8cd929ae32e25dac3850c2d2ec630b86110cca37e24c2c54d0ac62ec24b3c6c7110a0dd2049c9851176245c478809312cd0fae41c83eb006d2ece5b18f0910952ec645a85b4975f2114742836c911b223443f8e491121050e64c8143190107fe5208c411aaa324c6b384cf076607bc1d281fe94f7291c4fc82e188160b82472ca7b11ca35324a6c93519aa302466c8c5b1986102c2ca86bb064225325d6ca9520c22cf41ad48d5949a2354523450d8a1a282a5d5c1dd07cd2e6673c8f011ca92e36864848d00dd255e2b18199171a255a5c9c3210f5652f2485c9351752302466c8c5b267e330c66e86bb12152d463cf8cb892bb158c4ae86ad0d4e2d425c4c5b91b9616546b44b4f872e1bb430c492f88161582280c6dd25cd0e061c081cd1cc211420e6c5630a9a1634280818b0a8624bc0e646a38d462d3a4bbc97717522aa46048cb918b6330c43c8cdc916b16144ab489783ce22d2286cba9112e2aa20a2c1450df2033428644d389a634a245aca891586516454c4487890e2cfa411c8bf0c7206ac1684487a6fa22d45c48597074a202c4258a85106e208c24394749723324c99883a51e092e3635291d897130d5c64a4b878ad20f32542d26315092cde36e86d91931109e2138b36970345e490986f496ff02f45bbc3cd0be527a64f48cd496e7) (q (ReplayFast.packedGroup 6 0x1cb410540298072017ca1b82d920f200a448c888b0d9a1b3c429885101f60ea43688c90805300e402f943705b241e4159802905c60aa2014c305042200a2182c6b70d9e1b7436c8ab485c314dc37442b380be0acc01c42bb8d8a169c31a86610382028c212940500b20e1a159cb8700a90aa615483a915962a0c55f899b099e1adc1908135237e175474542a999062fc454989f122c207a4218885a852f2b64694832f14810a065af8b4b14c60b845aa41898d5613a207dcad715820aa456e405f80721b140c491150e1a19641dc8df503be52c478c84a1079a0bac02f85cf11f61a3c34485eb0bda543495f87190d523f5487e8e2e80bf1c3488a81df079a0bac36283b91e3201546fa84a10762155432c86df0ac6017c07d91cf2662440404540fb8cf203ea0c4c039052e0aec16c88fb0312156466f418991f64d2c59b86df050215641808aa91812316c65c8cdd0dca0c8413a84f30f1e1eac1c882b303120f5a170c55708a50b6626f80388577137c02a42a38c52189457842978072137c02a934b0316225a0fdc31515ee2dbc58f8a632a222d5413a815b1fc900a60148c3c830b16640ad8a9e82bb43642198fa681cf057458b40cf89ea259201cc0e70072033c02a8c2709e62cdc5b18645265e3102067c03901ce07ec067805516c6191408b818507661f7465c82fd19b9045e63b8c9905fa324a067c055019e112499882970a9a191446d8116852f015459b8b6f16d62c2c58f8a6316622d542cc832102b61a843d584a483f7039c02a80cf166e2d8c01c82a30c8a2d3c070880b103a20dc54481fb188a312462583070c1907ee02a8b3716c607ec64c8c9b0c3a0a5a151c0cf166e2dbc5b58b0b163e2d2c5b88599064213cc4774117822e324a053cb71014e26ea0fdcb4f1016210c3cd87b9103a204c54481fb12250a5e59b8c951932326c3ab8fa681c30384649424784b64354a1e422f84920d3456d948319b103866b28d671ac231043ee80e0830f165c1238480830b033c19081850dba102c315932f1ed613cc696418596ce35845c482d919a9039e01c863517e6039a0c1c9351532320463b8c931916326c2ab8625030e24f491081832919055627a84f31575039e0738039028f18d400440e781ce051c1178185022e2d8c0679331126a293446a8155188a0b84604415596c624d4190840b242e165466c815517bd09f61d99482845f039c5b18935028e32546498203881615ea0e2cb4907122da20bec6dd16c2297415d8b6482bb2c64a6b8b1081cf057436e88a9028e0614073827d06e230ec9a48c3e81cf06140ae814702fa039a0c2c0390c6a0614374417d8dba22a4551837081cf05740a380390c6a1ba40c2894311521b34429885d0f461f0436e8b2101ce0ecc25283d9060a056c1838a5c82bb22a40a3815d0da22fc20aec147007218d4374815d02fa0616329869e82fb2a8c315822e82bb24ac4a18c7b18aa31c46468a9309ea0c6491784cd26922edc24187f1192214b40e286530aaa060c9a186f8828f00e411d90c8823309246d741179a8a2d9c56c8d6118822fec66a40e79a7e2b1415d8d42819f033c61386b91889033e35d86bd1a59024e5c28be3178a2f9c20586bb09e6039a01cc093019e00e402a88fb02ba151201cc0cf0dbe024c01c86ad0d4e3ebc151831506fe045c1ad8e8d1625045e1bf88c10dbe22a46d086ce819f024c01c87fd019e015444f89770b762ecc2a682ff0456046427640cf80721ff436f809305460c541bf80cf06d22ecc49488d4819f024c01c82a30ffa0ef2053cb5f163e0f84531409380721ab43538faf065a024c0538227019e01540be8ff90aa606140a381170eb9061619e851d120237d448188bb122e080c724417d80aa2b8421740cf814e089c04986df00720cb435582a328ca18cc5d8824f08e20fdc454838a814f024c01c86ab2192503c47d8055014e047c2ac8296814f0dfc1a4409380721ff405380550126292c4808522814f033c97c80390672089c19687fd02fa0a8c0c283a310ea22a418a86df014d0e8e45483150dbe029c2eb40cf80721ff436f80cf00aa1f4c9b180930b7625dc48083a3080a14ca3e9c039019e1ff452540cf8d5618cc06794808f174d2c63e893a82bb05745e8454599aa2cc462d86dd0a890a5e02a8b371812336465c8c5b052e33722f0c23711f10a0602a8b370501156643985588baf189c3178af48a9b01546248cdd0bc22b7a01cc521007214061bf88b0877b230436f822e830b24d40e68185074729dc5d44185926a073418a8be90a020bfc59e8eb31fd206145d641cdaa222bdc1d18a62814f029c36688510f32073431386cf17b22ef20e6cba7172a2f8477c8b82814f1b7c0538e250c7e18bc3678bf51229029e36688530f1609bc77b89151fb500e61bf8beb023e46842eb80390c6e109402a89770b762cec3e983bd05fe153487493ff039a09d40538a98839b3aa40e690c68a9b438c75981cd88de2b2201cca4b1d0a158c422854d039a00e49ef85910e0e117c12785c68baf18cc21286330b420dfc5f58341009a2ec4383882f1072175c6158ae8833b06746a28c9302b62b625dcd0071efa05346fd44ed992a2a642768c5a9713355456c81eb19a921e6115887917112b2604b8ac8913f227c5e44b97849211bc04b8ea290f343cca3a4763826a) (ReplayFast.packedGroup 6 0x1fc9a0816b027a15440a285f10ec21cfc8dc824b025604cc8cd81991c5208641cd86ef078a10ec2c84145805201fc75f8551029e0ca49a08227027a057495782bf046609c431a82c30742502402a8157004e063408f833f2662067c0f286c50289079659f94c51195067e5b78b67125e2d520c6c1ed1d7d0576014807f1d7e15440a78329268204f487e873f0c7a092c0958133233638a40c8821704320e6c4b081990dde12a20a7c029065201fc9a0823b029e3fe431b8551103645020a7c029065201fc9f3814f027a092c09481330926057436283f30d5d05762908029065201fc9a0824b067e05ac911823b062a4f9c0a78883027a154475f86330b8201549be933d249a067c0c6839b07620f140f2815d26f6392c90390911f2207dc13e824512e9079657b8b711b0a2cc20c6c291236e02f417991930df24dec2aa818d161506861d582b126164b1a067c6670ce503261f8829480ff00a4194824b0192079415482bd067e033c3628281050606841ce852100520f1c38383290d8a25ac09e8a8b00fe07dc2cd407f811646b403f42818c7608ec2cf810f0dd5092e1cf802883cb033c01483290496032414081e505533544014428180520aa46a8424b819e00a4326802911060aa4125821501ae0ca4140933c855300a444186c50652167c11b86af01ae4cf44708440825f0a24351812e852f3b344508416852b4c9430a428191c213da13ecbe304922e120aec05519b2057466f424b86520e84a3684f6848f0c5457b8a632a22025c75e422f9b2e367c1328d78839b105c233808a82bb3374604815d021b33742378cc2819f00a4194813d06fe46a49fc80c9019e043414182bf05721a2c0d0839d078e10ec38d8524834300a41bf93f923520134303410d80520dfc8d4832927f2032410a804d1c522c3c31b86530b0206848c58682819f00a41bf93f90f2a0ca406482472352033c11d8289057241e402a937d21ce3e9484d84ef12ea08bc9bb40cf80520dfc8d4832927f2032410a804d1c522c3c2d0882f00520dfc8d493f9065203240268e29042a2c3c12583150f2a047c11382470d620684273810d073a1bb42c08723017e16348c9937b019e0732122c30121c23acc24490e4839b2d5436d81cc819f033c5c88b1b048a01ac1c188f6819f033c900424b809a3d140d0420b84321eba0ffcdf72771062e39f94710ee50566332866301a5053e1958716826f102c5e54061846608e419c836c8053148409b81ff00c2062c0a7802900c2153c09b88bf1d7e07fc0ac878d06fe257402a934106860b0c08f8fa521ce2cfc465830709dd07fe0148061038f18d4901414f8052252c09bc14f00c204dc0e341f58d7a145209bc061029e1b1433081370a41071e0c58520829f053c29041c58c66480a0a7c02900c2153c1bf895d038a091c1a189570a461374129831526f6053ca8884ef1f21053e1bf8061005225741a1852312ae137475f80550c66053a0e2c7b729221e320c6c9bb16aa3ae45a541438c4e23b208bc1c516c9041e405879b1df103861d287a0817309f45b34093874a041c6414061817201842e7824b00aa0384030894d18fa045c4f493311451018605c8061222a1c3432c8569079a0bac8e7852280c302e401485f101c2092c02a8061038e0074048800b011a3ca44ad88af1206500c478823f0f050186125802900aa0dfc05c80e1028617c40c6936300c2091c012873f052a4d0418f86a7012651cc43c822b08ee203c82f820b0f3209d45f241c7849600a402a837f017203842f888dd044e43f40e3811f1215071e2a881f500920692070c02906fe02e412580550c6e3afc474845b004a008c00888f90a4d02e61258055017203845c989e92662236a070c0b904960154070814397823352070c24b00aa02e40a1942901c2262448b944f1205038612580e1017200a475f863d0d8a01541bf88a3028b16a41f986af054e10dc1f483592211050e63e8b1f038e2d9a070c0b9049601545a78c7d01c225340ff88e502860e942058a8481c302e41bf8029048e092c02a8ebf028a18f47d284ef12ea03845e0830721ce102c1619109098e41b205cc52106fe092c05c8281023e015454a878a85030dfc0149387047a07d213ecb6b163e0e9410142778c56189c5b2424b8052092c3b085510a41092e26f852106fe00a475f86330c6a0c540a783691d02439a108cd41249628f2105cc95163e2fe46408c99049211bc84c419d9d8e0a4a0c1d17728e20d1a051c63f0495018659b8b6b16162c7c5b78b5508322bdc35d859909ea17d202fc301175100e61d283ad14a500a601c805f0052445438681df079a18e405e830f05e21da2014c05f007200a40308183014650dc08b83a915862b6417e8ade830700a4030805f007250dc0518b37030609dc53a82968307260c6b240a38d8a18d433082e1014503ee66a875f197101860148b630072017c01480fb03064cc449a8789286e0674312884b00c20a043f68307167a082c13e815b0ef9060ea1b818284172d5413e8c2e81f7017c01c82bb031600a45b180fa838f2dbc5858b4b038e2d5207dc03900be0aec01480fb04162cdca1488811086165c40982da841700e43628b3500be0aec5458477286e00a46b28ad91a8a056c23784b51482134c7ae40fba6622cdca148c991902236c649863b0476))))) (q (q (q (ReplayFast.packedGroup 6 0x17c01b8707006a466c2f192332809017e2d3805f0d5d01fe014804f006e047c363832701ce01fc0cc907902160ec40c2895516da2cdc07d8a97060e0512085c6c706f6042c44241998c76167c3a785c880ff00a403f80e6830b2a8c5b140e78052013c01b832701ae1484383803523361fac0cc404f806e00a43638327009e013419f812d040e044432d404f806e52cc02780e704b2428c05e830c81cf00a40278037064e039c2908159a9661b1c01a8293116e18ec41e40e7805201fe0e080370e0e0c9c31a86c70a4215943748425061215fc8cd837b0de651ec0ac82cb01de0b3a027c029006e52cc0df8037009e01fc9a386df0e0e047c290872503f501fe01486c7006e013c088832702160dec9aa810f23420c5436f94b30e0e168414d8281029e51a4290874108a201fa027c037234204b4020804f029e039c123404f806e1c1c096804f030a4d1c01486df023e148401a81fb98fa25b449d41e583ce07ac25341c18122023405b80c329f1062e1fe883105910616a32824f2901045e14d8fd51179016e00e801f0b6100de014805b26a600da08ac01b003e140a05cc6590bd502c631b9264806f00dc290405f8382016473b4037806e4e1c1138029064e017c38282bb006a148c0588639216502c683c8c7d04222d8c55c8b9d13c9017e9c3805f21fa1cfc01b80b90052140c01a85630381017e02d80370eca00a42d986c7270e0d2c97c8035166a4d1c63e83150dbe04540fd89110a1a017c7f68ebd1e6a43140589186822b4d1c63e86df1e9900de2909387044e02e402d80290d8e0c9c01b81150472061401a8523022e51cc31c8e61066a106c298411798fa41e41088116830b1aa431a84251769045608a8029270e00dc87e873f017200d42814115806e00a42b29387022a0c4c74285230cca07dc0c5930308a104569c38037017203fe87e873f0a0500de01486c701721aa42b28115270e13c402d83270e0a00dc01a81e50c6e48ac7fc8e610d161a0c263858b05f618fc07f83b10dbe1e440c28f1326c627944d18a27145e27e43de8a46830b281c4c98a0513fe06144f341e580b602e49c38029064e1c1436386a90aca045401b8035166a4be43fc83b103ca4d1c63e86df1e9a2444286805f230d00dea328e25233200dc33184e30e450856354832727520bd412c4199806a0a0a0bec3fd055101fe01486c700fd02e601483270d8e085410e8521033200a419386c70d5e164c02d8845270e089c10c80b90b4e1fec545847502fa091445f857f2229091663e907904222d8c95a8ab884232a8c7a6417d8a42157411385650a4643f411f826b0282002c02183b103ee0a0c88a86590b0a1a2417d86df0f2209e43858f1321ba03262058a02817300a43639387044e148419386af108a06642c9805b01921fdc125824501721a4c3668853102205f431585b682fb31f47a6862104222ada064c52100520c9c36386af108a06649c38219052a089c59a821d0a46164c02d8245019231f483c8f4d0f61032611c91e50d8e086419386af0b5a18d407f80c902fa09b4154d1b305990a5601486c70dbe1cfc2d8807f8cae01fa141c6c70b8a02e655c933111b6279203fc8c10b8a244449a8ab90f622ce453d80b91016017c03f87b902bd0a065278aeb134a4a1457b418387de060a10ec0290d8e0c9c1f781990305085610e91e506be085213ec0bb271509ee3e4926084db0ff4450846684d71b1c442837a849716b432984c122f509163718b632636250a10ac27b0427178c9cd41e598fa1b7c47181fa837f4e6c6d5827a8333148401483270d8e1abc2d0803500520c9c36386af0b461fac9c385bf0b7a148c0cc8e6125ee4c94298419980524e1c19386c70d5e16f407f83c9047a168c2d087050fd6016c0cc919308f202dc05f824f0cd6079463e86df11c641fc4f2419980520c9c9c386c70d5e16f407f85bf0a4608f42b2817b0b4a1fac1a1817da392410408e8aad08cd03fe36381a70ded021e14d89a480b700a402d935707861b1c043806d0ded021e014832700b60f0c36391e50dfe0dec32485e30de9016e0148327068e0854363829300520c9c0cc8705068e085411c8091048a0d943548285057e0ae411391ed05321b1c1a585210a4615c42b28c2d0dd2410415d8445166a045412683850afe096404386110426016c3318159037e0cd406a80ff093e019c26391d1066205f41258b6314ea1ec2125c6d31546216442a877904da09ac16a87c30e621f543ff84d50c9e157a0bec27701ce045e5b187b081cf09dc073811715461b7494c817c848b02440cc8029064e0d1c11c86c70d5e0644305824505ca1482122c02923ca1b1c19381e58dea2cd4410419980521b1c19381990c920f0c9ab918906f61d2c0cfc5a7124616720ccc4fd00521b1c19381990d524e1c10a8df90e5e033429e41998d8e1abc763874c831b06b41cb86f482c7122423e8e9a80ff29e41158ad880e7133c4dc402980520ca409e807f00e64d040b9854f05820e8410b8df706da0d94748860f02c501ce039852082d70eb4973415d91ea009a039c02900e60aa411c807f0ac625e41bf812d27f1053e18a8fd4828b461c07d413385fe3bb2039c0290652140409982a9047600a41bf8072826700a4154823d046e01fc09e83250a41017e725805e80ff14840a780290652) (ReplayFast.packedGroup 6 0x1ea0ccc98525f5062e5cc8db7088e06162598fd9096639fc783417f8aae34f20bdc8450ffa0db20b1c6db0aae202c46440a1809202820afcd9f0ea105063148f2327ed04263e586290c3a2bca049c327012647940ac823300f5024e193809302be0d1487e8109240a38f41ba80cd0281024e193807b23ca04ac094809282bf52cc0acc1591b560ddc084415986ea0dcca4e8308828b395425d82ab1e5d0446204811082731b7436c89f4822f104c20b411188521ae48de85150fbe155440f81110de5045627986b90f89044e8d286950d2e3ffc2dc41118c7e3f82086c46904de185a085c28b170d03ee2038a1280bf1b1402f40e78442068a06dc23b0919034e089800281730f9400140b19776000a048c627203501fe27b817a80b7002c03f40018652452c0b98001055d015e36e86d918e500a6016805680471b2c00140218d56168c2d288d8802f4fec34340038a42008c01480170d8e0c9c2a88ebf0aca157400183c326ae191c9a992c5280a0ccc0ab816f04de259c2aa863f0cc2178c2ee802109e207b47b180b10c861f7c3ec88290fda036c2978c431a95000e01486c7064e000c02d823904662ebc001801700b615441388023151600a42ae8565064e10d416b801b003e1cec19f85031ee2178c3ba405b802e000c2f88023151600a42ae8565038207e421a845103ee148a001c003004600a400b8ebf0aa21b1c02d80910e7e43f431e91150ac6140c2b58df724a1016e75f85510d8e0c9c1a083470256016c31e870d222a0d7c05c85ab099616a4046858508d9016e2ae86c70b4e198402f86af06260d7414740038046005c75f855100521b1c19393e70b3e18ec36b805b046e1704073833f01a61fac2ae85651ee2000c29140d39d0a0782001c59f022a179c001405b802e3afc31980290d8e18ec5c0832727ce008c2cf86d70fd60d041a382550a46108c9d78e8507d9008e0148017064e008c1e1935726a605bc76d826a804700a400b805b0046034c29087f71c7a1b1c19385510aca17c47fc873f21fa082c07d833f0d6503ee2a8873b03fe029429f84208047148407d80d300b600a400b86c7064e154475f863d047208cc138802302520cfc7b88dab12cd008e2a8873b0366042c2b580230236082a085c84506d903ee290805b046e08ec00b80290d8e0c9c9f385511d7e15942de86af0dae039c19f83090429039e052873b0139034e0148649002e00a402d80910a4102960ff81a500920292048c6c7064e3afc31a863321fa0244095833f01274c2408440918aca1544363873b03fe15ac2b183130cca14ea02dc0290c92005c0148327068e1b1c02d80e7012222fc31c8a0d0a9e0a4c1ae819c8123148404880d300b600a40e08327068e1b1c2b288450626541c4b586af0a460f2427f81f7264a1cac228409181a6039c0148327068e047c83c80fb012241e463e8f4d0da6214c3ed85091f6a1a4436888d1012632f207dc0170052016c07380fb0d52034c19383470d8e25ac0e081290aca06740a0818b0ff20f2421a85670de6148c25c890681f700a419386c701a6039c1a3811f068241e404880b18da602c442940e7802e016c31a894681a7016c24680168123282c24388ca80b7016c290407f818201fa02dc01700520c9c363855101a602443b080e71d0a016c08a86ae81cf034c00b8029064e0d1c363809112d615443fb94730aca04a421081f9066a158c0bf81b10a460ff435a40db9a523514a0b8d648123034c0148565002e3afc193834702560c5403f80db0c7901fe04880b701860314894807e81b73afc1938347025604a41a0819101b61b1c189950706da118411240db8aca0c9c1a3812902821b1c09581910d5e3afc0bf835d050e0e1430c86650cc64e6c1bd86f1107e136a069c0290d8e005c75f8633170218dc18a8565064e0d1c0958129068205043fc83c906be4e140e580d31136124c1f685c681a702dc03fd19300fd02c63ed8642814f024403f409d89260db203fc08d022d00de813901704c2401a01ac191016e0c6c7e7401780521b1c1938037002e19241e193570e0e46241bd819f0272148200bc03700521b1c1938035002e013419f812d105e081c00d81110ede494404e865a802f00a401a87f7006e0c9ca59801704b248cc38640178a4200d403f80a70c7200dc01a870700521b1ca3983270aca0c2403f838123361abc537859308e60dec1d893c923421c1c8bb91150aaa19641c0811f0a4639848e782fb10021b7c63e9187002e02c4069822b10d61fcc5d240d3a10e058c83d40b199a23b2465e4017965226ac00b8a54814f069c88a407f805200d401b86c7064e15941c094730fee01fc45b8edd049a036c18880d280ff00d401486c70aca00dc193830906f60ec41c0870723361abc2d081591ff2164c08f86df0c6e0e04291857f01621bcc17d85cb0c7e0fec03f93632662279428387df105217e42fd810d014e09d44e88bcf11fe29e2053c46f190101fe78982df0f4a1b32027c7d7082d00d601b80290d8e013c03f804d105e164c2d3859f044e148401a824480ff00a402780370e0e047c363832700fe039c0cc807b06be042c83c8139030a25540538b3701f62a5c3728863060e1d443e087e128ba057c54d4139806a50148cd85e28217169c7c181390b39039e2908029064e1b1c027807f09fa)) (q (ReplayFast.packedGroup 6 0xdfc00780f300fa167c06881a080fb03cc1bf8087001e1b0405a90bd067236a428f86c100fa022c54581a681ef0b0c18a40b581e6021c1a3832d0c9a0dfc00786c10a3e154444a408786fe003c05a80d10b3e021a068c3390d8200f407b8547221e0344a5a4087816a0ce41bf800f0d8236a428f80b506720dfc00786c1010e2a2ca5a40878a3e02d419c90bd044e0dfc079800f0d82151c35782190b52169c07e808b0eaa2a2c20b81d5010e160c88690090426042ca08840d0bb603c442282390312055c09680e30f2205544cd8407133215844cf410b8116105c2c485830b6903f63868659241617b205ac0f3001e02d418b82a7068d02d61bf800f01e6068420980f30c9a03f4196851f0d5a003c1bf82a7016a21dca18832b0342022c36081f70422042c54591ad0022193426f83150c7a02a4374857f201221a47ea81108217003c1bf86c101e6068404580fd042207dc326832d0a3e1ab415380b510ee50c43c6832b1516042c14991ad0022261c10e82c90f2602f412b8fd50f2206ca10ec2c50efe0874088d4af1732044210ec46302aa1e444cd9101133d0846326870d0cb24454a58950c83ef193445a851e83ab16342c781a7a96a105a0d0c6c1195a209c9d9825705ee0344074926c82f705ec3048cb683170bfc0d040fd81e60d1a07ad1db29624bea079c37f001e1b0419d833f220a03cc28f855101fa086c0c586af07e6466c469913f0ac6163c32c91430b69021e07a808683171aa426580c3000903f607b84cb003a029a07bc6af07e64d6a079c795067e0cec1bf800f01e60e4c88287070a3e022c07b808701fa163c2c1858920821b0428587070542075435785a7220a4b7c31e80170592150c10d8fd5025b52bc43689b7136202544da411796522cb404a8b248223055452e910114bd03f638391050a1e105a043c01b235a105c043904081ef147c3838393220a03d407b8583222903de3c0811681eb1a0420b91ad26b2034437d40f3867e3d149d74087862a498407e821080370344972400f801e006c707833f00b6007606180b7280625fc18d401b801e04f400e825b0016481c05b80c103fa030c1e6801b0f1a002c096804b8f222232007c00f0672069c025837f0daa36a4a5190bd0a3e087c0454083810e0a6c027caef15d62b8c573855b15c9011633f849a802f45fc967400f8a3e012c0d3800f06fe07b40fb8ebf0be21b5400b82511c2612aca0a40178826013a007c1f700960884326821d002e020c07b80f3062e0ff40229207001a02ec0bb818b017a003c14780f506fe1b540884017802e147a111c86f23b5005e10e81f706fe069c02586d50826005c37487d7082e161c3e340178dce162400b8416843b07dc0d3821d0a3e069c31c88bf0096104c2c48ab1082d088628f837f034e07dc02583930e0e10fc88286d5043f105c2c18d1b2081087631c83fd01060c4416842078b2e04520d3c04b0826069c025837f040e42f419c833f03ee1b54a51841709ca01f675f858f043a0b1c03e421d8b1e14a210ac0f9019a4642103c37f03da081a108c0d1293107b688283fd010607b43268347017603cc2a7936c834f012c20981a683ef012c04541a780960dfc36a851f04220cfc85e83392946022c20b9041082e163c2c184bd21aa1d5437b92fb0f9e1e441d884af0cd6498431a8297034e07da108c37f0daa012c108864d042a455412983fd01060c5c90380bd017603cc007800d079a05dc045818b0be651fc1478111853629c4536811114e50856025837f040f147c27c80810eaa081a108c51f06fe1b5419d8795220a52cca51825b040f022c20b84bd0b06163c82092fb242a1f3c25783b124c206647ea8635295e21b40fb41fb960604d45a141a781c6069c4c7404b86fe020402541f985d6476a0fbc9a513560a744dc41ed87fa40ac04141cb817a02ec5bb41bf8e0a08ec3559496836706cc4d6417b860e24b2040d4dd233e476a025c37f009646640bd80810a3e160c2c492fb1ff212bc0cc41a7933a23144cb419b95f604d4591404b86fe1afc0f6837f02f6020435f846b0a3e160c2c4858f034e4bec7b1844300961704820404ba42a012c8648fd524261e44043417ba20a42f40228cac81030dfc35f846b09f206fc8cc84170a3e020419d833f10be172c2e393c70c761aa4422822323420c5410f819d1faa1d9c1b58afc81030dfc27c84170102466435f846b195a08f411b823b067205ec75f8551277218dc2de836d0dae4e5c2b580b10be60ec40cd89fb1386361450c419b8262066c3c8417b8d7e05ec97c9397026227544d68a15141e270c4ca8b97142d06fe28f837f0d7e11ac27c81ed034e22d44ac93b3237615ac26290c9037e0a4c0e58637083a4b0475f92bd244a0f341f3855503ee07e457e89ad16663f0c52b41f988c629fc4ca8ab315561d8c53541f783ee1e444de898f13220ecc4c941f7928206142258db683970dfc35f81ed034e22d40e5837f0d7e07b423593b3237613140df83151faa1e444d641ed86760f020e5c37f0d7e069c4ac88b508d64ecc8dd84c5037e0c547ea8791036506fe444870483672d444d589af135226c44dc83a509f6418a0d3ce430652192a0d1c11d055d067e0cf82ff23dd067e578830316c9056682a90590cde409a00bc4ab04a2384c00b407b8d860c9c8f28159046e) (q (ReplayFast.packedGroup 6 0xae62cf934c825b075c09642b58db21a6a000c13d00010a8611e85e084e740d4150827300050a861be8002850b0df4139c51b001d099631b82b884b7133c3a842358de2077c437868484330ecc60e41258dba202c860944a824303cc298410d856a043424740719f3238740a58f3480772c541548bef00e2320c0118c8b007631bc35e8121190a27bc7f8813509e61f643f293bf0a2d0486a6b8c6e80e30aa45f78b150046322c0908c8518de092435f9035010211ac6d789ee807700ec0908c8300e2321c2cb927d18dd01c6330812500e218d42d38613050a09aa092c6310ca243c4a37868480e301c4090823519050486629821919120c1c4f786c117de09fc3e6814f0c7e321ca1b8b8f00e20c545c0861d0db224244868c6f026a13cc06391871e963e247788121024a0edc1da84d1098609cc1ff9228846b000c6298c89060e18944af82db0c4a1a542cb91870bd2321a01dcc8918a62fbc642826500762e3a10cc90f094100ee01d8023191500ee6448627060e2fbc64282490076320c20582190586089c31f8641190e476c1358635010e0a8201dc90f0c7608d412d90970dd2021c03e86bf09920b4c4f7854f1522405a019c033007636ea162c4ad09d50b0ea6587871e8d0a1e143822485833a5474785131cb10afe74e8ea704c63702148c29126ea48b215ecf7d04ce3e62074c59f0b8603a4a6a42bb883a46cc31b922b0a620fd40d342b9a1be3fd4a6a805125b90ace22a94d4856338ac56a9038855750cc88742a9a51e000a153d4591e6e215a150c2f105950a7632083070d910a5e32685af151d0a5694e808085274d745ea86291ab50a3e41680030d7e4942002c25d0d8a0012145c0bd05da4baa143c51b00050a0e9c08a1c850348542904279826a29f2136c02313750086010940e84d71afc97d8fe70de90996180822b0c01098686190f282e705cc19494470c05097e088820481271b0c1be8092848b39041228fd484b33c946e682631e5907460e894e484ab18a46c2940722d909461d886f70dea155431f857907a619da126c3fd1fa908662058d1f1e8d0766a3480cd867e1e42003ca07114e001c0ec80cd0cb2197c32e8219147a107431b93e1049a0fec23381a707ea48aa126c0cd0cba229c00381d9043228f420e83d1139a0eac31b851b146a288c8de825121fe132490194e68433033432c8a4329ae288a066c8a7019a288a0ecc8a71446138420080cd893209347f88a3c800f1afc28d8a2309e6033405d811104aa07640ef81d7078e0f2c97d911513ea04e44f08a4306421af412c846508be19ec9978a3d278e08649159275221e164c00387c5090645f212cc6bd06420ec4279825104b20fec3dc87c1297e52f42c9922b1479076612a80bb019a28d451186f70aaa07642b68a2b0db60994135825f04c109ae36d84f3097a15d422b87b31006120c4b442658c3646d432a899e84c31b6c5118a3509e61a2c17d83df29ce09848de8ef10fb6200c23f857484c31a2c36d8a2307f609840d6811f018e120c25f4261944613cc95185cb265e28f212fc6db09e61ee43ed87ef101646f4241852c84b30f6c1ec94e705f646d43454255874a02e44fa42518cb2290c8de87e30f821f643cc87df102a0ec412883c7079627d44f08ef9136d094632c8a430cba229c20082510d164a4c30d8f471479094645382fb07a20f641d589cc849b146c51a87db10064bec2aa8575049a12f431c8682849b476c1d892fb0aaa28d43ed88030fc61f042ba8577097a1a2417d94e7140e01bc4bd83d88497276c26789e2848f1aa4355811c82ff13ec0bf414595a6051441a424580360fe2112c003043e08861be800e843f40d4001419f833e334c59483011741087687a8e3504ca42b210cc2192456168c2d092cf08cd086695f85a1245507de75a8eab03ed084e59481ef16ad08461fe8253098e29920f6d0bd03d907f637382cf05a20b9c7d541f7a0e63a64244906e83a72b343b681e9198d074654381e9071a332a0aac1651f61053e35f81dd02aa485204dc0030d7e19341a483470d560cb4195842703a2012c153814f0bd6247c333809f0136074c89880530f22044409f41d38c9a0d2400186bf068e0a9c04f809b03a60f9a0eac1ef2061074e1a480030d7e0d1c196842702221e4204fc45d001d026e04f83470d56000c35f864d06920cac153814f0bd6196448f832d084e0744025831f001e260406b81390b9a104428d845528b6014c0e994e9013604dc18d90311faa51420e9c5cd28b6260426f8139257a22cc7ea89ab28a240c20a7c25f01e9027e00186bf068e0a9c3268349065a109c0e8804b06560c7c007841108aa014c04f84df03a607541d891db0e1a3dd40a741379406274c4fe8137140d075609c880103aa25f44e68a3d0456102c08941d583aa26fc4f381db87564cda0eaced51382272c58389c483a7269c4db89ab135226941d98ed480970cac196843d234e02dc06080c31c1e07f48c98497079a012a0e8c00f086e0a9a0d9d4e310621a2a0d3c79708cd06863128a1a82830ebc0a04167817a02ec1e6415583b62eaa096c39510c9042e1ae821881fb03f408589c0822307440e9921480fb033403e410b860e0bfc4e740fd86020bfc50440f382ce1cd2068cb45168e02545a040b5a3f2287a043c86f05d601f605d831a801f) (ReplayFast.packedGroup 6 0x1c6c20080b10932041c87e8176801300cc1128003001201b403cc1d70ada4852036c033011e089403a86390c6e43f40bb8033011e089403a863900061afc00480b30a3640a410f837d0f6e0cfc113849102ea0a8439f836308ea0d9c1d8807f08ce46cc22784f100da03ac04b8079126221c42ef8149015e02d204bc6390c36539c0038d91020a34945ed809705810416082816b174a434465a41059a4243445ea40eb8c72186c001851b205203ac46d8acf254e2a9448e840b1b1a40c2075c93114ba2afc550813314e103260018a5510fa40c452d407f80061afc2488033044a40a404780750c720d8c1b383b10012087c1be80b302ea0a8439f84750c361edc19c833f083e03cc22e91150aaa01fc0648131132e07d44c740c9a22a155432c851b205204c400384a70db217dc0b5912303ea27f203fc07f026244542aa851b2052001c25386d90caa032203fc1310816266a03ac003043e0ce435f929d0241002600186bf0a362cd405c80090c6e18e403f405980061afc59a80b902f211042a9800d117e3fe492840338066087c19c80b900061afc248837d027a0e8410b800f000640a438d87a901d622fa019c21f0672000c1be86bf044a00cc07984590cb21c3445c826a8067000c35f821f06fa08940a7833f0066094c02191b30a624954344841d0c72118405d925107ce01640c281051c9a01d414f4105a0863ecc7a08ff3219e3b4408290ee830b061403a8b988067000c10f837d044a053c19f846704a218dc11d8265046e08f42e181c70102091c47c80c30066500c071425180060894814821f06721afc00b837d029e0cfc12842619ece37b40a58f1484a3146c8148791000e08d45cc8079081624c211ac99705fa266a0e3c637047a170c12384930f2221fa0dfcf85238248520c3ca0313a6281c0c38a0482834b6c658412f8c720c3c32f86848237133c3138849230e1c24128410d821a0a1c01d410d93d608d409789f7038e27d430e813909e6031c778811f07f6008c08689bf037e0bf44f8410d846a04bc4fb81c713ea187408d89910272210c40980030282043431f864113e209fc4f94235823626020e3c12f13ee000c4f5823513e21f340e389f2846b04bc4fb81cf85f2000a097c11b0006260481489f50c4204e408d899100060eec4f3411b8006046c4fa902913d627dc09789f3023627d40e3c4cf0c4e535c4f885a10c66170c1fd91bd204a1f7c2348709288504be08d89f500061f344f8902905f227da08dc12f023627ca097c9eb0006224417e89f104fe128431f943713ee187436c812f1e46422208dc003023627b40e3809513e1071e08d89ed13d6155c27d8599038e3d944fb41c793d6000c44884990c7e05fa08dc9eb0b32046c93e89f08237153c36c8f63137e188c08d89f7099e19040978f8c8237166436c811a838b4e5423a412f937e0eac4f3411b8c420a1c01d86370006224424c863f13ce05fc4f69203132226041dd410da892008a02aca0113b6092402a8a39146a227451894ef021a272408d829d146d046e12485cd0102426c2cc8639020e18fc1618f9b030e207433f8825223a42e2083c6390d7e476c3798235020e22fa086c2ff04560982083c0b123b61afc37981df001e03ae373871b0e021d1a048c3a5020d01ce11d94c880470a1c4d98003004600ac01e82f91369008e03980230db61b644d8838f136d01ce01e89b50c5601cc43187e11fe226ba011c003044a008c039803d136a26ac814851b136e26cca2886d90c3e40c202fc0d70436017a011c03d136a00ac001802305f226ca011c02304e626ea039c00300e626941d589aa80e701cc4c58273136626ac1d289a9135e00f44da84f311b60be44db802b038e04ba039c3ad135500f61368273136603ac33680730c4e02444c5803d136e1b6492389aa807b09b444385a12192043436d89b10d7e138c01e410da3320fec86482270c661684048898b021a08ec4d24091935e13cc07586270cda26cc039811b0aea200c3ed87ef0a0e0fec8cc89b70db2226404889b106a626940378950823709b44d985550aae0a0497d89b1076218fc1a981c5134a26dc03789a9074e09d476a869d035103ae13689b3135e4a3c01580eb06a240d431b82650daa036c0e7845f0d164b0495e940323a6008448082a10b7e0cfc357811b0359073e31b920301b6172c2e182bb047a0cfc2d184d9039e4d9c127824702d21c6c2b787ce84cb18dc99d82b304c903ae015863704025144163898b14a21d5407542c7a0520b1c4d5819b05590b1e1d690ff210a26dc36c8621206100ce05b80c1018a221c895879080570894597828716ba26e40f7803316122d2409a802b14c20ab68428123260100ae143802316e22cbc5ae89b903de00cc58486bf096a2d2409a855b163a0ca40158d7f055a036c5b2818308163d9a156c287165e2d740f7802316e22bd42eb83ab206100ae1438b2f00662c244dc8b5d1692156c58e802316e213cc05c80b1065204d435e86bf11ae1d4c09f821500561f445c693e715ea01bc2eb8237075616841b6816316a500ae5978033161226e41438b5d1692156c58e80b9096208543a980b1027e13cc194813500462dc435f84b5088a2d9413b818308163fc46c18ef11cca37547c987d9055a0f3c015879906160d3a019c023251e2dc2016c02d0065)))) (q (q (ReplayFast.packedGroup 6 0x20ba00ac00b000622fc0049029043e18e4106837d000e4a74083865f002e0c4406e83fd0cba0f4405c814f0222011431f8295050a0d1c18f832d037e008400c8791027209640128221016a119c20f89310d72165400a850501c900964ce8a3b140a12143b6851b01f500863c88022802f18e434582d1059608c455740078016002431b80070f6a000c00380090c6e083424c865d281e16942e5836f00160c441e880dd017207ca003c003043e002431b85cb098e0df49e48081281e169435585930d7e002c143820106de0a4400b82fb2806489424c8045080218fc0778021029e21bc1f38007004a0064a738791021a00bc31182750bf620ac3c793cd211e098c70a402584021e4401e40078c6e172c8988555281e1aac010828704020df46ed8ff9255606e482882870c6e172c26383fb281e164c10093c906de3d142228025007a001c08680190c4202d48de87df105217ec13a802f931a27040f589c8804b1b7c1008025003200bc018803f8d1a1c7c5344031854a05346fe85d31be500be0e9824914ce079c42782ee804b0804a28804f00b23a0c5dc82b120aa00bc6f840218c9a19c41d04017801218dc2e5800b0d16117c00b8f450c99005e001821f06fa002431b85cb0d16117c9e48081098e3f5401e800b050e08040a78f450f21002e0048017001600849e4940300b5002e00b80090006087c1be8031004a002c05b80c101860314a019193092e029a018c287002e0024001821f06fa1afc30d86e70c6201bc0288b81029e01d412981ed007e131c3448659006201e41a3811f0e821cf494b81b102ce0f9c0ab81610aaa363c357859300fe022402b85df028204d496d8c008113043419089d3032e277203fc6890c7e01fc003810d02721e9c09b89c51422031a03fc057102e177c0a0813518063004205811480af015c14d88470bca04d446393eb16f9015e02b807f16f22e2c4528bbe80ff4aec0fb8219007501e600b803f050e000c10f833b065a00cc0d281b502da12c2018c0170c620a1c0378075043e000c1be805104a61a2432c803f0dce186c01886ad063e0cec196806d034a06d42aa8e5309610146004801700ea01e47ea828700a200c60048347023e000c35f8183183618c430d8287002e087c1be82210062155488a921525f603cc0b3897080f3000c10f837d0102196407a40318046013c0188b2903362c8c57d840b215d01d6001821f06fa489403a40518006087c1be80090676026c040832d063e18c4373861b002e1afc019805100f20f9c2aa806d1faa01d633e822280db008c433804f00622ca45968b231656102c103403190ce00c45a1803b16060a9c5ad4051825a528490a4033835e04449bf4031928a4faa012c0310006087c1be82950012009401994690d1500ce00483470c9a000c9018017008a489496088650ed64af40d640318006087c1be829524063afc00b8009205206cc03780251faa489443784c8804b000c9019029002e3afc0378c7d1002008c08b894503aa00a200bc009000618e445f820d2406005c0d58a0d1046011418880090c72083400186bf20521a0c20080b9283a0674012919a802f000c0048639041a008410f837d052a4a74901812f0be21afc32683470d4a0c7c195832d01ce2bb40f9878d0596097c1fe82fb008a08943c880168053000c5a68b57012a2d6a00bcc7d000e008c086862100aa15cc09b8555074a51344ec92fd13ad0026001821f06fa003c0198003043e0cfc0048e0f06720df435f90290a36014400b80750dce18e4037873f03fe43f4052807907ce0584105828f0cb203e434440178006146c004821f067e138412f80170dce18e439c401780a2000c35f821f00120ce490180890d5e005c018829901fd005e004821f0006480c81484e1067e383c0228685080202e463e837d052a4a7435f851b08b20ce400b8465097a0144113806d000e008c9de821d00aa00a44ff8095140500a600186210d7e02e40868023036e0df425a83a500fe1ecc90a88430762075c409879d230e00a48d58a208053128c28985570a2223cc6ee89d900521762044c009043e000c901902909c20cfc70780450d0a100405c8c7d036e18fc35f837d02160a5494e851b096a11642328dd7097a014422285930b621cfc14c803100da001c011810d030e18849de821d074a01fc90a83b100aa07c43d99187109206a42518829011217e493b82832786144c6ee405580aa28ca03fc3a50aaa1bc484f83b30f66276a036c4e10006087c19f80091c1e01141be829524061afc28d825f08ca014425a9029044e076449b8117042607bc1ea92b916b500c62708003043e0cfc0048e0f008a0df414a92030d7e146c12f846500a212d48148445006619b46ba802301a224dc1308031026a102c58240319b9e3d7c018830a80a3000c10f837d0d7e12d4019833f0012383c31b85c309320a8403a865f0f5a091a019c009043e0ce4001837d0d7e0fbc01990290a36117ca3893350c6e08ec20e865d240601bc91285fe8013087c00186bf00a2002202cc059092a4a6a02cd047093a412a028c05106720fbc019851b08be51c411d82370b7e3fe4373868b0aa6500c1b6403380a21052004c033001222840198009011a089403a863925f100ce001827304010026001821f06fa00cc04782250a360024270805900f2) (q (ReplayFast.packedGroup 6 0x4f4058800700061afc0238297047200f40208047028e00d614b823906520e8409e80b1000e000c35f872702de00d41578385291d011e1b383b10162034c014825d0012001c18a837900b2011c39380651b3e425c1248c371b0a2df2032cd5717a61fd469b4047800e002402c83150052034c1008064808302c4069802904ba00240038289062a0de40208201008e0164032c0311aae1db48104059860e0bfc5eb40318012080400383150006409c0e88025045600c2023c201062a30c46a78931033e47c2020c00705120de418a828d000602c4069802904ba04f405c832900121afc020812902560cfc0c8836d1faa190c264873d0fbe1f8c1d8827d102a1c243e092fb0c7e04ec92d89048083000c14480b906521afc326820928aa1cfc87e91ed28e2010c28186af0c164bec0c6872924e20732014c0d30652017c00186bf01a6129c05880b9065200a402386a9008212c41008753027e49c403792af030605cc9cb805722ea04c202bc0030d7e1aa4957804d82e60132020c0470d52034c00186bf008201bc957817300ae0136069804c80af4abc09e809b066e08cc1f98026809b0fcc8cd4041808e1aa400186bf01a6129c05883290012001c02083151f56015c4a4882f2966013412b805280af1aa409e80b90652000c35f93f90136018433a40418d52000c35f80d3016202e4020809b221e151c1f985eb26b245d422e8790808320bca59804d0082095c7ea404780061afc0698009094e04f40588329000e1abc002821f096a011c19f84cb0402014c418803703a207941838a8121ee2af2029c201094e00640f28a81157a04d4025cf7d0c0a3e1a023c00301a61afc19484b5027a001c04d8047042a0c5407b82390dd2174447a83370aa5011e069809b00061afc253802906521abc10f8047096a02c400280cf0b5251c4025845d08561e4497d82010412465a025c0b101a6001400184a700121afc01483290d5e087c2f6863f0136089c05c813d008e12d42d48007009600bc22790fd11ea0cdc26493b10762050c0228051077e2b2a028d02115a23aec6ad404b88ce49c43c8404781a6003a022c1d112622f1ca7340298012001ca1b831500de0a4c1cc83b1002700a40ed8065002500a610086d91ab6539c1838d8a8027461c00a90608013001c00186bf005600245ac82a9160640d4014859f286e1f34577801302122d6c1d5848b289a1b643f0803b04aa190c113809a80530aa4581800916b2001c015802316ae011401d832900be2d6c36c8029265e13cc5a1402980122d641548003000e00ac0118b0316ae011401d832900be233435f83ad0756296c57792af005205cc2658208808b189436e83a5008e210a004c0030b9a0024581837d00f6024a004c023000e00ac004803b06520114028820926462d0c08f83b100961e7c34c93a480a3002401d80b9000601441d884c880a32d3436d8045000e00ac025c0231686012c1d58aef01b6535c5ab404b9686189c93483d90026202c3cd8fcd0d3a036c93e8b56808b514410080230696000c35f84b503f63db2004c023074a0ecc0048b4d008a51441ed87bb008f1e74a2c8b42808b0ecc1d280070056153c5a194590f361e743d187bb094a0f6c1ec815703c6004c0d78f63023e0d5c5ab400980120ecc1d286dd000e00ac02283d90026036c1018b56808b0e9436e87b90c4e202a004d4510012296a01fc6dd0286513404883071aad00f60308175006900c687988190ef609a41248bff0756257a017c1110961007e0da81ad0a96153ca50401583a20c040124013a79e2bba008c00700061afc3b885fd16ed002e100802b03a23792004c15b01c1001e003800b0012000c10f837d20520a1400a820100221964386809b0a1621a408f85ed044a117400980191262539c012822b2609004e00886590006087c1be800b0d7e002400a850b0e1a21a404d85ed044a487c34482fb0e0e3efc94e9115096e24e4373828503be15bc2f586a90a92055c08f83b1004621f4a288013032a1d643ad87450f7e05441ee819a8027000c10f828500165144008801500120df404d8fbf253a186c81480c90db2297a008c013044a000c1fe801500161afc866908d0152119c00887348027000c10f837d001e000c00986e90016002435f850b002a40a4003801f09220ca405c813d0c9a4cf438d80f30306181c0208466803f186c001821f06fa020435f800b050a080400a902900122e0403a801f006e0a6c012c03f005d007e00186bf205200545c0800b0dbe087c1be84b5050a00240118867009e51443b381fb2062066a00bc6bf0bfd004e0058003043e0a142a986e7002a000c814800b0012087c35f850b0522089400b837d096a1c0404082850402001c4008013068e0c7c19681bf003e1a2c9609403244a4f841f3855500da006423194e70f2208d200fc003043e0df435f84b5002a0a14004825308be014c025801f008a3f540118145009d004e00380032052005400586bf0dce0a441128017043e0df404082850402002419d801303661c1c4b581a7008a51a4041401780061afc003800b0012124419480b9027a1934079871b03661c1c3884015800640a40058009043e0df431c88bf041a041c32e865f002e0f4405c80150a1607ca00ac63900060024106929d2052001c00586bf002a011c28587070b62) (ReplayFast.packedGroup 6 0x37fc08181bb1fee049c90e873300d2361201ed3c30e26486409381031f31004e001821f05521afc11284b5067e119c00e80130f22008c14c8dd700aa1114003827b043a00ec07882c4807735d49de93a101c600b404288610156374470b8dff0e3a02b408183e304861bf2009c003043e0894233801d067e0aa435f84b50026008201ac19b119e295200ec11124e1004e17d821f00aa089c00182a90d7e12d400280071aea07640098a3f14120f544b98ff70225004e0018307001f0be4501400b84020082004c00704290016001928f0006002404080050d7e28045938bff198e092465784b51b5d00260048005094e331400580d71992165c93e8cae8017000c81a821b04822c9c5ff8cc51242015404d811f06761e5402f8cc90db2165c65781350d7a13cc3cf8f7d1f1e4ccc4a987df0fb208b4115822908061d0c3cd87e710521c0c0a88153069e1464190832301be06f416e805d0391002600280030d7e0aa45008bff0016416c2cf827f0cd20024120910f04ae026ca598643171a1f64657803b0f3204d435e83548013002c001905b0552003c001800b0d7e46bc0028007199650dc5cf93cf04fe199c82d87cd0b3e2c9c500892505520024493845d08aa10dc22c80e91faa12d40e2843d049e0cfc09886d7014224da005c2a90012001400380030102332c5938bff198e092401e9097279e2e7a004c00728760aa400280070006020418a823b198e0c545938ccb23be43242638cc90c820912002c0070006002c0098005062a006c039823b010e0ae48ed90c907f100161548013001600ec1d28009000e000c0a780050102007481a803d00b2007c7ea833f126e516ca8089da803f000c00386bf098e466400f8cad047a072c8c9401f800e000c35f929716fe1cf200ec003000a002c00980070d7e044410082050ea602f45bb86332406005a002c0030016053c009803b00121afc253905b000a46bc00e809f022208147ea83e7016e0ce411b823d03c209f2002c00304fe19a400387cd286e0a4c2cf83a50dba443c00285c709e24f4a00ec00320b61afc8d7809f019a3f52009c00b00760e9436e8009000e000c10f837d029e00741138339002600d400f80cd2366010c8c980bd02ce09ac31f803f00be011481c83b300a230c201fc003043e0df400e80090016001c01d86dd074a089c01f8c3718620684619405580060df491b82ab010100d6003800b00761b741d28003043e00741138013067e0df40a78009022208542588205017a059c887909f076630dc1838070803f000c10f801d067e001c005803b0dba0e94113801306fa053c00683fd0f21004e009945a801b0ce419f800306fa1afc0da854b003e06b42a78183001a05a4014947d039a12dc00b402984fa464a00ec003043e0df4005801d005200d41fe802f00aa014c196834680ab000c10f837d003a02040048029006a00bc0058047006e00ec1d280071262074431283070249014e00186bf003d011e00380031f56021c17691da806b000c1be8081001600ec00480070d7e3f5417d8215062a006c03e808707ce476c1a383f90cca0cb47bc86350a82007ca3582cf08c609bc38740298006087c1be800f043e0cec001837d003a02040058009000e1afc0798029025204ac01883fd005e20c494b873d00b60f9c05e80bf0ade2ddc9018ee702c20aba018cfd50036060c4754029843e0cec00e80030d7e03cc1be80810012142c7df8707005216c43a7901f08ce01dc7ea40298402087c08f800306fa00740408009005200643b68357126100a61008003043e0df400e80810012001c1fe8831006e51fc3b6893100b218b4018401d8006087c1be800b0076002435f809b003a027c01788310e7a02dc0b380470bde00dc26581e504220ecc540401d843e000c1be809b0676047c005803b074a1b7435f80350006087c004800b0052022c1be809b0676053c00386bf00a63f54067801d025204ac265821500fa0a2c2e883e7002e150429f85350361011e001837d01360cec08f800b00760e9436e86bf006b03d433485dd0bc6095c08784f107e6140c28592030c363c12014c00306fa111400740139462068451b400b800640d405880d3005209740048007006a004c0058047042a3eac02a80db047609145b9801880ab0ca40148003000e011c02a80b11f56498435f81830399015600186bf01e5011e004800b060e004c0588029006a034c12e803d00aa011c12984c707fa43ec877806589123af2023c0b101a609747ea833f00e2034c3aa80028017004c05880d300520974003804700ca354c3e880db04760ff40054065800e002405880d3005209740018d57186e09240239097006a356c51b86bf0be60ec403284c711bd01967ea92ed1c1a0cfc8d58f2d101e052c3cc834e808f00a40038d570012034c61b8249146e00d400180b104ba085400d8fab033207747c39017029a3832020c0db0476074400c403d8fa208ec1264013800602c401480070d7e00d42f983b100120c540378293002500d6001802901a604f405c83290012001c35f80352332168486483fb098e1abc113833f0476138c18a8059096a132468983b100ca1f7c3f187790f820f746e3914d13b500d605880d3005209740048007008200f46188d531a9e09241839097042a0c5480b8035126100f619480410742))) (q (ReplayFast.packedGroup 6 0x12d419f8237047a383c01a8015002e004c35f84b50f22078c088820504fa028c97d4017800e008c07e80210c52005c4ff89fd0aae103a010c9c7138a155c313840e802f008c00183ab099e005c7ca8575108215543e088fd2429005e1d58629100e203438487c10cee4f8c948401580061afc154821f096a0cfc19c800d046e08f40058e0f006a004c003823b000a00540f187911412289451689cf0c5e13cc1d586db0aae51da00ac0070056000c35f82a9043e12d419f8339001a08dc11e800b1c1e00d4009823b062a01541138d7502221d4c00b84c900de0ec48cc83eb04de0054504802d139d005600380050552000c10f86bf096a0cfc19c8055001a08ec18a8013001600ac6ba8111040a00543a98237047a383c01a801700de46641f5826f09920ec41138021196e00b6317818a8043000c10f8013000e003411d831500aa00ac6ba8111040a1afc15484b5067e0ce411b823d0016383c01a827d0042301c09a802c806b05c404e402d800e002c001821f06720cfc15486bf096a0f9c10481651f8d008600380050552000c10f86bf096a0cfc19c8055001a08ec18a8013001600ac6ba8111040a005407693a107560bfc956884f0f721efc2aa87db10120f9c2be82090912246a00acb83174e2f0c2ad8135172a082413e8bcd0aae3f1a005c013043e001c006823b062a0154100800b005607446ba400b8006087c1008013000e003411d831500aa0cfc15486bf096a001400a8d750015005611d8315067e089ca288015004a47e43148dc7277a01ac27980212332539c36c884922da1c5413a82b7021a063c12a899280430fec1178ef08027003411e8237043e015419c833f00060aa435f8225096a001c263845d232646648d780b7017a02ec05f8b770ee223d404e400d843e0cfc00182a90d7e08940028007001a019c12983fd005e46cc22e8043002600849288e290a8e23040168035004a133c14f4035807a364401a403da04200f45348ba3001e0d845d0403580061afc25a802310fa40c401a403d8602409a016c00305520014003802b03a220cc6c890310053335c6698c070eee2e9a010c013001a131c112845d0006087c021825324aa02fc05d80bd016e46cc01783fd00aa0ce419f82a90d7e12d40028007046600840308365005a41e401481d1007a23d426b866b0be60ec401f804512de0662022c803101a1f6c3e083db0dc20eb43c28962807f3f4466b403d800e000c135915f111634ac8188a09007a2a9a016c0030d7e4cac7bc81a30a720f9a014c003044a495405f80bb017a02dc15486bf096a0014014803b000e41e400186bf02b219ac0c484d702ea0f9c40b8555200a0be44a14029800e41e40028003044a495405f80bb017a02dc15486bf096a009c011945102b219ac0c484d702ea0f9c01c88670aaa4faa013d02103de539c0f582348043004c00684c7044a1174001821f0086094c92a80bf017602f48d9802f07fa015419c822705521afc0028007002e00a4264932b25f60ec43b8863f08f617bc2c990790042009c016803f008a408201fc0030d7e12d401180d100c62c02016c00305f232f2013c01300060034263822508ba087c021825324aa02ec26483b100524bec31f83390d7e11ec02a80bf017a001c3b885ef0b2641e40028227005e46cc19f802107fa00b4007803b004e2a7401ec12310e100ee17c8930805b001c002800325f618fc016804528a100b6001802720420342013c55720ad008600280071a9205540b58ac7158205fc56e4013801a131c112845d0006087c021825324aa02ec01783fd067e0aa435f81ad036a1b9c2a7810b099208fc18e817c801b087c19c80030d7e060c10f8339067e089c00182a90d7e089425a8005000e004c079843700be00341198239004e008483c802d001e00ec09e815c807704e44c0903129ce4ae4498402d8006087c10086bf067e0aa425a87908043000c10f80270402003415483390d7e004c079805f00aa0cfc25a80070aa61ba413880f700421e446ba80e3133e266404a8930804f003411c82330006087c1548339044a1afc00980f300be10dc21c833f096a00140038e0f004e41e40b8802d066e31f400b8169023a13c40108791021a003c1d2803b10160ecc41b842d13c5003e0038003001e282201dd44b074a0c1c9978a3e805b087c19c833f00060aa435f8225096a0034119801301e610dc11c8e0f004e040402f92bf03020a6422c8055000e044410a820501aa03b40168131004500b69de93a1005a02643908737024e21ec0a591d0801b000c10f82a90672089435f801301e6017c21c8007007e00f4037800d022200ec00b403d802600fc001821f05520ce411286bf01e6017c003831508b2015419f8227096a111410080490f224ef46ba80512742038c07e802d03a2070c06c803c8093000c10082a90d7e12d4010403f8006087c1548339044a1afc079805f000e43f418a843700aa0cfc11384b5011a012442685d10c7e140c01f82010042014610092590f2235d402280fd140e01ac0e886d9107500fe10f82a90672017c003803b8c7a480a009c0130006087c1128467003a0aa435f84b5067e0082009c003043e001c0098315044a119c00e82a90d7e12d46eb8055067e11140ec821d277a35d407e94252742038c01d802d01b200f46e88d711c2e) (q (ReplayFast.packedGroup 6 0x301c08c8cd6801b000c154800f010200340048007000200ac0058005062a016c7ea801320ba131c0f7885f0051003e00680070002002c10f82a90136047c19d805f001e50dc5c693af268e222c44783fb2585003600380010056002c00182a9040200340e880190036004a007c007043e0004154800b01360cec02f8009000a003c037888f1116496408f863d24062dec782400f813604a4095833b00be000c00386bf0382132c2e884f107e6466c0b99079023e190c3f18749001e31d465b81971a4d003e4459079001e334c6038cdb17ba3162007c1ef1e0a05441d2813517ed0026000800b0006087c15480070d7e282451288ab0012026c08f833b0f3e017c3f08a490db2122c4e7943729d2218c1d283ad021a26848a584cb02520092004c007000222ac15489e30056002c0018081148a09240048fd50026131c0e8885f1fee4292004c001000e291400182a9010228940158009062a006c02094d7147d00060058003043e08941548005000e1afc00080230022005400b80db001e0c1c00e833b003e04340588297004e020407985f300620ff400d81fd05920c740d8402780061afc0008005043e004400a80db000e008c0078307003e043400e812902560cec00581c10996009602685d0803f1afc36e83a5023500760008023000a004400a80db001e0c1c003897300160aa404d864d13be5134086401580220004011800b00060aa40038315002a026c326834701020cb47ea83fd005e014a00ac6270002008c00380fd062a0044002800b0552367c00e8b8d021a00544e083a704b5007610f833b0006001c18a8001004603f40058011000a0aa435f800f030643bc00a806f00be02047ea946907fa01944564015821a2844a26824b02bd00460008023000a002c00182a9000e0034008801b002647e42798015023e007407e806b004a18a46cf8f04803b0aa4008801b07fa131c10080010046002c00291df28fe009c00740158002000c00582a9001a008c008801b0026131c0028cad0075004615480030016003400080231faa004417681f88023004400282010002008c00582a9001a00648fc84f3000e3f5418a82fb24c215cc2aa80150c9a224c086897313be51340074015823e14243ed88032249004600282010002008c00582a9001a00648fc84f3000e3f5404d80d72876047c54694e70db23c144c080b10a820afc0c98234801b000c040809b296600b2000c00b00060aa4002800d00020044100801f0a16007400a802100320204016c25710d250ca010c00b00060aa41fe801b0592086c009401d80060044005850b00020aa435f84b5003a1dfc00d804a803b000400582a90039007e00882010002003400582a9000a001c18a801d062a007c8138015a3f207a413c40118002003400582a9000e005418a8011003a007c834822b11862dd200fc17b060204d45ba401d80061afc25a82bd1bba094c26383fd23a100460088003000e005400682a90d7e12d400e40118006001c00a8315001a189c000800b05521afc25a90c9171a007c7ea808101ea026c9d7863f023e0fec008881722d200845cd82b5189d008609a88c7018d007e26393af003d007618a8cb11802067c87b401580060034000800500160aa435f84b5000e036c26780151962300427981351c3615542ab9215197a153c06583e702ce021c29582c50e7a37747cb82671ef500560e7800480230af46ee4001801a0aa4002819b164600040088a5528a20ab2008c00301b60be45944001801a002c154800700422b9c000887d074e2c34194864d00de2e3408f805f16520d5c595400180062c8c1548afb0d7a13cc0cd800b0d7e12d40028163164a00442a780011016031c3f3811f238e19340198555127d000636e86d9161a2cb43268129000100461008a5528a235fc197400d8016000c15486bf096a001400381ef002a004418a8021001a080443e802d20610036005801d0c9a004400a80030552001435f806f02520004006402d9afe362c181893315c5008615190c9021100760018011002a00140f782a90d7e12d402789450c520c0c427855507ce044401690308023005400580030552001c0108111042a08041028753017a03b4a3f801d0136004200ec00b000e000c10f821502220814076947f0402036c13b801d0962070400281ef05521afc08f833b025604a40c181cd01e6174402b83e710ce15548188577074a47d45884021802a00140f7800b00060aa435f84b50042193414b811f006a2d1c36c861d20620eb452c80db229603441078172806b07bc8fa8e72804307bc0018e731006201440687db0fd21f0401083db076248542aa802d249200d41d98aff160a421406d8a50806b2be48f08b10805b1b746bf8af9026a2c42010c039074a036c5888ff1162d006e0038020802b00140f7800b0552001c00a80172042006c00c8021808e02c47d5401b800e01f400180810136086c00380030d7e006c174877f11ce52cc1ae94850e4e3b9c0b083e6802f002c00182a9000e04442588215040a3f54076821b05910056183800503de002c001821f0552001c35f83150026020404d811f0676409c088820100be01bc1f38555109e0eac1d291f71715004e7ea802f006d00360f78e7303de201440687e90f8211344a7400b800a0aa410f80030672003411d800b0d7e) (ReplayFast.packedGroup 1 0x50e001c00186bf000a0aa425a800b000200ac004800f0102003400b801103de008400c4011996e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39190 : (runProg 6 (evenMask 217) (s39190,get4 s39190 0) p39190).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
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
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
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
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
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
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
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
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 46] [60] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6203 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6211 := (m.poolC false [10, 36] [60] 0 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6655 := (m.poolC false [36, 39] [60] 0 0 (by decide))
  have Z6667 := (m.poolC false [36, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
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
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  intro h28 h38 h42 h52 h64 h76 h84 h90 h94 h96 h106 h107 h108 h116 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u102 := (R u38 Z1924 38)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u46 := (R u62 (R u42 (R u38 Z2365 38) 42) 62)
  have u58 := (R u62 (R u57 (R u42 Z2971 42) 57) 62)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s39190 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3758,Z7398,(R u1 Z5 1)⟩,⟨(R (R Z807 u76 76) u96 96),(R (R Z4831 u76 76) u96 96),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨(R u38 Z1718 38),(R Z5437 u96 96),(R u38 Z1718 38),(R u38 Z1718 38)⟩,⟨Z2746,(R Z6808 u28 28),Z2746,Z2746⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z3977 u76 76) u84 84),(R (R Z7550 u52 52) u116 116),(R (R Z191 u76 76) u84 84)⟩,⟨Z1049,Z4959,Z1049,Z1049⟩,⟨(R u38 Z1928 38),Z5564,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2920,Z6932,Z2920,Z2920⟩⟩,⟨⟨Z387,Z4362,(R Z7735 u28 28),Z387⟩,⟨Z1195,(R Z5094 u84 84),Z1195,Z1195⟩,⟨(R u121 Z2128 121),Z5694,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3321,Z7060,Z3321,Z3321⟩⟩,⟨⟨Z652,Z4710,Z652,Z652⟩,⟨Z1447,Z5218,Z1447,Z1447⟩,⟨Z2484,(R Z6195 u28 28),Z2484,Z2484⟩,⟨Z3521,Z7216,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3792,Z7438,(R u65 Z31 65)⟩,⟨(R u65 Z854 65),(R (R Z4870 u76 76) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1766,(R Z5476 u107 107),Z1766,Z1766⟩,⟨(R u62 (R u38 Z2780 38) 62),(R Z6841 u28 28),(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩⟩,⟨⟨Z294,(R Z4030 u76 76),Z7605,Z294⟩,⟨Z1080,(R Z4985 u96 96),Z1080,Z1080⟩,⟨(R u7 Z1993 7),(R Z5591 u96 96),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u57 Z2948 57) u58 58),Z6964,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u42 Z444 42),(R Z4441 u96 96),(R (R Z7774 u52 52) u116 116),(R u42 Z444 42)⟩,⟨(R u57 Z1248 57),(R (R Z5115 u84 84) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 (R (R (R Z2291 u76 76) u106 106) u107 107) 108),(R Z5798 u107 107),(R u108 (R (R (R Z2291 u76 76) u106 106) u107 107) 108),(R u108 (R (R (R Z2291 u76 76) u106 106) u107 107) 108)⟩,⟨Z3375,Z7084,Z3375,Z3375⟩⟩,⟨⟨Z685,(R Z4748 u76 76),Z685,Z685⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5241 u96 96),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u121 Z2538 121),(R (R (R Z6563 u28 28) u52 52) u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3589,(R Z7251 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3832,Z7465,(R u65 Z63 65)⟩,⟨Z917,(R Z4892 u76 76),Z917,Z917⟩,⟨(R Z1816 u107 107),Z5497,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2826,(R (R Z6881 u52 52) u116 116),Z2826,Z2826⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4138 u84 84) u96 96),Z7636,(R u71 Z324 71)⟩,⟨Z1114,(R Z5026 u107 107),Z1114,Z1114⟩,⟨(R u38 Z2032 38),(R Z5629 u96 96),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u121 Z3046 121),(R Z6996 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4486,Z7820,(R (R Z541 u76 76) u107 107)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R Z5157 u84 84) u107 107),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2336,Z5824,Z2336,Z2336⟩,⟨Z3428,(R (R Z7150 u52 52) u116 116),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4771 u76 76) u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1579 u63 63),(R Z5281 u107 107),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2605,(R (R Z6729 u52 52) u116 116),Z2605,Z2605⟩,⟨Z3619,(R (R Z7281 u52 52) u116 116),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3868,Z7506,(R u71 (R u65 Z125 65) 71)⟩,⟨Z971,(R Z4918 u84 84),Z971,Z971⟩,⟨Z1857,Z5525,Z1857,Z1857⟩,⟨(R u127 Z2862 127),Z6906,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u7 Z340 7),Z4208,(R Z7689 u28 28),(R u7 Z340 7)⟩,⟨(R u7 Z1146 7),Z5054,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2075,(R Z5672 u107 107),Z2075,Z2075⟩,⟨(R u62 Z3183 62),Z7026,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨Z620,Z4623,Z620,Z620⟩,⟨Z1373,(R Z5178 u84 84),Z1373,Z1373⟩,⟨(R Z2426 u63 63),Z5855,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3470,Z7191,Z3470,Z3470⟩⟩,⟨⟨Z754,(R Z4809 u76 76),Z754,Z754⟩,⟨Z1659,Z5304,Z1659,Z1659⟩,⟨Z2656,(R Z6769 u28 28),Z2656,Z2656⟩,⟨Z3713,Z7326,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3762,Z7411,(R u65 Z19 65)⟩,⟨(R u1 Z814 1),(R (R Z4835 u76 76) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u42 Z1726 42),(R Z5441 u96 96),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2757,Z6813,Z2757,Z2757⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z3982 u76 76),(R (R Z7564 u52 52) u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1058,Z4964,Z1058,Z1058⟩,⟨(R u38 Z1937 38),Z5569,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R (R Z2929 u116 116) u128 128),(R Z6936 u28 28),(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u1 Z405 1),Z4393,(R (R (R Z7746 u28 28) u52 52) u116 116),(R u1 Z405 1)⟩,⟨Z1203,(R Z5099 u84 84),Z1203,Z1203⟩,⟨(R (R (R (R u42 Z2159 42) u44 44) u46 46) u58 58),Z5699,(R (R (R (R u42 Z2159 42) u44 44) u46 46) u58 58),(R (R (R (R u42 Z2159 42) u44 44) u46 46) u58 58)⟩,⟨Z3335,Z7068,Z3335,Z3335⟩⟩,⟨⟨Z657,Z4724,Z657,Z657⟩,⟨Z1461,Z5223,Z1461,Z1461⟩,⟨(R u108 Z2491 108),Z6271,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3527,Z7227,Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z35,Z3806,(R Z7444 u28 28),Z35⟩,⟨Z868,(R Z4877 u76 76),Z868,Z868⟩,⟨Z1773,Z5482,Z1773,Z1773⟩,⟨(R u62 Z2787 62),Z6850,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4038 u76 76),Z7613,(R Z298 u102 102)⟩,⟨Z1086,(R Z4989 u96 96),Z1086,Z1086⟩,⟨(R u71 Z2007 71),(R Z5595 u96 96),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2961 121),(R Z6972 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4448 u96 96),Z7782,(R u90 Z472 90)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R (R Z5121 u84 84) u96 96),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2295,(R Z5805 u107 107),Z2295,Z2295⟩,⟨Z3384,Z7101,Z3384,Z3384⟩⟩,⟨⟨Z693,(R (R Z4754 u76 76) u84 84),Z693,Z693⟩,⟨(R u62 Z1510 62),(R Z5245 u96 96),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u121 Z2547 121),Z6655,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3595,(R (R Z7263 u52 52) u116 116),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3839,(R (R Z7472 u52 52) u116 116),(R u65 Z67 65)⟩,⟨Z926,(R Z4898 u76 76),Z926,Z926⟩,⟨Z1822,Z5504,Z1822,Z1822⟩,⟨Z2832,Z6889,Z2832,Z2832⟩⟩,⟨⟨(R u71 Z328 71),(R Z4158 u84 84),(R (R (R Z7650 u28 28) u52 52) u116 116),(R u71 Z328 71)⟩,⟨(R Z1123 u94 94),Z5034,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2038,(R Z5634 u96 96),Z2038,Z2038⟩,⟨(R u121 Z3059 121),Z7004,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z547,Z4498,Z7834,Z547⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R Z5162 u84 84) u107 107),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R Z2346 u125 125),Z5832,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3439,Z7158,Z3439,Z3439⟩⟩,⟨⟨(R u7 Z723 7),(R Z4777 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u127 Z1597 127),Z5286,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R Z2611 u122 122),(R Z6738 u28 28),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3645,Z7293,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z152,Z3876,(R (R Z7520 u52 52) u116 116),Z152⟩,⟨(R (R Z992 u28 28) u52 52),(R Z4924 u96 96),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1871,Z5529,Z1871,Z1871⟩,⟨(R u127 Z2869 127),Z6911,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u7 Z344 7),Z4232,Z7698,(R u7 Z344 7)⟩,⟨(R u71 Z1161 71),(R Z5061 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2079 u102 102),(R Z5676 u107 107),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z7038,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨Z626,Z4650,Z626,Z626⟩,⟨Z1378,(R Z5184 u84 84),Z1378,Z1378⟩,⟨(R u127 Z2437 127),Z5864,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3489,Z7195,Z3489,Z3489⟩⟩,⟨⟨Z771,(R Z4814 u76 76),Z771,Z771⟩,⟨(R u65 Z1689 65),Z5310,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2660 u116 116),Z6782,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3719,(R Z7343 u28 28),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3776,Z7417,(R u65 Z23 65)⟩,⟨(R u1 Z827 1),(R Z4842 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1754,Z5448,Z1754,Z1754⟩,⟨(R Z2766 u125 125),Z6822,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z3996 u76 76),(R Z7578 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1072,Z4972,Z1072,Z1072⟩,⟨(R (R u38 Z1950 38) u46 46),Z5574,(R (R u38 Z1950 38) u46 46),(R (R u38 Z1950 38) u46 46)⟩,⟨(R u57 Z2940 57),Z6940,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4400,(R (R (R Z7752 u28 28) u52 52) u116 116),(R u65 Z422 65)⟩,⟨Z1224,(R (R Z5106 u84 84) u107 107),Z1224,Z1224⟩,⟨Z2206,Z5705,Z2206,Z2206⟩,⟨Z3351,(R Z7072 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z664,(R Z4737 u76 76),Z664,Z664⟩,⟨Z1472,Z5229,Z1472,Z1472⟩,⟨(R Z2504 u128 128),(R (R Z6343 u52 52) u116 116),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3545,(R Z7238 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3824,(R Z7450 u28 28),(R u1 Z39 1)⟩,⟨Z887,(R Z4883 u76 76),Z887,Z887⟩,⟨Z1782,Z5488,Z1782,Z1782⟩,⟨(R u126 Z2800 126),(R (R Z6861 u52 52) u116 116),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4050 u84 84),Z7620,(R u7 Z306 7)⟩,⟨Z1098,Z4996,Z1098,Z1098⟩,⟨(R u71 Z2016 71),(R (R Z5619 u96 96) u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3018,(R (R Z6980 u52 52) u116 116),Z3018,Z3018⟩⟩,⟨⟨Z497,(R Z4458 u96 96),Z7800,Z497⟩,⟨(R u121 Z1276 121),(R (R Z5125 u84 84) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2319 u46 46),(R Z5812 u107 107),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3390,Z7112,Z3390,Z3390⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4760 u76 76) u84 84),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1553,Z5253,Z1553,Z1553⟩,⟨Z2556,Z6716,Z2556,Z2556⟩,⟨Z3610,Z7269,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3858,Z7478,(R u65 Z71 65)⟩,⟨Z942,(R Z4906 u84 84),Z942,Z942⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z5513 u96 96),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2852,Z6895,Z2852,Z2852⟩⟩,⟨⟨(R u71 Z332 71),(R Z4170 u84 84),Z7667,(R u71 Z332 71)⟩,⟨(R Z1128 u94 94),Z5039,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u38 Z2046 38),(R Z5639 u96 96),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z7014 u52 52) u116 116),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4592 u107 107),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R Z1363 u28 28),(R Z5168 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 Z2390 126),Z5839,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3446,(R (R Z7165 u52 52) u116 116),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z739 71),(R Z4782 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1609,Z5292,Z1609,Z1609⟩,⟨Z2630,Z6753,Z2630,Z2630⟩,⟨Z3675,Z7298,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z162,Z3881,Z7533,Z162⟩,⟨Z1028,Z4931,Z1028,Z1028⟩,⟨Z1914,(R Z5553 u107 107),Z1914,Z1914⟩,⟨Z2894,Z6919,Z2894,Z2894⟩⟩,⟨⟨(R u71 Z364 71),Z4248,Z7712,(R u71 Z364 71)⟩,⟨(R u71 Z1169 71),(R Z5067 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2083,Z5682,Z2083,Z2083⟩,⟨(R u127 Z3257 127),Z7047,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z632,Z4666,Z632,Z632⟩,⟨Z1388,(R Z5190 u84 84),Z1388,Z1388⟩,⟨Z2454,Z5987,Z2454,Z2454⟩,⟨Z3501,Z7203,Z3501,Z3501⟩⟩,⟨⟨Z778,(R Z4820 u76 76),Z778,Z778⟩,⟨(R u65 Z1698 65),Z5425,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2664 u116 116),(R (R Z6791 u52 52) u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3737,Z7364,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3783,Z7422,(R u65 Z27 65)⟩,⟨(R u65 Z847 65),(R Z4846 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1762 u106 106),Z5452,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2771 u125 125),Z6833,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z268,(R Z4018 u76 76),(R Z7591 u28 28),Z268⟩,⟨Z1076,Z4977,Z1076,Z1076⟩,⟨(R u7 Z1986 7),Z5582,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2944 57),Z6950,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4422 u96 96),(R Z7758 u28 28),(R u65 Z430 65)⟩,⟨(R Z1232 u96 96),(R Z5110 u84 84),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R Z2213 u44 44),(R Z5792 u107 107),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3357,Z7076,Z3357,Z3357⟩⟩,⟨⟨Z679,(R Z4743 u76 76),Z679,Z679⟩,⟨Z1490,(R Z5235 u96 96),Z1490,Z1490⟩,⟨(R u57 Z2518 57),Z6471,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3572,(R (R Z7246 u52 52) u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3828,(R (R Z7459 u52 52) u116 116),(R u1 Z43 1)⟩,⟨(R u90 Z907 90),(R Z4887 u76 76),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1797,Z5492,Z1797,Z1797⟩,⟨(R u126 Z2813 126),Z6871,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4108,(R (R Z7625 u52 52) u116 116),(R u71 Z319 71)⟩,⟨Z1103,Z5000,Z1103,Z1103⟩,⟨(R u71 Z2022 71),(R (R Z5623 u96 96) u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3032 57),Z6986,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z514,(R Z4478 u107 107),(R (R Z7810 u52 52) u116 116),Z514⟩,⟨(R u90 Z1316 90),(R Z5133 u84 84),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2325,Z5819,Z2325,Z2325⟩,⟨Z3422,Z7139,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4765 u76 76) u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1564,(R Z5277 u107 107),Z1564,Z1564⟩,⟨(R Z2585 u58 58),Z6720,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3615,Z7275,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3862,(R (R Z7488 u52 52) u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z966 u84 84),(R (R Z4912 u84 84) u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u108 Z1849 108),(R Z5518 u96 96),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u127 Z2856 127),Z6902,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4182 u84 84),(R (R Z7676 u52 52) u116 116),(R u7 Z336 7)⟩,⟨(R u7 Z1139 7),Z5045,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2062,(R Z5645 u96 96),Z2062,Z2062⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R Z7020 u52 52) u116 116),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z602,(R Z4614 u107 107),Z602,Z602⟩,⟨Z1368,(R Z5173 u84 84),Z1368,Z1368⟩,⟨Z2403,Z5845,Z2403,Z2403⟩,⟨Z3454,Z7179,Z3454,Z3454⟩⟩,⟨⟨(R u71 Z746 71),(R Z4805 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5296,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R Z2635 u52 52),Z6758,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3707,Z7302,Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z166,Z3947,Z7541,Z166⟩,⟨Z1041,Z4935,Z1041,Z1041⟩,⟨(R Z1922 u102 102),Z5559,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2904 u52 52) u64 64),Z6924,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z368 71),Z4342,(R (R Z7721 u52 52) u116 116),(R u71 Z368 71)⟩,⟨(R u71 Z1175 71),(R Z5088 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 (R u42 Z2093 42) 57),Z5687,(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z7055,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z647,Z4680,Z647,Z647⟩,⟨Z1392,(R Z5213 u107 107),Z1392,Z1392⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z6023 u52 52) u116 116),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3512,Z7209,Z3512,Z3512⟩⟩,⟨⟨Z788,(R Z4824 u76 76),Z788,Z788⟩,⟨(R u65 Z1704 65),Z5429,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2740,Z6800,Z2740,Z2740⟩,⟨Z3753,Z7383,Z3753,Z3753⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3759,Z7400,(R u1 Z6 1)⟩,⟨(R Z808 u96 96),(R (R Z4832 u76 76) u96 96),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u42 Z1720 42),(R Z5438 u96 96),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨Z2748,Z6810,Z2748,Z2748⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z3978 u76 76) u84 84),Z7552,(R (R Z192 u76 76) u84 84)⟩,⟨Z1051,Z4960,Z1051,Z1051⟩,⟨(R u38 Z1930 38),Z5566,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R (R Z2925 u116 116) u128 128),Z6933,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨(R u1 Z389 1),Z4364,(R Z7741 u28 28),(R u1 Z389 1)⟩,⟨Z1197,(R Z5095 u84 84),Z1197,Z1197⟩,⟨(R (R Z2131 u106 106) u107 107),Z5695,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3325,Z7061,Z3325,Z3325⟩⟩,⟨⟨Z653,Z4714,Z653,Z653⟩,⟨Z1455,Z5219,Z1455,Z1455⟩,⟨(R u108 Z2485 108),Z6203,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3522,(R Z7217 u28 28),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3801,Z7439,(R u65 Z32 65)⟩,⟨(R u65 Z856 65),(R (R Z4872 u76 76) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1768,(R Z5477 u107 107),Z1768,Z1768⟩,⟨(R u62 Z2781 62),(R Z6842 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4033 u76 76),Z7607,(R Z295 u102 102)⟩,⟨Z1081,(R Z4986 u96 96),Z1081,Z1081⟩,⟨(R u7 Z1995 7),(R Z5592 u96 96),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2955 121),Z6965,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u42 Z453 42),(R Z4442 u96 96),Z7776,(R u42 Z453 42)⟩,⟨(R u57 Z1251 57),(R (R (R Z5118 u84 84) u96 96) u107 107),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u108 (R (R (R Z2292 u76 76) u106 106) u107 107) 108),(R Z5802 u107 107),(R u108 (R (R (R Z2292 u76 76) u106 106) u107 107) 108),(R u108 (R (R (R Z2292 u76 76) u106 106) u107 107) 108)⟩,⟨Z3376,Z7089,Z3376,Z3376⟩⟩,⟨⟨Z687,(R Z4749 u76 76),Z687,Z687⟩,⟨(R Z1499 u125 125),(R Z5242 u96 96),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u121 Z2541 121),Z6579,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3591,(R Z7254 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3833,(R (R Z7466 u52 52) u116 116),(R u65 Z64 65)⟩,⟨Z919,(R Z4894 u76 76),Z919,Z919⟩,⟨(R Z1817 u107 107),Z5499,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2828,(R (R Z6883 u52 52) u116 116),Z2828,Z2828⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4140 u84 84) u96 96),Z7637,(R u71 Z325 71)⟩,⟨Z1115,(R Z5027 u107 107),Z1115,Z1115⟩,⟨(R u38 Z2033 38),(R Z5630 u96 96),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u121 Z3048 121),(R (R (R Z6999 u28 28) u52 52) u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4489,Z7824,(R (R Z543 u76 76) u107 107)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R Z5158 u84 84) u107 107),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R Z2342 u125 125),Z5825,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3433,Z7152,Z3433,Z3433⟩⟩,⟨⟨(R u7 Z719 7),(R Z4772 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u127 Z1592 127),(R Z5282 u107 107),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R (R Z2607 u116 116) u122 122),Z6732,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3620,Z7282,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3873,(R (R Z7510 u52 52) u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨Z973,(R Z4919 u84 84),Z973,Z973⟩,⟨(R u108 Z1859 108),Z5526,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u127 Z2865 127),(R Z6907 u28 28),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4218 u107 107),(R Z7691 u28 28),(R u7 Z341 7)⟩,⟨(R u7 Z1148 7),(R Z5058 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2076,(R Z5673 u107 107),Z2076,Z2076⟩,⟨(R u62 Z3192 62),(R (R Z7029 u52 52) u116 116),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z621,Z4634,Z621,Z621⟩,⟨Z1374,(R Z5179 u84 84),Z1374,Z1374⟩,⟨(R u127 Z2430 127),Z5857,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3471,(R Z7192 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z758,(R Z4810 u76 76),Z758,Z758⟩,⟨(R u1 Z1663 1),Z5305,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2657,Z6773,Z2657,Z2657⟩,⟨Z3715,Z7329,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3763,Z7412,(R u65 Z20 65)⟩,⟨(R u1 Z817 1),(R (R Z4836 u76 76) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u42 (R u38 Z1729 38) 42),(R Z5445 u107 107),(R u42 (R u38 Z1729 38) 42),(R u42 (R u38 Z1729 38) 42)⟩,⟨Z2758,Z6815,Z2758,Z2758⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z3990 u76 76),(R (R Z7566 u52 52) u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1064,(R Z4966 u96 96),Z1064,Z1064⟩,⟨(R (R u38 Z1945 38) u46 46),Z5570,(R (R u38 Z1945 38) u46 46),(R (R u38 Z1945 38) u46 46)⟩,⟨(R (R Z2930 u116 116) u128 128),Z6937,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z415 65),Z4394,(R Z7747 u28 28),(R u65 Z415 65)⟩,⟨Z1205,(R Z5100 u84 84),Z1205,Z1205⟩,⟨(R (R (R u42 Z2160 42) u44 44) u58 58),Z5700,(R (R (R u42 Z2160 42) u44 44) u58 58),(R (R (R u42 Z2160 42) u44 44) u58 58)⟩,⟨Z3337,Z7069,Z3337,Z3337⟩⟩,⟨⟨Z658,(R (R Z4733 u76 76) u84 84),Z658,Z658⟩,⟨Z1464,(R Z5226 u107 107),Z1464,Z1464⟩,⟨(R u108 Z2493 108),Z6307,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3528,(R Z7228 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3809,(R Z7446 u28 28),(R u1 Z36 1)⟩,⟨Z877,(R Z4879 u76 76),Z877,Z877⟩,⟨Z1776,Z5484,Z1776,Z1776⟩,⟨(R u62 (R u38 Z2789 38) 62),(R (R Z6854 u52 52) u116 116),(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4040 u76 76),Z7615,(R u7 Z302 7)⟩,⟨Z1088,(R Z4993 u107 107),Z1088,Z1088⟩,⟨(R u71 Z2010 71),(R Z5596 u96 96),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2962 121),Z6973,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u90 Z483 90),(R Z4450 u96 96),Z7784,(R u90 Z483 90)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5122 u84 84) u96 96),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2310,(R Z5808 u107 107),Z2310,Z2310⟩,⟨Z3385,Z7104,Z3385,Z3385⟩⟩,⟨⟨Z696,(R (R (R Z4755 u76 76) u84 84) u96 96),Z696,Z696⟩,⟨(R u62 Z1515 62),(R Z5249 u107 107),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u121 Z2548 121),(R (R Z6667 u52 52) u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3596,Z7265,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3840,Z7474,(R u65 Z68 65)⟩,⟨Z930,(R Z4899 u76 76),Z930,Z930⟩,⟨Z1825,Z5506,Z1825,Z1825⟩,⟨Z2848,Z6892,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z329 71),(R Z4162 u84 84),Z7654,(R u71 Z329 71)⟩,⟨(R Z1124 u94 94),Z5036,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u38 Z2041 38),(R Z5635 u96 96),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z3071,(R (R Z7007 u52 52) u116 116),Z3071,Z3071⟩⟩,⟨⟨Z548,Z4502,(R (R Z7840 u52 52) u116 116),Z548⟩,⟨Z1341,(R (R Z5163 u84 84) u107 107),Z1341,Z1341⟩,⟨(R Z2347 u125 125),Z5833,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3441,Z7160,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z725 7),(R Z4778 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u127 Z1598 127),Z5288,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R (R Z2612 u116 116) u122 122),Z6742,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3649,Z7294,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z155,Z3877,(R Z7525 u28 28),Z155⟩,⟨(R (R Z994 u28 28) u52 52),Z4925,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u38 Z1873 38),Z5530,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2874,Z6912,Z2874,Z2874⟩⟩,⟨⟨(R u71 Z361 71),Z4238,Z7699,(R u71 Z361 71)⟩,⟨(R u71 Z1163 71),(R (R Z5064 u84 84) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2080 u102 102),(R Z5677 u107 107),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u127 Z3254 127),Z7042,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z628,Z4654,Z628,Z628⟩,⟨Z1379,(R Z5185 u84 84),Z1379,Z1379⟩,⟨(R u127 Z2441 127),Z5866,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3491,Z7196,Z3491,Z3491⟩⟩,⟨⟨Z774,(R (R Z4817 u76 76) u107 107),Z774,Z774⟩,⟨(R u65 Z1692 65),(R Z5418 u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2661 u116 116),(R Z6783 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3722,Z7347,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3778,Z7418,(R u65 Z24 65)⟩,⟨(R u65 Z840 65),(R Z4843 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1759 u102 102) u106 106),Z5449,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R Z2767 u125 125),Z6823,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z3998 u76 76) u96 96),Z7581,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1073,Z4973,Z1073,Z1073⟩,⟨Z1977,Z5575,Z1977,Z1977⟩,⟨(R u57 Z2941 57),Z6941,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4408,(R Z7754 u28 28),(R u65 Z424 65)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5107 u84 84),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2207,(R Z5789 u107 107),Z2207,Z2207⟩,⟨Z3352,Z7073,Z3352,Z3352⟩⟩,⟨⟨Z666,(R (R Z4738 u76 76) u96 96),Z666,Z666⟩,⟨Z1484,Z5231,Z1484,Z1484⟩,⟨Z2507,Z6379,Z2507,Z2507⟩,⟨Z3546,Z7240,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3825,(R (R (R Z7451 u28 28) u52 52) u116 116),(R u1 Z40 1)⟩,⟨(R u90 Z895 90),(R Z4884 u76 76),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1787,Z5489,Z1787,Z1787⟩,⟨(R u126 Z2803 126),Z6863,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4070 u96 96),(R (R Z7621 u52 52) u116 116),(R u7 Z315 7)⟩,⟨Z1100,Z4997,Z1100,Z1100⟩,⟨(R u71 Z2018 71),(R (R Z5620 u96 96) u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3020 57),(R Z6982 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z500,(R Z4460 u96 96),(R (R Z7801 u52 52) u116 116),Z500⟩,⟨(R u121 Z1277 121),(R (R Z5129 u84 84) u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2320 u46 46),(R Z5814 u107 107),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3412,Z7122,Z3412,Z3412⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4761 u76 76) u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1554,Z5254,Z1554,Z1554⟩,⟨Z2560,Z6717,Z2560,Z2560⟩,⟨Z3611,(R (R Z7270 u52 52) u116 116),Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z87,Z3859,Z7480,Z87⟩,⟨Z943,(R Z4907 u84 84),Z943,Z943⟩,⟨Z1845,(R Z5514 u96 96),Z1845,Z1845⟩,⟨(R u127 Z2853 127),Z6896,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4174 u84 84),Z7668,(R u71 Z333 71)⟩,⟨(R u7 Z1132 7),Z5042,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2047,(R Z5640 u96 96),Z2047,Z2047⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z7015,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4594 u107 107),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R Z1364 u28 28),(R Z5169 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2396 u102 102) u106 106),Z5840,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3447,(R (R Z7170 u52 52) u116 116),Z3447,Z3447⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4800 u76 76) u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1614,Z5293,Z1614,Z1614⟩,⟨Z2631,(R Z6754 u28 28),Z2631,Z2631⟩,⟨Z3677,Z7299,Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z163,(R Z3895 u76 76),Z7534,Z163⟩,⟨Z1030,Z4932,Z1030,Z1030⟩,⟨(R Z1919 u102 102),(R Z5555 u107 107),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2899 u52 52) u64 64),Z6920,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4318 u96 96),Z7713,(R u71 Z365 71)⟩,⟨(R u71 Z1171 71),(R Z5069 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 (R u42 Z2086 42) 57),Z5683,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R Z7051 u52 52) u116 116),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨Z635,Z4677,Z635,Z635⟩,⟨Z1389,Z5208,Z1389,Z1389⟩,⟨Z2463,Z6003,Z2463,Z2463⟩,⟨Z3503,Z7204,Z3503,Z3503⟩⟩,⟨⟨Z779,(R Z4821 u76 76),Z779,Z779⟩,⟨(R u65 Z1700 65),Z5426,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2665,Z6793,Z2665,Z2665⟩,⟨Z3738,(R (R Z7375 u52 52) u116 116),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3784,Z7428,(R u65 Z28 65)⟩,⟨(R u65 Z849 65),(R Z4847 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5473 u107 107),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2772,Z6834,Z2772,Z2772⟩⟩,⟨⟨Z285,(R Z4022 u76 76),(R (R (R Z7595 u28 28) u52 52) u116 116),Z285⟩,⟨Z1077,(R Z4979 u96 96),Z1077,Z1077⟩,⟨(R u7 Z1987 7),Z5584,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2945 57),Z6953,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4424 u96 96),(R (R (R Z7761 u28 28) u52 52) u116 116),(R u65 Z431 65)⟩,⟨(R (R Z1233 u84 84) u96 96),(R Z5111 u84 84),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R u108 Z2285 108),(R Z5793 u107 107),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3359,Z7077,Z3359,Z3359⟩⟩,⟨⟨Z680,(R Z4745 u76 76),Z680,Z680⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5238 u96 96) u107 107),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u57 Z2521 57),(R Z6495 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3574,Z7247,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3829,Z7461,(R u1 Z44 1)⟩,⟨(R u90 Z908 90),(R Z4889 u76 76),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R Z1813 u107 107),Z5494,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u126 Z2816 126),(R (R Z6872 u52 52) u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z320 71),Z4116,(R (R Z7630 u52 52) u116 116),(R u71 Z320 71)⟩,⟨Z1105,(R Z5021 u107 107),Z1105,Z1105⟩,⟨(R u71 Z2023 71),(R Z5625 u96 96),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3033 57),Z6987,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z515,Z4481,(R (R Z7815 u52 52) u116 116),Z515⟩,⟨(R u90 Z1317 90),(R Z5134 u84 84),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2330,Z5820,Z2330,Z2330⟩,⟨Z3424,(R (R Z7143 u52 52) u116 116),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4766 u76 76) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1574,(R Z5278 u107 107),Z1574,Z1574⟩,⟨(R (R Z2586 u52 52) u58 58),Z6723,(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,⟨Z3616,(R (R Z7276 u52 52) u116 116),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3863,Z7495,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z967 u84 84),(R Z4914 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1851,(R Z5519 u96 96),Z1851,Z1851⟩,⟨Z2858,Z6903,Z2858,Z2858⟩⟩,⟨⟨(R u7 Z337 7),Z4194,Z7677,(R u7 Z337 7)⟩,⟨(R u7 Z1141 7),Z5049,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2064,(R Z5647 u96 96),Z2064,Z2064⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7022,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z609,(R Z4616 u107 107),Z609,Z609⟩,⟨Z1369,(R Z5174 u84 84),Z1369,Z1369⟩,⟨Z2412,Z5847,Z2412,Z2412⟩,⟨Z3456,Z7181,Z3456,Z3456⟩⟩,⟨⟨(R u71 Z748 71),(R Z4806 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1629 u28 28) u64 64),Z5299,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2651,Z6759,Z2651,Z2651⟩,⟨Z3708,Z7314,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3967,(R (R Z7544 u52 52) u116 116),(R (R Z188 u76 76) u84 84)⟩,⟨Z1044,Z4952,Z1044,Z1044⟩,⟨Z1923,Z5560,Z1923,Z1923⟩,⟨Z2907,Z6925,Z2907,Z2907⟩⟩,⟨⟨(R u71 Z369 71),Z4348,(R (R Z7725 u52 52) u116 116),(R u71 Z369 71)⟩,⟨Z1182,(R (R Z5089 u84 84) u96 96),Z1182,Z1182⟩,⟨(R u57 Z2095 57),Z5688,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7056,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨Z649,Z4682,Z649,Z649⟩,⟨Z1393,Z5214,Z1393,Z1393⟩,⟨(R (R Z2479 u44 44) u64 64),Z6051,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3515,Z7210,Z3515,Z3515⟩⟩,⟨⟨Z799,(R (R Z4826 u76 76) u96 96),Z799,Z799⟩,⟨Z1712,(R Z5431 u96 96),Z1712,Z1712⟩,⟨Z2741,(R (R Z6804 u52 52) u116 116),Z2741,Z2741⟩,⟨Z3754,Z7385,Z3754,Z3754⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3760,Z7405,(R u1 Z15 1)⟩,⟨(R (R Z809 u76 76) u96 96),(R (R Z4833 u76 76) u96 96),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R u42 (R u38 Z1723 38) 42),(R Z5439 u96 96),(R u42 (R u38 Z1723 38) 42),(R u42 (R u38 Z1723 38) 42)⟩,⟨Z2749,Z6811,Z2749,Z2749⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z3979 u76 76) u84 84),(R (R Z7555 u52 52) u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1053,Z4962,Z1053,Z1053⟩,⟨(R u38 Z1931 38),Z5567,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R (R Z2926 u116 116) u128 128),Z6934,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4386 u107 107),(R Z7742 u28 28),(R u1 Z392 1)⟩,⟨Z1199,(R Z5096 u84 84),Z1199,Z1199⟩,⟨(R u42 Z2145 42),Z5696,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z3326,Z7062,Z3326,Z3326⟩⟩,⟨⟨Z654,Z4716,Z654,Z654⟩,⟨Z1458,Z5220,Z1458,Z1458⟩,⟨(R u108 Z2487 108),Z6211,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3524,Z7221,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3803,Z7441,(R u65 Z33 65)⟩,⟨Z859,(R (R Z4873 u76 76) u107 107),Z859,Z859⟩,⟨Z1770,(R Z5478 u107 107),Z1770,Z1770⟩,⟨(R u62 Z2783 62),(R Z6845 u28 28),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4034 u76 76),(R (R Z7610 u52 52) u116 116),(R Z296 u102 102)⟩,⟨Z1082,(R Z4987 u96 96),Z1082,Z1082⟩,⟨(R u7 Z1996 7),(R Z5593 u96 96),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2956 121),Z6968,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u42 Z455 42),(R Z4444 u96 96),Z7777,(R u42 Z455 42)⟩,⟨(R Z1256 u26 26),(R (R Z5119 u84 84) u96 96),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u108 (R (R Z2293 u76 76) u107 107) 108),(R Z5803 u107 107),(R u108 (R (R Z2293 u76 76) u107 107) 108),(R u108 (R (R Z2293 u76 76) u107 107) 108)⟩,⟨Z3378,(R (R Z7093 u52 52) u116 116),Z3378,Z3378⟩⟩,⟨⟨Z689,(R (R Z4751 u76 76) u84 84),Z689,Z689⟩,⟨(R u62 Z1504 62),(R Z5243 u96 96),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u121 Z2542 121),Z6611,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3593,(R (R (R Z7255 u28 28) u52 52) u116 116),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3835,Z7468,(R u65 Z65 65)⟩,⟨Z922,(R Z4895 u76 76),Z922,Z922⟩,⟨Z1818,Z5501,Z1818,Z1818⟩,⟨Z2829,Z6887,Z2829,Z2829⟩⟩,⟨⟨(R u71 Z326 71),(R Z4142 u84 84),(R (R Z7641 u52 52) u116 116),(R u71 Z326 71)⟩,⟨Z1118,Z5030,Z1118,Z1118⟩,⟨Z2035,(R Z5632 u96 96),Z2035,Z2035⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7000 u28 28),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4491,(R (R Z7825 u52 52) u116 116),(R (R Z544 u76 76) u107 107)⟩,⟨(R (R u90 Z1338 90) u122 122),(R (R Z5159 u84 84) u107 107),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R Z2344 u125 125),Z5826,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3434,Z7153,Z3434,Z3434⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4775 u76 76) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u127 Z1594 127),(R Z5283 u107 107),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R (R Z2608 u116 116) u122 122),Z6733,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3623,(R (R Z7285 u52 52) u116 116),Z3623,Z3623⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3874,Z7513,(R u71 (R u65 Z127 65) 71)⟩,⟨Z976,Z4922,Z976,Z976⟩,⟨(R u108 Z1862 108),Z5527,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u127 Z2866 127),Z6909,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u7 Z342 7),Z4222,(R Z7692 u28 28),(R u7 Z342 7)⟩,⟨(R u7 Z1149 7),(R Z5059 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2077 u102 102),(R Z5674 u107 107),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R (R u62 (R (R Z3194 u46 46) u58 58) 62) u64 64),(R (R Z7034 u52 52) u116 116),(R (R u62 (R (R Z3194 u46 46) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u46 46) u58 58) 62) u64 64)⟩⟩,⟨⟨Z623,Z4642,Z623,Z623⟩,⟨Z1375,(R Z5180 u84 84),Z1375,Z1375⟩,⟨Z2431,Z5858,Z2431,Z2431⟩,⟨Z3472,Z7193,Z3472,Z3472⟩⟩,⟨⟨Z764,(R Z4811 u76 76),Z764,Z764⟩,⟨(R u1 Z1672 1),Z5307,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2658,Z6779,Z2658,Z2658⟩,⟨Z3716,Z7332,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3764,(R Z7413 u28 28),(R u65 Z21 65)⟩,⟨(R u1 Z823 1),(R (R Z4840 u76 76) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u42 (R u38 Z1730 38) 42),Z5446,(R u42 (R u38 Z1730 38) 42),(R u42 (R u38 Z1730 38) 42)⟩,⟨Z2761,(R (R Z6816 u52 52) u116 116),Z2761,Z2761⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z3992 u76 76),Z7572,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1067,Z4967,Z1067,Z1067⟩,⟨(R (R u38 Z1948 38) u46 46),Z5572,(R (R u38 Z1948 38) u46 46),(R (R u38 Z1948 38) u46 46)⟩,⟨(R u57 Z2938 57),Z6938,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4395,(R Z7748 u28 28),(R u65 Z418 65)⟩,⟨Z1207,(R (R Z5102 u84 84) u96 96),Z1207,Z1207⟩,⟨(R (R (R u42 Z2161 42) u46 46) u58 58),Z5702,(R (R (R u42 Z2161 42) u46 46) u58 58),(R (R (R u42 Z2161 42) u46 46) u58 58)⟩,⟨Z3339,Z7070,Z3339,Z3339⟩⟩,⟨⟨Z660,(R Z4734 u76 76),Z660,Z660⟩,⟨Z1469,Z5227,Z1469,Z1469⟩,⟨Z2495,Z6319,Z2495,Z2495⟩,⟨Z3531,Z7232,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3821,(R Z7447 u28 28),(R u1 Z37 1)⟩,⟨Z880,(R Z4880 u76 76),Z880,Z880⟩,⟨Z1777,Z5485,Z1777,Z1777⟩,⟨(R u62 Z2790 62),Z6857,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4042 u76 76),(R (R Z7616 u52 52) u116 116),(R u7 Z304 7)⟩,⟨Z1090,Z4994,Z1090,Z1090⟩,⟨(R u71 Z2012 71),(R (R Z5617 u96 96) u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2963 121),Z6974,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z4452 u96 96),(R (R Z7785 u52 52) u116 116),(R (R Z488 u76 76) u106 106)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5123 u84 84) u96 96),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R Z2316 u46 46),(R Z5809 u107 107),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3386,(R (R Z7105 u52 52) u116 116),Z3386,Z3386⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4756 u76 76) u84 84),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u62 Z1516 62),Z5250,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u121 Z2550 121),Z6713,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3608,Z7266,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3841,Z7476,(R u65 Z69 65)⟩,⟨Z938,(R Z4901 u76 76),Z938,Z938⟩,⟨Z1831,(R Z5509 u96 96),Z1831,Z1831⟩,⟨(R Z2849 u63 63),Z6893,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4164 u84 84),Z7661,(R u71 Z330 71)⟩,⟨(R Z1126 u94 94),Z5037,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u38 Z2042 38),(R Z5636 u96 96),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z7009,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z551,Z4504,Z551,Z551⟩,⟨Z1358,(R Z5165 u84 84),Z1358,Z1358⟩,⟨(R u126 Z2377 126),Z5835,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3443,(R (R Z7161 u52 52) u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z733 71),(R Z4780 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1600 u96 96),Z5289,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2613,(R (R Z6746 u52 52) u116 116),Z2613,Z2613⟩,⟨Z3653,Z7295,Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z158,Z3878,(R (R (R Z7529 u28 28) u52 52) u116 116),Z158⟩,⟨(R (R Z996 u28 28) u52 52),(R Z4928 u107 107),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u38 Z1876 38),(R Z5551 u107 107),(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨Z2878,(R (R Z6915 u52 52) u116 116),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z362 71),Z4240,(R (R Z7703 u52 52) u116 116),(R u71 Z362 71)⟩,⟨(R u71 Z1165 71),(R Z5065 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2081,Z5680,Z2081,Z2081⟩,⟨(R u127 Z3255 127),(R Z7043 u28 28),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z629,Z4658,Z629,Z629⟩,⟨Z1381,(R Z5187 u84 84),Z1381,Z1381⟩,⟨(R u127 Z2443 127),Z5869,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3498,(R (R Z7200 u52 52) u116 116),Z3498,Z3498⟩⟩,⟨⟨Z775,(R Z4818 u76 76),Z775,Z775⟩,⟨(R u65 Z1694 65),Z5419,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2662 u116 116),Z6785,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3733,(R (R Z7351 u52 52) u116 116),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3780,Z7420,(R u65 Z25 65)⟩,⟨(R u65 Z843 65),(R Z4844 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1760 u102 102) u106 106),Z5450,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R Z2769 u125 125),(R (R Z6827 u52 52) u116 116),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z247,(R Z4002 u76 76),Z7582,Z247⟩,⟨Z1074,Z4975,Z1074,Z1074⟩,⟨(R u7 Z1981 7),Z5579,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2942 57),Z6943,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4414,(R Z7756 u28 28),(R u65 Z427 65)⟩,⟨(R (R Z1230 u84 84) u96 96),(R Z5108 u84 84),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨(R Z2210 u44 44),(R Z5790 u107 107),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3353,Z7074,Z3353,Z3353⟩⟩,⟨⟨(R Z675 u46 46),(R Z4739 u76 76),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1485,Z5232,Z1485,Z1485⟩,⟨(R u57 Z2509 57),Z6407,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3547,Z7242,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3826,Z7455,(R u1 Z41 1)⟩,⟨Z897,(R Z4885 u76 76),Z897,Z897⟩,⟨Z1788,Z5490,Z1788,Z1788⟩,⟨(R u126 Z2807 126),(R (R Z6867 u52 52) u116 116),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4072 u96 96),Z7622,(R u7 Z317 7)⟩,⟨Z1101,Z4998,Z1101,Z1101⟩,⟨(R u71 Z2019 71),(R (R Z5621 u96 96) u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3021 57),Z6983,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z503,(R Z4462 u96 96),(R (R Z7806 u52 52) u116 116),Z503⟩,⟨(R u121 Z1279 121),(R Z5130 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2322,Z5817,Z2322,Z2322⟩,⟨Z3413,(R (R Z7126 u52 52) u116 116),Z3413,Z3413⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z4762 u76 76) u84 84),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1558,Z5255,Z1558,Z1558⟩,⟨(R (R Z2581 u52 52) u58 58),Z6718,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3613,Z7272,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z88,Z3860,(R (R Z7481 u52 52) u116 116),Z88⟩,⟨Z958,(R (R Z4908 u84 84) u96 96),Z958,Z958⟩,⟨(R u108 Z1846 108),(R Z5515 u96 96),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2854,(R (R Z6899 u52 52) u116 116),Z2854,Z2854⟩⟩,⟨⟨Z334,(R Z4178 u84 84),Z7673,Z334⟩,⟨(R u7 Z1135 7),Z5043,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2055,(R Z5641 u96 96),Z2055,Z2055⟩,⟨(R u108 Z3107 108),Z7016,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4602 u107 107),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R Z1365 u28 28),(R Z5170 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2401,Z5841,Z2401,Z2401⟩,⟨Z3451,Z7173,Z3451,Z3451⟩⟩,⟨⟨(R u71 Z742 71),(R Z4801 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1620,Z5294,Z1620,Z1620⟩,⟨Z2632,Z6756,Z2632,Z2632⟩,⟨Z3689,Z7300,Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z164,(R Z3903 u84 84),Z7539,Z164⟩,⟨Z1032,Z4933,Z1032,Z1032⟩,⟨(R Z1920 u102 102),(R Z5556 u107 107),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2900 u52 52) u64 64),Z6921,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4334 u107 107),(R (R Z7716 u52 52) u116 116),(R u71 Z366 71)⟩,⟨(R u71 Z1172 71),(R Z5070 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 (R u42 Z2089 42) 57),Z5684,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7053,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨Z644,Z4678,Z644,Z644⟩,⟨Z1390,(R Z5209 u96 96),Z1390,Z1390⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6007,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3505,Z7207,Z3505,Z3505⟩⟩,⟨⟨Z780,(R Z4822 u76 76),Z780,Z780⟩,⟨(R u65 Z1701 65),Z5427,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2719,Z6794,Z2719,Z2719⟩,⟨Z3739,Z7377,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3786,Z7429,(R u65 Z29 65)⟩,⟨(R u65 Z851 65),(R (R Z4868 u76 76) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z5474 u107 107),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R u62 Z2774 62),(R (R Z6837 u52 52) u116 116),(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨Z287,(R Z4024 u76 76),Z7599,Z287⟩,⟨Z1078,(R (R Z4982 u96 96) u107 107),Z1078,Z1078⟩,⟨(R u7 Z1990 7),(R (R Z5589 u96 96) u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2946 57),(R (R Z6957 u52 52) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z436,(R (R Z4434 u96 96) u107 107),(R (R (R Z7768 u28 28) u52 52) u116 116),Z436⟩,⟨(R (R Z1234 u84 84) u96 96),(R Z5112 u84 84),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨(R u108 (R (R Z2289 u106 106) u107 107) 108),(R Z5794 u107 107),(R u108 (R (R Z2289 u106 106) u107 107) 108),(R u108 (R (R Z2289 u106 106) u107 107) 108)⟩,⟨Z3372,(R (R Z7080 u52 52) u116 116),Z3372,Z3372⟩⟩,⟨⟨Z682,(R Z4746 u76 76),Z682,Z682⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5239 u96 96),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u57 Z2524 57),Z6503,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3575,(R Z7248 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3830,Z7462,(R u1 Z45 1)⟩,⟨(R u90 Z910 90),(R Z4890 u76 76),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1814,Z5495,Z1814,Z1814⟩,⟨(R Z2821 u102 102),Z6873,(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4124 u84 84),(R (R Z7632 u52 52) u116 116),(R u71 Z321 71)⟩,⟨Z1108,(R Z5022 u107 107),Z1108,Z1108⟩,⟨Z2030,(R Z5626 u96 96),Z2030,Z2030⟩,⟨(R u57 Z3034 57),(R (R Z6990 u52 52) u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z519,Z4483,(R (R Z7817 u52 52) u116 116),Z519⟩,⟨(R u90 Z1322 90),(R Z5135 u84 84),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2332,Z5821,Z2332,Z2332⟩,⟨Z3425,Z7146,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z713 7),(R Z4769 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1577 u63 63),(R Z5279 u107 107),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2593,Z6725,Z2593,Z2593⟩,⟨Z3617,Z7278,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3864,(R (R Z7499 u52 52) u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z968 u84 84),(R Z4915 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u108 Z1853 108),(R Z5523 u107 107),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u127 Z2859 127),Z6904,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4202 u96 96),(R (R Z7680 u52 52) u116 116),(R u7 Z338 7)⟩,⟨(R u7 Z1143 7),Z5051,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2073,(R Z5648 u96 96),Z2073,Z2073⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7024,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z615,Z4621,Z615,Z615⟩,⟨Z1370,(R Z5175 u84 84),Z1370,Z1370⟩,⟨Z2423,Z5848,Z2423,Z2423⟩,⟨Z3458,Z7182,Z3458,Z3458⟩⟩,⟨⟨(R u71 Z749 71),(R Z4807 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5300,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2652,(R (R Z6762 u52 52) u116 116),Z2652,Z2652⟩,⟨Z3710,(R Z7322 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z3974 u76 76),Z7546,(R Z189 u76 76)⟩,⟨Z1046,(R Z4953 u96 96),Z1046,Z1046⟩,⟨(R u38 Z1925 38),Z5562,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2908,Z6926,Z2908,Z2908⟩⟩,⟨⟨(R u71 Z370 71),Z4354,(R (R Z7730 u52 52) u116 116),(R u71 Z370 71)⟩,⟨Z1191,(R Z5090 u84 84),Z1191,Z1191⟩,⟨(R u57 Z2100 57),Z5689,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3317,Z7057,Z3317,Z3317⟩⟩,⟨⟨Z650,Z4686,Z650,Z650⟩,⟨(R u90 Z1424 90),Z5215,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6079,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3517,(R (R Z7213 u52 52) u116 116),Z3517,Z3517⟩⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R (R (R Z4829 u76 76) u96 96) u107 107),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R u38 Z1713 38),(R Z5435 u96 96),(R u38 Z1713 38),(R u38 Z1713 38)⟩,⟨Z2743,Z6806,Z2743,Z2743⟩,⟨Z3756,(R (R Z7386 u52 52) u116 116),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3761,(R (R Z7409 u52 52) u116 116),(R u1 Z18 1)⟩,⟨(R (R Z810 u76 76) u96 96),(R (R Z4834 u76 76) u96 96),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u38 Z1724 38),(R Z5440 u96 96),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨Z2755,Z6812,Z2755,Z2755⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z3980 u76 76) u84 84),(R (R Z7559 u52 52) u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1054,Z4963,Z1054,Z1054⟩,⟨(R u38 Z1936 38),Z5568,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R Z2928 u128 128),Z6935,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u1 Z398 1),Z4392,(R Z7743 u28 28),(R u1 Z398 1)⟩,⟨Z1200,(R Z5098 u84 84),Z1200,Z1200⟩,⟨(R (R (R (R u42 Z2157 42) u44 44) u46 46) u58 58),Z5698,(R (R (R (R u42 Z2157 42) u44 44) u46 46) u58 58),(R (R (R (R u42 Z2157 42) u44 44) u46 46) u58 58)⟩,⟨Z3333,Z7063,Z3333,Z3333⟩⟩,⟨⟨Z655,Z4722,Z655,Z655⟩,⟨Z1459,(R Z5222 u96 96),Z1459,Z1459⟩,⟨Z2489,(R (R Z6227 u52 52) u116 116),Z2489,Z2489⟩,⟨Z3525,(R (R Z7225 u52 52) u116 116),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3805,(R (R Z7442 u52 52) u116 116),(R u65 Z34 65)⟩,⟨Z864,(R (R Z4874 u76 76) u107 107),Z864,Z864⟩,⟨Z1771,(R Z5479 u107 107),Z1771,Z1771⟩,⟨(R u62 (R u38 Z2786 38) 62),(R (R (R Z6846 u28 28) u52 52) u116 116),(R u62 (R u38 Z2786 38) 62),(R u62 (R u38 Z2786 38) 62)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4036 u76 76),Z7612,(R Z297 u102 102)⟩,⟨Z1084,(R Z4988 u96 96),Z1084,Z1084⟩,⟨(R u7 Z1997 7),(R Z5594 u96 96),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2957 121),(R (R Z6969 u52 52) u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z461 u26 26),(R Z4446 u96 96),(R (R Z7780 u52 52) u116 116),(R Z461 u26 26)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z5120 u84 84) u96 96),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u108 (R (R Z2294 u76 76) u106 106) 108),(R Z5804 u107 107),(R u108 (R (R Z2294 u76 76) u106 106) 108),(R u108 (R (R Z2294 u76 76) u106 106) 108)⟩,⟨Z3382,Z7100,Z3382,Z3382⟩⟩,⟨⟨Z691,(R (R Z4753 u76 76) u84 84),Z691,Z691⟩,⟨(R u62 Z1509 62),(R Z5244 u96 96),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u121 Z2544 121),(R (R Z6647 u52 52) u116 116),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3594,Z7259,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3837,Z7469,(R u65 Z66 65)⟩,⟨Z924,(R Z4896 u76 76),Z924,Z924⟩,⟨Z1819,Z5503,Z1819,Z1819⟩,⟨Z2831,Z6888,Z2831,Z2831⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4154 u84 84) u107 107),(R Z7646 u28 28),(R u71 Z327 71)⟩,⟨Z1121,Z5033,Z1121,Z1121⟩,⟨Z2036,(R Z5633 u96 96),Z2036,Z2036⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7003,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R Z545 u107 107),Z4492,(R (R Z7830 u52 52) u116 116),(R Z545 u107 107)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R Z5161 u84 84) u107 107),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R Z2345 u125 125),Z5830,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3437,(R (R Z7156 u52 52) u116 116),Z3437,Z3437⟩⟩,⟨⟨(R u7 Z722 7),(R Z4776 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u127 Z1595 127),Z5285,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R (R Z2610 u116 116) u122 122),Z6737,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3642,(R (R Z7290 u52 52) u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z141,Z3875,Z7516,Z141⟩,⟨Z982,Z4923,Z982,Z982⟩,⟨(R Z1867 u116 116),Z5528,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u127 Z2868 127),Z6910,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u7 Z343 7),Z4226,(R (R (R Z7695 u28 28) u52 52) u116 116),(R u7 Z343 7)⟩,⟨(R u71 Z1158 71),(R (R Z5060 u84 84) u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2078 u102 102),(R Z5675 u107 107),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u126 Z3207 126),Z7037,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z625,Z4644,Z625,Z625⟩,⟨Z1377,(R Z5181 u84 84),Z1377,Z1377⟩,⟨(R u127 Z2435 127),Z5860,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3488,Z7194,Z3488,Z3488⟩⟩,⟨⟨Z770,(R (R Z4813 u76 76) u96 96),Z770,Z770⟩,⟨Z1680,Z5308,Z1680,Z1680⟩,⟨Z2659,Z6780,Z2659,Z2659⟩,⟨Z3718,Z7337,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3775,Z7416,(R u65 Z22 65)⟩,⟨(R u1 Z825 1),(R Z4841 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1741,Z5447,Z1741,Z1741⟩,⟨Z2764,Z6818,Z2764,Z2764⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z3994 u76 76),(R (R Z7576 u52 52) u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1070,Z4971,Z1070,Z1070⟩,⟨(R (R u38 Z1949 38) u46 46),Z5573,(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,⟨(R u57 Z2939 57),Z6939,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4396,(R Z7749 u28 28),(R u65 Z421 65)⟩,⟨Z1212,(R Z5103 u84 84),Z1212,Z1212⟩,⟨(R (R (R (R u42 Z2162 42) u44 44) u46 46) u58 58),Z5703,(R (R (R (R u42 Z2162 42) u44 44) u46 46) u58 58),(R (R (R (R u42 Z2162 42) u44 44) u46 46) u58 58)⟩,⟨Z3341,Z7071,Z3341,Z3341⟩⟩,⟨⟨Z663,(R Z4736 u76 76),Z663,Z663⟩,⟨Z1470,Z5228,Z1470,Z1470⟩,⟨(R u108 Z2498 108),Z6327,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3534,(R (R Z7236 u52 52) u116 116),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3823,(R Z7448 u28 28),(R u1 Z38 1)⟩,⟨(R Z885 u26 26),(R Z4881 u76 76),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1779,Z5486,Z1779,Z1779⟩,⟨(R u62 (R u38 Z2792 38) 62),Z6858,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4044 u76 76),Z7618,(R u7 Z305 7)⟩,⟨Z1092,Z4995,Z1092,Z1092⟩,⟨(R u71 Z2013 71),(R (R Z5618 u96 96) u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6976,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z493,(R Z4454 u96 96),(R (R Z7789 u52 52) u116 116),Z493⟩,⟨(R u121 Z1274 121),(R (R Z5124 u84 84) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2318 u46 46),(R Z5811 u107 107),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3388,Z7107,Z3388,Z3388⟩⟩,⟨⟨(R Z701 u94 94),(R (R (R Z4759 u76 76) u84 84) u107 107),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u62 Z1520 62),Z5252,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u121 Z2551 121),Z6715,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3609,Z7267,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3854,(R (R Z7477 u52 52) u116 116),(R u65 Z70 65)⟩,⟨Z940,(R Z4904 u84 84),Z940,Z940⟩,⟨(R (R Z1839 u44 44) u52 52),(R (R Z5512 u96 96) u107 107),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R Z2851 u63 63),Z6894,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4166 u84 84),(R (R Z7665 u52 52) u116 116),(R u71 Z331 71)⟩,⟨(R Z1127 u94 94),Z5038,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u38 Z2044 38),(R Z5638 u96 96),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7010,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z557,(R Z4590 u107 107),Z557,Z557⟩,⟨(R Z1362 u28 28),(R Z5166 u84 84),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u126 Z2384 126),Z5838,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3445,Z7162,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z736 71),(R Z4781 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1608,Z5290,Z1608,Z1608⟩,⟨Z2626,Z6749,Z2626,Z2626⟩,⟨Z3656,Z7296,Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z161,Z3879,Z7531,Z161⟩,⟨Z1023,Z4930,Z1023,Z1023⟩,⟨(R u38 Z1879 38),(R Z5552 u107 107),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2888,Z6918,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z363 71),Z4246,(R (R Z7710 u52 52) u116 116),(R u71 Z363 71)⟩,⟨(R u71 Z1167 71),(R Z5066 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2082 u102 102),Z5681,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u127 Z3256 127),Z7046,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z631,Z4662,Z631,Z631⟩,⟨Z1386,(R Z5188 u84 84),Z1386,Z1386⟩,⟨(R Z2449 u107 107),Z5971,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3500,Z7202,Z3500,Z3500⟩⟩,⟨⟨Z777,(R Z4819 u76 76),Z777,Z777⟩,⟨(R u65 Z1695 65),Z5424,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2663 u116 116),Z6787,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3735,(R Z7356 u28 28),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3782,(R (R Z7421 u52 52) u116 116),(R u65 Z26 65)⟩,⟨(R u65 Z845 65),(R Z4845 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1761 u102 102),Z5451,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2770 u125 125),Z6831,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u38 Z267 38),(R (R Z4014 u76 76) u107 107),(R (R Z7586 u52 52) u116 116),(R u38 Z267 38)⟩,⟨Z1075,Z4976,Z1075,Z1075⟩,⟨(R u7 Z1984 7),Z5581,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2943 57),(R (R Z6944 u52 52) u116 116),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4416,(R (R (R Z7757 u28 28) u52 52) u116 116),(R u65 Z428 65)⟩,⟨(R Z1231 u84 84),(R Z5109 u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R Z2212 u44 44),(R Z5791 u107 107),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3355,Z7075,Z3355,Z3355⟩⟩,⟨⟨(R Z678 u46 46),(R (R Z4742 u76 76) u107 107),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1487,Z5233,Z1487,Z1487⟩,⟨(R u57 Z2512 57),(R (R Z6443 u52 52) u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3555,Z7243,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3827,Z7456,(R u1 Z42 1)⟩,⟨(R u90 Z899 90),(R Z4886 u76 76),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1794,Z5491,Z1794,Z1794⟩,⟨(R u126 Z2809 126),Z6869,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z318 71),Z4074,Z7624,(R u71 Z318 71)⟩,⟨Z1102,Z4999,Z1102,Z1102⟩,⟨(R u71 Z2021 71),(R (R Z5622 u96 96) u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3022 57),Z6984,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z512,(R Z4464 u96 96),Z7809,Z512⟩,⟨(R u121 Z1280 121),(R Z5132 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2323,Z5818,Z2323,Z2323⟩,⟨Z3415,(R Z7131 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z705,(R (R Z4764 u76 76) u84 84),Z705,Z705⟩,⟨Z1559,Z5256,Z1559,Z1559⟩,⟨(R (R Z2582 u52 52) u58 58),Z6719,(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3614,Z7273,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3861,(R (R Z7486 u52 52) u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z964 u84 84),(R Z4909 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1848,(R Z5517 u96 96),Z1848,Z1848⟩,⟨Z2855,Z6901,Z2855,Z2855⟩⟩,⟨⟨(R u7 Z335 7),(R Z4180 u84 84),Z7675,(R u7 Z335 7)⟩,⟨(R u7 Z1137 7),Z5044,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2061,(R Z5644 u96 96),Z2061,Z2061⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),Z7017,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z599,(R Z4610 u107 107),Z599,Z599⟩,⟨(R Z1366 u28 28),(R Z5172 u84 84),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2402,Z5844,Z2402,Z2402⟩,⟨Z3452,(R Z7178 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4804 u76 76) u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1627 u28 28),Z5295,(R Z1627 u28 28),(R Z1627 u28 28)⟩,⟨(R Z2634 u52 52),Z6757,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3696,Z7301,Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z165,(R Z3939 u107 107),Z7540,Z165⟩,⟨Z1038,Z4934,Z1038,Z1038⟩,⟨(R Z1921 u102 102),(R Z5557 u107 107),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R Z2902 u64 64),Z6923,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u71 Z367 71),Z4338,Z7718,(R u71 Z367 71)⟩,⟨(R u71 Z1174 71),(R Z5071 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 (R u42 Z2091 42) 57),Z5685,(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7054,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨Z646,Z4679,Z646,Z646⟩,⟨Z1391,Z5210,Z1391,Z1391⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6019,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3509,Z7208,Z3509,Z3509⟩⟩,⟨⟨Z783,(R Z4823 u76 76),Z783,Z783⟩,⟨(R u65 Z1703 65),Z5428,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2735,Z6795,Z2735,Z2735⟩,⟨Z3750,Z7378,Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3789,Z7437,(R u65 Z30 65)⟩,⟨(R u65 Z853 65),(R (R Z4869 u76 76) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1765,(R Z5475 u107 107),Z1765,Z1765⟩,⟨(R u62 Z2777 62),(R Z6839 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z290,(R Z4026 u76 76),(R (R Z7603 u52 52) u116 116),Z290⟩,⟨Z1079,(R Z4984 u96 96),Z1079,Z1079⟩,⟨(R u7 Z1992 7),(R Z5590 u96 96),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2947 57),Z6960,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z440,(R Z4438 u96 96),Z7770,Z440⟩,⟨Z1235,(R Z5113 u84 84),Z1235,Z1235⟩,⟨(R u108 (R (R (R Z2290 u76 76) u106 106) u107 107) 108),(R Z5796 u107 107),(R u108 (R (R (R Z2290 u76 76) u106 106) u107 107) 108),(R u108 (R (R (R Z2290 u76 76) u106 106) u107 107) 108)⟩,⟨Z3373,Z7083,Z3373,Z3373⟩⟩,⟨⟨Z683,(R Z4747 u76 76),Z683,Z683⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5240 u96 96),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u121 Z2535 121),(R (R Z6527 u52 52) u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3579,(R Z7250 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3831,Z7463,(R u65 Z62 65)⟩,⟨(R Z913 u84 84),(R Z4891 u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1815 u107 107),Z5496,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2825,(R (R Z6876 u52 52) u116 116),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z322 71),(R Z4130 u84 84),Z7634,(R u71 Z322 71)⟩,⟨Z1109,(R Z5023 u107 107),Z1109,Z1109⟩,⟨(R u38 Z2031 38),(R Z5628 u96 96),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z6995 u28 28),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R Z540 u76 76),Z4484,Z7818,(R Z540 u76 76)⟩,⟨(R u90 Z1328 90),(R Z5136 u84 84),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2334,Z5823,Z2334,Z2334⟩,⟨Z3427,Z7147,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z714 7),(R Z4770 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1578 u63 63),(R Z5280 u107 107),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2596,Z6726,Z2596,Z2596⟩,⟨Z3618,Z7280,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3866,(R Z7502 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z969,(R Z4917 u84 84),Z969,Z969⟩,⟨(R u108 Z1855 108),Z5524,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u127 Z2860 127),Z6905,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u7 Z339 7),Z4206,(R Z7688 u28 28),(R u7 Z339 7)⟩,⟨(R u7 Z1145 7),Z5052,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2074,(R Z5650 u96 96),Z2074,Z2074⟩,⟨(R u62 Z3181 62),(R (R Z7025 u52 52) u116 116),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z618,Z4622,Z618,Z618⟩,⟨Z1372,(R Z5176 u84 84),Z1372,Z1372⟩,⟨(R Z2425 u63 63),Z5850,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3469,Z7189,Z3469,Z3469⟩⟩,⟨⟨(R u71 Z751 71),(R Z4808 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5301,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2655,Z6764,Z2655,Z2655⟩,⟨Z3712,Z7325,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z3976 u76 76),Z7547,(R Z190 u84 84)⟩,⟨Z1047,Z4954,Z1047,Z1047⟩,⟨(R u38 Z1927 38),Z5563,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z2914,Z6927,Z2914,Z2914⟩⟩,⟨⟨Z386,Z4356,(R (R Z7732 u52 52) u116 116),Z386⟩,⟨Z1193,(R (R Z5093 u84 84) u107 107),Z1193,Z1193⟩,⟨(R u121 Z2126 121),Z5693,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3319,Z7059,Z3319,Z3319⟩⟩,⟨⟨Z651,Z4688,Z651,Z651⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z5216,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u108 Z2481 108),Z6175,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3519,Z7215,Z3519,Z3519⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z4830 u76 76) u96 96),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u42 (R u38 Z1717 38) 42),(R Z5436 u96 96),(R u42 (R u38 Z1717 38) 42),(R u42 (R u38 Z1717 38) 42)⟩,⟨Z2744,Z6807,Z2744,Z2744⟩,⟨Z3757,Z7387,Z3757,Z3757⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39190 ok39190)
