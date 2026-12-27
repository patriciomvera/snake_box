import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s40671 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506485) (lf 122056931524646) (lf 90117)) (node (lf 8191210140627843104918) (lf 1008918473160097803) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 864796144299262110) (lf 954862085505450036) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 105785658223678075989245982) (lf 8486511197877514797142) (lf 105785658223678075989245982) (lf 105785658223678075989245982))) (node (node (lf 10268844169) (lf 3359079) (lf 127557308317776) (lf 10268844169)) (node (lf 11745419427) (lf 136347495727111) (lf 11745419427) (lf 11745419427)) (node (lf 98531217785703672605851654) (lf 963870382527004726) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805726957799) (lf 107761266884616) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 11879587985) (lf 918828891312324652) (lf 11879587985) (lf 11879587985)) (node (lf 4228243495) (lf 963853889852588056) (lf 4228243495) (lf 4228243495)) (node (lf 44535388872717) (lf 102263038017594) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856913457) (lf 104463000387596) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 13745439023113) (lf 100064618741814) (lf 13745439023113) (lf 13745439023113)) (node (lf 93696104730988573316399126) (lf 8265060173910305767468) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14698586323) (lf 1035937872975020104) (lf 14698586323) (lf 14698586323)) (node (lf 3227907) (lf 87971265249306) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1204359) (lf 3375425) (lf 96768432144426) (lf 1204359)) (node (lf 12953329817) (lf 1008922873824018516) (lf 12953329817) (lf 12953329817)) (node (lf 869299194305052832) (lf 1116991671688265780) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 193520556818512) (lf 9150593986731289870426) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 81000834017446539126980612) (lf 3424633) (lf 7674737355146901635140) (lf 81000834017446539126980612)) (node (lf 15637717129) (lf 136348502573176) (lf 15637717129) (lf 15637717129)) (node (lf 1646665) (lf 1116992771199893558) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266164902) (lf 122054918258696) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 12013756563) (lf 1116987274916986924) (lf 12013756563) (lf 12013756563)) (node (lf 62126769446957) (lf 1035911484695953432) (lf 62126769446957) (lf 62126769446957)) (node (lf 6375989323) (lf 954868681635692608) (lf 6375989323) (lf 6375989323)) (node (lf 1859795) (lf 8781541968785162420236) (lf 1859795) (lf 1859795))) (node (node (lf 1269787) (lf 1008908580172857402) (lf 1269787) (lf 1269787)) (node (lf 1414164371814629418) (lf 963864886713696300) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14295908548) (lf 9150548943038434689100) (lf 14295908548) (lf 14295908548)) (node (lf 3244301) (lf 108861986488346) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483134469) (lf 3162443) (lf 1441840) (lf 2483134469)) (node (lf 12013838499) (lf 117654455762955) (lf 12013838499) (lf 12013838499)) (node (lf 14161600707) (lf 7527136373262611120182) (lf 14161600707) (lf 14161600707)) (node (lf 6913024067) (lf 1035951068054077536) (lf 6913024067) (lf 6913024067))) (node (node (lf 1187979) (lf 105562176487435) (lf 130855843250256) (lf 1187979)) (node (lf 102816082649251) (lf 7527091320773662916632) (lf 102816082649251) (lf 102816082649251)) (node (lf 110514274869385) (lf 9150449853951027707962) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257865) (lf 7010456379322219577356) (lf 15638257865) (lf 15638257865))) (node (node (lf 117110136283283) (lf 981883680853491723) (lf 117110136283283) (lf 117110136283283)) (node (lf 3959857203) (lf 7527091331768779194412) (lf 3959857203) (lf 3959857203)) (node (lf 53331750412361) (lf 1035933474928508992) (lf 53331750412361) (lf 53331750412361)) (node (lf 16712130775) (lf 7453250299084138692628) (lf 16712130775) (lf 16712130775))) (node (node (lf 12684845205) (lf 981890277923356683) (lf 12684845205) (lf 12684845205)) (node (lf 1548475) (lf 9150620983040286703660) (lf 1548475) (lf 1548475)) (node (lf 1108007568553951382) (lf 1117004865827897420) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3424537) (lf 111061412429856) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1105927) (lf 3424599) (lf 130854635290686) (lf 1105927)) (node (lf 11611185315) (lf 119855223881739) (lf 11611185315) (lf 11611185315)) (node (lf 112713432342661) (lf 900819989488533558) (lf 112713432342661) (lf 112713432342661)) (node (lf 6778560549) (lf 76974940848136) (lf 6778560549) (lf 6778560549))) (node (node (lf 2214731789) (lf 1035911486239457304) (lf 2214731789) (lf 2214731789)) (node (lf 97318390292621) (lf 7527172385566955733016) (lf 97318390292621) (lf 97318390292621)) (node (lf 12175256455500754599946) (lf 963872581550260282) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 630829) (lf 6272640659568023879692) (lf 630829) (lf 630829))) (node (node (lf 84023517546408279848181766) (lf 864791193073483830) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 169328347856932) (lf 9150422824656682041388) (lf 169328347856932) (lf 169328347856932)) (node (lf 1008921229322191048) (lf 9150548940839411433544) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 17181909224) (lf 96767089967126) (lf 17181909224) (lf 17181909224))) (node (node (lf 2080595991) (lf 981894675969933323) (lf 2080595991) (lf 2080595991)) (node (lf 69823216705583) (lf 864790092018352180) (lf 69823216705583) (lf 69823216705583)) (node (lf 122060489244874) (lf 1035944469373681748) (lf 122060489244874) (lf 122060489244874)) (node (lf 3227943) (lf 7453250307880231714852) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 286731) (lf 3424567) (lf 104464745218086) (lf 286731)) (node (lf 35736342700049) (lf 112159514984524) (lf 35736342700049) (lf 35736342700049)) (node (lf 35738356162593) (lf 963869283820683316) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025162959) (lf 117655261184086) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 1138699) (lf 3244399) (lf 127558247841886) (lf 1138699)) (node (lf 15503581351) (lf 8456536071) (lf 15503581351) (lf 15503581351)) (node (lf 127007083520195) (lf 963870384271835190) (lf 127007083520195) (lf 127007083520195)) (node (lf 128108608413863) (lf 122054918258696) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1543675923) (lf 954857688331354156) (lf 1543675923) (lf 1543675923)) (node (lf 11879702695) (lf 8265123213309972791320) (lf 11879702695) (lf 11879702695)) (node (lf 114912724033677) (lf 900825486107148352) (lf 114912724033677) (lf 114912724033677)) (node (lf 7583965233) (lf 1146892) (lf 7583965233) (lf 7583965233))) (node (node (lf 1261021641035644936) (lf 100064014286859) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 105015642742935) (lf 9150503889449974857772) (lf 105015642742935) (lf 105015642742935)) (node (lf 14430134467) (lf 1117002667207360584) (lf 14430134467) (lf 14430134467)) (node (lf 3318163) (lf 8191120065332397817882) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335435) (lf 3522881) (lf 114360618450986) (lf 1335435)) (node (lf 15101075617) (lf 116557561495636) (lf 15101075617) (lf 15101075617)) (node (lf 1153027620096835744) (lf 1116991671688364084) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 193520556703776) (lf 1117012562409193562) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 11610988677) (lf 3539321) (lf 8560226106682844512324) (lf 11610988677)) (node (lf 1044931881714614408) (lf 7895981166252251250712) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 57729796874311) (lf 1035927978309894198) (lf 57729796874311) (lf 57729796874311)) (node (lf 66527500755045) (lf 6272568601973985820684) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 29138736029715) (lf 819754091852234763) (lf 29138736029715) (lf 29138736029715)) (node (lf 11216124826914795126800) (lf 83571340345368) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 7449862223) (lf 963875881829974080) (lf 7449862223) (lf 7449862223)) (node (lf 2023543) (lf 122055186694156) (lf 2023543) (lf 2023543))) (node (node (lf 12550660251) (lf 102262098051083) (lf 12550660251) (lf 12550660251)) (node (lf 11584834533905444192282) (lf 9150566939844758159404) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1761367) (lf 981896876469731404) (lf 1761367) (lf 1761367)) (node (lf 3260687) (lf 8191291202118238208026) (lf 3260687) (lf 3260687)))) (node (node (node (lf 4630814725) (lf 3293515) (lf 7453340386469849055280) (lf 4630814725)) (node (lf 15235080355) (lf 117655261069323) (lf 15235080355) (lf 15235080355)) (node (lf 8338874188302428700867) (lf 864791190724673590) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504007331) (lf 126451354222692) (lf 15504007331) (lf 15504007331))) (node (node (lf 1695889) (lf 819738704125280280) (lf 1695889) (lf 1695889)) (node (lf 6862972516324592599178) (lf 819738702581776408) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912455598217) (lf 900822188511789114) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040681643) (lf 8191048000041778364428) (lf 16040681643) (lf 16040681643))) (node (node (lf 99516071190661) (lf 98962757812235) (lf 99516071190661) (lf 99516071190661)) (node (lf 12282405043) (lf 819749696892747820) (lf 12282405043) (lf 12282405043)) (node (lf 53331750395921) (lf 1116998269160849472) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577650871) (lf 107762072190996) (lf 16577650871) (lf 16577650871))) (node (node (lf 12684894349) (lf 105559827677195) (lf 12684894349) (lf 12684894349)) (node (lf 12685058221) (lf 1116987274044571692) (lf 12685058221) (lf 12685058221)) (node (lf 1794139) (lf 8265105231896812109908) (lf 1794139) (lf 1794139)) (node (lf 3244315) (lf 127554087092256) (lf 3244315) (lf 3244315)))) (node (node (node (lf 581639) (lf 3440987) (lf 122058944790596) (lf 581639)) (node (lf 11611185285) (lf 1035951068658057312) (lf 11611185285) (lf 11611185285)) (node (lf 7822338331541218279556) (lf 8265060179407863906358) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 61029942616135) (lf 84671522357256) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 3288473609) (lf 83571944439832) (lf 3288473609) (lf 3288473609)) (node (lf 846773498580123812) (lf 900803495874592792) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 120410282221763) (lf 981886980059775034) (lf 120410282221763) (lf 120410282221763)) (node (lf 69826572574767) (lf 7010528436916257636364) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 100615985504407) (lf 918834388602028086) (lf 100615985504407) (lf 100615985504407)) (node (lf 99517816152213) (lf 7822284272944942678060) (lf 99517816152213) (lf 99517816152213)) (node (lf 1008921229322158224) (lf 8486484168583169130568) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1720444884563640414) (lf 108861718052886) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 6375596055) (lf 109958679560199) (lf 6375596055) (lf 6375596055)) (node (lf 96111964126363120197550110) (lf 900818889037381684) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1826911) (lf 1035944470044786772) (lf 1826911) (lf 1826911)) (node (lf 3195179) (lf 96768029491236) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 548899) (lf 3440955) (lf 8191246172719034187814) (lf 548899)) (node (lf 10625756950164884619280) (lf 112157702848523) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 175926222913568) (lf 981883681524891700) (lf 175926222913568) (lf 175926222913568)) (node (lf 1008928926708973774) (lf 9150621006130030886998) (lf 1008928926708973774) (lf 1008928926708973774))) (node (node (lf 614411) (lf 3482023) (lf 108864402407486) (lf 614411)) (node (lf 11879637157) (lf 126451354222603) (lf 11879637157) (lf 11879637157)) (node (lf 118211393151171) (lf 9150566945342316298294) (lf 118211393151171) (lf 118211393151171)) (node (lf 135805726941383) (lf 7674728314962298044424) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 5570224147) (lf 1008900880973791243) (lf 5570224147) (lf 5570224147)) (node (lf 12819226795) (lf 1008889886126374936) (lf 12819226795) (lf 12819226795)) (node (lf 112713499443340) (lf 7896125303430559924288) (lf 112713499443340) (lf 112713499443340)) (node (lf 974899) (lf 7305766414088694906892) (lf 974899) (lf 974899))) (node (node (lf 88520954929289) (lf 900822184887795723) (lf 88520954929289) (lf 88520954929289)) (node (lf 855784546461073558) (lf 954857685714108460) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8043744303020015894674) (lf 8486457149184428113996) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3547567) (lf 107762474844186) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597603) (lf 3227973) (lf 7453340383171314171946) (lf 1597603)) (node (lf 8265006124671624741008) (lf 1117009264881107028) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 5033746499) (lf 7822257256844736544822) (lf 5033746499) (lf 5033746499)) (node (lf 141302345375905) (lf 1117012562409291866) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 7527046280383705464964) (lf 3359103) (lf 122059079008326) (lf 7527046280383705464964)) (node (lf 1400875) (lf 9150359763266782461976) (lf 1400875) (lf 1400875)) (node (lf 44535120437257) (lf 7379562422871689527354) (lf 44535120437257) (lf 44535120437257)) (node (lf 66527500755017) (lf 7453160222693544607756) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 46732801122309) (lf 864790088797028363) (lf 46732801122309) (lf 46732801122309)) (node (lf 12953460911) (lf 8043591158634331406380) (lf 12953460911) (lf 12953460911)) (node (lf 16040730831) (lf 1008911876358930496) (lf 16040730831) (lf 16040730831)) (node (lf 8121147447) (lf 82473304375316) (lf 8121147447) (lf 8121147447))) (node (node (lf 14698373275) (lf 102263037575179) (lf 14698373275) (lf 14698373275)) (node (lf 102816351084699) (lf 1008900882047959084) (lf 102816351084699) (lf 102816351084699)) (node (lf 12618104422856248672326) (lf 9150593979034708475980) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3195157) (lf 8191102054232423186464) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13221568645) (lf 3342673) (lf 127555160834096) (lf 13221568645)) (node (lf 1351717) (lf 1008926169741606919) (lf 1351717) (lf 1351717)) (node (lf 55530505183301) (lf 864791192469504054) (lf 55530505183301) (lf 55530505183301)) (node (lf 57731139264581) (lf 8456634468) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 1302663) (lf 918817895927611416) (lf 1302663) (lf 1302663)) (node (lf 24741897609229) (lf 837753100285984792) (lf 24741897609229) (lf 24741897609229)) (node (lf 936859236700815496) (lf 8265060181606887161914) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15973564586) (lf 7453205258689818394636) (lf 15973564586) (lf 15973564586))) (node (node (lf 14295408773) (lf 98963563118603) (lf 14295408773) (lf 14295408773)) (node (lf 12550856883) (lf 7084387488397454164012) (lf 12550856883) (lf 12550856883)) (node (lf 101553901350691461298487312) (lf 918844283602698312) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 206716307161192) (lf 84672461881366) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 103364831690892) (lf 1116998269764829248) (lf 103364831690892) (lf 103364831690892)) (node (lf 35738356244535) (lf 819754094939258932) (lf 35738356244535) (lf 35738356244535)) (node (lf 1558297154224275482) (lf 963886876946251860) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3211553) (lf 8560181050895361425440) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1630343) (lf 3342687) (lf 1622086) (lf 1630343)) (node (lf 1368103) (lf 123154363039840) (lf 1368103) (lf 1368103)) (node (lf 954875284611965060) (lf 9150503894947532996662) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 61029808136231) (lf 7231862342004387381256) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 5436219409) (lf 819749699509993516) (lf 5436219409) (lf 5436219409)) (node (lf 846773498580074636) (lf 918817893578801176) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14698537163) (lf 1008908579568877626) (lf 14698537163) (lf 14698537163)) (node (lf 13503584177088541343790) (lf 8191120057635816423436) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 118209782210711) (lf 963870384875814966) (lf 118209782210711) (lf 118209782210711)) (node (lf 846776247694688404) (lf 9150449846254446313516) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 6107603027) (lf 1008916274405441608) (lf 6107603027) (lf 6107603027)) (node (lf 17249018081) (lf 127553416003606) (lf 17249018081) (lf 17249018081))) (node (node (lf 12819112095) (lf 1117002667811340360) (lf 12819112095) (lf 12819112095)) (node (lf 106115691405471) (lf 7896125296833490157620) (lf 106115691405471) (lf 106115691405471)) (node (lf 69825498701911) (lf 116556689178708) (lf 69825498701911) (lf 69825498701911)) (node (lf 3178801) (lf 127554355527716) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1204357) (lf 3277119) (lf 8560289140584953397286) (lf 1204357)) (node (lf 12953329823) (lf 112158642372619) (lf 12953329823) (lf 12953329823)) (node (lf 141300197744817) (lf 1008905280094470196) (lf 141300197744817) (lf 141300197744817)) (node (lf 1008928926440472734) (lf 1117010363788755030) (lf 1008928926440472734) (lf 1008928926440472734))) (node (node (lf 1663115) (lf 3506547) (lf 122058542137406) (lf 1663115)) (node (lf 15637815463) (lf 136347495825419) (lf 15637815463) (lf 15637815463)) (node (lf 8486430125394151096454) (lf 9150593966940080570422) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870068535266394310) (lf 108860778528776) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 14161191059) (lf 94565516541959) (lf 14161191059) (lf 14161191059)) (node (lf 16040583343) (lf 1035911484024848408) (lf 16040583343) (lf 16040583343)) (node (lf 5436465223) (lf 918839884616663104) (lf 5436465223) (lf 5436465223)) (node (lf 1666396739890462770) (lf 8191210129628363997196) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 87971199107220) (lf 963872583899070522) (lf 87971199107220) (lf 87971199107220)) (node (lf 1107989974220062870) (lf 8043744281021662281772) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 186922681647124) (lf 8043744298613848326220) (lf 186922681647124) (lf 186922681647124)) (node (lf 3227913) (lf 1261594) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1409359877) (lf 3260743) (lf 122057199960106) (lf 1409359877)) (node (lf 2886000675) (lf 981902375571374166) (lf 2886000675) (lf 2886000675)) (node (lf 13624713411) (lf 8486340043499488362550) (lf 13624713411) (lf 13624713411)) (node (lf 140752589553824) (lf 123152819322976) (lf 140752589553824) (lf 140752589553824))) (node (node (lf 647179) (lf 3506559) (lf 8781650087062056714310) (lf 647179)) (node (lf 11745468587) (lf 9150395792063801491480) (lf 11745468587) (lf 11745468587)) (node (lf 12101532526851584983048) (lf 8265006138411358617658) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 66528037642313) (lf 6125012663782550487052) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 99516071190675) (lf 954862086109429812) (lf 99516071190675) (lf 99516071190675)) (node (lf 12953460881) (lf 810742499382820908) (lf 12953460881) (lf 12953460881)) (node (lf 14966972615) (lf 1035933474257403968) (lf 14966972615) (lf 14966972615)) (node (lf 7986798679) (lf 6493992585651732906004) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805797013) (lf 954868679756480523) (lf 10805797013) (lf 10805797013)) (node (lf 846779546229620890) (lf 94565517000748) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 118211661586583) (lf 1117004865827799116) (lf 118211661586583) (lf 118211661586583)) (node (lf 3227927) (lf 96767761055776) (lf 3227927) (lf 3227927)))) (node (node (node (lf 11074183301) (lf 3473749) (lf 111063425695806) (lf 11074183301)) (node (lf 55528894341157) (lf 119854284357639) (lf 55528894341157) (lf 55528894341157)) (node (lf 112713432342723) (lf 8265042165009354391606) (lf 112713432342723) (lf 112713432342723)) (node (lf 55531981545509) (lf 1117019159881777254) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 1695903) (lf 981868290710913048) (lf 1695903) (lf 1695903)) (node (lf 3288703013) (lf 8265006119719660945432) (lf 3288703013) (lf 3288703013)) (node (lf 1044949476249731208) (lf 918836587021303866) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 925773) (lf 7453223273088327909388) (lf 925773) (lf 925773))) (node (node (lf 1237015) (lf 98964502642699) (lf 1237015) (lf 1237015)) (node (lf 12550824083) (lf 8043618180232095678508) (lf 12550824083) (lf 12550824083)) (node (lf 123709085556937) (lf 8043744296414825070664) (lf 123709085556937) (lf 123709085556937)) (node (lf 140754200477928) (lf 90170020102166) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 2214846491) (lf 918844280247222283) (lf 2214846491) (lf 2214846491)) (node (lf 69823350956087) (lf 837768493448773684) (lf 69823350956087) (lf 69823350956087)) (node (lf 122610245066955) (lf 981901275455766612) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227941) (lf 130852622024736) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9740205138888510980100) (lf 3490145) (lf 114362765934666) (lf 9740205138888510980100)) (node (lf 10846928735012479320070) (lf 7517011975) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 47834058006599) (lf 9150539923744552026166) (lf 47834058006599) (lf 47834058006599)) (node (lf 108203214755541699262988326) (lf 93467615510536) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 14026940557) (lf 900814492534374444) (lf 14026940557) (lf 14026940557)) (node (lf 7449485359) (lf 954846691403137048) (lf 7449485359) (lf 7449485359)) (node (lf 44535388921925) (lf 102263037919290) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584211049) (lf 7674638245168773726220) (lf 7584211049) (lf 7584211049))) (node (node (lf 7896026205551489900678) (lf 1008906378532012043) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 65424633159703) (lf 900814490990870572) (lf 65424633159703) (lf 65424633159703)) (node (lf 5839151123) (lf 1035937872303915080) (lf 5839151123) (lf 5839151123)) (node (lf 3162371) (lf 127553416003606) (lf 3162371) (lf 3162371))) (node (node (lf 14966579355) (lf 963882476215304203) (lf 14966579355) (lf 14966579355)) (node (lf 105015911309471) (lf 9150503893848021368884) (lf 105015911309471) (lf 105015911309471)) (node (lf 69825364451359) (lf 8486484176279750525014) (lf 69825364451359) (lf 69825364451359)) (node (lf 3309873) (lf 122056797306916) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 155653) (lf 3522869) (lf 127554489745446) (lf 155653)) (node (lf 1318945) (lf 112156897542151) (lf 1318945) (lf 1318945)) (node (lf 864796144030826654) (lf 8043744285419708792884) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123710025195735) (lf 1008923971792142422) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 13490069641) (lf 3424615) (lf 1818718) (lf 13490069641)) (node (lf 12282290339) (lf 136348502524004) (lf 12282290339) (lf 12282290339)) (node (lf 98531217821735768226848774) (lf 8486466144289054965814) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407277777095) (lf 108860778528776) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 14027071633) (lf 954857684640038919) (lf 14027071633) (lf 14027071633)) (node (lf 7449468967) (lf 963853890657894424) (lf 7449468967) (lf 7449468967)) (node (lf 114912724082885) (lf 1116994970625966138) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129856716849) (lf 108861046964236) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 18143619768329) (lf 100063074762763) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015642841255) (lf 918828888695078956) (lf 105015642841255) (lf 105015642841255)) (node (lf 14295916739) (lf 9150620998433449492552) (lf 14295916739) (lf 14295916739)) (node (lf 3252619) (lf 7453223280784909303834) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1335431) (lf 3408193) (lf 8560081977201117233194) (lf 1335431)) (node (lf 15100813465) (lf 116554944118791) (lf 15100813465) (lf 15100813465)) (node (lf 1153027620231151792) (lf 98964503035956) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 193520556818464) (lf 1008926171754922074) (lf 193520556818464) (lf 193520556818464))) (node (node (lf 11611021453) (lf 3449251) (lf 108864805060676) (lf 11611021453)) (node (lf 15637815433) (lf 7084324427007554584600) (lf 15637815433) (lf 15637815433)) (node (lf 44535120453701) (lf 100064014663734) (lf 44535120453701) (lf 44535120453701)) (node (lf 9076870067985174806694) (lf 127552476479496) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14161240211) (lf 94566456066055) (lf 14161240211) (lf 14161240211)) (node (lf 62126769446929) (lf 9150620972045170425880) (lf 62126769446929) (lf 62126769446929)) (node (lf 7449731147) (lf 954868682575216704) (lf 7449731147) (lf 7449731147)) (node (lf 1859763) (lf 111060070252556) (lf 1859763) (lf 1859763))) (node (node (lf 10404224882845061103626) (lf 102261292744711) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1414164371814629402) (lf 8265123224305089069100) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14295908500) (lf 963882478899740748) (lf 14295908500) (lf 14295908500)) (node (lf 3162383) (lf 7674755346455666966554) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4630618117) (lf 3195211) (lf 122057602613296) (lf 4630618117)) (node (lf 15235063971) (lf 117657073123414) (lf 15235063971) (lf 15235063971)) (node (lf 15235342531) (lf 7822284278442500816950) (lf 15235342531) (lf 15235342531)) (node (lf 6913024035) (lf 1117015860944175200) (lf 6913024035) (lf 6913024035))) (node (node (lf 1187975) (lf 774702707851493400) (lf 127558247841886) (lf 1187975)) (node (lf 11745452195) (lf 8264961083723387158552) (lf 11745452195) (lf 11745452195)) (node (lf 128107132035271) (lf 900822186766958650) (lf 128107132035271) (lf 128107132035271)) (node (lf 16712016073) (lf 7305604284502109274124) (lf 16712016073) (lf 16712016073))) (node (node (lf 10268876933) (lf 981883684142137396) (lf 10268876933) (lf 10268876933)) (node (lf 3557187619) (lf 7822239236948668891180) (lf 3557187619) (lf 3557187619)) (node (lf 53331750395977) (lf 1035933475868033088) (lf 53331750395977) (lf 53331750395977)) (node (lf 16712130743) (lf 96766955749396) (lf 16712130743) (lf 16712130743))) (node (node (lf 12684845197) (lf 1008911876090232843) (lf 12684845197) (lf 12684845197)) (node (lf 12953559221) (lf 1035922480751755308) (lf 12953559221) (lf 12953559221)) (node (lf 1108003719927611542) (lf 112158642667596) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3490073) (lf 114359947362336) (lf 3490073) (lf 3490073)))) (node (node (node (lf 73735) (lf 3490135) (lf 111063828348996) (lf 73735)) (node (lf 12148056227) (lf 123154362826848) (lf 12148056227) (lf 12148056227)) (node (lf 117111478853765) (lf 7822338321638029361206) (lf 117111478853765) (lf 117111478853765)) (node (lf 13134550210374361710628) (lf 81372987424776) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 3288473613) (lf 83571944325144) (lf 3288473613) (lf 3288473613)) (node (lf 103915460059301) (lf 7822320290746845429784) (lf 103915460059301) (lf 103915460059301)) (node (lf 113813212455107) (lf 963872582355566650) (lf 113813212455107) (lf 113813212455107)) (node (lf 1957999) (lf 91268860657676) (lf 1957999) (lf 1957999))) (node (node (lf 84023517546408279781031942) (lf 864791188308672523) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 169328347856916) (lf 837764097147093036) (lf 169328347856916) (lf 169328347856916)) (node (lf 8265082710607389065360) (lf 963880279876485192) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2105533) (lf 96767089967126) (lf 2105533) (lf 2105533))) (node (node (lf 4228112411) (lf 109960223293512) (lf 4228112411) (lf 4228112411)) (node (lf 69823216705567) (lf 7527172400960118521908) (lf 69823216705567) (lf 69823216705567)) (node (lf 122060489244826) (lf 116555749556308) (lf 122060489244826) (lf 122060489244826)) (node (lf 3260711) (lf 93469494558756) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 548875) (lf 3522871) (lf 8560145025396877279270) (lf 548875)) (node (lf 53330676293657) (lf 1035940073541779532) (lf 53330676293657) (lf 53330676293657)) (node (lf 175926223028272) (lf 9150548929844295155764) (lf 175926223028272) (lf 175926223028272)) (node (lf 123710025162911) (lf 1117010363385938006) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 106507) (lf 3285391) (lf 130857453863016) (lf 106507)) (node (lf 15503646887) (lf 9060728932) (lf 15503646887) (lf 15503646887)) (node (lf 118211393167559) (lf 8265123229802647207990) (lf 118211393167559) (lf 118211393167559)) (node (lf 131407143526599) (lf 127552476479496) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1812111379) (lf 963864884028997643) (lf 1812111379) (lf 1812111379)) (node (lf 12819243183) (lf 981868288362102808) (lf 12819243183) (lf 12819243183)) (node (lf 114362968260804) (lf 9150485886046581620800) (lf 114362968260804) (lf 114362968260804)) (node (lf 62129454063665) (lf 122055186694156) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1261025489527685128) (lf 864793392096739386) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 135802505322663) (lf 918828890439909420) (lf 135802505322663) (lf 135802505322663)) (node (lf 14430134419) (lf 8043735291414593568844) (lf 14430134419) (lf 14430134419)) (node (lf 3326211) (lf 96767358402586) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1597579) (lf 3547567) (lf 1392682) (lf 1597579)) (node (lf 106113677861009) (lf 116555749425159) (lf 106113677861009) (lf 106113677861009)) (node (lf 4765294659) (lf 98964503134260) (lf 4765294659) (lf 4765294659)) (node (lf 141302345490641) (lf 119855223963738) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 13758472325) (lf 3187075) (lf 127556503011396) (lf 13758472325)) (node (lf 127554490237064) (lf 8043555118842196099096) (lf 127554490237064) (lf 127554490237064)) (node (lf 44535120453641) (lf 1116992771199991862) (lf 44535120453641) (lf 44535120453641)) (node (lf 57731273498697) (lf 6493929530858903093260) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 46732801122323) (lf 837768495797583924) (lf 46732801122323) (lf 46732801122323)) (node (lf 11216124835161333678096) (lf 7527082324569524437036) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14027448523) (lf 8265123235300205346880) (lf 14027448523) (lf 14027448523)) (node (lf 8523817079) (lf 130851279847436) (lf 8523817079) (lf 8523817079))) (node (node (lf 14698143899) (lf 102263910432826) (lf 14698143899) (lf 14698143899)) (node (lf 105015911276715) (lf 981879285223211052) (lf 105015911276715) (lf 105015911276715)) (node (lf 52232641470487) (lf 981896877409255500) (lf 52232641470487) (lf 52232641470487)) (node (lf 3293455) (lf 8781650062872800903194) (lf 3293455) (lf 3293455)))) (node (node (node (lf 9463472261) (lf 3342667) (lf 104465416306736) (lf 9463472261)) (node (lf 12013887651) (lf 1117010364392734806) (lf 12013887651) (lf 12013887651)) (node (lf 1613893) (lf 8486367065097252634678) (lf 1613893) (lf 1613893)) (node (lf 1859779) (lf 1117019159478976612) (lf 1859779) (lf 1859779))) (node (node (lf 1302667) (lf 837753102634795032) (lf 1302667) (lf 1302667)) (node (lf 1417261) (lf 9150404799263056248856) (lf 1417261) (lf 1417261)) (node (lf 128106595131529) (lf 7822338323837052616762) (lf 128106595131529) (lf 128106595131529)) (node (lf 15235375275) (lf 8559982881516640485388) (lf 15235375275) (lf 15235375275))) (node (node (lf 117108257235077) (lf 98965375451188) (lf 117108257235077) (lf 117108257235077)) (node (lf 12550840499) (lf 819749697698054188) (lf 12550840499) (lf 12550840499)) (node (lf 62128917192777) (lf 918844281857867848) (lf 62128917192777) (lf 62128917192777)) (node (lf 1117028512710705334) (lf 108861583835156) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 12684796045) (lf 1035933476472012864) (lf 12684796045) (lf 12684796045)) (node (lf 1548469) (lf 7379517383576880857140) (lf 1548469) (lf 1548469)) (node (lf 52232909905947) (lf 963886875201421396) (lf 52232909905947) (lf 52232909905947)) (node (lf 3277083) (lf 130852622024736) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1122439) (lf 3490139) (lf 127556503011396) (lf 1122439)) (node (lf 12148056197) (lf 123154362925152) (lf 12148056197) (lf 12148056197)) (node (lf 918844288368394372) (lf 918834386253217846) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 61029942616103) (lf 87970057289736) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 5435957257) (lf 810742494416699403) (lf 5435957257) (lf 5435957257)) (node (lf 792728653582860428) (lf 9150485864056349065240) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 13758980291) (lf 981886980865081402) (lf 13758980291) (lf 13758980291)) (node (lf 69826438291535) (lf 7305676342096147333132) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 118208171548823) (lf 918834384642424843) (lf 118208171548823) (lf 118208171548823)) (node (lf 103366241173668) (lf 8265006130714777223212) (lf 103366241173668) (lf 103366241173668)) (node (lf 1008921229187940496) (lf 981894677446475848) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1720444884563640382) (lf 114359276273686) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 6375858207) (lf 109960223391816) (lf 6375858207) (lf 6375858207)) (node (lf 96114251522628260181950494) (lf 9150485879449511854132) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 53332690034775) (lf 9150621005030519259220) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244331) (lf 8560081973902582349860) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506491) (lf 114360350015526) (lf 77978150488493595035746308)) (node (lf 10625756967207516225560) (lf 112159515082828) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 106115691421873) (lf 981883682330198068) (lf 106115691421873) (lf 106115691421873)) (node (lf 8265145767599913156766) (lf 1035945570495938646) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 1155211) (lf 3359091) (lf 8560181067388035842110) (lf 1155211)) (node (lf 11208532105) (lf 1117019160485757030) (lf 11208532105) (lf 11208532105)) (node (lf 127007486173379) (lf 1008906378800791606) (lf 127007486173379) (lf 127007486173379)) (node (lf 135805726941351) (lf 107761266884616) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 10134659219) (lf 94564711235591) (lf 10134659219) (lf 10134659219)) (node (lf 16040452267) (lf 8486511163792654336024) (lf 16040452267) (lf 16040452267)) (node (lf 114362968211596) (lf 8043699256020504772672) (lf 114362968211596) (lf 114362968211596)) (node (lf 811091) (lf 7453340366678639755276) (lf 811091) (lf 811091))) (node (node (lf 88520954912905) (lf 918836583665713163) (lf 88520954912905) (lf 88520954912905)) (node (lf 1107989974220161190) (lf 954857686519414828) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1744981) (lf 954875278705459276) (lf 1744981) (lf 1744981)) (node (lf 3383707) (lf 108861986488346) (lf 3383707) (lf 3383707)))) (node (node (node (lf 7158066364012550996100) (lf 3162439) (lf 107763548586026) (lf 7158066364012550996100)) (node (lf 2617548835) (lf 116556688949255) (lf 2617548835) (lf 2617548835)) (node (lf 5570617411) (lf 7896044233139708969014) (lf 5570617411) (lf 5570617411)) (node (lf 140752589668560) (lf 119855224062042) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 139275) (lf 3383707) (lf 127556637229126) (lf 139275)) (node (lf 90067113590792198824411146) (lf 774702707247513624) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 57729259970569) (lf 7527136375461634375738) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642341) (lf 82472767504396) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10182836929063844724740) (lf 900818890580885556) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12953460909) (lf 810742497637990444) (lf 12953460909) (lf 12953460909)) (node (lf 13893198023) (lf 8486511185782886891584) (lf 13893198023) (lf 13893198023)) (node (lf 8523800679) (lf 7453178241490100633620) (lf 8523800679) (lf 8523800679))) (node (node (lf 120409073901723) (lf 102263910547514) (lf 120409073901723) (lf 120409073901723)) (node (lf 855787295844221098) (lf 9150593961442522431532) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 12618104422856248672278) (lf 1008918475173527628) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3227925) (lf 8560036935707285307424) (lf 3227925) (lf 3227925)))) (node (node (node (lf 10000375941) (lf 3375445) (lf 130853695766576) (lf 10000375941)) (node (lf 29140078338083) (lf 1008926169741606923) (lf 29140078338083) (lf 29140078338083)) (node (lf 55531042054213) (lf 7527172402059630149686) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731139264549) (lf 136347898544228) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 1433735) (lf 954846692946640920) (lf 1433735) (lf 1433735)) (node (lf 3020251173) (lf 837753101091291160) (lf 3020251173) (lf 3020251173)) (node (lf 8560226109437932765320) (lf 918836585276473402) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15168258218) (lf 87970325725196) (lf 15168258218) (lf 15168258218))) (node (node (lf 14295670933) (lf 98965375549492) (lf 14295670933) (lf 14295670933)) (node (lf 12282388643) (lf 7527109346167288709164) (lf 12282388643) (lf 12282388643)) (node (lf 114912858317001) (lf 954873078876897352) (lf 114912858317001) (lf 114912858317001)) (node (lf 25233924214) (lf 87970996813846) (lf 25233924214) (lf 25233924214))) (node (node (lf 103364428988556) (lf 105562176995392) (lf 103364428988556) (lf 103364428988556)) (node (lf 69823350956091) (lf 819754095744565300) (lf 69823350956091) (lf 69823350956091)) (node (lf 1558297154224209946) (lf 8265123246295321624660) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3244321) (lf 114359947362336) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1122313) (lf 3375457) (lf 122059079008326) (lf 1122313)) (node (lf 30239724199971) (lf 123153758814219) (lf 30239724199971) (lf 30239724199971)) (node (lf 1630279) (lf 918834387998048310) (lf 1630279) (lf 1630279)) (node (lf 65427854647335) (lf 90169080578056) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 9731940489) (lf 837764092583575563) (lf 9731940489) (lf 9731940489)) (node (lf 3288719403) (lf 918817894384107544) (lf 3288719403) (lf 3288719403)) (node (lf 14698504387) (lf 1035930175722520634) (lf 14698504387) (lf 14698504387)) (node (lf 16040911055) (lf 8560054939110678544396) (lf 16040911055) (lf 16040911055))) (node (node (lf 6715326495144419672198) (lf 963870381587218443) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 103366241058964) (lf 864785694911365164) (lf 103366241058964) (lf 103366241058964)) (node (lf 5704933443) (lf 1008916275210747976) (lf 5704933443) (lf 5704933443)) (node (lf 17249018049) (lf 104463671476246) (lf 17249018049) (lf 17249018049))) (node (node (lf 14966595743) (lf 109960223506504) (lf 14966595743) (lf 14966595743)) (node (lf 106115691372719) (lf 8043699249423435006004) (lf 106115691372719) (lf 106115691372719)) (node (lf 69825498701903) (lf 1117009264277127252) (lf 69825498701903) (lf 69825498701903)) (node (lf 3211569) (lf 130852890460196) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1335429) (lf 3309887) (lf 8781650069469870669862) (lf 1335429)) (node (lf 15100813471) (lf 963886877550231636) (lf 15100813471) (lf 15100813471)) (node (lf 141300197744801) (lf 1008905281033994292) (lf 141300197744801) (lf 141300197744801)) (node (lf 1004422578034032798) (lf 1008926170010091610) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 1155085) (lf 3252619) (lf 127556100358206) (lf 1155085)) (node (lf 15637733513) (lf 136348770959472) (lf 15637733513) (lf 15637733513)) (node (lf 8486466154191170060422) (lf 1008906380545622070) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076870068535266394278) (lf 8560181037701221892104) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 10403111059) (lf 94565516541963) (lf 10403111059) (lf 10403111059)) (node (lf 1450033) (lf 83570400722968) (lf 1450033) (lf 1450033)) (node (lf 6376005711) (lf 9150503900445091135552) (lf 6376005711) (lf 6376005711)) (node (lf 2023651) (lf 8191237151226128269324) (lf 2023651) (lf 2023651))) (node (node (lf 84122707067016) (lf 963872580610506763) (lf 84122707067016) (lf 84122707067016)) (node (lf 9076653868811560468630) (lf 8265105209906579554348) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1531270608053633044) (lf 8265105227498765598796) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3260681) (lf 122056126218266) (lf 3260681) (lf 3260681)))) (node (node (node (lf 2483101701) (lf 3293511) (lf 108863462883376) (lf 2483101701)) (node (lf 3422871587) (lf 981902372551442443) (lf 3422871587) (lf 3422871587)) (node (lf 14161584323) (lf 837769593765707830) (lf 14161584323) (lf 14161584323)) (node (lf 1859683) (lf 1117015860944076896) (lf 1859683) (lf 1859683))) (node (node (lf 385055) (lf 3539327) (lf 127556905664586) (lf 385055)) (node (lf 102815948431523) (lf 810731504266543128) (lf 102815948431523) (lf 102815948431523)) (node (lf 12101532530700077006856) (lf 864793389747929146) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 13282196226605860044872) (lf 6272586616372495335436) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 117108257235091) (lf 954862082686615563) (lf 117108257235091) (lf 117108257235091)) (node (lf 864788446912544912) (lf 6863008545114027376684) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16040714439) (lf 105560633278528) (lf 16040714439) (lf 16040714439)) (node (lf 7986798647) (lf 90169885884436) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805797005) (lf 963875882433953856) (lf 10805797005) (lf 10805797005)) (node (lf 12953559227) (lf 1116987273641754668) (lf 12953559227) (lf 12953559227)) (node (lf 122609976533143) (lf 112158642569292) (lf 122609976533143) (lf 122609976533143)) (node (lf 3277079) (lf 104464342564896) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13221666949) (lf 3490133) (lf 1556542) (lf 13221666949)) (node (lf 55528894275589) (lf 119854284357643) (lf 55528894275589) (lf 55528894275589)) (node (lf 117111478853827) (lf 900819987743703094) (lf 117111478853827) (lf 117111478853827)) (node (lf 7047258181) (lf 136347898544240) (lf 7047258181) (lf 7047258181))) (node (node (lf 1695919) (lf 1008889885857349643) (lf 1695919) (lf 1695919)) (node (lf 3288702989) (lf 864774698050256920) (lf 3288702989) (lf 3288702989)) (node (lf 1663051) (lf 954865382295502906) (lf 1663051) (lf 1663051)) (node (lf 925741) (lf 90169349013516) (lf 925741) (lf 925741))) (node (node (lf 47832447000599) (lf 837769595309211702) (lf 47832447000599) (lf 47832447000599)) (node (lf 6863008549520194945170) (lf 8264979109117012951084) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 114912724066449) (lf 8265105225299742343240) (lf 114912724066449) (lf 114912724066449)) (node (lf 140754200477928) (lf 90170020102166) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 2214846487) (lf 954873081225707592) (lf 2214846487) (lf 2214846487)) (node (lf 69823350956079) (lf 837768494254080052) (lf 69823350956079) (lf 69823350956079)) (node (lf 122610245066907) (lf 1008922871475208276) (lf 122610245066907) (lf 122610245066907)) (node (lf 3309861) (lf 8781695102167609573408) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9740205143287027277830) (lf 3514795) (lf 1654858) (lf 9740205143287027277830)) (node (lf 10847144907794593103878) (lf 9060614244) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 56630687899719) (lf 954863185017077814) (lf 56630687899719) (lf 56630687899719)) (node (lf 108203214782563847118569510) (lf 96766150443016) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 10805715081) (lf 918828887084204039) (lf 10805715081) (lf 10805715081)) (node (lf 3154468903) (lf 954846692342661144) (lf 3154468903) (lf 3154468903)) (node (lf 44535388921869) (lf 1035930176393625658) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584211025) (lf 96766418878476) (lf 7584211025) (lf 7584211025))) (node (node (lf 7896026205551422750854) (lf 100064618643510) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11437512784544503578662) (lf 900814491930394668) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6107586627) (lf 109958679789640) (lf 6107586627) (lf 6107586627)) (node (lf 3187075) (lf 130851950936086) (lf 3187075) (lf 3187075))) (node (node (lf 12819095703) (lf 963882479772155980) (lf 12819095703) (lf 12819095703)) (node (lf 7084410014100092207262) (lf 918833288486420532) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 69825364418639) (lf 981902374027870294) (lf 69825364418639) (lf 69825364418639)) (node (lf 3375413) (lf 108862791794726) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 286725) (lf 3359031) (lf 130853024677926) (lf 286725)) (node (lf 35736342749209) (lf 112159246549068) (lf 35736342749209) (lf 35736342749209)) (node (lf 860289795624386718) (lf 8265105214304626065460) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 123710025195727) (lf 9150593984532266614870) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 13490135177) (lf 3457383) (lf 1900648) (lf 13490135177)) (node (lf 15503515811) (lf 136347495727115) (lf 15503515811) (lf 15503515811)) (node (lf 113812943986883) (lf 963870383332311094) (lf 113812943986883) (lf 113812943986883)) (node (lf 131407277777063) (lf 111059801817096) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 14027202705) (lf 954857688062918700) (lf 14027202705) (lf 14027202705)) (node (lf 7449600047) (lf 9150548914451132366872) (lf 7449600047) (lf 7449600047)) (node (lf 114912724082829) (lf 900825485301841984) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584161873) (lf 111060070252556) (lf 7584161873) (lf 7584161873))) (node (node (lf 18143619751945) (lf 1116992772206690358) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015642841239) (lf 8486421102795223040044) (lf 105015642841239) (lf 105015642841239)) (node (lf 14295916691) (lf 1117002666804641864) (lf 14295916691) (lf 14295916691)) (node (lf 3260675) (lf 93468823470106) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1597575) (lf 3440961) (lf 108863060230186) (lf 1597575)) (node (lf 12953329809) (lf 116557293060180) (lf 12953329809) (lf 12953329809)) (node (lf 1153027620231151776) (lf 1035926877858742324) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1585320401457250336) (lf 1035947767908565082) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 13758505101) (lf 3473785) (lf 8560181070686570725444) (lf 13758505101)) (node (lf 96768164659336) (lf 7527046284777389129752) (lf 96768164659336) (lf 96768164659336)) (node (lf 57729259987013) (lf 1035927977370370102) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908841) (lf 81373255860236) (lf 1908841) (lf 1908841))) (node (node (lf 7748434236364146507923) (lf 94566456066059) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11215908654132681342992) (lf 1035911485635477528) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6375989319) (lf 963875880085143616) (lf 6375989319) (lf 6375989319)) (node (lf 1728691) (lf 114358605185036) (lf 1728691) (lf 1728691))) (node (node (lf 10404368998033136959498) (lf 102261292744715) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1414164371814563866) (lf 981879283478380588) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 117112082825364) (lf 8265123241897275113548) (lf 117112082825364) (lf 117112082825364)) (node (lf 3211535) (lf 111061009776666) (lf 3211535) (lf 3211535)))) (node (node (node (lf 2483200005) (lf 3244363) (lf 127555160834096) (lf 2483200005)) (node (lf 11476983971) (lf 1035945571099918422) (lf 11476983971) (lf 11476983971)) (node (lf 14161633475) (lf 7896071254737473241142) (lf 14161633475) (lf 14161633475)) (node (lf 1892579) (lf 123153758945376) (lf 1892579) (lf 1892579))) (node (node (lf 1302673) (lf 774702701744422923) (lf 130857453863016) (lf 1302673)) (node (lf 12550791339) (lf 819738701776470040) (lf 12550791339) (lf 12550791339)) (node (lf 114912455614601) (lf 900822187572265018) (lf 114912455614601) (lf 114912455614601)) (node (lf 136355080093896) (lf 7453178237092054122508) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 12147957909) (lf 98962757812231) (lf 12147957909) (lf 12147957909)) (node (lf 3557187603) (lf 8043600165833586163756) (lf 3557187603) (lf 3557187603)) (node (lf 62127843418185) (lf 1116998268758130752) (lf 62127843418185) (lf 62127843418185)) (node (lf 16577781975) (lf 1212436) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805747853) (lf 105559827677191) (lf 10805747853) (lf 10805747853)) (node (lf 12953559213) (lf 1116987273641852972) (lf 12953559213) (lf 12953559213)) (node (lf 1108007568553853078) (lf 1117004866230616140) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3162395) (lf 1310752) (lf 3162395) (lf 3162395)))) (node (node (node (lf 188423) (lf 3359067) (lf 114362363281476) (lf 188423)) (node (lf 99517413499043) (lf 123152013983755) (lf 99517413499043) (lf 99517413499043)) (node (lf 117111747289221) (lf 7896125297933001785398) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892455) (lf 81372987424776) (lf 1892455) (lf 1892455))) (node (node (lf 5435957261) (lf 83570400100363) (lf 5435957261) (lf 5435957261)) (node (lf 95119232770189) (lf 8265042148516679974936) (lf 95119232770189) (lf 95119232770189)) (node (lf 120410416455883) (lf 9150548933142830039098) (lf 120410416455883) (lf 120410416455883)) (node (lf 69826572574823) (lf 8191102043237306908684) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 100615582834835) (lf 900819990092513334) (lf 100615582834835) (lf 100615582834835)) (node (lf 1387137825643986964) (lf 7379562415175108132908) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 941365585509941392) (lf 8265123239698251857992) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2097340) (lf 104463671476246) (lf 2097340) (lf 2097340))) (node (node (lf 6375596059) (lf 109960491728968) (lf 6375596059) (lf 6375596059)) (node (lf 69823216672815) (lf 8043681235024925491252) (lf 69823216672815) (lf 69823216672815)) (node (lf 122060489179290) (lf 1117009263874310228) (lf 122060489179290) (lf 122060489179290)) (node (lf 3309863) (lf 8560054952304818077732) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 286739) (lf 3359035) (lf 8781505954281794551846) (lf 286739)) (node (lf 53330676293649) (lf 112157702848519) (lf 53330676293649) (lf 53330676293649)) (node (lf 175926223028256) (lf 963869284760207412) (lf 175926223028256) (lf 175926223028256)) (node (lf 122610245099727) (lf 117656200708182) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 221195) (lf 3309935) (lf 7674728344649111994430) (lf 221195)) (node (lf 127005875298467) (lf 8456536075) (lf 127005875298467) (lf 127005875298467)) (node (lf 127007486189767) (lf 981884781036519478) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407143526567) (lf 104462731952136) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 5570207763) (lf 981879282806915083) (lf 5570207763) (lf 5570207763)) (node (lf 16040468655) (lf 981868289167409176) (lf 16040468655) (lf 16040468655)) (node (lf 936861435992506508) (lf 900825487046672448) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 974947) (lf 127552744914956) (lf 974947) (lf 974947))) (node (node (lf 88520954929301) (lf 864793387331960843) (lf 88520954929301) (lf 88520954929301)) (node (lf 135802505322647) (lf 7896161321232462676012) (lf 135802505322647) (lf 135802505322647)) (node (lf 14698569923) (lf 8265096220299510841420) (lf 14698569923) (lf 14698569923)) (node (lf 3449251) (lf 8191147086930162090010) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1335443) (lf 3178821) (lf 122057199960106) (lf 1335443)) (node (lf 123705863905425) (lf 116557293158484) (lf 123705863905425) (lf 123705863905425)) (node (lf 5033730115) (lf 7379535399074901999670) (lf 5033730115) (lf 5033730115)) (node (lf 123710025113761) (lf 1035947768579670106) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 112711552835717) (lf 3219847) (lf 114362497499206) (lf 112711552835717)) (node (lf 127555161342088) (lf 774702705502683160) (lf 127555161342088) (lf 127555161342088)) (node (lf 57729259986953) (lf 100064014762038) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642343) (lf 82472767504396) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 29138736029701) (lf 837768490630152203) (lf 29138736029701) (lf 29138736029701)) (node (lf 11879702701) (lf 7822230229749414133804) (lf 11879702701) (lf 11879702701)) (node (lf 14027448519) (lf 981890278594658368) (lf 14027448519) (lf 14027448519)) (node (lf 8121147495) (lf 8560289126291302236172) (lf 8121147495) (lf 8121147495))) (node (node (lf 12550627475) (lf 1116994971498381370) (lf 12550627475) (lf 12550627475)) (node (lf 105015911276699) (lf 1008900881242652716) (lf 105015911276699) (lf 105015911276699)) (node (lf 47834326425623) (lf 1008918473428697164) (lf 47834326425623) (lf 47834326425623)) (node (lf 3326223) (lf 90170691190816) (lf 3326223) (lf 3326223)))) (node (node (node (lf 10000343173) (lf 3178833) (lf 114361021104176) (lf 10000343173)) (node (lf 15235113123) (lf 117656804900950) (lf 15235113123) (lf 15235113123)) (node (lf 46734143692867) (lf 864791191529979958) (lf 46734143692867) (lf 46734143692867)) (node (lf 1859747) (lf 126452293746788) (lf 1859747) (lf 1859747))) (node (node (lf 1433739) (lf 864774700399067160) (lf 1433739) (lf 1433739)) (node (lf 26941055131685) (lf 819738703521300504) (lf 26941055131685) (lf 26941055131685)) (node (lf 128107132035209) (lf 7896125300132025040954) (lf 128107132035209) (lf 128107132035209)) (node (lf 15973761226) (lf 8781343810401557757964) (lf 15973761226) (lf 15973761226))) (node (node (lf 117110136316053) (lf 1035926879402246196) (lf 117110136316053) (lf 117110136316053)) (node (lf 12148170915) (lf 9150404810258172526636) (lf 12148170915) (lf 12148170915)) (node (lf 53331750363153) (lf 918844282663174216) (lf 53331750363153) (lf 53331750363153)) (node (lf 2039929) (lf 114359142055956) (lf 2039929) (lf 2039929))) (node (node (lf 87971266199692) (lf 105562176880704) (lf 87971266199692) (lf 87971266199692)) (node (lf 1548461) (lf 7527091336166825705524) (lf 1548461) (lf 1548461)) (node (lf 52232909840411) (lf 963886876006727764) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293467) (lf 104464342564896) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1237127) (lf 3277151) (lf 111063962566726) (lf 1237127)) (node (lf 99517413499013) (lf 123152819290123) (lf 99517413499013) (lf 99517413499013)) (node (lf 954873085387358340) (lf 8486421108292781178934) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 57731273252903) (lf 8191075019440519381000) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 3288604689) (lf 810742500255236140) (lf 3288604689) (lf 3288604689)) (node (lf 846773498580123788) (lf 7896125281440327368728) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14698520779) (lf 1008908577824047162) (lf 14698520779) (lf 14698520779)) (node (lf 69826438291503) (lf 7453250294686092181516) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 118209782161559) (lf 954863185621057590) (lf 118209782161559) (lf 118209782161559)) (node (lf 103366241173652) (lf 864785693166534700) (lf 103366241173652) (lf 103366241173652)) (node (lf 1728595) (lf 9150566955237920948296) (lf 1728595) (lf 1728595)) (node (lf 1720444884563509310) (lf 1228822) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10805829787) (lf 109958679560203) (lf 10805829787) (lf 10805829787)) (node (lf 106115691405495) (lf 900818889976905780) (lf 106115691405495) (lf 106115691405495)) (node (lf 53332690034767) (lf 1035944470984310868) (lf 53332690034767) (lf 53332690034767)) (node (lf 3260715) (lf 108862657576996) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1106053) (lf 3522875) (lf 122056931524646) (lf 1106053)) (node (lf 10625756967207516176400) (lf 1117004866834595916) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 106115691421857) (lf 981883683269722164) (lf 106115691421857) (lf 106115691421857)) (node (lf 1008928926708973726) (lf 1117010363386036310) (lf 1008928926708973726) (lf 1008928926708973726))) (node (node (lf 1269899) (lf 3391859) (lf 8781541996272953114686) (lf 1269899)) (node (lf 15637733541) (lf 126452897923174) (lf 15637733541) (lf 15637733541)) (node (lf 127008023044291) (lf 8486511180285328752694) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407143297191) (lf 8560172030501967134728) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10403094675) (lf 94564711235595) (lf 10403094675) (lf 10403094675)) (node (lf 12819226791) (lf 1008889886931681304) (lf 12819226791) (lf 12819226791)) (node (lf 1695823) (lf 8265060184905422045248) (lf 1695823) (lf 1695823)) (node (lf 811059) (lf 7674701295563557027852) (lf 811059) (lf 811059))) (node (node (lf 720660063086346376) (lf 954865384644313146) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1107989974220161174) (lf 9150539918246993887276) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 46734814781461) (lf 9150539935839179931724) (lf 46734814781461) (lf 46734814781461)) (node (lf 3178761) (lf 111061009776666) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1089541) (lf 3211591) (lf 108863060230186) (lf 1089541)) (node (lf 2885984291) (lf 116557293273172) (lf 2885984291) (lf 2885984291)) (node (lf 6644359235) (lf 8264979114614571089974) (lf 6644359235) (lf 6644359235)) (node (lf 123709957996704) (lf 1117012562812010586) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 253969) (lf 3408255) (lf 130855172161606) (lf 253969)) (node (lf 10994466657705893576714) (lf 810731502521712664) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 57729796874249) (lf 7822284280641524072506) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129454227529) (lf 8781325796003048243212) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 10182981044251920580612) (lf 918833289090400308) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11879686289) (lf 810742498443296812) (lf 11879686289) (lf 11879686289)) (node (lf 14966972619) (lf 1008911877164236864) (lf 14966972619) (lf 14966972619)) (node (lf 8523800663) (lf 87970862596116) (lf 8523800663) (lf 8523800663))) (node (node (lf 120409073868947) (lf 918839886160166976) (lf 120409073868947) (lf 120409073868947)) (node (lf 855787295844221082) (lf 1008900882987483180) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 12618104419007622332438) (lf 1035940071327170636) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3162391) (lf 93469226123296) (lf 3162391) (lf 3162391)))) (node (node (node (lf 11074117765) (lf 3391829) (lf 107764890763326) (lf 11074117765)) (node (lf 55528894275619) (lf 119853479051275) (lf 55528894275619) (lf 55528894275619)) (node (lf 55531042086981) (lf 7822320307239519846454) (lf 55531042086981) (lf 55531042086981)) (node (lf 6778806341) (lf 1117019159479058534) (lf 6778806341) (lf 6778806341))) (node (node (lf 1695879) (lf 963853892201398296) (lf 1695879) (lf 1695879)) (node (lf 3020251149) (lf 9150422813661565763608) (lf 3020251149) (lf 3020251149)) (node (lf 1044945627757707400) (lf 918836586081779770) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 130857051963562) (lf 6272631652368769122316) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 117110136283269) (lf 1116991672695062580) (lf 117110136283269) (lf 117110136283269)) (node (lf 12282388627) (lf 7822257251347178405932) (lf 12282388627) (lf 12282388627)) (node (lf 123709085573325) (lf 954873079682203720) (lf 123709085573325) (lf 123709085573325)) (node (lf 25233924200) (lf 6272631657866327261206) (lf 25233924200) (lf 25233924200))) (node (node (lf 103364831641740) (lf 105561572507659) (lf 103364831641740) (lf 103364831641740)) (node (lf 35738356211759) (lf 819754096684089396) (lf 35738356211759) (lf 35738356211759)) (node (lf 1558295504352788506) (lf 981901273710936148) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3277089) (lf 122056528871456) (lf 3277089) (lf 3277089)))) (node (node (node (lf 9739988966106397196292) (lf 3408225) (lf 127556637229126) (lf 9739988966106397196292)) (node (lf 56628540137507) (lf 126452897726564) (lf 56628540137507) (lf 56628540137507)) (node (lf 47833655337027) (lf 954863183272247350) (lf 47833655337027) (lf 47833655337027)) (node (lf 108203214782563847118798918) (lf 91268592222216) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 10805715085) (lf 837764098019508268) (lf 10805715085) (lf 10805715085)) (node (lf 3288719399) (lf 918817895323631640) (lf 3288719399) (lf 3288719399)) (node (lf 8043708269824413548682) (lf 102262098395194) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040911023) (lf 8781415867995595816972) (lf 16040911023) (lf 16040911023))) (node (node (lf 7895918115861830975622) (lf 981884783385329718) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1499191) (lf 7527172396562072010796) (lf 1499191) (lf 1499191)) (node (lf 6107619411) (lf 9150593976835685220424) (lf 6107619411) (lf 6107619411)) (node (lf 17248821441) (lf 114359276273686) (lf 17248821441) (lf 17248821441))) (node (node (lf 10671579287) (lf 954875276826345483) (lf 10671579287) (lf 10671579287)) (node (lf 106115691372703) (lf 918833286741590068) (lf 106115691372703) (lf 106115691372703)) (node (lf 69825498701855) (lf 8265123247394833252438) (lf 69825498701855) (lf 69825498701855)) (node (lf 3244337) (lf 104464611000356) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1597573) (lf 3326271) (lf 96768432144426) (lf 1597573)) (node (lf 106113677910169) (lf 981901276059746388) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115557105825) (lf 1035926877187637300) (lf 106115557105825) (lf 106115557105825)) (node (lf 1843297) (lf 8486511200076538052698) (lf 1843297) (lf 1843297))) (node (node (lf 9887652990688889487364) (lf 3375481) (lf 130854635290686) (lf 9887652990688889487364)) (node (lf 11879620745) (lf 9060728944) (lf 11879620745) (lf 11879620745)) (node (lf 8486466157489772093574) (lf 1035927976699265078) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 8781695141208057757862) (lf 114358336749576) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 12013723795) (lf 94567329038380) (lf 12013723795) (lf 12013723795)) (node (lf 62126769446959) (lf 1116976278525476888) (lf 62126769446959) (lf 62126769446959)) (node (lf 7449747535) (lf 918839885556187200) (lf 7449747535) (lf 7449747535)) (node (lf 2023635) (lf 108861046964236) (lf 2023635) (lf 2023635))) (node (node (lf 87971199107208) (lf 981886979388424203) (lf 87971199107208) (lf 87971199107208)) (node (lf 1531963) (lf 963864884968865836) (lf 1531963) (lf 1531963)) (node (lf 186922681532436) (lf 963882477154910284) (lf 186922681532436) (lf 186922681532436)) (node (lf 3293449) (lf 130852219371546) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630585349) (lf 3342663) (lf 111062486171696) (lf 4630585349)) (node (lf 11208532131) (lf 1008923970718318603) (lf 11208532131) (lf 11208532131)) (node (lf 15235326147) (lf 9150422830154240180278) (lf 15235326147) (lf 15235326147)) (node (lf 6913040483) (lf 123153758847072) (lf 6913040483) (lf 6913040483))) (node (node (lf 647199) (lf 83571943604235) (lf 122059750096976) (lf 647199)) (node (lf 11611234467) (lf 6863008534118911098904) (lf 11611234467) (lf 11611234467)) (node (lf 114912455614661) (lf 8486367067296275890234) (lf 114912455614661) (lf 114912455614661)) (node (lf 136904835915977) (lf 6493947545257412608012) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 12147925139) (lf 963869285364187188) (lf 12147925139) (lf 12147925139)) (node (lf 1466419) (lf 7084369473998944649260) (lf 1466419) (lf 1466419)) (node (lf 16040845519) (lf 1116998268758032448) (lf 16040845519) (lf 16040845519)) (node (lf 7986667575) (lf 6494019607249497178132) (lf 7986667575) (lf 7986667575))) (node (node (lf 12684894363) (lf 963875879145439243) (lf 12684894363) (lf 12684894363)) (node (lf 12685107381) (lf 94566456524844) (lf 12685107381) (lf 12685107381)) (node (lf 1108007568553951430) (lf 1035940071998275660) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3293463) (lf 107762877497376) (lf 3293463) (lf 3293463)))) (node (node (node (lf 13221798021) (lf 3539285) (lf 122058542137406) (lf 13221798021)) (node (lf 10773132750418740527108) (lf 119856096477274) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 117111747289283) (lf 900819988549009462) (lf 117111747289283) (lf 117111747289283)) (node (lf 7047258149) (lf 76974940848136) (lf 7047258149) (lf 7047258149))) (node (node (lf 7600842271574581133446) (lf 83569594793991) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3020201997) (lf 864774698855563288) (lf 3020201997) (lf 3020201997)) (node (lf 99739700883462732043010058) (lf 954865383100809274) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 827469) (lf 8560027917512914272268) (lf 827469) (lf 827469))) (node (node (lf 84022336846697872777953286) (lf 837769590141796363) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1482805) (lf 837764095402262572) (lf 1482805) (lf 1482805)) (node (lf 123709085556881) (lf 963880278131654728) (lf 123709085556881) (lf 123709085556881)) (node (lf 17181909238) (lf 91269531746326) (lf 17181909238) (lf 17181909238))) (node (node (lf 4228128799) (lf 963880280480464968) (lf 4228128799) (lf 4228128799)) (node (lf 69823350956063) (lf 7527136372163099492404) (lf 69823350956063) (lf 69823350956063)) (node (lf 122610245001371) (lf 1008922872280514644) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162407) (lf 93469494558756) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10268778629) (lf 3391845) (lf 1704016) (lf 10268778629)) (node (lf 10847144912192639614982) (lf 7517011979) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 56630687883331) (lf 8043744286519220420662) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407277777123) (lf 96766150443016) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 11879456905) (lf 918828891043889196) (lf 11879456905) (lf 11879456905)) (node (lf 4228243499) (lf 8043744270026546003992) (lf 4228243499) (lf 4228243499)) (node (lf 42336231399437) (lf 1035930177333149754) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584210993) (lf 8191147079233580695564) (lf 7584210993) (lf 7584210993))) (node (node (lf 1253401) (lf 100062269456395) (lf 1253401) (lf 1253401)) (node (lf 11437512784544503578646) (lf 7896125292435443646508) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6107586579) (lf 1117002666804543560) (lf 6107586579) (lf 6107586579)) (node (lf 3195139) (lf 8560289131788860375062) (lf 3195139) (lf 3195139))) (node (node (lf 14966579351) (lf 981896874993221639) (lf 14966579351) (lf 14966579351)) (node (lf 864796144299327662) (lf 954862083760619572) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 69825364418591) (lf 9150566962934502342742) (lf 69825364418591) (lf 69825364418591)) (node (lf 3391797) (lf 114360350015526) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 548869) (lf 3408183) (lf 7305766428382346068006) (lf 548869)) (node (lf 53330676293663) (lf 112156897542155) (lf 53330676293663) (lf 53330676293663)) (node (lf 1581121) (lf 963869283015376948) (lf 1581121) (lf 1581121)) (node (lf 123710025195679) (lf 1035945568885309526) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 7379382255801213173892) (lf 3342697) (lf 1949806) (lf 7379382255801213173892)) (node (lf 12282355879) (lf 136348770959460) (lf 12282355879) (lf 12282355879)) (node (lf 118210990497987) (lf 9150548930943806783542) (lf 118210990497987) (lf 118210990497987)) (node (lf 135805324288199) (lf 1114120) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 7674638256168252833928) (lf 954857684640038923) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11879702699) (lf 963853891597418520) (lf 11879702699) (lf 11879702699)) (node (lf 112713566560397) (lf 8486403099391829803072) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584161841) (lf 114358605185036) (lf 7584161841) (lf 7584161841))) (node (node (lf 1261025489527685140) (lf 100064618856502) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 100617327796375) (lf 918828889500385324) (lf 100617327796375) (lf 100617327796375)) (node (lf 14698602707) (lf 109959619412040) (lf 14698602707) (lf 14698602707)) (node (lf 3293443) (lf 7674611231267590848538) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1204363) (lf 3506497) (lf 111062083518506) (lf 1204363)) (node (lf 15100813457) (lf 116554944118795) (lf 15100813457) (lf 15100813457)) (node (lf 1153027620231053472) (lf 9150620987438333214772) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1585320401457250336) (lf 119854284439642) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 112711552868493) (lf 3506553) (lf 114362363281476) (lf 112711552868493)) (node (lf 127555161342116) (lf 7822194189957278826520) (lf 127555161342116) (lf 127555161342116)) (node (lf 40136939708425) (lf 9150620988537844842550) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129454243941) (lf 6051207673089068548108) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1220629) (lf 819754097288069172) (lf 1220629) (lf 1220629)) (node (lf 11216124835161333678124) (lf 1116976278525575192) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 7449731143) (lf 963875880890449984) (lf 7449731143) (lf 7449731143)) (node (lf 135255098540210) (lf 8191291194421656813580) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 10671579283) (lf 102263641997370) (lf 10671579283) (lf 10671579283)) (node (lf 1414162721943142426) (lf 981879284283686956) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14295793812) (lf 981896875664425036) (lf 14295793812) (lf 14295793812)) (node (lf 3244303) (lf 114359544709146) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630683653) (lf 3260747) (lf 130853695766576) (lf 4630683653)) (node (lf 12013854883) (lf 117656804786262) (lf 12013854883) (lf 12013854883)) (node (lf 15235375299) (lf 8265006136212335362102) (lf 15235375299) (lf 15235375299)) (node (lf 15504007363) (lf 1117015861346893920) (lf 15504007363) (lf 15504007363))) (node (node (lf 1433745) (lf 810731504870522904) (lf 8781695136252470034526) (lf 1433745)) (node (lf 12550758563) (lf 8486322012608304431128) (lf 12550758563) (lf 12550758563)) (node (lf 128106595147913) (lf 9150485882748046737466) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040878251) (lf 84671790792716) (lf 16040878251) (lf 16040878251))) (node (node (lf 14295441557) (lf 98965107015732) (lf 14295441557) (lf 14295441557)) (node (lf 3959873587) (lf 8264961094718503436332) (lf 3959873587) (lf 3959873587)) (node (lf 62128917192781) (lf 105561572900928) (lf 62128917192781) (lf 62128917192781)) (node (lf 16577781943) (lf 127553281785876) (lf 16577781943) (lf 16577781943))) (node (node (lf 12684894357) (lf 105562176782400) (lf 12684894357) (lf 12684894357)) (node (lf 1581245) (lf 94566456623148) (lf 1581245) (lf 1581245)) (node (lf 9076798001593970114710) (lf 8043744303011894837332) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195163) (lf 122056528871456) (lf 3195163) (lf 3195163)))) (node (node (node (lf 319495) (lf 3391835) (lf 1605700) (lf 319495)) (node (lf 12148121765) (lf 123154631262304) (lf 12148121765) (lf 12148121765)) (node (lf 954875284611965122) (lf 8043699250522946633782) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 61029942616163) (lf 82472499068936) (lf 61029942616163) (lf 61029942616163))) (node (node (lf 2214731785) (lf 1116976279532273688) (lf 2214731785) (lf 2214731785)) (node (lf 97318390243469) (lf 900803495069286424) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893214411) (lf 963872583295090746) (lf 13893214411) (lf 13893214411)) (node (lf 69826572574799) (lf 93467883945996) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 118207768879251) (lf 918834384642424839) (lf 118207768879251) (lf 118207768879251)) (node (lf 169328347742228) (lf 7527136367765052981292) (lf 169328347742228) (lf 169328347742228)) (node (lf 1008921229322190992) (lf 981894676641169480) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 69826438225983) (lf 107762206408726) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 4228112407) (lf 1035937874518523976) (lf 4228112407) (lf 4228112407)) (node (lf 69823216672799) (lf 900818888232075316) (lf 69823216672799) (lf 69823216672799)) (node (lf 120410617757850) (lf 116556689080404) (lf 120410617757850) (lf 120410617757850)) (node (lf 3326247) (lf 7010555471708161441828) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 548883) (lf 3391803) (lf 108862791794726) (lf 548883)) (node (lf 10625612834976808763408) (lf 112159246647372) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 1441187619047604256) (lf 8265123228703135580212) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 122610245099679) (lf 1035945569556414550) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 352267) (lf 3342703) (lf 107764890763326) (lf 352267)) (node (lf 8486322024707295297670) (lf 126452897808486) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127008023060679) (lf 981884781841825846) (lf 127008023060679) (lf 127008023060679)) (node (lf 127008828350631) (lf 7305793433487435923464) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1812127763) (lf 981879286095626284) (lf 1812127763) (lf 1812127763)) (node (lf 11745452199) (lf 981868290106933272) (lf 11745452199) (lf 11745452199)) (node (lf 114362968260748) (lf 7822338327135587500096) (lf 114362968260748) (lf 114362968260748)) (node (lf 974931) (lf 130851279847436) (lf 974931) (lf 974931))) (node (node (lf 84122774184073) (lf 864793392365174842) (lf 84122774184073) (lf 84122774184073)) (node (lf 135801968320663) (lf 8043735273822407524396) (lf 135801968320663) (lf 135801968320663)) (node (lf 14698569875) (lf 954875277900152908) (lf 14698569875) (lf 14698569875)) (node (lf 3514795) (lf 104463939911706) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597587) (lf 3195205) (lf 127554758180906) (lf 1597587)) (node (lf 123708011454617) (lf 116555749425163) (lf 123708011454617) (lf 123708011454617)) (node (lf 6644342851) (lf 7527109351664846848054) (lf 6644342851) (lf 6644342851)) (node (lf 141302345490593) (lf 1035947769519194202) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 13758734477) (lf 3416479) (lf 8560226107782356140102) (lf 13758734477)) (node (lf 127555161325704) (lf 774702706307989528) (lf 127555161325704) (lf 127555161325704)) (node (lf 57729796874309) (lf 1116992771602710582) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129454243913) (lf 7010438364923710062604) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 46732801155093) (lf 837768496066019380) (lf 46732801155093) (lf 46732801155093)) (node (lf 106114751783085) (lf 7896017206044386557996) (lf 106114751783085) (lf 106114751783085)) (node (lf 14966989007) (lf 981890279399964736) (lf 14966989007) (lf 14966989007)) (node (lf 8121147479) (lf 8781650055176219508748) (lf 8121147479) (lf 8121147479))) (node (node (lf 14698111123) (lf 102263642112058) (lf 14698111123) (lf 14698111123)) (node (lf 105015911211163) (lf 8486511174787770613804) (lf 105015911211163) (lf 105015911211163)) (node (lf 52232641372183) (lf 1008918474234003532) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178773) (lf 91270202834976) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11074084997) (lf 3211601) (lf 122057602613296) (lf 11074084997)) (node (lf 8338730055520019054755) (lf 117656200593419) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 46734412161093) (lf 9150449851752004452406) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258211) (lf 136347495825508) (lf 7047258211) (lf 7047258211))) (node (node (lf 1695883) (lf 900803497418096664) (lf 1695883) (lf 1695883)) (node (lf 26941055131661) (lf 7084387477402337886232) (lf 26941055131661) (lf 26941055131661)) (node (lf 1044949476249747652) (lf 8043699252721969889338) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15973761194) (lf 87970325725196) (lf 15973761194) (lf 15973761194))) (node (node (lf 12147925125) (lf 98965107114036) (lf 12147925125) (lf 12147925125)) (node (lf 12148170899) (lf 819749698637578284) (lf 12148170899) (lf 12148170899)) (node (lf 101553901283135817486237712) (lf 9150503904843137646664) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 206716307161192) (lf 122055723565076) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 103364831690900) (lf 105560632983563) (lf 103364831690900) (lf 103364831690900)) (node (lf 1564735) (lf 8264961099116549947444) (lf 1564735) (lf 1564735)) (node (lf 1558297154224275530) (lf 9150548947436481200212) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3178785) (lf 8191246169420499304480) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1368199) (lf 3318163) (lf 114362497499206) (lf 1368199)) (node (lf 810742502000967812) (lf 1117015861950873696) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 954875284410613892) (lf 918834387058524214) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 61029808365607) (lf 90169080578056) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 5436088337) (lf 819749693805658123) (lf 5436088337) (lf 5436088337)) (node (lf 846771849111306380) (lf 8265060162915189489688) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 13893198019) (lf 1008908578629353530) (lf 13893198019) (lf 13893198019)) (node (lf 13503521126143398363182) (lf 93467883945996) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 118209782145171) (lf 954863182198259723) (lf 118209782145171) (lf 118209782145171)) (node (lf 99517749035156) (lf 864785693971841068) (lf 99517749035156) (lf 99517749035156)) (node (lf 5839167571) (lf 981894678385999944) (lf 5839167571) (lf 5839167571)) (node (lf 1720444884026638398) (lf 122055857782806) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 10805829783) (lf 109960491827272) (lf 10805829783) (lf 10805829783)) (node (lf 106115691405487) (lf 7822338320538517733428) (lf 106115691405487) (lf 106115691405487)) (node (lf 69825498701915) (lf 1117009263874408532) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326251) (lf 1343524) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1138821) (lf 3244351) (lf 127554489745446) (lf 1138821)) (node (lf 10805829785) (lf 112159246762060) (lf 10805829785) (lf 10805829785)) (node (lf 106115691323553) (lf 1008905279289163828) (lf 106115691323553) (lf 106115691323553)) (node (lf 1008928926708908190) (lf 117656200806486) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 1400971) (lf 3424627) (lf 114361960628286) (lf 1400971)) (node (lf 11879637129) (lf 136348502524016) (lf 11879637129) (lf 11879637129)) (node (lf 7896134315035445444742) (lf 1008906379606097974) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 135805189808295) (lf 7674737322161552801800) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 12013707411) (lf 94567328940076) (lf 12013707411) (lf 12013707411)) (node (lf 16040452263) (lf 1008889887871205400) (lf 16040452263) (lf 16040452263)) (node (lf 5436465227) (lf 918839883811356736) (lf 5436465227) (lf 5436465227)) (node (lf 679987) (lf 104463000387596) (lf 679987) (lf 679987))) (node (node (lf 720660063086346376) (lf 954865381221548043) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1107986125593821334) (lf 954857687458938924) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 186922681647172) (lf 954875279644983372) (lf 186922681647172) (lf 186922681647172)) (node (lf 3211529) (lf 114359544709146) (lf 3211529) (lf 3211529)))) (node (node (node (lf 872488965) (lf 3227975) (lf 8560226092389193351210) (lf 872488965)) (node (lf 6644080675) (lf 116556688949259) (lf 6644080675) (lf 6644080675)) (node (lf 13356277955) (lf 837769592960401462) (lf 13356277955) (lf 13356277955)) (node (lf 140752589668512) (lf 1035951066443448416) (lf 140752589668512) (lf 140752589668512))) (node (node (lf 385035) (lf 3441023) (lf 8560289158177139441734) (lf 385035)) (node (lf 102816082665643) (lf 810731503327019032) (lf 102816082665643) (lf 102816082665643)) (node (lf 12101532530700077023300) (lf 7896071256936496496698) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 66527500738633) (lf 6051225687487578062860) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10268876947) (lf 918833285130780683) (lf 10268876947) (lf 10268876947)) (node (lf 106114751766673) (lf 9150395803058917769260) (lf 106114751766673) (lf 106114751766673)) (node (lf 16040714443) (lf 1008911878103760960) (lf 16040714443) (lf 16040714443)) (node (lf 8523800631) (lf 6272631656766815633428) (lf 8523800631) (lf 8523800631))) (node (node (lf 8043618172539877081226) (lf 918839882200645643) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 855787295844155546) (lf 1035922479141126188) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 122609976631447) (lf 112157703045196) (lf 122609976631447) (lf 122609976631447)) (node (lf 3211543) (lf 96767761055776) (lf 3211543) (lf 3211543)))) (node (node (node (lf 13221601413) (lf 3424597) (lf 108864402407486) (lf 13221601413)) (node (lf 29140078338053) (lf 119856096378970) (lf 29140078338053) (lf 29140078338053)) (node (lf 97926681079912863791333380) (lf 8043681236124437119030) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6778806309) (lf 126452293828710) (lf 6778806309) (lf 6778806309))) (node (node (lf 1433759) (lf 981868287690473479) (lf 1433759) (lf 1433759)) (node (lf 26941055082509) (lf 837753102030815256) (lf 26941055082509) (lf 26941055082509)) (node (lf 1044949476249747592) (lf 9150503897146556252218) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 925797) (lf 7010501415318493364236) (lf 925797) (lf 925797))) (node (node (lf 7822230218758660702340) (lf 98965107228724) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12550824099) (lf 7896044227642150830124) (lf 12550824099) (lf 12550824099)) (node (lf 123709085573321) (lf 9150539933640156676168) (lf 123709085573321) (lf 123709085573321)) (node (lf 141303956300009) (lf 6493992586751244533782) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1302559) (lf 918844284206678088) (lf 1302559) (lf 1302559)) (node (lf 35738356211743) (lf 7527109350565335220276) (lf 35738356211743) (lf 35738356211743)) (node (lf 12765570287405265141786) (lf 981901274516242516) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3195173) (lf 127554087092256) (lf 3195173) (lf 3195173)))) (node (node (node (lf 79791760533807327459983364) (lf 3440993) (lf 130855172161606) (lf 79791760533807327459983364)) (node (lf 56628540203047) (lf 126450683117579) (lf 56628540203047) (lf 56628540203047)) (node (lf 56629748359235) (lf 954863184077553718) (lf 56629748359235) (lf 56629748359235)) (node (lf 108203214782563847118798886) (lf 91268592222216) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 11879456909) (lf 864785690750451723) (lf 11879456909) (lf 11879456909)) (node (lf 4228259887) (lf 8043735262827291246616) (lf 4228259887) (lf 4228259887)) (node (lf 1679437) (lf 1116994970223149114) (lf 1679437) (lf 1679437)) (node (lf 131407076245678) (lf 7010555458514021908492) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 7896026202252887867526) (lf 981884780365135883) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 34638307581975) (lf 900814490185564204) (lf 34638307581975) (lf 34638307581975)) (node (lf 5839151171) (lf 1008916276150272072) (lf 5839151171) (lf 5839151171)) (node (lf 141303889002688) (lf 122055857782806) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 12819095707) (lf 963882479503720524) (lf 12819095707) (lf 12819095707)) (node (lf 105015911309487) (lf 918833287546896436) (lf 105015911309487) (lf 105015911309487)) (node (lf 69825364451415) (lf 981902373222563926) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260721) (lf 114360215797796) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 1138823) (lf 3350935) (lf 7010555475006696325162) (lf 1138823)) (node (lf 10805780625) (lf 981901273039798283) (lf 10805780625) (lf 10805780625)) (node (lf 141300197630113) (lf 98963563511860) (lf 141300197630113) (lf 141300197630113)) (node (lf 53332689952801) (lf 1008926170815397978) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 9887797105876965343236) (lf 3408249) (lf 8781695118660283990078) (lf 9887797105876965343236)) (node (lf 15637815461) (lf 8456634379) (lf 15637815461) (lf 15637815461)) (node (lf 8486466157489704943750) (lf 100063075139638) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076843046387410583718) (lf 8560226073697495678984) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 14161207443) (lf 1116987274648551468) (lf 14161207443) (lf 14161207443)) (node (lf 35737416605713) (lf 83571340247064) (lf 35737416605713) (lf 35737416605713)) (node (lf 5302214727) (lf 954868680830386240) (lf 5302214727) (lf 5302214727)) (node (lf 2023603) (lf 8191246158425383026700) (lf 2023603) (lf 2023603))) (node (node (lf 87971199090824) (lf 981886982677020730) (lf 87971199090824) (lf 87971199090824)) (node (lf 34638576050203) (lf 963864885774172204) (lf 34638576050203) (lf 34638576050203)) (node (lf 117112149942421) (lf 963882477960216652) (lf 117112149942421) (lf 117112149942421)) (node (lf 3195149) (lf 7674701303260138422298) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1409392645) (lf 3457353) (lf 114361021104176) (lf 1409392645)) (node (lf 11476967587) (lf 117656804687958) (lf 11476967587) (lf 11476967587)) (node (lf 13624729795) (lf 7379562420672666271798) (lf 13624729795) (lf 13624729795)) (node (lf 6778806339) (lf 1035951067114553440) (lf 6778806339) (lf 6778806339))) (node (node (lf 81605370723245044590002182) (lf 102263641554955) (lf 127557308317776) (lf 81605370723245044590002182)) (node (lf 12550774955) (lf 7084369463003828371480) (lf 12550774955) (lf 12550774955)) (node (lf 128106595147973) (lf 864793390553235514) (lf 128106595147973) (lf 128106595147973)) (node (lf 16712016103) (lf 84671790792716) (lf 16712016103) (lf 16712016103))) (node (node (lf 14295408787) (lf 963869282075574283) (lf 14295408787) (lf 14295408787)) (node (lf 3691421747) (lf 7379517379178834346028) (lf 3691421747) (lf 3691421747)) (node (lf 1712209) (lf 105561572802624) (lf 1712209) (lf 1712209)) (node (lf 16712130791) (lf 93468420816916) (lf 16712130791) (lf 16712130791))) (node (node (lf 10403094669) (lf 981890280943468608) (lf 10403094669) (lf 10403094669)) (node (lf 12685107373) (lf 1035922479812231212) (lf 12685107373) (lf 12685107373)) (node (lf 999917328870719638) (lf 9150621000632472748108) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3408153) (lf 108862389141536) (lf 3408153) (lf 3408153)))) (node (node (node (lf 7231862348606289805445) (lf 3359063) (lf 127556100358206) (lf 7231862348606289805445)) (node (lf 10773348923200854310916) (lf 119855828156506) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 117111747322053) (lf 9150485880549023481910) (lf 117111747322053) (lf 117111747322053)) (node (lf 57731139018789) (lf 7453115184498247565320) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1140957193) (lf 83571944226840) (lf 1140957193) (lf 1140957193)) (node (lf 97318390292645) (lf 864774699795087384) (lf 97318390292645) (lf 97318390292645)) (node (lf 12175202411205714526218) (lf 954865384040333370) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 827437) (lf 8781388846397831544844) (lf 827437) (lf 827437))) (node (node (lf 84023517438318590189256710) (lf 837769595577647158) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 29140480991253) (lf 837764096207568940) (lf 29140480991253) (lf 29140480991253)) (node (lf 123709085524113) (lf 963880278936961096) (lf 123709085524113) (lf 123709085524113)) (node (lf 16712122600) (lf 6494019608349008805910) (lf 16712122600) (lf 16712122600))) (node (node (lf 6375612447) (lf 981894678989979720) (lf 6375612447) (lf 6375612447)) (node (lf 69823216705591) (lf 864790091213045812) (lf 69823216705591) (lf 69823216705591)) (node (lf 120410684874907) (lf 1008922873220038740) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211559) (lf 7010528450110397169700) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13490004101) (lf 3457381) (lf 122059750096976) (lf 13490004101)) (node (lf 10847144912193109417990) (lf 9329049700) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 98530627489893313900199942) (lf 8265105215404137693238) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108608643271) (lf 104462731952136) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 14026940553) (lf 918828887084204043) (lf 14026940553) (lf 14026940553)) (node (lf 7449468971) (lf 8265105198911463276568) (lf 7449468971) (lf 7449468971)) (node (lf 5436448837) (lf 1116994970223247418) (lf 5436448837) (lf 5436448837)) (node (lf 62129856913489) (lf 8560081960708442816524) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 18143619768341) (lf 1035927978913873974) (lf 18143619768341) (lf 18143619768341)) (node (lf 11437512780695877238806) (lf 8043699245025388494892) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14430150867) (lf 109959619313736) (lf 14430150867) (lf 14430150867)) (node (lf 3219847) (lf 6272613645666841002010) (lf 3219847) (lf 3219847))) (node (node (lf 14966841503) (lf 981896874993221643) (lf 14966841503) (lf 14966841503)) (node (lf 864796144299327646) (lf 954862084565925940) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 105784551419033653416149022) (lf 1008923970986836054) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3424565) (lf 1359910) (lf 3424565) (lf 3424565)))))))
set_option maxRecDepth 524288 in
private def p40671 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4996031818302bd473e3d180be915f473c13d4895915e225438c523d830648f2931c7d3041d496e031925aa4c30e7c1f4525f8f321fd292ec0e700f7018c03d525b807601d28f6c18301ce0bd43de51d588120caa3dec0630f7a21bc3f28279001a00148ea47bd80c61e743de91eca4b317ac10848199116206292bc7b90f911e9600980bf0f4a1df23e6c1e3011a1f32418c89b1061495611f82ec907b207c41e47cd87d2068c40d886f0f99494e91b8410a4a3482c107524f80c6037c04e8077249b1e643d0524b821e0572924c5750bd61742923c5eb1c7949160fb924386161002159c08f056549061e9840aa47f22d4407c8af101d48f603180e703b6083c0ae87b90fa548ee44587eca47308840e752379142209291ac86f0f0d48ce24785c6a46315c48dc478f8f1e216a917c56b0c4548b63958750a45722d4433c8af10cd48a6371869a9143228c45047ab8f5602fa913c86310f622e242ac8af10a948960bf8362a4470d041b1518d881620368c6880ca44346a41b0521f8e6a17c43b6521d86820d8290dc1f708094866401882b11521d4a90bc34707be0e8a458c8b3116246b290ac34107462034459889d0ea1484e29880dca42314f430b52078682481a907c2b5017e1e943f4520d91361f82905c7d30f33226c3cc520980ca02fc8f28162a40f0d848b483a2a40b22cc406520381b21012900c36123ff46a43a851fd8fd21fcc1945123809a448a8fdc34123f346ac3a8479f915a1e7a8e4d1c9065147be0478067047247bc15a91f78fbe478645687e8907708a421447dd80ce47ba3c4c0e305ae0ca23bdc7dd0fca1dec3c48795107647828fac7a7017d47868f08078a3e702fc24087a7113620da8f8c7e510de20ea8f7c23904f547b603a800302b947ae04e83250f3e1fce45687f2a3d302648f3c52b01b9478e8f180be8f73226c3dc51e58f72226c3d351e38f5244840ae47f98f121fe28f0c00709011ed645587b48eff01943bf51c780ea02fc8e38794a3bf222c3e551dd83c205728edc315072d476645587dc906722ac41947a5915a1e92423c41708011f3e3e5888b108d1f1e3e782108f07083c05f91c70f9d1dfe08780bf0f461e943d3877b0efe1e0c3e787c70f7208440d285eb02bd475e08981728f771eec44587e2a3ab057403a91d38f6a22ac3ca51d18fa21ec645687b0a39f1f9405f87890f5506de04a81b6a39b08e413c41b7823606da8e5c325239302fc3f891c791561e8a8e2c0c52387031c20251c1a1c21d3a8dfc095036d439639590e487ff14e431943fd87fe035c1fe51418a961ae48a0480b88be16823c8c791101545a68b4880c8493091c1248726a29b0f1c8a651bd8d7a1d628ddc159033946e62cc91b790b61d4c3c7c78f114d46d68c187938f2622c28d9c16d072d46c60528512a35f112c28951ad8e561db28abd157101946ae1b191a9913e1ff645787fca34f227c3a9478d91421e348d2c82508151e4e3c9889d0ea5468e18d840aa3431ce423d85b0a33f0d241b6519d83fe10048cdc0db0c3146660938362a32f1d0c8cac7730eb9464e38b8362a3231cac3a9518fa23200ca8c6c7931041462e42b8598a31321e43c79187904e10328bec57f22f946162b885d0a3071cdc3b65181878205148bb517f841610328bec1530b4545ee206837d22f32084402c8b3100945de1a5836ca2eb188442a88af10e945ce0a381cea2e315d42e8516f8afe45b60a385a28fff1ffc206878d104945ae458916991661fea8b3c33f06c5459604284d6a2c70d2c8b0c14d06d9457e0ad837c912f225c38c48579146215a8aec10308511f0e3c787c2a2b721ac43d8812a2b3214c432c8b310c9455e459889ca2ab08a431c51538f1a20241be485f9166217a8a8c8a30ffd453e052822703a1453611280a503a1452e39e914982b616ca8a3c311059108261918209082145163b88758a28713b428551418e9e44fe310856b9142228c43b45618ac203242b5513d8e6e0f641bd513b8ade165a89cc241047e0ee2171c23f05c60b222e2c43f0b8944de1e1836a9b6b36d46dfd1370d4e1acc6df51379b821aa46de4db59b7236dc3568db4a26b334c66b86b319a944ce74e84a91d3144c63b88760a25f0ca4896c7dd11561fc2895c3bf077144a606280c90c2d449e1e28764a24b01c424c8745092d448e03580fb0326021a890c88b0f7519fe24c867f0d0e1c9a88fc3bd06960daa88ec1f30c2d446e06780d50065446612082430e4d445e0388533092d44563a08610a22714f406e51118e361c842e0510f8ee61d82886c73f0ebd442e2f78624a21318b4883c52f0ad14416080833aa20704e41328032a2030c3437b45c5813214cc27a45bf8b8a1c742df50ff8c621d9287ec62b0ec943ee2e085bf0e8a185287bc099087243da30ac52d00e212f421b84988c23185406c8610a1eb14b487a50f98a5e185a264c06b01fe132404350f78a0614ac27a50f5898a15a2879c3cd0ec943c61e38764a1df0914164487d915e21f2876c7250e3a0a2c1cb50eb8e4a1c740fa81f7072943a608c8123039d439e2ab855f01b943963a890e38ed6438644e90df916622c286ec72f0ea5436e3988752a1b3160c2c28032a1af1d4c86ac71106c1434e1a383d107414346122830f051d433e2f590cd8aea173a865c5450a9636c2864c47b096d) (q (ReplayFast.packedGroup 6 0x17a42f15355845210929a9c3cf07694d4627685e0a69f21d4310534d8e9205b42e0534b8362178a2e9c5ef0ba54d2604284d8a68f15c48c5d18b10d14d1638b83a6a6870c44200482f88ae20bc427487790ea21dc42a88a10b321c3c3a95341841618a299ed33d06c54cfe0a885a4a67b1c443a9533b8a7e188299cc5990b2e049c22581d50a26080c29f8628a66f16042f05335877e1d92999c72f26631d4c997d23708194cb6113821b01b94cae0a98370a6530f3c2064a91857e1b3a53bca770dae2a42993c2bf07654c961a083a6a6470ccc2115321a49221a498fc8a10ea54c761a383df07514c6e2b885d4a4370c441d7921aa633024c07a80dc906f45341e38836a4f7120493d8078a62f1914366403d807a129c2409315a4f601da989c60d2623161c2f0530f8192191495452d38dfe19a4377409d813a4b4c108530d83ce0ddc0ae530b8b0e180c2f051fd859a08d48fe530981b61592983c1f104614c160e48764a4971934925468b8d161a44393530388861104393530187960daa97fc7db0f0d48ee1bb923b0f7609e220ec41f083a1d9297ec52d09314bee2bf85a0a5f3220c43485ce87d320641f452f786920daa97ac4bf09314bce03681fb01b94bc60fe8172a5df0c3419d52eda2f2102a973c40108060f04973528580da4a12975c0df006e01d2974c0f705ce0cea973c35107714b961e682eea5c70fc406e52e1861607fc93f52df83fe444a932c235056a499412f52dd8dee4b6e32286d2a5b315fc40552d7903e1f9a96ac11302f54b4e3cf87d0a5a34a0c23652cf8a7a4aa2966c2f50cd61c0437751138632444a965c6450d3d4b261a083a0a58f14b424b52c586c21ff4411840a8f0b057c8908784a587031c0628400a583080c0cb52bf886e11a295ec03108d54aee3cd87d5042144be897827a909b210442652b9827a098c01947c790821f1a95bc1ff24dd4ad60af925703494ace369864d04dd19fe21b849e8b7316e433f52b1a23209ba957c53b255b10dc24c52ab8f161fea954c3190ded4a9e0168174a54b10ac24052a383f64a860898172a53f1b5c55651fd85e647f415a529d8632100294dc437097e11b294cc02d023a0db4137529790c61c6294ac79900e94a4e0ec803924a14a4607c850901614a3621b846ca50710f421d8726a50301d48e991dca4df0c64201462f8c5e1d92936c37b100a1fea932c7d90fd5493e43c8620a42b0bd48f8c0e300820b5c4594399873205d28f7c571089e165a8f6c0e305ea010411982d704f21f7c8f5c79f01390e663a4839287230e4438f8398a3ab0b2c27b80b0a39f09fc881d1f109011dfe0f2877e9167022c8f548af80ce22ba456c731242919fe038867e8ef701a43bd48ab8292440a451c2f723a9226e045924e9133076c946489780e24a02449c1db24c922460ed91ec911f1464936488d811649ba445c2fb23dd01e6031807880eb018c03a407780c601da0d1c08d034509e603382788143022c05042b5811e0ad20d2c08d034912060348480813b022c04e44df8122137a23fc06908fd120e034848284fb019c13e427f80ce09fa0b1c06502c5057e032815e82c301940b0415d80ca057226ec09109b9027e045809e89c3024427048839146225a43dc8a31105218645188609013228c40447c191461f023c0c89b0f011f6644d87d88f67226c3d948419156473a3bcc8ab0ef120ae4558840905320ac414481590562052401c82b100521e643d887890d721ec435486390f6218a42dc87b10b522164488884907f224441f487f912221fa3c5c8b30f1522064598880903f207c4474887903e221a438c81f10e1214640f885090df21bc44647db90de1f6a436c88b10d91f5644587d48efb22b43be482f915a20ba3ebc8ad0fad1c6644c87188f17224c38c40138f16004a3c3c78700251e163c280128f031e04009477d8efa004a3bcc77900254946073806324a10fa61cf81e305fa0fa293cc06724f14776087806523b949860ec9260a2c70ef48b15147812e451a171c09705c543d607f90f4a213040c88444f5813213d2058c09301610a3e037828e8593025c16450ef812e43ba24cc071093105ce036817282f301b40bc417b80da05ea043c06b010d05de036817682eb01b40ba449b80e2126a24ec0710939125e0388496a22f10fc88b50d180de4342928d25100e9475e0f7806d031a475a930c08d2505492e32580328fe71d043ac47e98fe61fa291dc1e300ce0ddc925449f80e2127a8e6c6170c32206e2c385e68f9748ec3e547e190de206a213c30100ce078c93091cd0fc2226c40b4421884e1d8c21047bd83ce1ef2947c5f11731212e40f884a8f8b22ac3e252358116038c16b804101391f9600992350fc94a36084817f02b94a2e017846ea51302540fc927ea50f0454019528583de03723d4c48f0b85132602884c884f7019c13d40bf8f5202fa941c10b03454a06082852d01b949fe082852f01b949f619880dca4f720cc3ca527985f64732421c8ad1085479604b830701b920de06e809303a11e9e05f91e502bd1e8e05f87a30f4e22ac44d8795106e01dc003847ea4ef0e24202527580de0c2406e527386ee1ef2938c0af0a2549be01b80a0a4d7145c031843124d549b6031926b89561202426c84d0a9d1eb63d680bea4d31d9c1f55267817e1e8c455879500f1) (ReplayFast.packedGroup 6 0x40648088669203542de86390b70cd642e2863c66d0ce2431aa67c07120e553363b6924fa49e22e2a65c0d301a201bc03683910e860e5ca328351080153261ec9183298f102ca62c82911754eb61e693aca98706c40e754c18ffa0d8aa5cd4b9229552fe1e58764a2eb15bc8ba8596a97b01c4036806b1ed23a0c0c18fbea97701bc0368349072d52e642f8872a96f03540618568a96b04bc9d148398f3620e4255847f000e01daa59c2f5115d1dee3bd827aa96345e420654af8e421c9412754ad86a252ae1df83b4a95308cca53c30304f552962d08156a947012c0798086906320c442254a1a2361262a4fc53b0931527632286d4a9371bcc3228698a4ef0c5493b54998a0e21be21c84f48bb7176c8df484989be1bbc4378848a4d307ac182926882c707840878162a92f1624223c4470e4d525606180c10872016c019418d831a05d2a49c5dd0b8952462729312a56b0784087817f2569523e105948da65e1d52a45c1030c6d52261e681d103aa04548df4dbd9b7a1b7472453af87764eba328c7fb10061e2c45486510e9d2b1e56386a91589521e1dd8764a90b1cb43a754838afe52063a48726a8ff1acc91651278eea449aa3ec58308d551ee3a1875ca8f31d242e0543b8e1e1c44a1d547783e24f42a3ac4ed0a2151ce3a485bca8e3139c287546f8bde173aa36c3cd015e0bb2a35c0a50a1d4a2e00c928aa8d30f6420652db8132025c96d54678e7e51963b9875aa8c723b404980970666099c175541784ce0dca476c8ed282d50b642f85b29243026404b871b0da523b64769461285a2482a30c77321e1517e04c80950bc9508606780c10132024ca10545d8ee61b0c3ad545b845e10a2a2cc5590c715156042819ca8a70264049802b002e514aa22c71910b6165aa15c6e1288923b6a1588eca89b1b8c3b54909810a1b04478c48f09a923b647888ed12121cc41e39455012602543a9889f10aa51342cc48ed91e2024c04a83c703a6049c0a990db11da513e44f87fd24452406a278900a8af04bca285455813202542b685710bce243aa29c5110a1e15642365451a4320d8a43bc8770c45513e36e8916a88f0f1c0498095288d1ea63a287a8a89b049c0e9544b87be439277bc2d1059a3bdaa24c89f0ffa48727f3ced7059e3f9aa23c22903a1511636f8a08a88715c42cc544181320254a19543f8e7a457aa1ec571025e50ee2cc943986c650de401885ca86b024c04b82eca86716042f35431878e50be049809705dd19f633e8726a84f0f24a13542d8db62a6aa15c6db0dbe29faa14c33305d9509e13382eea84b1cc4a125153a2a622daa11d42306f950961be875328471e4445454218ad2143aa0fc5ef0ba126ce04c809510350b5616a89b3004e032c0b980cd012602541fd83c7044207428bdc093012a088c0e849b3812e02547cc902b073e416a4d6c731068e0f448bd498f812602540e848f58dc61b4216ac027019605ec049809505aa475c47a89ad2836257e3b181d091eb0b548eb8093012a23d40e8492f8f1e166247ac027019605cc16a8145125e257c398833f024e05641e38363131e1fec40289b306f90b560498097283a0f3447a8f0905aa40aaa0ec093012a074aa0dc7410eb9506644188b6a7370f149cd541791ea1b6c4d554158e8246524d9c3d91365504e8e9815ca823015c05852f582da15fc2d085c10b8614e497a42dd8ffa0b741b3540f84960934393540d879a4e02a05c619018a159aa04c1050acd4bd621b92f4a80f05241b9540580a6500e07b82e101615006399876aa7ff04049fec1f101b94fee0f980dca7f3419c258907ca7ef14ec24e53f5860e0b7c9f9c23f059100fe786803f1e8d435e2068823104a1ff445090d6a7e3013c04353ef8d6e1acc6c053ed8d5a1ac43548d7a916322c444e53dd80da4f729f5c58726954fa602e92d0a7cf4f4406e809507714f96398874ea7c74cbc86d53e187821d9298ad31508fd4f7e91585d08027212c00953dd80e216fa27dc03709f6027a3f7c81f0fdd4f6e02c8156a7b31a5414753d78ee21d929eac1f12799068e0f0810f03454f4e3cf809ea7a3025c18880dca79f03a403a53cd8616100a9e5c121237d4f263be8796a3d701d48f587968f4f01943d353c783c2068c92b815ea78b017401953c38c8e1d1c39353c1866e0f1405382ec8fd30bcc19287e905654efe293866909014ef6381832aa77707d408d817aa77314e424e53858a664e129dbc34907960db29dac3af228d4ece07b80b0a763454441253af87da0d441d951b587be46d29d6c0af03a94eae1858404a74b4e9421453a98a7a44029d3d0df0ed14e969708638a74715bc2cc48578ade215a9d0c5f1243e4e7e311939d90f222e242bd21f0b32215c45b539b866610a29ccc14506d94e5e133836aa72b1dcc3b253938e5648c29c8c5870bc54e3e2c0880aa71b0c44201538b8b0216829c4c53d0ded4e1e07c8566a70b10fc24c5383820608c2238c0af05e1119e233801d08e14e0607c80b0a6ff17bc311537d8b02168a9bdc4ed26154de61a583b8a6ef17dc2eb53758b0216929b9c3d307494dc605781b103a54dbe3a485c6a6db1d241ca536b8afe16929b4c5f10c454d9e3ba8632a6cb02140cf5363867e0f641be53618afe168a9afc3c306d94d76408915124454d6e3a4816d07294d6615f912aa6af))) (q (ReplayFast.packedGroup 6 0x4fbe35493eea7ff0c2c9ff53c7821e4f1a9bbc57526ed4dc61e09370a527061494948a381da228a44dc0371135545e0fc9516831b07bc0c6527783f649da8b0c3c322c14e661e59398a7b30c5c9ec555b87b2460a44cc0651131223606f888caa770d2ca9d412383f2048aaacc771283543be0a293b6861f0c3c877555780aa09baaaad54f134900163388004aaa706c42f255518362178c39283b8aa9f02340479324aa9b14f4aa5c31301b955262a38620aa8f00c414755458e5e46dca5a55438362548aaa0c351072554fe361910eaa7b51cc8eb553b877a0eca3d1c7a30002002c98a55398e461a7aa9bc0e9000954d63928396aa670d2c1de83b48ef705e496a819e800b00143bd55318a7a07fc30b4cf38d661ab4679552f8ade16d2798cf311d0d54b639c872f0e6a3962a95cb1b15e6115457c5529820a040431a46af8d6a1abc35c8e4aa26712ac85047a18f4244ca7a5cea30f431e847a555278e9216ec1cb4d838d4e1ad43598d82a3d735f49f68d788bb700dc8f541238246176a889c06b01e6444a0b0c7bb02c15496119830104f1548e2c085e2aa431c9c941951f8c9200ca8e0c72b23821da2963c437258d5476202840307760ee2a8dc0ff099a021a8f5c0df23d5546609185df237d545e29a85dd0c2d545632584eb0d994f3e01c93cea92f007421c949706925292a89c23d051d544615f82e8aa1f01442658086a94f19c4a534ffd8ec607527b5c5710b2d1e4e3c987689e9f1e343aa4f358b92184a3edc1db01da1e9a339c71d0e4a0e6a139c67300d609cc23c81811d0d11e60368f6c84e701ac743827301be3d3c25384a101aa030c79a85651e12142483344698fb6097a139c673007201d479a950f04e601b47b6806b1e9e19cc09384a100da066ca5b862d27ba420c2d788d484e71e543da87970ce600e47a78127094201bc036806b00c2065445e84791f8a3db47ff84691132076c084907b0a3e10c4139447980d619cc093806d032a22f43ca87b50f2e3d3c255803900de01847e18f6b1ffa22640ed810902be11d423c82738efa09cc420550f9e9e129c8334469804a005428190f726fa11a2a86c3210821429622990a2a143428425884b3215d428685084b5214949ce0f39272aa17076c9285295a52a1f4a27ed3dd1495027e27e809e9d2301c403787450d3d291e2548e9081430b5c05049f793ee1b64523550990aa166aa83c23304f154163c78754aa071b941ec9400aa031c9438f85c6a9eb03a417a88410f4e1e5400180748ce73d1433994f51e6a1d8c2f484a101aa030c2b481c70c6d53d6339806b1d0e3cd425080d5018601c42b490711e6a17a49ee806d00d63db42d790ff033a53d446a4f3580e23cd483894f9895641f2a6fd0a3096642caa68c4a7095a42aa3d0c4ab095a42fa339c6731e6a1e84a6880d301861d941e683c706754aee01d8e6581ce060c0ed92ba8f433cd4732867329a2537c3d081c70c7153ce11c88ae8f4319cc79a94df208239940e387a0a5774aec03a54e781223c8a3d0cf351cca072c3d086db0dbe29ea3d0c4a101aa030c2b284f71e1203a4036803701421e843cc94f500e9537ea6887648fbb0bec3ee52f58e924bd2a68c07120e212ac841862b20f94866458922c9e931cc473bd1ff22cd29be0e3876494d706c41a883b494d3232c531d219244528865318a6a8ce73d3ca7384a101aa03445108a6f095612b43398a6929e61864a684673894201bc33994b7202529be53784a101aa030c038806b1d4615a48994a6f94423d3ca7380d501a201bc03586a51d4239dc3398a6929e61862339d0b914de19cc338874f113a4e9c5384a219e9e128406a80c300d6537c5108e93094653e2510d4e7217229bc510806b29be1284038844b296e44cc7a454dfa9ce42e45378f4f094e12b45108f499e921d527a7c07120e13d3644f87fd22cd3d2e85684b521653d2644f88550b3939960388f4b1cca12847a494b709563d327a4c4a11cca129c25594df1e9e03540688f4929e24df430d54df9e9e4d8430194df1e9953fe8e98892a9bf009400a862b0c5a3d24234850929be0732a7ec78b113939960358e64a58301ac03692c0a9f71e3c3a754e78c3a539a748c4a51d2153e62b48e9ca9ef1c8438d85c2a4e70c0493954f38e8a535a350c7fd06cd1a76350871b0d39471e01b91c6a9cf539c25080d5018653caa7acf6d03063f12a79c56920f953c6012801508d9539e03894e720e153be3aa94ed8f1e44eaa75c72b0ed153a627686cca9cf12ac79a54b3846652caa72d22f0ea9538e1e991aca9c30f0420044dd88621372a6fc0d100424f848df544f8ffa0d8293dd44f0ea9398e06880c302fa08c473140118d8627aa002c011000a49eaa6ec1272581530e1e094c294c71b5c5314e6380da01ac73149eb93c61b5c4f554db8f2a20cc23f54d98e865192962c12f0b3942de19f92c4807b10ac01e4fad81aa0344038806d0c3242dc30b4f5b879e0e6a739cf5b1ce6060c7d654d780e201b42bf85c2a9ab01ac75054d384163f5285cd0b92105534606a80c30ad242f2863c6c30ebd42e606a80d100e201b430c86170e8242de2c385c29e6b01ac7434e639e623cd4731806d00d605fc7334f3580da3cc40358e6a9e633cd40c181851e613cd679a81811ea5406e0c18fc6a0330f1c1185011a16e) (q (ReplayFast.packedGroup 6 0x52e431056f7820608c4b7ac0d90acd5bce2c4848708915bc6398812724615bbe2c48726a63f17bc395931f10d222dca0f91ad03420f3ca9956edad9a5bae02b81d2a29715d42f5914aa71b0ee49c683b4ac5304bcb1456e9879e55b2b73c44f22755b962c3968aadc722944428676adc314fc2f48620acf70684b3d56df825e510ab69c7452da55b7624784d6adb70a1434f56d98d3e0a4c26a482d8ef220b422b560b891e582ab6bc33f06f95b563a396d3891e1a7ab68c20b08214d3e2f7934f28dd46de39891b71ed544fe89f8752ad9f04bc57556cd839e074c07a80b0a83f15c4a0f56cb86421e32b64c2712d8f0cfc398837aa1f7475c87d56c58a5e139428556c38a6a1862b60c273119d007e04a801f2d4d5afe035819cad7b42fc7eb861f21855aeeb4e83b2ad73073c9dd8198ad6f125c34e56b5820646c23decf6d1ffe3a1c8208f4520b60c041bb818101d21ef2b59c72b0e621cb465456b182ea0e42b57d2490bd64d3a601cc03182a17ac6064c038be217bc60156ad8ace134ab55c3c12d320ed4b54c1f1039d5a9e1da83b7012e5a72b52c095012e0edab51c0c1019608c44c756a18c3e4132b4fcfcd212e187c84c569d86ae0d64019569b8e621cbc6225699839e074c07a8230ad2f144407c8568a3a304d48e88210ad2b1caca2856938bd64d3c86756918be2493ca75564b828e592ab41c56d0e2e5a0ab47c33d06c1531ea63876aad1b17dca75568b8d3e1a6cb44c53b092d5a1eae183d9298d5a16149869cad0746642d2568183421752b3fc6bf0eb5519e35f9466acfb1afc886567b8406073a8acc57122b159e64118410aa4300cc1ab952090c321a4430914aa74f1ccc37285f1274d59de0b985c6aceb051c2d355ed8bde57b2b39c3d9243d59c63a386490e4d38162fb85ef1c0959be1059660acdb02ac2328512acd7150c3105669824e57eab33c351290559962fb8dfeacc71c8c1d95661a45e1d4ab2fc5810b424df4b2ec4392cb7016c235565985760bbab2bc7450e4d59561a883f70765594e02e80590b494d4e8d681a126a559461a887430e4d593e2ba8b8c8f1b1e343a8564da27e48b285bc3d9216d589e18d9626ac07580c3a7564b84420752b24c12f0b31591e2298596ac8b017423651a7867e22548d3561985165862b21c12f287559065a78ba102b62acab1fc7410e4d50e6a1c859cac7b17c43b4563b8e860e4a440c881113958e61019328ac6f0cfc39d878aab1b0f3c8d1486390f2218c42d87352b1958d6b0f82d9081556362b785f12b1958ce1a896318e8e0e5aad3c56f2b4e459ab17d3850b7958b612c9221a442436ab15d3b106cd58a6a1c94b4ac4f080c20856258e8a123c2de560f8e5a583ab11c6e32b85588612c961f867e0d82aa8c3c12aa1111e2228446ac3b14dc06e561b87760d441f683b4ac331d1caa05617824e50eaad4c31b05d150eea1d95a8ac2b11542ce561384a20d82b08c58f036a178ab07c6a90ea1583622a913aac171d1434c5609899e014426b56078e561ccc7255221867e4882a9ed53d0b7d58163fe95feac07227c43390ceac0314ac2b455ffa4460d8c19f8c36abfb1d143515579878a55e2afdd5910ea557e604c90d90b42168c21c813f006557de37e840aabeb1acc35b8be8abe7036420155f18e1e1db2af7c6230ad715ac3a75287813216842d18439250d57b62f88df6abd7119499f55e99022579e395931eabcb0f449f155e384e627c2af0c3d927c5577e11093acabbb0c44aedc1f708014d3e433934eabb3068499255d7805e00740ab55d5a6721d52ae9c02d237d0d9619f8364aba31c5c2ea55cf8ab60372ae6c2030819572e2c48032a4a7494c3a955c9825e48c2ae3c2032759571609393acab871cdc1ec876aab83085c06e55bf824e56f60d081d2ab7706a40e85339913e229c42a8879267156e608181d0a2d345a496455b787a648b48ab92c8ab6b456c98d51a9a44646a4916556f8d5a567cab788b6ab67162c01955b18e421c6c2de55afa2d61daaad6c6b90e9d56ae37286ad21c956a63a9889f0ffa464e42a9192ab4f50dc2cc55a5820615a2ad1d2210ea956861e7876aa68f4d1cac7559f8e661b943b4559d8e8216f2acdc3f90729566615682df0555565e39f8698ab2b40fc7db861f2085564e10e84249b8f17bc2f88dc6ab231a8444f558f8ae251baac6c5970b62128c3104f4b8b161c9a3d0c7a11e954566a3791590b2d38062fb8e00ab1717bc90c5589a76210429fcd3f91d0d46e62b791b8ab0f1dec0ce5585866e0bc2ac1c0d7046156069929169243922c64588752aaff0f4c671557d87a633daabdc85b114e48b2abcc33305e155de0ac85b2aaeb156431955738d7a1a6a8dcc72f237155c623085129e9b3d3486d485d90ba200c8b3556f914248b2ab6c6e5280155ae0f680dcaad319b48e0556787a6481a499c273126555961998420929f251c36b894eaac71b0434e5561810a065aaafc33505e14ae691f876aa327464c2cc51b581e24722424c5f12381148e291884881c31cdc8da409d81c2027294cc26b25713f9e08992989167038c459483981d620e277bcef71fcd54be2c3934ca77b03c49de540b8a5e502a969c52725a548ee180923aa9bf1cbca9751338a7e44ca889c0932225028602080a0948f12b452354d1a9a2537aaaec2230c6d) (ReplayFast.packedGroup 6 0x4f6a710c05b02ad371e7028dc71c413526bf88d48b06b00cc0d696a6b0671624224583186a25cb2c17c095237e03440195799835a0492b77c7492ddd54b6a969798b05b48dc207582b828e088c31b81cd0246168ac14c1f1271960661e581d503a204f4c0c53c386924f0aad7c3d32b5e4872c13c603304a06f431b58258c064e42c11c5810bce07042d25821828e4df2c0fc2cd08156076388876cb0370b349644f4b8e8a3d2ac0cc0950065605e0f895d3a58608c2827c095012e0ee280fd5d305913f7e8159041059e3c2277bcef7203e3ba416b8fdea04346fc0e8481d813220727fcc6172a2e3fa60ff83b49fc73f8c8108efb05a23fa27f1cfe3059a0b5c7774fe39db60b3c7f14f299ff23ca416b904e96770f641e98b3ab02b0f4c1d15813a1c6520240dc81b0bca5e6e2978618adcb1c74b725789835e5e6aa40c58729015adebc496b6b02347342f2580f860e0c34367580d860e0b222b1c0c50ac5602e1e790e4b0133fbc78482d72081601e0fa8174ad435a847dc580583ea046c0b9481f83ee46fa40ec43900651bc6378881f1039600e084815eb003111427a57ff872e0e4cbfec1fb02e91ffe3ff8360aeeb1c943919774aeb70314bad45cb901e22542e583a2873f0bf41cf57fb828a066abfcc3cb0e461c6ca7b939906da16f40fe813d02e55fdeb6185e68f9b06ec0df819e873f0e7c3e657f58a721262448cfd71d4641447bc8891202d5fce0d381cf03de04929b1c73726c55fc668183d1195d5fbe8df81ceafdb0f4c2064399a1de0d241cc57eb869252021ccc39907215fa67ea90990812413abf3c4a51d315f9682d97e3a1061d9c84357e18356178abefcf6d1d0e41047ff88911f89508e395942323215ef63a390e30e4d313ebde8c4e985b0f4c61657dd886e5f42bedc3972fb3047c39357d7a0823fbc166902aafab1d247a557d3827a00cabe8c34d069e00ca871c35321c55e7e03780d32f3d4a4602b9290a9eb07f40ce50e386aa00ca821c72b21c51e4e39587929bfb019ca7a4cc1a0023a248218f6f11223f1a627ccc107be313a6e3c5f11bf932d66e38cb4af9f17ac6e857cd835e179a1d2c3d30eda48fc1d24a718c2218640d58217039d297e5388a5f0bd629328d0c5750bee4682be5d0d9006604fc2d157c98bd24702be3c0af0a1d5f160b68390af8705141b957c18e4a0e4a95cc3d325720e92619c3d307b230cabdfc2230c69374e82d904108123f126e4c3d307412b5e1e88ad6996b37242fb8dd295fb2bf458485f715fd2c3e5878b078bd62c1a3d1c0690f45310e65a83df18855ef61ec83d318795eee0d585e6af73361c2a18dc2af6f202445b57b58e865ebabd9c11702321c9abd8c0c901b208c2bd7c35507255eb60f98618ab83087cae057ab83e21002bd4d21d07a645a24d0c9a10be22662bd3d44924595e9608a81d0af4704742e157a187a655b2bcfc06d01a210041c8579d81460742a44d32d01ba028ca44579b8b1e178abccc72d1c255c9e1ec9726af2f15d42ea52e387de4b8abcac1a9076d5e4e1e680a3066e0bb2bc8c22328ab05b4a2a578b84465e2abc7c53909ad5e3626d850eaf17156431a5761804e5d82bc4c7450d354bc62e192f10b795c3e39295eb03625c3abc3c72b0e5e385abc2c72b0e6232b2bc1d3bb039d5e0635486b3184952be14194ae91f309cc47c577f8362179abbec21b03724e32bbdc0c7018a100ab87c72528825c3c2f3577984a20a92bbbc283072d5dd6224969caee710dc24d577198521ad45f5576f855a4fc4153576d8d5639527adc7351eb545262fb9148aed75acc3a757698eea08a41e083ed08495d9e0ad8f6caecb5ccc1b5576387b2102a8a4c57522915d6622a9758aec3005c0ab941caebf180c9f5403d81ce147c01e52278e6a489c3b4575da98a1daa8dec73f0ee246f29efc7350bee15d49ef8768aeb7032430d575988a6353ababc3c127ad593e2b8964e923f1b7c48f57558aba155406e57538cc23daaba8c203245d5d3e36e8bf28f9b042c3e6574d8dba2e2aba5c3cf28495d2605881d0ae8f1c842c1968aae8b1d14393951f8c8e547a328c7310ca15b6e32496daae8759c40194f5b90be437c2ba85f70b661db40ac8f5aae8306c41da573f8bee4d4ab9ec73502b6556c913d2270b655cee2b89353913e227443390df26a61742458c72b11615ce60ac8390ae6f1b5c6eb55e7a43e579c45b542da85a2272b9ac3c103624fac307938cae67098c1358032ae631d1c145864709121a7ab97c40306320c5434e4883867e1cdc441572d8e9246cab95c5890c8e595ab94c58927855c9e2f7941f2456460ab92c08509a95c8e078870305f24722328c33f0f165114328889d06c2197c3a751a78e62469ab90c45508a635322ffc0bf10da17fab8fc7350aea17dc9ef876cae3b21549d14e2399160f64711571b81560752b8cc33f025e0d8ab8bc1a1039d4e7e9cf876cae2b17bc2f88dfaae2738cc9248e16a51f17bc9475711aab645acb0f4afd8bde17c457e570f89d25a72b86c4531ed55c2e8bf9709a7620d8ab83c45f2ce95c1600d802d02ad184e29a8612ab9f154cae75433836250cab81c5eb0c4521862ba85eb10c24922b80c5c10b8614e430b56ff839e0744b7ec05302ad5bee0648618a1c7438c3a953218e5e4c822b1c0d90ac55be608f8176a973)))) (q (q (ReplayFast.packedGroup 6 0x7743c149c786ea1ca43a988a9105201bc036806b138e10342058203063633024e3c06f00da0f3c1c8498181aa25842d480d10c321ca43a989c7119a1c7c38e8981130e45b445883d312da256c2b783c126964d4c4ba4981938e260451087290ea6229c43c8961113a437c44f885504e6233438e807100d6556c4f9916d146a44ec310844b0a7e1b042694a1d81e210424e6c1090af216ca4c0c74d12c216a43a5497b92f61b5c4c04995879e0f444ca83c1076a06840d892491439271e23c898b938e1b5c4e6496188f21c7c06a80d100e201b45228e6d1f6225844e985bf1162185c1ef973513153ec652280d301a211e44668e6d08061ca43a9889d21be1c7c06a807100da3ec480a89870b7e0f4c30b973512b5405606a80d100e201b4aad83d1135e16fcb9a86169f631d4c4548829113a2014139817d00d622c44c38957067e0df4746945102121034c3f94ff00f539b63948753113a437c4dd89712ab62932522c0d501a21d24c4e86191489233651084790e52035406880c300e201bc03582312cde23341398fb1202a1d244dd86191cd940567d88a212cde11e446688b101860344118806f297a3f3c3a28fc50416272cab48ffe9f9f26ec1ec89709f6311e446680c301a208c406a806d00d616a430c8f6f20363a22736c8b10f260c141058fb11f9e39b492985272ad254da466d66f144211e438e80d501a2233445883d907a62324465874911aa186480a934b11b162763a48a4cb13741843389056b12f0f041da48938a4e08cc449566f88f2288439489d32cde23a280ac7290e361d4c3c9889f0dc6219c867879989b61b3223cc0d50f32034430c847921052916038806f202a42c4ab48a450e8e25c4458806f00da40541bb8f76b1230f3c45854cf901e16aa516ca2d0dae289245fd54f269622fa4fbc111021216624f5c27313ba253640589f691a3234436e88de8b570d041d14479929a28844f587990e521c7423c8a4d04e6282cc4b89a1068216ac50a9451024e04bc50d85a508be27da2d5c3410e5201b40359451024e624223cc4790b5628842f889eb0f322534394871d04e64374505889f0ffa2154c4b89af068248749118895024e533c51a913b0cb22a2ac4bc79914be17a438e934aa99f169422f8a170dba2a2a4a6ca210f3224f406a80d10c32255c2f894cf14421e6449e89570be20354068861913d601bc4a690149efb060c311494d8e5201c40379569129a1d1c49398970b5a3df4352869d31331b8c3c94f7d80da3df43608932aad319c4ab4589791620ddca1690dca417039c1078077a41601daba8c6d7150527c62b7807100de01b403590151eee42c4ba888b51172215443c88630b2e18844f898958896624e29f84d0aea31ca43b6876906ee19c44c28747152546ae0d09216a153129c8544a5f9442297c2f885ef1471285647485f111a927ae3cc8a2104e627ac85c953f141727742f889f293d71e6451080d501a218648418969954217c4525492b92e217c44c347998f3224ac3a095e325b224d650a86dd150524ae3cc874504e624ac4f392d914161b7453a492b8f3224ac49a894784e627aa49ac74925b24d840938935067e251c50291ab2c1d251e36e86d914f524d64b486dd12f524ae49992d9126a1b744a347998e921d0406a80d127ba17a430b8799124e25544ab871f11620f3c1ef989512551e6651098932ea21e62c4ac3bb2e811e669ee85e90b52101c394806d00d659841398e870f323db2ba8ca2131264f742f4872900da01ac010801502fa055c3a997511e61624e3a08a31311e624c473812f1e89624e036806b312308840cb588f80da01ac010801502ae6236110819c8f33039c0ed820f0fa61e643dc80770006057ac45c5e927b962263a494bab10f17a490c500180e201bc7fd85af20016216037806d31071c8c38d8396b1030d043c5587f81d2039c207587d8d821a7a9e4d3c900f124be497874e801f16bc00757c3868e0f441bd5327877e4c9ab98ca91057e598aa92c3c9233d1f9611987e52a49564e3b99592a77b0be49de483982fe20e2b3cc0af0a2156261e597c2aa231b04b98511383fe444a071c3bf2a21028607180a0aabb1dc4aae5177877a45da0c6c1130319525e3a193158ee21d728f1c445292d440e03291e28eff02343bf48938ce2440ca53483983b6600a007c183107212ac8908893001e000c98a42ddab12488a16dc2db05ba59e219bd7d127310cbe19b832f01b961ee1e693d6b0f30134043539787924e5ac3bc47b20e161d61e48764b0e7040c90958718e0e1042997d32f0ea15c26b8497ecb0df0214c36c16d033561ae7a28e8703023db2c34c5ef230556160519584b0cf1b3c18786a2b0cb41047f78f09242a3ffac31c3d3298d618604980990a215f9e04a80990bcd5346a688e932fce3a8ac2fc16f0b865fd42e0585d82de0e5ac2dd0c3216212b475058598b5e41c2bead0e32fa9615e0b28396b0ab05b49a6872526d9614e38f9700803f0f0404a809701960334973801ead171d1c145968ab0a303cc058584f8e461c6c1ca584d8506093ac25c6930e4d61262f48636957b0f4c55e584783fe1002c22c5e10bce4c4c0fc80dcb0871d1c34f58418b0216148df583fa68607c40fb81d0b07b50740a396a2b07715bc9135839818e560ac1bc1ed237d5fc60ea81d1022a) (q (ReplayFast.packedGroup 6 0xc4cc3957c1860209fa6a1c4e9089132f638e97c09897350c65e83df189500162938004b18f077407787acb18b14b424e518da1a60f448c658c385160a9ac60d4c528d1522ea458632aaff349cabf8e16a5974b2c37b47f78faa1fda7b1ce8703063db273ece7d03063d8ac5fc10f02bd62f637a82c30d9d62ee1e381d0b173503c1645295a52a0852732c0371cc962dea079146b16b14ac2b252c7820a159225ec4bd258d62ce218851f090162c636d86d716ed62be06280d90ac962b608f817ab1470064c5158ab868e0e8ac54cb3524462d7ac53c1fd02f16296047808d1d75628e017846ab14300c4017835b2505627e04782f3059a472ac4ec5030ac962563a190c6b1171b0ca51580781f607bc1185775aeea0ecac01c7710c7143e60fe90f8ad335a640f781ceaf47046cc035779809a055ab9ac0fb046159be0bc8177018a0064043557b8a6610fc24f55698a521474310553780ca019c1bf54ffa9460a92a76c7b90f0215dcc0154d589da179a373c6e70be61da2a69c11302ed533e0fd8178a98304bca6054bd8776178c2f3853508724b8cb534fd582da06725c1cb831faa2e22a1bc65d244150662b79387a34e194c91052c19f9e438cb9652678b165e8c39352498a2e153a5c2c05d04dd1fce3b887f297072e1c352910d170a1a9c5c151e78dae2e0a8cac7410ebd454ebe8803302720db2867c3bd06e1406e09385a2a02b0214b6e4fd597061acc5c34fcf8c8e125434f4fb18ade55ec2cc4f7d82a64eda7bbd4190ed939b6392871f0b81398e0a9937c99831b94356944a953b33b41ef8c92952b43642d0421d843a2a4e1fa842094e30f0c97b4a698666038a52fc4f30bc129162c585c2947f43441534a398442108251ac0f10a36472a50bc05d1039282e3b1814722de29c24f8c505270d27aea76919093a719c44e8c66b20e9272e39b91532305271e0f680950206479a423c1f1108d26fe0319266937744c42b4447f8a3e10c423f49b5821607640d2424d859209343664415883610543b249a1a99e208a4cac45f282126067ff837720b525d69119437274525a6074807892c31cbc53148c391861b6c471495788be23424a6c6451521233639a9153243d15261a8839681ab0354068861914421524036806b033661ac50a90828a93049c2a48957119a09cc4f9814711d2253455090b914be2a742c0880b0db2285a4a6ca4d01aa034430c8a2100da1cbc53190dd135e229caa1887914be53547be8f76919b15245268127144201b40358021002a28d40ab93a310aa21d40ce8203119a188a45fc1b10e4a0ed22a4c0d501a2186451085490f0717c48414549804200542a481571442049c06a80d10c3211e449e8a1b117e1e0ca1d8969232a034c068806f00da01ac0ce81b90bc61c941cb84031f9e416a45fca5f0f0742e4a1d8a4a8a93152452f80d501a21864841454981aa034430c85810bc615243c194d5117e01b47bb916d0372406c46348bf8b0222fc85c95e3126b202c49a48bfa9aa1cd42c085e322da01b47bb8127269606e47ea818314d11e0e2c089ea8a9328842f8858104e6253450544fda98a5fb223cc8bf08f2152427e8782909b1474106884c8f0703542d480d10c3242e45508a210f061c7406189f1146245b4473823129a522fe23c85490f0613f485c80d501a60344038806f14961d243a2898515262a8420183d92122402433886f7213913f623c85490f06288406980d10bd222fc27e87430e82100c4958a4d07b2416a45fc549144216a445f8968919b01c403690710b5e3db245fca210be216a4038806f0e7e2a541398a0b0d864214838866d1ffd1e0e51089d121721d0445f454988f21e0c2a485e914424f7445fc9bb0be2274a3c1c5490bd22884394871d0f061d4c44f87fd10aa22fc466988b12c217ac4d0961f13d6286c7b58661147d258645f854914421e0c13989611302622c46687290ea622a441488a710f2227c43388550e3e1c74036806b147225d44ef833f28a2049c0cb8a2100e201ac101840d22da265489d98950c51260646c85ef11d125863948a210f061d4c454882908f201bc035820b08220c6c73181272ef257ea466c74914bd22fe39487830ea6227c40785490bd211e438e807100da178c0d08981117e23342df8960919b0f442d548bf88f215243c1871d0bd2178c0d088bf1442082c4c0837501a603444da934b07f6232c1e888cc936b15243c1872908f21c742f485e3034222fc4c0833f28a2049c9604981944217a43948753113e203c4c085f1130e1c749a5979e93031c744d08749130216ac4b049a180e201b42df8970917f152445f878293031c743a4989d07a625869a58998917f1ca45108753115220a420888a710f218a4384872914421d4c45388790c521c742f485e303421c742f4934b0e521d4c4548829081a104417b81eb0a3603c4030889f101e22fc05f88190ffa2584af083d1135d258638e85e9269625844c383d312b5258638e85e926960bdc0f5874912c20fac90e91fd264925861e989a08f0715243c18956919b01c40368f65118316bc82b47838bd22884038806d0be216fc49e4549919a05f451084790e521c6c06a80d100c21d4c44f88a710ce21e44b085a913021d1c30c89c71182272c4e988b10f261b8c18286eb0d9a136c86789bf09da26d431086230a92) (ReplayFast.packedGroup 6 0x17ac70b59bd8db21b5c6d359bbb20a385a6fccdf90be23872cdcce1f2e2a38cacdbc6d71c1966d618786ce961b2c2c36b8b0cb3671b646da461383f2184acd8c71d0e4a0e529aac775078e4d5274cd98109623a62cd7c6450d8966b63b994d92c760a6421159ab8c965bba92bc2fb24ad66a60829106b34f3d8c7e256c386a25b0acd2c45f0b4d5cfe2ba973ea6570f2c99559a389e61b32b61c3c12d85405e80b83771ef1668607691c88f97632c90b82b50f960692ccfc6dd1b3566761ef834702b6508accdc6d7192531a636e8c68b3331d1438e94d526a206acccc5783af060652b61d34b2d865dfacccd8e10c31665e71e86d71c895b0e7f496c2b32b1b7c5da599383fe1862cc8c2bf0da5663ea3a845d2cb300cc32682c727fb13b436953ef84ca59629dfc45d0b49408e06196b50206285c2874feb815611942884fe58e461c6c1c94ad786324ff2567c06b2f952af607693be85a32af456b83d907be2b3a167c2cf20460b447f542cf85ae0b3c7f251eb8786467a6c1d1eb27de360c6c2598d80ae2072c25c6f70a6e1b4aa08c09307825042007c0e7001d50460559834a4b7139c98b51d38a0e5042867c34b219d05760ae91d324b50ca616583288fdf12ac3f753bf85f247d2952c51909464a92256c4ad277d484e082921284f30ddc13c468f8d1e1a5c393468d8d1a612a001c18303b6000c9285213861a484acc5c6450d921a6a34ac695331314ec24f598783f605eacc2c517085a137abecc297084153ce08e97d89083077417b8840a78b4a0c9e252d783fa05d2006c00d04f11fbe07580788ddf0bfc15a87ef0ddd495e04794f2a3ab0b34445427ba5ae09ea340d35d0b551546078851d0e0615448ea832882c7058c92b81a28cfb1a0433e5983879a028c0ea5981b3023a4c25590a6b303128c2538e9c9f6b187c7da574d8dba2fea895d12b155a1b84578557d8dbe5d32895c6df0dba2a927abd57d1a7933f668f83d319b530e656f8c390dbe3522625cc4b19fa0f446544d49994634fc1e88cf898731b7c5a8cb5118920f7c65d4b5187b20f4c61b4b3b98960f641e98c3895bf2b7c59e8b5107be2dca56fcb3b169e0f445b14ad7957a2b5c56f4acdaa260aba55ecabd1599313e6278d489973436c6514c47988e0f7c65c4eab877e44aa753cea705a20b347554ea79d4e0b3c7ab54798dba2e22563cac715954db6871936ca4b305c4a3c524981da47f2427c1ef02e90bf604782fc8a9f153c427884309bd448627c924882bf078489091df0faa057c92c81a4a47708cc91d512ba25607dc1d94abd957a2afa5e7cbcf168e0964649597f8e4e0eac369597d84a2038a8c5c5712316173a61ac3d307b230d2c08c61730220372cbdc0ff30f130b61ec8c2cb2f331ec66f83d11a4534a66738c8907a234a26a8cd510dba35fa1b7d73306dd3a5625584a31d2965de25790acb2eb006c018846cb2e715fcb2b5971a73a442acb6c15332d9657606680c132b965be14582acb2db0f2ca0e596b828a5072cb4c5470c51455e86d915721a5509e0498097284d659e049809531756596049809725c9658e06680cb080a50a2c60d8c12ab5658604c80930a1d604606780cb01320254c0851038ec65a8a17ec2fd22053ce616882cf1e71657e1dd904ea8c74de4a31595d85560ab4133833aa93b026404b949c8d331c7c391869895372a6c36b8a86b2b73eec0c18f64b2b34b74368570986825c22850c6a5095a4282cabc7430ebd65561a8904eb2a70f344c75951812e02541a8912ab29f0334060833ab29b033406588ed07f554e638f9538b2974b6c06680cf0dee026404b86d0b2930264ca3c0970da550a60498097328a23b41e29428b28b025c04a9940b2870a2c34f8723072565061dd83b6b27f08cc18088aea6f3025c04a83bd26f164f6018802f06b564ee1339588b2730efc170830b077207dc06e59378442051c9d6570f83625c3cc5d8415076964d627286050bc164ce1e4826705d15d761e9975d2fd964c61e989a12fd964be273850aa49b14dc954488da49a2232c96c0fb27e164ae2f49350b253139c36659278d461b12c92d781183a1ab460f544f90fa513c38a8662847708cc11d8360b24708cc13e51ff8e6247fcb0f59218362586ac8fcb1f0dae2ca2c8ecb1d0dae2c9ac5ac50501f262d2c8dc2290c6d646615f93aeb22f1b5c55b5915810a63d2c89c6df1b9564466aa86d71aa5643ec868dad0db238e2c86c6dd0dae36bac85c63d2c6d6426a8b81d2b20f040417859058dae1b646ce590383f218dac80c731265d63fe6be86d71b0963f66a986b31aa963ee3568b1a95732ae412c8b1cb1f337946f786a71bd563de36b8e4ab1eb08840cf4a9d953a38f2c79c6ad0d663782605cde30d5237a2582cc0b025e2c12591cb23025e309ac78c0f703a92c3e57e8b0f162d63be3a3839ab1db191436755a987a2434c20582b12b5163ae26d9316b1d35ecc01958e7857644aa95ec01b25796396074925ab1c72c4436b8b14afab5f54019555389da554ac70c53d0a6a4c5a7f4c1f91fd1637e2c39800b1bb00dc4df58db86860d8ac6cc0310052008c00d83c12d75635e2bf98d58e92634e0b685c2a3a317bca7548318212076c8e84457885a137c4188456b0a3012cc2858d18afe4d32c67d361319b016c2d058cb87be0d1c1d058c9812e))) (q (ReplayFast.packedGroup 6 0xd54bed483d8a3a5c8a3f7c58d2dc91f9e3b198268d771cd48a4461380323f9a00fc017003d1546395952c89070d4cb3844819ab235bc2f88d64886b1b34369853b2a950ca656682ac85671774309425d80b2463a072c1e1317d010600e802f02e605dc0628487010d00363dc920d001a4c32003c233294e47643ca920d0fea1f9c443883d0fbe1f5c8f086710606149c1288271254a419c0208f0900ae154425084810906001c218843508661fbc83d8e870a0e132c1949851210a500c16586ff0d7640ac12e82b30e5e43741a094fc808362d411994a723b21e5490686710606149c02080e50fde22bc7438889210a028415190408aa308cca5387e7107a19c495290670aa2627483d4329a0820a940788703065261422a8c233294e1f9c41e8671254a419c02b98b5241a1fd442887df0606149c034843124d6223c743904101e6528c07893bd0aa252a445782071f8962d611994a70fce20f4338808b0122002c784907b11261284c5a907d254a419cc4ec0570872141c23554a9a24606447a28f6d008a04243be488f8ce252a43f3883d1126223c2548e8705464212969c52b3139222605d888925a510661d780c5018e207c80f81153305104e20984190ec9473e18191ceaa6b1c74a9a4e99b3023a648515a3b8ee218ca8d9c71b0e4646cad1cc151027e547ad05c773341568debf69237232168d631085cf0a7e136c28550158d82405299cc56f267168ce2f894ccb463179c0e1850eac9b0f44d15526390120dea416c6fb2c99190e31e8643105948be91790dc8f6715bc39787532cc2227c44e88a710aa217c43c93a3227616cc4e68621008e076c0bf813301de1ecc9315a2f89b219fc26b55778ada55dccd85a2d8416188a146c28d049d68ae1a3943eb45353143b65a27a92e05eac56d8ad25aa168a9d2c775078e4e949aa5a2588b61682a16d42d0e9d688e2b894430ba25c5e0939716b4431b948725a1f85160e4287dd7f105e142b687d85a09d333a648565a1d8d7a4432a45d48b0aca18cacadda0d21a20ecac22c46708da015c28751c7b2b639fa031c08b00c6037c8e347898a6215a2050c7df241a1e7c3fa80a10db21e228e7c5270ce2473abf0d84509e20374307c60f2fc1686e08e835ab4331b4c366920f86261bda753c08f241d026e04d8ea71d5143ee31990fb0c6d685e0808230b42b170c08992f0b4270b1c1275a11b1622de273acfaf1eba060c73a5a0f854a683618a828eb4170f0c1b5871f0eb94f462f49522a2f345e41bd422b84564f42d04c3471129681e32b8894a89b18ec386944d0d9d68169fe872129a9680e0328063031568064e588b511761ff4407882924465fb495a9814b3ff51248c858d3825e2e42c09cfe50d355f761e9921eaa6307540e683c1308153866e99864a61f0a2c349868d04920d6a2dbc31903fe53842db930f080a06c4cfb9530ae431ad43598d88a9275c846aa84511b254c3e2db83c70a7a4c3ccc994818eea1d929e8c33908514c3e18c81ff29c216dc1e381d5022a0fb440f949327a202543a497dd259e4c3ca4083831f9e604c026805905555f763a4831903fe53842db83ed02464b3c341867d070a170aa49d493259d549e2b7872f125d524e18c81ff29c216dca9397dd0d4a0f3c37186c129255f76a3392ceaa4f4b3c038806f03fe0c6429e95270c3606c420287472595549e038806f0e8a4b2a2dbc31903fe1004a7081b10a7a186c2db92b70e9201b41a8806f072d524e13995e321ca27ca2dbc5b7259d4f0e0c18e608b6f0c640ff94e1080206c4a9892b70a7a186c1e081d5075e06b41a880950c8a520c36993c32eaa144c02d881d051a1d241a883190a7a0e5ca9392cb0b6e19f29e1c7493002524c27a93c331a6575aa70c1d1317653829e8c1ff063214f496f93d1012a62ec973550b8306542a900c5410be659327afc6a90e5a48027aac0712fb939c602d95d708d9026e04d8ea71eaa0b5c7af4037806e01040218e70b3fb4c0c24b59fb829e04f4a8f59f980b64b42cfbc775290d67d62e299f109a167ce1e883df1a1967c629584f4a9b71fbc28c94dab3df074402981ceb3db016402a81d2b3d70a0cb9655cb8232572abecd7d9072167a614383f32f89182630486350a5a16facf3c16d0e920a2c62290ed072e5f142e1872307ea1254b8097bd045e5db603e819c86df05342d187250b0616141b7574386924f0cba151b3a606126a622c745051646ccbe2816d30621c9439185c10b864b0c29c81ff092a0374bde830b00fa67241524c158d461a7c5eac6e30d4a470255dcc331889218655d8bd5183630344308c14a9331b4c17785372931360e6e38e468d5f360c357976d0d6e1ac4724576d8d5e5db472759e58c0e5f82cf1c0850d820ababb6c6af2ed9678601882c906265452cefc64d27f9677615f83bf05dd3bfe0a78efeb3b715fc2c1968aa2d7587c8b595c2ab3705a41a8959ab3b30f24be88370b3af11942d259d587860dcace9c3c314e201648cf59d186924d6ace7c3cd039d673624795638516558ace5ce2b0dae38cace4c059009e066ab0ec3492e594fee1e4826725ed3bfe13690ce845b08b431a4b89978a2ecc2a38b889de7026403783172c393b7604c853527f50b3e1678eff1dba0b3477959c78ab2144ace2c30523e1670e6d486dd1c4d67062f78e02b37f) (q (ReplayFast.packedGroup 6 0x344061823107961e3c0c3862f1495061e00894cb0f1e28c44d781270406262c037806d030e056c4c28391079e461c42d93a2830f080c0c3971d0f7d1e3eb5f878f06ea03444d781b90406262c06984032a6626b40ad8a4d346e2662b5fc0d1018605f411883cb0c5d1e3e06880c302fa08c41e5878f0c5f18bc9ee478f935e049c10194cb131601bc036878f072252ec1e7872926611e3e857897112da1e3c3a949af80da01acc3549ad80da26b47b283d9135d532e036806b02a661aa3c7c78f2745279e4f394caabfb01b4b5f49e78022578c4f3898aa91b054c1e585a50e4a0db24f3c20304e6279cafe896493cf01bc0368391310a0f3c139807100de1034a4688250d4a2284c2187530e5a279aafec2732bc227caa7dc14722c5532e036806b033a669cb6050b980da01ac0ca8f312d8139d682d806f06ee3ffa495c6a529f5004649594cb04e60042495c9470d86262c06980d1018601bc036806b080644c48ca8a21217224acafe8a150462082c73a91c706ee3d4aafed5fd2dc701b403597faabfb44c48ca80d4a16b18f4b714f7ba9d21c849a84643824e169a320c6410c853dce3c986fb227d3a4685a85af1ef523064608f7297ab01c40378e9117aa57f2bcec2252f39649e3929a892dd70b1c1dc556b80b65baa541c2bf26b20edc391835103fe49bc54843b18e4e0ec4c5c491f923e2a0a857c72f0e6225c2854cbb90dc236da74fd1470d9d3a5674a8e9f215242ba8b0c14d22c2458e035806d033545860a699d522c21c942d29163069e55ac50b94170e461c7c3928e9aa2670a54c934e9b8d9a1b4c18998b89d2b44cc74a8e9aaad70d348b05081af66167c12e5053805e00849db929925ed003e84490750a4a41d47e490811ee2003c7454c0f8dfe1c2c8294c05812a55aa601cc03180a303ad4dc7630c6d65de71485ef1c7512962529976b53342ac85984a3217d6a5e85890bd0952430a762c08b01223b12d4ace3b1c16379442b8e52b527032c9bc840085fb042417e5a91877e0ecad47c7490b8653dc39291f29c6b1cbc71a57d5a1b2169265fc3df197d47ceb7797d49183230484c452780d2149c8f95a8d8e4e6a262c79a88ab671ea42c495b2b517088cce75a898b1a00ca7edd0870e06410217ec1e705f93f46080841706753ece7ed8fd10ce23ecad43c63903e618cad42d80734316a0ecc8853715216a0618d997cb4fb69f46845a7f99ea34eca718e50b4fb36146c38be92b6e3312d3dce391c1217c47285a7984720bec15a5a778c9a0af43675a75877e0afc17654178792505a0c0c18100c509e62c7812482c3079c1bb816104f1553604b954c98ff316464a847b18fd306e06280d90ad1301660d85f718095996b328e3c9ac717bc2f58d62adc3450cb709350a89351243a7581587760eca870d0db21c2570a888d815222163a6035804d31d169ce09b81ccb4e301442375a6f87126832d36c5870b8169ae35790038d8a42124e9d08b13a6400ad34d177233e0ff2d33cbbb0dae2f12d32c64b09e61b52d31c4f134b13ce679c8ea4b4c34304380904c9cb3396472d86a71ca5697e5e08bc50d4e2eead2ec0cf09e217942f392df0e421b52d2dc7210d99696630285e4b4af4e143a285c0b4ab00e4073818500e9694e0828568800f421c7f7907d20e2001c7ff4eeb811e022c7755a518e4a160c2c297332655693e38f87230d3551e6a3c8db90dc22eeaa3cc6df28f1693636f86dd1705692e29b886eb09b0af4326984cb49302041525a47b3fa1a8a4d0c1a113416916326824eb4871ccc2f7876ca2f345e4206515ba2b6174ad20c6d71a3d68fe36b99c2b47b1b5c68458278dae609ad00c6d719b960d6c1a8cf4999330b466459b1a1c600cc3269482b30b0f4c91b55058d6e5414b234d498bde3522cc0da371be126864d0840ca56b0f441a390db27c6509444f88a902fe077c0848839101e20a43dc90d33156102c3e9808f05e64ad407687db0bda0842c8dc53709e957c6af885d0a4b3182c92c58cf81260baa1ffc7630a5a0ffac5fc40130a948de2069237245962f636c86d71b7562d615898ecb14b05bc092584999aa1b7467a58358dae1b6466957718e925dc2c13c6dd1a31607668b86d91a756056bfa94f6b00f1bd498b57db8b8a60042e157718b8666c418a9534a3b7033487191daae47017494d536d84c209a401951db8e92476c9b656e5819a1002b38c20330914cf62068823104a1ff4450933cac7b0f4cc0e98149eb33dc47ac865f1ecd57a61e898aaab0b57d4bb855758dae2fdaab3d5e90f75552e67e8de6aa5b0f441a39a012ab553f657886d715e5535e3658726a95311e4a6b54a78e3e170a9dec2512acd4d5e30a94f69a930f4c4584b5196a23522991c1a126ad1eee1e985aa81cb62ac1d080e50f761f722d8c5750bee16c2986c3df243d4a961ef91829c6b1cc43958c888297371c71a413b8276052c019526b841668da13cc30104f1478e39a963c9d2b12a474a51e1878a4c8a8c7c3c72b091fbe39087ee89bb147c26e514989f266127fcc1050f11157e3ba991a845b157c1164fe7820a4bba7e7c649317935be0c89806908f0c2c4234d658e8a3f3a4f8c52b13e1007e015801e8aa31d342a84d598ee255d2566c08b314922be2bf98ce836f07d40db488f8e92478a444c5351ff1221e1e0983490a3) (ReplayFast.packedGroup 6 0x94008807100de01ac51084d109ae112c35282a504a2008c030845f22c201b4035874f114e21e406a8a7b11be28147b1996881ab103c29240618d82008435280d500c201b4035874f113e21f442a85970b3a1c4c093866330d6237a011c7292976008a06ac6a500da01ac0cd8127145a167442c885b10fe229c3a794850e1a198c53a40d180de01ac15640238e621cb4360897e802b253c0698025002a0044037806d00d625ec1c882ad054a0f3c1f686a50d8209440118a7b1516688453a40238dae269c54783411ebd005606980250e62034444f87fd002a008c00891270421008e06a96210dba23f200ac06b00e2135c360806f002a008c23c826f054911e6038806f2f8e51b4364862504e741c47ff8671210d03562078a7a81a301c403587510d4a135a012c0250022030e3ba915480ef09449104025919e01c4037806d00d618bc06a80770afe09cc23c85c7054a42e406880c3004a005401190190b4a2e1423580af32125f1a139c02104e6226a06ac62f119e004406a83c31197232c1b6462fabc62364139812700de01ac15682a50d4a0944317896521b6227c3fe83651266008444d48d9919e054c06a48cfabc6233c09388d904e601bc03589db13ba0ab4397892b2745238641d801091b3578c467812700de01ac47088d913b60ab4c4486a529e2278c4b287310e9e1b7444f89d710aa450ca2189de91b301c403588d891c71c94a5348e1b11e0042467c06d00d6066c467462f80de01b41c8862f079e621c4f948cf80e201b4035986b119e2366a788e9890771dd41e3883a917b04bc531407780ee4d821b8c8bd06e123560a988cb2655234e39b83df273d23462f79660842b17bcd114213842a02d41094021802201bc03583330041232e39285a291930684af448c7878229aa45ec7250b49226e4f186df11f121de19f96288f7f427c806866d21291e8e1e8981f21a5189e0e7940d0399189654786d714e91666a98916c881f1b5c20745258dba283a207c6d914090b6e1e68470842311e4038806d01aa3eb42df40d3aea22a5a03bc14d2951018648286df1449008613382a48023279c038806b004201dc008806109a215644684061804201dc4f3806112ae234a008c02100c201dc469801126c2054ca54401181a201dc06182311442008403088d30022239c4c588d501aa43741ae889f05b6203c46481530796073c8bb81a12bd2232a03bc0770f7e288403094fb01a6286c86e88a91052229c43c898b004201c4037806d00d606748388f6d1d0e3ffc10185af0c4e03ac939840c81a71efca7d8a2100ee01844f3807100de01b403585bf2bfa458c2f48203024e051449c84790b8654d44b68731067e459c8fc88010d4a21e426b853f0c4901de030801129f628c2030c01100c201dc4aa80212dc6239a030c021131601bc03680d3042201841e7839111920f644744061881e235486e88a91052227486f9333117a01bc03680610a4a23a48d6904311c617f42fd987f0f8e0c0c49a45258bd222c4474440f80e201b49ee94f70bd223a45ea921911362382108c0d30f7e2882069c0770042034c10882032bfa0b6e036806f07220f3cc429535118e5fac46a95e711d1084630e80d1018608441188fc4842301b403780d307220f3c03b898b081e43bc999893c81a7262c03b82db01a60844207893d215e25c43a988a9105205148bb899907a21032207c07100da16fc8b185e9024e21da108c0d305b618744c5802101a2030c038806f00da01ac45e823111923d4c7df8faf1cd61cc486d83772cc222a429281e9105237f420740d385b6262c03b80210406083410395fd118e232439890db113e227442a90df100a034c093917711964ad410840d3804223244f384a11316034c068807100d6166438b88e90806556cae185f307b244f473f83030f46415a16dc0770042034c068806d00d643742b7889f10aa166409382db0406065446388c922ee3db41fd8e7485b7437444f88552276112c453887913ce01c403598930c5101de01089e70022262c036806b05b6049c03b819b06ba11e447380d511b217a4108872b11d108463a9889d21be084447448d980e201b431785c7119215b42c38731067e436c46c889f236e225432a88de80ef04c40938076926b40047ae492781ce03a492948e380e201b40358e670b5e3a0a108c06f00da22c4aad83cf042101de30e84a100e201bc036916311ce01dc46a93dd29ee17a44748bd511c2226c90c83cf07b2084244dc6ad11c508461c888c880ef01b4035872f21ba3db474388a91052226c0ed80e700ee084244dc06f00da01ac929840d06360f3c3de42dba8760b6a3dfc06d00d6061a16dc98b0022279c01084a100da01ac473819d0336080c0e28e871e120b6c44d418784460672010c06d00d6008400a817d030e249c2c987be924f279c008892714622a8449a8981130924d6037806d2a6a24d24c0c98b01a603441ba83d90806416a493c18700da01ac4d699a701a60344037806d124e0dd4201895b93023db2493c0d100da01acc3581b9038e049c101898b030e26bc49389870e565c244ad938d067a51424d7c06d040601bc1c898852f3e0f3cb3396330aa24cc44c549ad82fa01b40358021002a1efe0ab986a830f01b40358187334d1e3e1a597408c5f01c4037806d2a6a4dba0c3c17d0022))))) (q (q (q (ReplayFast.packedGroup 6 0xf7c4c5864f8c9e35ea4c5cc5b17ce0f7c8d488ad130e049c09781a1078e48e4573464f8df2410a1d4d8ff123e0ea4ae5893513161aba1d4c91f0c9e0ea436b8d8718ba48b436e889f1a9a203c90b98cb03420ac4d0243a9879635fc6bd86db075135a6c9d941704ce0ccc0a782af231e021a1d4d22d113e203c4f28d7b18b62ddc1a383df1982439490c8d790dc617a4c769a772f120ac438683a90152053cade4655abc635fa327c6550d5e24f4ae589350c9e262e352873707be0d1c3a99043113a1b8c402837b04e2693c9cb894e8cab63fc2e5d4bd0e621d3cae789050b960f7caf145cb93160d1c398874f113e203c1d082b12bc6512c07086e30b9635ac66098ed1ad1172e3a7889f10aa3dac32a85caabc71b5c6c355cf913e219c42a8d531ace15c4a218f6b11fa049c225896d129d49ce114944724e6157aae0c1452b8135b615886d4926b24d462d464f9aae35f462f8d6d068e1cdc2b8864eab9735fcb908d86ab83088c0e781b7033142763a8922d0e62318261fcc6118be48dc61f50098de61bd406e4ff588da10e42874cb187fa416a616cc2d187e30b4cf98cb0804b427484790091fea00948484cc98de6526c2999316985b33241e88c2d18c11a8e3519316ab67628c995554d8ada406aa90c3cf291d547e2ba990aa9f715fc8db54f793be168aa79c72f0e0e494a1b8c3c90b4a0dc42c2858304da09940195309818e4c22a78c32d066a0372a65c0c7062e021c15454bd98b652ee36b8c5ca96f07bc0bc54b183520cbaa54d37d0b46161403854a78a4a1b52038c07103a54ffe9be85a30b4e16142c1846b27fe015c0385493acbe50caa44c4ed286552160a99176a8ef587c8b382511f73049c9ee4e7d9cfa3ee2a08c3d1041652c4d15540da66645b29ffd56b08d54f9eb2f9336a7bb4eb4b1382daa78b067c0cd821702f524e61e68938930f330c6be8d7b1a0a316c4c38be6a73f0aac9cf82a6a74b0aac1538051273f03f4043536faf465a629b6c2a12f05331ec029698927b24f4663529982a64a642d153338e42676a998c7210e4a691a996c1f72d51189ec15916d028e088c2d386390c6e015c28481230c4d427e19c909e80230044c93508180224202995c0112fa94c66008954c980b004460252e380226a3a970c01135194b7e0089a88a3e700448f952c1802256ca95ac01133610976008825ca5330044d28528980224db209dc01102754a1e0089a5ca3b700448ed4435802210d293fc011347149f600897e0a4e700449d2436f80220dba925c01133b1484e00899e69dbb004476e51e98022572a8f2c0112a3d46de0089744a3130044cfd4c45802231128c3c0112581458e0089742a2c30044a085155802247a28a9c0113319439e00893c4942f004450b50e38022484a56bc01115ad43660089938a19f0044bde50b980225c3a857c0113021427e008927c952b004454a50958022632280cc0112d7540360089774865f00441975001802261ca7d6c0112979271e00889c6866f004419b4f638022454a443c011110d3d7600895c0903b004440e4e75802260626fec01125c5352e00897ca97ab0044be84aa180225d5254bc01121c52a3e008948895170044ae74a8380225cca53dc0112d3929d600896a694d70044a904a5f80224a1a526c0112bf1292e0089476946300448f24a2d80224f9a512c01127fd28860089318943700449964837802220da50ac0112531283e00892de940b004497049f380224a224f3c01124fd22ae00888aa81bb004406e49e38022439a019c0110065277e00890d893bb029408349dbaf460e524ebc525152126be13393fb219e5bc462d49ad8bd648ba4c0cd851a9e21644c08d74934f1b5ca4946a3a22e1a8a4c2c6d71309266600880af275a49c4b3c89c703a5193e327865b2889262e36b8d5491f323e46a6498787a21cc41a091f9115a1e34c80812703420c8410199cf16ed261647c8d4a9303151c853497f8446600a4bdc6610cb6568a4b8cf6b089668d24b6c3cd015e59e40e984db2d012596322986692af0ac4367494f929e255636b86df16f1253ec588d7a928f0ccc16d493d99861acc6624939815e0bba49acc5d0d66317a499cd090d66342a495c40b05620c6ca36491f9986241636b8cc491fb23e46a686d71a9523e636c88e98dba35ea473c3bf1505238622e84650c49237e15f966333212366008998f08ca51d245fc3c1117e5dfa467d80f118703dc19d489bb08a450a43fc87f075e5352449c53d239921fe27693fd0da21914967462f80220ef40d8862f2696053cc9348599aae5d646be470d80226a2452f80328c5f433c1a583bd0362554ccf693592d991896008846b29aa06d4b2c456b8e4e1496008924a88f30044bb2440f8022098cb99864b351908460519a7482bb02bca3a40d5a31218a2069c1ad34e50346008955126960aecd444071b06e0752037c45d0b4101b6074815c80d700440a797d28047044c0ba4015a9e605d2008c947002a54fc008401580220054036806b00461074cd340618d3a1d2a011c023002a004419988c2804b10ac4494023802201b4035988c804301dc1554015802a004441d8210802b0054010801107861dd487f84288043008400a891f14420344352806b0a7e01b4a5b80230ad6188431485e904063d8c9ee819d14290056470801501a6) (q (ReplayFast.packedGroup 6 0x650cca59511091e2a5c0ba807f01ae0314cb782ab25120ceab14c28b0e8e1f04b2c839307225f1465e86a50516693c37186b90e9a58a449e95cb1a0a597e1e99042ac531a941459a4f0dc60564ca59511010a45b454b82ab04d258a491c9043270e0f4c6705629ac5234fab2cc6b90e9a0f3c42395cb2bc63412423c28b32961a94a88808532de211c1555657b0422ff2b14cd251a3e17c4c1d4847a5860c2c423924506764ba4d3992888f831f041f688c70d5a52f47268e252c4f1cac2f787930dfe44faafecde125b266ca86bd0d7286d4cf6105933d081a049c09788251bce228486e93611c1957e63229436a217573c10595bc8f831ab43e08d392bf22c64726820b0d5a1cac8c895e324a6229c1e7870b10f2231c8858e24abf31ab4afc83cf2bc63932afcc351118e625c9ad8e2503424c8470355e3a32222a4414904325331c0420547c18d721d34b0c83cf25321f04ae58d0515ce082cae747c18e8e0d44145839702b258641e787c12a5d435e93f93608f830a2c35295bd0416573c611917f21ae209412887c1055601cc0c555cfa0864644380982cab7b2c7caf3904316021b8cce6552f9a7e5494ce694bb8dc6410a94cd619079e0a2c35c874d306252ecb0c83cf051660c43a38351072e0594ca586a52a22021415592892472579c94c55259a7e579c69254bd87da5862a5dd5cb2bce35721ded11f04d64fec1de835132961a943a3828b072e184c23c91e52606610aa2dc34923d64624089839690a32144bff543785165b529ffd94b0d4a4ffa382c7050df25a429ffc747051665bc34d833106721bcc9ff83f501b9506672885e90bde69eca978e26a7ff652c35282ad07220ce40b480dca7db35c435c8e38a70f17c43c952998db62e7291cc6db177946265418a70a15b202c6da509d8db62e427edc44b2dc1318671c86db17592f9636d8bb69157641470443c987920d24a9288ab06d526be1df97308bf30df419183bb0bf2652c35788fd129e0ccc4d74b6583425c7a535d177069644dc534c26304d646248f4965691eb16248db46558e4a57aa2fcc5f9129d18be7ed907c8bf317e462e8655213a227c3fe832306fa23f447a862f17d123d615f93c107760d2ca9d8eab079e0fbc51690e509ce23d22fcc6d70bf1278609385a48bf317e4191837d129e1abc4f283bb066623f44d7c2bf01c6253432286d3278209a437984eb126737f480c45f986fa0c8c2fc894f17ce427444f87fd18b618be19f836104a229a22fcc655213a0df44a7889d21be35ec15f85f92a765ba46bc45f9857e2534371980b2a750ea638386f92d0d0c8ea5e837d003e19544d7862f064617e435786b32b0a24cc1d489e11ad50ea61ec833f0d660ea46af857f22de4d844578745027e5294d0a849514d517e64d78655297a0df45b29a3d245a227486f873107b2570caad852918c227b44f48d6b0bf21b7c3c6923705f26682191c62f135e1954a5e837d06462d9449989e193c246425b2c1b1078248b44f08d090db62d945f283cf1a0f0afc1db4be5a45a227486f90e52ada1b8c4a68d0693c3227486f81b1003e0f04aad85e926961c94ba0938d03e20046cf7801086470c8c35786b32b0a24cc36f8b7911fa02bc8564323b47a48b444e880521be1cc41ec95c32ab614a491c8d6b17ca2784a8191ff0f1a4d8cb6392370646076ca595239a45a227c3988c611aaa2fa42b8833f340e47fa418c17f106118be1be801f07820d2c317837d003e4a641be89af0caa4e1cc7e86b31ad648e48bb53938c8a1a6a9c3c37d135e1954a5e9a3d245a227486f801f2b861b8c4a78d0d86963bfc6865239824e4e4a686d359035a275a4d7c655297a0df468289af1a1a2f9a856c94d33ba1b8c128916a9ab72014b634d0d9af61b6c5bb8c6111fa1c1c05790b704a26772630c3d90e62439437e878c935f0df400f929906fa0d2c00f83c11aa626bc6b3862f836218ba4d7cd7b0db626bc5bb462f8f1e4e340ff862e987f15fc856936097db180cd364987a722161c4c3931096f712042f785f71ab5261ec028935b4ae16fa48fc3cd119b02bc0e8437d86fa63fa1d4c7370bee15d41d4464f87be437c902864f230522b60ad88cc8c9f17a432798aa8eff056c2fb89ca8c9f0684a91437da4720df449e95cb126a193ca1b95848c9f0f7c32743a99eee194cb88437d875248e41be83c7123e1dfca5d95e307be1b5c5f488ad23521b7c0d0812716f2074c05788fc920b62d4964477f878e35fc62d8be707be48b445691a92432229c0d081270bd221e40e79523040608a46b3937f1ae10df691c8c2d130e427444f889d0ffa203c4028905187e1cc41a398ab07420df41bd81a105f62deca2592190a521b5c5f48d0932021e3491280ed0efd2dee3988bed1a1a47e436f9901024e2dec10199ce987f427444f880f18c231745e58c3f0db646a42d58203167e049c0d099cea4730ea45f1d96d2531262e9ff80af29510ea61d498fe8b971dd4a2d43a9b222247c1d48655131648e42e58be32b0a4fb4072c3df068e1cac3a994512846227c44e812f101e2014a0c80e52d8d2f8e32a83df0e5648b436e9219113e22742f4880f100a485cc6581a10562178c2b69a090c7a2f8cb16888b2d8d2f8ed028be28b970ea491c898b0b9656143598d6b0ae24e1a91cd4bb13170ea448f865518b6) (ReplayFast.packedGroup 6 0x64d43c783c1118e58cc0d883f7229e4bca3c7cd3b1ca233d4d3f93232acd06261de9273031116ce1e382290eea10941fa83f3107610a20c4c3bd0d7206243c7828b0e8e1d342d995cb1a0a414caf18cc3079e1c622d9c18905161d1cca586a52a2216cc6928d3f1a3e1cbc86e8d53113a4fb469645b3aa220ef40c486b90f1e48a41458747263e16cc9d2828b0e561d1c352919120a622746708ce927db217c7ad85b108e654e22d9d94b1aa616cc8298cdaa63f0ef40c48de7317a117c2ac92712471354e2c09187090605446a5478f8d4a1e3c939840e8f1f50346a94189877a1e3c939818890770ce44f1931f01b90626914818917be5514692418982fa48a41458747107606249d2c719079e578a38cc3510e32625a2d9c3c1118e06c41e788b12b9e17a410196112dfd06268299191115220a445387c3113a217c44f88550e561ae44d28bd919c204bca60856f2bc60824afd859b067a0f3c1ed83dd00920e6c0ac85b3031217ec4df505387a6578a41dd64318451e3e35c83bd32961e3c9aa883b06160fd419c80dd20a62b9c4f1931f891a4d9c5079562a0a70ef441d833324521ae49ff98b0912f1fbc30284f10bc11e3e35c83bd0f1e34142078ada8f1f0a2c3a3878f163e2c0439587532bc622741e783d315a20d444638f5b16151e3e35c83bd0e9a103cae595e3079e0f4cb0c8cc2881f088c145874732961a94a888085033e0674cb782ab028604dc0b48a9723ca00cc1c998430d3608fc18c8847091a225c97380dd0c6a06c4bad43bd8d4a0ef471c93ed0d5a38dc1459229182e103ca1b90d70e46376cb9696431621103e1de8e390d5a38dc9148c1727da54443a3828b32961a946ff872f081e34c4a5e93ff1c7a33b4588834121ba22f4a2899ff113a376c0938251230e0aac70d807f152e3d6a38cd7a30735103e1de8e391bfe38f43568e3721ba22743a3828b2bc60f3c1e98ced06a2231c7ad8e1a877b652c1de8719079643bc58d93b720a64bdc093814f142a054c6f19419274a34ec728840f19ea0fb498f878f1c4d103e9fd8bb9073a103c71385ef2316136c3708db70a4a6784369440f8e920d2420754eb8e5a48c42078e26a74b4e947285419877a1c649db81531bc6049c8dc8e08a74b082c395926b2cc233d42f485ef27d6389a13cc1af04f148a63a390ef07960d24ca586a5276e414c97b828b142a0e4c1cb8d652ff9461e2c085a508c6116c3e0c645219d1c661de8c1f0e9a652c38c86af1c921cb48c38b1b0f821d24ade8d3b2452378c2bf92fb26c2118c22d81271a96298ca0793af19e948a645e95c919ea648471347c1877a3924396874d0d5e461c58d8753113a217c44f88551c121f04a5a8cf51bc6298c0938e5134f6579c1e795770b45461e04283bd230e34ec1108e5128324a5c6f192291faa3822914c22124521f0467a5297810a051cc7a522986821cb42b7922902b2065409393a310a6437cc40866729d548a691385b30cce4a5a8c3d1871c1245bcc3796171bc5461e3968753113e1ff404286a50f8233d4531921d024e0944157831b24a6080c0cf47c186a21f04c4b8e51079e579a3e0c1a103624c84713471985160ef460f86a50f8252f47288cf50e560d0438c8b1b117a5a5488599ff1bc6049c70482510afe435c9d285a48e33307ca5e8cf50682394414587470d4a08849ff91871af6382438c940d1bc51c662b7886311721c648f1863b24511f061de8d3b0f822c6caded5bd1ca1435eca586a521ad56f6105926b232233d445388a910f220a49bf917f1c4e25861e788c68f830a2cca586a50f8238248c397c52e5a087cd2795390a762b5a3e0c28b0d4a442c72843bd8f8243bc1e586ad0d72652c9db905327f64bdc50a8be506921a943a3828b077a54441c98d65072e598c1fa81748f8356f43e086ad12c233cc60e8e4d16320d043959695117a049c6f093610e0a381a4b0d5bd0f821ae43a686a505162584a79893d2b962f9c57383410e565a54cff9627117a049c1288d671aa64e943f785a4a9e71a94afc496185162584ade87c10d721d3435294f32b96442c6ae54f3a9e62c047068c0719c21cac5319627117a049c6fb937d1b9553cea7987051845442e3a3910aa9e70a2c3a386a529e61cbca88828b0e8e652c3528753113e1ff490e825131860aac199807f152e0e4c1e795e7247156f64b087c104421ab43a695bd0d5e393404287051faa381aadec221080e461cade53ff85161d1c1e382210d4a0214cb782ab06664ffc39086492562555c0a181d4a7ff02149ff55bd8d7256f46118c072c4e17c43d996571821461e145874732961a940b6976d230d56f614587470e9a1a94ade825105560214ae5910b1ab956f6ade8e0d33fe3382adec28b0e8e437444f87fd243a53ce67c910babce4e1c1e786e3302525863e086ad221633cc60e8d3912c22c6410594f31c0e56f49118127025e4d846f055bd84161ff4411987092c31d3435786ad2b7a258470355bda2de61bcb0b8de092c31d3435690dd12c2227c45481270ffa20a490e82510db61b645db93dd1b6954be09f932aa67b437445387c30e5e5444145994b0d4a082c929831b055201cc03f818b152e0564c77510b8f821ae4b1496632cb20f3ca9795bd22164cf461156638e9a24f4ae58d0524d62b9ab2cc28b07221d1c1c997af0d4a))) (q (ReplayFast.packedGroup 6 0x544486e889d025a1fbc5f68c131eb630aa096c18724521acc61586b307b62ffa094c28b0e8e06240c386b30d6e1d34352812d2b9627b44f48d0915d2464444e85771aaa4ccc094893d06a21c641fb8f5b0a4e5dfc6b54129825268da1cdc7fd068248743298894825b5444914828b0e8e1accca5812d0fde249c5f6839b1a5e1acc86e889d1eb6351a1cdd94b0fde1cbc3a386b30d4a437444f889d11521ff442f88290736166c4238ceb1eb63402423ca632a9a211a1cdc203081a0f3c1cd98ef145706342d1459b8e320fdc1fc89e30c6a5d6c507412d8d6604b456e8d210aef15bc097872f21ba227c42a859a840b197cafd412d8e8e1acc86e88a910520ef4096840d079e1c64cc08cdc825b1acc3a383bd145e28ac57c90dd113a080c6f8812919ba0d441e087191eb60f3c6eb88b1036217a4bc496fe8253081486e88a91052227486f889f0ffa1cbc531921d29c60f4c9208847025a04a412a85fb0ed62af42bb87809eef58e4a61459b8b3657ea1ded0dd113e21541de4dbf83121a94207940d030e1adc3a695cb07b663f2423d21d0ca662021edc65b13d506260c386a90d6606247078e3f108e2c841ed8d411cae17c4af383cf245e1b7c1019565177d0f6e0c386b30d52437444f885507b65e049db812702a64e8c6f443db830e1aa4359820b21ba229c43c97031c5a22a4414889f0ffa45fc1e788c707b633ea6a9c6dd1b7d211e0c386a90d66062471f874d0d5e211c7074cf3af024fec36f8bbe908f021435986a921ba227c42a83bd1bd2051cc10819f1c5a080c4d64189830e1acc35b81891ae61d341458d5f2b961a94885483b8dbe2e7a3d9c5f10f650ef632d913a8313061c0c483bd10761acc4234bed8e4a2a5c5f2c463267d211e1e3994b0e8e0a2ca88945b297a1a9442389270dc6410c1e79a1f197a3f94bd190cf002a0864cf748478e56211c8858c191bba2c5445e8cee908f37346048b03117a338a41dc3bd031248a40c386b305161d1c8c8889d21be211c49386e3107634d48f18d26924f0a2c3a3994b0d4a1a6c390927f0b45211e0c386b32322229c43c884717c230646048ab70be268b2423c1870d66464444f8855108e2b7469394b51a41211e0c386b30e8e1a9441d86e32725166e32f859a9077410c3c983cf07a61c6467785f119c50ef60c483bc8b330944b3443bd830e1acc91483bd297a5e1c6158d010ea6227c3fe83db8cba48721dec3bd030e1acca8887473296391470b8b291a8e437410588a7115221e4414970322fe38cc1e78581230e4cf409f825c877b061c35992291be230acb218b288313061c35983bd03121a94042996f05160f6c15592e90e8e0d0cca595112512441419d80c50b32464444e90df108e20ec6ee8dcd1a425f7466e484785161d1cb0c8645079e52ec34d483ba322227442f828b0e8e1a94423839332860e44d27847302b21b8ca6f957f208516660a38598877b1d1c145834332965444352808505562a0c9ff4189830e1acc3a3828b0686652ca8886a5010a0aac94486df178d061e0c483bd0e9a249c35781871c92652cbc88b1b1076378c97d9361115e116c4b0c13f256920ee39687491076307c1a483cb276e04f497b8127029e53aa41dc8bd2b9220ea493c28b030e06241de9229112e307c6f1878f163604bc728872b246222f441dce272ebe33d20c3c6ad077a20ec726927310761ab41de81890e9a1abc0c38b191a72249c712872b2bfa57249188c1d024e4eda493c6ad2ebe39348298cf290771d341de81890d72061c41d95cb15ce0a2c395922917ce225cc7e95c9117a359cbaf8cc2912f1a946b2994b0afe4d84457927f219d20eea798188830f05b43c786af010a061a3c7c74902da2fb4ca592128aa34c0c26a4141828200ca293d1170d3a14dc965447d810a652c352959b08fa0a1c14189e32692118c22d89df0276168a23ec2ad2a820c6c1e7840b298a46b21eec33908410e6e3a3856d0e421c94c21839b08e605642da422daeb608b21edc74706160c34c09434386aa615a104d21d276249020c4c1890e9a1abc1de85510412382472492731ca20ef41a18e270bee43743c9889d0cd2217c2d843439a7639441a18b1b21ba227c42a83db183e4edc7be81272746378a1edd0dd113a437c72896431bc616043c7434394f229f425090ef04460214c108c1f033e06746f1812702b24644afd94511d0e22741a28343124e00ec9e4885f08fa537a104c5510d5a381c7268209078e1dd4114842906662f92104c6ad14ee128469c883b1c4a17dc44b8b1921ba414c4588793113e22744548cf3079e0f6c1ee886710be20a41a898970b6206849bb82090862149a44bc223010a067c09381472372378241dc6ad1a72414caf1896119e51fbe6a9845b271516ce2fb857526a643720c4c1891ca2382439783bd32961a941459229183e1fbc1e394bd0eea08a42d98425085233d41e783f307ea0ce41a080dd112e389c2ba85f71eee18ecb45849330851fbe0c49229183e0a2c7288e090e8e1a9441d8b1b21ba227486f914f1c4e4bcc3f7878f8f1e4d2c46385e931214bce7139229183e652ca888d532c86378a41dc189051638243a383bd081e35ec86e889f113a215486f914f1c4e608441d8de32dce36da8a7d0df1ca217dc7ad835134fd20ee9148c1f05160ef4ca586a50fde) (q (ReplayFast.packedGroup 6 0x88c1e681d501524eb48b6947d0b4d5a1eb43836cae8713a42f35741a4e22074be34b439686510c5a25733827e4a22b98c54b1701503638f940d090e2f52b96c54b1b595ca6cbd84a71d155c963eb825eae434344152571d993e1b6c5a4430986120a3ab87c2a31ba559beb87966f2ecd5c3ebb3817929a607bc0c24aa395b61b7c55157038e9a69aaa7fc2e905e24344a7f56fb82ee05e408e97f2ad4b126c22085a0ad0f1c94b4344c5899a1312535d37914d534369bc8d0ca86f1b04a1b40d1a8be0342a76c3c52f3916c639a85b0a9bf65b4a6f50cf8b3e433a46fc3bf11bd3f461858fd0a3c31dcc8f04ec5811a3b129dfc583277d044608894ec81430bd40505499a9321b3a811c0a520451f9603387e49f5b5f9c7d6488f805e223a0afc10f02bd2b3e0288acea52b039c94a50d981264362806d6a520195bc639097f8a4fb161c93e54db8956536a420c0ed10812366a2088d8800b0c0c0025019ad4a4062b74cb8d16865d9c55356e3a9a605dc1a7935ea6631c7499856d58e561cc4bc286d719455b16053955ead83112438e869ead7f1254c1956bb80b611bab54ca1b039d5a9e3a2848f0afe4bc261ccc3920bd5a760669a92ad3326cc2c391b695070d243a3828b072e05bcb948a82ad2309ac02d8372ad1f1c949df9686a83300bc24a9418ad171254a065687869a0504ceb8bd4acb32f54b2c4c0f981e6982b40ca31076525b6225896cacef051cce7566982b65d2ab32c3c103a9598e1e382212f05350e323848908b216346a1478f818a1e3ab2fc5e90abd59667b1802d08f1595e3b182e8a377080c8dd564b9ca21aa472b53b383624e32173c2e7276558e60bb94d30b0a168ab14ce090d52383ab13c26b02926752b0cc33304ce678a117c775045e5162960c129193e1aa465245cb878a0ccc2e541678e8a123cca586a52e4a5b6c22c84610066059c96056178e5e1cc464056118e5e1cc464255fd8b061682afcc33f1875578e58f8ac507b22b6aae7c12918ee1acc63a55cb83ee49baadec45f0a25568623180590b4d04ee2d19a250275566e3548b3aab0b57b44235577835a00caa9dd5332a76559e0d482c501b9558e41495a8aa9b4874b0f8c36aa8b434417444c5898a5a12aa0c1f5037e0652a84c2d120b553ce0d69288989706cc62585e50e4a3fa2625c1b30bcd2cee59d8c4a9c03059cab04c838e5a320a6fccdf90bde3802a75d16f2969537e0a983cb291a0db4231845b17a953168b794c1828e45b42c293c4a96b1d14247857f342a4d82a2dd3ff04d6098c9f654578c1e161cbc49676a8a300bca0cc58925e15036392834f25e14ffe1e5930106e6053c5ea53ed879601ac5ea836ca14307fc0fd85be95bf1b7c56f4933877624ca641c72f0e62320a74bc603187d3a3e2f493e68bf31d342fc4a47a142291c74784af1d2d4f2671585eb1c194ec6395876aa74b3dac60953938ff6201489e52f38d6e4bca99fd0db115220a487085292bc25d8c0ef99a0a4d71cc4935533d889e36da991d16726c64c7e0bf95e0a5e71ae472852e99e9a328a94eca63169149ae19f9456a427032419d518780aa01640ea515d9eba0752671c58b19c5453e5ed8c2b2cbe2f82885d2df0bc1433e08c8e20a15b031c06d85669eef50248ae85669b7f01ac9db4d5387ea05a41c84cf3961e420a671c74930bd2c0e0fb929c830b3a1c7a281851f892be62f4989895bb17ac7204abdad8a1862531d191115220a444f880f07a667fcc0d924094bf2ef43708dba93db2db44f4c6e11a2d24f67bb88c6924f116c6a54897878e592a423d6651c351fbe0c683908f1f08641e381ab33de02c4c5d460f8b0e183a38cc24d0da1194e23e83968b370314b7d4577809a1692293c3f707f2037223ec34902ea044c1b641558312297a0a0c1550281103e20785a30b42117409d440f8b06277c09d84650b4d0e6e30c81f90bcd0dbe03581d4831363342d141878e5617bc89f412d915e11ac97d4129825a061c094874d0d5e1aa4359874d031237a496c8d5283131acc35481891642590c6794189b0de43bc093943b2f0104b63a68129030e1adc0c4878f0d660a2ca7995cb15d204b444b8d54825b1cac35b874d025a103a0c4c18902521d240c386b70e9a652c352828b297a3594a2d94f32b9624f4ac2865d33fd06263a681870d661adc1459229031235cc6849585030e1adc3a695cb0e5604a43599191113e229c45487fd10f220a41b78d5522de2ba4105926b22fe4dfc49e83cf118e35aa1b7c6b70d6604b4574865d2d1e5cb20c4d4f30253062493981870d521acc0948cf3030e1acc09486a92f0e383c1b78b210aee37a42938cfb06a243741e0839b1c5a5cfc72b439baa86231c2f498911cad0dbe0c386b302521aa46a08e0f0e9a1abc0c4994b0b3637a41b79781073633ec3298e2d1cae17dc23e871d0dba42b21cdc6a90d66383cbc3874d0ca638b42ba839b116a0f6c72b4653a71e354a293c52721b9166e09481870d661aa41de8e0e8a4f227c44e87fd108d103eac293fb12a90f6e2fb94e2825304a49398188825306240c386b30d6e04a46af840f0d662c0c9148c0905161d1cbc38753113e22743fe90df025a373449388470dc6338c38c95a11c2d04b609787532bf6514444f865f0e2e5422094cdbf05161d1c0c386b30e9a652c91481292b0a) (ReplayFast.packedGroup 6 0x1d048558727037244e48f44d63878605041b6814f02a605ac2598ea327860df474a8d632b4a442429690209ac7358c2104e959d2a12ba751c3c302820db40a7813d307612cc9ca84b58d8a23d4a2d41419d460d341a5834f0e3e1c94c1d84b307860504a3293c325e20df425a8f55095e14b491485692b4a125407c836ea8cb0d3c38f8725307612cc1e1945b272a4bc424a86c48d13519c15292f10d121b120a0c34d06961c8c38f8725078652340a08e9a95d70c3cc3883170da905aec1d8aeb02d60f0c1b6814f027a12cca2d829f11ea69ac9e1c74128c905aec1d816b15d54cf699e8de296f7376c2278dac82d70da41a5834f0e3e12cc1e1945b06620ce414f826b28ca2dec110819502d6075406e82e729225fba6c6c45108a63632575d301078612ccc1d9589223e4ffc1b9813d15d62dee38f872506fa4bc45bd8f55092a1b142574ce3805e338a9dad2fb086e04b295fd4210a4948a69c2852d0c2a5a5a913c421038a144a8e1c39305221082629cc5d3086314a8b1c4672385443e8eb85c2a043475c2df4f55ad223d52792d82b1e493fd62848c1b20413a5674a846c9faf1e8495f84ae9e9719147a544b58ac2119c25a4f4b9e9623d40194ed390de6862759c64532e53a762859385148d3a4e017846c896b12bc74e44b389663f5c25a4d75b25a3a4a25ad273096635d40a28153029e65ec25a94a31fea144a6bac4b3078647ac1b9836d053a0d3c6ba842908423ff4cc38199294535d6110992c896b12cc1e18145027a054c0a7912332f6528c04380c1018a0ce4a2d8421006207442cd8d61096a0fb438691be896b12cc04380c128b600c406380c51aea099c9da82a10b36101425a81b130161494c084d7594e2447c20244b389662bae3b9910f34160a7c85583c3082a108a259c3c3096635d48288ed300ba11b4015802f08762bac8b19a6a95d73a8cb718aeb245261aa575c4b31da601741e18d7520a211b421c843708763a8c9398eb315d61e8460d9226a4533b4c25983c31aea414475192732dc601742368439086e10ec75999a70372179c842922906fa4f8420d9532a4531844c2d98730d725c52913d79b30b617845875051b2da054c8284ed3878612ccb4888d51d6665d41b9813d103a4c043928a71223e49cc6ba846d06fa10dc3d0850918365e6c2f091bf03a210741574eb39aea3a8c1e184b32d221b14329946328b610ec21e84391d66099c21e843b005e00c4a8a981b0cfa0d2ccf04eb3a6021c7c88f8eb306663a6a759d3010e3e447c16d8e9a9aeb12cc6b0cbe308cd260675993c31da512ce4c09885095e12cc877918106f912ce4c0948d09661dd4c4284af245212d62fc8aeb310e12d46c28d611b1235d462f8d570ade17c40ad922722861bfcc16588589661dd460d988521de0884ac35885a91a12cc3ba8981310a534429f98872453421491486aeb10f17e45758d611b1235d462f8d570ade17c4a5c58858ac2445c2969696a7f302942b4498193023a8e0a298f493031b14259865328c6516c4c08ea3217f13ac2854ea3896626043628653291a1dd49fc8e9d8bf212d24c0c6c50ca6518ca2d87750ac2306c27595150a22029480444b58ac22602259c3c30ec912be25a84b3095e12c475144b39d3a12cc85f4d4f9b0a353c2a38d74a02f06e4a994891a136405c4484ae595d22b842a38ae4b0ff33d47288b1b193e6674704551d8daa0c64a8e5873a18a616ac38d3f30da50506b48809908720502c33d3f52fd5617eb0d83ed2f460e42c2bcb0f2179612e34282a4b08b1c7c74d582b89563c7258ad82b162a151457758438a8e3162329c28b0ca560ee9bc88ecb06f279436b89ee8d6b2c9c35a8b1cb05b120430890c282832f540a0582b8a86152c579581f85460a5ca9c580bb52e5c54d4c86b50d72394caf68e3aaff302642759658afc337f4c0550058c225fe2575c5f915d519b6802866b0cda41da802cffb0cd24012a33c77328ce5f82c0dc81d0da5606618b97d4b0274024144931709de0372c08d1170da5529e2b2853122aa033ca5353f7a22e4fdc366580ba28e1b4aa7cd07129f23a1abfed84b0d9d5fee27786ccaff3120484157f386260b22bf5d7d52202612c325911aafab1b3c36880990a49470e523837ca1570f0c3b984289d27448c1b944b5a156429c25a8e92a177016c2364fd7afaa443a01ecea31fae42cc85d803d21553a5621b87a09ac7480c60d91c30ad12dee2969a528ca70f0c1a4874707260fd41a487470ca51a1e3439303223667f2240cb7b0902358c6bb4a47948e3a52bf0da0f08455f561509a0aaf9714bc31b50c5a18a1ad4b43ce0b1c5217dc72950c59c2a38c42fb8e5aa0a31174b434c0f981e43148288703217d5c56b8a97caafa717c4839414182820db2bced79d20cd5f462a18dc0af97380c72285f733715c56b8a99bf3371480e06d9202af7b07fccc980db08095e7e0818566af3b3a1c2539070af231b0c89857878fe615fc9b0874125f612fcd0a567f8e7e59fa440c8810ea15d6ebad863499a333342f58cd0af0706c41e0977f34b24b7c50d99eea8fb051ca3e5781850a69aabbac6fd2ec55db63a68776aecb510c6095759a8865d567b59751824e25b2ba5c6d71a5d356e6ad889ca36b17b48da56378ae258daba2c2512b51492e132924a8c4f1d8c1e08626a8fb)))) (q (q (ReplayFast.packedGroup 6 0x2b2c67982910731131609e814100c237e4259826b04ce098c2a886531d46652c0949189098a451c8548d838c22360a262c653027a0da41338263098a035c1438398898b0b242624ea38966018409e85510ca640841338263228e0fcc1358e2f04ce098c75150a9b4ca4b3c3865021a10a405e14f82950fdf1fbc21044c5898a1c6cbfe4f7d899e0a842684f559c5e3ca6ca491f28aa30504259826304d6018409e855107e63a7c13391471c5e3a8e8a383f32ff93a7e32294368aa301843a4813d09660da41c982950526652c2a84e2f8c965f5488d86f69bf31b0ca6c455184c605048c490e70aa1285627586d289c7618429244c5a38606341ca416b825229aa030c4b304ce60ec131806b142a2b2c26283c306d2138c030826b028233cc0b583ef0c961d2c94184471bf22a2c2854df9882a1b4cd0c83af01925d2250ac1410966098c1b484c504ce60ec03584e32a7e1d2c2238a149b8f192c36a4a15b07601ac3c7c64b0f1d138e25982673076098c035826b23d2138c50a84f32efd285627184b304ce60ec1b4826300d6192c09e8acb02e60f0c0a084870b7e484444486cc89c704f4271860f02e612cc133983b04c601ac0a08487098a5bc42df860d09e668623c7c6cd0da60c4cc3844e3896609aca318263027a149450a8141098a018413384e324061e3a271c4870842475c10c85bf223a4844bfd44c5a8c612cc50a813d028201841b4826304d60f0c8f286c10912138c5658dc11b8e1c741f784c5142e1b34360868d2012020c15644e3896609ac131836928c604f450a81410d8212247a580611bf2138a709d7f70bc537e66e397bd0e19138e0a084b304d6098c1b49463027a28548f2806104ce12243608dc11b8e480c8a384e3142e61c406b881f2a39138e38e84890d821a5c22484cf0106138a6e3c4210432089480498130d39370624492832db1360e0a59082898b1b0434b8083098a28b4246c48d099d1a5e36082ad0d2e1352262c083201213126b2c6112e2a420a6a1c645300e61c2679d01708413326a388bb2993313c49894b999b821b74727478fa5523a7a030d46309660da41318141053a0a7c1988339052204f450a878f159603745cc84852a7e135426b90e721c601825cccacb027a05cc0a0848709ae279c2df4acb83522e623c7d463096628540a08291053e0a741338c992dc654fc842841d334e33cc3c793ab12b62b2c56486b315891e3e2c681ab2e861e3a64cc4b304d6098c198813d27ea0a44a318a15053e3594bf54c91883e62ea5d9cbb30db61b648f34bb3a1521b7436f8b8697330fc4a994847908e2e6435395ed27912e666fc8e2f0bd6384a423cb990d4e211a5cccdf91c8129c6b8a908894d7699c36d86df1c9d24be01791e50d3a5b0429884e389d6159a259cb9907860dcc89b871f0e460d345389463096663a40a0807f01060d3c271892f054e0b6cabc82e9038a4344210981319924a8c0ff85670e1a2ecc53590848297371c6c1814b0bd63862535d07d210641043859714925f138c5cc83c306e644dc38f8723069a29c4a3184b331d2050403f80830e4a0a6ca8d950f098e112417486c9000d138e5cc83c306e644dc38f8723069a29c4a3184b331d2050404187251d46138c153892f14d60a3cd0680d701b6108430c81b90bc529ae392828909121a646a1878f01ba3bcc29e85e0925f447c5cc84e3054e0c3c0a0913714e212cc03f834d069e24bcc0c828e925f447c15383c306e644dc38f8723069a29c4a3198e90282020c1a784893026526c10c8421103e5f840e884eb30a1138e0a094df226e1c7ca2e8ea314e25b8ca318b9907860dcc391834d096663a403f80830e4a447c35286c10536546ca8784c7089213cc093861109c6451ccf0895b016224bc5a68c87192232642f58f28925f1844bb5889f10aa2d0c79486db2e29138e26d8127125e489c27192a9000d24be0588fe3125e29aa751c141226e29c4a3184b300fe503274ad57b087213bc2b384ce9733050489b871f14e2518c25983c306e60ccc391834d31d22e6488f83311ad30b24bfe4b998912607a259c141226e29c41a683c306e612cc15782a50d824344147814f062e358a497cc832dd224bc2b7964f1731358e1a797d499e7184467944b3828244dc5389463223e0d349ff8331066612cc36084890d32135426b84590a6250225d9c71f0e4a48ca5d4c6db0dbe2c6a535cbc917662ea49a38b9489670b2439197fc88f350340a0416fa7e2021c02683728283050425983c314d629c4ce983490e920a4cb0e8397010e05bc13180c108f2192c8f94a6b828212cc1e1946328b600c40178a6b044246040a2958932760a8414e8293084235948a381cf2406207c9549a6494d7518ca2d801d005e050425983c3294635d404380c7018a0ce4210840503a229ac0d884190b731494bfe4141878652040a084b31efa0d24ce98a711ac61d2496880c1019e15a401598371d323a543a482950b720e5a6b1c141069212cccd5945a82d710548554141a4e6518c0a0993b02d60502344d3ff04ca09b49f6416b89660f0ca2d8267272e0ccc6b48031005e162438f8688828305acc1d84b3078605041b6836b027a053c6b185251d464f847aa81b90836625a7aac4b307860db409e814f096a0dac21083ef1eaa46dc1944f558b122852751c14f0786) (q (ReplayFast.packedGroup 6 0xca219bc0410c961b3432580411a5235443c788fd232a0cdc0418e94866f10e401884d30612099c19b48fd8ac21e3c21c88fd1766099cc9d892e91fb291c47e478f8082192c6948d51087200c43618e59054256240b7892f0f1d39662b08e9911f9354635f95968aa303fc2b3439990aa2d4446586dd2886344c66783d31b550cde325803107310106030833706d601041c0945b086e33ca020c04128b6509c4804381b2d65a8a020c3370082110c1b5853b2cfa6862020c04132760cdc1b58443088261149cc404187020cdc01893d9088600741b5853b0082099c7aa939e80830e0419b8443008210f6244848480830cdc21b948d00624f64220801d00c214ec1be939f1fae61440208d7534d615441b4868a87030cdc221836b0a761a0cd0c436b813210fca2d433786d60cdc1c08cf32d22414421e945b08da2484863443d806200bc21e84591b2a099cba08ff905b533cec30967919e3516c62cc64b18ab678450a438180c21ddca5f436b866e0264275945a866f34a41c0836b19e64e64392871f0e4645b486384670892651c19b436b9a520e0462c94df18aa5a442378031087610f41b582672152099c39f8e9a86d734a462c86c306d61c7c3af4c9b99e234dc1e88c9a98ab1b0c0308d5126020db4131826b027a315472c871d272e429c34f90a9b432036c6b450a7861e1b4a62ac71b18aa1d6c88191e49cb31124393892128b5354603087250e3e1c8c3ad84492206516a62cc38117664e5c1338c5311aa119a62bc0c701921bda62ac5250d8e3962629c7250e461124ca4945a957f119c74c4381870264ec5d9438197664e5c38f8d29218e2ecc133853707024404a7f438197660264a2d86c90ac24e5c133892f1a520184a0b8127067a10e4a4684db0dc61afca9c8a4705de13cc13881c5157e05641c08d510e1e1cdc62c8c53269e315a1c0cc2d07021dac6a84381916a22dc42a880907023154a218c569a532ecc030877730e92aee55d8d28996f3df41be8e9905421292619c7370ed6498c45b4abb95760f7c6198cb69b13429c2fc8d88a14f4bcc86250a3a18a1ae435b8c9f21c234ea846c69d1fce0ab27ebcfd7258e0ab26e8cddf1ba25a4c6ec44a5b532129485384a92145408615086871d31405e1518297349d3ddec2582ae9b731b646dc4485887e1214d0c4f55891268626b1cb51189e232c35b84530b3a216c45396d50e9d353e6a78d631bc9310e6dc86d91c9d0536c5e8e508293053467997f928a60524b2c82630c963652605cc0b1bdd30c6a539162919765e462183d307b230c20a6c14d119533ce135940686130abc18482aa82930dcc1b581490e4a1c7c3918cf29d47025c72cc0cd1c5d38ae87c9624920350ac4804d958da65fcc3664d63889e114c6dc4d4f88a2114c6ca4d0ba196353a679d7f91d352ea65d4929f155d184e30981768847108c72c4b278d4e2c9a5cccb990db21b5c6dc4b3d96a2566c62746b5967a1ad262fcda318ca0f646884bd58646342c62f83d91b112f06a7e86d90dba2c6a59ec6b90d6e2c6a575c6dd0dae31ba348c727087e1a4434786870daa4fd41564ae782722eca571d8af0aca036c16494a695c31c7cb454acb818e0a3a563c0db24252afe2b083fd185a471c5708ae315ca2b9c22a908c925f05bca5180fd05e123d6d0a843f09221254d0c413986962f54cf08138908f1264a4f938501b61c623c7c0c71ad115468bb9a690f1e0b442a8478f86da1c7c39291771e6205bc14e8293018e374c4ad98b91fbe2cf234bcdd312b62afa342c0d7018a0cea329d80525460ed22a8c56106fa2c5484b44c5855e0a9434286f688f31a9c5e041398e4628545ea4061a4e601848c081388847592c35686b31c990f0e9238e2a8457211cb8a413980c20f0c115919f02724bdc13196270846652c019442388460f0c11592f704c6467c9fd814100c2021423c84c5061e451c80b82ac898b08ac32593fb096728545d944798c96544419893f52ff9108e03083c30456467c09c92f704c60d249fd962702826744cf491471d3e3d52115c22b00c2518c1e18373282e589cb2c878f2ff22eca115c0612c4e0f0ca3196590c9600c40a0808508f2099c262822b0966108c8a39203142a3ddcbf0843f08721342259c0850965131623c84c506d2099c03096270786518cb2c8141010a1dcc259878f0872111c34b874a8967192c19c8291053e4fd425986d3091210e449784d2898b0da403096270786518cb2c802f028223d4243826700c2589c1e194632cb2192c0188141010a1e3cbfc843907321342259c02f00620cc4c3344798282018404283c308f20cccb0c9545054911e6a3191370e3e1c9403096270786596432580310282021474d97f9087e10e426a84d10d820e668568d6880c349cc1e1806106da0e648bb91eb240605042598267307609ac5ea8263228e11e49548d6288f3480c39184890d821a6426286f5142a0a4c2029871018a10e4b56439980c247ac23c96e302820f0c1b6871f28ba0d3c2598267307609ac5ea91770732154421082250f1e13cc27580b100e11546148855087331c8c38f84890731154614f829d30d6256c563908488f30f0c030836d0966099c8f5983b04d611e2262c7230e3e61f21ccc6c10d3e526c1488293061e2bac2108a1508725e7c269406180c212cc09e84c507da) (ReplayFast.packedGroup 6 0xf4d35402580824f5c012836d02a64e5c01e8041029205bca2d9453120105be3a593972506111c6798bb282930184012836d02a6049c1fe803d00820524a2d89b328a6416c19b8c4e829300949cb804109260094980826b06da04f40158061272e0ff401e84b50d5e30e209cc6030e19009601e80410e466524a2d801d02720094c9d81452b12088c34f814902de0752012c7233292516c00e802504ce2b9a0b7c2e7016261443c7402580824f5c01e87233292516c00e834f069a010416a8041007a1c8cca4945b069a00740bb816f0d0e128446a806106e6049c1a78139090a2e6400e83fd06461b8c36697d5087243440128337ad662cf41cc432386462cf4821842282ef00f4391994928b600741a7834d008205dc16ac70d09e61814d0c41778e4600f4ca4945b0d8a0b5424280410d0e128435288d506e6049c030817709960a8c14d8c5332661b245cc83fd2d660e6401241778e4600f4ca4945b0d8a0b5402086870d4a23541b98127069e04e40308b9902ee0074ca483fd0c3a5acc1cc83230dc61b34bea84ef21a20ae41528a1b05c21a0a191d6b32ed60e64821889f113a66ec42a8805274631ec66f8d232c9a2bea16ac041007a1c8cca4945b09261b1209cc7233292516c00e871f0e4a010480381392b120dcc392871f0e46652447a945a82730da4133834f00e204e4b6680b1018a46fa0b7c309273e2b2c0b7403d866e0d2c9cb937928b6291c03082d5008229a419b9485223e0d2c9cb939922ee534cbbe937928b63d54191836b04d6098c01e84b30d0e184c244837c8c27534c32344b3a9a66474cd3816f32f65d6a01ed4d32efa3d541b5803d09271a1c5d9403d879e00f45ea436b8542669cc8e4323866e4de4a2d806100820d2c8bb911f04d64e649cb82d5092612cc191951506d65df434e829329a618741be8612864712cc2498337223e09ac131834b27324e5c9bc945b22ee52140208a6905aa018419184410d150c8e7aa94d306461bcc37a8a1b0d0e0df4323c3b50c8e06a404190088d0f116427585590a15191e30e8613876a06fc341437daef65cbc05895ba86471bcc37194d3064600f4bbd92b727e2616c1be90a31b1112ce249833726f2516c7aa911f04c60d2c9cc9177290a010453482d500c20f3c2598323007a5454233861306d70dac98b4613ad0a534201ec3b3058a0ed40dc81a929a6199437990090d92186ca94863532f62a8434b99a708ce4f6435a803c89670cdc1a5937928b64e5c523833726f20d2c1e783b503520ecc162804113c645dc0df93970d92143c5d9449385aa0cdc1a5939922ee534c09e911f04d6098c9bc945b008229a403086a50d820a7c150829506461a5cbbd8e5906fa54546b0856520410df61e786e315ae4394cd3991e866f0cdcca5945a866f191c19b849306da04f416a939726024e64309826b04c60104534806106fa11042448ae10d210df6323833709264e5c980826306fa0a4c34e86f5059212ca1ccc74f0732227a1bec647066e124c1b6813d260209ac1319397008229a40308699061e1a1c1be981b29a11a1e3238dc109aa1a4c3434699855a42349fa981b196d1a1e21c8dc68d0739fc7dd8f651cca3c0219bc49306da054c09e82d5260209ac131804114d21b04150837d0d0e0cdc236979c866f00ac020806107fa124c9cc82d5272e4c04309829f05420a54534836d02a61b0419b8227043609ac09e82630d0e0df4804951515c62afa249c04105aa124c0a282232d71124e24992db28b5124e1a782d502ee1a0c0208a6900c2124c1b9869909120df4478986b15c30a746ba8c3089270074015834f05aa05dc341834d008229a403083690d321224249837d273e23c49ec8289143630c480b99a68d331a0c34c9539062e00ac1a782d502ee01840208a690de6286c570829718630ff46e9950907fa421482d8c4f16a22aec359976718992b8603082d5069e1a0ca9c80410d320c5c01586f3143605dc1fe99a72a1129a63b8967e91e30ff416886b521351a0e16a80410d7e1b041be869f0d06516c00b80c1019e65b40b7849708da3a64a2985648d3f0514ac4822326d91a0e3419417003a00ac57346838d821afc0308153024e0ff41be8d6320b50b5616a93790696447c534917685ab01048be955900c20b549cb930127320db4131826b027a5a643418ae128b660bc04980c1019a074419d869f091e4144bb7469f819a032c06080970e8a443c390869f28a60a4c23788f118612b860158f4a8d070b541b6930104d6098c3a280410d823d2c04b802b0126026406680cf1cea2b84341949c95c35564887872125ba44ca16ac74500821c9480395c100821d1439290071fae0d340308ae128b60b54060848f02de6574828d3d92939401ebf3930b0c06516c21f85bc9faf0104ae08fd715c25274a2d4fd78e4a1d1402086831fae180c2de4fd7ab820d3c392874525e10b56392945b05aa170a7aac1b10b1a13cc2f34e5981b657ca664c5892c7d1a5e32983b503720cdecd38696808301049bc834b28b64e5c19b8a47aa2a2eca19bc04126f20d2c9cb917700c2291c62b8337076a54ec0df85311991291eb3e8a469a535c4c7224a4780c224be3bb8764866f4aa418c95f280830184020838128b5010619b80412a290cde020833706d6110c36648fd8cd619a4803478f818e))) (q (ReplayFast.packedGroup 6 0x6d61308ca681f31604a2083bb271e4d44a6a948111c206d488380f911b1424e2258662a017424c338900aa6270efc15f80e333ba285404980ad14f6406472c80f6a61f1b5c609530bb3ba48cc0568a7aa6030afc2424b31965a5c345984b47968e51bc5a252f7858e4062979c5e91ef538ce3958731169d23862c088e12285196e3598753113e196c32e88551c663994cff8e7e975f02b41784b9b975e2d1c5cd951f17454bae36b92d78dbe2cd25a7c6df169d4b1e0428333078a0ba4cf19720a5631b8c4a64799a3a21e64a37487f89da664446f872110fd2af6276858125b2117c99b94d503f22af2957c6df0dae2d2a94fc581250f53a49a886e32f91255e916889f101e512cc6586e312ad442e158910aa4c717c4aa4524b868257e2923c4db28dd26661ab8998a4730d44919d3272b1a038a914c3cf06361e32913c3cf135d20c60768830a4271aa43599925258258b45df4aa782522a9a8fbcbc72c5a32b28f5c025236f36348db51e78586093a8f2c45329dd471e36f86dd1655470ea1d95cea2bb02148ae51b7983e467e36c8bf4a217442c899515d81fe15924ccc64d342519261e68998801b0ddc006428d8c920a3250ac64b142901be2c1806e82230094987406580ca04421e5d41d22b90dbe1e5836e93170f344c55189861a532a8bbc025256142e61e090b8a2c706ecaa050d7a1ae53aa386d45f0e1921fe43f9552a26f1cd4d1950d981924a1a006c30100192b3e22d8ace81ef03dc86c51338dba1b5c6e1511f901e4b2288ed6431b1d446ecc89a8309e9443e7f48618a2172bac36b98cb309143e615f88df328226bc29b94b09d570afc5488eab20125ff2865c3cf0dc626ba6c6c6dd2ae92dee6c68b7aa18b18f4b1b50ab903a442a0b2c159193504961e08351035a04dc0b290e9024942a630284f1266d429ebe586388f331b8c3cc50a38506684a846c58126ea06e4709506b80320544038428d86a60a32828d7af25ae0e42810c16d0331405e308908320e241f474384ab0901401e0fe95229faf61ac79b4f5784423f5279bcae530ad2a4e10c8a929e4b1ddc8794edb858e352a751c54b030d38ce7198f6b1be139fe6758f6b19b939de307918f079a326493e832f05720ba273acb931ed62e9a732d3a517fd39868fc8e77068230ea72ad76517fd388e093937c9aef35dc2a28db29c23503cc5b980d084137ae1df82bf2931223644692ea985b2aec616847b1675373e17d92649b8f07bc0bd4dc19bd2373423d8d549b7f028c0548d89a01211f26bac76503aa088c3bb4d698dba358e36f8b409ac31b846354d57818a5bd26a7c1752706669a679c0a32b71332636b8d18994f0af4a4c4c9b8e5e50b2643ca8b0a25314e393824f13bd2afe93c91f734f11a8e32286a288af139c06e4047808e115a286d57b33121b4226ec50d09ca0372009c431002613721b8d96d02a60dc4231845b130f492c01947398ac241f22a8c6dd1b250e0636e86d719a904f609e8c870e72329a09ec73b0e7a3842030c4cf09aa14ac2a840418e8a515c2478986804b0184020813d2ab20f2c1c0945b004a0d2c3258cc8804b010409e8c532ab200949fd8abe8693031c2b4413d80820d241a5911f22ee00948c0813d19e50d260208c53079600949fd834921de4edc97b813d19362afa020c02527f60102695d2df09d2179c2f097bb037e5e6c2874d23a0ea41acb949a98808301045354cf38e865ffc14a875e99e35e3cd174cd18632124a65bc0c1010d326e3a187710eb60a54bff4c7b8a8a5cb262acdcf1bd611ec6ab4c53804a4fec5d948599a9e2162623cf571ca530e614182871ad130d670593a31bc930c6231937497c71b3c368864b09e9010602093fb00492f569ac81bf33b92c566688cce95cb2c545724b3d9e723cda52fd57d14bd2bee14384929507149462a80328927576cc2385e288fb5f5404b8525334600ca131c0ff054907eed2480dc829f132c2d0404197c600941a4806121de0f2c98080410e8e0a2cb18839303f611f4b4e8a82808300941a4930104c61d34030804126f236fc5d9849334d501060128bb306924c0413193b7029e04f455f9453008231546df4ae7a0121b3a571c53d34312b862e790cd159715c46e54abf879601841c08cf0954f327c3568c9c948f291c36b86df16bd291e5ae86db19e90d1e1a383d12849278e5559443154d1a4e4f186db0d25278e5b786d716d923d636e8d1c91e3326c61a8c4691ab1914b05478f8dba1b7c5c046f589da51ac93e46b59c4634aa34fc58732551a7636e86df16cd1a6610580d48d2f52442769a188d271b7c69d4691b1ee3952345c6d71a711a0e91c8e508c8f031c62b87188927124c9f046138dbe2e5a25ad805271a07ec1da44b38dbe1b5c5e344938d0e1dda248c6450d9e0c3c34d4489820a09aa242c3b308060ecc0fb83b887ff60140e74399a70a4abc366437da52243fc0ea4373a0121b321b6cbbb0db6393a01bc0371db600ec730436b8b464d8438e974686d33c94730434f80a2021a012c3cb00490d3663083378dbe1b5c5d8432383de62b2173d8a702f207bc31b42d58c9a0102135d80f0675099e1ff849c82ef53d4ac3416f82de0f7c1ec8cb282df30bc1e98c408293580428840419d46149201ec491343100960128041007a0d2c9cb93790926516a01ec04127ae) (q (ReplayFast.packedGroup 6 0x5afa248c49118ae1e22430c3c70eaa227c40787fd0dae4bac52392af23ee0f7c9bc44918d8a3a7220ccab3010d08061e3910b01a60dcccb38419040201bc97b437382a25c6a100c0d332ce442c1e38755113e08040ea81cf014a06849dd849106e6117cc4e93170dc640240fc939f0332528c4308f3115fa47024abc86723821b7c5a3928f12ae2d6a430c8670dae34a2248c3c7221608040e7971b03aa034c3aa889f10ce203ccb3874d0e960dcc22f989d09223a6cd0c80d9308112460d085250dae06bc52392af242e34a21b9c2010b4e034a100d10b18b2034ccb38147027e05442928b4f0402117c2cf837309da666474d43738a4a0f1c7fa8373018a03640438497202d0dce1e391bf03a24534c4e83728403442c62c80d332ce054409f8033169e3f3c292814729a610645b1871d0b0218442598d95040206fc2898c1b10c2259426184909b2b0f1ccb3984103a2453441b8d95325d2d8e2d080d2969f442c62c80d332ce054409f80330a4a10642dc85810c2212cc2cf8b4f01ae036437b97e4969f442c06983c7027e0544cb3852518b200cc2dc8581096661040e8914d1b2a142c27380dd05865f54430c6e323821b5cb8a45b98e9a1d2c3aa889d1d36503c27697d509661b8c8e08c030dbe2d8a20cc0d332ce442c1e78e7d0b723bcc07c83f10c8a19848a6841903421b3c37190e5169e218419f94250dbe5902779c5b9079e034ccb3910b078e480c8e297bd1de649fc7088755113e1ff440784b32432300c36f9379251e2d6a779c1cf265a61042d145b981a6659c88583c70e9a1d2c77983ef07565c6c0e7921b035a16e21d5c13f02a21494bfe82c707563dde4ef856a9de7034c88583c724063164954849f1de60c3c8a3921b062208fc0e8824d0a0a001a779c6d10d9e1c8432695eb149939f6069996722160f1c0a39707112e107c0e7932d014a3bcc73e81ad257e1982779c3c72216034c0a381cf2436107cb838e7d035a0fbc95f97fc9cfb0f1c88580d3028e073c90d932d112e1014c2083190b4a141c36848e1810623825e1c1151c410ffe95183fe81a7442c0698bc3078e0884bb08e73844a086405783332af251b415c80dd09ce59e4be3855320025454b224bc3a216034c05798bb1786486c643c33328d92f0eab280d2975743e4d3a4b9ba43651b2598d4a30a212ace07f91b09267545436782c7006519868048456883f050cb8d40d38e9a442c1e3866101a60884bb0841f0c9619343228415110e2acc2309a6a883f0f1c1109761044a086422b9009083e3f4492684ca883f0f1c11097610432089422b900934d624cc20f93e09267088410c9347044a40241e384cb09d6139c77986c912660edc0dc807f0f79132e36982c7212a43442858b851735034e330910b078e1d3406987230c9a1914cad8b430826132c598918704dd2cc615282a7010a66ba265cb4308260f1c391904f0c9a2eac15282a7335e132c0418b3109ce37f25d5d5572fe12e6e15282a72a1e2cc25a1c3c70e46413c326864b22c2221c559805b03a92cc6288850b099a528a559c64d0c961c8cc0a91610d9614424f1c4ed2efd034e330927322160f1c44980d30352073c0938755113e215443386d71caa47dc36f8b93176208545d348e1814a0ce42ad810681a723841e3910b24e619844498755113e215436f89e3018e0324052914d067202041e580d30842041c09381432436156cbea97fd0bf23ddc59882510d41278e33086df24e61d5444f8855113a652c1e3910b1126115c371900925d6278c21083cf21ca2d3c5d58bc3218a2e5a4f1d10121c61b5c273850b089639d2470c661078e278c1f881a911c1278e1e3910b2ec249cc3308893080e1d5444f889d10aa201455980c7014a453419c81d52fe206b4c0281271c425de464385f90dbe278c5a18b311ce6260473e8731067e47c490a82f706f52ace9398755113e21541e3910b0cc2224c36f8b9b17562ce45cb96df15652e6e1e3910b2ec249cc330845720121b7c3718755113a224c5aa92eb238243941e7934716c62e6c21a85be97371b24736981496c74a3c5cd44578d9e1b34162845696ab185c9089928912713b4a7495530362312c4494661a4e6442c5aa821904424e5c32296b30ea6227c5b196b30dbe291c97588550cc12d8e322872109da4d44a6a81bb300a51d428793572f352d56939910b078e2d8c90193970e421c6c32298b72d664aa43a886d1113e13b45aa4e1189da53a49cf900934312d8e88590f132c649cc1e393a5272e1c8438d864d0c8a2d8c2108e1127521b44a8b81cf33de04dc5414b63a4e61914b598751113e442c1e38b550e4213b4a6a97bb035e2d8c0558524a74b442c93983c7272e1c8432293512d661d445aa889ea73f13b40d585e496ab5acc975886710aa1b7c5aa8661a8921b5c3308e74a72f1b7c9cb4d9593e21b4c6ca86cd058614c480486f696c73ff4c5d81151c4251d48df4b5982265bfa5aacb5916b62d8c10a8b54a72f1b5c52392af12ae2f1a038d11b00e20b9436986cf0a6e60029cacaf3025e364a9c1d7931bf94de691197170b55442e899922d113e0f1c5d98333101e2bac6c691ff04a2038c88582e8a6db4af4c519152802306c4008934aa69f2abc5a58ba70d762e7a97bd2f7110d4d1ec02817306b2625a470d89706b25bfa46cc6df16a9) (ReplayFast.packedGroup 6 0x29ec7e782c709091a56248806f0e9a059c1169a6b0c8a4b6cb368d4b005a3f3c34a821b044e286c804925a8d2b19840b386390c6a1d8c34392f7256e24ca343c66107fa1a1a116c0250d2a059c2ac9143045a117c4b2489184de08fc959469582ce1564330849125b2117c40599a5338e142c39281c50396139c31a861b03fe3fa4343cadf20b5181628786cd0da6029498c4491804a08b44b243d5835a0ee2116c167045a1244c1084ed28a6131430285550aba0f5432293171c22181c80443d582ce1984c1086050aaa14fc276937b0bf21adc3a686c50eaa229441f9a190e42278c1fe83d521351816276889a898b3d5462c449182ce088c248814722de0664c5693bb03fa6a6c0e74491845a17e435b86d72f0a1d3c44f885512ad0f564658abb1676114c864422d82ce088c01286870ab25164b8380852f7e1d8ca29841f092208b435286b324264d24b6e978531c2112c3a9861b113e07e40ff87fd10aa29d473a8e6504b20f52248c4ed0c0a181c28780a501ba6a14135c7210a4a06bca6a422d82ce088c2ac97bf010a5c1c330868709221914360901531c24d248b2822d0c36112c13581ff03fa2acc6078695112112460b3822328b21d5444f8855004a38cc3b1841f2e0e514c2ac97bf010a1a1c36b8ab30896142c26884e72af616ec2488199098a049c7308e5495671d5444f88550dbe39d2262c52512664aa497b4491826e380219bcae30d99059e3a686611e4a059c3308025066e1adc2fc86b32426191426294e90dc6224c55e8491229d1316330874d004a0cdc90986450d6e17e4359994b0d4a131496c845f2c2208143a9826b113e1ff455982510cb600941ea8bdb18262f8460c8d4918552ace22f82a7055e0a1403f8a948f1313ac01944c5804a25940b3c661004a0cdc35292130c8a059c27694e927fa224c6a1830f054e233c7f3850e82cf1d343308025066e1adc2fc921302ce5c1c262865b8eee4f82262c025066e1accb08865a866f198419b84b38e9a3c921ebc26104d254bc94443d5a4960d8219bc7890cc21d34259833728821604a4484ed2bd653549a88777157a06bc3b28a83257e608cd1899df058653a4264852f33520b8c26243378cc21d544548829114e21e425986d70dbe1a4c95783371752246448d8ba7041645fc20886290c460f541eb91b492cb1b5c36f92eb1752590c5c94861859669d4cee829f053a2182259c6610e9a1ddc87987890eaa45bc25947898cc238cc3a687770f1213b44b28587262217a43b29a310a7e44fc19b44b3913a437c33084b291270f044f1872111251e26330874d0eee4f843c449658cc21d5444e90df09671b5c36f8693255e12cc19b9673173d255e36f8ba72e1a2e4a476c41f073224ca430ce8b111a3c323c4c755113e21543fe86d70dbe4bac95798a91cea25ec1af91fe8cc3009400746558be2326a265d7890e19123627584590c965bca114c5872dc108162ad91b0801f49cc265800f091a08a43599785040a1accbc28753113a437c35b85f90caa52d436e8c6f1b5e370c6cf95e7270e4c341e786e3135e335232ac6a90d6636f2102cd8d0caa1b743a9889f10aa1acc5799395040a4b1232ac6b30aa1132e110800f0d6e17e424682290d664b1c94b825126ca5e140938753113e2154afd8bf72c2a2ffa246c229349a003a114c48d001e1adc2fc877504525162246c48d001e1adcca584cb0bf202bc199957928da0ae42dc845f2cf2192427597328b7302bcabc83c71ce65fc2265c00f0d6e17e424686b32f0a484c3a9889d10be132c86b938f0b722adc60c8bd31812452c60945b9af0a1d4c44e885f23ee1b7c9a744cb8d664b5c248d2af0d6658b47a68b93025e2aba246c221091a003c35997850ea6227c42a92130d6e17e4b83822126ca059c09384911e9a2ffc9d18c088923573c9d18c84891b02bcc5d841986662e6cab243ff847e0a921d5c0db09ce03e438c4399835a04dc0e7432f878e0754c5d8137103d03e627385310a15034e360848c801f03e4893910b01a603e40578755113e21f40078219044a0cbc225845f28421074a3682db0572094406e866328e2139c31d85310d990cbe00782250432442c07c967924e261842959155065e080615c946c801f442c06980f9015e64dc1e39967275a0dccc5d813f300a080422f845d0b3e00cc29282bd34ee51b49e089390da614dc7fc9101010e420412095170cfa4494007420181a6442c07c93ad027e0f1c1b999672cf213ac01982bd190d03e607c80d322160f1c1008415328a0e64390864b2bd64bda1ccc415328a1074112822104320f1c22b866109961b2427598150caa4062100c0f9044a088410c80d3221623b4100845f08ba11940438399083a10549b0874d02f21ef4bc08d4a8733442c07c82290402034c232845d08be23b41128219027e06e48eb859f00661494a6a841516aa12cc1cc97012a7a1d1442343998a4a16e480497e48403034c2d388ed221603e41148755113e089410c80d3027e05440e2852515061444a3a851309b6139c8aa84b30ad20b0c7e792d92faa16e4371856d12ad03e693983c72216034c1b999670e9a08048b792d90afe17e443080f90832117453d92f71d660ffc1f783f107560e645aa85be87571c6c29283ab2f31106696c916f26d6106409f8525126612447598a7b09d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x47c1cf961b317240aa20acab915610cae13f84a106ea1fd41fa879d0656008c20a97de86573a1c82083ed07e6101c1958f45071a00e44ab896924be392a428d59118051fe638e88508f3b1fd41f6840706ea49dc7438f6d082a000c7e2432b9d0e41040748f6d137e61ac05d81e900f6420c3ce99930a5e14f43fc862f06551fd613f8df908421fd465e8391054a0ab4bd1818d03de05d412886a52c36384c2d197af0c221ca48418f4502962c3c6019715025e512436b8cda8feb108413f84a1050e1fd482d90411d0e3db407482f703ce26fc11281b91f322a4c06e81c5011a1454c6e8f08937f3db4743837530d63d149e781092825213e0a889268feb108425097a3031a07bc0ba811f1c2618443fa908320b641047438f991e8a07ac5878c0301d20bdc0468039025e26fc65a85210a3637423fac42103de05d408f8a2a86d700b400c826e84ff465c20383c7109e0fd41f69a6b0cca1d1c145895704fe1fd4a518eab2c620d540ea977902a2021c1b58339054261923facfc51fbe3ffc74387f501ce0cccc06909f2056145492b4fdf83b607647b697a31f311fd61e3837522165f7a13fcfff07da0fcc2038375082e410417a827f241a1fd472594a3325a6192725cfff20820bd474382a501d20c9416593f32aae3f7a427c3e934d51f8e09490e487d30a2c7ff874712ae52f4332840706ea416cd0f884f2f825e8c199980d0fc63e641f4902a8aef021ca87857690a738ec7258e53186a382c72793a710a5480e29a8616a38308e417d8ea6a2175e8c8e050fb879a43ea001c003247920b6416884896c707b4d0b467b8e92442a0b2c56f240617c40b245b58e5e56b444e885f114a2214094847b2b561b942da8b630cf52e6e1aa8b9aa4274ee4abd849b08821782908d57b318a5dcc28552038e5617c47d894dd2bdd47de310939d2b3d476e5ef820b15692bee3909007309e2becc4149db86a2276c1da4d679afe17bc6b351c58a8636da8e0c023039d46d640e850ea363603cbf55159837e0bb26a1c7471a85453e27983370995452e2259474a1d743acc205147a4e25f1c22584db22b1450ea4b80cf019a032c04c809528361d8c8e69955317d3cf62b6992a96c70f3c5b141498292158279ccea51e720b5c79e4eab80460752108c351264e4d641fb91111d560cd410851118c9606b429292890152677223cc47917892faeb678beaa2170d54c2e50f9a7e60a92878c35107da0eeccd650ed8e8e255c145806f1fce277c0198e010b45438e0dd82eca1af2f944934e9d86a63a72864cbe512ae249a862c1512ad61692846d7b52d6141ae39098831a575e8c70948e1af46178a26ec45f25b21604695828307220fcc1fa8a8b1c2642340df88e109b91a5e34b906b1cf942fe23080ab28e9428e1a982832232503cd224449887a13ac2244c3182a230c234bc69720d753540d782d4a02b1d0c428c7210e4a2142803d7a3200e39ca695d3750b0257ac09f8d2b006540062298bee9feb1b0c8ca4fe980de352c23281510b4d0dae999874712ae0a2c1b58fe70b423804bff8033086e54e2700c355022638027f3c01903121c94bff4c2798521a9c6134d95810a0a2c73a8d53067236527edc3c70442107a7e8c351264d3f3ea3a83ab27f2450a5d7d89519c6655c1e68d2902da3d5c7e787250b1254d48f9829925122eba7e7c16d1eae4d34c6a9385066d3d5e32591109de7315c9774d958c8a3652685cd0b1c865f446c24e9d84c2613273ed35129d24ff4a6a859b03f24c6273ac6c132dd39ce2c08e129317051c8b6840f1316098415d94ae9cc34d4427683369c674f443b64e11812602541e381d29c030a2cb184dbd80b209ba6cac74705161b04804869a9a93139c38c4d43ac62044cbff4d2986a667aa653c6a3228651d407c93f899370d448514ad7afaa1b4c29b8ad6990f0cec88298f097870af42654b9b8b1662925b1c2712e712d6e1418261054d01c60a383cd2cea60848b6846308b61c842c289df00e2329a5aac0a920d52d3ec7686d30de660025a3c28b02da5f14c1890ed24b25b946224afd85460a8416d484f85161d1c2109a1f2f5e213a571d2db20121a8a56fca1508ba13ac1728510957b02147ab4487a3b6121cbb84ab78b0e3f6a559c72523e5259604b98ce80bf02a4134807f08c6054402f4957805a0d4c14197fe924f249c54a48ed878259b434a92f6913713ac22c850a90c30f04476469588ba42fa343c05108d9176e3fe880f26f10806a29802524e25f1c273849104360802248c0af079a4eb45e181d086e71914804960a845b02acab84167b13a07e4302404382ce08b41e6804300de027487f92712f8e59b404c84ed1a9609840dac64d194d027603783cd32a64eb41b9813f1a964a2415e8938808708b405783cd004a059c30e94530086027410d90ff28e2080204ec0af079a4eb40e897f11f8a0454bbc98051fde3a1c95d8f6c808708b405783cd0596059c30e84f702fa088c20f93ad03a2045429281b50a7e15642aa855d0bf21adc43090fd0eaa384445291bf107e075c7848fc5013a176c02184ba836b0f3493897c72e8213b40da4201943653c4100422d82ce1d341169a6b25b6124434a85550aba1a1c10d862d21fe18c450d9009038e30fc14493310b451a1e248806f0cc21d341169a6b25b61a1c1e083731a96) (q (ReplayFast.packedGroup 6 0x35ec31e8d8717d21b7c5bc812910fa1fd412897a71ebe1a843318cc5067a049c225932707ee19223fac0af0e9a24e4cee82b12af269f23f7c3630e2e59223e2cd5f0dae35723e0c5af1ef11ed65e58259167d005e00b8cb686ef3ab41bb8ee284830904d0d479d8e4e44640908a168f330f7c89b473989f24484216882e8e530bd4a83460583aa074408a97788aef170c2df85872251158e93f85a48a9357ac3e045018dba319226ece851d1217347344387870e561470644c7895e4bf4a684493847e00941374479a6b21c8ccc8442b878213b44f1955318961c8487e8604884f051c313822303a910562ac95bc87eb227c44e886721be1e621e1c1e903d63d4c1c48fba875b0eb49e5439f9b7631ac1ec8d16870f56141e1432baf62315cac186f686172c5c56183d915b109fe9d9861a84f30ae417741a39cf240d42539032830b07545b181d2826760a4a5540df80323a4a03cc44709e900e636286af1f9100de011812900f23ffc1858e870ff200541ba832b0cca120c01c8e01026639c49ed96fd20ce00dc7f78f0901be13dc28087388267350c1a88e010b4243b40d1965b086e09fa01ccfff1e8a168c13c96c3026600e40c2991e86575c0c011430ba10a0dd4a5182a305423c240f0d04123da3fba099c133302e0e42099c1ef1a5500e67a28fc502520dd47438185007269543ca87970f6a1f148ec87b1113249e47b697a31f32042c94992612b6e04ca0a7cdbd054900d61788bb2804701e400a8375004619943a3967d12ae3ffc6c187f9029e38046a18351034639c40ab93db2dfa419c01a8fef1e12216427b80df2ef23a1a06fd92301be4f4c3ef41a383120c2c2d0414facfa360c9be81a3294603a4b3e8d830ff25b0c3a3814f21e6329c0288c5908d9068eb3e8d830e8e255cb3e814f0eee43cc0d19557170a51d20d1c2a51fde1a1420a9a170309008e03c8015034669ac03c80150e864054cab875d12ae1d8c0f0802329465de489197a480470e1ccab874312ae07848388e7120ce10ac7ff837500465e748e7908704224014668839120a223820f0c7430eba1d8c7f385a11fd204fcbff835106160784a5191230aee074406293ca8617401c855919d072107862b0832a834707846c181a3242641c20f0c743202a1d743b181e1294603a20f0c5a31e8a09e49b781e12d860e44820830b0925008e3a189571b7a0a94342908d004615249214387a3661274b2880db01b21004846427f8c22420c80b8b0f0ac6353a0d1d37d1e8a31545f58b2308f62c1203cc079051669accab81a30ac2005414d8299052a0f3413f838720fa2b9417896fd038a044ccd34387802a0a2c0d1829b053209fc1418151027e277c01983872d862bec8a74387850600541459a6b03460a6c14c829504fe04fc0a88033073e0fd454a874325060e1ccd343f5879a0714178427f879a09fc0f0904084ff0f349b7937d0ac218447eb41a3851669accab8299052a0b6a03ccbb3051669ac03c995681d31d8c7fe81d303da5cd203cc28b34d61d0c141801505360a6414a827f0eba3fbc74390410ec603a401d921103c2575c738979d342201e4beb98090f2a0c3c8b081bf0f8a0e741c48f9903463db20f0cf4526de09e47b689bf03c2075c0ed81e71f323f1482d81b12ba50fa61f485430a8a2ec21f4d731170d0e7e30885611e6d0e3e29886f684ff09fc5d9432baee6405a13fc2831fd1053e6858738823f04a48424015a4e6000e13f8df906ea000c08f8015024e5de41aa8119022604547b68f99029e0e441cb83f50e52384c3088d83210604a4601908523f6131cc2c8162829f0a5c14d8a93210a04a47098d82802b09fc6fc811f1e8a000c03f814f002a0ccc151816b2109053e13c87472a220a2c1f48957152e0fd483592e0802b09fc6fc811f1e8a000c039814f0ff200546fc83f504f2020c1f980dd20d601fc203832b02524214150951b098e619400391130a6e1782195c2791cc22e6213cc61121062c3c601812f196a3764be78dde802b1fe421083911fca080c0ac97a303de384c00a86111b061ca484181290e9e2c3c45387c30315053e13f8df91e8a000c03f8283050e0a6c14990850252053c1f68383071649dc6c192df04f215aa0a7cfef2082101c1ba905b08420bdc8f88f090376586c7cc839f20560b2416d8b98823f09fc001811f029e0ccc14b87f90656104c1c8432baf460634c5d880b30a1053e13f800306561fe40a7807f071e2d6c493438f865609fc0018df90ff2053c1538251023e1fbc1fa8023024e4324394838f0c2229ac094875110a24222195c27f0656000a1c7c4dd17650cae141807f124d047e03f94f705061fe42d1400384fe12840018747051639d4360895706660aac6de8426800709fc250840706ea0cac199811f071e3a1c213847907ea105c0118fc500063db223cc3c707225e8c0c68b58884f3a1cc2f84071e8a00e421384171f8a06147ef920a884f3ffc1ba839120b65e8c7cc8427252640ac7e2980d03de4a9a1c7c11f065609fc3fc85a308260ce419983912f4606341e3815103a2202c058411f86560ccc13f8df905320a4408f8127071e42147f7812910a611e412c8c26871f047c141884f04fd047e195829105320cc4199827f1bf2101c1ba90851fde3d140948415030a61ac20b82192f460e3c0ba905b1f32) (ReplayFast.packedGroup 6 0x39c9d48665053202c482b906f1ff63fb40ee851701de64fa14cd1130b6d039e04282a300fa00e419983390662039c0b5c539016207fcca5909e816314e411083c726aa10948578a0b03f23244058928d0a15039e83790750dfe41da05ec331067200e403d809308e60014743829701770a74003409384424ea433298b3106a210c05d8a0f012616da05dd3a90a7a147c2188221078e109496d900925ba137c0fc84f7192267bca0140b5844214e405d407b807241ea002c03920f605f4110816b01ce01ec3cd87d5080e0014109861d041e02f40ec81dd0f2e1e7c3ca882b23b220cc05a8333053210c423f85a90c22172427042998c3a01cc14c83c306ea089430c853920ae3e4c1c4838d024662dc7fd927920490a662dd906f00e613ec78e87cd1f41001611080391f8205f4110816b01ce01ec3cb879f070613ec00282990a7a427c0498ece853308847e5400582fa08840b580e700f61e5c3cf838309f600147df8ecf0a72024c84f400582fa01ec3ca8833044210c400284ad1f5e0a647e443c3a5aa598a1c1c2211f8502d611080b482d701cc11094f481cf039c0758fc28073088404c8535213e07f401c80b580e6067201cc221078e026429a909f03f207fc2129355192227c4199833923a60094ac981fd02fa00e405a816b010a0a741c1909720263dd47d3923b1fed0e0e7f7895b179e075c2a587b518b5075e655800f193d05ae11080990a6a02eea7a909e816b0a5c0ce409f8b92184201cc2211aa65f6414880391cdd01b604a80cf106e159a01cc221078e05f4203828b0c5e012401c806d26aa28e4212833305321dcc04f816b1d15027e0be950b24a2075c0ee81df1eca417482f816d0c3214e429784d30d5d01b601c840702fa0884317804905060a2c128838b34de0e0c0ca8127026e050c0a3806d0532536404f950b252a3dc47ac861d329604a424699ab10a5027e203817d044218bc024803905160a0cd37819500da0a64a6c8147028604dc093838307163a2cca581290cbe123432596ef24e6214a036c37500da39ec73380ed03b6083c3e987d10f721e7c8ee92351cd206fc72e406daa1649447b080bb03b247c47a881bf1d5900e6203817d044218bc024828305160dd47358039013e69bc0ca8f53024e04dc0a18147016a3edcc72806d0f2e043c3cf8f81246a06fc76740b5813e0e0c145828334de0e2c1e78221053253647e4994b0252197c246864b2dde49ccd4a409f84420f1c51c842506660a643b9816b1f9100e6143828b04420f1c0eb83c31f8e027c9aa8a3907ba109414c8773215e00e429c852f09a5027e0be80b500ea1e5c3cf822107863f1c0eb828305160dd41f69a6f032a3d4c09b92811f0206fc8df85dd1d9e027c7e0462f9f7a3a0401d950b24a23d9c0ee838920a907ee84f81fa891b00cc54b977688af08941c8984f343e30e2112c45706a2657ca5e8025275e0b14163961b07da43c40d4884f044a123400a82211fb62d0c44386cd071e226c357448d8d5e2a2c24691610a1d0896427961b035a115c1a8995f297a00949d782c5058e0fb487884070c9228e42108015044a06ec3a48c050a1e14441c7855321ce1b143174649909e115c1dd8351004a4ebc16383ed10ae4d6c3a4841d16863ca4324872690af213c22b835132be52f401293af058a0b1c1f690f1002a08847ed8b43110e1b341c7889b2005213ec8c8bb28c5f417c8458f0d208a67147f84457ac36521c3ba9517275e1b2416283ed073a115c21089c70c5d0b5e7f9904705ae3c3a317c375210e18bc84186f120b5115eb0d81a906a2657c9d786c90d96646419c845717651bc6182852924d21d9c378482f866e1782324d71b0156433c28840d581aa36142fc80250c911fd68b4922281ab1fd44df8d73105e2ba4a308d09041623e406a8d7b13de213c44c8cc504a209645bc885192720aec7f440d59aaa26fc6b9882f15d25184684820b11f2361c42880d5129e14fc8a397c709da35aa417cd7b105e215ca308d0890af361c42889bf1ae623843e2921f117620a445a87fd12aa31746bd885717d25884a3b8b7890af23843e289bf1ae6361c4f79181028a4e64662968f09fa3554101885691c323e44a7895518ba50546848d8710a20094a0d967d17d24654470833f15fa63048dd89ca92ab35ec4f7919712d21f1462286dd12aa2ebc6a64969a32e34246c389bf1ae621446bd89ef243e22ec36e88291a9a103410188571aaa262c4a748579b0e21444df8d731af6215c36f812712d122666c389bf1ae6214420687ff10421c441a090df198a487c3b687c50bd217bc44c4a2582b650fc4e588090bd22094ae6863693c71afcbfa49bfb0f6253a428c851129d23a62ba85f725f121466c388e918ba0f6442848e9879e23a46628d7b1fa225524b4d3ad16f123a66c383d3232e3422470c5e91b0e1dc46b985f10bde1f146b587410b0e16f49c285e091334fac6b5437b8e6e0decbdb918290b30cfc1ec970a909f361c1a083d304165c2c097884f1aa921461e791e11a111fbe3fe88550fdd213eb8484fd024e4d843e244fd89fa5f723fac02517d119266c38d7b0e5604a43a8889f0fea3604324882f8dba35323fac1291b0e1cac3a8889f1af62fa436f8b7913de19144748d4d015e1fd412897a70d4233140938fd1350669d451293ac8c93))) (q (ReplayFast.packedGroup 6 0xf6c1148c1287b715c41fa433182d2307c00781290eaa227c42a86dd17ee39942c3864504db4a1c6154169a36e307c4a98c2b02d2306413683c7001e0894094922d079222744538c1321be21e40c391d126fe1b7c29f86e304062cd434a966d119a69dc9d68115305d09b66158169183e1d343bb90f325d505a660f8953008605a497d845d066105a64a9874d24e605a41e48c13245a227442f90df183e010c5f08c0904da0f6c2fb855917b648641e788ec87931604269929f2bd61492136cc0917d22f8439583db23422f6c612835105161d1c60481290e9e30ac7ad889c82d330a40948043183d057626984ed0a1e5f1c37a80ab0a4a2a0c16193fc817702ec41986d704da10640b4815d004a2f44a1d822f824e577a0aec8330176106436b81290eaa227c42a8169044a172c0ae8e3d045e305c6ff8ced1f62049c421415d906602ec20c81290b96089436b8755113e203c0ae8e0d19c2115c52183c888af1cac7b943c98bd20e1c9a884ed0e42163436985e507920ac40d09325180d057641980bb083204a42e586d70eaa227c42a81692a4e44ec225845702ba0e1a22bc0bb024e571c91741698176106413688330dae372cae78de70b9605a43da44198dae09b405d8833083231d464091b9024e115a20cc0bb0dae106468f8de710560f3c7e88cfc883304a436b8025017620cc22b81272876106222bc0af079a1d346ba44498bee34b2136c45701761b5c01280af0e621d4c44f885510ce11245fe883504d911263988753115220a444f880f0ffa02bc7a6922128ee049c12885ab33ba32ea136cc071822452c89d422f828208bc1e287b514ce37fc89d8fb10896049ccea935f04ca09b4392872308923d8a22bc0bb06ea05944194419aa4e301a0b2c3c5044202bc20c81d081771b5c36d891512262e440128b33017605945ce856f08ae2d248d392211e9a2ef411b8131025627ac12f842f25fd115e36d86d7025249cc5de8bad02d317c441641658dae1b6c41980bb04420f1c0128b3317222ef4395927302ca2d24112816d08ae1d4c5ae83cf0bb6227a0b2c72b28761d4c093889f039e203c43381a1108102ee36d86d716da05945a490db115220a405d8bbc82cb1b6c36b802516662e44419874d0252213c5d6943b0eaa049c453887902d20214c378b9d02ca2ef20b4c6d70db62eb44a7854b0c52080c0b4484f82521d34111943b024e4d940b4d085033e0664d358081053605a40b6874715c5210636b86db175a485ca0f8a4711262e92419c6d70db616644198025166520ce2cc883323d520dea0e847f15f24d4241ac5712eb120ce01285990dae2ff46119191113e219c42a872b12960f340578833182211fca3a86e308961e4c79e8596906748c42b897548b3320dc36b88350b3220cc420812710862c7cb218de6908767fc8c88251113e203c2d54599906e0afc36b88351086379c39589390b321b5c5148835106e0afc50a83bf015e24e4a7981d29087590ca1d8b1f024e21fc8c88b0b113e15c442a886712da165a420cf4d238649ea41bc6d70db62ea4b218b908b570f3405785ab127120d636c86d7223a2f02419cad12c86336a33bc72d110219da415c129245a22a441495f70fc51f56018801d04dd01eec92807a8fa702a417647b987a61f8a3dacddd0dae376a3cfc3d9298d12fe25f97728f3714ec29884ce8e77228c42087f087370e6c308406383d6018a382c5430a8e035232fc5c921ed192619f939322cd18be31798fb163918be3548b268acf14c42b346198b9221ba290c52109bd16ee2c396248b6f1cec1ec86e5298d11fe057947509a613b4a749a770da21c84391871b0572535423f90e705e116ae0e982b12bb111ce0d882bf08e510961a0875524f6568c21288a88b1f00945fe42dda4461fec9028341079a24e416d82b106360e9c16e81a10406233228fc3d1078513ee96f97cd0065138645a82030bb5134e0d7858f29a912b613084ca891b0f3417882e901522f0a009c0690122004a23fd7c713e61782239c8e72aa110c61a8935a884b09444148fb887bb0f34051990733050f0e1e1812724461fec3fe9205104624ac96443c3815e0f349d681d3040626821c6c3d3015e0e3441187fd101e488cadf85aa871b5fb492082030636233416d81a127790e26545822d2e810e0e54597c686734c0499383191a190cc69b088af12c10c5e28190f725a64af423398a3292a4df214ecc4f00862d4214cd2db201105ae18b90d12ff9039e6e28cd717f25ea468d40bd8ae2437444f885510ce4e8cba8913a81775dd487040b58be21c1441640b18be2493c8f140938502091c242407b984e3082036c72d216a583a01ccf39167900161988221007201ec1518297012602c4002853d27520a64965909f0e8a4d5438e97bb0c21001603d800506620ce411084a100da0a5c04980ba81630884cb34093800a128403e8331067208840368039066605aa03dc07b329602d203dc3310672088400284a129f201b6297806d26aa694a002c22106720cc400289f30a5e01b49aa91070ace0214a7a883680db07fc502944700d9001603d8005007208841998339066239ac7e18fc1010a01f415180d51f921bfc7e58093053202c47df407b800a088405e807b1d06659c05a407b817a01ec048803904420ccc19c8331010a01f414b829d01aa) (q (ReplayFast.packedGroup 6 0x50bc17882e9294602bc12290d10536249caeb977908de0464347868d00c24c5a09ec09b052e0094149827108420f3c09e898f062a045c0ab97790c0a0fbc01680f32fae683418783f10de628b20abc29302ae013449382452fad055ea519808827b049ca30813d169a2cdc5e48737156904f6a30866115a62ef45998d5b2321026e08b804d024e0a5c012829328c2475c07d9123038a0a6c429856d0e4204648678157271615fc2c183c7037208640fb8033050a0a0412280dd07720bac3cd809b048e154ccf886d481370bac09e809b059e01ec3178af111321a4416b92230682199c9554853878e0a5c0129123038a475c08b829310a606e4bbc8219005a2c8c868995b05d651847f18ad314d619845db8bbd16ba33045dc4b23a4e61ea4588d4611c262b3e3088d830cc20e1c841485385260a5c89181c5101600d2123d461181e2f143308bb883ef50a482789653299045e0268297004a1c94123811702ae0d6ca5283bb149a50cc0fb91233296249a0fbc04d022e055c210898f03ee2b3c4294b0f9bfa0ed2582da2b0bb6201a580c6d90dba327a257c7a12ee612ba561cac331452bee2ba94b895f361dc3e249958dba365a351c7470d451aae35386ab01a9228e01283ac86ff488c476418b8c5e049c012807b025e00844518b9880432654317802500f604bc574812700424b043598aa680434d84012807b067e18bc578812919061a943a9889d114e20143e1837f031609c4039802095e32be43598af125812be657c8aa702b6381a57cc6a90d5a2a9c578c15b2c512656317802500f604bc57486af024e080c0bf8af102523db49b0980502f25be40e699cf018a26542d24af1840629ac9d68b9895d3302cc7998f891471abccd288a3181663e402186ad1bc118be3178b2116321acc3484ae38afe685256cc05d22ed2b5690e88ec95a72d243308b4c958700b4013840f01bd2ae60128604956f06b450a85252032572c3674ab5867e49b48b340238e9a62540114a9395262b42558c711152b04a43a84a938dae2b4a3e2c7c501a92a0e29e839a91cf0f042c0934b0362224c47396ec89fb082c27e4a438e625b5a3b9c7710ee51a56caf86948fa70f343e94a2b8e5e580a50ec3cd16a9282e3228f5687330f041cc4a058c9a326a4f9c3cd19e510ae2158892827b320c09e43ad801e30a20fbc1f707591bce379925a93df13ac74a49eb8c8a38ba4f2c0971db526ce2508d2289c7138c5d940e58d52039209cc9b3027110f6325843c85ab191416a49dd915a1c5cb9e49bf89ee03542b0854720fd261609797088f8b1b5c3e2494f825248b23e2c7c51a0a261462d89dd130a316c4a789bf1985253e6bf872b01aa261462d81290ea2227c40787c51a0a05045f397a7129e46a24eed1971af926163e28d0506ea17e4a308d7c929f049c128894f0b5626123e2c9eb1ae227746bf8c5b13ca03540128be713de1f1450286db13e62dda502c5e927d6359a4f9c0d529925c4418d825105b626124f7c3d90e6e17c4a648709299927ae4ee85f91afa279406a86db16ee0efc9eb49e5998635fc1e980d5129e26141e1802517cd27760128be71afe03544a7898513ba274c66149dd93ca08424e9c3d3078526fe06a8351137e35fc094872b0ea2227486f83cf21ca55b43718d790db625345bb49bfa64e253a482c80f12092686d3a829f33b9262e64a8e4107b234ca41ac85510ce20d24b6da3711d925a607691c092c3306436b8c1692ab0efc98049538afe435a495c763190d244e1ef971e91f3149cb4048ed99da238636b8cee8ee71dcc47848d59cb60f4c6a248cd95622cdc0978b94914704a4c7c489996c2026c6728ad502b630f2443c0dd1516020c4ee4881aaf21dda42bcb1116022bc458d9263163d214ea5191233175213ec50965a9087645c55a4841a8ea16049ba81bf29a920de1128660905b1ccca63472d8582595237ac66d13a51a566fe9814856f0adc1c4459da4360bb22c6c48f0e8a2914b534457a9a65be4b7d44198c1a4faa1fad00912990fbec2886048663528c302426d841a287431442298b9a452431040bd87760adc1f783b6801f02f460f800f181205a45ff90dd113e2154b068bf7227613b4225967925d502f660f800f181205a45ff90dd113e2154b068bf718261b7c05e8b34801f307c1148c1904da0cc406a800f184a583c60f8229183209b419880d502d22ffc0078c250c7a227c36e8bf718561564454882910ce215444e872d26f6304c732857108961e2c19e850b09b64c6c2e781a10bd218d49b3820317c25fb436f8bdb26b22cd2198c16917fe114c3aa889f10aa1b74732937b17ed003e1368c1f0d8230ac916889d1d3e235486f8bd3001e1b8cae18be084db307c0948043236d08a6114816917fe307c612960f0dba227c4538bf710aa21e413681270b3a2adc72a426d983e1b745fb8c252c1e227c43388550dbe2cd461583cd02d209b42258e650b0e20da136c16906622ffa114cc1f04522f8413686a5025257d446a8bd30dc64384615426d82d2307c36e875517ee227c42a864507ea112c732858704d90fd60b48bff183e1d544538879113e215436e8bf707ea591c229856d2dc239921facc1f0dba2fdc0218e9f01a90cc641a80af28ea304a114cc1f001e04a436e875517ee0cc422588a710f205a45ff86451856) (ReplayFast.packedGroup 6 0xbac18a833912c22f34b398bf08673198423983cd0eaa22a4414889f00860ce4ad191ff067a31942d98c66867338d4021866104a2195c071923306360cf43c69763112a317c2b78c62862b0f3471a880f0ffa010c330831502de1b5c8729219265e102c37185e9040603b418d9a7706a62c5460197a723fa56da18acc7317f63364ba2961e85d72e2c5c08b412ce62df2072c6dd0cc2010c36f82eb1a3a34545b38c41004e343c8c8889d21be0c54659816f254a61a42fa80e5004a2f72072d191113a201444f880f01ca4b24cff927b21ca5b1c11c82ff0cae194408687ca862b0f342398d130bde0f6c391973a85d7010c36f82eb062a45bc015917d154a2e2c5a093611656049c42c431585d6128402186df062a44cc330804306720d546c88c630d52583c1ec889f2432203c2f485ef1b1611cc9c891ab19950d5602186612322227c44e88a710ce437c43c835518da259c4b586a907de319c2f791d1283e061c9bf9a432ade1bb40f1884c87df4644454882908e605bc61790e511625fb492086e30bd2080c18d837fb4ee0d4a1aad0e10dc669dc8c8889d21be556c2fa85e9114e21e4ab483d930d222a441480430dae4f8c136976304060c6c17c835313fe27f48e44353879a12348c384ca86732e2c5c18b41245a0f6444f88b1101e17a42f78b7f0b0e4d2c9c891ab16a50c5632282eb00861b5c8998aeb1b260f648c883db116236a42f485ba860b1acc45142f186960ce2175c04332190b7e0218bb285af1adc8f242cfa45a229c43c85f12cd6227442f884924320c1439585b1145646848a084750a450abe6188f550362279453d83b88513239c9ba41578a16144c05581188273210c9118a92823b0dfc4b04107886e596a073d4f90f8900ae2bf85a30272034c015802701ce01fc0a983cd0afe43142d0813f05aa041ccb18745023a62848408e768273009c03f9a6a823b034c1e6857f0e8a3acc08e835a820f32c4d35829d0e8a213a015c57f0b4204fc03f83cd01ce43148b7802701a60a24a768fad005629d40ab92a307e2511cc29904e805715fc2d0916f218a041c09f802b086e4bc438f87450ca62c3c36285bf0a5e04e2144c3cd003e055c21b92f10e3e625c850938c83ef02bc0a49270820f448c04380f303a101fe97d916f26c2034c2bf8741342a10dc09f946122fa0f3407390c5004e43cc3b8910300fe055c12e940f1272213a073d16f01a615fc04a980526c2054409f81bf01ce1d0497d85c3086e00cc12e8106827b167421041398f421f12073c1f726c204fc04a81510a4a054c0dc916f01a6601497d860901ce0afc15e835b006604f409c972b1da5039e8b780d3300a4d840dc8609224e04fc04a81510a4a0f340df80270afe0bb436997d5301e293449a95cb31b2182c07341f7a6c204fc04a81510a4a45bc0699805004e15fc0fb86d32a2e24d20fbc3cd0eca1ddc9b081b901a6486cab241b582a204fc0df824700fd047688c81b4812f0c9489687dc804f034c8b792fb08c6025cb53858d005a009c08e8f4a812f07dc97d846308b64b642bf85a3027e025c4a980cd04c239da123d25505e107de0fb83cd26c24bec231845b25b204fc16a809712a60af4d3b80cd0da614dc8809159304907de792916f01a60f342bf874126c2685424581f704c2503c174910134ed07de1e6916f25f6116c231946101a65e1c6a58029004e01fa0b8c031019b19340b840978052025c066944113d6045a0e2c097022d05c615e811682af00cc53d98e6823f04fc0194107a81e4b92069c57f004a01841a9835526c222bc0698099103a00cc21f98d72949034e01280610e460d4c1aa9361115e04f41a88749079a15fc36686d3012e0ae40198157086e116ca3985c30a7a05c41c293190146039caaf87230d9a1b4c98c82b105be034a073c603151d034e128853d0ac247340dc810708420a843af8351023e039c069905a82af055c03087230da6025c457835306aa00ccc689833092a0cda0abc8af00c20d5401293610afe529209ec1190da6025c019845d2cf1046604c8788822f1b3cc8d86d281a71b74623406180c24d8203fd6a300650186a41813f02a20b5201fc2a7055e00e601c83c700c20a5c012803f051201fc2d3811708426184996833101a6221a08bc0fb1c22086437980dc81a72a2c069407f807e01fc07d80390512045c3798c04822f00fc030807f00720a241e381d304321bcc510407f80a2132401c8285051200fc1e38061052e1084cb0807f2946116401981cf265a06b4202407f80c20f1c0ea403f80720f1c0308297004a0a4c14d8289050a00fc08b985100fe19847a29809155a634c5994117a83a026a03fd46130a2602408b403f92ca49cca3082e905e2012ca51803f159e49cc96f807f084208640dd8b1080ff4cb490d8e12807f00fc3a29418807f1d1403f8083124e123c93e803334e2162c5228e2b099d00e61e3829705264344174829b00c2518401c8f450042421201cc29b21a2018414b8025052651842038039007e669408c8f471e863cfc79d82cd34bd04660c588cd1fe24114166902e807f528c357803e80730a6c8688061052e0a4ca30840730a200e40c5803f859e3c34822902f007e0bcc45940398072697c7a34117919a3d1204dc5a700a253da030c3c7052e026c08b804d004a0a4c2148775027a)))) (q (q (ReplayFast.packedGroup 6 0x4c6426541a3815e0234048808f034608ac29186d9136e2864256c993095a27fa291c08d0122023c4e78a9f1352296c256d15b26e51116046808f240a11144e08a6126e62672222d20510ca0234048808f0ba617549a289b08457280436c8a6c8347033405481ad05aa6642066c0cd2a2e02a4256822b019a06ec0df80af088a068c237ca9f0db228620d1d51700f202340d189c9134a295452083d32e3d01e60db85c50e8254042e3807901b254620d1c1b70b8a0b94a8b89f1011e11bc53b873f0c8a2d3c3ce8f7d034511be399808d011e11bc36e85f1136e0e944c94445815e05c40df80a3015202240d481ad07ea275c8a9924d26563f44222850193921b744db4445888a2a7c277c6d71519111622284cd8dba1b5c5084445811a25f4513972714a908ae057990e819b02bc0448111019a643a088c0a3015202bc23981a9035a0afc07183f502e20b548d840cd811243cca8b89f10376028c05480af079a023c2808111099a595c92280cd099600cc2e281b709ea045c87480db0a6e1914ace984f0d8629dc147901104563ecc30f90368223545c017864b087a13cc2778445237e0444364843d088a567432586c31aa227ba280d0f3015202bc280802f0c9613cc2778445087e46fc08882e10d92354429187570e8628fa291c02514ee13cc0db802f237e207cc4e8089087e1114a8b89f10ad6171c237993d006e0e448b1829b090211ecd4c822b20e512064ec8481137d044606b97d52ffa1cfc08886bf2595140604490f3313a545c0dd81bf015202bc1e684cd2cae033426580330b8a06dc08b90e90e36171c04781a2819b028c05780cd34ee06ac2788299220113360dd80a9079a0af417086cb006643a409087270eae1d0c39f8a3e83470664a5181a3090240e208dd87b023511be52086d7149110567728f2f0ce23c7a08dc3bd004a046a133c08b011e3bba08dc41504ce46f43b893d70a02155c29186370a8207040fc811b08de13343f987590c361c6c2ee9a1882370f0408d81b70fce689a2a0c7710c6e0f048de854103966144948938100320074237858b03fa689c3f399f48b1702340488fa488df065c798846e8a8329dc046808b011e3aec762830f0d923ae476686710cd63b0c2618eca8a47155c04493d70ee20234045808f0c5a4c140de8a1b1d923aec7628311060e1b247608ebd1d9a1d9c4928a9f06422752280d3d7078229dc3b8808d0116023cc018633350e089c98281bd1d763b1498c830f1d9a3ae43388ec32af61f9c2e2441585f61dc41339459044e1564d43897f1ab246f453b808d0116023c9eb9305037a071c23784151d763a9498c812f1d9a28dc3728a2e84cf099c17d4495abd224a2133c26727ad10a624a891484cf0f0413394972aba17a4aac8429091f1b6c36f8a7c8853023404788f7121623cc477873d074a2492202c8ef0e6e0e92133c3c1091e0f04046808f04ce10143f3877126c24bec0e381cb038218e487b8ec484cf0f042148267011a024448588f32a9e0fa4409812710d64df448693771249099e2808a69078226444cd808d011629dc133847b1e3a070c7d04501811a023cac08259092b1b6c53e448f891e0bee17d88ea891f11bc09783e911e61b6c4d4446f918a1b6c4724429811a023c202c907132e560412c8a2687e36a0c15f938287d34d74aa743bda8c20d1e54286d715310bee36d895085d7082c9bf415f8dba1b7c33082eb055e010c1de8b7516ce2d045c08b830e621d4444f889d114e203c402887902be0bec2f4954316fe17ac5be916f154a0fa49a042fb8dbe010c1de82af16ea2d045c0873107d244fa0afc73111f62e0c5b38b5322ae5f0caf483d12bca0d1c11c9a7905f60764a47820d0fda3a9c0af8541227d0fbe1ed989d142e67721edc2bf11be11e4ae586d0877b43cc330976c862b1c842c285810b0605c488d8a1d00650bae36e82af0bf20c5417580430cc21b7c35b950508a61d543898571113e22a436b887d101e20a4331825118de36a45c38473079a56a466a435597ae2cac2398bf2862b1b7402186d71b250bae0218661304d0abe33082af0086609a157c0e500860d542808355008619841758315055e0f04c1e837118d2010c03886dd18ce2b0410589ac86e3010c6b4435580860d543c783db01ca0ef49dd8315035a0d5433082eb055e0f04c1e804300e20afc1b889610dba3694577857502b6469c910863b0cb20944a4c8f6687b70d540728043333d0ef636e83550cc20bac18a83c1307a039402186df1702366c03882bf26b22bbc1db833d2cd10d5633082eb062a0d5436e866105d60c541e0983d01ca010c36f83bd16fa01c4576820b2bc2368a1dec31503421b7433082eb055e010c86e9321113a437cb398daa86ab0f04c1e8355058e249c0a88be508c61c94b3a96aa86ab0f041dc83550e4a2f921aac3c107720d5c49342af878260f415743158dba0c5219cc15b068d0c5617580e500861b7c19c83151b3627ec6328b7d199a01c41e8948f15d90c5602182eb0dbe1b5c5c38cd518de36bc509807106290ce617580e500861b7cca586b3170601c46cf8cd518de36bc18ad41115e50bae072804305d61acc36e8d9f00861acc1de8d9285d71b7401280e500861d5444f885505d631cc6cb8bfb1b460cfc4bd913a85d7010c3aa889f115220a436f889d21be) (q (ReplayFast.packedGroup 6 0x130c20a8a7683471b2c00e86c9061e060c14882b3034e07e424481a283f3007406a81ab1836148c0db8a770dca13ba0dbc73f2ae5068e29586cb0d920c3ca8c81a30e7e1a6c35e83493171068ea8c86cb2bba1b240d194e9036e4f2c393874103f255ec18841a394ee546406a86cb2bba0c3c04590ad05920ec401687410e86068c0bd86e513aa24944c4832106ee412a0d3c2b305221b2c00e818301aa0bbcc0686850496546439387410e7e068c53b86e5034d0bbe00e95dd01160bbc77d8f170e0601fa177c08b1df23c543b3807f13aa0c8449242b385221b2c00e818313e2035446782b305dd0cd60dd81bf0f9a0664c2894e9036d0bbe0dd8fd32d421c0c291807f03564d0c7e642b38c3e41f2148c01d0d92060c06a8291037627c47ec861f21810a46364808b1e5509ee06394e9203d069e36d892483472a7c2f88a48830701e43648079003a0234045808f0d96060c7648fab034627c47d488cf1f1a1c0c54f8523139e26a49c883a50e6a29220c1c1a703050996282938084bb4b34335827a834f023404589f11d8d060e04681831f4d068e00e80d4830701e4365801d01aa060c54f85230be24e4452441838a8e1b6c47f892529d217bc48640d592221b6c53640cd91ee1b6c4e74079811e02347c2401d819a022c0488f230306099400e80cd0116035406d80d90a6e14cc20081a305de06dc9e5951909ce1b2c39380790e861cfc1888a7721a20cd420a40d58306099400e80cd01aa068c566808b011e02245818ee9052224e4a3694f1034e0972148c08f01162b340db8ea91de2171403c8eeb0b5e0a4212ec4eb2511068e0668acd04ca0f340d1924505d9068e04580cd011e060c1328ee905662a3436b807e81ab060c132801d019a022c36480d50e821d0c39f83fd14ee55ec86882ef082a06dc1e540d584ca007406a82ef27965464a6b40d58306099436480cd079a0224046808b34ee1b2c0d19515307e03547648ecd03a63b043b3812700d6097206ac3cd2a2a69dc132801d019a022404581b703da069c0ea836f0066049cc748a1d0286097406a84450ff6260409c43cb866a0c420d1c18304ca0074066808b0b8a21bc27a802f05de06dc40f807906220cd478d83cb0346270a1e5c44510e618841e584ff14310f2e2568522866b0a4404581f91e4216bc75a431181163c647888eaf0b5e28f452785ef14750bbe066808d01163afa0fcc767052229cc2f58a60830700740669115030603640fc81f303fa3b1448f97db0c21060e00e80cd2406060a159c08b011e3bd477887671dd10996066826501120afcd419111159909960449a75057e2b340d494f0803b11cc00e425d93620fa44ac401d803a03341e680890122022c04784ed08fe143c77683132cfa0e3a03fc07f139d007606683cd011a022c0478501003a3aecc1f8ec100fe1b642ce407f953e0f4c4d4401d80fe00720d1ca7307a623b203fc5dd019a060a00ec01d019a022403f927d0572099a00ec01d0b3601fe06480c7035e01fc066808904ca1784279825d03460af415981b9066a0d4a159c4f301124a241ee41a3879a0bbc17681a3030909762f084f3079a0f2c0a184cb048e0af4d3b910104ba0bba132c0cd04c90a464de8a4f07a6266a00ec0cd003a09962ef81838116539a00ec089019a099400e81ab079a060c0a182b305221b3c36682b909e20f2a148c3cd0116023c3228a7706220bbc176850d1dd63bd414886711dc10c46048808b0d963c12159c0910116023c14c82b31dda1b1c41742b389e21b2488082ec84cb06bc0d583cd05aa06d40198247057a69dcc0782992ff906d60d782d5035600c46c4914e830706bc0d5807f019a0f340448d2b0462075455c818327b6461c0d182650e1a11f42798a8283070224048808b04f203742788eb11da2397c0c18bc083471a249ed407f819a0f34044807f0b0245b40d181ab035e0acc2f084f309e206d42c0807f22da0acc2f083cd034606bc06383110b4a06141ee8247142d0c462c085e109e60f340a8870d05aa0af417797fd04bb1cfc12e41b5879a08c406e81d502a206d416a980e85670f340d181af035616042cd82b3073614f41189a7703aa054423e41a383a2548c0f98e7281ab0234048808f1386294c47687b52b6a4dca066c0cd015e03540d1846f0622121c256c08d0122023c36c84ad136d0c461e680cd01aa068c05180a9015e0c44243c6d914010c46044808d011e4d6423c82bf0e460d644f897d51f0e0edc56b8a0f1efe187c7c441a3811a024453689cf153e296c29185d30bde21ac45c955b13060d449ac40d5819a02bc0d185570b1a273c5088a9f090e03542a18311079e0f641e98983295a26a2243c0cd034602bc2ab858d153e273c05180a901120234047847313524dcc409881510f222ecbee8a492722183430785e901ba68b495288e5130605b42434311815e155c05180a9011a02440478fa31f0e3e7c17282e1062216ec068853503fe42ba2c6c0a3015e02340478473045616342d98f871f3e0b9417083110b77611c24645b381120234047854b0a8e276450c899326e6205445d97dd2ada27e453b860f0d7a0dca2c6c0af0b1a151c2ceca1907a6264a2c6c08d1f2d155e4f88d5710351506012893084571b644db41a3815e08aa066c0cd034606ac0d780a301520b5436686d3057a) (ReplayFast.packedGroup 6 0x24416182512ba20d82164c1f9019a22a4414808b011e0b241778291004a068c15f8311815e3b9a148c25106220094148431190fe13b440787fd10fa00041ae83610386010c38a96790252424a177c091011a219c98d880f0032101c1774307aa9e11cc4c942c981220234433931b101e006420382c905df27fc23989932a9e009449b42c981220234433931b05662954161802503050b0e000801906ba068c91c80428567024404584ed015e3c12148c0011292046e36b800e819b10a406684290dbe23fc08d8091011a219c98d890d101e553c21588f283f31b740fc827b8dc22452133c019080e29542398025038507e60fc802512910996496937312b107e65138091011a219c98d880f0032101c1ae8a5508e6070a066c6df120d01e600c8407057e26bc2398078803307e400080cd003229f4330894f153d07e600080cd03f21d4a115c025125107e636b80010e562a320dbc08d012217544bb40cd8032227c40780cd036d070eaaa89488347219c407808d0122060c0e1954f0345070e433880f132e553c0c141b780021d3453e88371352553c45141a3a63626720c1c08d0122060a066c019019a227c0d180010cc2227486f880f011225f45468731036e269415f81a7079e2eac05786d9140d069e3b5956d034d06de046808f2639069e37198ed14ed068e00086610db624520c1c93b26362502066c0190dae0332090c0d30029033644f880f004a2524aa78225134900664e78183019a273c00081a3113a437c4ea81211fa20f3c3f1956d003104860d1889f101e04820d1c001019a253c4ea40cd8a82273c06681838db623da066c35d139200044b18731139e023404886b30ea2227c4078867019a11cc4e0931b0baa26e42ba802b1379048601280cc8237009447540d5901a4902066c9312a9e263203cce5917c50156012893a809700944ac401d8dba25f2000c001068d00669588a7680030ef408d80010306033400e8019121a25dc530967d14ee296c017c3210b6d006600080cd003a03540178019024100be0d388ee80330f6404680910ba648acc34400b825e2162000c01900f20d443a1800b088e007402a800103460b1c1e0808b005e06ec784402f811200ccb8d8bb2801702440458f0500aa01e400083af03460b14066801d078202440dd8765125641647e084092079000604680911f2a068c03c83c103a6006403c83510e86111c017818300aa1b2cb288591058e0224019804b01561714cf885a9001600040468e691f26536c7cb4019834601e402a8183003a0234048808b003206b45cd8611036e1c847ca8ebf1f361b241328f9d1f2e233cb8a87031f1506de0d6808d012259443658f94805f01e402a82c706a21d0c04481b71a9600bc7bb41b7836e068c02b85a6836f01e40d193610306184402a82c506a21d0c1e08091011607540e9967d075e3c144ed8f0b072a3c0436489c72af659d40c88f0f1e0e0da4b3684632e2a1d9c2408d768347068c046809101163e540df8f04834701e402a82c706a21d0c044808b088e1b2cbd9803300a63c2202ac079003a060c012835107820ee40d687430122022c04790271dce111c44481bf037640b402a8fdd034602accf881b714ca244412c89608347023c1a887430122409c2238089140a00ca02ac08f1e7e0d443a18091204e111c0458ee7011201541328033036e08f4539896114a617dc51e983126c2236c09787b4830701e400e842b00ff01fc47f86d9123501fe36d86e1142101e6066807f0e8601e400e80910116023c0c183cf0b163c1481381bb061e3f041c984090496603481e4183811a02447ca8091011e060caee90268307024482c407f80f20074048808b011e0ff403f818311e626c44ae83d920623c4c4d4832120920c1c4614183803a048400e807900fe02340479373102a22ec0d192a50306069e36d8982834702340479373102a22ec409886b012217a40d189790ba65f744bb931112e5068e2f4808d011e4dcc40a88bb102621ac048848f1222174cb39890d2622242a03fc08d012226344ea89c312c60f7c90b8813102a21ac45d85d323064c344e085e9262226f203cc08d00fe17a40d18079034e26344b19217247e4a920d3c07f0bd2068c03c83fd2a2e02340d3895d07b23e3a0c1c08d011e10144794079834601fc2f4801d011a0094066807911e623acc9883e90406049c0e140cd803a033203cc1a3003a01e4187807f2a2e17a404681831046069c4d4832108160f3cb1d8f8b049660320c1c08d011e203c36d9373135101e603f951700f101fe0c1808f00fe40b20d3c08f011a0e9439981a683870234047891111ee23cc492820b074a231439b873511de408448541a7acfa29da0c1c183034e01fc0dd801d011e27c406a81b79f6a40a20d3c07f04cd068e00e8121924a1b6c54f407f8306577400e86c90d96068c0d380d5036e06ec46781212d3e303c03f412183861d9436486cb119e06ecaee87572d3e0cd403f988b03f2031c06b82c323a65464393812102ae5fa411541f9861e43e20dbc01d0d92068c0d380d5030657740458f191e5e3c9c03f854b0a8e1bfc3818f2d1dfa6034183868500361b0c35f9519203e1a5c4ec41a783461b2c36481830a5627c40458f2f2bba3c6400e830f03f201fc2448efd0e023cb40d3856104f615a20d3c08b036e))) (q (ReplayFast.packedGroup 6 0x43e342c380021902159c0010bfd0a4600098c680cb0004032428d80021f9213dc0010f49099e000883c84cb0004a59425d80021f6a12cc0010f4d092e000877c847300043bc422b80021eb205fc001017d07e600091f4838700043d541b780021e1a0d3c0010f01068e0009208831700048e4418398ae0e3c29892d33509048618c838e822b112469f4113b1da1a42066ccbf1a8d02e672c9992816f114480040b3844259da04bcba70dbe389a048c5ab101a4f72047c6d71749023636b808b8db62e92044c12f0fdd01860948042807f04045184039807e00ac030833308424e6c1e29435007e01e4026808913be1dd416584070b4200e47ff904100ce132417a80011f8a3f7c83e80ed239628d428a9993210500fe03083c506664e6ca1a8775004a518416584072ef2575c0898115123e43ecb5d94ed011a0054842803f007241047e28f6d20ce022c1728fff01da0eb4a9581d7205608e41bc815b0fd2385445e8dcc811b0184012939b2ef20454a76891f2bae5aec1e28331022643a40938775066651843d4908515d2108c820802500f636d483384552c0e022c72781292bf6094401f408b8e161c0483e8567210d01860308f448113098415382452cad01e6012812080c3018407994a3066610841e29435004a51841658407339e42140c5866500f2005490d803920823f148158fff01da0bcc04b4079a65a50d41b940619ffa4e6a02ac4ed271e210426985811fd6117495f8e611cfa53ec27d824b27f9014e15f864507ea0fc4bca404b824e16aa00ec4e12eb9002641a914710ea4cea000c001003a227c004801982521d52004c0550096000400c8053003a227c39887510d5a29dc3598009116a24544a696231519014e029897c80ab1b6c02540538096007444f800128fe2622025c983003a227c86d80008013014c4d8804b011e00644c490d310224544000918d003a227c3988751100e5f0c0598009016e2a34b0786b32c4244ba029c01d113e0004029922d00aa0234047801900021cac95c801d10464904380898280ab0234047801900021cac95c801d113e201c00480b9016e5f0c8c6825d2459014e00e889f000200644ae922d116a570c41197630e0226a200ec02500a6000400e82510346015403c894f152a0d4451b872f00c2293a03cc01d04a2033402a99dd01c6068c00c8407011211cc05481a70032101c239817106360efc15f80790dc60c342428723332229344b7879f146d022600c8407262501564078019011a015404484951259022602a801d04a2068c066880f0ffa0004044954f132e25748b381270386010c03fc3150b45015600e825103460334029880f0002253c54a872f00aa553c4d840559276034c49f401d80a6000402a807f0306022c00e896a81171ff404881830116587c066886703f1022e49d961f12dd01fe03f80cd057e022c0478310834f219c000870f0e6206da0c1c0530ffa00044a78a9521aa256203fc0530002015602a880f0ffa0064046807e80ab015454a4091819a0064203809108e6068c0c1880f03861b7449b954f1325060e14880cc8123024404688672636164c02987fd0002060c530961f129e25da0d1c091011a219c98d8593019a014c00c84070002069c15981a314c2253c98941a781220234433931b019a203c00c840704ce1b7449b830713fd03360d380cd0dba09ea0d3c02500a6203c00081a7045623ac48d89152a9e1accb0788f30ea229dc398872f0c8a23bcb33890a84571b6c4a8825914f9069e24780530ffa0004475961f06c22ac4477407f80fe57a4aa7822a80ff24b4b0f895c80ab203c3fe808d011e1c441d383611259014e012805500a60bea02ac07f00a6015444e90df004a0afc00c80010e9a00ac49f83ad12b21cbc0d383cf07b23f4449441f98032101c0468091005611cc49f9797128101fe0128053101e0064046808f04c9014e029835d101e070c029880f2a9e1b5c4d4405380a60b0c03f405385860d7402a808b011e014c0fc846508be2244249989d1dcd07e602a87fd00a609441b3812706c21c5c161937503f1047e27380f90d99014e02a82c30ffa047c232968300a613b40fcc867011a02440fc40538ffa1194b418867011a0244288805326ea07e60fc86df0baa243208fc05500de022402a80010586203caa7886710fa0234048808b05de1c5438b833f051a0b1c4ef811f26560d1c225845f025218941648ea506be198c76c8eb7122a295436483af0db6175c76f86f11dad0b26044828d058e4cac04680910592141c799835f1f05047e044828d058e047a146c33f0e2a0cd40448347051a047a1a3c34900010cd619f87150002022419a83470a0e4cac1468349808625f21a3c091011e3f841af8f40866b022c0478ed506be3a92146c0010252022401689990c9a0a34499827114ee1b8c33b42ef8586015404482ef13be2814000804308510bbe02a87fd20360d8a164c089058e55da161c019115220a43fe8089057e0b0c50a930b003209441b38361024e0cf499383cf2b8e1032161c019080e11cc00c8055115220a43fe82c304a248cc392833d0e460d8c6f589e085871ff443383610e2e13340fcc08d0122175452a4055901e07e406682c913ea01544cb887f0586289a02ad54f00a90b0e16481f913ea03344548829143e015443387fd011a) (q (ReplayFast.packedGroup 6 0xf34b51812f2e121b5c6758211191d097605199dc830b023c203835d0b3a0f34b51808b0046023c0c28a511bea16741e699cb161a101c64586b5067e081c0ad943f1396201c3c8880908ae17f43fe88bb104a459cae1840b081a049c13382030b4e3cc42648f74830b672c04784070b3a0f34586820b04ba0acc63e8df7067e0f6442c87ff024e094436e8d99015e061416d42b3841617c4c60850684bb023c203835d0b3a0f34b5180230115023e12e8ba7011e0976c3d808a84b316b4b8c4207867e0f6415983dd15ee081c4038823116a4d8c89e840b081a556cb3982f50be609744fb810910b9081e1ec87fd101e587c8b383df04a204ac103840b06360b6455583cd05d256a415f8a92840f0834103833f104a2084413880921be21e49b1913d2b8659ccab4830304b10f7e8b3812b2c3e011446b83d90e6e0cfcc609179274210342fa823b104a20249b182ef0ae6220c32b8b0a87bb0f6442c917f025e208486f95c30d321bec6eb42b387b229443da8b0910ee5c6409787fb0ffa192486f88232b86556c205840d0606077c29480ed0565002ece586db168a2e3c555800b17450dde71399cb06ee2e941ee8ce907a60f0ccde43dd94ae08421bbc6db1c4d0cbe19f83d92bce49aca1d94232bc24384458812b041a14a41bb42ff879e10c204bc0ab0a1d02461a0858a81170cbc04b8025065e304c0458d2f0b66297471382ff0032084444f8ceb0ffa0d041b0825101221b746d442ff8b660cbc71380433385079691688a91052227486f889f101e1eecadb998529c649043dc81e505fe03b42948ea6876f038c91483b6865f1b5cce580251822295c0458d2d07ba16cc916889d1152437c04682cd19d2084419742cd87a60b34adb43dd8b6604a43598c8d011634b41d499ca865f0f34646808b1a5a672c178950304ca3042045d9cb0ace0cbc674808b24e6389c0128c111c360d042d9854902521ae43568c8d0f8a38941ef864509e2579c13883dd1bed15262d9922d23525e9c44f812704a2203c2d599bc81170cbc04543f38de60f1c145854921d654d465e914d039e0fcc942432f8dbe0cbc2e1c6d7174d0cbe2e38567004a170c2d986612e9e0ccc012847d0b7202bc110832f1471171e2e185b30cc2006444f81290ace0094ce585c704a25e9c35081270dba333c9d6847d044216e22e3c33305b668fa2e1c5b30cc204a42b380253396250c4cf86df2f4e243c12894308acf170c19985b3106e0afca3685668b8716cc41b808a85a70b4cc6545bb87820d4429383b32ace625a16ec553325d08661e082192b75044e37186e50225024604882dc8b6738c436b8e288b5b0f643fd87fd21be208caad9671081916760468ba68b37114c3e24591913a22a486f88292bee4ec22c6c025261d162e4548829113e203cbf69241249237222b3cda70db2670a2abc6d7191d141e2838c8e8a9f03b40c5454187a6410c82986fd1e9d0e861d0922c8a471b5c70f45078dae3232282d1411a7514060128bde89f3009461144f5804a2f421dbc2bf077e0edc279c11133b9082639583d30682082423fc363063b1fec3fe90df10464a643b542098e56082402286f92762531c23f88b5063a499488f420984121c04ad742cd8e5643948d497a70f1a1ba402282cd24c913c6b638c33100e1b8c48244e98d5a13a444596c71866202438091a489d34b248c688150e0222ec9d842f396a21d341d68cf524960bcc3a68d3b075a132e5318cf485e7327c53c8d3b09d20bcc416840b0cd6132a179c72b0d4a0c6c27782f309e230cc8bc837b0a5203b40ef818a89e31a94138866b054e0944ad744efa5925ea4408825110125b2415344e98e56392432284cd22ae138615886cf0dc656bc8ea8c32899b1caca638209231a532429482350ddd0e8639586ad0e0e1be4a6393b117be312465d88b5067e203c619888b0741132e41288092d8d10b628b84f9085a153a261d61f194112b60ff8402892b292c36742ed8572603c1764459815e13a422c8510891f1cd41ef915e8913009400a40098bde0022048c1270121121e8b586fd216d12061ec833f0e6618f4a00916b116a22dc45d825b04aa19743fe8895101221ec414867522ce04349b1840d086605fc2d681db05dd00763728733003911fe1909862803b0f4c00e97a08147028c0548fd106a2149c9ac9a83035a149223ed93700f111a6cc2820308d111be2b885ef12e111a61e9937888c7540c13244558032227c3fe8331243a291a08dc02502351146cf6826e88930294b5a81d0888f0d5cb754445888a2e4c36f8de2888b1b5c84e44298dba1b646f14423a2f65d8220ad9131719022e0458096836f11a40db4409a2ae1e8c6e797c2880b009400744018636094424643f187e21d4a1fac8ed345637fa1f8c89f2c0a0cc21f4c251258d0f7636096d287971b6c0eb4395a13e07f41ca43bda36e48841d8cb0118d50e9ecb89a42874b23041b7836986d21efa1bcd7b125090dde0f4825886e72b544b04265ab86556c29483d9067e20a4401879108161034b0f913d01da077c132436f9c0e1b5c707436991fa402a0e1c0f10a36070a1a4da411a410d1e1e092f6866b348436d8b6886634bac59986db001d0c461f587e103850c362c4843f31a90c1ecca8e3c85f7236466d400180021cea177c0010f090b96000933e8593) (ReplayFast.packedGroup 6 0x4884022833f0e6254dc41495e121c20f64458942304ca5d8c89e852905f2077c337827501da07e403291a681a31ae4b65408f811605f4046cb510212227c44e88a90ffa203c40288292a9a57fc022835f011a328c94e8c36811b103420580ed0e62290cb63953703b60bd42048cdb19f20cbc87088b10a520b22045c2cb079a022c5a88109113e227445487fd101e437c40288292a9a102c128831b05d20ac49648c37134633e413284632d8e22c413b82e481170b2c084889f113a22a486f88051052022463a8a231bce0cfc9b182652ec6570caf0955b08c644f40f482770dd6153a044c85508e6002c15f857123de20d46dd8c6b073e51348d34055800a010427c8005008213d400280410e9a0424454882900aa0224bb1802516660c841d64089800a01042804055800a010428080050f8a010408488a91052227486f889f10aa5d8cae195e12ab60f6418d86e3040617a4d3b83530016163c7b58591106a4cf2020c109113a201444f87fd011e01541658089008231d49918348811304244548829113a201486f8ac511ba578c56d955b08c65b1cbb182f505c901560478109113e1ff4454882900aa2b14af18aad2c6a2b6a02ac109115220a444e8805113e1ff4020833518ea4d8ca34817f22cd01060848089113d00160458041000a0154046408f99462c7c9358de6811b2ea43308109113e02242224055a4e619840a080410e9a02343e286610116010402a800b011e04244538879113a201486f889f10ce1cc419f9537027a061434185ef01c203420c2c7fd2c3e203c71e8bad05a623b209ec7c50cc2022c02080550016023c630839d067e1cc43308109113a2014a9b88a710f2437c44f88670d0603462f7986923a2061c9bf966b07ce0f94ab4854d052202fc42591df24c2174c2e8857b09bd023e3308109113e1ff497492231e9a002c3308c93186e5a542f783bb0e2e0cf49a940558cc20104045808f0212227c3fe805524463d3461b8893176501563308109113e203c44e8041024e4dd402a83c72dda06840d88a5f0cc21d34068813d0c9e358209ec6e119a504268c88cb880ab023ca208054811f198404587751d2e67dc047889f0ffa388caff40d195a6485c5ae408f8cc21f140028e352b5a61fa046c3cb16910016046817d011619840a084070f8a0f1c110808f0b2645bc9398147039e06849dd800500160e1c30880d11ede3f1c9108f4d008a042409a87b10f6e1f4441c932104250346330874d1946075c6408c930d720b3a002c897028e49cc8b7822111264dd4c4e9337000a5ef4210408f8082198434186610f8a652c0468221078e022c0a0874d0e56023c35c86af03ae378c3b286f30ea63d34939889f114e049c71c885510ce3ff410a8863014a002c704856911260572047c08d1fb608841e38041245a227c42a886724e60d3422282150016224c262846d1f9d02365d980418116449c33083c506660104057816505b650d4123825104d20234cff808f066669d4476408f815e0f140a0808f0a7e49c4be397410872352c06f408fa322229c43c872b030e44fc314800b0bd217c410197f101a200ac670408d8cc2488465140418cc2053439583330f8a449c1e286610e9a0234ca586b90d5e38e46db8543227e061c2f49a7b001601043a293912f12183c2c3848d044244646df813c811b449c2b087c50cc248b44538879011a38e46db966b0a8669ec0158467267a4192046c7c5224e0ccc33082cb18f6023436c8dad011e1bf4826408f909264140158832811b101c0be822108423f0c81f83cf01da486487281df0dd2083c3fb8324811705043e2808b224e198460f8bd10e62308c4b091410bd217c42f78c070016161c9a8919e811705043308b330db6307a017c2e32ff900763a1875a8017022ca30801d00165d2a00ec00b01165184696400b804a002c608858d0017002c00e86df0b85002e017837501160074ce586d70dba023430e800b0cca36a452c851f015e120467586e3134226bc15f9a772a2a46540479a0d0a1a19b2005c01d0dba1b5c1e6802f06ea002c2038da914ba38b428f80af0c8a1bcc67582ed1eba0afc48f841f156d0236045801d21e61dc4291402f811600bcc4a808b001600bca4b808d0e860074ce587c51aca45bca0d816d1bae1d8c36f8453174e670c833838d141633ac1a893e91bd5023e8ca861114e1023636b801c805f155c00ed9cb005e386c04795ed0566022cb3e941b1c4e38943b1808d0b6e0074243831b32fa33a2047c2b333960f6419f94c92e220dec18d825104e20b641528ba51c4e0a9c57e99bc805f0accce583d9067e002c0458771044655742d685e922ce272c09381590331002ece5808f059600bc30e818506ee0964103800b191d096612c8185161a00bcce5833f07b22164456812726c237da12cc18506ee0f72017c08f030a0ddc1338259011e672c586808b067e0f641ef802f0ee216b45129167024e4d8436d8dfa805f38740178e1e87bf061470d8a69011509660c2837704b20f761ee8c8e84b3022c1ef8771161a0614ce582591ba90f7e0c283773396081c64543dd8db6023a133c6db191d061636f808fb396023c2ce81850056081c15982671c3e023c2ce81850056672c10386d705670ddc64642678b3a06140159737161a082cce5808f0b3a06140158207080e))))) (q (q (q (ReplayFast.packedGroup 6 0x69d41088a1504d20cb453d8954823b0474693404ba43a488c128804a823b1b5c692411787fa0e9455d88f1167617ac80840c38186202c38e90c68187047408b81350ab2030c1fe829d20b504d622f81350b4d04e62e8967b0c4504d608e938f022e4b64308812d026a04e40a9812708be047408b92d902960544157813c82a3117c09c8a6b029700c401480af07ae55e209ac3fd026904f6b0b83f08273117cc308fe8825b04b40a54135853a4172096c2af070d047608e812d08be0814c3083c1022e16949df87210b0a04d499582dd068e111c4998dfd2b9504d622f85a50e4a08141e09675045a02acb8d855303a606a46028231058a1a52096c45f30c23fa40a8845f040a61841e0811700620b741a382c7088e37f455b411d8782117ccd28559338e04fc0ab81bf088d046629c839a822f117cc309707022e3a7402f9679265604fc08c4117825a154c2ad845f30c216ec012845f25b2618400a8117025a156429f8019114e21e444f87fd0c8604e408e93410d2504b622f986125b2142c273812d2cea08142dd92710b421c8461c87f8825b009422f98610d821d1c145850b3316191427584e7022e08142dd9271045a2fb4629825108a9045e22f989530c23fa474e8a6a822b1c8455940e18a4e10c205bc159148501fe11f8116800b009402a87c501c2010c233800508a6419a002c0550086038409a87c500aa1adc08a922d113a201444f87fd01c2010c233800500fe057c30e83d9025a02dc5f790551cb25dec00785650a8a4192096c3d90e56587c8b3825b26c61e34418932e822b038402a811500861f1435b8755113e26543fe86dd18e62bd4b8c8bfa822b038400280550f8a01fc08a81270d6e010c096922d113e1ff409e91671b1904f60218aea826b1b74631412d80aa010c57587c50d6e1cc43a8889f0ffa459cba6411582be088c0be86b7022a0b2c9d699cf03422bac3988751113e2274454880f10aa437c40295e902461b74b868355001601942398cd882471b5c2a8411586e205f402186b70e621d4444e880521be22a4abe8065238d038602a815f01c2051c06840e180fe01543e286b7000a010c070922d113e227445487fd21be201442f86df0dba048c015811515d5048e36e80431ac6471c1ec922d113a201444f87fd0dbe4d8c8b38aa502fe48da08ac11526c6459c98f8064822b645c5f883390d760d52070c055008644ca03fc055000a010c47a87c500aa1adc03f80e1000a010ca4981151d1e486208ac6dd02dd03863e28055000a0d24229815f00fe010c23386dd1a3a038416b8d1081c35d7c1fe816f211d0226395873118a101fe3e280550d6e0014005807f06925c3442d88a7245a4f94628407f80aa1f1435b80050e9a01fc0a981470086038408a969b0e9e227c3fe86dd011104569da812d28a21d14d3540e180aa01fc0a380430e9a001409f87c50d6e00ac0b880e107b60fbc88b89b32f3a528c4d040e1b2960c540a8813f05aa00ac0b8815306b61c9c3a585a1103a421433e86cc81a345b421382232cea189c8bd947d0e42627402b9291039e1b4ca7b8635058e048a03fc00500aa010c068994b00fd0346021869c811331045ee962116cd0156002805501120344692802b0d250346002808918921cc43e280d11a621d4c44e805501c22b6c0a3811500160a2465d864f1a7d04562f5850481c316a40be966e81a30014044802517be01543e280d116da312469f8731138a164c69d86b9245a47fc7a4889d04ae094c093885f26c24df4692800b022a1aec2d889cd026a11d411c87ae81a301540028089189200ac1e6947d1a4a115cbb38ada8117594c8bb408981121a0c0458005004a01541ec80d101c20cfc08495e11e9a509444e88a902fe04f20c2c109113a22a409ed0df100a0192070c3d912c2579caf08c0722de476a068c08b004a022402a87310f8a03445998bb90d721d4444e88a921be118a068c61d07b21cc43e280d102d229e486d833f07b2227c44e88a90ffa437c402882904ca570caad8a432ec6103437586ed244a07a418f82c881175c74044c005004a01543e2802b079a042444f889d0ffa203c86f885f01122f446518c81193e1ae42348c3708e6002c8d0968d25623272044c055004a1f1404486b90d623944084889d1152437c1328168811301540158e35079a00140128751113e227445490df1052022c99782030112102c18d80e1027a308c2ed8cf8827b460c87285e90bee1b8c1bf800a81c3301c2ed8ce081131d4444e90df08e6002c0478c230112301a047d1ff35021e32045c055000a00941e78b5107b24c9c611872506ae0d647a483ef13c102262fb918280ab00143e28055004a05f40458349138a31245ef8d3f067e04247a6889f113a04ac09887fd101e2154402808916a232ecb6388b12086508c181823b0bd207a404740898212227486f889f01121a4a047c6e3011e3dac2fb844d05dd023e00587cb1ef627a2045c17d011625145e88c2307b2436c9f188b12086227c44e88a90bd2077c294880f21be20a4bb180ed05f20b24b3985ef180e002c9f5939111922f62045c17d0116023c084889f113a22a486f88052e3a219c42a839d0e620cfc7a692212a6e01140328de7177a04ac37082531b7610ac00585711ed611340d382d90f9221149299261263614842e840659e9a) (q (ReplayFast.packedGroup 6 0x18a4454882906ea103420882f703d606946008a3303861f841f584251329069600c88a91052104418d840d079e229c43c86290a7e68dc9bf86dd001650d4463815d199505fe1a48de7246e4dfc67e8157a7d6002a0a2d0ef02520884111916f04060f041e681c9037a051436f816f02ae2da459682fb12062e5ccff825503c905be5da896d16d5055e00c88a710f2227c42a812902ad051600c88a91052051400c88a710f2227c42a8129017a055e31494e50a7e17a49c8800b0bde3dac8d78a5e828b0cd4aa5840c817b34c44b68e3c814f113c3e240a3814e028c0a240a782de02f405381e8817b29ac05e800b1c76055c6f28e4f014634f4c9b8db882af394c0048b9881ab13b4a7486d1061e3f92053c213014634f4053912714d5029e5358e3b0016029c729802b040e310a053ca6b004a308470580a31a7a0894650833f0426449c00582bf1ca61cd471d80a70dc61b4426d8a910c7623a2053c57523c64f7c45a81a110ce491c23c40a382de055c1ae8e53080e2a1c1e080a301aa29ac01580a7173202bc48f80f7a66a074c31882230a26575c738846114f64d62051c0bd1ca6382cb43873501462eec07b876d117620a420583211c9d03de07b8e528147394c07b8e531c161cd405e96870eda22d445d87fd1052102c18d8157150e038cd3a82510146130a0abccf7080e311c1028a6a82274bb4a1f40bd94d6055c0128c21017a34f41e68e5302265d7c67b838d1731055e7298e0b02ae05fc1098cf682ff1cd405e8d3d004a30841ce83d3068206943b688b51176203c41483a3081a080c0bf41a5804a30841a080bd1a7a0f4c2e485e90bfa06ac3fe880f06c60d846e483a30216011411a81a1034a17943e487d904be0b2c2769478835717f42fd80bd1a7a0f4c30e8735004a30845408823116a1034205876b01da0be416480bf23be06ac340812f037e37920d5c5fd004a30841a080bd1a7a0f4c39a85c9034a26d42bc87f506c60ac43fd944d0f15055e70580bd1a7a00946108e3b01ee083490f85f1194222d419f98c10ffa203c1019167024e530c67b817f074502f65358b99150e086489380bd04ae08849d68127123e06ac7ed8c2119ee43cc05783c7150e055c0eb83cf1c16057413582ed19322a2cd298a3884af07a461042198282116434440bd9ca602bc8938e3b217202f210ac02d2b65084e535887f173107a65cc8a6b19ee0d0458e80af03d2488c400885b10f2084c0158de5287a50e48a5800a84272e645358e4f1c762a1c7058c3501861f142a58fe90c42193415e85eb27fa002a0f4c0af079a2c74093812f295237920abc0af0d021fd40d082b1192251b20a2d2731a79044e5cc802b01aa33dc07b8e3b078630840a297ed040e208c410800b101e437c0f440d581aa03dc71d8a870426055ca3c8e3b042603dc215800b02261034411882110ce437c3b7876d0dc61c3cb0398eb0b9d044e06a835107821d2407b8e3b080e2a1c101820b163a43bc092841f022615ac0e7844723d1055e1a8820f26b2028c00581a134ea055c8d140d59c76328406a8cf704260854c60820b1639035601280f71c76308406a85ef30d25324b8888b51176094416c880f17760f34ab140d5984216a407b8407001654b42c385e90bc6068408980d5240e1004a3c4215994245bc6f2817d0b5203dc71d839d0426460cc6088b5116e080c3fe886710120094610936322ce4f1c09391852986002a106c0f71c76382c90f88bb105208348bf8b1c841b38ec07b8e0b243e22ec41488b5101e43bc610840d0406083467b817f0f75083671d80f71c16487c45d882921de3084206820d0406102c1e082150016382c2ba8e3b243e22d443385f12e3e43340d091731c76382c90f88b910f222d442a85f11bca6a5443181310b2e18843848738842b03dc705821507f238ec90f88bb105206c449e8e73024e6a5210ac351118e625c5b2800a81ef29ac20380f7188d044e61081a10226196c67b41579046208443390df2be1044e69e80d50786481c16c8bba814f2e6469e81ad1c9e2a1c0578e5301ee0afcd3a8a1502260c6c0538c211dfe055c035898683834444cc841bf9ca616049be8e630312049c61081bf0ff6488c67b83c1036250cc2238a4c837f398c6109205037e382cbaf98250c0633dc0d0855f0f7634f20dfd37d21be1cd40e08581042a1d94a6a84ed26a218ac0df850e83830f041e381c1188e38ca10aca870b0206249be813f0a4a1cd490290df1cc630849c5821529264f9cb2e8cf70bd2179c3b481a10dc635b499242159c9e398c6109821163a16040c48a87124e085467b81b1088d085640290df0682123c65084830d225e84acf965f1a79084e30e85e90be265dc9f58e0a841f06c415f847332825e4c86c8dfc817b4f845438207015e002c10c81b1017a53b448f80dd0836139445f42078012379207bc3cf07b23f4465040a7857e2a1c20594c710461c4439b96070ffa0d8465080a70de609441a88fd101ee4b92102c3c3173107a62c394d526a206842f4963c83af049c0a389751bc9035606a87ba82ff33dc3fe9223024e0684ce7836c82df009461040a78de63f44d3a80a70a4d055e1df93ee828b080c10593ad028a64720a9c59f217505466158b29195a385c43b8df0829741a483185cd1f2104f674c84d10f8904d605782bf33ba) (ReplayFast.packedGroup 6 0x3f4415f9359079e06843f186e30da2136c98d820f0015048e00991328237046c0218013024600946c696431781048e0128011078a006444f80131b1a08841998a39079e176a08dc01322661b7400c88a91052227486f801300220b2c66494e32fda49043dc86d70a5203b40ef82f9141a062a021c1230027004c008826900863a740af87c50252006444f811b04a2513c229844b0d42049c3fe921d026e1b5c66e89ab265504de021810b0021004e0098011079a24e4a1782bd1fd1004e08d80430032227c40787fd00221d34ca5816f02fa012c49c8211034e0af436b813702863374ba0853f02be1f1408d80430032229441f889f10aa1ff409484f700220b2c229970d289e12dc25d800b04b6095444684ed035e004c1a2812b06c506be83185091e0905be008994b02de057c3e2811b0086006444f8855101e1ff43a683cd015e012c879821104f21ddc36b820134022a843158453273e39fa0b7c9470021057e0af80110e9a0f34057816f275a08846ba41a7a75a08841e680af1ae905be008811b0086006444f80af02be1d34093813702861a84128893921e6220405785590a1e5d043649a7682bf046c0218019113e00440af835102de049c350825117a905be1a883cd01860d74bb080af003222a4414889f10ce4eb40e99371034206a4005816f020210740d388f904624c6c2aa978c82df06a40d680af079a51b412382b682bf0044061811b0086006444f880f0ffa012c1e6835d2ec202bc454882910ce2a4c0af816f0d42049c09793ad03a606840f681a728da091c15c838907062a2c26984db0402002c2e988e0834f080c18d841d08220d220b7c0430032227c00880c30236203c3fe804b02be1cac54983cd06ba5d8412889393402572400590bf08b20af4269803282bf046c0218019113e203c3fe801100962a4c06183cd06ba5d8442a8cdf025e510c00590bf08b213b427d82bd33bd043619682b905d22854944410bb2a20842036c019113a437c09487e3235a562c371816e80231b7c00886d7178e1cac48c891d0e9a00941d6866100322294442889f101e1ff444e8129080e49cc41b8bb116be62a490e80450dba09545c3810b04e20c3c143828b18722efc31d87230e3601b433c98810dc61bb408684330da2352411c81a709da1fc43f5800b064e0ad42f7958b203a40b41e78394821701141ba8fff157e4c9496481a102160f3c1468cbd0c7e5354c40857b0015053e2f0800a8123548c00540118dbe1a4c16f8019004a004436b8455148e4bac0488bc680c31d3418240118dae004436f8bb100c22ea40a7800b0022057c00c88a91052229c43c87c302520dd41ce86932682523cb68820b05d603c417b94e5340607ac2f68310829f00440af812900c2224c463878f0d3a548489540118dae0094008874d00c20eb40a786df155e2d2c48e964306a21d245c993610afe22bc09f856a829f0dd416f406b95e631bcbb38d9e802301840d7801f05be0044012800b00320d441e0806b082a5cfc309406ba5d6590c5d4401186a20f040d8842b118e00447aa9a63088e0ee41fb8a1b2d525e0c0e8806b0bb21b2ca0298510e4e0e2c0a741af85be007c0308bb307823fa41638a0505061cb412191392ffa5e8cb194061976606bc111839900c2007c1e0842b083e0b54021800b00320d4450286d70dbe47cc5e3973f173d06be3a6865a80c3007c012874d17664f8436b86df0eee0f0403081af00161f541118bc7230e010c916826f14f65cfc6948b9e835f0f040d8913908a106ae0d781b5006501fe06195a1124e00c4326807e802306c4d3183c12aa200441628a1a834b1cac23f91f882ff0cfc916889d21be22a439583d923fe118c047858b19e9051664e8c1d1a72099472640e581125152070c0c3176502fe3a6800515d2378c36d91ff07d22e42044c221017e001411180e5040605fc1e083cd16a202240a289ec8113088405f8005044603941e08b51040606940448d3f297603820d2c0bf000a088c07283c104422d44101814482ff08843a68223125d038669880e12cc205be979800a828b103441288a1021103860448d3111a234fa05fc0bf0032227c42a916f04461ed4070816f08320514005848b02fe1f120a2c0e1044645bc3da814502da08841018419001615c40d285e90b7d05feb86817e834b0d4400c88a91052227c43385d126a6068469b8307265252b2070c221043e03840b7d0ef0446258447681450032227c40787fd02520884101817f0dbe1b740b7804b1a2a11a46d940e1803e03820bfc223017e080c1108019115220a405e8d3105fe103205fc203044645bc11090ef028a05fc00c88a91052229c43c889f10aa203c3fe812906ea16a431494e50a3606940d58c23151234fca1d8411081a049c07882f703d608ac05f8871103218041f58f6b243a13fc12882d91b7616ac5de41ab840600644538879025253942f4816d0e9206aa0d2c019114e21e4101812929ca17a40b68749034a06ae9bf9a6d00150696110812921de006444f820329ca1b7c45388790c52146c454882910aa1ff41ba85a9034a2ce44918b73082209b420682f703d602fc40c886d07d61804ba9921c834b04a410194e50bd205b43a49a6d0032227c0058835226505fe00c88a710f204a41a487b529ca17a4222817f0252539400c88a710f2))) (q (ReplayFast.packedGroup 6 0x165c2278cd31412084201dc001008e006444f88550ffa01041e6800f004a0044111842300aa1f1401d8361243a0d9c38b8127275a165c2278048807700ec02340498422334a01dc019113e1ff402a812906ea0104165800f00221d3484286c50cca0a2c7ff823b04fa1f7c3eb825f00760124743906715fa119a02ac22302fa0104165800f0022128404280711f8a3a1c093925d06ce636c3cb803b2e49011e0be8001008e010400780110e9a50ec0848127113a22a40d390df100a0154032807580220532032c00f00220194c0e405580220ec2023c005008200940088165258e09441de4001808e004402a808d008e004402a8de700820ccc2e587b5000202242108429079e01b46c740018022015409487c51bce480400c88a710f2288c6e580752bce4da40009040808f00446f1804701ca01d2023c04700820ccc008800f18ea02fc03b99e2808f00440208de714520b2c007874d1a3e011c6f1808d18ea0cfc1ec817f079a069403f84e9024e094466d9a8b022235d2046c0111bc6347c6f380ab19fa0d4404640ab825200446f38041001e1f8cad582cd0dc637844a68cda811b00446f38041079e4c9c67e407580221b6405d8d8e808f004468f817d0f6a011c00880411bce006444e90df01ca372c9c397dd2bce1b8c9138cda808f00446f3800f030a31d2020c445008e0104cfb804700820f0403a8025084600140468bb304460e641e0978b0ab2107c0b78525256e2182046c00f002201d4b8e926b1751010603a800f00220234020818b00ea02340078011015630dc64f8c4904120b32055c04700ea0014111818b002202345a8800f015648b47a4889d024e201405b95608157062c03a8011011a009417983a90d250236939804680eb011c93980ab001e011c0468131025604bc0938019113e1ff4008874d01aa01c43e281151a7e2db465d921d04a601d408e8b4734d501d63958011138a0064452883f113a04a41ba856f3102047c69c828b1ffe09f43ef91d904961e542178475097212dc0758074823f15bc00885b51a7504560558a47001e062c076c019113e1ff490e88a9105204a492087b92b6e661407686fd23f9035600880ab001e02340978019115220a444f87fd155a2c7c5688aa3243a0b6492040ab801e011c046812f003222a441480112ed202ac1018223155a2a8ca868b1a81570f04caa808d024e006444f88552986073c0ea800b035a15c45d9971b014a14942dd85970896047a046c019113e1ff48c9800e808f0574007812f175200440558109113a2014002800f025e049c042834d322a0354044819702b2011ca618b51011a290c62440478156049c0029915002204244538879113a437c44f886710aa22a4250800f026204ac012800b0ae23dac2258909028a0454023937f030e563c077842c822b004400284a1001e2ef45448ca30dc20b0c8d340d58156049c0029915001e04bc1a680111c6a04541e080d50406085cb3085e9070e4d2c39293b2822b003c0088b51011a549206ac0110e9a04244538879113e219c42a8005024e0e74a61800b025a05c47b58ae10452188c3e792608157003c097812717522ecc00886830032229c43c889f10ce2154008834d329601b423780ab079e002c27680d50dc61e4c2f49311017669ea055c019114e21e444f8867025200441e0842b06a2002c2b881392baa0e1c05580891a521d2408a81250ad50576a1d800e82af009419840478e56464444e90df0dce229c43c889f10ce21540088ea30bde510cac78f6b2a92011a007c025001e00442c784f9129606d44b081bd080e0f1c3d98c0702ae46dc0d5800b0d3e464445388790c4214fc0ae41aba322229c43c889f10ce21540d54157802200944b084070f66301c8c888a710f2227c433885502ae2fd421581ae82af464445388790a8e55240c385e902ad06f600884f9004a1d34007877727c200440128bdf0a822f620dac01109f2009400781b517b206f45ef83d30db6164441583a0837b00948938330836b49cc012801112960cc409a91b6835f11bc00541aba88617bc2b881270271062e008868282e3002c1c385d122e22b2a0b7c22d11360d1a0afc0112a92334a0aac0113069050e3229949018e035c15c8ae6826f131c3e241238186001208dd3691b39023ed3a958d1fa101fe395961f063a47fa038c22326c901ae2c085830e42071418a406182e20af485499e529e20ba2008c6dd0dae0042021c1ab237d004e2b187268023010c008802b00c2004c5098d191b8619848938071079e0ccc51c807880c301840098dc280c301840358405245a0d042c597a680d701ac0098cd480d701840218011057e01ac1a88fd126b20f3c87286e334ee2a44368872102a901c66cf95e71b5d01ae008872b080e001400f820f00fe0eda030c01300860044015994b02520014038963900d5010e009801105961d3408d80050cc2652c36e8043011e1a9435986a900c236d4bc28c6f1b863464935864515e602140919135041e0f6c54885c534961352091c3d9067e1334270831b09dd023e36e811b0022198400982cb0dae5e146378dc3141a34643a883d9113e227445490e52432203c40288290a52023c66a95e92f865fb4869924103b225a2047c3cd05e2023c007411b8236010c091994b026e004c1c041378022006444f886706a2) (q (ReplayFast.packedGroup 6 0x1fa03acd471c2e340465683d11181010603a803b0bd601020b8c4a30f8905be25487c482d315343e24167894e1f120afc4ab0f89057625887c482b3152c3e2415788f61f120aac5c90c35054e2e48616829b17248df400b8bc6002a0a2c5e5001504e62f3800a82671394005413189da002a097c1b3001504b6303800a825706c400541298b0e002a092d83906f1024e12280928247654412e411f8876054a08dc41727a904563a18342822350548a140b7878202da049c283012504261df813281db652449940ebb28a2eaa072c30d111d038e1d680d58dae0002068ce9101a219a43e040d193a2403a05fc7c5185a232c8528b50817b133c25287c4817712bc3e240b786b20f5205ac46720cd02ae2f788d28147550c00540018002028a054c0013239027600088d4811b000454d40898002342a03fc001173101ee0008a6a80ef00045c4407580023812039c0011c2901c60008ce480db00046a2406b800231c2032c0011b4101860008db080bf000463c405580022dc2029c0011791012e0008e428093000472d404780023712021c0011a0501060008e18807700047234021800232ba00cc0011be500560008cd68027000467f4011800232aa002c0011bdd000e1d795dc8003000401080050e8e5c0a000c03b0002004c22e84650042001400180150e421c942c2857f02a665247bb8e9d0506004406880190a0614241be85550aba1b343698763241e010414c9903039900660008021007611740a980d1000a0a0c39099490afe161423280030032010431a81d502ce073a020c7210436089c0ba867315ae0b1c9a140198e426524000857f0b0a008400280030ec60f04d43863902ea089c339934315ad004600080150afe008400880050e4a00ec00984650e4265242c28f7705063a7422e858100321a8c1c39689182a1a0a00cc001002a15fc01080110b020014094874d0d8a18441c390c2802b00ec0008021000a428cca58fe88027000497d8013002a00ec020851109b6000401085a10b02002c2b68011000a006444f8867070e173a020c0010396169a00ac76500065db2009c0410076000400982db24e26184196855514360272009c0430022011c5dc8e090022000401d8021000a006444e885f0f8a0054728835100260124724401380020084002801900262272023c0110086008400080050032227436d8b9d008e0d445de804b00262eda025c03b000200840028019113a217c3e28049a342210400540478022000c5b68025166600840028b5d01da2ef2009c7470516004c7ad80458b02002a021c011122e1b6c53f404180760004c3080412bfa0f5a020c251000200840028019113e1ff40ab864306cd00ee03a803b0022000c0128021000a05548db80ed303900ee001801f004200141088bb28043000401d802100be0f34061806b0b42168cca5845b027e249c94480608077000c259802181c2000200ac0030002009400881691a76132c7284003802a0eec000802500760ccc893802b004265541f68a3900050086000801102460084020814c80430044000803b005638d400292970ea6227c3fe8333002a0eec012874d32960afc071979304a2014c03d8aa700420d92020c001007600ac8938005066600541dd874d286a083c09687932196486201dc015044a00ea00ac001008249cc1e38011002a00940218019113e1ff4094874d176611541988a47069a030c62c9223024e0fcc42386c520ea1a0c034800101861f1400c889f0ffa488c0228127114e21e4433812900220f24036920100160f8c1f08ea30bde061c5dc8e490272153412984770afa09ea021d273002a000448080c32841010600a803b8002048c5d940158002004400a80050246009c71a803b224e61fc3a9889d114e437c402887910ae01040219905317a4c342f8954918d5010e0088ce119f217c40af404180222a741fa8c92807700540008005004e0214a604015807609441998015043a0004ca58e9d2af24a5c110847d231e051c0549677042a010a01dc0150b96006444f87fd0002034c012801106e600ec90e8c0709f202d40b4403b8002034c0088ce119f202d467a40158002034c007c02532960052000c0010022003c4198b1a801f003cb21800f002200042cc8de280030004020800f00220f340238019113e1ff4407803b02ba049c02480af275a012c41a81d304060884044800b036202f499c8ce0809300040238019113e2154008804901ca015489d88aa80ab01d4023803b009200040ae812700aa02140ca8011321e05642ca80e50252019427f86551b390196023803b00920064c8780e5114e21e431085f1320a00ec0238019114e21e40089a7b0c410156023804901ca00ec00c88a710f2080c11080550032229c43c8041002213fc3148a67042202f202ac0111b76046c6d64049807600040238019114e21e444f885500221f1423380490406022403290672dce2dec9b48dba80930004023803b0f8a0124128815d024e0064452883f113a04a4020801132ca067c039805500ee113c038872b1b7501de3e28011097631ec03b8e3880e30044227807119a501de00884bb0a964712038c00f026204ac02082cb0022113422785951406620411b81b680cb119c3e280111b3a113c833405584220102024c019113e21543fe8041001e00441b0921d0e2e) (ReplayFast.packedGroup 6 0x70e02097b0838301049c641bfa7ae00020ded559000106dea3d8000836b557400041b3a83600020d8d131000106be8868000835b1d8400041ab8ee200020d2c757000106763a18000832f1d04000418b8e7e00020c4c0411a650476020811c82eb01041a44167808234620b2c04107f905160208d3a82870104698414180820cea09fc04107f504ee020840282730104118413180822f82091c0411a8104560208c4c82171d7c00041078eba000207bc04116dd038e0208d3481ab01046a340d3808234fa059d9c11c2d02c670685ef1bfd02ae0208ac681530104080812481330104983408f80820ff472c83c104fd00ae022802b0309022e0008ff500820004d0e80850d86459426c9a2f2af610dc06d80c906520cecbe3928b2d764f12044c0410d1501fe04294c480f7002c09c8535332501e6c4a800080ef00043618ff52cfa1d7c26b8cf10e3a55ec0a74073830a4b42038d67d000101be0ac97b880db00c453d82bb3521013e06c80c901b614bc027406b804e5dccb524065a62a0002030c6d71c99006600c8144808f011c04f812b076a1c9409c40558d860002029c02d06d60c22027d1550011012eb4b8560803300640a5404380025184698804311da0f4cc8783c30699010e021834c809304acc4b40439a62643c0578123011e0944b154041a8c2000200ec0011cae35041b785f109fa062c39a8cfb194a1d0c00e876313b60f3cd14917e80772c4c59285f106dd00460088b07162d00462fb801080730dbc64a85f119510086847909102ce3a3200cc4dd02ce034a00ac43d3311004e6ff86d71c0500462f78afe801f1afc000400380021dc4c0198af01d5000603f81ab00f6003c00089d30021000600c80010006004c36b806c8027000c00086df00a9003e00c800e802301bc000400f81ee0002001d2730006009c00780d500e5003e0278003004e00e4020800f002200ec024802102b25abc57d81a100a602cc05440118026013c01c8019001e038c03d801101aa012a008c01500c2004200ac0ab1226005410181a1123d004e0278003004e00e400c80e3002623b4038804300c3056405896930dc663aa027c175000500e600181750071011e0028edc8073006400780e3000600e400ac003004e02240308015008e1b6402480730f320042023c003004e0194023879900d500e6379808c801f01e400780890002038c36f8077078a1b040858333286a00e2007c0e30006009c0078045009e0024c70839a809f000c0718079001e011404c808b009e01140a385a526da225a045c08b0005003e03c80e3020e1584007810bb2963652007c003004e003a083c003004e010404f907e80f3000c061942100f601e403d80e30516000c06194210e8e354c1a186f3028607ec56f928881c7000c0ba9a6a811b009c0228131073604c4004c045029d001606b919a800701fc06a807b022a000c06a800100f6041c0a080e3000a166c1a0810b045e50e2001c08d01aa01ec02480030012449c036400980f603540398005009617c400481312f8e59e429f844b22e904560018012811b01ec0018025022a035403d808d00da05942dc4115820e009455e810b80f602342dc410780f6035400c806c81ef1b5c00940e583ea07b40ce40e1827613740af80d3a0e63e4c2e6906c80bb655c35f9957052a045402e82d532ae0a5408a80d300ba00943a1849315b22244bea924d1979034eca49957052a04541309289142e54540c1850e812b0dbc2fb8adc8117009c244406f8dae0122013c027032d00aeb2d85a0804f4d843a080d3004e45bc57192fb020e15fc0c4806f0b42034c3a0916f15c6009ca3080950b824a8406580d7018a03640158d4b0676021c956808b050a1afc154409580de03842bf81890b42034c3a0916f15c6009c29c97f5012a1afc3ac87630056352c93f808b050a503cb5b918925ba545cc4e813103a207cc0a940e181a61d048b78ae3004e1dc48a289e3187d025604a809901c9009e01380e081cb032c8e640d3a6c203dc97d805b28c215fc085941b312a655cb3e92f519c6440c0d2813f00b61d24069857f256a14940728e9a834b1494b28410baab203de069807a802b06bc00a406180c21b6402540eb8c6e429c0aa405fa16242f40af8ea0803301ec001c0eb224e03dc0d481ad0032000c085801f279a49bc0d2401981d6449c00c80f7035a06a400f83c1057e0eccc6c87250e460d4486b9a8303620fbcb29932b29e2456200cd32701d603dc1a8812b0342449c00f81b310d222dc0e089af09b61b8c98d80190692570c02f41b3a2a203ac1a580e3067a03dc89396130363007c27940f78782341c0759127003e0f040d881b301ee43140da81b7003e0afc4eb831925cd06de016813f21ae08520dac3c1015e247c42890ff03a644e409f974081ef03ac893801f078201fc057891f004a03da0d9c0eb0436247c03f41b18e4a4d62075c0eb00fd06963e989d681d70afc05793e128da1ddc20980ea8277069483c409d82560512036c013013a009403683c30759013e241813a80730ccc145996f318600e40278261325a5444019867b091106be36c801280a7014c36d80488357009407141a78252053a0d2d07f0b9a3e5a0cbc02b00f506561ec88c0831717c41ec89dc830f5dec72c8568830b01142d1417fa096279c84c41758186)))) (q (q (ReplayFast.packedGroup 6 0xfc029932681d306c40f5823900e20e94074853f0dea0dbcb57825081d302f4ba0846680a705940e2821d1496046c8718108807f042c38d81eb01d600fc0e2821d092900fe07580e902161c7c0d6876303d608e4038805307660ed486893bb03da03b415380ab007d03b6ce4849281d703a4085871b0e3a07ac11c81b100e20094116816b18ae0a9c15689210faa0dac042807d0326662401988910b4600a429b856880a703a40f58239036201c401280eb043e02ac080822924ea5eb4029802d093a127c04287d50555014e01281d500a605ea075c1eb04720094075836b1b8e00943ea80e902161c740f58239036201c4ce4826f047a0ab404280fb0326126c2d1802d220e00a2075c10b0e3666d415340e9847206c40e1807104ae07ac1078025046e52dcbd6810b0e3e0ca407d8099180a625c07482a7051e1c6c12297fc81d31f54a89849f0059039e335803881a319a404a408da13605bc8484045aaf6011482d401d803a2c82022c1fb210e41c43349084805b05940224029b2ea00a2015d0971d1a057c8484029827a02f4150829b13320594046804120cd003e007819d005a041a007c029006200ac064800f093100a6014800301fe03440e2808c81a3000c01880090d0d00a606883cf003700c4014801b068d034606280c7027e00ac004800301fe0324018802d001e1a1c0d98499014b02fc046d091212e05c4847402d800606ac00480f3004a00b4040977901d100ae004800301fe03240188239092e1a1c05e40098012000c07f8001039e00c4064808d005501161d281fb042e03448084009819200c400180ff008a4af40798001039e03140138497014a0024a9885a2814b006c014802d0a4a03240628f35018e06bc08586f72ffa06740768245005f05ec08b4009808a167c00d8029005a00c429280c7005e29ec16380090cfa5ff2017c003003600a401680f30a4a000407e80c7039202943b28107031600bc14d94e0814b0314016814d01e6257a022c00301fe03cc07e85a10e3a041c3b18513048e2eca001c003058e006c014802d0a4a01c406397fc801300b4014801b0a4a0b1c36740038006006c0188029152e067414181c90725000e064803100e21264000801b01d6009c004846b005604f4001856080130004004855d039d0026075802d019200c403884990012039c18b80448013029428780c5004e5e6c004814d13e6191a022c53f014a03ac01380c5018e04fc064803100e2126401085a1008a144410c821709b65a4a075c0c9006201c424c802d32ea04f402e808b0ac103762f585f7332d000608180fb0062032406e8027092e04f400d825f017611ac08080f518ae04b40d280eb0506255c00082a481d703ec08080eb005a006cbea412d806203740648027092e097c0db812d18ae041c38d86ce825b097c07d810101d743441ff40dd81ea040c07d81010192031c018802d0052006ccba813d0932449424b800f050a0aa42899289047e45dcc6f995880bb65d4018801b00ca062c0cb819d025a01740b280bf0042037410381cf044e021a06ec01b00ca067402e816532ea00c40c5812d032e02fc01080eb005a03fc04380dd22b903ae0d580c9214e088c043405d806201940c5812d033a065c38f81ab32ea00b4014801b078204dc109805d312e06a409580eb044e286c1118087027604f202ec1ab038a087402e8a4b0c6d04de032819d032e1c7c0d5802d01ae036c16098d9011e522c06e8632825b06ac97e81f281bb04dc007808b035606dc2ae803125fa65d400d871f0e36065c87980dd01ae086c10f838f0c6e17a40fe805d025a4f8405f8021010e0a8414d8199049e049c12684db1ba6462c0ba40dd826e003c04581ab0aba00c497e813b005203749f08281032e1c6c38f800f035606dccba8165017e008415091e6811700c409b800f25fa04eccba8c1b0ad2031c07f808b036e4f8409f8021036a065c05f41b5827665d409b8107011715a460d800f0ec60694025844918ae06d40458249012654620dac243047e1b3a09bc13b32ea00c40d8856901fe01c409b413b8a5a097c29780d90192036c00d997504ba15840d581b5036e05cc043813b0b7e008412c80be84bb14c42959975003659e412e425f8316003cb6d425d89c61b32045c56934a6098a03fc07f011507cebfa8632808307cc2cd8200803b010400e405d808212b2000c05d0001061e0208186817f010405f4075808201d209ac0410269045e020811684b7010461641258082049212cd7570001033602080cc8173010405c4257808260e212ac04107b5008e011800084a71dcc00042518082262a049c0410125092e020981684770104b7b4239a32a000211bc041065508d6020830a846301041cf410980820422074c04101d108be02095e2845b0104779422b9fea0002088c111000108a6020994e844b0104d0b422180824c4a10fc0410d0908760208e5884330104478421780822aea10ad7910001084e02084848423010425a420f80824412106c041198d082602097aa840f25fc0004205b4760002100c04116a107ee0208b3a83eb010416841f38082232a0f5d957000107a6020910283cb622c00041d9b0f600020ebc0412afd07560208d6e83a30104b9a41cfb00600020e6c9bb0001072ea4b8000803f010400f41c980824b0a0e2c0412ef5) (q (ReplayFast.packedGroup 6 0x1584233907d003f419c0ae8e86801b067414d81d5003d002600080db00e200342258009071e03e4018907c801300342258001001208740098055005e1584295967901921b34a8a83ab029219348b0402f801a000483e803109ce00ba018c01300aa000c004800d0062000410e89a70462416a018c0a70e0a1ed2017c44b0a1500ae36b8142801b000400481c302fa087400180db00260154038906720b665d4233828f1ffe0c04006802b03223a1c017907d005241c42998097251900be00980550006119c00085152212142484180631e1100ae0cb85a90006004c02a8f6d02c208cc7f793e92e46238a006c001043a416c06d8071002601540019975051e3ffc180806701be00240e1817d0a2a036406484bf02f641c47b6895b04b6079c0068c7f073a0f0440b81f9008e0fac0b497e3071e41f2004c001043a000c06c80c901b6004c02a8071004a06ac0de822302f20174147800920ce39c41a790f3041e1ef2004c00101b601c400980550006088c02e828f1ffe06f406c81790356041c38f821d0a2a416c7b6895b00820c040f39897005e06ec7a28f0903023a1c15182a103c1000e00480010026015400181cb038645b4015907d00520a6c0ea953480571c84298852b0d9900a60af8e8680070024013800100260154038821d000600a482d825b005600c40a381c280630004001802b043a019438f802f8372625a015c5a303361c7403281c28053000410e8009002601540388027019e448c04d801b04b6416a004c01300aa01c403590708007009c19140018002004c02a800304465692001c003000205f4009805500e241f400880fb00fa06440c982a305420a6c7ff90411fde3db47a280f1046600a424e84990b52065c98181611cda416c967800880533db483e8071000e41c4954920f0a32416c4ad82fd205500260b28a4b016e5f52001c01300aa01c40e595a520fa004407d81d505360e44c418a4b25521b3a000c01300aa01c40008027032e06f40d995a503d241f40048ce300060a6c008ce8702ba057c83392ad20e1000e12b801300aa007c0ea81250006004200fc39707220d4410440118026015405481d5024a0a94743902302ba02d2004c01300aa00040de95a520fa06cc3b1825700e208dc01385a900220a3c00491d70419004601884990051002604c895b0012416c061823502b22b22004cfff20b63e648438f6d12b60c040f1810f0a3a058c0d1839d02d20862000c01300aa01c4012849d007e002400f823704ae5eb400080cb03e207bc0118029051e256c84182730071000612b801300aa01c40128139044a07440608001027a017c011828f01be39c4a5b82a530d602ec50b80110139007e004803f00e2004c02a849d004a06ac0e58107296e1c7c00f82270c6605540478049014a39c41a7802b30d607d200fc1ab350d002601f800903560814d43815514de0612004c025001206dc0f480228013007c12597ad04ae00fc038801300aa1274a5b80530012040407d828f054a04f4017803700b2167c0a780c11fd2628c40e405384965eb412b8c05012200dc1a798790b4d00de015805f01ba085a00fc03f00e2004c02a849d004a007c02980372f5a52dc0518099838a0262051c0a3003e0f0483e801b1fd22b9406183b50e4a16842d1861922460382061c1ed03720744c354053878206ac10281cb00ca6a1c0aa871f0256070201fc01300aa56940d581070e3a00fc2d181c7037d00fe00980552b4a06ac9f0803f0026015408195a5039606ac173910900e21274101802502ca086c05d82a103ca0d3c151829b00a602fc84a88c11dee04745548b57171a2cbc4c28ba0817705940388025005e39c405f802080a7072c0b2805500e20d3c05f88c106de626c7ff403f802601540ec95a4805f61ac0fa905a802701c401281ad021606c411c81eb0ec61c7401f80eb002608dca5b825703865eb401780530206569411d8c05018602bc0e997052bae0a3c24f811680a706c400981c3047201c402980bb093a03ec1a780bc80a701c40d88239035a042c38e801303865eb401781eb296e08dc0758763007e1c6cd179a1903d655ec05e802d0c320a4c14b8470805f070c12b814f001607b44e381d1345e02ea009c0eb007e042c38e81eb047206c40388013005e01fc08194c500a602342a997ad029e55ec28184d4811b42b46ab940b22aa053a029c1eb00e206c411c810b0e3a00fc0758013005e01fc029957b097a14b4b3c979e80a708e40d8809f03d601c4085871d007e03ac009802f00fe135402990ad1aae4a2c1c7817b278a00b4aa396ba80a707ac03881b10472042c38e803f01d6004c017807f09aa197c2a9807102161c6cd0c402f81761584c628c1b2f36040cad280f303ee036c298916d158665d4147802e8027042c07581b103d606b43b1871f007e014c11c807101f60214009808d013e037484c90c304021aac0fd408d82161c740f58239036201c4079907d01da023410081fb04b61aac85940eda22e4ee40a7401381d606c40f581ad0ec6042c38f803f00a61c7411c8071042e004c07680f320fa023438281592422367a079cc1b2f3615a4295814e81db08e40f580eb042e01c41b7811d036206b43b1810b0e3e00fc029871b040600949fb808d20fa0e9c2b08c89181a147c67340eb83d606b43b1810b0e3e) (ReplayFast.packedGroup 6 0x41f4000905b1ba60f441ec8ff934a602ac4d78d00801b0024006800320fa061c0038c9f195a31dc2cd86df20b6419c5a583d3062e237c61d400d800641f40048c1b030e001c038802700d662b4009800d1949004e001907d18365e6c82d807100260f6457c8e1680270dbc0ca8e568013001c03880250356041c38e80091cae3094652833f0026168c2d69198802701c40048ca5004a30940038e5707b239240de836f000641f40008de92b4e166c82d9067024e059423385092cc900260d581bd0012055c70486df21e62e7a008c1ff011d003657c8c848013000c83e8071037a63148384007800641f40388123000e06f4c628af90239001e06a811500e2048c001907d030e306c0718007004e01ac08e979b02ae5f4a003c00320fa158406a80710246051431e8737004a04c419f800102ea1b7c2cd80f720b6511400980cc8007000c00481bd000e0034ccb801100560f64ccd401181c60f6464b400d800600241158027000200940ac800d00de39446568df118560cfc2cd86df287257145e3400d801208ac0ac870500e2000c0de8007001a009c00080250e6600440b38115028a04c40ba80cd067e18f436f859b288a03dc009c5710256247a008c009045605643828003000e0f3c11c800107b20f4c64f8c6f18761b7c5a58dd3053e0882006c00d04a2056472b83d91949001e003905a80171b5c71b400780e2000c004822b03661d8c11c853f043a005c95480110542001c00480710456000c10e8165032e4e1424c8443088265fa004c009042a01540098015210a002c0a186a701c5002e001800900aa14fc03f800b004a085408580130e3a0054c71908512c206b43b18019192637fc71c833f0e16044a00cc6a71c8a325c012896131c6000419f86d71c06056c3bf8457160a3d9403d812b11d90056001800900aa14fc0058013002a06b43b1800100e25af4b4f821d2552005c7ff866b210d005e0b28093341900560018009042a02e4005905a8027002c0048055035a1d8c10a80030a7e01fc038801308ae005405c800520be1bfc830401580e2002410a8055000614fc03f801306de002c00b9087002a230410e92a8802f015437f90848027007471f400b80120854038800b013e004c04a90828027002410a800b013e0154001853f0002005c009821904021a9cb5e40138012004c1e7805502161c7c0d68763000601c400c40178016004c1e7800900aa042c38f81ad0ec6000c10a8071002e00661d990d10032130433f82ad2b3202aa00cc00300e2434402a853f004a582426b8083005e1bd41898255112205041534017813e075c10c85eb2105002e00983cf00120154085871f0e3a06b43b180030a7e01fc10a807100ee130400c814f0016601400f8017005200bc1d981d70f0601d2017d0d10d921bd200bc3cf0ec6094c00b86c9076500a602a81ad02161c74005814f0a7e01dc04183cf0e3e1d8c00180012d7a151c38586a70462080409983b3025e28c4aca401f8006002402a810b079e1c7c038804903f50066004805502161c7c0d68215000614fc03f8071000a005c8389085210e19a437f801c802f0f3c3b1825304a20ecc86886f48027002402a810b0e3a085429f8071017a55ec0098119029d004e0048055000614fc03f8071017a042c00a871d0b420f3c10a809f004a5f9484290870dfe0542006c12302b20622002c00527110026000807100125dcc7e280ef000614fc838806902de1464014908505460144150829b20823fbc0038fff0466315c043817d15860034954920f20b6374c81581dd313d003606c853d043a05ec841905b1eda16bc0b04009800614fc000807120ce3f140b89071093a4ee429d821d210618d4bf2861f332d000e009800900e201e40f58003001a0204833817120e212749c291b3019e036421a401383d601c403c8003001a0a6c7ff8067033a00241a1807d05420a8c1ba8001097e3f1407780130a3241047f782f50e524834050994b0a4a07e478481df313a0cdc841401381de019c0e5819d06ea40ec7f682f50e5248340508f03313a41b428b81f903ba077c0ed905720e63da41c2809f031e01ca006c01f005212fc83840098006072c03c8071004a008c06780170021000e038807903d614fc000802719c6000c810800932ea119c00680290026015c94d9070802706dc00080031ff9003602881e5236900260008003204201e40db876303d614fc00f82a3054207942898034800701e40388ce3004e00940018e212ef2007a001c07900e2338c0f580011faa34a40b68111009a0a6cc4192e3294210fc01e400180e2004c02a800101b6000c00481cb038600340178019006200a48389211251a016cc364031800200bc0678031026a004c02a8003001206dc3b180010396036c006802f003241f488485310a5600dc28480df03860364104814d30aa074c0c6984f0d9900ded2d814e8063004c02a800101b641f42958531221200c404e87188063000406d80130012072c0068055000606dc017801920fa14c40e18763006206840dc986d006e0d34b5786d7107500de009800101b600240e5800d0386015400181b70ec600bc00c907d221214c401881b930da06841a696af0162420a018d56b2a2a11b200cc0c9003e41f4884852b0a5a05240dd8018805f004c00080db0012072c006800300aa))) (q (q (ReplayFast.packedGroup 5 0x306c004979b00e200341b7908300c217c4005400d800641f40388009318a003457c99b6801b0034001907d000e072c03880010dca421c0908ff91ba50046001907d000e072c60d80092f3601c41b780110f6a1e0c6f64011801201c41b780070396000c83e8561284200940118c1b2f36103c0078569009e0374841400d80120474001907d00e263148388157011100260388009001a02240068009000e072c038800b001a002400381cb00e206dc001907d0ac250843b180011f8a082c36b8b191faa34a4009400d8012009c00381cb00e238fc091800d1bd100260138007039600240089997002a1b5c0068df0802b001c0e58011332e00240388ce3004e06dc001907d0ac250843b180011f8a082c58f808b1faa004e0b6841f21ea4b8a008c0710006004400381cb004a000483e85610032258436b834d2b8a010a008c009000e072c013807119c606dc001907d0ac250843b181eb00020094008800d1c721b7c5d88e9d021a0e3ca8a92fd251200cc00996c5015a05b4248814880232ffc6f186df1726274c05789a119b900360388007036e072c001907d000200947e2820b001a005483380130b3605b458d400d99c6009c2b086150a12004c0b68e211ff9002600381cb004e000c83e856100e2000401281750012006c0a2859b0dbe419c07b8615002605b4248400981a61b5c06a4007800601c40038009001a06f40448011003700ac00cc19723ee17a42f781292c5e069a008c6d701a500360048071000e0224004811d000641f403898c515f100260008009000641f40c3800d037a06ac083871f00210026001907d000201c40128009004e065c0de8c1b00320c5c30a80df32ea004c0b9801b0b7a441c29799a902a6473406380ff051e067c15299f90256090200dc0270002162408f8687033d0066004800320fa06f42b08c1b0472065c013800100e2005400c80c90a5614bc0a481a72b62499cc19801b029a0074b878020803b01040a5401b8036458200cc00320fa0004d298dd2802b14b49c2804a8027065c2bb91070b7d00360d58636801300046e9800320fa01c408280090ac24c24c5781ab071e4554083871b0d990026001907d020a0c6c03898c500120a8c14b81ad021606c40e687630e3a306c7fc99a9019e036c29580ab01e6003403e80130a120b842d0900d017e0da404a817e802706c4001907d02161c7407981cd0a56033c60d871f00e263142888ac302f600b4a55806d0342103c074400d89922cc2004c00d0002000c83e8c1b2b0e1deccd38009000d00360038001035618dc0bb82e7334e002682d86d7045d001e003800320fa00240c3800d0006) (ReplayFast.packedGroup 3 0x256c7ff80e7210d002e10b821903f608040fa85f10d4e082c06a4005800e0154085871f0e3a06b43b18079042a08ac001907d00e214bc05c8005221e01141cd4009800e01e41158001010a561c001907d000e08546ab80c501ae01e402a800100e202140728329123e0502003c00d0022002c00381cb00e2000c83e856128420094004802318365e6cc629071210637040ab840f0166003c0278568801b002c001907d000e072c60d80092f3601c4c62800d20e2420cd3d859b20ce0c5c0098e5702ae385a009c5ef029e1c840c186cc801b002c001907d00e20024c628007039638fc57c8e028017000c83e80070396)) (q (ReplayFast.packedGroup 2 0x85402a810b0e3a42140029083000203242a985310a5a023484380d120e100060029083000e01548428009035a1d8c03c8215045601c400092a9299e005c8438f6d1ffe19ac1b7803902b600ea000c0052106001c02a908500023f14004810b0e3e06b43b18079042a08ac038905b001608441d990d1241e) (ReplayFast.packedGroup 0 0xe2000c83e80070456)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40671 : (runProg 6 (evenMask 217) (s40671,get4 s40671 0) p40671).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h54 h64 h78 h84 h92 h108 h110 h114 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u122 := (R (R (R (R Z6554 u28 28) u44 44) u92 92) u108 108)
  have u125 := (R (R (R (R Z6556 u28 28) u44 44) u92 92) u108 108)
  have good : Claims4 f s40671 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3569,(R (R Z7594 u28 28) u92 92),(R u1 Z4 1)⟩,⟨Z754,Z4527,Z754,Z754⟩,⟨(R Z1603 u127 127),(R Z5381 u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2427,Z5797,Z2427,Z2427⟩⟩,⟨⟨(R u84 Z184 84),Z3784,(R (R Z7761 u28 28) u92 92),(R u84 Z184 84)⟩,⟨(R u84 Z944 84),(R Z4685 u114 114),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1788,(R Z5475 u114 114),Z1788,Z1788⟩,⟨Z2644,(R (R Z6840 u28 28) u92 92),Z2644,Z2644⟩⟩,⟨⟨(R u71 Z368 71),Z4212,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1146 7),(R Z4870 u114 114),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1937,(R (R Z5585 u120 120) u127 127),Z1937,Z1937⟩,⟨Z2885,(R (R Z6992 u28 28) u92 92),Z2885,Z2885⟩⟩,⟨⟨Z548,(R Z4358 u120 120),Z548,Z548⟩,⟨Z1367,Z5261,Z1367,Z1367⟩,⟨(R u121 Z2115 121),(R Z5699 u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3321,(R (R Z7297 u28 28) u92 92),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3614,(R (R Z7639 u44 44) u108 108),(R u65 Z25 65)⟩,⟨(R u78 Z796 78),Z4562,(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R Z1653 u92 92),(R Z5406 u114 114),(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z5821,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩⟩,⟨⟨Z270,Z3860,Z7798,Z270⟩,⟨(R u84 Z1012 84),(R Z4730 u127 127),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1818,(R Z5497 u114 114),Z1818,Z1818⟩,⟨Z2664,(R (R Z6878 u44 44) u108 108),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z430 65),Z4248,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1197,(R Z4895 u120 120),Z1197,Z1197⟩,⟨(R u7 Z1992 7),(R Z5614 u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2961 121),Z7021,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z599,Z4394,Z599,Z599⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5284 u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),Z5723,(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,⟨Z3375,(R (R Z7379 u44 44) u108 108),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3661,(R (R (R (R Z7693 u28 28) u44 44) u92 92) u108 108),(R u1 Z41 1)⟩,⟨(R u65 Z845 65),(R Z4599 u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1700 65),Z5432,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2521 57),(R Z5846 u127 127),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u71 Z318 71),Z3923,(R (R Z7845 u44 44) u108 108),(R u71 Z318 71)⟩,⟨Z1060,Z4802,Z1060,Z1060⟩,⟨Z1848,Z5519,Z1848,Z1848⟩,⟨(R u84 Z2702 84),Z6923,(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨Z476,Z4283,Z476,Z476⟩,⟨(R u57 Z1242 57),Z5211,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2035,(R Z5644 u120 120),Z2035,Z2035⟩,⟨(R u121 Z3047 121),Z7112,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u78 Z684 78),Z4439,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u126 (R u78 Z1536 78) 126),Z5305,(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨(R Z2238 u108 108),(R Z5750 u120 120),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3434,(R (R Z7447 u28 28) u92 92),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z88,Z3719,(R (R Z7740 u28 28) u92 92),Z88⟩,⟨(R u84 Z891 84),(R Z4647 u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1751,(R Z5453 u127 127),Z1751,Z1751⟩,⟨(R u54 Z2579 54),(R (R Z6727 u44 44) u108 108),(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨(R u7 Z336 7),Z4030,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1105,Z4838,Z1105,Z1105⟩,⟨(R Z1897 u53 53),(R Z5553 u114 114),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6959,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨Z518,Z4318,Z518,Z518⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5233,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2077 u120 120),Z5678,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R (R (R Z3123 u92 92) u108 108) u122 122),(R (R Z7238 u28 28) u92 92),(R (R (R Z3123 u92 92) u108 108) u122 122),(R (R (R Z3123 u92 92) u108 108) u122 122)⟩⟩,⟨⟨(R u7 Z716 7),Z4483,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1568,(R Z5349 u120 120),Z1568,Z1568⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5774 u114 114),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3501,Z7506,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3575,(R (R Z7601 u44 44) u108 108),(R u1 Z13 1)⟩,⟨Z775,(R Z4532 u114 114),Z775,Z775⟩,⟨Z1614,(R Z5387 u120 120),Z1614,Z1614⟩,⟨Z2432,(R (R Z5804 u114 114) u120 120),Z2432,Z2432⟩⟩,⟨⟨Z194,Z3821,(R (R Z7766 u28 28) u92 92),Z194⟩,⟨(R u84 Z950 84),(R (R Z4689 u114 114) u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1794,(R Z5480 u127 127),Z1794,Z1794⟩,⟨Z2649,(R (R Z6845 u28 28) u92 92),Z2649,Z2649⟩⟩,⟨⟨(R u1 Z389 1),Z4216,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1161 71),Z4876,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1963,(R Z5595 u120 120),Z1963,Z1963⟩,⟨(R u54 Z2894 54),(R (R (R (R Z6997 u28 28) u44 44) u92 92) u108 108),(R u54 Z2894 54),(R u54 Z2894 54)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4367 u127 127),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1384,Z5266,Z1384,Z1384⟩,⟨(R u121 Z2123 121),(R Z5707 u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3326,Z7340,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3619,(R (R Z7647 u28 28) u92 92),(R u65 Z29 65)⟩,⟨(R u78 Z800 78),(R Z4568 u114 114),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R Z1658 u92 92),(R Z5415 u120 120),(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z5826 u114 114),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z290 78),Z3864,Z7810,(R u78 Z290 78)⟩,⟨(R u84 Z1019 84),Z4775,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1824,(R Z5502 u127 127),Z1824,Z1824⟩,⟨Z2668,Z6905,Z2668,Z2668⟩⟩,⟨⟨Z443,Z4255,Z443,Z443⟩,⟨(R Z1205 u20 20),(R (R Z4902 u120 120) u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u7 Z1997 7),(R Z5624 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3018,(R (R Z7031 u44 44) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u78 Z628 78),(R Z4411 u120 120),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R Z1473 u61 61),Z5290,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2189,(R Z5729 u120 120),Z2189,Z2189⟩,⟨Z3386,Z7389,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3668,Z7699,(R u1 Z45 1)⟩,⟨(R u65 Z853 65),(R Z4611 u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1706,(R Z5437 u114 114),Z1706,Z1706⟩,⟨(R u121 Z2548 121),(R (R Z5854 u114 114) u120 120),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z322 71),Z3990,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1070,(R Z4810 u120 120),Z1070,Z1070⟩,⟨Z1857,(R Z5531 u127 127),Z1857,Z1857⟩,⟨(R u117 Z2761 117),Z6929,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z480,(R Z4291 u114 114),Z480,Z480⟩,⟨(R u121 Z1265 121),(R Z5216 u114 114),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2045,(R Z5652 u127 127),Z2045,Z2045⟩,⟨(R u121 Z3060 121),(R (R Z7148 u44 44) u108 108),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4447 u114 114),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u126 Z1544 126),(R Z5312 u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2295,Z5754,Z2295,Z2295⟩,⟨Z3445,(R (R Z7451 u28 28) u92 92),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3737,(R (R Z7745 u28 28) u92 92),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z902 84),Z4654,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1760,Z5457,Z1760,Z1760⟩,⟨Z2619,(R (R Z6769 u28 28) u92 92),Z2619,Z2619⟩⟩,⟨⟨(R u7 Z340 7),(R Z4046 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1124 u118 118),(R Z4846 u120 120),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1902,(R Z5560 u114 114),Z1902,Z1902⟩,⟨Z2834,Z6973,Z2834,Z2834⟩⟩,⟨⟨Z525,Z4326,Z525,Z525⟩,⟨Z1322,Z5237,Z1322,Z1322⟩,⟨(R Z2081 u120 120),Z5682,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7250 u28 28) u92 92),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4501 u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1574,(R Z5360 u120 120),Z1574,Z1574⟩,⟨Z2401,(R Z5780 u120 120),Z2401,Z2401⟩,⟨Z3519,(R (R Z7518 u44 44) u108 108),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3593,Z7615,(R u1 Z17 1)⟩,⟨(R Z780 u14 14),(R Z4543 u120 120),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5391 u114 114),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2448 u127 127),Z5809,(R Z2448 u127 127),(R Z2448 u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3830,(R (R Z7778 u44 44) u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z997 84),(R Z4699 u120 120),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1802,Z5486,Z1802,Z1802⟩,⟨Z2656,Z6858,Z2656,Z2656⟩⟩,⟨⟨(R u1 Z402 1),Z4227,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u71 Z1169 71),(R Z4883 u114 114),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z1975 u110 110) u118 118),Z5599,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u57 Z2941 57),Z7002,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z577,Z4375,Z577,Z577⟩,⟨(R Z1388 u92 92),(R Z5271 u114 114),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2131,Z5712,Z2131,Z2131⟩,⟨Z3339,(R (R Z7354 u28 28) u92 92),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3635,Z7654,(R u65 Z33 65)⟩,⟨Z809,Z4582,Z809,Z809⟩,⟨(R u1 Z1672 1),Z5421,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2500,(R Z5835 u120 120),Z2500,Z2500⟩⟩,⟨⟨Z296,Z3880,(R (R Z7827 u44 44) u108 108),Z296⟩,⟨Z1023,Z4782,Z1023,Z1023⟩,⟨Z1831,Z5509,Z1831,Z1831⟩,⟨Z2674,Z6911,Z2674,Z2674⟩⟩,⟨⟨Z460,Z4263,Z460,Z460⟩,⟨(R u84 Z1213 84),Z5200,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u71 Z2013 71),(R Z5632 u114 114),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3022 57),(R (R Z7043 u28 28) u92 92),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4419 u127 127),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1490,(R Z5295 u120 120),Z1490,Z1490⟩,⟨(R Z2210 u44 44),Z5736,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3413,Z7420,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3696,(R (R Z7728 u44 44) u108 108),(R u65 Z65 65)⟩,⟨Z864,Z4621,Z864,Z864⟩,⟨Z1724,(R Z5442 u127 127),Z1724,Z1724⟩,⟨Z2563,(R (R (R Z5861 u114 114) u120 120) u127 127),Z2563,Z2563⟩⟩,⟨⟨(R u71 Z327 71),Z4006,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1082,(R Z4820 u114 114),Z1082,Z1082⟩,⟨(R Z1866 u108 108),Z5535,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z6940,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u78 Z484 78),(R Z4303 u120 120),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R u121 Z1274 121),Z5222,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2054,(R Z5662 u127 127),Z2054,Z2054⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z7178 u28 28) u92 92),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4462,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1554,(R Z5321 u114 114),Z1554,Z1554⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5760 u127 127),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3470,Z7472,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3757,(R (R (R (R Z7750 u28 28) u44 44) u92 92) u108 108),(R u71 (R u65 Z127 65) 71)⟩,⟨Z917,(R Z4670 u127 127),Z917,Z917⟩,⟨(R Z1764 u114 114),Z5462,(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨Z2632,Z6798,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z344 7),Z4196,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1128 u118 118),(R Z4853 u114 114),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u117 Z1911 117),(R Z5571 u127 127),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R Z2849 u53 53),Z6979,(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨Z538,Z4334,Z538,Z538⟩,⟨(R Z1339 u122 122),Z5245,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u57 Z2089 57),(R Z5687 u114 114),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3302 126),(R (R Z7255 u28 28) u92 92),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z739 71),Z4506,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1582,Z5364,Z1582,Z1582⟩,⟨Z2407,(R (R Z5787 u120 120) u127 127),Z2407,Z2407⟩,⟨Z3545,(R (R Z7529 u28 28) u92 92),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3610,Z7630,(R u65 Z21 65)⟩,⟨(R u78 Z787 78),(R Z4551 u127 127),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1641,(R Z5400 u120 120),Z1641,Z1641⟩,⟨(R Z2452 u127 127),(R Z5816 u127 127),(R Z2452 u127 127),(R Z2452 u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3840,(R (R Z7791 u44 44) u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1003 84),(R Z4723 u120 120),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1814,Z5492,Z1814,Z1814⟩,⟨Z2660,(R (R Z6865 u44 44) u108 108),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z422 65),(R Z4241 u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1175 71),(R Z4889 u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1984 7),(R Z5605 u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7006,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R (R Z595 u92 92) u108 108),Z4386,(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,⟨(R Z1392 u92 92),Z5277,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5717,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3353,(R (R (R (R Z7358 u28 28) u44 44) u92 92) u108 108),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3647,(R (R Z7682 u44 44) u108 108),(R u1 Z37 1)⟩,⟨(R u1 Z823 1),Z4590,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1692 65),Z5426,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2506 u108 108) u110 110),(R (R Z5840 u114 114) u120 120),(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩⟩,⟨⟨(R u7 Z310 7),Z3885,Z7831,(R u7 Z310 7)⟩,⟨(R u117 Z1053 117),Z4797,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1842 u44 44),Z5514,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2683,Z6919,Z2683,Z2683⟩⟩,⟨⟨Z469,Z4274,Z469,Z469⟩,⟨(R u84 Z1225 84),(R Z5207 u127 127),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u71 Z2021 71),(R Z5638 u114 114),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3032 57),Z7084,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u78 Z679 78),Z4431,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R Z1498 u125 125),(R (R Z5300 u114 114) u120 120),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2230,(R Z5741 u114 114),Z2230,Z2230⟩,⟨Z3425,(R (R Z7440 u44 44) u108 108),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3712,(R (R Z7735 u28 28) u92 92),(R u65 Z69 65)⟩,⟨Z882,(R Z4637 u120 120),Z882,Z882⟩,⟨Z1739,Z5447,Z1739,Z1739⟩,⟨Z2570,(R Z5868 u127 127),Z2570,Z2570⟩⟩,⟨⟨(R u71 Z331 71),Z4018,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u54 Z1089 54),Z4831,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R Z1870 u108 108),(R Z5541 u127 127),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u62 (R u54 Z2786 54) 62),Z6953,(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩⟩,⟨⟨Z493,(R Z4311 u127 127),Z493,Z493⟩,⟨(R u121 Z1280 121),Z5227,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2067,Z5672,Z2067,Z2067⟩,⟨(R (R Z3118 u108 108) u122 122),(R (R Z7205 u28 28) u92 92),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u7 Z707 7),Z4471,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1560,(R Z5334 u114 114),Z1560,Z1560⟩,⟨Z2332,(R Z5767 u127 127),Z2332,Z2332⟩,⟨Z3491,(R (R Z7485 u44 44) u108 108),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3762,(R (R Z7754 u28 28) u92 92),(R Z164 u20 20)⟩,⟨(R Z938 u20 20),(R (R Z4681 u114 114) u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1770,Z5471,Z1770,Z1770⟩,⟨Z2637,(R (R Z6825 u44 44) u108 108),Z2637,Z2637⟩⟩,⟨⟨(R u71 Z364 71),Z4206,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1139 7),(R Z4865 u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1925,(R (R Z5576 u114 114) u127 127),Z1925,Z1925⟩,⟨(R u54 Z2879 54),Z6987,(R u54 Z2879 54),(R u54 Z2879 54)⟩⟩,⟨⟨Z544,Z4343,Z544,Z544⟩,⟨Z1361,(R Z5255 u120 120),Z1361,Z1361⟩,⟨(R u57 Z2099 57),(R Z5693 u114 114),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3317,(R (R Z7288 u44 44) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z746 71),Z4519,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1591,Z5371,Z1591,Z1591⟩,⟨Z2417,Z5791,Z2417,Z2417⟩,⟨Z3550,(R (R Z7561 u44 44) u108 108),Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3570,(R (R Z7595 u28 28) u92 92),(R u1 Z5 1)⟩,⟨Z758,(R Z4529 u114 114),Z758,Z758⟩,⟨(R Z1604 u127 127),Z5382,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2428,(R Z5799 u120 120),Z2428,Z2428⟩⟩,⟨⟨(R u84 Z186 84),Z3787,(R (R (R (R Z7763 u28 28) u44 44) u92 92) u108 108),(R u84 Z186 84)⟩,⟨(R u84 Z945 84),(R Z4686 u114 114),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1790,Z5476,Z1790,Z1790⟩,⟨Z2645,(R (R Z6841 u28 28) u92 92),Z2645,Z2645⟩⟩,⟨⟨(R u71 Z369 71),Z4213,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1148 7),(R Z4873 u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1951,(R Z5586 u127 127),Z1951,Z1951⟩,⟨Z2888,(R (R Z6994 u28 28) u92 92),Z2888,Z2888⟩⟩,⟨⟨Z551,(R Z4359 u120 120),Z551,Z551⟩,⟨Z1378,(R Z5262 u114 114),Z1378,Z1378⟩,⟨(R u121 Z2117 121),Z5700,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3322,Z7314,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3615,Z7641,(R u65 Z26 65)⟩,⟨(R u78 Z797 78),(R Z4565 u114 114),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R Z1654 u92 92),(R (R Z5407 u114 114) u127 127),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z5822 u127 127),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z287 78),Z3861,(R (R Z7799 u44 44) u108 108),(R u78 Z287 78)⟩,⟨(R u84 Z1015 84),Z4771,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1819,(R (R Z5498 u114 114) u127 127),Z1819,Z1819⟩,⟨Z2665,(R (R Z6879 u44 44) u108 108),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z431 65),(R Z4249 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1202,Z4896,Z1202,Z1202⟩,⟨(R u7 Z1993 7),(R Z5616 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2962 121),(R (R Z7023 u44 44) u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z620 u14 14),(R Z4397 u114 114),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5285,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),(R Z5724 u127 127),(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,⟨Z3382,Z7383,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3663,(R (R Z7694 u28 28) u92 92),(R u1 Z42 1)⟩,⟨(R u65 Z847 65),(R Z4600 u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1701 65),Z5433,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2522 57),(R Z5850 u120 120),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u71 Z319 71),Z3982,(R (R Z7849 u44 44) u108 108),(R u71 Z319 71)⟩,⟨(R u117 Z1062 117),Z4806,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1850,(R Z5526 u114 114),Z1850,Z1850⟩,⟨(R u84 Z2712 84),Z6925,(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨(R u78 Z477 78),Z4284,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R u57 Z1244 57),Z5212,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2041,(R Z5646 u127 127),Z2041,Z2041⟩,⟨(R u121 Z3048 121),(R (R Z7118 u28 28) u92 92),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u78 Z686 78),Z4443,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u126 Z1539 126),(R Z5306 u127 127),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R Z2239 u108 108),(R (R Z5751 u120 120) u127 127),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3437,(R (R Z7448 u28 28) u92 92),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3722,(R (R Z7742 u28 28) u92 92),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z892 84),(R Z4650 u114 114),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1753,Z5454,Z1753,Z1753⟩,⟨(R Z2584 u58 58),(R (R Z6738 u28 28) u92 92),(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4038 u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1107,Z4839,Z1107,Z1107⟩,⟨Z1898,(R Z5556 u120 120),Z1898,Z1898⟩,⟨Z2825,(R (R Z6961 u28 28) u92 92),Z2825,Z2825⟩⟩,⟨⟨Z519,Z4319,Z519,Z519⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5234 u127 127),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2078,(R Z5679 u127 127),Z2078,Z2078⟩,⟨(R u126 Z3203 126),(R (R Z7244 u44 44) u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4490 u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1569,Z5352,Z1569,Z1569⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z5776 u114 114) u120 120),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3503,(R (R Z7508 u44 44) u108 108),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3579,Z7603,(R u1 Z14 1)⟩,⟨Z777,Z4534,Z777,Z777⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5388,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2434,(R Z5805 u114 114),Z2434,Z2434⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3823,(R (R Z7768 u28 28) u92 92),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z952 84),(R (R Z4690 u114 114) u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1796,Z5481,Z1796,Z1796⟩,⟨Z2651,(R (R Z6846 u28 28) u92 92),Z2651,Z2651⟩⟩,⟨⟨(R u1 Z392 1),Z4219,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1163 71),(R Z4877 u114 114),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z1971 u110 110) u118 118),Z5596,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2897,(R (R Z6998 u28 28) u92 92),Z2897,Z2897⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4370,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1385,(R Z5267 u127 127),Z1385,Z1385⟩,⟨(R u121 Z2125 121),Z5709,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3327,(R (R Z7343 u28 28) u92 92),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3620,(R (R (R (R Z7648 u28 28) u44 44) u92 92) u108 108),(R u65 Z30 65)⟩,⟨Z801,(R Z4577 u120 120),Z801,Z801⟩,⟨(R u1 Z1663 1),(R (R Z5416 u120 120) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2488,(R (R Z5827 u114 114) u127 127),Z2488,Z2488⟩⟩,⟨⟨(R u78 Z291 78),Z3866,(R (R Z7813 u44 44) u108 108),(R u78 Z291 78)⟩,⟨(R (R u84 Z1020 84) u92 92),Z4776,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨Z1825,(R Z5506 u120 120),Z1825,Z1825⟩,⟨Z2669,Z6906,Z2669,Z2669⟩⟩,⟨⟨Z450,Z4258,Z450,Z450⟩,⟨(R Z1207 u20 20),Z5197,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u71 Z2007 71),Z5625,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3019 57),(R (R Z7033 u44 44) u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u78 Z629 78),(R Z4412 u120 120),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1484,(R Z5291 u127 127),Z1484,Z1484⟩,⟨Z2202,(R Z5731 u127 127),Z2202,Z2202⟩,⟨Z3388,Z7396,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3670,(R (R Z7701 u44 44) u108 108),(R u65 Z62 65)⟩,⟨(R u65 Z854 65),Z4614,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1712,Z5438,Z1712,Z1712⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5855 u114 114),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u71 Z324 71),Z3994,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1076,Z4811,Z1076,Z1076⟩,⟨Z1860,Z5532,Z1860,Z1860⟩,⟨(R u117 Z2764 117),Z6930,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z481,(R Z4292 u114 114),Z481,Z481⟩,⟨(R u121 Z1268 121),(R Z5219 u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2047,(R Z5657 u114 114),Z2047,Z2047⟩,⟨(R Z3069 u127 127),(R (R Z7154 u44 44) u108 108),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u78 Z695 78),Z4450,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u126 (R u78 Z1545 78) 126),Z5315,(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨Z2308,(R Z5755 u114 114),Z2308,Z2308⟩,⟨Z3446,(R (R Z7452 u28 28) u92 92),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3739,(R (R Z7746 u28 28) u92 92),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z904 84),(R Z4662 u120 120),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1761 u114 114),(R Z5458 u114 114),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2620,(R (R Z6783 u28 28) u92 92),Z2620,Z2620⟩⟩,⟨⟨(R u7 Z341 7),Z4191,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1125 u118 118),Z4847,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u117 Z1903 117),(R Z5563 u120 120),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2842,Z6975,Z2842,Z2842⟩⟩,⟨⟨Z526,Z4327,Z526,Z526⟩,⟨(R (R Z1336 u92 92) u122 122),Z5240,(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,⟨(R Z2082 u120 120),(R Z5684 u120 120),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7252 u28 28) u92 92),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4502 u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1579,Z5361,Z1579,Z1579⟩,⟨Z2402,Z5781,Z2402,Z2402⟩,⟨Z3521,Z7520,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3595,(R (R Z7623 u44 44) u108 108),(R u1 Z18 1)⟩,⟨(R Z781 u14 14),(R Z4544 u120 120),(R Z781 u14 14),(R Z781 u14 14)⟩,⟨Z1634,(R Z5394 u120 120),Z1634,Z1634⟩,⟨Z2449,(R Z5810 u127 127),Z2449,Z2449⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3833,Z7780,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z999 84),Z4702,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1803,(R Z5488 u114 114),Z1803,Z1803⟩,⟨Z2657,(R (R Z6859 u44 44) u108 108),Z2657,Z2657⟩⟩,⟨⟨(R u65 Z415 65),(R Z4229 u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1171 71),Z4884,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z1976 u110 110) u118 118),Z5600,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u57 Z2945 57),Z7003,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z583,Z4379,Z583,Z583⟩,⟨(R Z1389 u92 92),(R Z5274 u120 120),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2136,(R Z5714 u120 120),Z2136,Z2136⟩,⟨Z3341,(R (R Z7355 u28 28) u92 92),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3642,(R (R Z7663 u44 44) u108 108),(R u65 Z34 65)⟩,⟨(R u1 Z814 1),(R Z4585 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1674 1),Z5422,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2501 u108 108) u110 110),(R (R Z5836 u120 120) u127 127),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩⟩,⟨⟨(R u7 Z302 7),Z3881,(R (R Z7828 u44 44) u108 108),(R u7 Z302 7)⟩,⟨Z1044,(R Z4783 u127 127),Z1044,Z1044⟩,⟨Z1834,Z5510,Z1834,Z1834⟩,⟨Z2677,(R (R Z6913 u44 44) u108 108),Z2677,Z2677⟩⟩,⟨⟨(R Z461 u14 14),Z4266,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u84 Z1219 84),(R Z5202 u114 114),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u71 Z2016 71),Z5633,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3029 57),Z7062,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z641,(R Z4420 u127 127),Z641,Z641⟩,⟨(R Z1495 u125 125),Z5296,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2212 u44 44),(R Z5737 u127 127),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3415,Z7421,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3707,(R (R Z7729 u44 44) u108 108),(R u65 Z66 65)⟩,⟨Z869,Z4623,Z869,Z869⟩,⟨Z1726,Z5443,Z1726,Z1726⟩,⟨Z2564,(R (R Z5862 u114 114) u127 127),Z2564,Z2564⟩⟩,⟨⟨(R u71 Z328 71),Z4010,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u54 Z1083 54),(R Z4823 u120 120),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z1867,(R Z5536 u114 114),Z1867,Z1867⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R Z6942 u44 44) u108 108),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u78 Z485 78),(R Z4304 u120 120),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R u121 Z1276 121),Z5224,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2057,(R Z5666 u114 114),Z2057,Z2057⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z7192 u28 28) u92 92),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z4466 u127 127),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1557,(R Z5324 u120 120),Z1557,Z1557⟩,⟨(R (R Z2319 u46 46) u61 61),Z5761,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3471,(R (R Z7479 u44 44) u108 108),Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z141,Z3758,(R (R Z7751 u28 28) u92 92),Z141⟩,⟨Z928,(R Z4671 u127 127),Z928,Z928⟩,⟨Z1765,(R Z5463 u127 127),Z1765,Z1765⟩,⟨Z2633,(R (R Z6802 u44 44) u108 108),Z2633,Z2633⟩⟩,⟨⟨(R u71 Z361 71),Z4199,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1132 7),(R Z4856 u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u117 Z1914 117),(R Z5572 u114 114),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2863 117),Z6980,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z540,Z4335,Z540,Z540⟩,⟨(R (R Z1340 u92 92) u122 122),(R Z5246 u127 127),(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩,⟨(R u57 Z2091 57),(R Z5690 u120 120),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3303 126),(R (R Z7261 u44 44) u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4510 u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1584,Z5365,Z1584,Z1584⟩,⟨Z2409,(R Z5788 u127 127),Z2409,Z2409⟩,⟨Z3546,(R (R Z7530 u28 28) u92 92),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3611,Z7631,(R u65 Z22 65)⟩,⟨(R u78 Z788 78),Z4554,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1642,(R Z5402 u127 127),Z1642,Z1642⟩,⟨(R Z2453 u127 127),(R Z5817 u114 114),(R Z2453 u127 127),(R Z2453 u127 127)⟩⟩,⟨⟨Z247,Z3854,(R (R Z7792 u44 44) u108 108),Z247⟩,⟨(R u84 Z1006 84),(R Z4724 u120 120),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1815,(R Z5493 u127 127),Z1815,Z1815⟩,⟨Z2661,Z6867,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z424 65),(R Z4243 u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1182,(R (R Z4891 u114 114) u120 120),Z1182,Z1182⟩,⟨(R u7 Z1986 7),Z5606,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2955 121),Z7013,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z596 u92 92) u108 108),Z4387,(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,⟨Z1393,Z5278,Z1393,Z1393⟩,⟨(R (R Z2160 u44 44) u58 58),Z5718,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3355,(R (R Z7359 u28 28) u92 92),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3649,(R (R Z7690 u28 28) u92 92),(R u1 Z38 1)⟩,⟨(R u1 Z825 1),Z4591,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1694 65),(R Z5428 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2507,(R Z5841 u114 114),Z2507,Z2507⟩⟩,⟨⟨(R u7 Z314 7),Z3886,(R (R Z7838 u44 44) u108 108),(R u7 Z314 7)⟩,⟨Z1054,(R Z4798 u127 127),Z1054,Z1054⟩,⟨(R Z1844 u44 44),(R Z5515 u114 114),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R Z2691 u20 20),Z6920,(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨Z470,Z4275,Z470,Z470⟩,⟨(R Z1232 u120 120),Z5208,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u71 Z2022 71),(R (R Z5640 u114 114) u120 120),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3033 57),(R (R Z7085 u28 28) u92 92),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u78 Z680 78),Z4434,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u126 Z1530 126),(R Z5301 u114 114),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2233,(R (R Z5742 u114 114) u127 127),Z2233,Z2233⟩,⟨Z3427,(R (R Z7444 u28 28) u92 92),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3713,(R (R (R (R Z7737 u28 28) u44 44) u92 92) u108 108),(R u65 Z70 65)⟩,⟨Z884,(R Z4639 u120 120),Z884,Z884⟩,⟨Z1740,(R Z5448 u114 114),Z1740,Z1740⟩,⟨(R u54 Z2572 54),(R (R Z5872 u120 120) u127 127),(R u54 Z2572 54),(R u54 Z2572 54)⟩⟩,⟨⟨(R u71 Z332 71),Z4023,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u54 Z1092 54),(R Z4832 u114 114),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z1871,(R Z5545 u114 114),Z1871,Z1871⟩,⟨(R u62 (R u54 Z2787 54) 62),(R (R Z6955 u44 44) u108 108),(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩⟩,⟨⟨Z503,Z4314,Z503,Z503⟩,⟨Z1282,Z5228,Z1282,Z1282⟩,⟨Z2069,Z5673,Z2069,Z2069⟩,⟨(R (R Z3119 u92 92) u122 122),(R (R Z7211 u44 44) u108 108),(R (R Z3119 u92 92) u122 122),(R (R Z3119 u92 92) u122 122)⟩⟩,⟨⟨(R u7 Z710 7),Z4474,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1562,(R Z5337 u120 120),Z1562,Z1562⟩,⟨Z2334,(R Z5768 u114 114),Z2334,Z2334⟩,⟨Z3495,Z7488,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3763,(R (R (R (R Z7755 u28 28) u44 44) u92 92) u108 108),(R Z166 u20 20)⟩,⟨(R Z940 u20 20),(R (R Z4682 u114 114) u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1773,(R Z5472 u127 127),Z1773,Z1773⟩,⟨Z2638,(R (R Z6829 u28 28) u92 92),Z2638,Z2638⟩⟩,⟨⟨(R u71 Z365 71),Z4209,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1141 7),(R Z4867 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1928,(R Z5578 u120 120),Z1928,Z1928⟩,⟨(R u54 Z2881 54),(R (R Z6988 u44 44) u108 108),(R u54 Z2881 54),(R u54 Z2881 54)⟩⟩,⟨⟨Z545,(R Z4346 u114 114),Z545,Z545⟩,⟨(R Z1363 u28 28),(R Z5257 u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u57 Z2100 57),(R (R Z5695 u114 114) u120 120),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3318,(R (R Z7289 u44 44) u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z748 71),Z4520,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1600,(R Z5372 u127 127),Z1600,Z1600⟩,⟨Z2418,(R Z5793 u120 120),Z2418,Z2418⟩,⟨Z3563,(R (R Z7590 u28 28) u92 92),Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3572,(R (R Z7596 u28 28) u92 92),(R u1 Z6 1)⟩,⟨Z764,(R Z4530 u114 114),Z764,Z764⟩,⟨(R Z1605 u127 127),Z5383,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2429,Z5800,Z2429,Z2429⟩⟩,⟨⟨(R u84 Z187 84),Z3789,(R (R (R (R Z7764 u28 28) u44 44) u92 92) u108 108),(R u84 Z187 84)⟩,⟨(R u84 Z947 84),(R Z4687 u114 114),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1792,(R Z5478 u120 120),Z1792,Z1792⟩,⟨Z2646,(R (R Z6842 u28 28) u92 92),Z2646,Z2646⟩⟩,⟨⟨(R u71 Z370 71),Z4214,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1149 7),Z4874,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1954,(R Z5592 u114 114),Z1954,Z1954⟩,⟨(R u54 Z2890 54),(R (R Z6995 u28 28) u92 92),(R u54 Z2890 54),(R u54 Z2890 54)⟩⟩,⟨⟨Z557,Z4362,Z557,Z557⟩,⟨Z1379,Z5263,Z1379,Z1379⟩,⟨(R u121 Z2119 121),(R Z5705 u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3323,(R (R Z7333 u28 28) u92 92),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3616,(R (R Z7645 u28 28) u92 92),(R u65 Z27 65)⟩,⟨(R u78 Z798 78),(R Z4566 u114 114),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R Z1655 u92 92),(R Z5409 u120 120),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z5823 u114 114),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z288 78),Z3862,Z7801,(R u78 Z288 78)⟩,⟨(R (R u84 Z1017 84) u92 92),Z4773,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1821,(R Z5500 u120 120),Z1821,Z1821⟩,⟨Z2666,(R (R Z6897 u44 44) u108 108),Z2666,Z2666⟩⟩,⟨⟨Z436,(R Z4251 u127 127),Z436,Z436⟩,⟨(R Z1203 u20 20),(R Z4897 u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1995 7),(R Z5619 u114 114),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2963 121),(R (R Z7027 u44 44) u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z621 u14 14),(R Z4399 u114 114),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5286 u114 114),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2187 u110 110) u122 122),Z5725,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3384,(R (R Z7384 u44 44) u108 108),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3665,(R (R Z7695 u28 28) u92 92),(R u1 Z43 1)⟩,⟨(R u65 Z849 65),Z4602,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1703 65),Z5434,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z5851 u120 120) u127 127),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u71 Z320 71),Z3983,(R (R Z7851 u44 44) u108 108),(R u71 Z320 71)⟩,⟨(R u117 Z1064 117),(R Z4807 u114 114),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1851,(R Z5529 u120 120),Z1851,Z1851⟩,⟨(R (R Z2713 u114 114) u120 120),Z6926,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4289 u114 114),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u57 Z1245 57),Z5214,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2042,(R Z5650 u120 120),Z2042,Z2042⟩,⟨(R u121 Z3058 121),(R (R (R (R Z7133 u28 28) u44 44) u92 92) u108 108),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4445 u114 114),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u126 Z1541 126),(R Z5310 u120 120),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2240 u108 108),(R Z5752 u127 127),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3441,(R (R (R (R Z7449 u28 28) u44 44) u92 92) u108 108),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3733,(R (R Z7743 u28 28) u92 92),(R u7 (R u1 Z99 1) 7)⟩,⟨Z895,(R Z4651 u114 114),Z895,Z895⟩,⟨Z1756,Z5455,Z1756,Z1756⟩,⟨Z2613,(R (R Z6744 u44 44) u108 108),Z2613,Z2613⟩⟩,⟨⟨(R u7 Z338 7),(R Z4039 u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1108,Z4842,Z1108,Z1108⟩,⟨Z1899,Z5557,Z1899,Z1899⟩,⟨Z2830,Z6968,Z2830,Z2830⟩⟩,⟨⟨Z522,Z4322,Z522,Z522⟩,⟨(R (R Z1312 u28 28) u58 58),Z5235,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2079 u120 120),Z5680,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126),(R (R Z7248 u28 28) u92 92),(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126),(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4492 u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1571,Z5355,Z1571,Z1571⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z5777 u114 114),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3505,Z7510,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3589,Z7604,(R u1 Z15 1)⟩,⟨Z778,(R Z4541 u120 120),Z778,Z778⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5389 u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2438,(R (R Z5806 u114 114) u127 127),Z2438,Z2438⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3824,Z7771,(R u7 (R u1 Z205 1) 7)⟩,⟨Z958,(R (R Z4691 u114 114) u127 127),Z958,Z958⟩,⟨Z1797,(R Z5482 u114 114),Z1797,Z1797⟩,⟨Z2652,(R (R Z6852 u44 44) u108 108),Z2652,Z2652⟩⟩,⟨⟨(R u1 Z396 1),Z4223,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u71 Z1165 71),(R Z4880 u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z1973 u118 118),(R Z5597 u127 127),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z2939 57),(R (R Z6999 u28 28) u92 92),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z573,Z4371,Z573,Z573⟩,⟨Z1386,Z5268,Z1386,Z1386⟩,⟨(R u121 Z2126 121),Z5710,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3333,Z7350,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3632,(R (R Z7649 u28 28) u92 92),(R u65 Z31 65)⟩,⟨Z802,(R Z4578 u120 120),Z802,Z802⟩,⟨(R u1 Z1666 1),Z5419,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2489,(R Z5829 u120 120),Z2489,Z2489⟩⟩,⟨⟨Z292,Z3868,(R (R Z7823 u44 44) u108 108),Z292⟩,⟨(R (R u84 Z1021 84) u92 92),(R Z4778 u114 114),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨Z1828,(R (R Z5507 u120 120) u127 127),Z1828,Z1828⟩,⟨Z2671,(R (R Z6907 u28 28) u92 92),Z2671,Z2671⟩⟩,⟨⟨Z454,Z4259,Z454,Z454⟩,⟨(R u84 Z1209 84),Z5198,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u71 Z2010 71),(R Z5626 u114 114),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3020 57),Z7034,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u78 Z631 78),Z4416,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1485,(R Z5292 u114 114),Z1485,Z1485⟩,⟨Z2204,(R Z5732 u114 114),Z2204,Z2204⟩,⟨Z3390,(R (R Z7407 u44 44) u108 108),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3689,(R (R Z7723 u44 44) u108 108),(R u65 Z63 65)⟩,⟨(R u65 Z856 65),(R Z4618 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1714,(R Z5440 u120 120),Z1714,Z1714⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z5856 u114 114) u127 127),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u71 Z325 71),Z3998,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1077,(R Z4812 u127 127),Z1077,Z1077⟩,⟨Z1863,Z5533,Z1863,Z1863⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z6931,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨Z482,Z4294,Z482,Z482⟩,⟨(R u121 Z1270 121),Z5220,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2048,(R Z5660 u120 120),Z2048,Z2048⟩,⟨Z3071,(R (R Z7163 u44 44) u108 108),Z3071,Z3071⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z4458 u120 120),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5316,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2310,(R Z5758 u120 120),Z2310,Z2310⟩,⟨Z3447,(R (R Z7457 u44 44) u108 108),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3754,(R (R Z7748 u28 28) u92 92),(R u71 (R u65 Z125 65) 71)⟩,⟨Z907,(R Z4663 u120 120),Z907,Z907⟩,⟨(R Z1762 u114 114),Z5459,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2623,Z6790,Z2623,Z2623⟩⟩,⟨⟨(R u7 Z342 7),Z4192,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1126 u118 118),Z4850,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u117 Z1905 117),(R Z5566 u114 114),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2843,Z6976,Z2843,Z2843⟩⟩,⟨⟨Z529,Z4330,Z529,Z529⟩,⟨(R (R Z1337 u92 92) u122 122),(R Z5241 u114 114),(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩,⟨Z2083,Z5685,Z2083,Z2083⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R (R (R Z7253 u28 28) u44 44) u92 92) u108 108),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4503 u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1580,(R Z5362 u127 127),Z1580,Z1580⟩,⟨Z2403,(R Z5782 u127 127),Z2403,Z2403⟩,⟨Z3522,(R (R Z7524 u28 28) u92 92),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3596,(R (R Z7627 u44 44) u108 108),(R u65 Z19 65)⟩,⟨(R Z784 u14 14),Z4546,(R Z784 u14 14),(R Z784 u14 14)⟩,⟨Z1635,(R Z5396 u127 127),Z1635,Z1635⟩,⟨(R Z2450 u127 127),(R Z5814 u120 120),(R Z2450 u127 127),(R Z2450 u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3835,Z7781,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1000 84),(R Z4706 u127 127),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1805,Z5489,Z1805,Z1805⟩,⟨Z2658,Z6861,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z418 65),(R Z4231 u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1172 71),(R Z4886 u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1977,Z5601,Z1977,Z1977⟩,⟨(R u57 Z2946 57),Z7004,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z593 u92 92),Z4382,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R Z1390 u92 92),Z5275,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2145,Z5715,Z2145,Z2145⟩,⟨Z3351,(R (R Z7356 u28 28) u92 92),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z35,Z3644,(R (R Z7669 u44 44) u108 108),Z35⟩,⟨(R u1 Z817 1),(R Z4586 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1675 1),Z5424,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2502 u108 108) u110 110),(R Z5837 u127 127),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩⟩,⟨⟨(R u7 Z304 7),Z3882,(R (R Z7829 u44 44) u108 108),(R u7 Z304 7)⟩,⟨(R Z1046 u53 53),(R Z4793 u114 114),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1837,Z5511,Z1837,Z1837⟩,⟨Z2678,Z6916,Z2678,Z2678⟩⟩,⟨⟨(R Z462 u14 14),Z4270,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u84 Z1220 84),(R Z5205 u120 120),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u71 Z2018 71),(R Z5635 u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3030 57),(R (R Z7072 u28 28) u92 92),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z644,Z4426,Z644,Z644⟩,⟨(R Z1496 u125 125),(R Z5297 u127 127),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2213 u44 44),(R Z5738 u114 114),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3422,(R (R Z7424 u28 28) u92 92),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3708,(R (R Z7733 u28 28) u92 92),(R u65 Z67 65)⟩,⟨Z873,(R Z4627 u114 114),Z873,Z873⟩,⟨Z1729,Z5444,Z1729,Z1729⟩,⟨(R u54 Z2566 54),(R Z5866 u120 120),(R u54 Z2566 54),(R u54 Z2566 54)⟩⟩,⟨⟨(R u71 Z329 71),Z4014,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u54 Z1086 54),Z4824,(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R Z1868 u108 108),(R Z5539 u120 120),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R u117 Z2771 117) u125 125),Z6947,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z486,Z4306,Z486,Z486⟩,⟨(R u121 Z1277 121),Z5225,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2058,(R Z5669 u120 120),Z2058,Z2058⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z7203,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z4467 u127 127),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1558,(R Z5326 u127 127),Z1558,Z1558⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5762 u114 114),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3472,(R (R Z7483 u44 44) u108 108),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3759,(R (R Z7752 u28 28) u92 92),(R Z162 u20 20)⟩,⟨Z932,(R Z4674 u114 114),Z932,Z932⟩,⟨Z1767,(R Z5467 u114 114),Z1767,Z1767⟩,⟨Z2634,(R (R Z6808 u28 28) u92 92),Z2634,Z2634⟩⟩,⟨⟨(R u71 Z362 71),Z4200,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1135 7),(R Z4858 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1919,(R (R Z5574 u114 114) u120 120),Z1919,Z1919⟩,⟨(R u117 Z2864 117),Z6981,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z541,Z4338,Z541,Z541⟩,⟨Z1341,Z5247,Z1341,Z1341⟩,⟨(R u57 Z2095 57),Z5691,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3306 126),(R (R Z7283 u44 44) u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z742 71),Z4515,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1585,(R Z5367 u114 114),Z1585,Z1585⟩,⟨Z2411,Z5789,Z2411,Z2411⟩,⟨Z3547,(R (R Z7535 u44 44) u108 108),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3612,(R (R Z7633 u28 28) u92 92),(R u65 Z23 65)⟩,⟨Z790,Z4558,Z790,Z790⟩,⟨Z1646,(R Z5403 u114 114),Z1646,Z1646⟩,⟨Z2454,Z5818,Z2454,Z2454⟩⟩,⟨⟨(R Z268 u14 14),Z3858,(R (R Z7793 u44 44) u108 108),(R Z268 u14 14)⟩,⟨(R u84 Z1008 84),(R (R Z4726 u120 120) u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1816,(R Z5494 u114 114),Z1816,Z1816⟩,⟨Z2662,(R (R Z6874 u44 44) u108 108),Z2662,Z2662⟩⟩,⟨⟨(R u65 Z427 65),(R Z4244 u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1191,(R Z4892 u114 114),Z1191,Z1191⟩,⟨(R u7 Z1987 7),(R Z5607 u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2956 121),(R (R Z7018 u44 44) u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z597 u92 92) u108 108),Z4391,(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,⟨Z1447,(R Z5279 u114 114),Z1447,Z1447⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z5719 u114 114),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3357,(R (R Z7361 u28 28) u92 92),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3651,(R (R Z7691 u28 28) u92 92),(R u1 Z39 1)⟩,⟨(R u65 Z840 65),Z4595,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1695 65),Z5429,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2509 57),(R (R Z5842 u114 114) u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z315 7),Z3895,(R (R Z7843 u44 44) u108 108),(R u7 Z315 7)⟩,⟨(R u117 Z1056 117),Z4799,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1845,Z5516,Z1845,Z1845⟩,⟨Z2700,Z6921,Z2700,Z2700⟩⟩,⟨⟨(R u78 Z472 78),Z4278,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1235,Z5209,Z1235,Z1235⟩,⟨(R u71 Z2023 71),(R Z5641 u114 114),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3034 57),Z7107,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u78 Z681 78),Z4435,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u126 Z1533 126),(R (R Z5302 u114 114) u127 127),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R Z2236 u108 108),(R Z5744 u120 120),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3428,(R (R Z7445 u28 28) u92 92),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3715,(R (R Z7738 u28 28) u92 92),(R u65 Z71 65)⟩,⟨(R Z885 u20 20),(R Z4640 u120 120),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1743,(R Z5451 u120 120),Z1743,Z1743⟩,⟨(R u54 Z2573 54),(R (R Z6721 u28 28) u92 92),(R u54 Z2573 54),(R u54 Z2573 54)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4025 u114 114),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u54 Z1095 54),(R Z4835 u120 120),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨Z1893,(R Z5548 u120 120),Z1893,Z1893⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6957,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨Z514,Z4315,Z514,Z514⟩,⟨Z1288,(R Z5229 u114 114),Z1288,Z1288⟩,⟨Z2071,(R Z5674 u114 114),Z2071,Z2071⟩,⟨(R (R (R Z3120 u92 92) u108 108) u122 122),(R (R Z7217 u28 28) u92 92),(R (R (R Z3120 u92 92) u108 108) u122 122),(R (R (R Z3120 u92 92) u108 108) u122 122)⟩⟩,⟨⟨(R u7 Z713 7),Z4478,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1563,Z5341,Z1563,Z1563⟩,⟨Z2336,(R Z5771 u120 120),Z2336,Z2336⟩,⟨Z3498,(R (R Z7502 u28 28) u92 92),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3776,(R (R (R (R Z7759 u28 28) u44 44) u92 92) u108 108),(R u84 Z181 84)⟩,⟨(R Z941 u20 20),(R (R Z4683 u114 114) u120 120),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1779,Z5473,Z1779,Z1779⟩,⟨Z2640,(R (R Z6835 u44 44) u108 108),Z2640,Z2640⟩⟩,⟨⟨(R u71 Z366 71),Z4210,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1143 7),Z4868,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1931,(R Z5580 u127 127),Z1931,Z1931⟩,⟨(R u54 Z2882 54),Z6989,(R u54 Z2882 54),(R u54 Z2882 54)⟩⟩,⟨⟨Z546,(R Z4347 u114 114),Z546,Z546⟩,⟨(R Z1364 u28 28),Z5259,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u57 Z2102 57),(R Z5696 u114 114),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3319,Z7290,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z749 71),Z4521,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1601 u127 127),(R Z5376 u114 114),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2420,Z5794,Z2420,Z2420⟩,⟨Z3564,(R (R Z7592 u28 28) u92 92),Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3574,Z7598,(R u1 Z7 1)⟩,⟨Z768,(R Z4531 u114 114),Z768,Z768⟩,⟨Z1606,(R Z5384 u114 114),Z1606,Z1606⟩,⟨Z2431,(R Z5802 u114 114),Z2431,Z2431⟩⟩,⟨⟨Z189,Z3800,(R (R (R (R Z7765 u28 28) u44 44) u92 92) u108 108),Z189⟩,⟨(R u84 Z948 84),(R Z4688 u114 114),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1793,Z5479,Z1793,Z1793⟩,⟨Z2647,(R (R (R (R Z6844 u28 28) u44 44) u92 92) u108 108),Z2647,Z2647⟩⟩,⟨⟨Z386,Z4215,Z386,Z386⟩,⟨(R u71 Z1158 71),(R Z4875 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1957,Z5593,Z1957,Z1957⟩,⟨(R u54 Z2891 54),(R (R Z6996 u28 28) u92 92),(R u54 Z2891 54),(R u54 Z2891 54)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4366 u127 127),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1381,(R Z5265 u120 120),Z1381,Z1381⟩,⟨(R u121 Z2121 121),(R (R Z5706 u120 120) u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3325,Z7338,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3618,(R (R Z7646 u28 28) u92 92),(R u65 Z28 65)⟩,⟨(R u78 Z799 78),(R Z4567 u114 114),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R Z1657 u92 92),Z5410,(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨(R (R Z2479 u44 44) u64 64),(R (R Z5825 u114 114) u120 120),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩⟩,⟨⟨Z289,Z3863,(R (R Z7808 u44 44) u108 108),Z289⟩,⟨(R (R u84 Z1018 84) u92 92),Z4774,(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨Z1822,Z5501,Z1822,Z1822⟩,⟨Z2667,Z6903,Z2667,Z2667⟩⟩,⟨⟨Z440,Z4254,Z440,Z440⟩,⟨(R Z1204 u20 20),(R Z4901 u120 120),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u7 Z1996 7),(R Z5622 u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7028,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u78 Z626 78),(R Z4410 u120 120),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5289 u120 120),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),(R Z5726 u114 114),(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,⟨Z3385,(R (R Z7388 u44 44) u108 108),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3666,(R (R Z7696 u28 28) u92 92),(R u1 Z44 1)⟩,⟨(R u65 Z851 65),(R Z4610 u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1704 65),Z5436,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2547 121),(R Z5852 u127 127),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z321 71),Z3986,Z7852,(R u71 Z321 71)⟩,⟨(R u117 Z1067 117),Z4808,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1854,Z5530,Z1854,Z1854⟩,⟨(R u117 Z2758 117),(R (R Z6928 u44 44) u108 108),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u78 Z479 78),(R Z4290 u114 114),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u57 Z1248 57),Z5215,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2044,(R (R Z5651 u120 120) u127 127),Z2044,Z2044⟩,⟨(R u121 Z3059 121),(R (R Z7135 u28 28) u92 92),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u78 Z690 78),(R Z4446 u114 114),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R (R Z5311 u120 120) u127 127),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2241,Z5753,Z2241,Z2241⟩,⟨Z3443,(R (R Z7450 u28 28) u92 92),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3735,(R (R (R (R Z7744 u28 28) u44 44) u92 92) u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z901 84),(R Z4652 u114 114),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1759 u114 114),Z5456,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2614,(R (R Z6754 u28 28) u92 92),Z2614,Z2614⟩⟩,⟨⟨(R u7 Z339 7),Z4042,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1114,(R Z4843 u114 114),Z1114,Z1114⟩,⟨(R u117 Z1900 117),(R Z5558 u127 127),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2833,(R (R Z6972 u28 28) u92 92),Z2833,Z2833⟩⟩,⟨⟨Z523,Z4325,Z523,Z523⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5236,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2080 u120 120),(R Z5681 u114 114),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3231,(R (R Z7249 u28 28) u92 92),Z3231,Z3231⟩⟩,⟨⟨(R u7 Z722 7),Z4494,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1572,(R Z5357 u114 114),Z1572,Z1572⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z5778 u114 114) u127 127),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3506,Z7513,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3591,(R (R Z7614 u44 44) u108 108),(R u1 Z16 1)⟩,⟨(R Z779 u14 14),(R Z4542 u120 120),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5390,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2440,(R Z5808 u120 120),Z2440,Z2440⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3825,(R (R Z7772 u44 44) u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨Z969,(R Z4698 u120 120),Z969,Z969⟩,⟨Z1799,(R Z5485 u120 120),Z1799,Z1799⟩,⟨Z2655,Z6856,Z2655,Z2655⟩⟩,⟨⟨(R u1 Z398 1),Z4224,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1167 71),(R Z4882 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z1974 u110 110) u118 118),Z5598,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u57 Z2940 57),(R (R Z7000 u28 28) u92 92),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z574,Z4372,Z574,Z574⟩,⟨Z1387,Z5269,Z1387,Z1387⟩,⟨(R u121 Z2128 121),(R Z5711 u114 114),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3337,(R (R Z7353 u28 28) u92 92),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3633,(R (R Z7650 u28 28) u92 92),(R u65 Z32 65)⟩,⟨Z803,(R Z4579 u120 120),Z803,Z803⟩,⟨(R u1 Z1669 1),Z5420,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2490,(R Z5831 u127 127),Z2490,Z2490⟩⟩,⟨⟨(R u78 Z293 78),Z3875,Z7825,(R u78 Z293 78)⟩,⟨(R (R u84 Z1022 84) u92 92),(R Z4781 u120 120),(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨Z1830,(R Z5508 u127 127),Z1830,Z1830⟩,⟨Z2672,Z6908,Z2672,Z2672⟩⟩,⟨⟨Z456,Z4260,Z456,Z456⟩,⟨Z1210,Z5199,Z1210,Z1210⟩,⟨(R u71 Z2012 71),(R Z5629 u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3021 57),Z7035,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4418 u127 127),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1487,Z5293,Z1487,Z1487⟩,⟨Z2207,(R Z5735 u120 120),Z2207,Z2207⟩,⟨Z3412,(R (R Z7413 u28 28) u92 92),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3690,(R (R Z7727 u44 44) u108 108),(R u65 Z64 65)⟩,⟨Z859,(R Z4619 u127 127),Z859,Z859⟩,⟨Z1723,Z5441,Z1723,Z1723⟩,⟨(R u54 Z2561 54),(R (R Z5860 u114 114) u120 120),(R u54 Z2561 54),(R u54 Z2561 54)⟩⟩,⟨⟨(R u71 Z326 71),Z4002,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1079,Z4813,Z1079,Z1079⟩,⟨(R Z1865 u108 108),Z5534,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R Z6936 u28 28) u92 92),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u78 Z483 78),(R Z4302 u120 120),(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R u121 Z1271 121),(R Z5221 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2053,Z5661,Z2053,Z2053⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R Z7167 u44 44) u108 108),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R Z4459 u120 120),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1553,Z5320,Z1553,Z1553⟩,⟨(R (R Z2316 u46 46) u61 61),Z5759,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3469,Z7471,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3756,(R (R Z7749 u28 28) u92 92),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z915 u114 114),Z4666,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R Z1763 u114 114),(R Z5461 u120 120),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2626,(R (R Z6796 u28 28) u92 92),Z2626,Z2626⟩⟩,⟨⟨(R u7 Z343 7),Z4195,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1127 u118 118),Z4852,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u117 Z1909 117),(R Z5569 u120 120),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R Z2848 u53 53),(R (R Z6978 u44 44) u108 108),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z535,Z4331,Z535,Z535⟩,⟨(R (R Z1338 u92 92) u122 122),(R Z5244 u120 120),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨(R u57 Z2086 57),(R Z5686 u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z7254 u28 28) u92 92),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4504 u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1581,Z5363,Z1581,Z1581⟩,⟨Z2404,(R Z5786 u120 120),Z2404,Z2404⟩,⟨Z3525,(R (R (R (R Z7527 u28 28) u44 44) u92 92) u108 108),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3609,(R (R Z7628 u44 44) u108 108),(R u65 Z20 65)⟩,⟨(R u78 Z785 78),(R Z4550 u127 127),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1640,(R Z5397 u114 114),Z1640,Z1640⟩,⟨(R Z2451 u127 127),(R (R Z5815 u120 120) u127 127),(R Z2451 u127 127),(R Z2451 u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3837,(R (R Z7787 u44 44) u108 108),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1002 84),(R Z4722 u120 120),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1813,(R Z5491 u120 120),Z1813,Z1813⟩,⟨Z2659,Z6864,Z2659,Z2659⟩⟩,⟨⟨(R u65 Z421 65),(R Z4232 u114 114),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1174 71),(R Z4888 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1981 7),(R Z5602 u114 114),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2947 57),(R (R Z7005 u44 44) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z594 u108 108),Z4383,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R Z1391 u92 92),(R Z5276 u127 127),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5716 u127 127),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3352,(R (R Z7357 u28 28) u92 92),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3645,Z7680,(R u1 Z36 1)⟩,⟨(R u1 Z821 1),(R Z4587 u127 127),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u65 Z1689 65),(R Z5425 u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2503 u108 108) u110 110),(R Z5838 u114 114),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩⟩,⟨⟨(R u7 Z309 7),Z3883,Z7830,(R u7 Z309 7)⟩,⟨Z1051,(R Z4796 u120 120),Z1051,Z1051⟩,⟨(R Z1839 u44 44),Z5512,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2680,Z6918,Z2680,Z2680⟩⟩,⟨⟨(R u78 Z467 78),Z4271,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1222,Z5206,Z1222,Z1222⟩,⟨(R u71 Z2019 71),(R Z5637 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3031 57),Z7083,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z651,Z4427,Z651,Z651⟩,⟨(R Z1497 u125 125),(R Z5298 u114 114),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2228,(R (R Z5740 u114 114) u120 120),Z2228,Z2228⟩,⟨Z3424,(R (R Z7434 u28 28) u92 92),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3710,(R (R Z7734 u28 28) u92 92),(R u65 Z68 65)⟩,⟨Z881,(R Z4628 u114 114),Z881,Z881⟩,⟨Z1735,Z5446,Z1735,Z1735⟩,⟨(R u54 Z2567 54),(R (R Z5867 u120 120) u127 127),(R u54 Z2567 54),(R u54 Z2567 54)⟩⟩,⟨⟨(R u71 Z330 71),Z4017,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1088,(R Z4825 u127 127),Z1088,Z1088⟩,⟨(R Z1869 u108 108),Z5540,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u62 (R u54 Z2783 54) 62),Z6950,(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩⟩,⟨⟨Z490,(R Z4310 u127 127),Z490,Z490⟩,⟨(R u121 Z1279 121),Z5226,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2061,Z5670,Z2061,Z2061⟩,⟨Z3102,Z7204,Z3102,Z3102⟩⟩,⟨⟨Z705,Z4470,Z705,Z705⟩,⟨Z1559,Z5329,Z1559,Z1559⟩,⟨(R Z2321 u61 61),(R Z5765 u120 120),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3489,(R (R Z7484 u44 44) u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z163,Z3760,(R (R Z7753 u28 28) u92 92),Z163⟩,⟨Z935,(R Z4675 u114 114),Z935,Z935⟩,⟨Z1768,(R Z5470 u120 120),Z1768,Z1768⟩,⟨Z2635,(R (R Z6814 u44 44) u108 108),Z2635,Z2635⟩⟩,⟨⟨(R u71 Z363 71),Z4203,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1137 7),Z4860,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1924,(R Z5575 u114 114),Z1924,Z1924⟩,⟨(R (R Z2876 u120 120) u127 127),Z6983,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z543,Z4339,Z543,Z543⟩,⟨Z1358,(R Z5252 u114 114),Z1358,Z1358⟩,⟨(R u57 Z2097 57),(R Z5692 u127 127),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R Z3315 u120 120) u127 127),(R (R Z7287 u44 44) u108 108),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z745 71),Z4518,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1590,(R Z5370 u120 120),Z1590,Z1590⟩,⟨Z2413,(R Z5790 u114 114),Z2413,Z2413⟩,⟨Z3548,(R (R Z7557 u44 44) u108 108),Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3613,Z7634,(R u65 Z24 65)⟩,⟨(R u78 Z795 78),Z4559,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨Z1652,(R (R Z5405 u114 114) u120 120),Z1652,Z1652⟩,⟨Z2463,(R Z5820 u120 120),Z2463,Z2463⟩⟩,⟨⟨(R Z269 u14 14),Z3859,Z7796,(R Z269 u14 14)⟩,⟨(R u84 Z1009 84),(R (R Z4727 u120 120) u127 127),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1817,(R (R Z5496 u114 114) u120 120),Z1817,Z1817⟩,⟨Z2663,Z6876,Z2663,Z2663⟩⟩,⟨⟨(R u65 Z428 65),Z4246,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1196,(R (R Z4893 u114 114) u127 127),Z1196,Z1196⟩,⟨(R u7 Z1990 7),(R Z5611 u114 114),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2957 121),Z7019,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z598 u92 92) u108 108),Z4392,(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,⟨Z1461,(R Z5282 u120 120),Z1461,Z1461⟩,⟨Z2171,(R Z5722 u120 120),Z2171,Z2171⟩,⟨Z3373,Z7365,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3656,(R (R Z7692 u28 28) u92 92),(R u1 Z40 1)⟩,⟨(R u65 Z843 65),(R Z4598 u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1698 65),Z5431,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2515 57),(R Z5844 u120 120),(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u7 Z317 7),Z3919,(R (R Z7844 u44 44) u108 108),(R u7 Z317 7)⟩,⟨(R u117 Z1058 117),Z4800,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1847,(R Z5518 u120 120),Z1847,Z1847⟩,⟨(R u84 Z2701 84),(R (R Z6922 u28 28) u92 92),(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u78 Z473 78),Z4279,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u57 Z1239 57),Z5210,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2030,(R (R Z5642 u114 114) u127 127),Z2030,Z2030⟩,⟨(R u121 Z3046 121),(R (R Z7108 u28 28) u92 92),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u78 Z683 78),Z4438,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u126 Z1535 126),(R Z5304 u120 120),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2237 u108 108),Z5745,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3433,(R (R Z7446 u28 28) u92 92),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z87,Z3716,(R (R Z7739 u28 28) u92 92),Z87⟩,⟨(R Z887 u20 20),(R Z4646 u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1749,Z5452,Z1749,Z1749⟩,⟨Z2576,Z6725,Z2576,Z2576⟩⟩,⟨⟨(R u7 Z335 7),(R Z4026 u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1103,(R Z4837 u127 127),Z1103,Z1103⟩,⟨(R Z1894 u53 53),(R Z5550 u127 127),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6958,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨Z515,Z4316,Z515,Z515⟩,⟨Z1296,(R Z5232 u120 120),Z1296,Z1296⟩,⟨Z2074,(R Z5677 u120 120),Z2074,Z2074⟩,⟨(R (R (R Z3121 u92 92) u108 108) u122 122),Z7227,(R (R (R Z3121 u92 92) u108 108) u122 122),(R (R (R Z3121 u92 92) u108 108) u122 122)⟩⟩,⟨⟨(R u7 Z714 7),Z4482,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1566,(R Z5346 u114 114),Z1566,Z1566⟩,⟨Z2339,(R Z5773 u127 127),Z2339,Z2339⟩,⟨Z3500,Z7503,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3780,(R (R Z7760 u28 28) u92 92),(R u84 Z183 84)⟩,⟨(R Z942 u20 20),(R (R Z4684 u114 114) u120 120),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1787,Z5474,Z1787,Z1787⟩,⟨Z2642,(R (R Z6839 u28 28) u92 92),Z2642,Z2642⟩⟩,⟨⟨(R u71 Z367 71),Z4211,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1145 7),Z4869,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u54 Z1936 54),(R Z5584 u120 120),(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨Z2884,Z6990,Z2884,Z2884⟩⟩,⟨⟨Z547,Z4350,Z547,Z547⟩,⟨(R Z1365 u28 28),Z5260,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2112 121),(R (R Z5697 u114 114) u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3320,Z7295,Z3320,Z3320⟩⟩,⟨⟨(R u71 Z751 71),Z4523,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1602 u127 127),(R Z5379 u120 120),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2423,(R Z5796 u114 114),Z2423,Z2423⟩,⟨Z3566,(R (R (R (R Z7593 u28 28) u44 44) u92 92) u108 108),Z3566,Z3566⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40671 ok40671)
