import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s20561 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 1026919681556381724) (lf 155659) (lf 155659)) (node (lf 11745452195) (lf 134702523645972) (lf 11745452195) (lf 11745452195)) (lf 1761367) (lf 3211553)) (node (node (lf 1433745) (lf 125358554054740) (lf 1433745) (lf 1433745)) (node (lf 11437512784544503578662) (lf 882786895388737556) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 9371954918371161194702) (lf 3539297)) (node (node (lf 84023517438318590189256710) (lf 116560447045686) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 140200551833775) (lf 1044926379994693664) (lf 140200551833775) (lf 140200551833775)) (lf 139654017630414) (lf 963869282075574283)) (node (node (lf 35736342700049) (lf 14228750420) (lf 35736342700049) (lf 35736342700049)) (node (lf 981896882577490058) (lf 8781695118660283990078) (lf 981896882577490058) (lf 981896882577490058)) (lf 9445854497302812360888) (lf 981883680853491736))) (node (node (node (lf 1409392645) (lf 1008892084880998428) (lf 1409392645) (lf 1409392645)) (node (lf 7449468971) (lf 666609712812425228) (lf 7449468971) (lf 7449468971)) (lf 136354475983060) (lf 3522869)) (node (node (lf 1187981) (lf 17047060606) (lf 1187981) (lf 1187981)) (node (lf 12416639157) (lf 882806691967041556) (lf 12416639157) (lf 12416639157)) (lf 1153045214564942032) (lf 3187075)) (node (node (lf 10671595675) (lf 9371981917422762115126) (lf 10671595675) (lf 10671595675)) (node (lf 1153027620231119024) (lf 127550328717344) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 974931) (lf 1144019866924613643)) (node (node (lf 8338730055520019054755) (lf 1026938377012428884) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 5302214727) (lf 140204310388927) (lf 13690798104))) (node (node (node (lf 319495) (lf 8265123215508996046876) (lf 319495) (lf 319495)) (node (lf 4362477585) (lf 693631313126834188) (lf 4362477585) (lf 4362477585)) (lf 999920078253801626) (lf 3211591)) (node (node (lf 14161207443) (lf 8043735278220454035508) (lf 14161207443) (lf 14161207443)) (node (lf 104466222563482) (lf 1044917583901622294) (lf 104466222563482) (lf 104466222563482)) (lf 61029942616135) (lf 116553869885451)) (node (node (lf 1279039888305635340) (lf 123158187999296) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 125907840311491) (lf 909828290939273254) (lf 125907840311491) (lf 125907840311491)) (lf 2007269) (lf 15033171979)) (node (node (lf 8412526040113556504708) (lf 1144039664040001622) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 123709085573325) (lf 3318163) (lf 1144030862041055256))) (node (node (node (lf 1206980094371930122) (lf 981883686356729908) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 12148170899) (lf 936849886958714892) (lf 12148170899) (lf 12148170899)) (lf 69825498701911) (lf 3359063)) (node (node (lf 117110136283283) (lf 1144039661758300212) (lf 117110136283283) (lf 117110136283283)) (node (lf 69823350956079) (lf 101165404782618) (lf 69823350956079) (lf 69823350956079)) (lf 1908841) (lf 10469212171)) (node (node (lf 2080595991) (lf 14362001480) (lf 2080595991) (lf 2080595991)) (node (lf 98531217821735768159698950) (lf 1071961177267748926) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16712130743) (lf 1008892084880637976)) (node (node (lf 15637880999) (lf 9371981940512506298464) (lf 15637880999) (lf 15637880999)) (lf 14430134467) (lf 3211543) (lf 139653278580760)))) (node (node (node (node (lf 1138821) (lf 9371756723147742019612) (lf 1138821) (lf 1138821)) (node (lf 846773498580123812) (lf 134702523777060) (lf 846773498580123812) (lf 846773498580123812)) (lf 12618104422856248672278) (lf 3227941)) (node (node (lf 1695883) (lf 1144031964640034902) (lf 1695883) (lf 1695883)) (node (lf 101717107859607) (lf 1044916484389994516) (lf 101717107859607) (lf 101717107859607)) (lf 9371954918370892693662) (lf 3285391)) (node (node (lf 100066162565266) (lf 8486466144289054965814) (lf 100066162565266) (lf 100066162565266)) (node (lf 35738356162593) (lf 1044931877552914464) (lf 35738356162593) (lf 35738356162593)) (lf 1144045712428351662) (lf 12080734260)) (node (node (lf 1335331) (lf 1144031966787518550) (lf 1335331) (lf 1335331)) (node (lf 121509793849541) (lf 1071984262045827142) (lf 121509793849541) (lf 121509793849541)) (lf 2007261) (lf 1116991671687872536))) (node (node (node (lf 4630814725) (lf 1035940074951065628) (lf 4630814725) (lf 4630814725)) (node (lf 11879702699) (lf 6493920523659648335884) (lf 11879702699) (lf 11879702699)) (lf 16644833492) (lf 3309887)) (node (node (lf 1712273) (lf 100067638165556) (lf 1712273) (lf 1712273)) (node (lf 12953526453) (lf 1044936278552674324) (lf 12953526453) (lf 12953526453)) (lf 15369789603) (lf 3383707)) (node (node (lf 14698127515) (lf 1116998268757803072) (lf 14698127515) (lf 14698127515)) (node (lf 5033746499) (lf 1044957166320730144) (lf 5033746499) (lf 5033746499)) (lf 1666396739890462770) (lf 1671179)) (node (node (lf 15369281699) (lf 123159530176596) (lf 15369281699) (lf 15369281699)) (lf 7449862223) (lf 1153061708849987774) (lf 116561923440664))) (node (node (node (lf 106507) (lf 1026943870812553244) (lf 106507) (lf 106507)) (node (lf 12953460909) (lf 765688905285763084) (lf 12953460909) (lf 12953460909)) (lf 14832853205) (lf 3539273)) (node (node (lf 1220629) (lf 9150539922645040398388) (lf 1220629) (lf 1220629)) (node (lf 1581245) (lf 855785094336987158) (lf 1581245) (lf 1581245)) (lf 108203214782563847118798918) (lf 123151744958475)) (node (node (lf 103914386186381) (lf 1117018064799334464) (lf 103914386186381) (lf 103914386186381)) (node (lf 125907840311429) (lf 1071957877524906022) (lf 125907840311429) (lf 125907840311429)) (lf 8523817079) (lf 1867915)) (node (node (lf 12282290339) (lf 1026943874973302874) (lf 12282290339) (lf 12282290339)) (lf 114912791199888) (lf 3547567) (lf 1144031961552699416))) (node (node (node (lf 95118293049477) (lf 981884785868357686) (lf 95118293049477) (lf 95118293049477)) (node (lf 1466531) (lf 8191264172823892541452) (lf 1466531) (lf 1466531)) (lf 105784551419033653416149022) (lf 3359067)) (node (node (lf 117110136283269) (lf 8043645207327418089526) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953575607) (lf 1044919782924877850) (lf 12953575607) (lf 12953575607)) (lf 1621361843598311496) (lf 100067101294603)) (node (node (lf 10671579287) (lf 1144034160575987784) (lf 10671579287) (lf 10671579287)) (node (lf 57729796874309) (lf 1071964475802632260) (lf 57729796874309) (lf 57729796874309)) (lf 16577781975) (lf 1116978477548142616)) (node (node (lf 15637815461) (lf 1117019166726881382) (lf 15637815461) (lf 15637815461)) (lf 1744981) (lf 3490073) (lf 810742501396086812)))) (node (node (node (node (lf 1204363) (lf 100066027552796) (lf 1204363) (lf 1204363)) (node (lf 846773498580074636) (lf 134703329247300) (lf 846773498580074636) (lf 846773498580074636)) (lf 16577716439) (lf 3244331)) (node (node (lf 927837191354318986) (lf 14631141466) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 105015642742935) (lf 8560027921910960783380) (lf 105015642742935) (lf 105015642742935)) (lf 193520556818512) (lf 3252619)) (node (node (lf 18143619768341) (lf 1026940574022451254) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115691421881) (lf 114361557975072) (lf 106115691421881) (lf 106115691421881)) (lf 909361) (lf 981884780365135883)) (node (node (lf 2886000675) (lf 1117015866581385312) (lf 2886000675) (lf 2886000675)) (lf 936861435992506508) (lf 2089087) (lf 12214255640))) (node (node (node (lf 1613957) (lf 8486457122796149047324) (lf 1613957) (lf 1613957)) (node (lf 12819226795) (lf 7674512144379207122956) (lf 12819226795) (lf 12819226795)) (lf 1558297154224275482) (lf 3440961)) (node (node (lf 1812111379) (lf 105565196386356) (lf 1812111379) (lf 1812111379)) (node (lf 12819341467) (lf 8560199058696801173524) (lf 12819341467) (lf 12819341467)) (lf 128108474425541) (lf 3506559)) (node (node (lf 8043492070650799079562) (lf 8043744292016778559552) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 14161633475) (lf 101166076182564) (lf 14161633475) (lf 14161633475)) (lf 2023651) (lf 14227767307)) (node (node (lf 11611185285) (lf 136353669906516) (lf 11611185285) (lf 11611185285)) (lf 14966972619) (lf 17249067233) (lf 1671192))) (node (node (node (lf 1155211) (lf 1035953269090598940) (lf 1155211) (lf 1155211)) (node (lf 864788446912544912) (lf 936825693675978764) (lf 864788446912544912) (lf 864788446912544912)) (lf 15101305037) (lf 3178833)) (node (node (lf 46731190542357) (lf 1026940573888233524) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953559221) (lf 999900282413105174) (lf 12953559221) (lf 12953559221)) (lf 135805726957799) (lf 810733704162213916)) (node (node (lf 990895282651873428) (lf 136352327729216) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1026932878448541828) (lf 882806693846089776) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 8523800679) (lf 16644137080)) (node (node (lf 127005875298467) (lf 1117018066544164954) (lf 127005875298467) (lf 127005875298467)) (lf 5839167571) (lf 3260685) (lf 14630469656))) (node (node (node (lf 6346382602072256233604) (lf 1008911881190768704) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 169328347856916) (lf 8559964871516177481748) (lf 169328347856916) (lf 169328347856916)) (lf 140202833862871) (lf 3211615)) (node (node (lf 954862087049461892) (lf 12214403126) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 140200686117047) (lf 90164651393056) (lf 140200686117047) (lf 140200686117047)) (lf 16712016101) (lf 123156845821963)) (node (node (lf 14966579351) (lf 136354743648328) (lf 14966579351) (lf 14966579351)) (node (lf 1486230763019452426) (lf 130854232637510) (lf 1486230763019452426) (lf 1486230763019452426)) (lf 206716307161192) (lf 13691617304)) (node (node (lf 1515697) (lf 1144050660095803512) (lf 1515697) (lf 1515697)) (lf 186922681532436) (lf 3244315) (lf 981879287236476956)))) (node (node (node (node (lf 1597587) (lf 8486367050803601473564) (lf 1597587) (lf 1597587)) (node (lf 4228259887) (lf 1103509465208782916) (lf 4228259887) (lf 4228259887)) (lf 15101255893) (lf 3375413)) (node (node (lf 5435957261) (lf 136354744074360) (lf 5435957261) (lf 5435957261)) (node (lf 9076653869361651925142) (lf 828759098391920660) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15101321425) (lf 3449251)) (node (node (lf 10404098780955983101962) (lf 1035953270835429430) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 869299194305118384) (lf 1044939574134423584) (lf 869299194305118384) (lf 869299194305118384)) (lf 860209) (lf 963875879145439243)) (node (node (lf 15235063971) (lf 15436709990) (lf 15235063971) (lf 15235063971)) (lf 5436465227) (lf 1720444884563509310) (lf 125357210992664))) (node (node (node (lf 11074183301) (lf 8043744272225569259548) (lf 11074183301) (lf 11074183301)) (node (lf 16040583343) (lf 8559964867118130970636) (lf 16040583343) (lf 16040583343)) (lf 122610245066907) (lf 3178821)) (node (node (lf 12013707411) (lf 981896881033134132) (lf 12013707411) (lf 12013707411)) (node (lf 12819259547) (lf 8781695095570539806740) (lf 12819259547) (lf 12819259547)) (lf 9003056068993060733092) (lf 11542921227)) (node (node (lf 15944730714125) (lf 1026940574693539904) (lf 15944730714125) (lf 15944730714125)) (node (lf 46734143692867) (lf 828759099599880230) (lf 46734143692867) (lf 46734143692867)) (lf 1859763) (lf 1144031961552699403)) (node (node (lf 99517413499013) (lf 1026943874704867414) (lf 99517413499013) (lf 99517413499013)) (lf 5436465225) (lf 17248821441) (lf 125358553333784))) (node (node (node (lf 1155085) (lf 126454307012636) (lf 1155085) (lf 1155085)) (node (lf 3557187603) (lf 7453250294686092181516) (lf 3557187603) (lf 3557187603)) (lf 14832738461) (lf 3391829)) (node (node (lf 46732801122309) (lf 123157382692916) (lf 46732801122309) (lf 46732801122309)) (node (lf 12685058205) (lf 8560199059796312801302) (lf 12685058205) (lf 12685058205)) (lf 1071984270166999206) (lf 954848892238331932)) (node (node (lf 2214846491) (lf 1035944469373550664) (lf 2214846491) (lf 2214846491)) (node (lf 56630687899719) (lf 1071957878195994672) (lf 56630687899719) (lf 56630687899719)) (lf 7986667575) (lf 864776894657298456)) (node (node (lf 15637733541) (lf 1035953273654001760) (lf 15637733541) (lf 15637733541)) (lf 14698586323) (lf 3293455) (lf 1144037459110920216))) (node (node (node (lf 385031) (lf 136350985551944) (lf 385031) (lf 385031)) (node (lf 9002857884217955877012) (lf 693635711173345300) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 140202699612375) (lf 3408225)) (node (node (lf 30238247673875) (lf 7896161326730020814902) (lf 30238247673875) (lf 30238247673875)) (node (lf 12819292319) (lf 91264163037216) (lf 12819292319) (lf 12819292319)) (lf 8523735119) (lf 98960878764043)) (node (node (lf 53328528793625) (lf 17046683720) (lf 53328528793625) (lf 53328528793625)) (node (lf 120410282221763) (lf 1044957171689521246) (lf 120410282221763) (lf 120410282221763)) (lf 16712130793) (lf 1409048)) (node (node (lf 1044936280432230564) (lf 134702523580428) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 14832804037) (lf 3440925) (lf 6715425576528734748700))))) (node (node (node (node (node (lf 548875) (lf 8486313007608072929308) (lf 548875) (lf 548875)) (node (lf 783720904639398026) (lf 1103509461987557396) (lf 783720904639398026) (lf 783720904639398026)) (lf 52232641470535) (lf 3244321)) (node (node (lf 1695889) (lf 14228488276) (lf 1695889) (lf 1695889)) (node (lf 11437512784544503578646) (lf 81368558338068) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 8265145767599913156766) (lf 3424615)) (node (node (lf 84023517546408279781031942) (lf 9371900852629469298742) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 140200551833759) (lf 101166881308704) (lf 140200551833759) (lf 140200551833759)) (lf 139654017630382) (lf 981883680853491723)) (node (node (lf 53328528744465) (lf 981902380201885782) (lf 53328528744465) (lf 53328528744465)) (node (lf 981897982089117834) (lf 1044949469739221062) (lf 981897982089117834) (lf 981897982089117834)) (lf 2105589) (lf 125356405587992))) (node (node (node (lf 2483134469) (lf 1035913683047874588) (lf 2483134469) (lf 2483134469)) (node (lf 4228243495) (lf 6051198665889813790732) (lf 4228243495) (lf 4228243495)) (lf 15034138836) (lf 3359031)) (node (node (lf 11879456909) (lf 7822239241346715402292) (lf 11879456909) (lf 11879456909)) (node (lf 12953526455) (lf 101165002440724) (lf 12953526455) (lf 12953526455)) (lf 1859683) (lf 3219847)) (node (node (lf 120407194837147) (lf 136351656640566) (lf 120407194837147) (lf 120407194837147)) (node (lf 1153027620096901296) (lf 130849266253856) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 974899) (lf 589835)) (node (node (lf 1351717) (lf 117661971955796) (lf 1351717) (lf 1351717)) (lf 6375989323) (lf 140203773386943) (lf 116553870278680))) (node (node (node (lf 581639) (lf 1026940572277620764) (lf 581639) (lf 581639)) (node (lf 1369129474381430800) (lf 7453178237092054122508) (lf 1369129474381430800) (lf 1369129474381430800)) (lf 990912328639266970) (lf 3227975)) (node (node (lf 12013756563) (lf 1026937275353301044) (lf 12013756563) (lf 12013756563)) (node (lf 104466222497946) (lf 828752501456273430) (lf 104466222497946) (lf 104466222497946)) (lf 61029942616103) (lf 116557561364504)) (node (node (lf 1279038238836817932) (lf 9371954901322555981888) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 125908377182403) (lf 936849888703545382) (lf 125908377182403) (lf 125908377182403)) (lf 2007253) (lf 1117015860944044043)) (node (node (lf 56628540137507) (lf 126458199326806) (lf 56628540137507) (lf 56628540137507)) (lf 123709085556881) (lf 3449251) (lf 981902372551442456))) (node (node (node (lf 95118293082253) (lf 125356406571060) (lf 95118293082253) (lf 95118293082253)) (node (lf 1499315) (lf 1044936278015803404) (lf 1499315) (lf 1499315)) (lf 69825498701903) (lf 3408215)) (node (node (lf 99516339626117) (lf 126455917625396) (lf 99516339626117) (lf 99516339626117)) (node (lf 69823350956063) (lf 882790193923620890) (lf 69823350956063) (lf 69823350956063)) (lf 8121032807) (lf 1116978478823964700)) (node (node (lf 6375596059) (lf 1144031961552699464) (lf 6375596059) (lf 6375596059)) (node (lf 44535120453701) (lf 107764488126532) (lf 44535120453701) (lf 44535120453701)) (lf 17114783975) (lf 125354794778648)) (node (node (lf 1908903) (lf 136354475212896) (lf 1908903) (lf 1908903)) (lf 14430134419) (lf 3227927) (lf 15435874328)))) (node (node (node (node (lf 1204357) (lf 7822239228152575868956) (lf 1204357) (lf 1204357)) (node (lf 792728653582860428) (lf 134702523793446) (lf 792728653582860428) (lf 792728653582860428)) (lf 12618104422856248573974) (lf 3211559)) (node (node (lf 1433759) (lf 1008926174841929818) (lf 1433759) (lf 1433759)) (node (lf 135802102669479) (lf 1071938082556870676) (lf 135802102669479) (lf 135802102669479)) (lf 9371950412022486253726) (lf 3457393)) (node (node (lf 117658348609682) (lf 117659958689846) (lf 117658348609682) (lf 117658348609682)) (node (lf 175926223028272) (lf 104465953177632) (lf 175926223028272) (lf 175926223028272)) (lf 1144045712428351662) (lf 100060390408203)) (node (node (lf 2617548835) (lf 14631403610) (lf 2617548835) (lf 2617548835)) (node (lf 112713566560397) (lf 8560226109981379395658) (lf 112713566560397) (lf 112713566560397)) (lf 2007229) (lf 1144013269854748696))) (node (node (node (lf 1155205) (lf 13691486236) (lf 1155205) (lf 1155205)) (node (lf 11879702695) (lf 828743704692031500) (lf 11879702695) (lf 11879702695)) (lf 1794139) (lf 3350935)) (node (node (lf 14027202705) (lf 8043645206227906461748) (lf 14027202705) (lf 14027202705)) (node (lf 16711622837) (lf 1071957876316946452) (lf 16711622837) (lf 16711622837)) (lf 15504007363) (lf 3408255)) (node (node (lf 10671579283) (lf 1144019866924679232) (lf 10671579283) (lf 10671579283)) (node (lf 13624713411) (lf 1071984262045827104) (lf 13624713411) (lf 13624713411)) (lf 2023669) (lf 963886874261880843)) (node (node (lf 125905692565667) (lf 15302557780) (lf 125905692565667) (lf 125905692565667)) (lf 14027448523) (lf 1153061708313116862) (lf 119860458373144))) (node (node (node (lf 221195) (lf 8486511165991677591580) (lf 221195) (lf 221195)) (node (lf 11879686289) (lf 101164465258508) (lf 11879686289) (lf 11879686289)) (lf 14832853197) (lf 3162443)) (node (node (lf 29138736029715) (lf 9371900851529957670964) (lf 29138736029715) (lf 29138736029715)) (node (lf 1548469) (lf 882806692101259286) (lf 1548469) (lf 1548469)) (lf 108203214782563847118798886) (lf 139646432641035)) (node (node (lf 121506572230797) (lf 1144039662563606592) (lf 121506572230797) (lf 121506572230797)) (node (lf 125908377182341) (lf 8560226090190170095654) (lf 125908377182341) (lf 125908377182341)) (lf 8121147495) (lf 15435874315)) (node (node (lf 15503515811) (lf 123159932829786) (lf 15503515811) (lf 15503515811)) (lf 123159329751184) (lf 3178765) (lf 1008926169741606936))) (node (node (node (lf 112710479093893) (lf 125356540788790) (lf 112710479093893) (lf 112710479093893)) (node (lf 1466515) (lf 8781559983183671934988) (lf 1466515) (lf 1466515)) (lf 123710025195735) (lf 3391835)) (node (node (lf 810733704834072708) (lf 1026926280371077174) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12953575599) (lf 828753601236353050) (lf 12953575599) (lf 12953575599)) (lf 136904835916005) (lf 105564659515403)) (node (node (lf 12819095707) (lf 1144037459110920264) (lf 12819095707) (lf 12819095707)) (node (lf 1477237857751474246) (lf 114361557975110) (lf 1477237857751474246) (lf 1477237857751474246)) (lf 16577781943) (lf 1144000075715018776)) (node (node (lf 1515685) (lf 1144040764491153510) (lf 1515685) (lf 1515685)) (lf 186922681647172) (lf 3522841) (lf 864785696924631068)))) (node (node (node (node (lf 1335435) (lf 7822284264148849655836) (lf 1335435) (lf 1335435)) (node (lf 1433647) (lf 16443179078) (lf 1433647) (lf 1433647)) (lf 14967038103) (lf 3178801)) (node (node (lf 1187857) (lf 1117012565899018330) (lf 1187857) (lf 1187857)) (node (lf 135802505322647) (lf 828753600833699860) (lf 135802505322647) (lf 135802505322647)) (lf 193520556818464) (lf 3375481)) (node (node (lf 1261025489527685140) (lf 119858981978166) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 106115691421873) (lf 122058139484192) (lf 106115691421873) (lf 106115691421873)) (lf 7449944113) (lf 1008906378532012043)) (node (node (lf 11208532131) (lf 1144037464345657440) (lf 11208532131) (lf 11208532131)) (lf 990906280989769868) (lf 69826438225983) (lf 954868679756480536))) (node (node (node (lf 10000375941) (lf 116558702215196) (lf 10000375941) (lf 10000375941)) (node (lf 16040452267) (lf 8559955859918876213260) (lf 16040452267) (lf 16040452267)) (lf 1558297154224209946) (lf 3506497)) (node (node (lf 1812127763) (lf 954862082686779444) (lf 1812127763) (lf 1812127763)) (node (lf 12685041819) (lf 8191291198819703324692) (lf 12685041819) (lf 12685041819)) (lf 128108474425509) (lf 3539327)) (node (node (lf 1286173) (lf 1026938375670251584) (lf 1286173) (lf 1286173)) (node (lf 15235375299) (lf 936849888569327652) (lf 15235375299) (lf 15235375299)) (lf 2023635) (lf 1144030862041055243)) (node (node (lf 15369347237) (lf 139652204838996) (lf 15369347237) (lf 15369347237)) (lf 16040714443) (lf 17249067201) (lf 963886874261880856))) (node (node (node (lf 1269899) (lf 15302098972) (lf 1269899) (lf 1269899)) (node (lf 1466419) (lf 1044912086343483404) (lf 1466419) (lf 1466419)) (lf 15101304989) (lf 3211601)) (node (node (lf 29138736029701) (lf 119858847760436) (lf 29138736029701) (lf 29138736029701)) (node (lf 12953559213) (lf 1044936278686892054) (lf 12953559213) (lf 12953559213)) (lf 131407143526567) (lf 819740897712504843)) (node (node (lf 990895282651873420) (lf 139650862661696) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1026937276495052932) (lf 101166881488944) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 8523800663) (lf 17046683659)) (node (node (lf 1035927981531652258) (lf 126458467762266) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 6107603027) (lf 3162383) (lf 125359358738456))) (node (node (node (lf 7526974222789667537028) (lf 125357211877440) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 169328347742228) (lf 693635708623208468) (lf 169328347742228) (lf 169328347742228)) (lf 140202833862863) (lf 3318163)) (node (node (lf 7822230220957683957892) (lf 954875283403079734) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 140200686117039) (lf 936838887815544864) (lf 140200686117039) (lf 140200686117039)) (lf 136355080093924) (lf 1409035)) (node (node (lf 14966841503) (lf 15435874376) (lf 14966841503) (lf 14966841503)) (node (lf 12175256455500754599946) (lf 999913478834339920) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 206716307161192) (lf 116559775957016)) (node (node (lf 15637881009) (lf 136354877866086) (lf 15637881009) (lf 15637881009)) (lf 14832804051) (lf 3293467) (lf 1008900885000749084)))) (node (node (node (node (lf 1597603) (lf 105563585773596) (lf 1597603) (lf 1597603)) (node (lf 7449485359) (lf 134705744511046) (lf 7449485359) (lf 7449485359)) (lf 16711868629) (lf 3391797)) (node (node (lf 3288604689) (lf 15436447846) (lf 3288604689) (lf 3288604689)) (node (lf 9076626847213796245654) (lf 7674638249566820237332) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 17248821471) (lf 3473785)) (node (node (lf 85232590831888008332066826) (lf 15302311990) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9445602264933595545776) (lf 1044942872669356064) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 663601) (lf 981890277923356683)) (node (node (lf 11476983971) (lf 16644669560) (lf 11476983971) (lf 11476983971)) (lf 5436465223) (lf 141304358953199) (lf 1035933474257109016))) (node (node (node (lf 13221666949) (lf 8265105201110486532124) (lf 13221666949) (lf 13221666949)) (node (lf 8781505959783715651750) (lf 6125012663782550487052) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 122610245001371) (lf 3195205)) (node (node (lf 14161191059) (lf 125358017249332) (lf 14161191059) (lf 14161191059)) (node (lf 12819194011) (lf 8559982887014198624278) (lf 12819194011) (lf 12819194011)) (lf 1099004218327990436) (lf 98965375057944)) (node (node (lf 18143888187405) (lf 119859653066816) (lf 18143888187405) (lf 18143888187405)) (node (lf 1459205866317692932) (lf 855785095410728998) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 1728691) (lf 1008926169741606923)) (node (node (lf 125906229502117) (lf 123159664394326) (lf 125906229502117) (lf 125906229502117)) (lf 6510223433) (lf 1157564758855778496) (lf 1035944469373550616))) (node (node (node (lf 9887580933094851559428) (lf 136349911810076) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12282405043) (lf 828759097855049740) (lf 12282405043) (lf 12282405043)) (lf 1826911) (lf 3424597)) (node (node (lf 83418980732527781374738436) (lf 1035953270701211700) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12684992669) (lf 8560226081394077073430) (lf 12684992669) (lf 12684992669)) (lf 1108013067185963174) (lf 963856087935844363)) (node (node (lf 2214846487) (lf 14227767368) (lf 2214846487) (lf 2214846487)) (node (lf 56630687948871) (lf 8560226095687728234544) (lf 56630687948871) (lf 56630687948871)) (lf 17114800375) (lf 85766739034136)) (node (node (lf 1450151) (lf 15302656096) (lf 1450151) (lf 1450151)) (lf 14295916739) (lf 3326223) (lf 126459138850840))) (node (node (node (lf 81605370723245044590002182) (lf 1671340) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 9002857885867424645268) (lf 7674539170375017906196) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 140202699612319) (lf 3440993)) (node (node (lf 30238650343447) (lf 8043735279319965663286) (lf 30238650343447) (lf 30238650343447)) (node (lf 17114325175) (lf 909818389160312864) (lf 17114325175) (lf 17114325175)) (lf 8523735087) (lf 112162266054667)) (node (node (lf 35736342732825) (lf 1144050653250650184) (lf 35736342732825) (lf 35736342732825)) (node (lf 8043708269824413548682) (lf 1071978769453793374) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 17249018089) (lf 819754091852234776)) (node (node (lf 1342097980609806346) (lf 1103472078591655956) (lf 1342097980609806346) (lf 1342097980609806346)) (lf 14832803989) (lf 3490077) (lf 7084360458003596869660))))) (node (node (node (node (node (lf 548883) (lf 98966515908636) (lf 548883) (lf 548883)) (node (lf 97318390292645) (lf 134702523662358) (lf 97318390292645) (lf 97318390292645)) (lf 52232641372183) (lf 3277089)) (node (node (lf 1302667) (lf 125358688272470) (lf 1302667) (lf 1302667)) (node (lf 105015777091735) (lf 909808493555613716) (lf 105015777091735) (lf 105015777091735)) (lf 9371954918371161194654) (lf 3457383)) (node (node (lf 118209782145171) (lf 8043744286519220420662) (lf 118209782145171) (lf 118209782145171)) (node (lf 9371810785588483047582) (lf 96761721258016) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 131407076245678) (lf 12080021511)) (node (node (lf 53330676293657) (lf 1008923977966157910) (lf 53330676293657) (lf 53330676293657)) (node (lf 114912724082885) (lf 1071971067906097222) (lf 114912724082885) (lf 114912724082885)) (lf 2105565) (lf 1035926877187244056))) (node (node (node (lf 4630618117) (lf 10469572636) (lf 4630618117) (lf 4630618117)) (node (lf 7449468967) (lf 6124985642184786214924) (lf 7449468967) (lf 7449468967)) (lf 16644751572) (lf 3424567)) (node (node (lf 14026940557) (lf 8043600170231632674868) (lf 14026940557) (lf 14026940557)) (node (lf 136902151184567) (lf 936849887495585812) (lf 136902151184567) (lf 136902151184567)) (lf 15504023779) (lf 3416479)) (node (node (lf 10537361555) (lf 139650191573046) (lf 10537361555) (lf 10537361555)) (node (lf 4765294659) (lf 936859778536783904) (lf 4765294659) (lf 4765294659)) (lf 811059) (lf 116561923440651)) (node (node (lf 160531180961796) (lf 9371909876321398472788) (lf 160531180961796) (lf 160531180961796)) (lf 6375989319) (lf 1153061708850118878) (lf 15301410840))) (node (node (node (lf 1187973) (lf 8486484144393913319452) (lf 1187973) (lf 1187973)) (node (lf 11879702701) (lf 7674539165976971395084) (lf 11879702701) (lf 11879702701)) (lf 999919527894007962) (lf 3260743)) (node (node (lf 14161240211) (lf 8486457135990288580660) (lf 14161240211) (lf 14161240211)) (node (lf 103366039781530) (lf 828753600967917590) (lf 103366039781530) (lf 103366039781530)) (lf 57731273252903) (lf 117653515730955)) (node (node (lf 1279039888305586188) (lf 1035953271506518080) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 125908377247941) (lf 999900283486847014) (lf 125908377247941) (lf 125908377247941)) (lf 2007221) (lf 1144037459110920203)) (node (node (lf 10846928735012479320070) (lf 136353804124246) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 123159329751244) (lf 3482023) (lf 1008923970718318616))) (node (node (node (lf 112710479126669) (lf 12081004596) (lf 112710479126669) (lf 112710479126669)) (node (lf 12282388643) (lf 1071957875780075532) (lf 12282388643) (lf 12282388643)) (lf 69825498701855) (lf 3424599)) (node (node (lf 117108525670533) (lf 136351522422836) (lf 117108525670533) (lf 117108525670533)) (node (lf 11732417495893667069982) (lf 84667093221402) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 7047274569) (lf 1144000075715018763)) (node (node (lf 4228112407) (lf 1008926169741606984) (lf 4228112407) (lf 4228112407)) (node (lf 57729259987013) (lf 936856486981271620) (lf 57729259987013) (lf 57729259987013)) (lf 17114783959) (lf 1035913683047514136)) (node (node (lf 12416589989) (lf 139653010145376) (lf 12416589989) (lf 12416589989)) (lf 14698569923) (lf 3277079) (lf 16643981336)))) (node (node (node (node (lf 1335429) (lf 8043600157037493141532) (lf 1335429) (lf 1335429)) (node (lf 846773498580123788) (lf 134702523875376) (lf 846773498580123788) (lf 846773498580123788)) (lf 14967038163) (lf 3227943)) (node (node (lf 1695903) (lf 125358956707930) (lf 1695903) (lf 1695903)) (node (lf 135802102669463) (lf 828752501322055700) (lf 135802102669463) (lf 135802102669463)) (lf 1843297) (lf 3482023)) (node (node (lf 117659959222418) (lf 9371909859828724056118) (lf 117659959222418) (lf 117659959222418)) (node (lf 175926223028256) (lf 107764488110112) (lf 175926223028256) (lf 175926223028256)) (lf 909417) (lf 954863182198259723)) (node (node (lf 2885984291) (lf 1117012568046501978) (lf 2885984291) (lf 2885984291)) (node (lf 121509793849485) (lf 8781695128555888640080) (lf 121509793849485) (lf 121509793849485)) (lf 1810621) (lf 954863182198259736))) (node (node (node (lf 1220741) (lf 8043735265026314502172) (lf 1220741) (lf 1220741)) (node (lf 16040468655) (lf 7010429357724455305228) (lf 16040468655) (lf 16040468655)) (lf 52232909840411) (lf 3375425)) (node (node (lf 1204243) (lf 1026926280236859444) (lf 1204243) (lf 1204243)) (node (lf 16711688377) (lf 936830091722801172) (lf 16711688377) (lf 16711688377)) (lf 15504007331) (lf 3441023)) (node (node (lf 14698143899) (lf 13691781184) (lf 14698143899) (lf 14698143899)) (node (lf 14161584323) (lf 828753601907441700) (lf 14161584323) (lf 14161584323)) (lf 2007267) (lf 963886877818667092)) (node (node (lf 125906229436579) (lf 1144039663905783892) (lf 125906229436579) (lf 125906229436579)) (lf 14966989007) (lf 1148553160883421374) (lf 123158993305624))) (node (node (node (lf 352267) (lf 123155772080156) (lf 352267) (lf 352267)) (node (lf 106114751766673) (lf 882782497342226444) (lf 106114751766673) (lf 106114751766673)) (lf 14832853149) (lf 3195211)) (node (node (lf 29139004465171) (lf 8043744285419708792884) (lf 29139004465171) (lf 29139004465171)) (node (lf 1548461) (lf 101165136658454) (lf 1548461) (lf 1548461)) (lf 131407277777123) (lf 94568469200907)) (node (node (lf 846763051944411276) (lf 126456722931776) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1026937276964839618) (lf 8781695105466144456742) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 8121147479) (lf 16643981319)) (node (node (lf 12282355879) (lf 1035953273251348570) (lf 12282355879) (lf 12282355879)) (lf 123159329734800) (lf 3195149) (lf 125358956036120))) (node (node (node (lf 112711552835717) (lf 1035927981396901942) (lf 112711552835717) (lf 112711552835717)) (node (lf 1482805) (lf 8560226075896518934540) (lf 1482805) (lf 1482805)) (lf 123710025195727) (lf 3440987)) (node (node (lf 954848892909928580) (lf 105565330604086) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953575583) (lf 8560226083593100328986) (lf 12953575583) (lf 12953575583)) (lf 15638257893) (lf 116559775957003)) (node (node (lf 14966579355) (lf 126459138850888) (lf 14966579355) (lf 14966579355)) (node (lf 1477237857751474244) (lf 122058139484230) (lf 1477237857751474244) (lf 1477237857751474244)) (lf 16577650871) (lf 98967589650456)) (node (node (lf 15637880997) (lf 16644866168) (lf 15637880997) (lf 15637880997)) (lf 186922681647124) (lf 3162395) (lf 112161730035740)))) (node (node (node (node (lf 1597579) (lf 7896071240443822080028) (lf 1597579) (lf 1597579)) (node (lf 3288719403) (lf 134704134553680) (lf 3288719403) (lf 3288719403)) (lf 16577650839) (lf 3211569)) (node (node (lf 2214731789) (lf 15033794656) (lf 2214731789) (lf 2214731789)) (node (lf 7010591510958326464662) (lf 7674593213570546450452) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 193520556703776) (lf 3408249)) (node (node (lf 153933775577108) (lf 1026943872557383734) (lf 153933775577108) (lf 153933775577108)) (node (lf 141300197744825) (lf 127555697704992) (lf 141300197744825) (lf 141300197744825)) (lf 7449747505) (lf 12214951990)) (node (node (lf 11476967587) (lf 1867980) (lf 11476967587) (lf 11476967587)) (lf 990904631520952460) (lf 1720444884563640414) (lf 963875879145439256))) (node (node (node (lf 11074117765) (lf 9150539909450900865052) (lf 11074117765) (lf 11074117765)) (node (lf 12819226791) (lf 8781316788803793485836) (lf 12819226791) (lf 12819226791)) (lf 1558295504352788506) (lf 3522881)) (node (node (lf 10134659219) (lf 1035926877187407924) (lf 10134659219) (lf 10134659219)) (node (lf 12684976283) (lf 8560226080294565445652) (lf 12684976283) (lf 12684976283)) (lf 1099005867797004484) (lf 85763786211339)) (node (node (lf 18143888236565) (lf 117660629778496) (lf 18143888236565) (lf 18143888236565)) (node (lf 1017928978064244931) (lf 1071957877390688292) (lf 1017928978064244931) (lf 1017928978064244931)) (lf 2023603) (lf 981902372551442443)) (node (node (lf 15369412773) (lf 8265123247394833252438) (lf 15369412773) (lf 15369412773)) (lf 16040845519) (lf 17249018081) (lf 981901273039798296))) (node (node (node (lf 1400971) (lf 1117018062383415324) (lf 1400971) (lf 1400971)) (node (lf 3691421747) (lf 828753600296828940) (lf 3691421747) (lf 3691421747)) (lf 14832804045) (lf 3244369)) (node (node (lf 46732801155093) (lf 9150566944242804670516) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953559197) (lf 1071957876451164182) (lf 12953559197) (lf 12953559197)) (lf 1108016365787996386) (lf 112160655245323)) (node (node (lf 8117414155484147122316) (lf 1671240) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1026937276964839556) (lf 936849889374634032) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 8523800631) (lf 94568469200920)) (node (node (lf 12416508069) (lf 136354072559706) (lf 12416508069) (lf 12416508069)) (lf 6107619411) (lf 3211535) (lf 1035951066443415576))) (node (node (node (lf 7527046280383705464964) (lf 12886310976) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 99517816152213) (lf 828747003763834900) (lf 99517816152213) (lf 99517816152213)) (lf 140202833862815) (lf 3342687)) (node (node (lf 954862087519248516) (lf 981896881167351862) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 140200686117023) (lf 1044925280483049504) (lf 140200686117023) (lf 140200686117023)) (lf 1957999) (lf 1409163)) (node (node (lf 999903581552459926) (lf 1144040757645852744) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 113813212455107) (lf 1044949475108126800) (lf 113813212455107) (lf 113813212455107)) (lf 25233924214) (lf 123156845821976)) (node (node (lf 1908913) (lf 139653412798566) (lf 1908913) (lf 1908913)) (lf 14295916741) (lf 3375389) (lf 125355869569052)))) (node (node (node (node (lf 873787397950750852) (lf 9371810766343270563868) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 3154468903) (lf 1103509466014089296) (lf 3154468903) (lf 3154468903)) (lf 16711950551) (lf 3424565)) (node (node (lf 5436088337) (lf 1144040760733057126) (lf 5436088337) (lf 5436088337)) (node (lf 9076653869361651826838) (lf 8560081965106489327636) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15101305041) (lf 3506553)) (node (node (lf 10404368998033136959498) (lf 1144039661892517942) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1153027620231151800) (lf 111055641034784) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 7047094321) (lf 1008911876090232843)) (node (node (lf 12013887651) (lf 17047322750) (lf 12013887651) (lf 12013887651)) (lf 6376005711) (lf 141304358953183) (lf 12885426200))) (node (node (node (lf 13221798021) (lf 1026938373254332444) (lf 13221798021) (lf 13221798021)) (node (lf 1450033) (lf 828747003226963980) (lf 1450033) (lf 1450033)) (lf 999920078253867210) (lf 3227973)) (node (node (lf 10403111059) (lf 13691682868) (lf 10403111059) (lf 10403111059)) (node (lf 12013887643) (lf 747680004065984534) (lf 12013887643) (lf 12013887643)) (lf 1099005867796758692) (lf 105557411430411)) (node (node (lf 10477894764999764770828) (lf 1026943873228472384) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 11953868501719538221060) (lf 882806693175001126) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 1108019663920054450) (lf 14630469643)) (node (node (lf 125905692565637) (lf 9371954913417183887446) (lf 125905692565637) (lf 125905692565637)) (lf 5436416017) (lf 3195139) (lf 14227767320))) (node (node (node (lf 9887580933094851559428) (lf 139648446742556) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1482931) (lf 882806691430170636) (lf 1482931) (lf 1482931)) (lf 53332690034775) (lf 3490133)) (node (node (lf 99516339626131) (lf 15302295604) (lf 99516339626131) (lf 99516339626131)) (node (lf 1564735) (lf 8560289131788860375062) (lf 1564735) (lf 1564735)) (lf 1108016365787996326) (lf 981870486713761803)) (node (node (lf 4228128799) (lf 981902372551442504) (lf 4228128799) (lf 4228128799)) (node (lf 98530627489893313900199942) (lf 104465953243198) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16712130791) (lf 954848888546885656)) (node (node (lf 15637815463) (lf 1144039664711090272) (lf 15637815463) (lf 15637815463)) (lf 14295916691) (lf 3227925) (lf 1867800))) (node (node (node (lf 1187979) (lf 963886880033259604) (lf 1187979) (lf 1187979)) (node (lf 1499191) (lf 8559982885914686996500) (lf 1499191) (lf 1499191)) (lf 140202699579599) (lf 3490145)) (node (node (lf 47832447000599) (lf 1026937275487518774) (lf 47832447000599) (lf 47832447000599)) (node (lf 17114325167) (lf 936839987327189024) (lf 17114325167) (lf 17114325167)) (lf 140203773452495) (lf 954862082686615563)) (node (node (lf 53328528777241) (lf 963886882180743252) (lf 53328528777241) (lf 53328528777241)) (node (lf 927853687049044106) (lf 1071984267011932264) (lf 927853687049044106) (lf 927853687049044106)) (lf 17249018041) (lf 98960878764056)) (node (node (lf 11745468587) (lf 1103473178103300116) (lf 11745468587) (lf 11745468587)) (lf 14295802005) (lf 3522845) (lf 810733699665920028))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 9150395794262824747036) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318390292621) (lf 16443179040) (lf 97318390292621) (lf 97318390292621)) (lf 12618104422856248672326) (lf 3195173)) (node (node (lf 1433739) (lf 14362706006) (lf 1433739) (lf 1433739)) (node (lf 135802505339063) (lf 936830091722489876) (lf 135802505339063) (lf 135802505339063)) (lf 9371954918371161129118) (lf 3309929)) (node (node (lf 118209782210711) (lf 8265105215404137693238) (lf 118209782210711) (lf 118209782210711)) (node (lf 1581121) (lf 936845484885409824) (lf 1581121) (lf 1581121)) (lf 139654017433774) (lf 12080021515)) (node (node (lf 87046200935750735069642768) (lf 14362968150) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 114912724082829) (lf 1071978764487606342) (lf 114912724082829) (lf 114912724082829)) (lf 2105533) (lf 12080021528))) (node (node (node (lf 4630683653) (lf 1008918477186793500) (lf 4630683653) (lf 4630683653)) (node (lf 7449600047) (lf 6272559594774731063308) (lf 7449600047) (lf 7449600047)) (lf 16644833494) (lf 3522871)) (node (node (lf 1450129) (lf 8486322028001467220020) (lf 1450129) (lf 1450129)) (node (lf 16711622839) (lf 999900282278887444) (lf 16711622839) (lf 16711622839)) (lf 15369789635) (lf 3359103)) (node (node (lf 120407060603027) (lf 12885491776) (lf 120407060603027) (lf 120407060603027)) (node (lf 5033730115) (lf 1044949469739221024) (lf 5033730115) (lf 5033730115)) (lf 679987) (lf 119860458373131)) (node (node (lf 11611185315) (lf 119860995244116) (lf 11611185315) (lf 11611185315)) (lf 7449731143) (lf 1153061708850118846) (lf 589848))) (node (node (node (lf 1179780) (lf 119857237147676) (lf 1179780) (lf 1179780)) (node (lf 106114751783085) (lf 8559982881516640485388) (lf 106114751783085) (lf 106114751783085)) (lf 15101305051) (lf 3293511)) (node (node (lf 7748434236364146507923) (lf 116560312827956) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 104465551409306) (lf 828759098526138390) (lf 104465551409306) (lf 104465551409306)) (lf 61029808136231) (lf 119852807421963)) (node (node (lf 86322065875085) (lf 15302393920) (lf 86322065875085) (lf 86322065875085)) (node (lf 117111747289221) (lf 1044936279760633894) (lf 117111747289221) (lf 117111747289221)) (lf 2023543) (lf 1867787)) (node (node (lf 10847144907794593103878) (lf 139652339056726) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1008921229322190992) (lf 3514795) (lf 125358687567896))) (node (node (node (lf 112711552868493) (lf 954863188104085558) (lf 112711552868493) (lf 112711552868493)) (node (lf 12282388627) (lf 7453340366678639755276) (lf 12282388627) (lf 12282388627)) (lf 69825364451415) (lf 3490135)) (node (node (lf 117110136348821) (lf 139650057355316) (lf 117110136348821) (lf 117110136348821)) (node (lf 11732696719070564040734) (lf 936833390257373210) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 8121032777) (lf 98967589650443)) (node (node (lf 6375596055) (lf 14630469704) (lf 6375596055) (lf 6375596055)) (node (lf 57729796874311) (lf 1044942878038360132) (lf 57729796874311) (lf 57729796874311)) (lf 17114783927) (lf 10469212184)) (node (node (lf 1450149) (lf 15436906598) (lf 1450149) (lf 1450149)) (lf 14698569875) (lf 3408153) (lf 17046683672)))) (node (node (node (node (lf 1597573) (lf 8264961085922410414108) (lf 1597573) (lf 1597573)) (node (lf 846771849111306380) (lf 134702926594110) (lf 846771849111306380) (lf 846771849111306380)) (lf 14430134423) (lf 3309863)) (node (node (lf 1695919) (lf 1035947772606201946) (lf 1695919) (lf 1695919)) (node (lf 105015642841239) (lf 7674584206371291693076) (lf 105015642841239) (lf 105015642841239)) (lf 53332689952801) (lf 3539315)) (node (node (lf 117659959279767) (lf 8265123229802647207990) (lf 117659959279767) (lf 117659959279767)) (node (lf 175926222913568) (lf 12348604448) (lf 175926222913568) (lf 175926222913568)) (lf 909393) (lf 963870381587218443)) (node (node (lf 6644080675) (lf 15034056800) (lf 6644080675) (lf 6644080675)) (lf 990906280989769924) (lf 140753864720572) (lf 125356539822104))) (node (node (node (lf 1351813) (lf 1026937273742688284) (lf 1351813) (lf 1351813)) (node (lf 11745452199) (lf 666609715362562060) (lf 11745452199) (lf 11745452199)) (lf 1558297154224275530) (lf 3408193)) (node (node (lf 1543675923) (lf 8486367063997741006900) (lf 1543675923) (lf 1543675923)) (node (lf 1116998273120780468) (lf 1044916484390305812) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 1035953273856082082) (lf 3473791)) (node (node (lf 14698111123) (lf 116561118134336) (lf 14698111123) (lf 14698111123)) (node (lf 15235326147) (lf 882806693040783396) (lf 15235326147) (lf 15235326147)) (lf 2007219) (lf 981901273039798283)) (node (node (lf 12148121765) (lf 126458065109076) (lf 12148121765) (lf 12148121765)) (lf 16040730831) (lf 17249067257) (lf 15302492184))) (node (node (node (lf 614411) (lf 9371954881531346681884) (lf 614411) (lf 614411)) (node (lf 12953460881) (lf 76970511826956) (lf 12953460881) (lf 12953460881)) (lf 15101305045) (lf 3244363)) (node (node (lf 29139004497941) (lf 117659824472116) (lf 29139004497941) (lf 29139004497941)) (node (lf 1548445) (lf 936849887629803542) (lf 1548445) (lf 1548445)) (lf 128108608643239) (lf 810733698323546123)) (node (node (lf 990878240020267148) (lf 9371981922920320254016) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 954875284410613892) (lf 8781587021274110623786) (lf 954875284410613892) (lf 954875284410613892)) (lf 8121147447) (lf 16643981323)) (node (node (lf 15503646887) (lf 15302606938) (lf 15503646887) (lf 15503646887)) (lf 1728595) (lf 3244301) (lf 1035947767908483096))) (node (node (node (lf 112711552966797) (lf 12215222326) (lf 112711552966797) (lf 112711552966797)) (node (lf 169328347856932) (lf 828744804740546580) (lf 169328347856932) (lf 169328347856932)) (lf 140202833862875) (lf 3539291)) (node (node (lf 954862087519248530) (lf 1035927976699035702) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 17114341567) (lf 101166075904032) (lf 17114341567) (lf 17114341567)) (lf 16712016103) (lf 117659287601163)) (node (node (lf 12819095703) (lf 1867848) (lf 12819095703) (lf 12819095703)) (node (lf 1663051) (lf 127555697705030) (lf 1663051) (lf 1663051)) (lf 2039929) (lf 105564659515416)) (node (node (lf 1908901) (lf 17047519358) (lf 1908901) (lf 1908901)) (lf 1531270608053633044) (lf 3195163) (lf 954857689472204828)))) (node (node (node (node (lf 1335443) (lf 1026926278626246684) (lf 1335443) (lf 1335443)) (node (lf 3288719399) (lf 134705745166440) (lf 3288719399) (lf 3288719399)) (lf 1108007568553951382) (lf 3244337)) (node (node (lf 3288473613) (lf 1867948) (lf 3288473613) (lf 3288473613)) (node (lf 9076653869361651925158) (lf 8560036929110215540756) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15101321437) (lf 3424633)) (node (node (lf 1269787) (lf 123157516910646) (lf 1269787) (lf 1269787)) (node (lf 141300197744817) (lf 130854232637472) (lf 141300197744817) (lf 141300197744817)) (lf 860241) (lf 954868679756480523)) (node (node (lf 12013838499) (lf 136354744336504) (lf 12013838499) (lf 12013838499)) (lf 990906280989720716) (lf 1720444884563640382) (lf 981890277923356696))) (node (node (node (lf 13221601413) (lf 9371900838335818137628) (lf 13221601413) (lf 13221601413)) (node (lf 16040452263) (lf 828744804203675660) (lf 16040452263) (lf 16040452263)) (lf 12765570287405265141786) (lf 3547567)) (node (node (lf 10403094675) (lf 12080185396) (lf 10403094675) (lf 10403094675)) (node (lf 12819259563) (lf 8560289130689348747284) (lf 12819259563) (lf 12819259563)) (lf 1099005867797004452) (lf 85771235328024)) (node (node (lf 18143888236557) (lf 8265123235300205346880) (lf 18143888236557) (lf 18143888236557)) (node (lf 1613893) (lf 828755801064947750) (lf 1613893) (lf 1613893)) (lf 1859795) (lf 1008923970718318603)) (node (node (lf 15369281669) (lf 119861129461846) (lf 15369281669) (lf 15369281669)) (lf 1712209) (lf 17249018049) (lf 1008922871206674456))) (node (node (node (lf 1663115) (lf 1144039660147687452) (lf 1663115) (lf 1663115)) (node (lf 3557187619) (lf 828755799320117260) (lf 3557187619) (lf 3557187619)) (lf 14832803997) (lf 3375445)) (node (node (lf 46732801187861) (lf 1026943872423166004) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685058221) (lf 8560172038198548529174) (lf 12685058221) (lf 12685058221)) (lf 9076870068535266394278) (lf 954848888546885643)) (node (node (lf 990895282651824268) (lf 136353133035592) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 56630151028807) (lf 1044936280431722544) (lf 56630151028807) (lf 56630151028807)) (lf 7986798679) (lf 819740897712504856)) (node (node (lf 1368229) (lf 139652607492186) (lf 1368229) (lf 1368229)) (lf 14430150867) (lf 3244303) (lf 15033171992))) (node (node (node (lf 385041) (lf 1409096) (lf 385041) (lf 385041)) (node (lf 9002857885867424759972) (lf 7231817312605183361044) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 122610245099727) (lf 3375457)) (node (node (lf 1237015) (lf 13691699254) (lf 1237015) (lf 1237015)) (node (lf 12819292335) (lf 101166210138144) (lf 12819292335) (lf 12819292335)) (lf 8523735143) (lf 864790088797028363)) (node (node (lf 35736342749209) (lf 16643981384) (lf 35736342749209) (lf 35736342749209)) (node (lf 120410416455883) (lf 1071971072872398928) (lf 120410416455883) (lf 120410416455883)) (lf 25233924200) (lf 15302230040)) (node (node (lf 1908921) (lf 139654620758136) (lf 1908921) (lf 1908921)) (lf 14295916693) (lf 3391773) (lf 11544002588)))) (node (node (node (node (lf 1089541) (lf 954848888547246108) (lf 1089541) (lf 1089541)) (node (lf 4228243499) (lf 1103512766159634536) (lf 4228243499) (lf 4228243499)) (lf 16711950549) (lf 3506485)) (node (node (lf 5436219409) (lf 16644407416) (lf 5436219409) (lf 5436219409)) (node (lf 9076653868811560468630) (lf 855785094202769428) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 17248821457) (lf 3539321)) (node (node (lf 87421711769747) (lf 126456051843126) (lf 87421711769747) (lf 87421711769747)) (node (lf 1153027620231151792) (lf 114354578571296) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 1657385142991847472) (lf 12885426187)) (node (node (lf 15235113123) (lf 8043744303011894837332) (lf 15235113123) (lf 15235113123)) (lf 7449747535) (lf 141304358756543) (lf 1144019866924613656))) (node (node (node (lf 188423) (lf 117658213859356) (lf 188423) (lf 188423)) (node (lf 4362477615) (lf 7231817308207136849932) (lf 4362477615) (lf 4362477615)) (lf 999920078253867162) (lf 3162439)) (node (node (lf 12013723795) (lf 7896161325630509187124) (lf 12013723795) (lf 12013723795)) (node (lf 104466222563498) (lf 101165136347158) (lf 104466222563498) (lf 104466222563498)) (lf 1892455) (lf 13690404875)) (node (node (lf 1279039888305635348) (lf 8486511185782886891584) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 117111747289283) (lf 101166210400294) (lf 117111747289283) (lf 117111747289283)) (lf 2040053) (lf 1144034160575987723)) (node (node (lf 125906229436549) (lf 15302574166) (lf 125906229436549) (lf 125906229436549)) (lf 12396644407632502259728) (lf 3260675) (lf 1117009263874179096))) (node (node (node (lf 1206973497100812292) (lf 954862088592457780) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 12148170915) (lf 101164465569804) (lf 12148170915) (lf 12148170915)) (lf 69825498701915) (lf 3539285)) (node (node (lf 117108525670547) (lf 1117018063994028084) (lf 117108525670547) (lf 117108525670547)) (node (lf 69823350956087) (lf 8781695096670051434518) (lf 69823350956087) (lf 69823350956087)) (lf 1108016365720846502) (lf 1008892084880637963)) (node (node (lf 6375612447) (lf 1008923970718318664) (lf 6375612447) (lf 6375612447)) (node (lf 98531217785703672605851654) (lf 1044939579503476798) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16712130775) (lf 963856087935844376)) (node (node (lf 1515687) (lf 126458870415456) (lf 1515687) (lf 1515687)) (lf 14698602707) (lf 3162391) (lf 136354743648280))) (node (node (node (lf 1302673) (lf 981901278542774356) (lf 1302673) (lf 1302673)) (node (lf 34638307581975) (lf 101165002129428) (lf 34638307581975) (lf 34638307581975)) (lf 140202699579551) (lf 3514795)) (node (node (lf 84022336846697872777953286) (lf 8486457137089800208438) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 17114325151) (lf 999890383049900064) (lf 17114325151) (lf 17114325151)) (lf 140203773452463) (lf 954862086377865268)) (node (node (lf 53330676293661) (lf 981901280690258004) (lf 53330676293661) (lf 53330676293661)) (node (lf 981897982156300426) (lf 8560226103384309628990) (lf 981897982156300426) (lf 981897982156300426)) (lf 16712016057) (lf 963869282075574296)) (node (node (lf 11611234467) (lf 1103478675661520916) (lf 11611234467) (lf 11611234467)) (lf 9003002017000365523092) (lf 3178785) (lf 8043591149838238384156))))))
set_option maxRecDepth 524288 in
private def p20561 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5fc0a04c7f8cda31f634b857498f70ecc2824c7987a610d263bc5650b5931d61bf838306562ec2639c5cd0c8103fe010803f012a31cc07f85df0b9531ce09d805c98e3114c0ab4c6f805601ca23bc47718db0f7c21e4c6b88722e5a634c1690211319e04c802500bd3196257853c98c7115c2c74c618116141262fc0f108ae054a62ec5310b01096e12d827698b70e742e94c598aca16c423885a898a70c141678c5298af11542c74c55860a314e13182c485db0bb40484bb582e62ed2343c18d03f61a1c0d24c51864a0d720a7c16f029d0a4e0c3805d0b9a1802147c293051e14f25dac2391769313e2ee85ce982f09bc30d862f06152f4608085e5000d0c5618a858e963b006c1a846a5847214220e0c19903811a8e2a2853f055d1a861cd8b1c8d3319441df46918c6a0c32347c32f065a14f2346c1630ba51a2e2d8856508e21692344c61d0c311a1e30486108d0b19d42484615842e0a7604b80230c290a5614a85350539185602486148c270124309468380922f4233fc0410d1519f604a8c1681ff056c07f41c58082071202fc04900bd046e025811a823b012c08e435f80860d7a1b8c04f06e10d76021835c86c3010c1b04103807e040a080c03f02010176024805c80c301240304373809e0dca332c6990d05192e34c86648c4b1a6431245f78d4a17da304c6910c11177634885dc8ba71a842e946378d42192a31ac6370c69188631b86208bfb18dc2fe45eb8c6e17aa33ac67f0cf9197633f865c8bf719fc2fd46738d1a1a12315c62b0ce918ee33986868c0b1a2430245bd8d4616f2303c6a30c7516fe35186068a531a3c29440078b7e001a2dec5bd000d04660ac811897b701545ed422f80aa08ba5e7c53f179d09d601c827486f7015c1bd407580a201d225bc541096d09e62a2827886fb015c1be438180ae0e02101c055040501ce028807280e3014403844bd8a8212f225cc541097112ee2a084ba87ff150c1ff427b8a8a09ea13bc54504ed160629f8580972f014c5cb413180a604c25dcc545177131362d8858e829f08e460f4119809602c409a8118829b053c2c6814c98970b5c10442438432026c18482428c5319cc31443218b0a163418d43198642161c18c45ed8b961a842f6405b8092025c011805a81ff02bc08880fe989300c45d34613812e184a623c02b0142011a0e3c041038d30fe0468c3e982b02ac1d6809097a3305402f464d8d4619321bfc05706fd01ee03d8bd102010e0e02b8382845708ac0484507876a08dc2834c458472141a621c2330a0d176e2ed807a98830ff421445d38ba601ea345c68b038d30fe0458506987b06541084bb7800e01ec5db85bc9877023c1e54c3982e2104c085463d8d2218f260acc1500f517562ea807a986f30c41874c3587aa117421841fb809a07ea619c54908be189a618c6970c6130be6168787118e03444024c2d985a033c06a8832985b1ef406b876698570f4c60645c78b8e1972614c5490ae5309e355866b8d4a19aa34bc6990d2d17662ec807a8ccf199c33f86b08cb31a9432c4c25980a09ba611c55308c21662610c6210c6e1a7c2ba46a9875e141a353c6a90d4e301a60fc3af0121304e0508c12983b05bc14281088c1b1a443064c1b807e01ec5e88102983330142b945cd8d4617320c8c0410321305e0ac813700f6017460ac5d30d42172a609c051005601c22ebc5d700f5190e3488642832306440e3461580b6090c2e686a30c29304602b83ab0121178e34885e297a3178c34885d68bbf1a842ef45ef8d4617ba31fc6a10c7d2ede35185d48c1f015c5db45c18b82183a345c60f00f617042ec4613848601ec30986a10ba517162e2868a97372e6c2b84bc5836a2f125cfc549173d189e1dd84e717a117262e48626981f0eec2484c0d87da302e32e85750b8f171c34e4c0982fa124a032c065072d301e2a48598980b1a5430dc6a50c35155e1e883ec880f155c1ac8406980703241384c018a4e09c25ffc5490ae92ff60bf849297f7196c1f64bf98cfa171c319830c97ef0f4c2184bf58aaa1662311c1850619187635486228b87187418685c30c612fce35386a90c312fc612a8270970b13dc1ac8b8497df03f41414bed8bf2196e34c865a8cd319a435485f497d7156c2d345e98b8e17a232bc65717d31aa43344be78b8618941414be58cae1986354866097c70b04161826904052f862fc8bdf8d3218725eec017003212ba5edc19f0466080a5ecc55917af03f42044bd585aa163a120c24103020c3a117c22f04052f4e22a8345071d2f462b883cd89221a5c34c867a878b0f1404183cc896b150425a4bcf8b5e1602140c55505be0a025e6c3d107d52f2e0058019069d065e0cb819505892f2616082c500aa06541188202978f0bbc160427584ea02e40754bc58a8a0aa41688276978702d40754bc1859a0b125dfc5b3177b0b4c2c74bbb8c8a179634485e497730b2c12e82768333065c0cc853c976f0ec41c14bb5876a02425d9c45107252ec62288396975f0eb41e54bad877e2eae31f86a10ca12ea61d683cb00fe121a242c545036a12f2240c485011a12025d3c0a9008d2e9622c82db0b1d2e8e22c858e974311442c74b9f8ae62e762cb8b9b8d262e6635486a6972f03140984b958a9e15d25c9c3db07ba00725c8c19b045e074a5c7c45d07aa10ba4c8c3bb1321) (ReplayFast.packedGroup 6 0x13b425b4c0d8a9a30322ebc5d7172937161a48dc3837a12ea6e0cbdf04e133c627b8cf08ec3035406b87609b7f06cc25e4dbd836612da6ddc17d0f3136e60bf813e999305fc24a8cc9027d36de2d585a90ac6363a6dac55b0b5136ce0d882109b63092c1084daf98020fb2627c551189d017e011805e9a4f150c6934dad813201725f2c3d117c910de1ea84369b3b11246ce422f873208ba281c16d0a0535ce0b68d728bbb00842ee4d5b88b2356a6d5c2df17e932962268ca498d302f46344caf855232ba5e3c2c9178d365e2d98d969b2b09746ca4d1585ae3452635c16d18d52fae2d78bea9b47368c03a8da9801a003c6d3c203011e0df26d2c129087e14ec1624da38102020c101801b06f936865f082709b3f14d415f4d9d825236126cdc263052d36662778bce9b2f0bc469d4d9585960afa6c9c53909b5364612e82cb0581363e1d982330a0936361da81730b46121a6c5c47901e936262d885a893d3139427389e89b0f13dc4b94971858a08145e4496d92e2138c4b64c6f814231ba6c2c3d9087d0e7e04c839f0d05360e29e868f173712b400e43738a922e6c2ca422f864e0dca0cdc19b045d140e1d8843b090d1406280808f0a05360601b80708b7f00c40234225898e08920d2c5bf034935fe22c81568c13173c30481a49afb11541ff4d7b87a60faa6bcc6590cf212526b6cd6d0d3935de30581c49aeb10ac24141e583e607926b9c43b026135c62a08bbc9adf086c2e94d6d8cea12526b5c30f092a19d4319416782ce101408041e583ca12da6b2c2cf02a1127624e8d648bbb04ec04a805c81b7036c2ee85f08bdb009c2f64a4f804202545274d698a6e0ffa6b3c45507ae0ffa6b2c49f0b1d358e25284b49ac30b2c13c4d5f83160712627c4f709911a9e29b8531082d087627b82df19e1064610e81908c8b1a9c61445e58a9e30645f845d78d2a186c5f840018c8a190c2f285d700020402572c4a5096d19f6025867c89bb186c13944d989ba14c426c4a4f8276313a520ca4115ca04e45274a41827604d45204cb587ae115465a4d5d8a9216526adc06f072d35660c5867e989f017462780da9aa3168c14f4bcf8ab62f3a07dc2cf1aa103e607d80f9176d345e2b082a51a2d305e12a8c169aaf0b7414f44918aa2124433b8b991aab13dc2ca4cd399a619da342c6850d61354e18586350d65335616d8cd49aa3113409481509a9f186c1384b1984fe2c626a6cbdf0cf5352e17782c9063d3526226858e997b32f413b4d47894a136a6a2c0d50aad19fe10b867e9a8714dc29d81a09a83098c69ec2cd058117b604c8163027210b402e85ed1a7934fe0c58225844a071a69ec0b10272046a69dc5670b4d34e603880751a6f0b3c5d1410382c202cc0814d3587c234ce199853c88ef112c1bb8476986330c42bb4d3187861282697c3b306660df266bc2c919ad1e0e3c188010ec603544174801819e035c3dc47838f06200406888c29a5b10c4334c669028134ae164858e9a53158c2d24d2787ae15b429e4bbd8b722ef2684c5210a463422692c453094133fe2b382f119fd348e1ef84169a430ab468b4cbf896e12d401e8cbe9763127c5d84d1f84c2038413c442f88be10ba68ec2db00de083268dc2df061934662ae8d178b6e1602689cd130de9345602880550376083a689c05100aa09240d7820a9a2301445d94d0f81a2155a686c329176d33ee044807d00ae014467d4d0b88b20e4a53aca7f14ea04dc51546d1888e1b42681c0d51843308413846ff8366082a36cc255019e09c2368c05700a611bc22046c387a60fb235dc05700a6112468146b78d6e1b4435d80d70d851b4606880cf0dfd1ade35b86d101aa1b625f7c55917dd2f962ac80fd01a210245f283ec9a130fb4683c2711a0b188432f4c5f80a20044004805318be0532681c3d9088534060288055041d33fe2d985a8899b133429e444580ae014c1ef8479088933f6124820c97cf2f9c3564cfb87960e4a67cc45f0861171e2e383ec948b04ec09a8a44999f0b4c667419f8b1a0c8a0cec19d033e14f267bc5870b0609a467ac53d033e0b12679c45d0cd619e42494cf18aa2165a017c02f008d1a9e3538692994b0f7c6524cef98622e52676c4530a7e16d4167858e99d7309c2184ce9885a0dca673c03901e133962da858e99c70154118809080f700fc03d4ce1807a007266fc5b10b4933762558cdb8ad614f20fdc215031a07ea1afc3a709820d7a66ccbdf0c61335e1748263057d335622c806f02ad334e5cc859499a3124c33a86b0999f09241914ccd835e09da665c5b70b1d03d61ef843e81df03d400580ee999317dc33c4cc78a6e12d2662c2310609330e27884b486ab01bc108434d869a003c1aa4cc189e212f265fc32b069d32f629c84ba99770974162443788ce10da65cc3d907fd32de0dd8278996b0d141ff4cb38ada105a658c56d053132be16881b504f50a0e12a82df050532b629b84b7096a00f4196834e99570d1425d4ca985ba0b02653c67909213296094843e994712a400e4ca188be10ca64fc04b009e31e464ec3d317f619b264dc1850929326607283fe992f12a4253801c992b0edc2484c9387da03240ab4c918a6610f2647c5410b1d3236166858e986330c41864c8b81ce09e2644c2390a09321e06b8142990b092418d4c8398fa17e2640c04b0092)) (q (ReplayFast.packedGroup 6 0x8fe06c819306de228444187f701ae327206cc193059e31fc06c844d0252320c21f40d990f607b4167854108b20c842c788831122227c43a8df501b208fc1c18331066612d425d84e1034637bc12982550b3616b4437423f811e0eac1d98e530b5a21bc5ca86951c66186c11f85110a3609bc3438b4e98ff064c63f844d1b4a39146d14c7f832631fc43d8895059e150422c858f110633042db889e998322842dd8d6306de22446f1889a98ff064c44a8883112231fc4504c838a6e14ec5e484ba8327064c44b43b7803a09a46c1419383260edc44a895308920f641ff80c903da367421f811706421fdc641895119920eec4bb4c8387fe0324641887498ab13c45e743b7876e225a5c3ccd705d238fa1dbc3b712a70d1443d43b7832611241ec83ff0192367421f83b718aa045c5c389f710ba37246648da712a52e1e0c983d90892367421f83b718aa227c6b1841b10ee140444d888709ee2e1a604c4611811315622483d913c6263c1a28e0f1cba33021dbc8970326367422483e710f6225422483d9068a0ffc45087f70a9203ac72e8033097a0e5c3bc84e1076e05f46b685728327064c44b8c55068a0cac1c04c7b88be355262acc55113e0c866b1832098ab224444f88a11ac6106c280889b10ee37744434c258c9619b226ec5af1c690c862d7855b1b6a169417e8c7a8327064c44b41ed859236dc2d98e4c832713740c9837f0702023400c833106660cac16484bb096a068c27081ed03d213b47398457064204c41778bc904a6309461485730a9627d20c9c455068a0b240c983ff019239c426fc455068a0ffc29c84a9066608c41c180b7011a0eac73381308327150c22a8d2b0b660d14164805706de0f3c29985370a760f6c25d84b507062f24270808f011a0eac1d98117172e394c73582bf17260b740c984df0aee1a5470b866b0869137626e837f0702023c04683b30036006419883330656080c73985850b1a115c25d8c550262169429a8bc89ce312ec73884b489bb11541a284dd07060cc41998e7387fe12ec25a80c91ce3068c2708d39980a09ca26ec34508aa0eac1cb83750106150c02b8e7107fe032401984dd1a7201c406f814719ef33dc00e4e71868a11541d5839700ae14dc25d803503522e4a713c255068a32ac25a81a309c2389a737c109082d370643786d90ef136e60be813e990736e46418dc10bf1170e067817b0b8539b60cd82be9cd711540358e69868e0e5a733c45500ae326400e832b072e051c1ff4231858a0b0411882029ccb09546104da184aa033c6d081429cc712a40d484b69b83148c6e044dd8a62151c655857503461372730c5690a79397e04d8d589cbb11241ec8039807a00e41ff4ca9980e045c6544e5b8a7e098c2b0853c9ca7394c1014e59860a0afa1e6c3cd1851305e16f8c169caf16341cb406588b201920a5c14b041d395606a83ec9ca712a46e64e3380ae0dbc34a869f0cd618d463c830b022e38ca63fc36f18fd394606a8df4993b224464e88949c9f005c101478b81a21e2a26ac52b0a5a135262ac13118aa0b0a726c2ef1b3d341e68383f09c97158415282969c9304b417f843f0a6616a2723c3590aea1a6c33984c8994712f425b834919453916167844b025210fc29b853b179212ec1c581529c8714e45e44e4184c637c62b5829a87a30f446f88bf08eb703543ad4e239c462e5271fc19b1b3538f602c81449c77341c6a245eb8cbe17ac08a4e398cbe17ac0894e37854e160271ac55b0b4909be12a826e9b4b11341678da49a670cc46994da78592332a6d1cda71b52368c167812901e20552719c2dd17c538c6164826305d20b026d3c0170032369a717c0d71beb34246fa45c385be170a6bccd7907e10f9e1f3812f087d38b629a8bc69c570bec2b385a89c53035c1f7cc0107dd37e66fc88e69c4f309461446918d221aca712c1b3041131560988c549b3f367c2d44e2384aa3092710c0d7193d387e2b2853c9c3b0eac1e54e1b82fe05ec3e94dcb85a6372a70cc0df0039385e4eb8dfd13a5301660285769c2b0e0c1d583969b7736ec40b4e13811a0c12708c17f0ecd166e1d9859b1a660e0a64cc455068e3262707c3ff1c1b02dc0754e0b87761252704c5af1b6933be16f8cee994f19ac6534e078032003c0784ddd89ee3772649cc930aed339629f8ce4986f30dc2ba4e058aaa0b7c2cb4e0386660e0a2d6c2fb0b59324e22c86950cb2324a700c5b11a5116b62b385ac970f0d642308b8698ff152463f842e9bff139c2b84dfd89ee138c5cf4dfb82d202f40984df985be22a26fbc627116d37d62ba8df38d2a186c32c8dae9be334141f64def984a15da641cc831b71170e2e18bf09bdb13b425a4db785de36da6f5cd35070537a61f180b5082d379e27584a51bc137960bf81449b7f13c46df4c9d993a10ba6b1c4eb1ac537762338ddc9bc7117c2178c271aab15446aa4de18aba13526efc1f10421253627b894c9bbb0d645c34ddb955614545524dd989ee26ba6ebc0d701aa1daa26ec4dd0d2910be1e9842e99b3035c66c4dd5803a09ac32bc3e30a790fae217865707d5374e31a830a9ba30f8c0828cb28eb3035c06a875899b305fc5f88cd9061d30ae0688c2a981b0f446064c0b98160fc26e7c24d042136de2d98db6999714fc6654dcd832a12ea6e5c249042137261dd89789b8f) (q (ReplayFast.packedGroup 6 0x14f2285c0810106142a721c3df1c8539d6133801c973b15245ce4e7381ce39c668f827904be0072737c56d07c6099c29e4e6d87aa119c2034e6780de342a3e4c45d0f9132ce0838cb29ca7158472640b9817202ec29e4e4d84ce0a5a722c4590729390e226843c9b3f02dc0a942ed85b601bc0d9820e8573045c15c843308b6367a175c2eb05d90f961f2837c86eb2ecc63a83750c1d38fe040807f060938ee01781f881ef154c07b4bd788ce2f5a71ac2df06152f5e1ea8bd6994b11ac6524e338d2238122acc3d50ab133ae2a9846707aa33ac2ca4e2d8106122a713c2cf05fe04841604d5799da0362661c45319c92e6e17e8cc3057d0f061e183c1012116662b4853d081312ac5cd40f78cc22e641ea84670812166407b8d569953119c6544d7f867e0ffa654c6950d2619ac5cc8ca9086130960c280fd157d18de31b85ca8ab3156407e8c250861264e2a983d508ce33ac2cc4985930a119c4c9406b80d635fa70bc25501aa09c2668ccd10b313776135823087030ab41c040d981b2225a669ccd3092533d667a82309b930ab418e4d798c36179a612cc250811120e1d8848297ef0ecc699838295672acc5fb4d5381920fc269ac08309112e765ce857499f303040864cad984a2e3a63ec3b106fd309e1f0853c980f117c2a48c7d0cda1ab467c8c07022e0b746c84bd981c606fc13c4bc98b02157c2114ab38cda196c6bd40d99bba03642db8d34929b0b74704459f806e05520cbc3d508ba2f6206cc0d91aa6377206cc0d9059e2acc2cf844d0252065c656459f956622544a6887b094a11646e684b519f6167a4a6cbc910f603640cb811711062284448845f19f2309c4a64bc990f60b3c1318bc9022e37346bc80d9110622844488cf90cda372432d84b5066e35ea662c2c5198a0b024a6ce170aaa36ac4a685949c2f355448f4e1589e234826dbc0d51c7532b66db8cac956713c46ee419788b20b3c559834919f6065a26fc2ef09bd32fe1d8837c995b32fc6568442845303543614195832a08a2707c45b0b5137be0c2830e9bdb15943434de3801a006c1a74bc99b6e2f2425b4cdb8a82129466d4cf987a633e26b6c4791949167e1a08d6c832f0b3c6db84b5096e0d040cb859e9adb13b46b684b69bbb03642144dcd88b2003c0358349194d372625484a70b3d36de29c84a9046136a61d884889b4b0e0c1c94da380a62f8a6cec59d057d35e60298013046135b60d4859e924315242a7854b1241358e08582949abb12a40d484ba9aa716bc69ac59b10f533061d883b309b9036616780d904ba039c0da827881b3036443248b589ce22d264ec4e7116d2f8e16082c300aa16724a9c05300aa0b0a2cfc2cf0b3a0074092823081b3254c06c459d84d209ac00e441180a601440aa40d988ae036420883d90d76367409483ff0886037c0728cc110f51046208887a89bf0b0c16080550a6a2f8a208c41101b20b3c2cd859d0b5e167c64e842708ae0ffc60082cf09be051c6ae44df8a820e5465384df1a6a32ac25a82531aa51046208887a99ef38b43434cc785de0c72208c457198e0ffc06f80d908220b3c2cd85af084e15946008cf71abb08c41298539195612d46a9c1a309c237bc44f4cf7824239ba663c87b01b20f5c2cd85af084d329e70a839488230b3c2a0826305f6159c11f82bf0242329c10184110339329e17d8263057e329c04782330b5a104c24142298452080a64ec3d719392f8e2d982ef17c60b0c661c2330b4d3306094859b06f2167467b4ca784c60bec2b38e6d053d327629d82bf058205b4729808f090531fe15f8bdb0a791a1e2d982ef0b51104629d853705f6373415f40d9914203641ec84570252110c6ce83b119260ffc16786bb0d0e12242088c010192106c44f823104a631fa649c34519070cac1be4c7f8a923082600c54104d212a429e40d981b22282545c1d50b010e2e22e8ca7171d03664a980d88403300421840d981b2227c22b8541059e163c54580e50dea2d3c66140d9912a036422b82cf0a8215bc2c785bb071621ec22b820107291a1623086851ab9300e2b581cf094a13b426b420180d601441008b4f1c4e244a1c5c457059e117c2a485750d2a1a4c30d866b1732166416e838b0862045c160853b0a7239ca1c5c3cf0a4e0e2a5cacd530b2d2d3e22b85370952129c70c83fe956712d472184bc8403014422b8e3119ae051c72983ff04022e4a545c3ff0af6331a281c4a51bd90366167805701b20ec428184870d0f022c0b98be281b309b406c459b8a8234da1f5c46106e50e2e60183fe8713045c21a438189de346211fc26305f60b020c9c26305f60afa06cc8970326036411f8381112a07b419b88830fee21dc43a80d7077605fc6bc438190f608fc06c832b0a82064c02b836f07120e141a48895110622841f583e701e61fdc43b801d01ae0eec13484a91566118444383df0a7a157c6fa889e847f03641958193047e0e2c1c08da51b520d3a1c5c2cf0a820e2c69b8e450b5e220c43b8891113e139c217c3d3192508fe06c832b03260dbc11f8e45112a0fae44188a110ee22441dd845f194e10ba190c3d307d508fe1c0844d1b46369206cc19301b208fc19088830b36227a11fc87b112a08fc06c81930896220c4508687113e358c280889b09ee369c3fb80d710ea05fc0778a8a8d0f220c2cdce2f0fed) (ReplayFast.packedGroup 6 0x38b26ebc51d146534fe13f81c4945710ac1c1437d81061e7a148c38306fa112c21f40bd84ce02f414882c79a7a066c163435d845a307a000c00106b9288e1b18c50838f28a403f8a2b144a085c53a8a33008e00bc00f8a23031634fc0e381a5834a182a69fc4c5145d338622783fe9457077c515415d82ba08642e945c18d1e3382268c4d1098e191c2e08d3e945328a40f88a2a978313140e34a7583ee28aa268c4c7064a0e9c1b044cd89a21332031c2db00c6055a51eca3d14e92026166880896331e2c3e0476d8eda2c643f780d50fd12c6606780d110bd1db63b9875501ae1db245dc44d1cfd20c606a88ba86bf0c941af40f3807603ca03dc07b00020016002835c90132f040b582be90071d9441880d510051e2e6eb878b10112b065608b1916013c760548ebc9e37003400d83529e330f5c7304f1781ce0b6422b84109e2b06d46e34f1387a603441f64f1188aa0d147574f0f88a63132786c05700a20e4a785c05100aa161c1074d0d8742343267ec05500a6098c5e04a79810e01f412846ff80fa021c53c86ff19fa094253cc74900aa014c2708dbd0a722f02520ca4114f11bfe3a486f500a2015437f4d938a6a364a784c44708853c1e1fe83529e0b15ac7824cfd80a2015437a82d319f932161698c849e0b073c26d8539052d39a602a8053059a0b0a6b4c499175d32ee02a8053059632ea61ec455068a35a4655424780ce0b34107821103fe02ac734801c82470b6c0378127024600741238c3d1a3930561668c1503fe3672781c33f093e3a0a60ac01d025e2f8a123c2471d7e0ddc21e8c15072511b61bb846d0879370e1a58dc29e03083c05180729dff12a40d58caa9df70d146ad8e4507563bec70181b319553bf615e853c9df701bc166877b8252054a066c259019a09c23abc77b0f1a035c3ab4c198a7e150c21244d78456135a5f3c54f183209ba41ac18b100f085c0e3452f8a5e162c74847b3906a0354403477f85be2f9a3afc77f0ebe035c3d94b5f968e2b4c13f8b5e9def0af46358c7e98c7150c16d8c629d1b02e400e4b1d801a2c722f8c5f1003938de2b08e36861305b4746425784ae09c214ec30904320a72761c01b002600341678d9c9d57150c7614c45888e114c098420d8b1a0832015c02b1d552b8e1da8c44947b2b8c77b8a3c817702dc05d843e9df3115c1ff425b8542096a571c13b147928ee09d813514752a0e2808505076a16a2540c5b305ea16a2526c2a3063128fe51f8139026a293251fca3f02762b8a53cca79145d29de53b8137150129e6541813714f128f6525813514793bde09c8ae09deb2a24519813714f92ba609d813915d11826011860900bd3bce00a83509de302e40754eef85aa054a641c38519053bb621581309dd701fc04683c899070eac6414ee98b7234aa773c00b1dcd18060b8810e8bdf17bc3004ee780320d42744c2c90645212e4258765030a20625e1c4a509d612da4a1c0bd1d11213e0168bc2903b00b40784815821e043403f879f8016011a3cac795030a05fc3af47958f2a05f440a476b8ed6250c3cf817d10391dae3b5884f02f61f623b5c18502fe1daa65fc32b197d371e2528dc69dcb111c237843e9dc705bc0874ee1859210fc22183b106560bac5f14c5d8892362a13bc2ab036a3b8413b858718ba12da770c539096d12ae25584da8ce314dc21f8443066632fa2f5c5eb07e1046e234811b0bde19c2357c6730d5d3b7e1c082ad09e2345c5c881f89dbb00f4743494d88b6253418646898aaa1a2276dc4c709862dba5f3c55517ce2fd276cc1fd01b1001e1938029000d3b5e058815902353b5605e8d729b0b11246c24ed38b663b4616a8ecf8a86318a707c2dd1c1d2d865b084c716b93b362b784269d97035c5f84ec984aa3082763c4f716f53b16088830c9d8711242c745c78b8e15c2760cd69097504060888100998f16cc6634e4580de39125ecc2d917b1017e04b805e9b6b16bc6da4e97888e3a5a07cc03f01f1000601f80008203056c0804ebf849a091c0484eb38b62111c7594db58ab6169411c8db49d7323dc22885b11d7221bc2c58c8c9d7b00b40234ccd85ae333275dc56309fe169a75cc58f0a82246a75bc2d70b1d3ad62d3823317360b0c06181309843033c61042f585ea0bcc0484eb388de1282663c2c9198d373e0318dce9d6300dc01d814c9d5f014402b83949b47014c02b84428caf041414d45f19cea195a2f1c3450969040e2f885e30205314e167805300aa02140438c531b453ab6252856b039e136a755c0a100e93aa6253834309693a9e25e84b7094e0d3a752c1c903413a8e16a8c709ce70d2c7394e7d88ae39f400e4ea1895206ac25b4e9f8176055274ec15702a602dc6734e9b807603c274cc01d024a2f8a19ac3e106690e7e012839e984f15b46134e9788d603d274ac345072d3a4e1a183db07fd3a46029805505893a3e2c381569d0f015c7434e8d82e60b02745c3ad09113a260b4810a9b5b00946d64e8786560072080c0af02013a1614d829702de042a716c07f1c5936a66d48442823f047c0a842838aaa0a0a741c379071d3a0665f84428d1309bc34482829cff048c21f4e7d81be04946b240c18536030429e46578ada195a73dc4b70a72129c25482791cf3037400e4e7784be098400e4e7385b20d0c7394e7584ca39d220ac415081e)))) (q (q (ReplayFast.packedGroup 6 0x48c45881850aee1a7433a851e86730ce446e8865116e16bc17088d90776185c471850109ca16bc47384f709e236fc6248b8c867322f419c88dc88d30d1475484b50a6e12a477c8c991c310ce62cd88dd10ca201417088d9024622c40bf88b70776125433c86590f0e11a4467841b118e034478983ed1992234c2908117089603d46c5845b067111a6170840108460d146df43bd83d612f2091c2e111b2048c467846911ce11841de88e5193a0dcc1e6c50f07990ef645e87870246233c23488e70aa611dc46983bd054a22a46d38bd708b211543318805118e196478943bd877a346427588dc877b048c46782e111b211a4473855308c20ef447185011d8d11de2258da688d322f423488e50a7e048c46782e111b2165422c844b08aa201446988c708ba331c15288a917ca1e1a234c46908ed10e629d85330d0e10e45e344778246233c2a682e111b2234c22e8df688d322f422588dd0a821652217c0fd1951048e2ed88e5193a176c47288bd08d22014091847711a621942d982d500de318c21788c688ef11a46b68804824721942ed88e5091211a440282d5117a239c31588d307be22ec721837908b210fc23b870900de3afc6d981228c57152417088d908be37da2f5c2d51e49176e2348805117a171622c82d5199511a645e82e111b211a433c85c488d3176c463846911ce196446e854110ca2efc22588d31e261e1a2edc46911ce150c45e84550b2b2efc43244698b2a239423485da8b2b3d143c385db0cf219dc5cc846911ca22f42ca85511e7916562fb82e111b205f44f4859511a6116c22580f5022e237409f80c901a232d446344698cf61a5c2a484688bb70b8446c85c58f0e05f428fc495077622da283c0d10bd5122622d88e70a920ef2234cdff116d0ef645b833905c223641de862711c90ef645b82e111b20eec20088e708d212241da83ad077911a645b82e111b20eec473807f187e2ebc1decb8511c6379c46e4339919e237419c88e505c237dc46c433991ce0ce44718d550d6219d417088d9181e22da19cc55f094a13ac6a385071bc107460e881a085c30ce4170878686730ce420e88e485c30ce44728469054e22a41de880505c2116c4678be5083e231a234c51f067223942da84690b01147e19c88e50abe233c45b833911ca156c2ae88e70a02238c27b84e506b22e24234c4f111b90ef6229833911ca16d429f858f05b621920e6c1cd039e14121b8c45118990ce6432833911ce16c47a388dc867332745de82e108b60dcc27b88e30c8a13d42c888b11bf2300c46e42e3894a32aa170c8bd1e92147c46e88650c2e238c28b850f0b62239c2da88e50a9216e4458848d0e0a1c1c45b8e4707720ef44638dff1bfa0dcc34a869b05ba0b8c6fc82e10cb219ac33985d50bb6098c326862b1a7a045c2e284691af631e419c83708b8b185c4718bcd06b20cdc7a5451f90ca23747a485b111ce16d447285490b0e22dc64e8e47118e3cfc6ff88050d3601bc2e286170366238c10884f7047a147a6a9c3371aa5391e2da88e5193a22dc43288dd0b62239c2a486170366238c65584f70946391c20c88ce9e97185c0d988e30976128c6274f3f916e3d242da88e50b62239c2a48dff0d2a19642fb85b91162161424f878702f63cfa7a4c8dd10ca3d1e45e85411e812a2e2ae84a509d62f0c54584da9e8b13dc79ec38111c52ef65de88dc8b8f03442e34bbd8a82219479e8bbc9e8715045d04f4188a2323279fc0d107da1b0c1f883cf11a60cdc21f8397022e016409e4f3d88a222f2606c0d1181939de0d48e769e77019c1ba4e2585a609247124f3981ae04fa79bc4f713e53cd61d783ca9e67182c2e6805e9e0f0ff46f14e6180763c1a357c4a51cc1132e27b8cf10d5e132a798c17d1e5f03f466940f180760ff45e580f09e5b30e47044f2b88ae3ca616781569e4f104c4a14f25849e0c8a571c5a315c53c8e20986009027033c06a881297bb29d42578bdd001a03aa703c56308e6169627e85a49bc700ec70383528037005c00d8de319460d4a401c4ef1c6d1e164018f2301a2035c3c24f238f76033c4624361880a0d82790c5630b5133a61d18ce89d9f054c01981509a1b013c6864eb785563332738cc97037612ea6bcc2d7037639c2039c03300e5334e06781131af22fc24f4c45f19a525b64f4896c9d1f14ac5de4e77992e12e2622cc45189906e607181b89c97038c0e34bf384de2fcc7024dd785ae39dc13c4d61868e35f2618c17b186132de16d8150995315dc08985e90d39316e62d8ca899670b5c65b4ca98a92275a645c2d7035e096a62dcc5b139506e60dc81c698b716c42a6854f136e244c2388e2a983f11fc6594a758032003c0754a35946a20b406788c0946b034406a87fe890705b42414a338b720b5418e431b8b6e345c72581dd0635098616b826101ba32da518c5451d6d28be1ea8ca8945b0b646454a29837203a413c4a27814a01c2512c2cf1d9d288629c8531052d185e0d98dc684870b5418f42378b0a3a3a119c09d18b5071e12e8d60832328a46eb8a31015229d451986ff1442071c5178c1f1e4228d41d78091046e08cc11c8a25144e28b40c8860d0c2e090a790ca750a2628ca60fc0a914ea28cc37f81c7098a13045128a35046e307a6ebca751bad0d76055835c9e3f0ec421d83829cff02a40484e2d8b46) (q (ReplayFast.packedGroup 6 0x15cc22a8cdf04ba15bc2dd8f0313de26fc51789ce8b2b21743b38811107e16544234d1b82f6346a404c8091cb10dc61b884289c87311c10848b5916a38f678a889698631f844a58c3110ad381e27182df0fee30c43bc4ddd8b763aaa0e5c2ef150506860e581a082ab0cdc0aa4c0f912e26542a78c0f1cc928b6124887a837f161c10441ad81ce28b477c81bf0359373e07e8282863b3b8c18e4db78b6632265148994981715d461b8695047a17dc71e8210834307fc0d048ef91de2e4a5fcc61710f52f8e417855710792f660be849492b33164644868a92130b3466248ef83fe2fe245ac617132904ae1668019001636745f181fd02560242411cd0f137d15362a5854c8d0b04bc6ee44e38ade1bfc270868509c625b427388ef0a9e381c7508dbd090a14e42538337196603240708c0b12b118ae31584b70a722f622a6c54d0a9e2422271c68509c2138c273896f1c0e06cc6e784bc82a30b6c092815089c71a1470384e7116a2564342896f0366138425e83371046138c47785d7019233546db48238d0a23bc12a80d71a0d138e271882291df360427188ee92b3138c4ac41ad835a2e4a5f2c16d17c9178e25285e29c2312942f1887a9c1f33544ca4c578a86315a342c6850c2e381e27388769bff15041b84d038a9e09546814dfd83ae07ac14d4df9889e37de2d88c8c9beb0b6c6474de78ade10926f0c0b901d9373e1a28db789c626626d9c471094131b623c8c6c916b138c45a4d819b02138c273897297ab114c2dc8bd49b031a142708eac9aff073c6a3425b836a096a6b6c1b703520072673cce71d3612e218ac4a709520382188c3110629327605a80b719391f56425817b02fe1f526b5c6ff09c212f425b8d4f8696325a6a1c3410969328e25e83411945278622e89e09a7f159c18184750b5134d6223858e9a630f5c20b4d2597ba3bc203acecf00ea3bba0bac10702e9348e03f8d3485f300b41ff42f785ee0be40484441859a083a070c0e901c10b1e1318d9b08820b1a070c0e1003934663c18df49a0b16c42378e2a99ef250c14f44fd89fe13f4048451980da0e5a28bc5170a3235aa342c4e712dd03060608e848a1b145c286868499c702dc076435180d20d4266fc25d05523332669c1731989257e244845f08ce257a665c2db199301bc22c81529973311c6e5415588b20552654c35306562eca64ec2c7053d32666fd829e992305ec6694c6785de0b242b38cff1b2e3bdc66b466998c6036221ac66908692a0e54185a698af0f5c2cc4c53818e358400e4c45848a092c0484c3f88fa02422d2c56508fa1692613cbf1181f032466a4ad784ba2b5a51cc3011471300e73a829a97f3072c6a14bbf85b62efa0fcc1f900621d6e053804688731df43ad41ed887207b421e4be598d604c41358c7e970b11bc5c24bd782f63cba5e6c2fb18b11df606b80d10ef911064a1829887cb11bc77283e508812f1e6488b8c87133bac692415585b601bc722815506de0e225dfc06f041d2ef606481c6975f09ac12e80ea971b11bc66f4b858d0e14ac1648cf7025e04b462240f5884a159407a8c691a45166e5fc8494866307fc22c806f0b360cb419883948b370b3c2cd801d05763a7a071c0e31cf12c6605a810a837706ec1084ad98b720b54191427995b209e2516c0e7145a14ec77c4ae9889232e21bdc42b06f52b76787842895b314ec1ff446b88d6348a56bc1af14592aee12a8db686ab0b6c1aa459f8076167a543c3d9172d29c67918ee31c11296e22c83968273296c09c8137150d296e0c8813514a103fe5938a6d01fe2ad204cc09914c2027c52d4099812e02645aa407b94c604ec58a4003859a0842000c07b00060002521c049009e290a454c2cd057d19062a688a88c0f2e4c1ff45f1984e17c219ec6410c0e0cf251cc5b11d7517b656b8adb14722aec5388add0bda2b62572c4f11c6d291e34b8c7318cd1a36025868c946b01fc04683ca92c7117c22e89629453150c62b4a2385de0b2415f49e9805a3a324d6cb7d1db62d1a4b4cf3713ed25962d982ef04851a463488cf092bb0e4c6c0838e91cf0c0475d48e59a0a1b0a471c65b0d8523661878c370c5e148c6a748d395d2294c09a8a4691930024779481390261e4a311c6790c5e06144648622919f129425d48c99c1e124a251c4a309751e2e3c58b19106e033c46547bf83462b923dac105018d1ece0d989948f13069c0d8801c8f0328d43da80d70f01080609f85f90bea2f7c5f482008ed31da43d980d1019e23223b4c7bf0ed2035c3c448c78ade10a245ec4f11b79087e111821f166d20160c58f33100922ee17089e2916f0b844a0884d02f61f5a458c9ad1c5e215a454c54f0a922432402c2231a7d1e1e2a18f188e130b546e747079e2e317a382c0ab1e691ac62288e8e8d2f0e6c511467b85ae28a233bc4551afd11b6223846c895715a42554663826a3b5a290c0150a41143e228850e857316c4703427789e209da159c2b30571193617e8eb48c570b6473d459b859e3a62060c267018116562a98bd68a430024629451f88963a0a26fc2c909bd11ee23d8e488a1f16e4698448992ba25a42308964890710ec2414477842e2f0218bc16b19c50c4e18983170b1d0d7e1b2835e8673039406f840885c30b840be818510350b86708879c82470ce44728c9d0f0e0ce447282e111b2) (ReplayFast.packedGroup 6 0x1cc43780e700e61e4448d88ed0246138c2bb869f0c6a06cc07489170832394448040e9830a0c3c11e83888177246c039c0e709c6153c2b886950c3603b4074807306e2048c05d82d904c21a2c4ac84710b620ebc250845110f5098619984e30a9e220c13083cf0ef2171c3fb433387ae106413042d99c0e2282130c54509c6153c2b8869f0c6a1a7433a88b719de0c3416e87f7112a22845fe825d1b2a116c70f8bdb18ed01ce07480ed01ce0b3413080bb035e0b641f8841109c6153c2b8869317320b3434f8635038e03240398333043a217421787e680e70b344ac8c591bfe020c16e8073061608f40dd441189c6153c2b8869317321534345895908e216c41d784a108a226521f8c8b709c6153c2b8869f0c6a071c187830d047a0b741088d910066338a16cc0e708320b62199c8590fc6346c4fa42d984c206bc16680e901da153c45b82d9062a09e468a8343069620ac38a8dd685b303b40748261116e02ec271854f0ae21a7c31a856f061a0b746c88d9518d22e442798ac084c3039c16680e901da138c2a785710d3e18d434a861b024609bc5f881a3185a106445b830f047a390a074c0ed09c6153c2b8869317321a5432c80e701d2098405d86f5112e06d406c83330822071c65280c90d86275c10e89d284c303a4271854f0ae21a5430d80e702461bd43fe40e981da138c2a785710d262e6434a86590ade0fc407480bb035e175c16c8411037309840dc81c71aa620222ebc0e901760fc407380ed09c6153c2b886931732231c199854d93ce08744f744118c5626ba074c3f1059a03b4271854f0ae21a7c31a86950c3615bc091826f034603a42a08e43047a38d42148f0f1366385c3f340e989c6153c2b886950c3603a409143f195ae115c07382cd09c6153c2b886950c3615bc0918c2717e2032420c8411132a318c3be85ba81db21d43ce84e30a9e15c434a861b0a9a206c36c81230cb2039c2b782cd035e251c2eb892f1856034449d83f1066e32f424284bb03e614e41088cb3006603b405b8e970851175e0d783151259153643a883f035e251c2a6892d0bae2ee241fc0e70f3a138c2a785710d2a186c091894717e2340c49680c9196a24ba3fec7791c2e220a199c4530d160ccc4ac477d8aca1df2199c3af06650b6607082d90a822b723bec3d705ae30041a583431cf91c560648c0a8deb106406c467b88fe30fa315c21d1365175e0f983548a9b345431544398efa10e43fe40e781ce379a217c17b18150e261aa88f681d32fc40648e0e81cf039c074891b10de1c5416b834511ed0b5e0d9811f88ae12ec7608d5d094e039470c40e785ae21dc16b80e901ce15bc21782af0246388c2eb81a30192226c44b8c3d110e0d64213811f01fa1de208fcacd023e043c3008587071110be44b80e1836a038216bc2d701d225bc4a0895485af03a416d80e70a9a138c2b886950c3615bc56b82af02462fc40648cd51332261c1ac811f01fa1ec208fc457159a043408f810e81d303a416b80e70a9a138c2b886950c360dc4091431599563c4418a42d781d20b5c0da86f510f632ac18ac31518790b5e44b80e98ade109c074842f0366039c2a684e30ae21a6c339812305ae23c4408891f0f223ae44858359184224942928c4e85af175c0648c3d0f62205c41540e9885e15bc074842684f30b5c68f8809097614e433d40e98366113c074834306960ff441f40e985ae347c40480e904f110be073854d09c615c434a861b085e246c42987dd0db2048a217c91b035e138c42987dd128e26fc0bd8bbd085d250622b8efa8257004409543338b6236ca00dc013003506b629b833281c3038478b81ac921316c469f48ef894e350a33bc04b14850c6e1ed8676854b0a9418d424780fa091a45acda31dc10ace15e82b28c9b010c68641638116193208dc163023520fe68a8d78902f153c764401b801a006a0aec09b02b908ce0af823286670ccc1484007809e001a234cf1108d1202668a8e708f7f39a460a464192a63672073c0e7123613b430b8e1081cf02ec09180e70c82303a3b1c4ed0bc5190627687bf1c45039e0738de68b2b165470d8dbb1281165640b8763030a2122073c0e7112e13b470843719b821fda073c56f084e150c22782cd189a039c05d85950346138c2b785770d2a186c157812306e209bc3c880cf1021165627180bb0ade15dc349866101ce185c157812306e216544ca83d9059a16660d08d61008d16562ca80cf0fb90dc62eb88ed0f2220440bd8a7e81cf0b340738009175e3a42073c44f0a8637dc073433196ce2dbc1b18b7481cf02ec2a180e684d30b3440440e794ea039c29a853904d227a2073c02d008e03ac03f80b71211038678b8e72817738f40d785450ade32ec12e81c7116a02ec0738e4b177e03741988599084902ee71e82d701c222d42a2856f06e202ea0d0c0671b6102ee71e81af01c222d40e38cdf1916185c2b781a10176114422589db135627bc60389ce8177097465d82d70a8a28c42dd80bb0c82208e007806d0076329a320c56901da006405b8cc5011a37ac24e8e61071d02ee05d806d007612741cb41a1838e032427186410ae61a5432c87dd17c6208c4d540bb81da006405b80bb19a63052070ce3d116a06bc0e3825d19760b5c30b85451a3e03a462b88ef081214f40d085470ac6038427182d71452))) (q (ReplayFast.packedGroup 6 0x25044a1817112a7158429f80c18a6e14ec0604941839e390214dc1e30535247e13182cd17360bec54147fd8ace247a3dac19d0ff908161028df087c70f8c3da492d83fe3b0a2e0c5431b261702492c1a71dba34443c4491f85f6366a132c2e91b35072600b826503923a12485c03106a5212603782db08b2335442481528527025414948d79056011a44dc0e500d5212605b8e9a905702a403247f78fee209c44147d5803204c23c0c78111ad153e42b891d0a9e095461087e08f031f4c42486d9122914860dd8994895b230c5f888fc8767003429041d1895a07420d6c3b303591c2618d8c52838303740e0424788aa091a135c26b19391c1e18387d48ce7319c7184521802639da254c1330f01128e3ee8e5113550cb616a8d4883772fe408fc32d094606ec43d84a905b61c1c08f834b06860b6c0c981ff02a112a62b784290376128c22985b11bea21ea0ddc32d094619cc0dd887b04c6148408f834b0686054425481ff1d491a6e1318cf7058119ce06e889a894719cc43d84a3121615046fc46738376037443d812313320b342a588b70f6224b441580cf1815128e25181bb121615044ce887b0ade16ec3398449191919ce4c789551866262a251c99d1216106427185770d26198434d8673133221ec4c38955123e0d6462784a307b20b34227834b06861c243fe82bb0f7d0dc62248370923f247c4aa4371825e0dc248fc999131639b44c3490b81ba138c4c08123104e20aa45acdfb0581039e29b80e71df1226e4c081231ca21ec2361c34b06860d8203ac45305aa01d20ddca2d0d85066e13182c905d2335c0cd81ba8e133c2465f843e83a309940e846c3865a19c61748a4c88d70414235432d91ee1b0c44d887b00e60cb4338415188ae00741fe81508ce3153c27186710ae61a4c5cc8617131e262c4cc8c7b133919c61248964865b21ec3618073089a1c2416d81290ce212ec2cf8371069e0cb445a489b8d8601cc2a08bd4904f035c6848df30ae1206e23c8dec8f43092416985b30f411b0e27180dd0aee1a5430d86c28f430bbc18f479b980a3b2a361c123105623dc36c87b08c131634108460183161822112c18b1e660892261cc991a790e262dc8d34862b1a3c13b42f38a6e0b2e2b2841684ef0664632425d8b660bcc75d4035871200d212dc6c31105081605a8e8481bb037412e8eb7040906e61e08bb281bb0b2c06e825b1916130a06ec0dd037227b20dacbed1a1d037606e82cb04ee06d46ff8428836b06d418a430386b22b320bac0910cf60c0c0ba44c59e3a0cc2261c1b9113112160068070855336d4282407d80fa011a0b8c43f02e20aa2222c3bb104d09de4ca81b904ee266a184ca3f14ee064215fcb1d05571a3c25742a18c0216a20dcc25f0372322c039427989861e820dcc897036a06e41508bb884d3329c0198a2700e20e3c0418e02838f159421241bb898a0b020d7c185035d049e22281268373097c039413f82f604fa0d7c17b0fe5038e0458203057d03860c2859a81bb097c039881b055627dc12f807310360aac13c890b12d209a40da8e4b1976071c06e8c9701c20974165854509760c240d781e501c606ec34781470a8e0b0416e85970d5619640dc89b08613097c40d82ab0f3509e612f807310360aac4fb889b04d206d40e3825d0596097c039881b0556242c13c803b06120d144cd41af83fe06ba184c07319c60b0416e82c519e21acc31a89230fca346c42d42c580e627ca13cc25f00e6206c1558269036a0b1413c889e858b0b142428268858b09a40da81c710360b2c12f82ab04ba0b140f9879b097606ec29b85310066338c184842492173c54134489b84be206c03982ab12a109a612f881b055601cc4f641af835e097412f8269048a312a162cc69198a05bc16042bf857e05ac16248878ad21092438c2df13e120f641e835910a10e562c68397072a28d442cc0a9182120fe70e839490372ee40da825d199a225a409c08f1c2520266ec89b2900f01cc4cd47fd9e0208223f3c99112ad0f9e22383e68f3701cc44f462b89ce1f7a184ccc50612105a221c08b00fe0942168c7d50f350aa66d4843e84f711744c4425f84be0b44154862b005e011c016827a84bf0aa412f8bb9035e036212fc4430a8a344c5e281b5195e14d429c825f13d200b46f0834309751f8e280842f16f91eb600c83528efb115c22c834c8eb3020c4ae44c592860a52261c3bb0f59130626084c3098a2dc2260cb3f09822d2238ac5b70645081613b8896832b08140ca448992be12244b1896a8c5716e479245d7868a0f122e3c18b1e66201a2a6c40516e1147e27287da87cb111c1f24471845a1412221ccdf112d10be6c3897886c3325c73a8d2686532be457f8afb157a0ca41b040a59e220d145a74035987a3c441a284551d26329c01a86071dfe01c404180a507062f4a1bcc56717190dc61ec83710656110a093cc6d1b160de4093801c882338142888e3487e330f41a28eff037a181a0aac6c31af603240aa43cf88de38021c4c34515d10dc61ec8e811b090cce1a0851e861f05f443842d9894a1e1a130c78314fd03b63ac881281cf039406f8c968177356c7438e6680e7138c03988ed0f2215dc34f863501ce20440bd830f10de08f416680bb01d306cc72140e780e6138c2bb86950cb2039c48d886f01c224040da81b881cf) (q (ReplayFast.packedGroup 6 0x2cf41178a9300422cfc6d685cf0c7a0c9419d42b7845e2a4c0808a2f0bc10a761178a9300c20e1c14e8a550ba2025409d8605056e0f2a18bc3ab00c20f2215bc05d091a12640c3815f16890a761178a93070e177452a4291880210144a18ac48467018402a8bb5168a08bc549805d075e2bdc18b809b02be2bac09a842d030e17bc331410d80c216fa02ec05d15ed04261b18b3e80bb018402e8ac502223af4549405d80ba04245a180610b7e2cf44a18401167e311c5238a54821304245a3805d00a601840f78f1d188e07d45968a9314aa2ce4024809502760a7402d8b3b0b963c9c0a78b3f168a27bc5a4804302be35ba084c05d12861004634816900a601842708d810b7e3c9c0848b3f167a27bc5a1836518a2191c71d863b06ba13042744109813a250c20080610b7e3c9c59f8b3d168a27bc1b28697091e2eb202ec061045e0172060c06100bb1e7c61c8b45152601842df8b3d004e2bac09a8a0b005e311c02380dd165a29540a6800f012a01745a080c1168e07d459c829d00b62cec2e5816f0212042c1478b3f13de06b4021868d04362d22060cc39167a282c119810b021a023406082908467009c2008b3f13de0c941b28c5108720cf2117c0611d79057606e80ee826f081c101406180c22cfc0508a55026e2cf40548b43014e2ce4347804301522d0c1cd815d167613b4049822f1b1a38b42468401077e2eac34b415d95ee029c59c804901522d0c0ae85cb0a3a13345a3422f804a02a45a183250736010c276842b04662bac21d8b41045e193c31e833a8467009457b80a7167219f410c8ae3167504de0538b3901522d0c59f85151692147415b8b4680c301840548b43168a123c57b4061968a2cfc0508a5515ee012402180a916860e742768093046602a45a1839d014e2ce410c821516762cdc2d086530b9a024c15d813700c1168627680a90b422d0a119c2330d311a3e28a8b488b43024c1df4137826e2baa276c0a91686024c59f80a70142010c1cd836306ce2ce452a8af7167a2d1c02484cd0b96173415b8b490436175411987b6856f029c59c804301522d0c1cd8af70142295402484cd0b96057459d82b715c62d1215bcaf702be0ada266c05f03de2cb215bc031014229540248af7014e2ce40548b430736010c04980830102282c0f78b2d0046017c2e5868302ba085459d8b371886141415b85a109da1334347884e945f17342ee4a2d85762cda3dbc15902b62d145758f2715891d763db817f0eb9280e501858e93e30b7422d864492eb14fc2d78d3692e315045d149538a022df2459c0dd1185221e0d981ba8c8b3604322481f91de35b465147a38aba221a1a0c4390f46207c06788b285a30b340d98341097a0d240d0804682cf059c168434189e20b347a18a2908510bb62788428857b0bb44b88cd505b6332405b80530a82254c0de83411c8a0af4699495399aa0b6c66480b700a625d46e68c9712a525d616d8129199125c617682db1992014c66a80b70a6237140d9895389760d042a6c1ff00390e2e1dd838a80c716140314145819e1b640be81448a1b2dec2a68ad4879b118428683cc8c6f0374091405d864e33a431b805c928314dc29c80c691c30ff474d484f87ea0d4a425c0dd11c1200e2158480823710b408d420182fa117c10047fd85aa15042d98ba28f5b03bc53f447185de0b242d38471063d1c1e06a86230cff186c32c82710a4e39522b9c2b9121228e4048407d801201f22a5c5731852152c4ba41bd837a06ac00e43a7898e0e9c33f463f842e357a0b8c17102ad177e2c68dde82cf212c383817d127d00162ef863f080a0e9400281668f2b1e543e245c180161eb217cc4f312da2c52155cddb1531099e10b89f08033006451687fc8393311c0b8cd9f10390066516842708460aac40184ef0b0a05c400c8d930409006640185870b0a13bc2b081c912a60ffc0fc85c10032099c7738df1128625c471d8c471892020c6d242ab945a109c4a9856108460aac517842308ae311c21382f902ae053403f82b112810aae2138561145a0aac427802d14ea300a155cc47084e158444b82ab0b0a16342c081f503de0842155c4270846254c2b081c90a7e0ffc13182ab1cb528be06f82631d0928b644b84270ac2078c2c0858703b6075c7214509875e142208fc11f144f0d1425e49f5987a047a4f8cf331abd030629980c0833f16140cf49978a42265a4f7cb3f074a2d12309c2170c2527a66c08b9e89131e2c27b8784890f1204280842f09122dea17cc0470b7e0be21f0c1ff03a10cd61f08335082e0ec424349af8b76318a154c2a909b904e609c8ae70272291453d48219d4200740de8ca2888b111441040ff81fe2b6a1f5c5371b862e4a1e6c3cd07d526766ad81a1107d195e2b686568997154426549998a7e16bc5d243e384ce0f8a4c8c5610b6a1602333c6671aa9263e2da8ae4930f0d64591496b89da3ab24b2c4610921258e0ee87fc81cf353c07347a58962039a28fc51f0f49257e2b084eb1afd17c625a84b7007a17c24aec4f713dd0e4e7438392840b15ac102423f859a08fa0a2cbe10289256642d80d713610dbe6798c348643356c733833706de0c8241fc83f07890a3e207828e83372e1c2b6819a8caf099c32b42a584c60ba416482a492af29d418d459f88ae03942cf8ef89283394c6b14171839e) (ReplayFast.packedGroup 6 0x255c13442b781ba237c3ef80cf10a906be0d787550ede05fc3ba41af835e0c3c3f542b185620e6435042b1963e0e8459241c18eba1e4a01ec03d0381052e16d814a855f037446242a18776124214ec0dd055d0a4615380dd08360062132c56708f20f7c6368e2b04c60bec2d68d8f0b06161c4548c7e847308544b7423587aa119c33384068467114c6fa423191ca2fc207dcf1101f5077600b83b2824f112c093410d819e36e2079c8f112de03cc086823112ee077443b8617068a0cdc6c0854b0d2a196430d895b1c522092118c0f303ba0af443b41dd90ee06cc0dd8976821b25bc478810d094a03cc2178501046212f40ee81e303ee000459a863f1e66311c53241dd92de12940fb84e10a622d640ee8a2104ca0b74119854b173a1a7c6e9892a846725ec494811913e508c625280f3036612cc280842f03d62df46c08878821b25bc25d81ef096903ce153895f09e2263c21781bf046612f4079841b1ad6289c1b8848681e703cc57284f1046612dc25e82630b0e3a44136810d17960af407780f315ca13c411984bd054e098c2c38e9112be10bc28084b7021a2f2c15e826d046904360188c9681e72b942788233097a0a9c131858712be10bc2808e63131e09b406c8231021a08e4079823484730364280842f04da02dc11ac3411555043621781bf083635ac0868486846706cc43b422f9b0215da113c1a30192371c4fa422183660b440dd421f8546321210ac2491c4a06cc76f40718cb219ac03842138b5e156c48f41c78aba13ac6a341bf979e254a0cbcc6b1df906361248670831323bc41041878afe2a9207dc45507e1009e2d8846f004e3c840c680fb0a8636141588ba081f703ec5c2846f0b6238ac03940fb81f6061c06e81970ed22e140c3802708de16c4790818d1dca062406e8d0505620abc5008ba0832f061c1ef8424831b061c5c28d05100d03ee0c480fa830f009c0c386d1088e0f3c27f8eb307820ae423785b107ca3c841588ce4830f16c4223847a804f11bc0138eb3031a0aa207ac4e510a1009e68281871d6606346308eb3031a1b4473f81891d6611bc22380270a6610f46418ce101e9061e7598b8508de16c422384dd06f22e342d580dd0a6610f4772816b055e061c0cb81090589065e11a8858830f061c23784dd09e5061e23784dd06f22e342998447087a3acc0c68189030e03d20c6c46f088e0eac1d78bc683133c74759418799262ba20b4c0ed0ff50566656819682ab32ac0dd414f87b210fc5748e5d1c1905262ad81c6826f12f425a84a71ad904d617582f700e504ae1a0878506b21d7a03dc07b1551046e13184c2823315445ca410d802e1a12084c4c1135904062a086ae81830b3410881bf00da1532058cee30541027606880cf11450216623817080f30af44434077806602dc0a380ea80e30f4c0aa4061894618da02ec2df1729015e1fe80dd05da378a013c46f171a08e46c44007810a05b44a0801c800b020411684d680032bdc002822f1526311c52a85dd0b9a2cfc00380011682015c1d1815f009e010c2ea80950231001e0038b3f00ae08bc14884050181001e0138ac5045e2a4c00380b115d605a40384007804e2b1404e8b3903ce2cb403c807718922cf402b815f00022d041178a9300ba01840808b37043e08840c68b3b1692001c0a787050c0a014c028848d1476061a080c027158a027459c8c49167a08bc549805502022d2459f8c4714aa07d45a385dd18e60d7a080c0011682015c1d1822f15260d743828169091a2bac09a811a813b018410c821504362cec59b8b4900aa053a013c079042600045a08c49167a0c9c1178a93004e015c0af804f00ba02bc5e882b714aa040404e8b38820306240f38b2d031a04dc59b409d80022d040308219042a086c59d8b37169208cc1d7848d079501c60298061042602441d78b49044e08845168b3a80af015c002c0050231015e5a280611ad100161178a9302760cf2000c00114aa2bdc1178a9302760cf41d5829d062d000659f8af702020e1c5a1822f1526043459e800115d6012c0ac8071013a0424002805700c2084c04881731676087c10c8b39040e1214101409d845e0004080838d1ac901c61b1839b064a010c04e80270ba618e419d40018212001408083871686043459e836307362bdc04e838d00ae01740308a0b02da024410980710292163c24d84830802104c562815b000101c6002806100ae04240b68091042610ec08083871686043459e836307362bdc04e805d1daa35cc562800b02b60004038840102560bf4245410982020e1c5a1810d167a0d8c1cd8af7013a08bc549805d168a04240af848f030e0efc09a865515d6190c1488696800b04041c38b43021a2cf41b1839b15ee02741178a9300ba0ec41bb8b450212057c2478187077e04cc09a865115d600146fd8ac482032bdc02e83171686027408083b10739040618b8b4315ee043459e822f15260f241bf840108262cfc562839b06c631445dd810086ff0f241178c6f00560dfc24b8cb7087631f21bfc02b18de0f241178483196e11341bf43c995ee0c5c5a1809d00ba0e765a2815f091e04240c3813318dd042659f85ff021201740868b3d0c06190c5a28af7045e1a5c1488005018303045624109821a042459e4119988e295206dc0b1026a036c08c433d821a2d0c59e81091686))))) (q (q (q (ReplayFast.packedGroup 6 0x107429f85b90aae1cd419686da814302842fc8bdf0cb6048c06b8dae8143012c0248c87024501b605180a10e9e037402580d101ca02ac360841b0d8a1e9c1ea845d186a19b4325840700d902ae07280e7009e012c074843308b62e3c650804901d6108c39c8ed319fe02ac36d40eb88b6106c2af86870e6503a62db853f009619b4337864b0bfa04341c0874b01d603a420d86d71a6e1c92075c04f07aa11740ac8407054a1c2a074c72b144a1b6a073c04f0dfa106c380838b0df10396091804f009631e4336865b193e16dc29f822901ae1ad469b86be81a316dc29f80490e061b1c1528711028a1c9c69b86dc814702843a1873b01ca1cdc02582a501a21c4c2ad868708b6028a072c25f0836039409140d18e8a0a9406e87130246034439b841b01cb26a436480df81aa327a068c04b08ce028e2ac86c881431d3c0508da708961afa050c0dd054a16dc29f804b009202846d3832d0896028c36a817d01a204f42fc8bdf0cb60fb429382710df502ae0a2870e8147012c02481230e26368436f40a1859216dc0508eab1351028606e82a5059216dc29f8eab00921bf43868145065a1b5a036c3810e95014e2a18428801f003c22b82cd07ae167c00e405180de20fc6ad401d808e02840a9400f88360074029800f01ca037c2048051000e1e1c02980e501be10242b48c69025204842ce841907fa0cd200ec01d001e051c072800718d2014c02882cd0a0201b405580a30eb603a44b68b7d15a6298c5ab8b1516ce2dd401f815b04360e7a051c419003a003c0a3845700a20b341e280a31a3a28a415d831881570b5c27940a3815620fa036c3fd001d0076003829d001e051c0f58dca801f00741668457001e01a602380a102ad007666a812500da10640298457059a0f5c2a180a300d20d4400e81bd03fe0cec1898208814701b4124812500a60b343c4821080db106c20c89af00a3106c008c007059a004403985b3145214840d98007002201cc1668db680230c5c00840398366000a008c7a10021004e32087d50585004620c8007053a22ec0098007053a106445d8011007203744ab8053083222ec2ce806d016e0142036c54307ae387c06e80eb192e0adc53f403988320f5c005800f002611541a3806d072e00e4123883e8023106445d8007053a317400880a308320a2400940a38022106445d8007053a0f5c6b080128023106445d8007053a03741668011014616744ab801280a332d44f64011802a01440088a3d0dc5028e2a183d71c3e317420c88bb000e0a7406e80a301ce255c17c84550832159401a8c97068a02d46538d3100ce183c23e83cb17a5039e45d829d0025028e16c89ec80270f143f38b108023004c008835e806f09cc0914007800e07ac05180e7006e106c27940a380c6001c07383d70a8615b41318037062a3be420d81d7052e0bec1bc837680c700dc00380e704c615b41eb85431a4e09dc18a806301ba2f744ab8ae9005e311c0f78dfd03ae02040418dfb0a0a28f4084882880c707ac0034037800e06c40e782630a8615b420d82cd006e115451480630022041432b829f0622028c0ae8419020e0d746e841078a8615b41318105053e115432b83110832001c1eb80b700220b345148cdd0332106c2dd8455000e049c1808ca700ce05d2051c2630a8615b401b82cd1452018c0e78105053e115432b8311083610641b882cd032616ea031c03708aa098c62b841919f500de0738994800f32e419c80070836359c290899a800f0fe41668d01057e098c19c856d07ae150c0038209042200dc6c181cf06e1001e1668d010a86018c2c782bf040e074401b80a306fe098c19c8419083615b41eb85431a4e33746c18105020e0df4179800704561362179c2630d4e349a083c56d09a6105c6a885ba80c70f5c19c82cd1a020dfc15f82630832106c2a184411a4e33742c780630b7608fc78f82f30b5a04140838d2f048e13f2031c063039e1362031c4d306e216ec60f84fd047e31b4031813086ff0afc166833901ce106c680837f04120e1c4cb435186a23be21c3c2631a4e133c2b683d70a86359c6b08d8303e6195a1bfc2cd1a020afc1318d27099e0f5c073841b06720dc462b8d61132d0dc62b6810507c60aec14f436185f6169a15fc2bf06720b341eb8598857f039c131856d0a86349c15f82631a4e0ce4073856d059a0f5c2a18ef906e2003c1bf4339805a0b341b8415d9a4e0ce40ae428988aa208a073c263059a349c2538387036634041c6810506c21b0c25e80e7006607cc00140e784c6349c0d982cd1a020e3408286c301ce0e1c60e82890ada2ba408d438d84c60f5c08081b3071a27d465a841b13350e361318419059a06cc1c3841b0ada0fec6208c8f097a0784151829f05f616ea1c3c41b059a0f5c0d98d01070e002c1a58419026e0e3464783ff0066372c00189630b750e3620d858508aa08844cd4387859a06cc1b8437f895e09dc00687b486f325b4262437792da13cc3f14319863216ea1b8cc471b62011a1afc01d18be03aa1aec47d0b750d061518cb082bb0ff40ae414f8c561e9a093c47901ba3974093814e867b220c7288778867724b406c432785e20a8c782431793da266c15e889e861f1e0c17eca010b1d0bde0408c3a85db3cc455d89a885d70eec5ec409d8eae027440580d50ff10b161ef8b9684d3) (q (ReplayFast.packedGroup 6 0x21dc07584bf11e2037409180ab085e017411c892680bb2fcc02e81a3047a0d544aa421b92f203ae43b80ab12de16bc1688954815725dc10d896f10ee18dc055896f12aa04c40758072844f2f9c11385e4843721dc4b7897701ba086c4788955057a20940f6895b000e109a10dc0dd0246138c5f385e512aa068c06482bd187a20940f6895a8413311c75e8c708137087404d42078b7208ca0d5c6d91a9a0baa052c1bd045e1a7433a81ab014a054c0ff89a9125e20cc0bf8e0b12b507fe06e81ab03fe048c728876683ff03740f6ce2f024507561668b9b150506ae06e81ab00f20182052c0a50379074614e8a16814b02940dc41cb81ba21820dcc0dd0355019e15c85b111ce242401385730782019c63a81b8837b054c03941b5924627144ac83d0832b06540a9899a832b156c70a899482a706542d9822102a506ae19e812282bb0b8c0aa845513ea0d141344153832a21ec3fe815d0b660bbc2d386870a820b240a98be509bd057606e81530ace138c2a385710d2a1964298819502b222440ae81a30192055412d415d89c6159c0ca80dd02b221ec0d187fd187a05720cac89705de06542d98249048506662d483b50b4d06560a9856f0b6606640d582d3037a15940da8153033206ac16985b305de06f429a8a230a42065418f41bd8b66058c0e541b594521ac421041ab81ba218c0d5886b0eee205c3fa41ab83560bc452641ab9b2e08b41788567033216cc5414199912e06f415c825d0ac606d40a985b305a60744694847509b21d240cc80910646075429081ab1e7507463a482d3037a0ae42b185b303320c7c2d182f50a1e26520cccebf049a06620dec89701ba16cc0de82d3118e28a40ba41bd864e06d62d98cc703e6352a0d5c2b904ba158c1e183c1033311d454041938ade13ca0bac52103462374711891a82db138c29081a317ce246a0aec7f7024505660918e2310dd054e0a9856f004e10a20a9c0270ade054c23c842682a711240f64125854e107c00c409b9c0a36ac1d482df04aa18d431085c906160c3413782810136057c092414797b2353436c4145823e1e940aa4107820e0b920a1c13d07d5050642e8827136504f60d583e0826311446b841078c52041a009c5b30aca0b246f684df05de206c06c816308fe04c47278012824304846bb403b80760e9a094c03b1cbd049e01d8bb6824b00ec6ac40f9807603e2090c03b0b79041e01d85d8820b00ec60d40eb84fa03ca074c45f08ce241a073c0fd11990396072817d02f624da072c79702fe1f2a06fc16b02da3822068c17b107102fe70a87cc8177211c71789a6815716c411040a5979a0b342d8856705f638ac34d8d3b08e60732051c98311ea1eac55d897e814306ec6e680a502a901de06a867e80e3103c67c406d850a3b8c60e86a3017e1052028c1851351004e098800b0025013e5d8849b00ee3612025c071064219e464a404986ae0d6c4b0403b809200ec2bb84e3007501263a386f30c6e1a542fb804b0092013c3708c870286032439880fb0e51013e15e8728807701b401d804f0dd500ee027803b01ba1b9a01dc0bb009e1d3c024826d00761bc40bf86b9019e051437482a7009601245258ae100ee29fa01dc04f0e9e00ec20f841d01461bb2027c74f007602ac2d78051009e0b3451486d4809f02ac3a780510b5e028402782cd14521c9a027c06d01a21d3c028841b00960124027871d0e3211741ea8d2d02fa1af2027c0ab01a21d3c028841b0096013c02480df0e6e0f5407340df8096013c640817f0bea17ec5f48633129a10ca028c0dd024603443a780ab0b5e156c06e80a10a7e00ec036804b009e012406f80ef00a21cbc4d487170d8232040bf8145019e17d45398a850e1a2fa41598bf706c10146710873b00a21c6a06fc0a100761b7436b80df0d6902ae050803b00da012c027804901561cfc372872101d21ccc1e980e481d31d3c055803b0dca01b439080a10e7e012c027804908361ce41ea80e5886a05ec36540ab815602843a7804b009e02ec068873b01d226a407285f517d210dc20d873681cb02ac06880bb00da1c74025804901ca0502074c73b00da1c74025804f00920f4c073c43501cb05ec36440d18e8e1d3c2da82cd1e861ca205dc03b0dc102ae01d86e100da02843a7804b009e0124055873f0e4205fc21a83d307aa1ccc20d873881570374050804b009e02ac64085f517d2328439e40ab814201b4025804f0dee1c6c650866f0bfa043435e40a18e5201b438f844b0e9e00ec1668ce50dc21d040bf8c810bfa1a04705872280771d3c676803a80a31c1c363404d81aa26a201dc0d901560284394803b12ea034422c807f011a0e0c195805080771ca466587290a7e34dc0508049009a00ec15d857d14ad00ee4968125014202ac394897501a2116401d80811db22efc76e80508077049405080ab0e520b6c22c80e51ab602ec01d815681cb25d4068838510563042068c04f009201346858a590cee07f415d86a914ce29ac5d48a690b261d4a055c0a105b611343bd40a180de1ca2036c06d01421d3a051c04b00921b3435c86ef036a321a050c25f083e012c02480a10dfa1b0406886d7054a368438640a184be14fc05080a317aa1b3a051c25f0142028c06886b48147097c05080a30cbe188470b80ab01a30b5466140ab854a1b4a051c0d5193e) (ReplayFast.packedGroup 6 0x1f7208dc1530f0622c45ff86950c3634642564115820615bc214800f084d040e2dc80e502ae05b2073c5b902ad039612f88dc81a315842c040bb8b6e0b544b840a389ca017204fc9cf1122027c15e898a813f1f4404f80a313a2028c04f80e5017603744c6844f12ae0d14059cc47194d027e42380b3019e03942468c5b013e05ec2ba869d0bd2045204fc09f127502ce06e80a311aa02ec05980c911a2037443080fb110d02ce06e8847013e22ac0bd80e5091a028c46a8c5b0aea1a742f481130d2a17dc09f80b3022e027c06e88ab01ca123462d85750d3e18d41868165186e086416e811d0be618a406889d705ce316407340d1813e037445580e5091a316c2ba869f0c6a0c3416e8cef114a350443040bb908e028c06e80e5091a027c25480bb11562354460817b18b60294606857513ae1a5434e8cef0bee17a409f811302c202cc081811c8177028c05d89d48147039420e80a301a2107c09e817b105a046c0728abb101a263c421413d81ca107405180d1083e046c04f892f157623a44c7893881a3027c06889308147046c072841f0146107409e80f3133d04f606e80e5083e03bc08d80a314fe15fc2da81150bce38dc051861b17e219646a288fa82370374072811b131e234208dc0dd0236233404f88ab0ffe05ec07288a501fa107c46084a91c72343a08dc41d01cb027c06e8847027a046c0cb8937024627240e5855b0b5e03943e586d90c3618bc445830d059a185c16e81631505072e0cb811b01ba048c423809f126e275c2e187ca832f037409188470236259c0d587d08237046c489413d813e046c03989d48237211c04f893b1396072c08d89d7139e074409e82dd13aa098c69e8dfb0ac2065a09ec00519fa05fc131830d0d2218b45cc89d513a6308c09e84eb094a17c44db41d182fe224c0e882dd0d22257c44741d18ac2098c0e882a70b0e22d414c4197854e0a6208dc1cb13aa00142b382fb04c616bc5f58e0903a208fc454811b0426134c0cb41d195ca22320e5c09f139624ec4b3822f0d3a19d41dd849502fe211a04fc09f1121055e0028f40813f027c0ab85b905d2087a0abc157139505ce2dc821e82af027c13182e91c6237ec1a0815713aa054c4eb83cd136d055e152809e817f01dc33c40a3819e0354416409f813e275405180dd017e1ffc0f688c0817f02ec051c0bf0146138c0ab80fb019218dc2f2891282af14840d180dd11722f9c47a40bf817e017427381cb10d21fc43cd887e817f028c06e84e310d2089c43040a39222138c06e88d11086179406787cc813f001404f841f083a02fc2db80a308a234aa05fc0dd11a222e40988860813f027c2af81d1013e106c2af80dd017e055c70a88d082af055c02e82eb035619e403b88fa817f027c2af80be82af3854421409f82ae027c0b941d19c2a27220b9c9d714e2156c05f89d70ab605cc70a891082e7275c2ad805d01fa0e041568e15060627320abc05d01ba233448289b5107206ac3e1409f81ba048c0ab84610b22120421185b7013e05cc067880d01fa0b24156831d15a105ce230805d07020a843e7409f813e1eac22a8da6813f11842a9805d02e6203407e8bf10c3219842058359013d05ce230855302fa3cc46048cd10cf20b742fb861b1b7209c408b82531a7a21a20abc5b701ba048c420890f0f96095436c86190c3a2fbc16e82c91b9102ae2b6811a813f0e044224053813e060c24a40058a8214fc02984f303ee078c0f784bf0009014e05585890a82162c2c1853f0a8615142148c47084a1a2c26a896d143e286c50b81eb00a63c745018157091103ce079811482d702a46b44005800a311c5048a0d0002171c4fc40f380ee179a055c0ab01e600142a0858b0a7e07ac6238211113102ae02e84e7015605ac22d8543014a13d41b985890b16150c2a280850f1502ae079805d0b12162c2c185430a8a021405581f709ce280a0b5c16b045905be4d48761024505ae2a180f3000a16242c585830a8a12840548ebd03d6077c623820904221db44ff89fb13fa18040c8414f81523cd2079c0f3142a01740a783671425053e0028a0d0a8214fc0a78a1681e7001450685410a7e03cc0a7c1ef09e628240f184bf0002171c62389f881e703cc6248a1081e7285c02e8365142502ae2a1854501dd014e02e85890a82150c50e836314320d342e0801b00620e4a002cc19000a093c29f81f11d7a02ac0298c471d4502ae2c485410b16160c2a1854501de0c3a002c1f5015603cc53c8443000a029c12840058a5a14ac04780048157087407985890a82162c2c1853f0a861514055852f03d205ac0b7817303ea0a7402981d1140e2814250814f1dd60444665821a83d3091462285a5060902ae055821d0d4502ae122824b01e6160c1148f210cf61bfc05581e9142d08a610e8229141e01cc115422d8a7e014a115c5410a7e21c44a4422980e614fc491421d81e614b429581cf03ea136a079c0f30a7e1504279421b81de0bf2079c5410a7e25b40f88a168157162c6808a7880bb02ac02e404b88be012a075cbf30a22305a02ec05d12e502ae055896f094a22f443b405d90ee017411c80aa80bb18dc075805d10ee03cc30d80ab12aa25bc47888251b7e3b2c1a2895a81e71aac075821b11e2087449340eb81d603ca02ec0eb00ba03ce13e80dd01e6048a02ec21b0aa2))) (q (ReplayFast.packedGroup 6 0x27da008c027006e04c44f6400f8066009c029803701ce278c42d800f04fa037401c400f804e03740918011013e014c00389f7124638c417481170fca003c42d804b02e6278a025c0cf0401003e01389230fca38c408b8011013e014c00389f7031e278c027800f1362012c4cd404f804e004404f8307000e27dc3a689c504520dbc675818302f213e427d81068093009c15e80c901f62562008c02704be0c5c42d802700a60b4c0f689e3002200e6013892302461f94009c1ab00b900460c68052800f009c06e81230066001c4a8804f002226c401c801303a206d201cc027000e254417785b3002205240cc80350c2e11c2008c027000e254416485b314520652003c02701ba048c00882fb04c6014c69e81170066216c02789e302fe001c4d889591e7217e45ef865b1b5d001e0298011000e013c2134011804e004402489e28023009c44f802701ba048c019885b002227b44ac892313623b2c30f85fb1bca016466c823d0071004601380dd0246248c019885b009e278c0298011138a3cc43f24053804e227a027c027009316c44cd802702ae227a01bc027133500d601389ec80670c5c013c0e500c6018406e822f0d2a186c01983451aba009c0d181b70456032401b402780c2018c019876308aa009c117869f0c6a1a7433a85e90d2a186c13e8055014a012406e856f187a057421380c9035e048c43a8779112a1004132827109262364186811300a6228412c846308ca0864082403380aa21ea013c22f0d2a186c02a804901ba009c2908865034609cc3b880cf0fd9009e030844f045e1a5430d806300aa012406e8f110ec60d1420c803501920fdc01b81a302aa047c0ae8531004e013c2368501114228a40338c9700663a541e18499026a361416382b5025a07840f9823b0781019e1f389f104d5018e02a8896809f018457480dd009d015602a87b30a41015602a81eb00c20124072806300aa3b340d880670786011a033c0a100aa06cc03080e51b020124031805d00ce0cc45b783fd107a311c03d406780c2039402a80dd0092255c22a8f0d0f1202846c0806303663b342b581cf1c9a019c16e807913d213d426c40a1814201540d9819281430184072805503620374024895708aa02cc7868e7500c606cc76681a7015608ac49281d90ad637c4726806712860b7405040b380c2012407280631d9a115424f81608157076407280490ade09d410284f280ab018422a805502c1028611786931b02018403c864508b6361404f80f7137d01e602480a51861015602a8587040e01841a3804680ab161c103806108aa3af418d8ae90165012603c810d05b601bc0248d1d03ce083a024c10d009201e403080ab067e0d1c02a83f50279015602a815080930184072856d015615ac2b380a1045e1a7c31a8d8104fa0174052856f09e614040a28b7d17120a2c143828d07fa2d345c08adf1572088c057816502b201241ac89330f8e0904082415981ca15ac2b68567014236044e189eb080a0dca0a2c95d13cd02ae03080ab001e1bd2055c0ab1d99050616d806f133902ae03c80ab021b028444b40c187b2027a055c2db02b2356a050c07900c203946c080dd01420d140d181a9036e08ac0648d39024501e64ca807910f502960728073854606340cd406183720184086818d0c6e06e403081b300e61a5430d807903fe0514138852301821a4c5cc84e301ba03bc0868617014a15bc28088090282165c5558ab905ba07840558424828b06e4030807901ba30ba060c1b900c20884052856f00f216ec06e8c2f0372018403c81ff014a185c0d982211e1606ec40485010b0e138c06e80ef021a15bc5558ab903e610940ac856d08d60ccc06040a1814206ec17186bb028908b6574809e845711547578606840f0684290418f840e063a114c9f7132627120c7c0e71329049e0c78126844f0af44c0414399fa098c0a18cda8427116c20b4073845e01ca048c213012221ea10ec941192d0116623804519520e5a048c21d0122009c6238374843b08742788227077a2f3a113c21d09e22f3c20f822708a200c40f58ea6844f02442da84a0843b084c20f841d0b6a087210fcc47059e05c210ec0dd0eee22144d58863157638ac43540918ab612646c484dd075e36d403e80a90121084e10981eb03de2f3a10dc2db1d39084e10d821281230bfc04840f581ea017210dc1f103ea2f3a109c21b0c12084a10dc21308a6114463742138b6a058201ec41f0f050016002803c842300146924209800a0a3a0f6c005071107a60028d3283a3001433941cb800a0c4a0dec0051ba906760028ba4832f001473740b9800a02e20bac00519e905b600283b682c7001469b4161800a32320acc0050939054e0028d82827b00140ce411d800a163a08dc0050a79045658c810b07ba0ffa086c1b300e5039603980dd01ca068c0d9815880e703940dd8073021a05545138f110f49043607281bb00e60af40dc407381ca043406e805d000a06f40dd82e31242138c2b8845500e63ba434e867509c6048c113891710220bac3c8410d81ba043409189011066205c3de410d89c603740918827102230b42f240e580e6039444b4103800a2f52072c25f02ea04540a9810301ca097c02e854f17fe043434a861b0f010436619809f17fe1a542fb8549023611541ec862708b610fc08b8853021a) (q (ReplayFast.packedGroup 6 0x108c1fe8b6516ea013c5b5403f800e037405e80cd154a011420e80ef007e2f242c28587010900fe00380dd017a0334552802d0eb62d546238a611d7a024c022881d015a1074567803f03c607bc02b800116662d945b5818b0b8e085c011832500ce03e409040bd8022001c06e8b11016a2a9405e80450abe10740268c4702fa06145308169046e16040f181ef03ea04fc00040bd800e02f406e80b5154a250c6238423102a05344c78782817b001c008894301ba02d4588841f00fa311c40a8291029a13c44af816701462dd205ac0b5103a011458c807f1d79009e0038049004e2c82015c0bd1202037409180cf00560bb43de40cf817a00ac0678007012203744658903002224bc5eb87c0819f037409180cf000e16d43b981570f51033e0038011017a00ac497817b0b86033c08f857f01ba03bc0a188ff0092028c557414391fa185c433411f81ba1eb205ec011000e0a9c08f80dd01de263c49787b9017a230a08fc02b0802108a05ec17b019e29fa015c011000e24bc015811f13421cb447c84f10ac2263c153895f179e26a44e189a502fe1a4416e82631b3621f44be8299017a062208fc007002200ac49780dd023e23f445982a7083a26a40bf80ef100229fa08fc011000e00ac20e8051023e050c15389008287004400384f1083a014406e80ef162a29fc05180cf013a257c157411f800e13c43c682a712be2c5405187ba80571ef44d58011000e24bc08f80dd117e170c36c89a50c36156c015411f8022001c497811f05be10744d480e18096038208fc0730022001c4d4855f125e05ec06e84f1136616bc025859b19360b7433c861b0db2217c0d98dbd178614e40ea4073883a001a015c5af0122188c4d44013854e001a008c007055a001c0a385b70022047c5e484f1029200ac0a180130fb6276403988508287001c2db8011023e2f24278804b13b5004e003801309ee00ac2db8011023e2f2427880dd0f0603bc5528aab0e0a3a22039c143017e2f62009c0070b6e004408f8bc909e201cc663802b02861f844ee8857002624720a3c11f002226a40258007023e00444d485b7179213c4039802b02861ee447e8147105d05561848a41009e234c77a415198aa001a053c4f1000d00ae00382d50b6e0c8c124800702a216dc16a8323023e00ac0538ebd18e207d45e4401b803607720a8c5c5000d05261c08006828b012c4b241438286047c00884228287001c06e85da827f2ccc30a8b54827b117c01a4135815220fa098c04b092104be003855f042501360268122825b119c22f883a81930324003411f800e047c1fc8da6823f0b24003811f03ea15fc38a411f800e0ab408f819f1b4d047e0038d210a660ab45e783811a2e047c12f841f008a093c3ad881503ce3af46b084bd045a0f14401812d01f6033409180cf01ea21345bc848f162904b640183c504f204145b9411f800e16dc768411996d22ddc0318b7081e70354079410d838e001a082c1050f921f62082c4670209014649780510381041e0038ced02c60f12082c45f0f89040e2778006817731bc0f585de80f7200c5b940539386119c4f040458836001a019cab1156e10b453e40118066014c0088033883e0ab406e807b0b72011470a84f10a6203ec0778ce70bd602ec05b803281f703ec5544045855a01142298ad9039628ca022c41f055a037403d85b9060e03bc07d8aa9008a2a84081818709322a9c6678a7f15460e940af8043182607d40f181911532184c000410380c62a8a022c41f069a114462480450b7d03ee07d8aa1154601846248aa481f7013c551407b8206037407b876d0206037407b807b042a1e0a07bc41f000d039e3be8f2881cb2ad454e85151571033656781111621032637f83f5094a15741a1834b0b3a046a01bc03702d902ce29b84da8157270c4f589d911b61f6c4a2846104aa03f43bf40a59c7e204c1e540a1884a16d404fc4250f46160203cc3ad1ae901761b5805c80eb0db402e406786ae0172031c36300b901861b3805c80b30ee402e405586d20172027c36500b9012e1dd805c80930d6402e4039887e027a01bc12f013d00d61ef809e8067063c03a402988aa3a52013c57f161d003e23c809e800f00dc0298029001e001c013804b08320b346ee4027805200d402980dd024601740198067001e018c0038039004e05ec2e180590286029403c8501130d00de0038039013e00a401b8419009601740248235014901260298617006900de0298029001e001c16685bb145200da014c0530092027c0078007005200dc2dd844b02c100a601980370092027c22380ab00aa098c01a802905ba3504454812d03fa0f0419987bf06921462014c067015609f4030800f00c6001c01c804f01662f7c32d866501ba048c05080cd07de09c41398257066e149429181a3005212f446784e1014a01e426584c90232085c1928120815702ac030404980a6018402480ab80b2003c031800700720b7c01a80330166019c5ef8ecb0c6d01260308037006a00cc31b83d3009202ac5fd80b3800e00e43568cf10c2e0292055c04900ce0b34131800f00c60b74160811711c617e409f8027804e1f92052c02713e50286013895880f7009c3b44079804e25a2033c02710b5018e013895080c3009c4d84059804e248a02ac0270ea1013e013874c8097009c4e24039804e) (ReplayFast.packedGroup 6 0x19401080dd008a00943c780910f8e05143e94025808a009c2c88021004a3c74624822d100600d4589846701d2057416f80a5161500d602280251e3a009c2c88021189208b44018c47006a28dc5378ad102763cac0964035808a009c2c88021004a312478e822d1006019408880fb154e078c0a7821300a602940ff4025803a00940208b6f00aa00d2020c06100c62b4c58a8b6702220ff407d4025803a019462380270b22078c0fa81ef00020264012803500b201045818b0d14962bbc2df82250a162c5a02ccc47159628dc5638ac30b7e08942858ad4808300741cd8c47022201045a88a5d15422cbc1128ebd0a160462020c15b07fa16fc54c8a8d0426142c0d38b61025100d65668b63161e0ff40888aa2804b01040318acd161e297c5a9815b004a085c02c8682804f00d401080bf004e01a4022804b137100d605f8021006a01a406e804b024626a448a87d3009a08c2034c049003900d605f8021084605ec01a800f082d01260b5814f0331009e05f818f09c2033c01380210802108c03483e9019e01245668103154602bc5278c4714bd040e0108069017e00f403280dd02f600b40ee821080d302fc0678049031e13840348021159a03f40138185122902fe0678069004227943f08185017e012458740bf8fc201a4425802113ca27040258045017e26aa037c04500dd035e4f283c500960072037c02101ba116403740cf80ca1f6c03289eb00d2019406780451386019401089d9184a2462067c06900ca00844d5818902f603744ec870711b501a6010806902ba04fc06b80dd008a05640a3811f0096035400e83c5025607640e34069827e041406e840100ca008407e80690312108c566804902f20484798866902c901a607e80cf00922b32032c995040a05040be810301ce161c2c2806511363c7403440659cd6011c0be810301ce39ac2c3858500ca0ff40344205828207160be810301ce161c2c280dd0109050609e804b0042040c00e81bb162a2c3c624804f161904f601089da80df01bc424821b028104be06e812b81de02760dd8a7e812f04f4097403d878a09e400e403b841e2792010c03d01ee03740fb803b013a1e14003878b042a01cc09580010042025c2638ac9040a2b52010c48d00422b32095cc4701ba2e440eb81db04161db2010cc4714be008458781110276056c14940978f0a04ac02484c7022238cc0ae403b842a037407b81f701de001c54f80fb14de07145518a7f02b6311c0f781f503c606445468a990002025c352818b00762aaa10ac0dd000e03dc0fb80ed01de03ec5378213988e06440f781f503c62a3454c8805000103b63c5809d05be03b4091403d81ee00f2107c4f713bd081e0c28158840b0714352420196da2dc42c98b5c83ff2d8400040c5818a030c08d41fd809611120d4c04b02dd006e05381a9003505a6053881e80a307741a6401180220142052c011014902ae00881688123004405540078122001a068c0d1000d0496092800683ef33b400341f39aae001a0b3c01102cd037e06f800680db004403641bf837e001a0d7c011035d07b645e800683c32a2c00341dd92ea001a0ecc999000d07461548006839f264400341cb802221d20e3c01110e50716008881281db004407641c1802222da0ddc0110b2906e65e48006836f2b9400341b59e5a001a0d8c01105c106ae008876a834f004471f41a59986001a0cfccc1000d066e0088cc48333137400341959b7e001a0c9ce09000d063e5e78006831b2fac00341898b5e001a0c3c5b5000d060e2b0800682ff157c003417d8aba001a0bdc55b000d05e6008893e82e700444a34165802220620afc01111d90576008893482b30044497414980221faa0a3c0111279050e0088304827f00443cc4121802222ba08fc0111159041600888ea81f315fc00340e78b02001a06bc0111295033e008894e819b15ec00340c98afa001a05fc0bf193502f600e81df152a07ac547818b017a2a6c0fb8ab5188e064401184771559008e01181a4817b07c400e40b785a21ec2056c2271355027e04f80a18056202a04fc8f3057a219a049c011128901ee008879c80af085c326403f94b600c42e08f1b1d0e342a00ec05701ba00fc00e8453043d00f6003841d09de028200ec007007e10742da8057003a2a9406e803d16ea027c0518784807b001c278803c807f2c4403d80930022037401f8123003a2a9402b81c101ae2dd42ca80a30f0a185c3aa4093800e0044278859480f7001c02b801d00f6311c11b8bc909e2039a03dc057003a001c01f8c47046e296c5e484f10f5d015e003801d154a00fc022841f00ae2dac6238a61162204ec795806780221e54024876480af001c008841f003a157402b810316ea16040648c47046e16545884057800e107c022801d045a366401f810500f5007606e8b6b0086007402b8b65188e02d475e81ef03ea29840f18b11159e024c5998b55004a00040ad82170b8e019c341405791c2015c783401d81ba2dd4027802d16ca0ff447080f101de02dc22c801c80af001c2bc84b1017100fe00380dd017a0334552802d007e107c40e80ef016e114c00ec2cf003900fe05e80cd154a00b43ad8b55188e298475e8093007e2b3c21183fd16ca009402b81e303de00045998b6b0316171c10b8f33064a019c07c81c480af02f40668aa5007e)))) (q (q (ReplayFast.packedGroup 6 0x85c0c580231781002e02d8013004201141f48083011a00bc02385bf1d7a311c25e800b003e3584116810b1dda05541e281fd01ea02f45768adb164e044406d40138026023401080390a6e0fd401284b90066265201cc01301ee28d2009cc4707e603dc1fa8135004214cc00980350165004e0108c4707ee3cac02b8033150e0fd40aa8537004a12e407a801280670fcc1ed80c107ea28ac1c7401380420fdc7958a8707ea0fcc0228155022a030407b803910060f6c1bd81fd002600cc2f68b830222019a02bc0210a66311c1fb8f2b150e0fcc1fa8045022a14dc01284b9007203dc29d808f001200d40a1819b0166395c0aa80f503fa01a201cc01d004214cc1f983f701ee03041fa8537008a00240588c47004a00d401584b909b601ac7958065150e020c0cf8155008e03d400f8039071e07f456d8b2716962e0c5368b5b156a03fc5c580af02b602540b381c300ad00e603c803880d7008429b8533001200d426d801d07ea009425c8c47008a02c41fb80f70a76022c71380df05fe055416080f5072a07f451a806995b62d2c07f827f16fd019601085370a6600d426d80f7018201146ba81d080b70074512405394a62c0458485c715e9004e40180131651013e12a86ab0d5a1acc30d86250c6a09c476282828027004c4c2400181760002024c06d000101060f28000806b077c000402b83e20002012c1eb0001008607c8000803b0324000401980561fba009c45f04f500260098001806a063c0538019000200242e08035000e00844858423036a0cbc1044019806a008417d8035004200640c681cd0529006604185bf0001005606f81dd1dd90026004802101ba01140924009800200d40038009002a00641a98045004900660a8803480030004022807d006a001c0c4802101ba06dc00c4001806a001c2118035031e07bc0fa8c47003a078c000401d806a001c024801d0082018c0274041806a001c024801d00822cbc5a8813300b5013e010827d16a62cc41338a5e807b11f401cc3af033100d601c8021006a061c0db8896807720c43d74039807200d406e802101ee03bc0c381b7039e1e0c62381f503de078c0348000807300d40c38021036e06744ca4035806a00e4013802101ba01f401d81c4807300d401380391e3a02a41e58089007a06ec06e8260807b008406e803b808a006201cc035003a009c06e8039008a03bc025816f0139009e0138dc68073008406e807d12d6006201ac02101ba00e40228035188e07bc01781e703ae0344054850b0cae16142c3801d103a05c4025816f055500d6623804f0a7200d40fa80650076078c053800100a601a201dc039009e14e401a806503c6029c00082cf03ea011406e80cd010a1df4083803b007a0072032c0210306037405a829a806b00e462380450042037406885850b0e00d40e48236806b00e402280dd01de00d40518aa9091206fa027c039188e01f4022802101ba013c32b881d00d603440fc8137046e0192035c039008a0374010804f0cae20740008c4703ea029c034806b069a312401f805280d700e46238021009e000402280dd0cae20740fa80a700ca00ec5a98b5100c600741e282f7174e0e54035403b8266311c02d8b31165e018c00e803b0789016e10b8c470802008413e8d5f0c16173402d8a5f14ba018c268801d029e2992034c02104fa2a640c882671519019604e80538072011406e8782809f076c0f18039188e011401080dd01a2000c25b8197103a08dc3b6812e8083011406e80ef03522a8201ecb5100c62d4a01dc23702c500d606e8785006900e601280390076108c025801d078a28d417b85090bae115408a8e8b0a1a00f402081ab09ee059a020c0a708d100f65878b13080a2afa01dc0250a0200ec05381bf16e20184027801d18922da201cc0251376271c4e1804b014613dc00e82f70a12029c5be40299a8a081a012c02101ba01f400c4021804203740128029016a00f4020804502fe01cc0738c47046e00e2020c815004100f60fa8c4703de000a01cc1bb04c100a60128021102a06540f681b3008a0b3401885bf094e06841a74025804200940398814804b008440a80250042011463480a701ba071c3bb89db030a02d46238a7f029a1db2012c779004220540108c691e4601c402281b90b0a00e444a81cb031e0614589845f11410086012802100a6009e0eb810c8043009c20080210846014c01280a7031e00bc62380a90a16069c6918029003a035c01e80410401014e01280a71b8e398c0294027804a009c0ae80691b8e0192034c0250366072c013c025014e009c6e3817d03ae351a013c025004e270c03281a3036601a443680dd01d6048a034c025014e063c44e4027804a029c0c78021004e01a4486806f1379024e33c80919bde146c64d406f804a029c0c780210146012c00e8e6305ee02940e98b5e80d30094053818f004205fc07380d70b0a33ec0b4800b00ca063c02381d70a160422032c025014e011400d8053897a07e40e980810b7d009e01280a709ee028c0df402580a604fc0108065004a014c3ed80270f1e0b7c34887af0eee01bc0dd40538042014c48a8053004e009403280970262246202cc8ff01aa229a029c053004a009c2aa82df027a061404b8cd080a700840a38027004a019404b8131012500d60b38a7e804b008421180270b22) (q (ReplayFast.packedGroup 5 0x108c0bd8041037a021c04486ff0d6e1414072400d800a0624006801502c603740788d64802b0004002800d1d62014422c80251d4d00360c4816300020014003818902f60d3406c8df5004e36f40d9814b0a720aec0ea40058002001c2118005007a02a41e5400580020374003800d03260b742118c47000a00540a68011001200d4012802b002e048c0b780bd0322006402a8a971522180454e4019829a0c246838255101d005e00080dd000e00340c982dd0846311c0028015029a009402580bd027202ac2cd84bd03750046000815913520044025859a802b000406e817b1bd22072006c005004a311c015800d029a00b400188d710f50036000800d000e108c007847d000a311c06e817b01de055400a8013002e0e440f48a2a802f000407781fd007602f200ac001000e108c2068005001a104c06e80ef018e01f409b4005800200340038423004a311c015800902f6045c63480050a6e105c25e8001000e108c007845b188e037400983d3086219b432d83ed007600fc3c14013800226aa002c0df02f6046c002840d058a064c79482bb041a07ca006c001000e108c0128c47005605ec29d853900060014006800f0026031400a887a80270004623800701ba06240bd8155029a00643f4875502921c1c3f9400d82f6064c024841680170094001887a800b000406e817b01722072000c00500fe007c02d80210016004c2df804707fe35f40068001006a16346c980e2800b01f400e8021001605f4009801f005e35f42f1845502c200140118033007200c400b8af100c22bca018c039005e007422a8161005600cc0118b0700c22c1200bc00b005e004c00f8d7d02fa007422a8161188e037402d89571ac205b400b85bf0102080c01980310b9e184402f81fb149100c6005802f0026007c6be817d003a11540b0804501ba016c4ab8d6102da005c2ce8033004600c4004810f0e1200dc51582b101ee35d401a84bf0c86183441a83288073004c00f802f00160074010817d1afa178c22a8161000a311c0158033006a12fc02940318026007c0178d7d010616fa017c02f004e002a017c013003e00bc1ff8ee71192002c0be80130062054c010800b006a364a019c05b01ee06ba017c01d00160fe4281858d1911008e00f80f700260f146248d7c803f002c1fe801f059a140c44b401f803a0fec08e400b81ee002c011802b003d008e0098f1d015231246be83c6803f0094623805b003a007c0d7860902c1007e0128c47004600bc5798b07163e294401a801e805f018428e8b0480470094623800b00422c9c5908b0915ea294c0318b1b0b7e00d40408b01044a1414595401f95fa) (ReplayFast.packedGroup 4 0x270a007c001030e001c09180d503c21e0c0568880801b0004070804c80170004091800701aa056400180ed05be07dc00080d502b2002c026400781ba048c00680070012057a006c007001a003c0098007001221ba009c0070012061c0ab88f6802300040fb80a0801f002448b400d800e002e0008009001618bc03b890080170004004800b013e23f2005c0770125001e000800702b209546838337039606540b9400797e2186c3178619173210440008003000e002c5f8861b0c5e187c33a89a500e602444d4400b80022fc430f865d0bd2186430e80fd05063244089883700520b3c0d289a8800f2fc430f865d0c3618bc30c8b991a8a000c0038073001610444f2400b830a03ca003c01d000610444c489c105a22222002c5171511000e00280030056311c0054005800200340028337000e108c0c4817b022e037c162801308b6003c77685c1018604042df808115060b7455980108027002463482ca8007000400a80070846003406e8005066e005c0158c47004a00d400984ab0006070400c851f0a0e03d200cc00101de1db45444017800200544858004802b0014624800103120024006800701ba00141a488ef03c20b44077817b002a14dc29c81750b1a33ec10e8f23033207440d68758802b00040c481e101ba006c003800d01de))) (q (ReplayFast.packedGroup 2 0x35400189b30002002c091800701aa056406580d3001a01cc007811102ee06040088255009e38142aa828317ea1a2404d84fb0752189432486310616144c28a805d00ea004c0218403064a049c29440138002268a007c001000e048c06a8159001600340398691061a18c4312800f000203540ac80591b9e) (q (ReplayFast.packedGroup 1 0x1de400380010006061c05b400180061de400380090006037400087d70f620af40778c2f03620012004c00300f5001e3ee800381ba002400080070246) (ReplayFast.packedGroup 0 0x210006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20561 : (runProg 6 (evenMask 217) (s20561,get4 s20561 0) p20561).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h56 h64 h68 h76 h80 h84 h93 h99 h100 h108 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s20561 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4946 u50 50),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u93 Z1060 93),(R Z6130 u28 28),(R u93 Z1060 93),(R u93 Z1060 93)⟩,Z2189,Z3470⟩,⟨⟨(R u71 Z321 71),(R (R Z5271 u22 22) u50 50),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1363 u28 28),(R Z7074 u80 80),(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2448,Z3764⟩,⟨⟨Z515,(R (R Z5469 u53 53) u117 117),Z515,Z515⟩,⟨Z1597,(R Z7421 u80 80),Z1597,Z1597⟩,(R (R Z2872 u117 117) u120 120),Z4279⟩,⟨⟨Z775,(R (R (R Z5713 u38 38) u53 53) u117 117),Z775,Z775⟩,⟨(R Z1922 u117 117),Z7796,(R Z1922 u117 117),(R Z1922 u117 117)⟩,Z3119,(R Z4791 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4995 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1145 7),(R Z6886 u80 80),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u108 (R Z2289 u100 100) 108),Z3570⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R (R (R Z5309 u22 22) u53 53) u117 117),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R u84 Z1422 84),(R Z7129 u28 28),(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R Z2504 u80 80),Z3866⟩,⟨⟨(R u93 Z628 93),Z5502,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R Z1657 u80 80),(R (R Z7472 u80 80) u99 99),(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R u57 Z2940 57),Z4467⟩,⟨⟨Z859,(R Z5755 u50 50),Z859,Z859⟩,(R u7 Z1990 7),Z3255,(R (R (R Z4838 u38 38) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5029,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u56 Z1202 56),(R Z6925 u99 99),(R u56 Z1202 56),(R u56 Z1202 56)⟩,(R Z2345 u125 125),Z3644⟩,⟨⟨(R u65 Z428 65),Z5374,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z7200 u80 80),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,Z2619,(R Z4011 u76 76)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5634 u53 53) u117 117),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1744,(R Z7591 u28 28),Z1744,Z1744⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z4659 u53 53) u117 117)⟩,⟨⟨Z915,(R Z5806 u50 50),Z915,Z915⟩,Z2058,Z3326,(R Z4867 u76 76)⟩⟩,⟨⟨⟨(R (R Z271 u22 22) u38 38),(R Z5200 u22 22),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u121 Z1271 121),(R Z6996 u28 28),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2407,Z3716⟩,⟨⟨Z476,(R Z5407 u50 50),Z476,Z476⟩,⟨Z1562,(R (R Z7297 u28 28) u80 80),Z1562,Z1562⟩,Z2666,(R (R Z4107 u53 53) u117 117)⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5676 u53 53) u100 100) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1791,(R Z7740 u28 28),Z1791,Z1791⟩,(R u121 Z3048 121),(R Z4744 u76 76)⟩,⟨⟨(R u84 Z1005 84),Z5846,(R u84 Z1005 84),(R u84 Z1005 84)⟩,(R u121 Z2123 121),Z3424,(R (R Z4893 u50 50) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4951,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1124 u118 118),(R Z6362 u28 28),(R Z1124 u118 118),(R Z1124 u118 118)⟩,(R Z2212 u44 44),Z3491⟩,⟨⟨(R u71 Z326 71),(R Z5284 u22 22),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1375,(R Z7080 u80 80),Z1375,Z1375⟩,Z2452,Z3823⟩,⟨⟨(R (R Z540 u67 67) u76 76),Z5476,(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1614,(R Z7442 u80 80),Z1614,Z1614⟩,(R Z2876 u120 120),(R (R Z4300 u53 53) u117 117)⟩,⟨⟨Z811,(R Z5724 u38 38),Z811,Z811⟩,⟨Z1955,(R Z7832 u99 99),Z1955,Z1955⟩,(R u126 Z3205 126),(R Z4797 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5007 u38 38),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z1158 71),Z6890,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u108 (R (R Z2294 u76 76) u100 100) 108),Z3611⟩,⟨⟨(R u71 (R u68 Z367 68) 71),(R (R Z5323 u53 53) u117 117),(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨(R u84 Z1431 84),(R Z7135 u28 28),(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R u121 Z2542 121),Z3881⟩,⟨⟨(R u93 Z635 93),(R Z5596 u100 100),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u1 Z1672 1),(R Z7486 u80 80),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R Z4539 u38 38) u53 53) u117 117)⟩,⟨⟨(R u84 Z894 84),(R (R Z5770 u53 53) u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,(R u7 Z1997 7),(R Z3260 u125 125),(R (R Z4849 u38 38) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5036 u50 50),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1219 84),(R Z6934 u80 80),(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R u126 Z2380 126),Z3660⟩,⟨⟨Z440,Z5380,Z440,Z440⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z7248 u28 28),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,Z2634,(R Z4023 u76 76)⟩,⟨⟨Z686,(R Z5641 u50 50),Z686,Z686⟩,⟨Z1757,(R Z7596 u28 28),Z1757,Z1757⟩,(R u57 Z3019 57),(R (R (R Z4680 u50 50) u53 53) u117 117)⟩,⟨⟨(R u84 Z945 84),(R Z5817 u50 50),(R u84 Z945 84),(R u84 Z945 84)⟩,(R (R Z2079 u100 100) u120 120),Z3339,(R Z4875 u76 76)⟩⟩,⟨⟨⟨Z290,(R Z5214 u22 22),Z290,Z290⟩,⟨(R u121 (R u93 Z1279 93) 121),Z7024,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,Z2423,Z3733⟩,⟨⟨Z486,Z5435,Z486,Z486⟩,⟨(R u93 Z1580 93),(R Z7305 u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R (R Z2690 u20 20) u50 50),(R Z4195 u22 22)⟩,⟨⟨(R u71 Z742 71),(R Z5686 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1830,(R Z7747 u28 28),Z1830,Z1830⟩,(R u121 Z3058 121),(R Z4749 u76 76)⟩,⟨⟨(R u84 Z1009 84),(R Z5855 u50 50),(R u84 Z1009 84),(R u84 Z1009 84)⟩,Z2136,Z3437,(R Z4921 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4962 u53 53) u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1128 u118 118),(R Z6538 u28 28),(R Z1128 u118 118),(R Z1128 u118 118)⟩,(R u108 Z2221 108),Z3521⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R (R Z5288 u22 22) u53 53) u117 117),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1384,Z7093,Z1384,Z1384⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),Z3854⟩,⟨⟨Z547,(R Z5482 u50 50),Z547,Z547⟩,⟨Z1633,(R (R Z7448 u28 28) u80 80),Z1633,Z1633⟩,(R u56 (R u54 Z2882 54) 56),Z4339⟩,⟨⟨(R u1 Z823 1),(R Z5736 u38 38),(R u1 Z823 1),(R u1 Z823 1)⟩,(R Z1973 u118 118),Z3211,(R (R (R Z4809 u53 53) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z5016,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u71 Z1169 71),Z6896,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R Z2318 u46 46) u61 61),Z3616⟩,⟨⟨(R u1 Z392 1),(R (R Z5348 u53 53) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u93 Z1476 93),Z7161,(R u93 Z1476 93),(R u93 Z1476 93)⟩,Z2589,Z3885⟩,⟨⟨Z647,Z5617,Z647,Z647⟩,⟨(R u65 Z1703 65),(R (R Z7524 u28 28) u99 99),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 Z2955 121),(R (R Z4575 u53 53) u117 117)⟩,⟨⟨(R u84 Z902 84),(R (R Z5784 u53 53) u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,(R u71 Z2018 71),(R u126 Z3293 126),(R (R (R (R Z4855 u38 38) u53 53) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5042 u50 50),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1232 u120 120),(R Z6941 u80 80),(R Z1232 u120 120),(R Z1232 u120 120)⟩,(R u126 Z2388 126),Z3689⟩,⟨⟨Z453,(R Z5391 u50 50),Z453,Z453⟩,⟨(R u126 Z1539 126),(R Z7254 u28 28),(R u126 Z1539 126),(R u126 Z1539 126)⟩,Z2644,Z4060⟩,⟨⟨(R Z701 u80 80),(R (R Z5648 u53 53) u117 117),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R Z1761 u100 100),(R Z7689 u28 28),(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u57 Z3029 57),(R (R Z4716 u53 53) u117 117)⟩,⟨⟨Z958,(R Z5826 u50 50),Z958,Z958⟩,(R u57 Z2086 57),Z3376,(R (R (R Z4879 u53 53) u76 76) u117 117)⟩⟩,⟨⟨⟨Z294,(R Z5240 u22 22),Z294,Z294⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z7051,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,Z2433,Z3752⟩,⟨⟨(R Z490 u76 76),(R (R (R Z5450 u53 53) u100 100) u117 117),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1586,(R (R Z7404 u80 80) u99 99),Z1586,Z1586⟩,(R u84 Z2707 84),(R Z4227 u22 22)⟩,⟨⟨(R u71 Z749 71),(R (R Z5696 u50 50) u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1894 u38 38) u53 53),(R (R Z7753 u28 28) u99 99),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z4773 u22 22) u38 38) u76 76)⟩,⟨⟨(R u84 (R u68 Z1013 68) 84),(R Z5862 u50 50),(R u84 (R u68 Z1013 68) 84),(R u84 (R u68 Z1013 68) 84)⟩,(R (R (R Z2162 u44 44) u46 46) u58 58),Z3445,(R Z4929 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4986,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1137 7),Z6622,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u108 Z2269 108),Z3563⟩,⟨⟨(R u7 Z338 7),(R (R Z5301 u22 22) u50 50),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1390,(R Z7118 u28 28),Z1390,Z1390⟩,(R u108 Z2485 108),Z3861⟩,⟨⟨(R Z620 u29 29),(R Z5494 u50 50),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R Z1653 u80 80),(R Z7459 u80 80),(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u56 (R u54 Z2891 54) 56),Z4435⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5743 u38 38) u53 53) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u7 Z1981 7),(R (R Z3234 u61 61) u64 64),(R (R Z4832 u50 50) u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5021,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1175 71),Z6915,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2334,Z3632⟩,⟨⟨(R u65 Z421 65),(R Z5365 u38 38),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u93 Z1485 93),Z7172,(R u93 Z1485 93),(R u93 Z1485 93)⟩,Z2610,(R (R Z3983 u22 22) u76 76)⟩,⟨⟨Z657,(R Z5626 u50 50),Z657,Z657⟩,⟨Z1714,(R Z7578 u28 28),Z1714,Z1714⟩,(R u121 Z2962 121),Z4619⟩,⟨⟨Z907,(R Z5796 u50 50),Z907,Z907⟩,(R u56 Z2036 56),(R u126 Z3306 126),(R (R Z4862 u50 50) u76 76)⟩⟩,⟨⟨⟨Z247,(R (R Z5047 u53 53) u117 117),Z247,Z247⟩,⟨(R u57 Z1245 57),Z6976,(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R u126 Z2394 126),Z3708⟩,⟨⟨Z460,(R (R Z5399 u53 53) u117 117),Z460,Z460⟩,⟨(R u126 Z1545 126),Z7281,(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R Z2662 u99 99),Z4084⟩,⟨⟨(R u7 Z707 7),(R Z5667 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1773,(R Z7696 u28 28),Z1773,Z1773⟩,(R u57 Z3034 57),(R Z4738 u76 76)⟩,⟨⟨(R u84 Z1000 84),(R Z5838 u50 50),(R u84 Z1000 84),(R u84 Z1000 84)⟩,(R u121 Z2115 121),Z3388,(R Z4888 u76 76)⟩⟩,⟨⟨⟨(R u7 Z312 7),(R (R Z5256 u22 22) u100 100),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1339,(R Z7061 u99 99),Z1339,Z1339⟩,Z2439,Z3759⟩,⟨⟨Z496,Z5464,Z496,Z496⟩,⟨(R u93 Z1591 93),(R (R Z7416 u80 80) u99 99),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u56 Z2833 56),(R Z4267 u100 100)⟩,⟨⟨Z765,(R (R (R Z5704 u53 53) u100 100) u117 117),Z765,Z765⟩,⟨Z1902,(R Z7766 u28 28),Z1902,Z1902⟩,(R u108 Z3105 108),(R (R (R (R Z4780 u22 22) u53 53) u76 76) u117 117)⟩,⟨⟨(R u84 Z1018 84),(R Z6062 u28 28),(R u84 Z1018 84),(R u84 Z1018 84)⟩,(R u108 Z2173 108),Z3454,Z4937⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4947,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1072 u117 117),Z6162,(R Z1072 u117 117),(R Z1072 u117 117)⟩,Z2200,Z3471⟩,⟨⟨(R u71 Z322 71),(R (R (R Z5273 u22 22) u53 53) u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1364 u28 28),(R (R Z7075 u80 80) u99 99),(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2449,Z3787⟩,⟨⟨Z519,Z5472,Z519,Z519⟩,⟨Z1598,(R (R Z7434 u28 28) u80 80),Z1598,Z1598⟩,(R (R Z2873 u117 117) u120 120),Z4283⟩,⟨⟨Z776,(R Z5717 u38 38),Z776,Z776⟩,⟨(R Z1923 u117 117),(R Z7825 u99 99),(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R u126 Z3200 126),(R (R Z4793 u50 50) u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4997 u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1146 7),Z6887,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u108 (R (R Z2290 u76 76) u100 100) 108),Z3572⟩,⟨⟨(R u71 Z363 71),Z5317,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1425 84),(R (R Z7130 u28 28) u99 99),(R u84 Z1425 84),(R u84 Z1425 84)⟩,Z2507,Z3868⟩,⟨⟨Z629,(R (R Z5504 u53 53) u117 117),Z629,Z629⟩,⟨(R Z1658 u80 80),(R (R Z7473 u80 80) u99 99),(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R u57 Z2941 57),(R (R (R Z4499 u53 53) u100 100) u117 117)⟩,⟨⟨Z864,(R (R Z5757 u53 53) u117 117),Z864,Z864⟩,(R u7 Z1992 7),Z3257,(R (R Z4839 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5030 u50 50),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1203 u20 20) u22 22),Z6926,(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,(R Z2346 u125 125),Z3645⟩,⟨⟨(R u65 Z430 65),(R Z5376 u50 50),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R u93 Z1497 93) u125 125),(R Z7205 u28 28),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,Z2620,(R Z4012 u76 76)⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5637,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1746,(R Z7592 u28 28),Z1746,Z1746⟩,(R u126 (R u121 Z2997 121) 126),Z4667⟩,⟨⟨Z932,(R (R Z5807 u53 53) u117 117),Z932,Z932⟩,Z2071,Z3333,(R Z4868 u76 76)⟩⟩,⟨⟨⟨Z287,(R (R Z5202 u22 22) u50 50),Z287,Z287⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z6999 u28 28),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,Z2409,Z3718⟩,⟨⟨Z483,(R (R Z5408 u53 53) u117 117),Z483,Z483⟩,⟨Z1563,(R Z7299 u80 80),Z1563,Z1563⟩,(R u56 Z2671 56),Z4116⟩,⟨⟨(R u7 Z720 7),(R Z5679 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1819,(R (R Z7741 u28 28) u99 99),Z1819,Z1819⟩,(R u121 Z3055 121),(R (R Z4745 u50 50) u76 76)⟩,⟨⟨(R u84 (R u68 Z1006 68) 84),(R (R Z5848 u53 53) u117 117),(R u84 (R u68 Z1006 68) 84),(R u84 (R u68 Z1006 68) 84)⟩,(R u121 Z2125 121),Z3425,(R (R (R Z4894 u53 53) u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4956,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1125 u118 118),(R Z6410 u28 28),(R Z1125 u118 118),(R Z1125 u118 118)⟩,(R Z2214 u44 44),Z3500⟩,⟨⟨(R u71 Z330 71),(R Z5285 u22 22),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1376,(R Z7081 u80 80),Z1376,Z1376⟩,Z2453,Z3829⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R (R Z5477 u53 53) u117 117),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z7444 u28 28) u80 80),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R Z2877 u117 117),(R Z4323 u100 100)⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5728 u38 38) u53 53) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1957,Z7835,Z1957,Z1957⟩,(R u126 Z3206 126),(R Z4798 u76 76)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R Z5008 u38 38) u53 53) u117 117),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u71 Z1161 71),(R Z6891 u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2295,Z3613⟩,⟨⟨(R u71 Z370 71),Z5344,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1435 84),(R Z7136 u28 28),(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R u121 Z2547 121),Z3882⟩,⟨⟨(R u93 Z637 93),(R Z5597 u100 100),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u65 Z1692 65),(R Z7488 u80 80),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 Z2949 121),Z4555⟩,⟨⟨Z897,(R (R (R Z5775 u50 50) u53 53) u117 117),Z897,Z897⟩,(R u71 Z2007 71),(R Z3261 u125 125),(R (R Z4851 u38 38) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5037,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1220 84),(R (R Z6936 u28 28) u80 80),(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R u126 Z2382 126),Z3661⟩,⟨⟨Z443,Z5381,Z443,Z443⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z7249 u28 28),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,Z2635,(R Z4047 u76 76)⟩,⟨⟨Z687,(R Z5642 u50 50),Z687,Z687⟩,⟨Z1758,Z7625,Z1758,Z1758⟩,(R u57 Z3020 57),(R (R Z4695 u53 53) u117 117)⟩,⟨⟨(R u84 Z947 84),(R (R Z5819 u53 53) u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,(R (R Z2081 u100 100) u120 120),Z3372,(R Z4876 u76 76)⟩⟩,⟨⟨⟨Z291,(R (R Z5216 u22 22) u50 50),Z291,Z291⟩,⟨(R u121 (R u93 Z1280 93) 121),Z7026,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,Z2428,Z3735⟩,⟨⟨(R Z487 u76 76),(R Z5437 u50 50),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u93 Z1581 93),(R Z7322 u28 28),(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2694,(R Z4203 u22 22)⟩,⟨⟨(R u71 Z745 71),(R Z5692 u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1843 u4 4) u44 44),(R (R Z7749 u28 28) u99 99),(R (R Z1843 u4 4) u44 44),(R (R Z1843 u4 4) u44 44)⟩,(R u121 Z3059 121),(R Z4750 u76 76)⟩,⟨⟨(R u84 (R u68 Z1010 68) 84),(R Z5856 u50 50),(R u84 (R u68 Z1010 68) 84),(R u84 (R u68 Z1010 68) 84)⟩,(R (R (R Z2157 u44 44) u46 46) u58 58),Z3439,(R Z4924 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4981,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1129,(R (R Z6542 u28 28) u99 99),Z1129,Z1129⟩,(R u108 Z2222 108),Z3545⟩,⟨⟨Z334,(R Z5290 u22 22),Z334,Z334⟩,⟨Z1386,(R Z7097 u28 28),Z1386,Z1386⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),Z3858⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z5484 u53 53) u117 117),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1634,(R (R Z7450 u28 28) u80 80),Z1634,Z1634⟩,(R u56 Z2885 56),Z4343⟩,⟨⟨(R u65 Z840 65),(R Z5737 u38 38),(R u65 Z840 65),(R u65 Z840 65)⟩,(R Z1974 u118 118),Z3231,(R Z4828 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5017 u53 53) u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1171 71),Z6899,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R (R Z2319 u46 46) u61 61),Z3618⟩,⟨⟨(R u1 Z398 1),(R Z5353 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u93 Z1479 93),Z7164,(R u93 Z1479 93),(R u93 Z1479 93)⟩,Z2590,Z3886⟩,⟨⟨Z652,(R Z5619 u50 50),Z652,Z652⟩,⟨(R u65 Z1704 65),(R Z7526 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u121 Z2956 121),Z4587⟩,⟨⟨(R u84 Z903 84),(R (R Z5785 u53 53) u117 117),(R u84 Z903 84),(R u84 Z903 84)⟩,(R u71 Z2019 71),(R u126 Z3294 126),(R Z4859 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z5043 u50 50) u53 53) u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1235,(R Z6944 u80 80),Z1235,Z1235⟩,(R u126 Z2390 126),Z3690⟩,⟨⟨Z454,(R (R Z5393 u53 53) u117 117),Z454,Z454⟩,⟨(R u126 Z1541 126),(R Z7255 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2652,Z4063⟩,⟨⟨(R Z702 u80 80),(R (R Z5649 u53 53) u117 117),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R Z1762 u100 100),(R (R Z7690 u28 28) u99 99),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u57 Z3030 57),(R (R Z4719 u53 53) u117 117)⟩,⟨⟨(R Z969 u67 67),(R (R Z5828 u53 53) u117 117),(R Z969 u67 67),(R Z969 u67 67)⟩,(R u57 Z2089 57),Z3382,(R (R Z4883 u50 50) u76 76)⟩⟩,⟨⟨⟨Z295,(R (R Z5241 u22 22) u50 50),Z295,Z295⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z7053 u80 80),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,Z2435,Z3756⟩,⟨⟨Z491,(R Z5454 u38 38),Z491,Z491⟩,⟨Z1588,(R Z7406 u80 80),Z1588,Z1588⟩,(R (R Z2713 u100 100) u120 120),(R (R (R Z4239 u22 22) u53 53) u117 117)⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5698 u53 53) u100 100) u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1897 u53 53),(R Z7760 u28 28),(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z4774 u22 22) u76 76)⟩,⟨⟨(R u84 Z1014 84),(R (R Z5864 u53 53) u117 117),(R u84 Z1014 84),(R u84 Z1014 84)⟩,(R u108 Z2163 108),Z3447,(R Z4930 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4987 u53 53) u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1139 7),(R Z6646 u99 99),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u108 Z2271 108),Z3564⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5303 u22 22) u53 53) u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1391,Z7123,Z1391,Z1391⟩,(R u108 Z2486 108),Z3862⟩,⟨⟨Z621,(R (R (R Z5495 u50 50) u53 53) u117 117),Z621,Z621⟩,⟨Z1654,(R Z7466 u80 80),Z1654,Z1654⟩,(R u56 (R u54 Z2894 54) 56),Z4439⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5748 u38 38) u53 53) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u7 Z1984 7),Z3242,(R Z4833 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5022,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1177,Z6919,Z1177,Z1177⟩,Z2336,Z3633⟩,⟨⟨(R u65 Z422 65),(R (R Z5367 u38 38) u50 50),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u93 Z1487 93),Z7186,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R Z2611 u118 118),(R Z3988 u76 76)⟩,⟨⟨Z663,(R (R Z5628 u53 53) u117 117),Z663,Z663⟩,⟨(R (R Z1735 u38 38) u50 50),(R Z7588 u28 28),(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,(R u121 Z2963 121),Z4623⟩,⟨⟨Z908,(R (R Z5798 u53 53) u117 117),Z908,Z908⟩,(R u56 Z2047 56),(R Z3315 u120 120),(R Z4863 u76 76)⟩⟩,⟨⟨⟨(R Z268 u22 22),(R (R Z5052 u53 53) u117 117),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u121 Z1265 121),(R Z6982 u28 28),(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2401,Z3710⟩,⟨⟨Z462,(R Z5403 u50 50),Z462,Z462⟩,⟨(R u126 Z1546 126),Z7285,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R Z2663 u99 99),Z4087⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5668 u53 53) u100 100) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1782,Z7725,Z1782,Z1782⟩,(R u121 Z3045 121),(R (R Z4739 u76 76) u100 100)⟩,⟨⟨(R u84 (R u68 Z1002 68) 84),(R (R (R Z5839 u50 50) u53 53) u117 117),(R u84 (R u68 Z1002 68) 84),(R u84 (R u68 Z1002 68) 84)⟩,(R u121 Z2117 121),Z3390,(R (R Z4889 u50 50) u76 76)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R (R (R (R Z5264 u22 22) u38 38) u53 53) u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1340,Z7063,Z1340,Z1340⟩,Z2443,Z3760⟩,⟨⟨Z499,Z5465,Z499,Z499⟩,⟨(R u93 Z1592 93),(R Z7417 u80 80),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u56 Z2834 56),(R Z4271 u38 38)⟩,⟨⟨Z770,(R Z5707 u100 100),Z770,Z770⟩,⟨Z1919,(R Z7767 u28 28),Z1919,Z1919⟩,(R u108 Z3114 108),(R Z4784 u76 76)⟩,⟨⟨(R (R Z1044 u22 22) u29 29),Z6114,(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,(R u108 Z2175 108),Z3456,Z4939⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4948 u53 53) u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1103,(R Z6194 u28 28),Z1103,Z1103⟩,Z2207,Z3472⟩,⟨⟨(R u71 Z324 71),(R (R Z5279 u22 22) u50 50),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1373,(R Z7076 u80 80),Z1373,Z1373⟩,Z2450,Z3789⟩,⟨⟨Z535,Z5473,Z535,Z535⟩,⟨Z1604,(R (R Z7437 u80 80) u99 99),Z1604,Z1604⟩,(R (R Z2874 u117 117) u120 120),(R (R Z4297 u53 53) u117 117)⟩,⟨⟨Z777,(R Z5718 u38 38),Z777,Z777⟩,⟨Z1951,(R Z7826 u99 99),Z1951,Z1951⟩,(R u126 Z3202 126),(R Z4794 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4998 u53 53) u100 100) u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1148 7),Z6888,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u108 (R (R Z2292 u76 76) u100 100) 108),Z3575⟩,⟨⟨(R u71 Z364 71),Z5319,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1427,(R Z7132 u28 28),Z1427,Z1427⟩,(R u121 Z2535 121),Z3875⟩,⟨⟨(R u93 Z631 93),(R (R Z5505 u53 53) u117 117),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u1 Z1663 1),(R Z7474 u80 80),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u57 Z2946 57),(R Z4515 u38 38)⟩,⟨⟨(R (R (R Z887 u20 20) u22 22) u50 50),Z5760,(R (R (R Z887 u20 20) u22 22) u50 50),(R (R (R Z887 u20 20) u22 22) u50 50)⟩,(R u7 Z1995 7),(R Z3258 u125 125),(R (R (R Z4843 u50 50) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u84 (R u68 Z179 68) 84),Z5031,(R u84 (R u68 Z179 68) 84),(R u84 (R u68 Z179 68) 84)⟩,⟨(R u84 Z1209 84),Z6927,(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R Z2347 u125 125),Z3647⟩,⟨⟨(R u65 Z431 65),Z5377,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R u93 Z1498 93) u125 125),(R Z7217 u28 28),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,Z2623,(R Z4015 u76 76)⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5638 u50 50),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1755,(R Z7594 u28 28),Z1755,Z1755⟩,(R u126 (R u121 Z2998 121) 126),Z4671⟩,⟨⟨(R Z938 u20 20),(R (R Z5812 u53 53) u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,(R (R Z2077 u100 100) u120 120),Z3335,(R Z4869 u76 76)⟩⟩,⟨⟨⟨Z288,(R (R (R Z5204 u22 22) u53 53) u117 117),Z288,Z288⟩,⟨(R u121 Z1276 121),(R Z7000 u28 28),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2411,Z3719⟩,⟨⟨Z484,(R (R Z5413 u53 53) u117 117),Z484,Z484⟩,⟨(R Z1574 u29 29),(R (R Z7300 u80 80) u99 99),(R Z1574 u29 29),(R Z1574 u29 29)⟩,(R u56 Z2672 56),Z4119⟩,⟨⟨(R u7 Z722 7),(R Z5680 u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1821,(R Z7743 u28 28),Z1821,Z1821⟩,(R u121 Z3056 121),(R Z4746 u76 76)⟩,⟨⟨(R u84 Z1007 84),(R (R Z5849 u53 53) u117 117),(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R u121 Z2126 121),Z3427,(R (R (R Z4899 u53 53) u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4958,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1126 u118 118),(R Z6494 u28 28),(R Z1126 u118 118),(R Z1126 u118 118)⟩,(R u108 Z2216 108),Z3501⟩,⟨⟨(R u71 Z331 71),(R (R Z5286 u22 22) u50 50),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1377,(R Z7085 u28 28),Z1377,Z1377⟩,Z2454,Z3830⟩,⟨⟨(R (R Z543 u67 67) u76 76),Z5480,(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z7445 u28 28) u80 80),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u56 (R u54 Z2879 54) 56),Z4331⟩,⟨⟨(R u1 Z817 1),(R Z5730 u38 38),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1959,Z7848,Z1959,Z1959⟩,(R u126 Z3209 126),(R Z4803 u76 76)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z5013,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u71 Z1165 71),Z6892,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2310,Z3614⟩,⟨⟨Z387,(R Z5346 u50 50),Z387,Z387⟩,⟨(R u84 Z1438 84),(R Z7153 u99 99),(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R u121 Z2548 121),Z3883⟩,⟨⟨(R u93 Z641 93),(R (R (R Z5604 u38 38) u53 53) u117 117),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u65 Z1694 65),(R Z7491 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 Z2951 121),Z4556⟩,⟨⟨Z899,(R Z5778 u50 50),Z899,Z899⟩,(R u71 Z2012 71),(R Z3263 u125 125),(R (R Z4852 u38 38) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5038 u53 53) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1222,(R Z6938 u80 80),Z1222,Z1222⟩,(R u126 Z2384 126),Z3663⟩,⟨⟨Z446,Z5382,Z446,Z446⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R Z7250 u28 28) u99 99),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,Z2640,(R Z4055 u22 22)⟩,⟨⟨(R Z699 u80 80),(R (R Z5643 u53 53) u117 117),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R Z1759 u100 100),Z7632,(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u57 Z3021 57),(R (R Z4713 u53 53) u117 117)⟩,⟨⟨(R u84 Z948 84),(R Z5823 u50 50),(R u84 Z948 84),(R u84 Z948 84)⟩,(R (R Z2082 u100 100) u120 120),Z3373,(R (R Z4877 u50 50) u76 76)⟩⟩,⟨⟨⟨Z292,(R Z5217 u22 22),Z292,Z292⟩,⟨Z1288,Z7029,Z1288,Z1288⟩,Z2429,Z3737⟩,⟨⟨(R Z488 u76 76),(R (R Z5439 u53 53) u117 117),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u93 Z1582 93),Z7390,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u84 Z2696 84),(R Z4215 u22 22)⟩,⟨⟨(R u71 Z746 71),(R (R Z5693 u50 50) u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1844 u4 4) u44 44),(R (R Z7751 u28 28) u99 99),(R (R Z1844 u4 4) u44 44),(R (R Z1844 u4 4) u44 44)⟩,(R u121 Z3060 121),(R (R Z4768 u22 22) u76 76)⟩,⟨⟨(R u84 Z1011 84),(R (R (R Z5858 u50 50) u53 53) u117 117),(R u84 Z1011 84),(R u84 Z1011 84)⟩,(R (R (R Z2159 u44 44) u46 46) u58 58),Z3441,(R (R Z4926 u22 22) u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4982,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1132 7),(R Z6550 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u108 Z2225 108),Z3546⟩,⟨⟨(R u7 Z336 7),(R (R (R Z5294 u22 22) u53 53) u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1388,Z7102,Z1388,Z1388⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),Z3859⟩,⟨⟨(R (R (R Z572 u4 4) u28 28) u44 44),(R Z5488 u50 50),(R (R (R Z572 u4 4) u28 28) u44 44),(R (R (R Z572 u4 4) u28 28) u44 44)⟩,⟨Z1639,(R (R Z7451 u28 28) u80 80),Z1639,Z1639⟩,(R u56 Z2888 56),(R (R Z4356 u53 53) u117 117)⟩,⟨⟨(R u65 Z843 65),(R (R (R (R Z5739 u38 38) u50 50) u53 53) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,(R Z1975 u118 118),(R (R Z3232 u61 61) u64 64),(R Z4829 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5019,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1172 71),Z6900,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R Z2320 u46 46) u61 61),Z3619⟩,⟨⟨(R u65 Z415 65),(R Z5358 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u93 Z1481 93),Z7165,(R u93 Z1481 93),(R u93 Z1481 93)⟩,(R Z2607 u118 118),(R Z3975 u76 76)⟩,⟨⟨Z653,(R (R Z5621 u53 53) u117 117),Z653,Z653⟩,⟨(R Z1706 u99 99),(R Z7530 u28 28),(R Z1706 u99 99),(R Z1706 u99 99)⟩,(R u121 Z2957 121),Z4591⟩,⟨⟨(R u84 Z905 84),Z5789,(R u84 Z905 84),(R u84 Z905 84)⟩,(R u71 Z2023 71),(R u126 Z3302 126),(R Z4860 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5045 u50 50),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u57 Z1239 57),(R Z6961 u28 28),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u126 Z2391 126),Z3691⟩,⟨⟨Z456,Z5395,Z456,Z456⟩,⟨(R u126 Z1542 126),(R Z7256 u28 28),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R Z2660 u99 99),(R Z4079 u38 38)⟩,⟨⟨Z703,(R (R (R (R Z5659 u38 38) u53 53) u100 100) u117 117),Z703,Z703⟩,⟨(R Z1764 u100 100),(R Z7692 u28 28),(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R u57 Z3031 57),(R (R Z4734 u22 22) u76 76)⟩,⟨⟨(R u84 Z998 84),(R (R Z5833 u53 53) u117 117),(R u84 Z998 84),(R u84 Z998 84)⟩,(R u57 Z2095 57),Z3384,(R Z4884 u76 76)⟩⟩,⟨⟨⟨Z296,(R (R (R Z5243 u22 22) u53 53) u117 117),Z296,Z296⟩,⟨Z1322,(R Z7058 u28 28),Z1322,Z1322⟩,Z2437,Z3757⟩,⟨⟨(R Z492 u76 76),(R Z5456 u38 38),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1589,(R Z7409 u80 80),Z1589,Z1589⟩,Z2825,(R (R (R Z4240 u22 22) u53 53) u117 117)⟩,⟨⟨(R Z754 u80 80),(R Z5701 u100 100),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1898,(R Z7761 u28 28),Z1898,Z1898⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z4777 u22 22) u76 76)⟩,⟨⟨(R u84 (R u68 Z1015 68) 84),(R (R Z5865 u53 53) u117 117),(R u84 (R u68 Z1015 68) 84),(R u84 (R u68 Z1015 68) 84)⟩,(R u108 Z2164 108),Z3451,(R (R Z4931 u22 22) u50 50)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4990,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u7 Z1141 7),Z6682,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u108 Z2274 108),Z3566⟩,⟨⟨(R u7 Z343 7),(R Z5306 u22 22),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1392,Z7126,Z1392,Z1392⟩,(R u108 Z2491 108),Z3863⟩,⟨⟨(R Z625 u29 29),(R Z5498 u50 50),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R Z1655 u80 80),(R (R Z7468 u80 80) u99 99),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u56 Z2897 56),Z4443⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5749 u38 38) u53 53) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u7 Z1986 7),Z3243,(R (R (R Z4834 u53 53) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5023 u50 50),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1182,(R Z6922 u28 28),Z1182,Z1182⟩,(R Z2342 u125 125),Z3635⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5369 u38 38) u53 53) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u93 Z1490 93),(R Z7189 u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R Z2612 u118 118),(R Z3999 u76 76)⟩,⟨⟨(R Z674 u46 46),(R Z5632 u50 50),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R Z1736 u50 50),(R Z7589 u28 28),(R Z1736 u50 50),(R Z1736 u50 50)⟩,(R (R u121 Z2964 121) u125 125),(R (R Z4635 u53 53) u117 117)⟩,⟨⟨Z909,Z5801,Z909,Z909⟩,(R u56 Z2049 56),Z3319,(R (R (R Z4864 u53 53) u76 76) u117 117)⟩⟩,⟨⟨⟨(R Z269 u38 38),(R (R Z5053 u53 53) u117 117),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R Z6993 u28 28),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,Z2402,Z3713⟩,⟨⟨Z472,(R (R (R Z5404 u50 50) u53 53) u117 117),Z472,Z472⟩,⟨Z1553,Z7290,Z1553,Z1553⟩,(R Z2664 u99 99),Z4091⟩,⟨⟨(R u7 Z713 7),(R Z5672 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1787,(R (R Z7734 u28 28) u99 99),Z1787,Z1787⟩,(R u121 Z3046 121),(R Z4741 u76 76)⟩,⟨⟨(R u84 Z1003 84),(R Z5842 u50 50),(R u84 Z1003 84),(R u84 Z1003 84)⟩,(R u121 Z2119 121),Z3415,(R (R (R (R Z4890 u50 50) u53 53) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u71 Z318 71),(R Z5268 u22 22),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1341,Z7066,Z1341,Z1341⟩,Z2444,Z3762⟩,⟨⟨Z503,(R Z5467 u50 50),Z503,Z503⟩,⟨(R u93 Z1594 93),(R Z7418 u80 80),(R u93 Z1594 93),(R u93 Z1594 93)⟩,Z2868,Z4275⟩,⟨⟨Z771,(R Z5708 u38 38),Z771,Z771⟩,⟨(R Z1920 u117 117),(R Z7768 u28 28),(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u108 Z3116 108),(R (R Z4787 u76 76) u100 100)⟩,⟨⟨(R u93 Z1051 93),Z6118,(R u93 Z1051 93),(R u93 Z1051 93)⟩,(R u108 Z2177 108),Z3458,(R Z4940 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4950,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1105,(R (R Z6310 u28 28) u80 80),Z1105,Z1105⟩,(R Z2210 u44 44),Z3489⟩,⟨⟨(R u71 Z325 71),(R (R (R Z5281 u22 22) u53 53) u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1374,(R Z7077 u80 80),Z1374,Z1374⟩,Z2451,Z3799⟩,⟨⟨Z538,Z5474,Z538,Z538⟩,⟨Z1606,(R Z7439 u80 80),Z1606,Z1606⟩,(R (R Z2875 u117 117) u120 120),(R (R Z4299 u53 53) u117 117)⟩,⟨⟨Z780,(R (R (R Z5721 u38 38) u53 53) u117 117),Z780,Z780⟩,⟨Z1954,(R Z7831 u99 99),Z1954,Z1954⟩,(R u126 Z3203 126),(R (R (R Z4795 u53 53) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5005 u38 38),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1149 7),Z6889,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u108 (R (R Z2293 u76 76) u100 100) 108),Z3579⟩,⟨⟨(R u71 (R u68 Z366 68) 71),Z5322,(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨(R u84 Z1429 84),(R Z7134 u28 28),(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R u121 Z2541 121),Z3880⟩,⟨⟨Z632,(R (R (R Z5594 u53 53) u100 100) u117 117),Z632,Z632⟩,⟨(R u1 Z1666 1),(R Z7481 u80 80),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u57 Z2947 57),(R Z4523 u38 38)⟩,⟨⟨(R u84 Z891 84),(R (R Z5764 u53 53) u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,(R u7 Z1996 7),(R Z3259 u125 125),(R (R (R (R Z4845 u53 53) u76 76) u100 100) u117 117)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z189 u67 67) 68) u76 76) u100 100),(R (R Z5032 u53 53) u117 117),(R (R (R u68 (R Z189 u67 67) 68) u76 76) u100 100),(R (R (R u68 (R Z189 u67 67) 68) u76 76) u100 100)⟩,⟨Z1210,Z6930,Z1210,Z1210⟩,(R u126 Z2377 126),Z3649⟩,⟨⟨Z436,(R (R Z5378 u53 53) u117 117),Z436,Z436⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z7238 u28 28),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,Z2632,(R Z4019 u76 76)⟩,⟨⟨Z683,(R (R (R Z5639 u50 50) u53 53) u117 117),Z683,Z683⟩,⟨Z1756,(R Z7595 u28 28),Z1756,Z1756⟩,Z3018,(R (R (R Z4679 u50 50) u53 53) u117 117)⟩,⟨⟨(R Z940 u20 20),(R (R Z5813 u53 53) u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,(R Z2078 u100 100),Z3337,(R (R Z4870 u50 50) u76 76)⟩⟩,⟨⟨⟨Z289,(R Z5212 u22 22),Z289,Z289⟩,⟨(R u121 Z1277 121),Z7003,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2413,Z3722⟩,⟨⟨Z485,(R (R Z5414 u53 53) u117 117),Z485,Z485⟩,⟨(R Z1579 u29 29),(R Z7302 u80 80),(R Z1579 u29 29),(R Z1579 u29 29)⟩,(R u56 Z2683 56),(R Z4191 u22 22)⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5683 u53 53) u100 100) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1824,(R Z7746 u28 28),Z1824,Z1824⟩,(R u121 Z3057 121),(R (R (R Z4747 u53 53) u76 76) u117 117)⟩,⟨⟨(R u84 (R u68 Z1008 68) 84),(R (R (R Z5853 u50 50) u53 53) u117 117),(R u84 (R u68 Z1008 68) 84),(R u84 (R u68 Z1008 68) 84)⟩,(R u121 Z2128 121),Z3433,(R (R (R Z4900 u53 53) u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4959,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1127 u118 118),(R Z6534 u28 28),(R Z1127 u118 118),(R Z1127 u118 118)⟩,(R u108 Z2219 108),Z3505⟩,⟨⟨(R u71 Z332 71),(R Z5287 u22 22),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1379,Z7090,Z1379,Z1379⟩,Z2463,Z3841⟩,⟨⟨(R (R Z544 u67 67) u76 76),Z5481,(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z7446 u28 28) u80 80) u99 99),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u56 (R u54 Z2881 54) 56),Z4335⟩,⟨⟨(R u1 Z821 1),(R (R (R Z5734 u38 38) u53 53) u117 117),(R u1 Z821 1),(R u1 Z821 1)⟩,(R Z1971 u118 118),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R (R Z4807 u50 50) u76 76)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z5015 u50 50),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u71 Z1167 71),(R Z6894 u99 99),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R Z2316 u46 46) u61 61),Z3615⟩,⟨⟨(R u1 Z389 1),Z5347,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1443 u76 76),(R Z7156 u99 99),(R Z1443 u76 76),(R Z1443 u76 76)⟩,(R Z2556 u117 117),Z3884⟩,⟨⟨(R u93 Z644 93),(R (R Z5613 u53 53) u117 117),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u65 Z1695 65),(R Z7523 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u121 Z2953 121),Z4559⟩,⟨⟨(R u84 Z901 84),(R (R Z5779 u53 53) u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,(R u71 Z2013 71),(R u126 Z3291 126),(R (R (R Z4853 u38 38) u50 50) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5041,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1225 84),(R (R Z6939 u80 80) u99 99),(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R u126 Z2386 126),Z3665⟩,⟨⟨Z452,(R (R Z5386 u53 53) u117 117),Z452,Z452⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z7252 u28 28),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,Z2643,Z4059⟩,⟨⟨(R Z700 u80 80),Z5646,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R Z1760 u100 100),Z7681,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u57 Z3022 57),(R (R Z4715 u53 53) u117 117)⟩,⟨⟨(R u84 Z952 84),(R (R (R Z5824 u50 50) u53 53) u117 117),(R u84 Z952 84),(R u84 Z952 84)⟩,Z2083,Z3375,(R Z4878 u76 76)⟩⟩,⟨⟨⟨Z293,(R (R (R Z5218 u22 22) u53 53) u117 117),Z293,Z293⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z7043 u28 28),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,Z2430,Z3741⟩,⟨⟨(R Z489 u76 76),(R Z5449 u100 100),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u93 Z1583 93),(R (R Z7401 u28 28) u80 80),(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u84 Z2701 84),(R Z4219 u22 22)⟩,⟨⟨(R u71 Z748 71),(R (R (R (R Z5694 u50 50) u53 53) u100 100) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1871,(R (R Z7752 u28 28) u99 99),Z1871,Z1871⟩,Z3071,(R (R Z4771 u22 22) u76 76)⟩,⟨⟨(R u84 (R u68 Z1012 68) 84),(R (R (R Z5859 u50 50) u53 53) u117 117),(R u84 (R u68 Z1012 68) 84),(R u84 (R u68 Z1012 68) 84)⟩,(R (R Z2161 u46 46) u58 58),Z3443,(R Z4927 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4985 u50 50),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1135 7),(R Z6562 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R Z2241 u99 99),Z3547⟩,⟨⟨(R u7 Z337 7),(R (R (R (R Z5299 u22 22) u50 50) u53 53) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1389,Z7105,Z1389,Z1389⟩,(R u108 Z2481 108),Z3860⟩,⟨⟨Z599,(R (R Z5490 u53 53) u117 117),Z599,Z599⟩,⟨Z1641,(R (R Z7452 u28 28) u80 80),Z1641,Z1641⟩,(R u56 (R u54 Z2890 54) 56),Z4431⟩,⟨⟨(R u65 Z845 65),(R (R Z5741 u38 38) u50 50),(R u65 Z845 65),(R u65 Z845 65)⟩,(R Z1976 u118 118),(R (R Z3233 u61 61) u64 64),(R Z4830 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5020,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1174 71),(R Z6907 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R Z2321 u61 61),Z3620⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5359 u53 53) u100 100) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u93 Z1484 93),Z7170,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R Z2608 u118 118),(R Z3976 u76 76)⟩,⟨⟨Z654,Z5625,Z654,Z654⟩,⟨Z1712,(R Z7568 u28 28),Z1712,Z1712⟩,(R u121 Z2961 121),Z4595⟩,⟨⟨(R u84 Z906 84),(R (R Z5792 u53 53) u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,Z2030,(R u126 Z3303 126),(R Z4861 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5046 u50 50),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u57 Z1244 57),(R Z6972 u28 28),(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R u126 Z2393 126),Z3707⟩,⟨⟨Z459,(R Z5397 u50 50),Z459,Z459⟩,⟨(R u126 Z1544 126),Z7270,(R u126 Z1544 126),(R u126 Z1544 126)⟩,Z2661,Z4083⟩,⟨⟨(R Z704 u80 80),(R (R Z5661 u38 38) u100 100),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1771,(R Z7695 u28 28),Z1771,Z1771⟩,(R u57 Z3032 57),(R Z4736 u76 76)⟩,⟨⟨(R u84 (R u68 Z999 68) 84),(R (R Z5834 u53 53) u117 117),(R u84 (R u68 Z999 68) 84),(R u84 (R u68 Z999 68) 84)⟩,(R u121 Z2112 121),Z3385,(R (R (R Z4885 u53 53) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R (R (R Z5254 u22 22) u53 53) u100 100) u117 117),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1336,Z7060,Z1336,Z1336⟩,Z2438,Z3758⟩,⟨⟨Z493,(R (R (R Z5460 u38 38) u53 53) u117 117),Z493,Z493⟩,⟨(R u93 Z1590 93),(R (R Z7413 u28 28) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u56 Z2830 56),Z4263⟩,⟨⟨Z764,(R (R (R Z5703 u53 53) u100 100) u117 117),Z764,Z764⟩,⟨Z1899,(R Z7762 u28 28),Z1899,Z1899⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R Z4778 u22 22) u50 50) u76 76)⟩,⟨⟨(R u84 (R u68 Z1016 68) 84),(R (R Z5871 u53 53) u117 117),(R u84 (R u68 Z1016 68) 84),(R u84 (R u68 Z1016 68) 84)⟩,(R u108 Z2166 108),Z3452,(R (R (R Z4933 u22 22) u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4992 u100 100),Z35,Z35⟩,⟨(R u7 Z1143 7),Z6710,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u108 Z2280 108),Z3569⟩,⟨⟨(R u7 Z344 7),(R (R (R Z5308 u22 22) u53 53) u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1393,(R Z7128 u28 28),Z1393,Z1393⟩,(R u108 Z2497 108),Z3864⟩,⟨⟨Z626,(R (R Z5499 u53 53) u117 117),Z626,Z626⟩,⟨(R Z1656 u80 80),(R (R Z7469 u80 80) u99 99),(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R (R u56 Z2903 56) u64 64),(R (R Z4455 u53 53) u117 117)⟩,⟨⟨(R u65 Z856 65),Z5753,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u7 Z1987 7),Z3247,(R Z4837 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5025 u53 53) u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u56 Z1191 56),Z6924,(R u56 Z1191 56),(R u56 Z1191 56)⟩,(R Z2344 u125 125),Z3642⟩,⟨⟨(R u65 Z427 65),Z5373,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R u93 Z1495 93) u125 125),(R (R Z7192 u28 28) u80 80),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,Z2613,(R (R Z4007 u38 38) u76 76)⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5633,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1743,(R (R Z7590 u28 28) u99 99),Z1743,Z1743⟩,(R u126 (R u121 Z2992 121) 126),Z4647⟩,⟨⟨Z910,(R (R (R Z5803 u50 50) u53 53) u117 117),Z910,Z910⟩,(R Z2052 u38 38),Z3323,(R Z4866 u76 76)⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),(R Z5198 u22 22),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u121 Z1270 121),(R (R Z6994 u28 28) u99 99),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2404,Z3715⟩,⟨⟨Z473,(R Z5406 u50 50),Z473,Z473⟩,⟨Z1560,Z7292,Z1560,Z1560⟩,(R Z2665 u99 99),Z4095⟩,⟨⟨(R u7 Z714 7),(R Z5673 u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1788,(R Z7739 u28 28),Z1788,Z1788⟩,(R u121 Z3047 121),(R Z4742 u76 76)⟩,⟨⟨(R u84 (R u68 Z1004 68) 84),(R (R Z5843 u53 53) u117 117),(R u84 (R u68 Z1004 68) 84),(R u84 (R u68 Z1004 68) 84)⟩,(R u121 Z2121 121),Z3422,(R (R Z4892 u50 50) u76 76)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z5269 u22 22),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1358,(R (R Z7072 u28 28) u80 80),Z1358,Z1358⟩,Z2446,Z3763⟩,⟨⟨Z514,Z5468,Z514,Z514⟩,⟨(R u93 Z1595 93),(R Z7420 u80 80),(R u93 Z1595 93),(R u93 Z1595 93)⟩,Z2869,Z4276⟩,⟨⟨Z774,(R Z5709 u38 38),Z774,Z774⟩,⟨(R Z1921 u117 117),Z7789,(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R u108 Z3117 108),(R Z4790 u76 76)⟩,⟨⟨(R u93 Z1054 93),Z6126,(R u93 Z1054 93),(R u93 Z1054 93)⟩,Z2187,Z3469,Z4944⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20561 ok20561)
