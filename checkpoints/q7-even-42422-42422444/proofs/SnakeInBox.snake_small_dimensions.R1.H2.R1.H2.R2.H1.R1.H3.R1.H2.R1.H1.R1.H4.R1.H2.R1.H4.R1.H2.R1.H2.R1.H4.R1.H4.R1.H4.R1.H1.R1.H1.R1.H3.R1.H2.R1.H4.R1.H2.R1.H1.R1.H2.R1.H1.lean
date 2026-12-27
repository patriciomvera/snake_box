import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s33235 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3457387) (lf 7453178234893030866952) (lf 155653)) (node (lf 15100813471) (lf 123153758814219) (lf 15100813471) (lf 15100813471)) (node (lf 55530505183301) (lf 8412634130898297126964) (lf 55530505183301) (lf 55530505183301)) (node (lf 108203214755541699262988326) (lf 9150593979034708475980) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 221195) (lf 918828891043889196) (lf 7453250294686092181516) (lf 221195)) (node (lf 11208532105) (lf 1026906483658801180) (lf 11208532105) (lf 11208532105)) (node (lf 99739700883462732043010058) (lf 900819989488533558) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 17181769904) (lf 8486529217773582450784) (lf 17181769904) (lf 17181769904))) (node (node (lf 10403111059) (lf 1116992772475125814) (lf 87971265249306) (lf 10403111059)) (node (lf 385063) (lf 8412526040109193527340) (lf 385063) (lf 385063)) (node (lf 9003002017000365523092) (lf 981901273039798330) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1153058959936684220) (lf 1130500273559961622) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 50031738724379) (lf 1026930675263766600) (lf 111062486171696) (lf 50031738724379)) (node (lf 136901614297269) (lf 8486466138791496826924) (lf 136901614297269) (lf 136901614297269)) (node (lf 69825498701915) (lf 8412679173491640680512) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195179) (lf 1130534359763107882) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1597575) (lf 3187075) (lf 6494019600652427411464) (lf 1597575)) (node (lf 11208532131) (lf 126452293746699) (lf 11208532131) (lf 11208532131)) (node (lf 117111747289221) (lf 963869284760207412) (lf 117111747289221) (lf 117111747289221)) (node (lf 66527500738633) (lf 963886876946251860) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 112710479093893) (lf 1116987273641295883) (lf 7453178241490100633620) (lf 112710479093893)) (node (lf 15637815433) (lf 7527172387765978988572) (lf 15637815433) (lf 15637815433)) (node (lf 121509793800333) (lf 963870384271835190) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023603) (lf 136347898544234) (lf 2023603) (lf 2023603))) (node (node (lf 99516339626131) (lf 117653516009483) (lf 8191102054232423186464) (lf 99516339626131)) (node (lf 1450159) (lf 819749698637578284) (lf 1450159) (lf 1450159)) (node (lf 9076798001593970114710) (lf 1035947767908483130) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3514795) (lf 1130511268944838682) (lf 3514795) (lf 3514795))) (node (node (lf 18143888236557) (lf 963886877550231636) (lf 1071978769453793374) (lf 18143888236557)) (node (lf 3959840811) (lf 1035922479409578028) (lf 3959840811) (lf 3959840811)) (node (lf 1008928926440472734) (lf 8486529200181396406336) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3473723) (lf 138004682702958) (lf 3473723) (lf 3473723)))) (node (node (node (lf 2483200005) (lf 819740897712504843) (lf 7453376393276635529224) (lf 2483200005)) (node (lf 11611185315) (lf 8264916049926136627228) (lf 11611185315) (lf 11611185315)) (node (lf 98531217785703672605851654) (lf 1035926877456089140) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2040041) (lf 1117009263874359380) (lf 2040041) (lf 2040041))) (node (node (lf 1695889) (lf 981883684142137396) (lf 108861583835156) (lf 1695889)) (node (lf 96218878664867) (lf 8043744272225569259548) (lf 96218878664867) (lf 96218878664867)) (node (lf 16040714443) (lf 9150620988537844842550) (lf 16040714443) (lf 16040714443)) (node (lf 8121147447) (lf 1130534357481406472) (lf 8121147447) (lf 8121147447))) (node (node (lf 10256777031044682629126) (lf 8456192011) (lf 107763145932836) (lf 10256777031044682629126)) (node (lf 3691405347) (lf 8265006130714777223212) (lf 3691405347) (lf 3691405347)) (node (lf 16711950537) (lf 136347495776314) (lf 16711950537) (lf 16711950537)) (node (lf 3260687) (lf 1130531060557086752) (lf 3260687) (lf 3260687))) (node (node (lf 8117414157133615939724) (lf 1008923973335646294) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 3959873583) (lf 900818886352912436) (lf 3959873583) (lf 3959873583)) (node (lf 6913024035) (lf 8486457146985404858440) (lf 6913024035) (lf 6913024035)) (node (lf 3457353) (lf 16846143582) (lf 3457353) (lf 3457353)))) (node (node (node (lf 581639) (lf 85769020735499) (lf 6125012663782550487052) (lf 581639)) (node (lf 1368103) (lf 7084369465202851627036) (lf 1368103) (lf 1368103)) (node (lf 57729259986953) (lf 100064014319670) (lf 57729259986953) (lf 57729259986953)) (node (lf 1957999) (lf 9150621006130030886998) (lf 1957999) (lf 1957999))) (node (node (lf 3288473609) (lf 864791188308672523) (lf 12349259798) (lf 3288473609)) (node (lf 95119232770189) (lf 1026906484061798428) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430134467) (lf 954873077803057210) (lf 14430134467) (lf 14430134467)) (node (lf 25233924214) (lf 1130491477332590612) (lf 25233924214) (lf 25233924214))) (node (node (lf 10805764233) (lf 105560230330375) (lf 122056931524646) (lf 10805764233)) (node (lf 9002857885867424645268) (lf 8043699245025388494892) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9224371956933029609626) (lf 8265060184905422045248) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3473693) (lf 1130511269750145062) (lf 3473693) (lf 3473693))) (node (node (lf 10671579287) (lf 1117012562409111563) (lf 10671579287) (lf 10671579287)) (node (lf 1597507) (lf 8265006135112823734324) (lf 1597507) (lf 1597507)) (node (lf 128108474425541) (lf 1117002666804592712) (lf 128108474425541) (lf 128108474425541)) (node (lf 3391835) (lf 5682263782215928414216) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 286731) (lf 3359091) (lf 87970057289736) (lf 286731)) (node (lf 15100813469) (lf 125353386131556) (lf 15100813469) (lf 15100813469)) (node (lf 112713432342723) (lf 8043735278220454035508) (lf 112713432342723) (lf 112713432342723)) (node (lf 135805726941383) (lf 9150611993433217990732) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1269899) (lf 963864884028997643) (lf 1044936278015803404) (lf 1269899)) (node (lf 15637815463) (lf 85770363158556) (lf 15637815463) (lf 15637815463)) (node (lf 120410416455883) (lf 8486421108292781178934) (lf 120410416455883) (lf 120410416455883)) (node (lf 811091) (lf 1035951068054077536) (lf 811091) (lf 811091))) (node (node (lf 1220629) (lf 105562176487482) (lf 8191120065332397817882) (lf 1220629)) (node (lf 11879702695) (lf 810742499382820908) (lf 11879702695) (lf 11879702695)) (node (lf 52232641372183) (lf 116555346772026) (lf 52232641372183) (lf 52232641372183)) (node (lf 17249018049) (lf 1130514567211335702) (lf 17249018049) (lf 17249018049))) (node (node (lf 85232590957989897410068490) (lf 1117002667811340360) (lf 1044942878038360132) (lf 85232590957989897410068490)) (node (lf 1515703) (lf 8412697176895033917484) (lf 1515703) (lf 1515703)) (node (lf 69825364451415) (lf 963875881829974080) (lf 69825364451415) (lf 69825364451415)) (node (lf 3211569) (lf 16443113520) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1335443) (lf 3383707) (lf 93467615510536) (lf 1335443)) (node (lf 11476983971) (lf 8456585223) (lf 11476983971) (lf 11476983971)) (node (lf 7822338331541218279556) (lf 981883681927544884) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638257893) (lf 9150566961834990714964) (lf 15638257893) (lf 15638257893))) (node (node (lf 7526974222789667537028) (lf 98959939239947) (lf 7231844334202947633172) (lf 7526974222789667537028)) (node (lf 1044931881714614408) (lf 900805694495195164) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 120960038027404) (lf 981884781439172662) (lf 120960038027404) (lf 120960038027404)) (node (lf 1859795) (lf 1130491476527284232) (lf 1859795) (lf 1859795))) (node (node (lf 12147990677) (lf 123154362794042) (lf 12349341728) (lf 12147990677)) (node (lf 1450157) (lf 954857684640153644) (lf 1450157) (lf 1450157)) (node (lf 15101255881) (lf 1026943867054456890) (lf 15101255881) (lf 15101255881)) (node (lf 3211529) (lf 1130525562596212762) (lf 3211529) (lf 3211529))) (node (node (lf 1279039888305635340) (lf 1008922873824018516) (lf 122058944790596) (lf 1279039888305635340)) (node (lf 12953559213) (lf 1116987274044571692) (lf 12953559213) (lf 12953559213)) (node (lf 193520556818464) (lf 1035933474525855808) (lf 193520556818464) (lf 193520556818464)) (node (lf 3277119) (lf 1130534361507938372) (lf 3277119) (lf 3277119)))) (node (node (node (lf 13221568645) (lf 864776894657298443) (lf 111059801817096) (lf 13221568645)) (node (lf 125906229436579) (lf 9150359765465805717532) (lf 125906229436579) (lf 125906229436579)) (node (lf 127007083520195) (lf 1116991672091082804) (lf 127007083520195) (lf 127007083520195)) (node (lf 7449960491) (lf 8412697199984778100822) (lf 7449960491) (lf 7449960491))) (node (node (lf 1302663) (lf 1035926877187244043) (lf 5903651740395191353366) (lf 1302663)) (node (lf 95668988559498) (lf 9150548916650155622428) (lf 95668988559498) (lf 95668988559498)) (node (lf 1071978770998051014) (lf 1116992771602710582) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7986798647) (lf 1130493675819008012) (lf 7986798647) (lf 7986798647))) (node (node (lf 10671546515) (lf 918839882200645643) (lf 8781415882289246978086) (lf 10671546515)) (node (lf 12282388643) (lf 9150449846254446313516) (lf 12282388643) (lf 12282388643)) (node (lf 1117015867253227720) (lf 7822320312737077985344) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 3293461) (lf 1130500274499485732) (lf 3293461) (lf 3293461))) (node (node (lf 2214846487) (lf 1035945568885194763) (lf 2214846487) (lf 2214846487)) (node (lf 11732417493144888000542) (lf 981883680853540916) (lf 11732417493144888000542) (lf 11732417493144888000542)) (node (lf 15504007363) (lf 8412679177889687191624) (lf 15504007363) (lf 15504007363)) (node (lf 3391821) (lf 1130534363252768862) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1630343) (lf 1116978478823964700) (lf 7305604284502109274124) (lf 1630343)) (node (lf 10847144907794593103878) (lf 8264961085922410414108) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1477237857281671176) (lf 7896071254737473241142) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 13503584176538181550126) (lf 8412724223781565628506) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 11879456909) (lf 918834388870463542) (lf 107762206408726) (lf 11879456909)) (node (lf 103915460010125) (lf 1035913684658733084) (lf 103915460010125) (lf 103915460010125)) (node (lf 1744981) (lf 1035937872303685690) (lf 1744981) (lf 1744981)) (node (lf 16712016057) (lf 138001058529300) (lf 16712016057) (lf 16712016057))) (node (node (lf 1515671) (lf 1116998269764829248) (lf 882806693443436586) (lf 1515671)) (node (lf 11437512780695877238806) (lf 918828889097732140) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14832853205) (lf 9150503900445091135552) (lf 14832853205) (lf 14832853205)) (node (lf 3211553) (lf 16845684774) (lf 3211553) (lf 3211553))) (node (node (lf 1318945) (lf 119856096591962) (lf 1318945) (lf 1318945)) (node (lf 13356277955) (lf 9150449850652492824628) (lf 13356277955) (lf 13356277955)) (node (lf 1099005867797004452) (lf 954875278302806092) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3277151) (lf 6051207670890045292552) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3252619) (lf 7453223270889304653832) (lf 77978150488493595035746308)) (node (lf 15101075617) (lf 125352782102535) (lf 15101075617) (lf 15101075617)) (node (lf 125907840311491) (lf 9150539922645040398388) (lf 125907840311491) (lf 125907840311491)) (node (lf 8781695141208057757862) (lf 1117004865827848268) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 24740152582149) (lf 1008900880973791243) (lf 5682272796012252938260) (lf 24740152582149)) (node (lf 12416589989) (lf 7896071240443822080028) (lf 12416589989) (lf 12416589989)) (node (lf 981897982156300426) (lf 8412670160794827784246) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2023669) (lf 9150621013826612281444) (lf 2023669) (lf 2023669))) (node (node (lf 46732801187861) (lf 109955995090955) (lf 1071957876719599642) (lf 46732801187861)) (node (lf 16040452263) (lf 7527091331768779194412) (lf 16040452263) (lf 16040452263)) (node (lf 12618104422856248573974) (lf 1008923970718318650) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3162371) (lf 1130531059885998102) (lf 3162371) (lf 3162371))) (node (node (lf 120407194820755) (lf 1026932871938015243) (lf 1044943977549987910) (lf 120407194820755)) (node (lf 12953526453) (lf 8486511174787770613804) (lf 12953526453) (lf 12953526453)) (node (lf 123710025195727) (lf 981890278997311552) (lf 123710025195727) (lf 123710025195727)) (node (lf 3391797) (lf 138001864130628) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1089541) (lf 100064618266635) (lf 882806691161735176) (lf 1089541)) (node (lf 8338730055520019054755) (lf 136348771008632) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8412670172896167501956) (lf 8486511179185817124916) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 16712016103) (lf 9150593983432754987092) (lf 16712016103) (lf 16712016103))) (node (node (lf 647185) (lf 900818890580885556) (lf 90169885884436) (lf 647185)) (node (lf 1400875) (lf 918820093004709916) (lf 1400875) (lf 1400875)) (node (lf 5302214727) (lf 8486511180285328752694) (lf 5302214727) (lf 5302214727)) (node (lf 2040053) (lf 1130500272620437512) (lf 2040053) (lf 2040053))) (node (node (lf 14295670933) (lf 126450682773515) (lf 8191246169420499304480) (lf 14295670933)) (node (lf 1450129) (lf 94565114003500) (lf 1450129) (lf 1450129)) (node (lf 1761481) (lf 123153758814266) (lf 1761481) (lf 1761481)) (node (lf 3178765) (lf 1130496975696117792) (lf 3178765) (lf 3178765))) (node (node (lf 103914654638235) (lf 1117009264881107028) (lf 127556637229126) (lf 103914654638235)) (node (lf 12684992669) (lf 7822239241346715402292) (lf 12684992669) (lf 12684992669)) (node (lf 17248821471) (lf 105561572851776) (lf 17248821471) (lf 17248821471)) (node (lf 3506497) (lf 1130525565549002822) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11074183301) (lf 963856091224653852) (lf 8781650052977196253192) (lf 11074183301)) (node (lf 12148056197) (lf 7084360458003596869660) (lf 12148056197) (lf 12148056197)) (node (lf 7896134315035445444742) (lf 954863182198292534) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 61030076604459) (lf 8412724221582542372950) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1695903) (lf 1116991671687872523) (lf 8560009908611962896406) (lf 1695903)) (node (lf 24741897609229) (lf 8486484144393913319452) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107619411) (lf 963875879145439290) (lf 6107619411) (lf 6107619411)) (node (lf 16712130743) (lf 138001058463756) (lf 16712130743) (lf 16712130743))) (node (node (lf 14429905047) (lf 954868679756480523) (lf 12349390886) (lf 14429905047)) (node (lf 169328347856932) (lf 8265042159511796252716) (lf 169328347856932) (lf 169328347856932)) (node (lf 1558297154224275482) (lf 8412616123096857378880) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3277079) (lf 1130514568150859812) (lf 3277079) (lf 3277079))) (node (node (lf 253979) (lf 1117010363385823243) (lf 253979) (lf 253979)) (node (lf 175926222913568) (lf 98963160514612) (lf 175926222913568) (lf 175926222913568)) (node (lf 7047258211) (lf 9150566955237920948296) (lf 7047258211) (lf 7047258211)) (node (lf 3490133) (lf 5903588682303826657288) (lf 3490133) (lf 3490133)))) (node (node (node (lf 9740205138888510980100) (lf 810742494416699403) (lf 828750301761896460) (lf 9740205138888510980100)) (node (lf 12282290339) (lf 9150404801462079504412) (lf 12282290339) (lf 12282290339)) (node (lf 13490512009) (lf 8486367065097252634678) (lf 13490512009) (lf 13490512009)) (node (lf 17248936169) (lf 1026940568922259546) (lf 17248936169) (lf 17248936169))) (node (node (lf 1204243) (lf 1008906381149601846) (lf 122055857782806) (lf 1204243)) (node (lf 846771849111306380) (lf 6715425585324827770924) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1531270608053633044) (lf 954875276826345530) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2056413) (lf 16845537300) (lf 2056413) (lf 2056413))) (node (node (lf 1515669) (lf 105561572507659) (lf 999900283755282474) (lf 1515669)) (node (lf 1107986675685277862) (lf 8043735273822407524396) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 15101305037) (lf 8265096213702441074752) (lf 15101305037) (lf 15101305037)) (node (lf 3195173) (lf 1130500274902138922) (lf 3195173) (lf 3195173))) (node (node (lf 53330676293649) (lf 1035951068658057312) (lf 53330676293649) (lf 53330676293649)) (node (lf 13624729795) (lf 8486403092794760036404) (lf 13624729795) (lf 13624729795)) (node (lf 1892455) (lf 8486466156383682871372) (lf 1892455) (lf 1892455)) (node (lf 3440993) (lf 82472499068936) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 7453232278088559411208) (lf 1335429)) (node (lf 2885984291) (lf 126453166194790) (lf 2885984291) (lf 2885984291)) (node (lf 125908377215173) (lf 8412679166894570913844) (lf 125908377215173) (lf 125908377215173)) (node (lf 1908841) (lf 8265105231896812109908) (lf 1908841) (lf 1908841))) (node (node (lf 81000834017446539126980612) (lf 1035922479140667403) (lf 6272586620770541846548) (lf 81000834017446539126980612)) (node (lf 15637880997) (lf 8486367050803601473564) (lf 15637880997) (lf 15637880997)) (node (lf 42336231399437) (lf 8043744286519220420662) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007219) (lf 1117018060370149476) (lf 2007219) (lf 2007219))) (node (node (lf 10182981059645083369476) (lf 116557292929082) (lf 828752502127362080) (lf 10182981059645083369476)) (node (lf 1369129474381430800) (lf 8412535047308448284716) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 14967038151) (lf 1117010363385823290) (lf 14967038151) (lf 14967038151)) (node (lf 3252619) (lf 1130494776270176282) (lf 3252619) (lf 3252619))) (node (node (lf 981870491076804746) (lf 1117004867103031372) (lf 14899675230) (lf 981870491076804746)) (node (lf 1581241) (lf 8486529189186280128556) (lf 1581241) (lf 1581241)) (node (lf 1008928926708973774) (lf 8486511185782886891584) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3522871) (lf 2056376) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630585349) (lf 774704900767711243) (lf 7305793433487435923464) (lf 4630585349)) (node (lf 55528894275589) (lf 7379472334386467536924) (lf 55528894275589) (lf 55528894275589)) (node (lf 47834058006599) (lf 8486529193584326639668) (lf 47834058006599) (lf 47834058006599)) (node (lf 1908965) (lf 9150611997831264501844) (lf 1908965) (lf 1908965))) (node (node (lf 1187979) (lf 954862082686615563) (lf 96766955749396) (lf 1187979)) (node (lf 90067113590792198824411146) (lf 8486457122796149047324) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731143) (lf 1026920777712959542) (lf 7449731143) (lf 7449731143)) (node (lf 2023543) (lf 16442785800) (lf 2023543) (lf 2023543))) (node (node (lf 7822230220957683957892) (lf 9329000506) (lf 828759099465662500) (lf 7822230220957683957892)) (node (lf 3959857203) (lf 7527136367765052981292) (lf 3959857203) (lf 3959857203)) (node (lf 1843413) (lf 125352782102586) (lf 1843413) (lf 1843413)) (node (lf 3293453) (lf 1130514567882424352) (lf 3293453) (lf 3293453))) (node (node (lf 103914654638221) (lf 116556688949259) (lf 103914654638221) (lf 103914654638221)) (node (lf 8523358267) (lf 8412535051706494795828) (lf 8523358267) (lf 8523358267)) (node (lf 1859683) (lf 918844282260521032) (lf 1859683) (lf 1859683)) (node (lf 3211591) (lf 16845979722) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1105927) (lf 1008892084880637963) (lf 7453151215494289850380) (lf 1105927)) (node (lf 125906229502117) (lf 810733701947621404) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486466157489704943750) (lf 1026920777309962294) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 876589) (lf 1026938369899003990) (lf 876589) (lf 876589))) (node (node (lf 1140957193) (lf 100059450884103) (lf 8191102048734865047574) (lf 1140957193)) (node (lf 3288702989) (lf 8412724189696705167388) (lf 3288702989) (lf 3288702989)) (node (lf 14698586323) (lf 1035933474257109050) (lf 14698586323) (lf 14698586323)) (node (lf 1117028512710705334) (lf 16845471756) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 10805764245) (lf 1026926274868150283) (lf 107763280150566) (lf 10805764245)) (node (lf 9002857885867424759972) (lf 9150485875051465343020) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122610245001371) (lf 900825487046672448) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244315) (lf 1130534359360454692) (lf 3244315) (lf 3244315))) (node (node (lf 778271) (lf 1008926169741606923) (lf 778271) (lf 778271)) (node (lf 1153027620096901280) (lf 7527136372163099492404) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 7047258149) (lf 9150611991234194735176) (lf 7047258149) (lf 7047258149)) (node (lf 3424599) (lf 7231754255613330292744) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13490069641) (lf 94561892663307) (lf 87970325725196) (lf 13490069641)) (node (lf 127005875364007) (lf 918820090991296540) (lf 127005875364007) (lf 127005875364007)) (node (lf 50032947060803) (lf 7822320307239519846454) (lf 50032947060803) (lf 50032947060803)) (node (lf 17181819112) (lf 1035947769519194202) (lf 17181819112) (lf 17181819112))) (node (node (lf 1812127763) (lf 1035927978913873974) (lf 828750302701420570) (lf 1812127763)) (node (lf 3288719399) (lf 7527082324569524437036) (lf 3288719399) (lf 3288719399)) (node (lf 14295916693) (lf 1026932871938015290) (lf 14295916693) (lf 14295916693)) (node (lf 2105533) (lf 1130491477466808342) (lf 2105533) (lf 2105533))) (node (node (lf 1515657) (lf 963880280480464968) (lf 8560199070791429079082) (lf 1515657)) (node (lf 1107986125593821334) (lf 9150539918246993887276) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14832738461) (lf 9150539929242110165056) (lf 14832738461) (lf 14832738461)) (node (lf 3211559) (lf 1130514568553513002) (lf 3211559) (lf 3211559))) (node (node (lf 10805829789) (lf 1117015861950873696) (lf 10805829789) (lf 10805829789)) (node (lf 15235375299) (lf 7822338320538517733428) (lf 15235375299) (lf 15235375299)) (node (lf 61029942616103) (lf 981896876067078220) (lf 61029942616103) (lf 61029942616103)) (node (lf 3391845) (lf 6125012661583527231496) (lf 3391845) (lf 3391845)))))) (node (node (node (node (node (lf 286725) (lf 3285391) (lf 84671522357256) (lf 286725)) (node (lf 123708011454623) (lf 123154631475296) (lf 123708011454623) (lf 123708011454623)) (node (lf 55531042054213) (lf 918833287144243252) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407277777095) (lf 1008918475173527628) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 352267) (lf 918828891312324652) (lf 96766418878476) (lf 352267)) (node (lf 15637733541) (lf 1035913683047759900) (lf 15637733541) (lf 15637733541)) (node (lf 99740291179273090748661770) (lf 7822338321638029361206) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 974947) (lf 1026943867457142880) (lf 974947) (lf 974947))) (node (node (lf 12013723795) (lf 100064618856502) (lf 828752501724708890) (lf 12013723795)) (node (lf 7449468967) (lf 8486313016404165951532) (lf 7449468967) (lf 7449468967)) (node (lf 1761367) (lf 1008922871206674490) (lf 1761367) (lf 1761367)) (node (lf 8523735135) (lf 138001058545686) (lf 8523735135) (lf 8523735135))) (node (node (lf 85231410240267290920763402) (lf 1026930672914726923) (lf 127555160834096) (lf 85231410240267290920763402)) (node (lf 12953526455) (lf 963864885371519020) (lf 12953526455) (lf 12953526455)) (node (lf 53332690034719) (lf 8486466149786613104704) (lf 53332690034719) (lf 53332690034719)) (node (lf 3244331) (lf 138001058758704) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1204363) (lf 3219847) (lf 828755799051681800) (lf 1204363)) (node (lf 11476967587) (lf 126453166358630) (lf 11476967587) (lf 11476967587)) (node (lf 125907840311429) (lf 8265123228703135580212) (lf 125907840311429) (lf 125907840311429)) (node (lf 15638257893) (lf 8265123246295321624660) (lf 15638257893) (lf 15638257893))) (node (node (lf 112711552835717) (lf 1116987274916986924) (lf 84672327663636) (lf 112711552835717)) (node (lf 15637880969) (lf 7822320292945868685340) (lf 15637880969) (lf 15637880969)) (node (lf 120960038027460) (lf 8265123229802647207990) (lf 120960038027460) (lf 120960038027460)) (node (lf 2056419) (lf 1130480481410842632) (lf 2056419) (lf 2056419))) (node (node (lf 117108525670547) (lf 119855827861562) (lf 828755800662294560) (lf 117108525670547)) (node (lf 12953460911) (lf 864785690750566444) (lf 12953460911) (lf 12953460911)) (node (lf 14430150857) (lf 119853881704506) (lf 14430150857) (lf 14430150857)) (node (lf 3547567) (lf 1130512368456482842) (lf 3547567) (lf 3547567))) (node (node (lf 15944730714125) (lf 963886874261880843) (lf 7453376426261984362564) (lf 15944730714125)) (node (lf 3959775259) (lf 9150620983040286703660) (lf 3959775259) (lf 3959775259)) (node (lf 1004422578034032798) (lf 1026926275271098432) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3506491) (lf 16443277380) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630683653) (lf 819740903416971292) (lf 108860778528776) (lf 4630683653)) (node (lf 12148056227) (lf 8412490002516081475612) (lf 12148056227) (lf 12148056227)) (node (lf 98531217821732469624815622) (lf 1035926878798266420) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1908937) (lf 116556689129556) (lf 1908937) (lf 1908937))) (node (node (lf 1302667) (lf 1008905281637974068) (lf 8191246162823429537812) (lf 1302667)) (node (lf 783720904639398026) (lf 8412679153700431380508) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14966972615) (lf 1035927978309894198) (lf 14966972615) (lf 14966972615)) (node (lf 8523800679) (lf 1130485979237498892) (lf 8523800679) (lf 8523800679))) (node (node (lf 10256777044238822162438) (lf 9329164346) (lf 127554355527716) (lf 10256777044238822162438)) (node (lf 12282405043) (lf 8412580083304722071596) (lf 12282405043) (lf 12282405043)) (node (lf 1843401) (lf 8456585274) (lf 1843401) (lf 1843401)) (node (lf 3293455) (lf 1130534359092019232) (lf 3293455) (lf 3293455))) (node (node (lf 8117414155484147122316) (lf 1008923970718318603) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8523309111) (lf 918833285130829876) (lf 8523309111) (lf 8523309111)) (node (lf 15504023779) (lf 954873079279550536) (lf 15504023779) (lf 15504023779)) (node (lf 3162443) (lf 16443572328) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1122439) (lf 85771235967004) (lf 6272586616372495335436) (lf 1122439)) (node (lf 30239724199971) (lf 7379517370382741323804) (lf 30239724199971) (lf 30239724199971)) (node (lf 57729259970569) (lf 7379562420672666271798) (lf 57729259970569) (lf 57729259970569)) (node (lf 69826438324327) (lf 1035945570495938646) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 3288604689) (lf 864791193341919286) (lf 999900282413105174) (lf 3288604689)) (node (lf 103915460059277) (lf 9150611967044938924060) (lf 103915460059277) (lf 103915460059277)) (node (lf 14430134419) (lf 963880277192015930) (lf 14430134419) (lf 14430134419)) (node (lf 25233924200) (lf 1130494775867523092) (lf 25233924200) (lf 25233924200))) (node (node (lf 12416458903) (lf 105562176831552) (lf 127554489745446) (lf 12416458903)) (node (lf 1499191) (lf 8265060173910305767468) (lf 1499191) (lf 1499191)) (node (lf 9224362949183415074970) (lf 8412634137495366893632) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3490077) (lf 1130512369261789222) (lf 3490077) (lf 3490077))) (node (node (lf 14966579355) (lf 1117012563684425818) (lf 14966579355) (lf 14966579355)) (node (lf 4765294659) (lf 8412580087702768582708) (lf 4765294659) (lf 4765294659)) (node (lf 125909316706469) (lf 109959619362888) (lf 125909316706469) (lf 125909316706469)) (node (lf 3440987) (lf 5903624711100845686792) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 286739) (lf 3391859) (lf 8191075019440519381000) (lf 286739)) (node (lf 123705863938193) (lf 125353654567012) (lf 123705863938193) (lf 123705863938193)) (node (lf 117111478853827) (lf 8265096207105371308084) (lf 117111478853827) (lf 117111478853827)) (node (lf 131407143297191) (lf 1026932873683042380) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1400971) (lf 963864887586111532) (lf 107761535320076) (lf 1400971)) (node (lf 12416508041) (lf 7379562406379015110684) (lf 12416508041) (lf 12416508041)) (node (lf 120410282221763) (lf 918834386655871030) (lf 120410282221763) (lf 120410282221763)) (node (lf 811059) (lf 123153758896224) (lf 811059) (lf 811059))) (node (node (lf 29139004465171) (lf 105557411708939) (lf 12349292570) (lf 29139004465171)) (node (lf 16040468655) (lf 819749694074175532) (lf 16040468655) (lf 16040468655)) (node (lf 12618104422856248672326) (lf 1117009263874179130) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2105569) (lf 16442900502) (lf 2105569) (lf 2105569))) (node (node (lf 87421711769747) (lf 1117002668079775816) (lf 909835988728627270) (lf 87421711769747)) (node (lf 16711622839) (lf 981879283881033772) (lf 16711622839) (lf 16711622839)) (node (lf 69825364418639) (lf 8265123235300205346880) (lf 69825364418639) (lf 69825364418639)) (node (lf 3244337) (lf 16845766704) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597587) (lf 3408255) (lf 8191120055436793167880) (lf 1597587)) (node (lf 15235080355) (lf 8456585227) (lf 15235080355) (lf 15235080355)) (node (lf 8412634141899923931268) (lf 9150566944242804670516) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16712016103) (lf 981901275455766612) (lf 16712016103) (lf 16712016103))) (node (node (lf 7527046280383705464964) (lf 98965375107124) (lf 7305631310497920057364) (lf 7527046280383705464964)) (node (lf 1044936279761125512) (lf 9150485866255372320796) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 990904631520952460) (lf 9150566945342316298294) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1859763) (lf 1130493675550572552) (lf 1859763) (lf 1859763))) (node (node (lf 14295474325) (lf 125351036928011) (lf 1044936279357980704) (lf 14295474325)) (node (lf 12953460909) (lf 981879282807029804) (lf 12953460909) (lf 12953460909)) (node (lf 16711950551) (lf 1035951066443415610) (lf 16711950551) (lf 16711950551)) (node (lf 3227913) (lf 1130534358689366042) (lf 3227913) (lf 3227913))) (node (node (lf 1279038238836817932) (lf 1026937269984591883) (lf 127556503011396) (lf 1279038238836817932)) (node (lf 12953559197) (lf 819754092120686644) (lf 12953559197) (lf 12953559197)) (node (lf 193520556818464) (lf 9150620994035402981440) (lf 193520556818464) (lf 193520556818464)) (node (lf 3350935) (lf 1130514570432561222) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000375941) (lf 900805696441352220) (lf 8191264170624869285896) (lf 10000375941)) (node (lf 12148121765) (lf 774704906270769180) (lf 12148121765) (lf 12148121765)) (node (lf 127007486189767) (lf 864791188308705334) (lf 127007486189767) (lf 127007486189767)) (node (lf 7181459531) (lf 981902373625217110) (lf 7181459531) (lf 7181459531))) (node (node (lf 1433735) (lf 98965107064884) (lf 828747003898052630) (lf 1433735)) (node (lf 1417261) (lf 963856090620674076) (lf 1417261) (lf 1417261)) (node (lf 1728595) (lf 900825483422728250) (lf 1728595) (lf 1728595)) (node (lf 7986667575) (lf 1130494775330652172) (lf 7986667575) (lf 7986667575))) (node (node (lf 12282159251) (lf 918839886428602432) (lf 96768163708966) (lf 12282159251)) (node (lf 12282388627) (lf 864785694911365164) (lf 12282388627) (lf 12282388627)) (node (lf 1794139) (lf 7896107289032050409536) (lf 1794139) (lf 1794139)) (node (lf 3162391) (lf 138001058660388) (lf 3162391) (lf 3162391))) (node (node (lf 270367) (lf 1035945571368353878) (lf 270367) (lf 270367)) (node (lf 11732696719620319854622) (lf 1008905279020417076) (lf 11732696719620319854622) (lf 11732696719620319854622)) (node (lf 15504007331) (lf 8486466154184659615816) (lf 15504007331) (lf 15504007331)) (node (lf 3375445) (lf 1130534363923857512) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1122313) (lf 85770967695388) (lf 7453178237092054122508) (lf 1122313)) (node (lf 10847144912192639614982) (lf 8412535038512355262492) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13490512069) (lf 8043645207327418089526) (lf 13490512069) (lf 13490512069)) (node (lf 16040911055) (lf 1008926170412744794) (lf 16040911055) (lf 16040911055))) (node (node (lf 11879456905) (lf 954863185621057590) (lf 108861718052886) (lf 11879456905)) (node (lf 846773498580123812) (lf 1116978477548781596) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 46734814781461) (lf 109958276907066) (lf 46734814781461) (lf 46734814781461)) (node (lf 9445854497302812360888) (lf 1130512368053829652) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12416458901) (lf 1116998268757737483) (lf 891813892698193962) (lf 12416458901)) (node (lf 100617327796375) (lf 9150503889449974857772) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832853197) (lf 918839885556187200) (lf 14832853197) (lf 14832853197)) (node (lf 3244321) (lf 1130525563401519142) (lf 3244321) (lf 3244321))) (node (node (lf 53328528793629) (lf 1026943869403299936) (lf 53328528793629) (lf 53328528793629)) (node (lf 13624713411) (lf 864790092957876276) (lf 13624713411) (lf 13624713411)) (node (lf 9003056068993060733092) (lf 9150539935839179931724) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3318163) (lf 828744803935240200) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1106053) (lf 3375481) (lf 90169080578056) (lf 1106053)) (node (lf 8265006124671624773776) (lf 125352782102539) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 125908377182403) (lf 954862085505450036) (lf 125908377182403) (lf 125908377182403)) (node (lf 9076843046387410583718) (lf 112158642618444) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 42334217805837) (lf 1008900883859898412) (lf 82473304375316) (lf 42334217805837)) (node (lf 11879620745) (lf 8043645193033766928412) (lf 11879620745) (lf 11879620745)) (node (lf 981896882577490058) (lf 8486457137089800208438) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2056437) (lf 1035953267077333092) (lf 2056437) (lf 2056437))) (node (node (lf 46732801122309) (lf 109960491499578) (lf 107762474844186) (lf 46732801122309)) (node (lf 1450033) (lf 7822239236948668891180) (lf 1450033) (lf 1450033)) (node (lf 14967038163) (lf 1026938369496236090) (lf 14967038163) (lf 14967038163)) (node (lf 3187075) (lf 1130534358420930582) (lf 3187075) (lf 3187075))) (node (node (lf 711654513434574986) (lf 1035940071326973963) (lf 13557497930) (lf 711654513434574986)) (node (lf 136902151184565) (lf 1008900881645305900) (lf 136902151184565) (lf 136902151184565)) (node (lf 123710025195679) (lf 9150566950839874437184) (lf 123710025195679) (lf 123710025195679)) (node (lf 3424565) (lf 138001998348358) (lf 3424565) (lf 3424565)))) (node (node (node (lf 872488965) (lf 105562176487435) (lf 891813890416492552) (lf 872488965)) (node (lf 1351717) (lf 6715389547731715719196) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 1008905279691817012) (lf 1630279) (lf 1630279)) (node (lf 15638257865) (lf 1008922873220038740) (lf 15638257865) (lf 15638257865))) (node (node (lf 385055) (lf 900818886352863243) (lf 91269397528596) (lf 385055)) (node (lf 32438747504683) (lf 9150503880653881835548) (lf 32438747504683) (lf 32438747504683)) (node (lf 6375989323) (lf 1008906379203444790) (lf 6375989323) (lf 6375989323)) (node (lf 2007269) (lf 138001058430984) (lf 2007269) (lf 2007269))) (node (node (lf 117108525670533) (lf 126453166161978) (lf 111061412429856) (lf 117108525670533)) (node (lf 12953460881) (lf 1116987273641410604) (lf 12953460881) (lf 12953460881)) (node (lf 2040023) (lf 1035953265466703930) (lf 2040023) (lf 2040023)) (node (lf 3195149) (lf 1130500274231050272) (lf 3195149) (lf 3195149))) (node (node (lf 86322065875085) (lf 1117009263874179083) (lf 127556905664586) (lf 86322065875085)) (node (lf 864795044384964764) (lf 7896026217641687826484) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 15101321377) (lf 1116998269160849472) (lf 15101321377) (lf 15101321377)) (node (lf 3522881) (lf 1130531063107223622) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221666949) (lf 963856087935844363) (lf 6272559594774731063308) (lf 13221666949)) (node (lf 15369412773) (lf 7527082315773431414812) (lf 15369412773) (lf 15369412773)) (node (lf 8486430125394151096454) (lf 963870381587251254) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13355938164155175485482) (lf 9150593984532266614870) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1695919) (lf 98964502642695) (lf 90170020102166) (lf 1695919)) (node (lf 3020251173) (lf 981870487788011548) (lf 3020251173) (lf 3020251173)) (node (lf 5839151171) (lf 981890277923356730) (lf 5839151171) (lf 5839151171)) (node (lf 16577781975) (lf 1130512367516958732) (lf 16577781975) (lf 16577781975))) (node (node (lf 118209782145171) (lf 963875882433953856) (lf 999900283486847014) (lf 118209782145171)) (node (lf 169328347856916) (lf 8412616112101741101100) (lf 169328347856916) (lf 169328347856916)) (node (lf 1558297154224209946) (lf 8486403099391829803072) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3293463) (lf 16443015204) (lf 3293463) (lf 3293463))) (node (node (lf 6375596059) (lf 1117010364661170262) (lf 6375596059) (lf 6375596059)) (node (lf 106115288670369) (lf 1116991671687921716) (lf 106115288670369) (lf 106115288670369)) (node (lf 6778806309) (lf 981894678385999944) (lf 6778806309) (lf 6778806309)) (node (lf 3539285) (lf 6051162634893771505672) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1188989884648439812) (lf 810742500255236140) (lf 7231844329804901122060) (lf 1188989884648439812)) (node (lf 12282355879) (lf 819740902544556060) (lf 12282355879) (lf 12282355879)) (node (lf 15638012101) (lf 864791191127326774) (lf 15638012101) (lf 15638012101)) (node (lf 16040927409) (lf 9150612001129799385178) (lf 16040927409) (lf 16040927409))) (node (node (lf 1543675923) (lf 1008906378532012043) (lf 127553416003606) (lf 1543675923)) (node (lf 846773498580074636) (lf 810742494819418156) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1531270608053633044) (lf 963882476215304250) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2056381) (lf 1130525562193559572) (lf 2056381) (lf 2056381))) (node (node (lf 12416458889) (lf 105562445430848) (lf 1044936280029069354) (lf 12416458889)) (node (lf 1107986675685277846) (lf 8265096202707324796972) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 15101304989) (lf 8412670166292385923136) (lf 15101304989) (lf 15101304989)) (node (lf 3227941) (lf 138001058709546) (lf 3227941) (lf 3227941))) (node (node (lf 10625612834976808796176) (lf 1035951066443415563) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 14161600707) (lf 900818888634728500) (lf 14161600707) (lf 14161600707)) (node (lf 61029942616163) (lf 963882477557563468) (lf 61029942616163) (lf 61029942616163)) (node (lf 3490145) (lf 8191029983444245594120) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1597573) (lf 3473785) (lf 91268592222216) (lf 1597573)) (node (lf 2886000675) (lf 1117019159478976523) (lf 2886000675) (lf 2886000675)) (node (lf 117111478853765) (lf 8486466143189543338036) (lf 117111478853765) (lf 117111478853765)) (node (lf 66527500755045) (lf 8486466160781729382484) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 95118293082253) (lf 1035922481624170540) (lf 828747003763834900) (lf 95118293082253)) (node (lf 15637717129) (lf 864776897476165660) (lf 15637717129) (lf 15637717129)) (node (lf 5167996941) (lf 8412679167994082541622) (lf 5167996941) (lf 5167996941)) (node (lf 2056439) (lf 1117019159479009382) (lf 2056439) (lf 2056439))) (node (node (lf 10537312403) (lf 116553870163979) (lf 90170691190816) (lf 10537312403)) (node (lf 11879702701) (lf 8486322023603420708908) (lf 11879702701) (lf 11879702701)) (node (lf 16577716439) (lf 117656200593466) (lf 16577716439) (lf 16577716439)) (node (lf 3260675) (lf 1130496975293464602) (lf 3260675) (lf 3260675))) (node (node (lf 981871590588432522) (lf 112158642372615) (lf 15570763880) (lf 981871590588432522)) (node (lf 16711688377) (lf 1026915280154820652) (lf 16711688377) (lf 16711688377)) (node (lf 8265145767599913156766) (lf 1008911876761583680) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3359035) (lf 138003608961118) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1409392645) (lf 774704907143184412) (lf 7453367386077380771848) (lf 1409392645)) (node (lf 10773132750418740527108) (lf 7527046286976412385308) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 56630151028807) (lf 1026919678201331764) (lf 56630151028807) (lf 56630151028807)) (node (lf 16712016101) (lf 1026937271729553492) (lf 16712016101) (lf 16712016101))) (node (node (lf 1187975) (lf 963869285364187188) (lf 12349243412) (lf 1187975)) (node (lf 90068884478223274941366282) (lf 954848890023739420) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449862223) (lf 9150611981338590085174) (lf 7449862223) (lf 7449862223)) (node (lf 8523817079) (lf 16845438984) (lf 8523817079) (lf 8523817079))) (node (node (lf 1237015) (lf 136347495383051) (lf 96768029491236) (lf 1237015)) (node (lf 3557187619) (lf 7822284272944942678060) (lf 3557187619) (lf 3557187619)) (node (lf 16711852233) (lf 126450951569466) (lf 16711852233) (lf 16711852233)) (node (lf 3162383) (lf 16442982432) (lf 3162383) (lf 3162383))) (node (node (lf 6936696433977169445004) (lf 981902375571374166) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 4362526767) (lf 819754095341912116) (lf 4362526767) (lf 4362526767)) (node (lf 6913040483) (lf 9150503904843137646664) (lf 6913040483) (lf 6913040483)) (node (lf 3227975) (lf 1130525565817438282) (lf 3227975) (lf 3227975)))) (node (node (node (lf 73735) (lf 1026906483658555403) (lf 81373255860236) (lf 73735)) (node (lf 125905692565637) (lf 9150395794262824747036) (lf 125905692565637) (lf 125905692565637)) (node (lf 1646665) (lf 1035927976698921014) (lf 1646665) (lf 1646665)) (node (lf 827469) (lf 9150611998930776129622) (lf 827469) (lf 827469))) (node (node (lf 2214731789) (lf 100059450884107) (lf 93468555034646) (lf 2214731789)) (node (lf 3020201997) (lf 9150593952646429409308) (lf 3020201997) (lf 3020201997)) (node (lf 14295916739) (lf 105560230330426) (lf 14295916739) (lf 14295916739)) (node (lf 2039929) (lf 1130525561656688652) (lf 2039929) (lf 2039929))) (node (node (lf 10134659209) (lf 1026926277485690944) (lf 7453376409769309945894) (lf 10134659209)) (node (lf 9002857885867424759956) (lf 900814491930394668) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 120410684874907) (lf 7822338327135587500096) (lf 120410684874907) (lf 120410684874907)) (node (lf 3375389) (lf 1130496976098770982) (lf 3375389) (lf 3375389))) (node (node (lf 10805829787) (lf 1008926172627337306) (lf 10805829787) (lf 10805829787)) (node (lf 1153027620096835744) (lf 7822284277342989189172) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 57731139018789) (lf 1026930674659786824) (lf 57731139018789) (lf 57731139018789)) (node (lf 3473751) (lf 7453115184498247565320) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1646729) (lf 94567328596012) (lf 90169349013516) (lf 1646729)) (node (lf 8486322024707295297670) (lf 954848888547131420) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 58829979623499) (lf 8412616117599299239990) (lf 58829979623499) (lf 58829979623499)) (node (lf 140753462165680) (lf 1117012562409242714) (lf 140753462165680) (lf 140753462165680))) (node (node (lf 10134659219) (lf 1035927979182309430) (lf 7231844337501482516506) (lf 10134659219)) (node (lf 401455) (lf 7822230229749414133804) (lf 401455) (lf 401455)) (node (lf 14832804037) (lf 1035940071326974010) (lf 14832804037) (lf 14832804037)) (node (lf 2007261) (lf 1130493676490096662) (lf 2007261) (lf 2007261))) (node (node (lf 828750302433935496) (lf 963880280748900424) (lf 127554758180906) (lf 828750302433935496)) (node (lf 106115288719541) (lf 954857687458938924) (lf 106115288719541) (lf 106115288719541)) (node (lf 1826911) (lf 954868682575216704) (lf 1826911) (lf 1826911)) (node (lf 3227943) (lf 16845717546) (lf 3227943) (lf 3227943))) (node (node (lf 106113677910173) (lf 1117015860944044043) (lf 106113677910173) (lf 106113677910173)) (node (lf 1613893) (lf 7896125296833490157620) (lf 1613893) (lf 1613893)) (node (lf 57731273252903) (lf 981896877409255500) (lf 57731273252903) (lf 57731273252903)) (node (lf 3359079) (lf 828747002958528520) (lf 3359079) (lf 3359079)))))) (node (node (node (node (node (lf 548869) (lf 3309935) (lf 8191047997842755108872) (lf 548869)) (node (lf 10805813393) (lf 1035953265466703883) (lf 10805813393) (lf 10805813393)) (node (lf 55530236715013) (lf 9150503893848021368884) (lf 55530236715013) (lf 55530236715013)) (node (lf 131407277777063) (lf 8486529206778466173004) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 614411) (lf 954857684640038923) (lf 882806691430170636) (lf 614411)) (node (lf 12416589991) (lf 85769020981276) (lf 12416589991) (lf 12416589991)) (node (lf 99740291233317385788735498) (lf 7896125297933001785398) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974931) (lf 9150612004428334268512) (lf 974931) (lf 974931))) (node (node (lf 12013756563) (lf 100064014286859) (lf 91269800181786) (lf 12013756563)) (node (lf 909359) (lf 810742498040643628) (lf 909359) (lf 909359)) (node (lf 52232641470535) (lf 1026937269984591930) (lf 52232641470535) (lf 52232641470535)) (node (lf 1720444884563640414) (lf 1130511268676403222) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 85232590831888008332066826) (lf 109960223342664) (lf 891820490707484740) (lf 85232590831888008332066826)) (node (lf 12953526455) (lf 9150548925446248644652) (lf 12953526455) (lf 12953526455)) (node (lf 53332690001999) (lf 963875880487796800) (lf 53332690001999) (lf 53332690001999)) (node (lf 3260715) (lf 1130512369932877872) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1335435) (lf 3416479) (lf 7305676339897124077576) (lf 1335435)) (node (lf 12013838499) (lf 136347495776267) (lf 12013838499) (lf 12013838499)) (node (lf 125908377182341) (lf 8412697181293080428596) (lf 125908377182341) (lf 125908377182341)) (node (lf 136904835916005) (lf 8412697198885266473044) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 112711552966797) (lf 94566456066059) (lf 6272613642368306118676) (lf 112711552966797)) (node (lf 828759099600830600) (lf 8412616103305648078876) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 990904631520952460) (lf 8412697182392592056374) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2056403) (lf 1130485978969063432) (lf 2056403) (lf 2056403))) (node (node (lf 117110136283283) (lf 119852807700491) (lf 96767761055776) (lf 117110136283283)) (node (lf 12953460909) (lf 900814488306401324) (lf 12953460909) (lf 12953460909)) (node (lf 16711868629) (lf 1117012562409111610) (lf 16711868629) (lf 16711868629)) (node (lf 3383707) (lf 1130514567479771162) (lf 3383707) (lf 3383707))) (node (node (lf 18143888187405) (lf 963886877818667092) (lf 108864805060676) (lf 18143888187405)) (node (lf 1414162721943142426) (lf 1116987273641803820) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1843297) (lf 9150611986836148224064) (lf 1843297) (lf 1843297)) (node (lf 3522875) (lf 16845930564) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9463472261) (lf 85765799510027) (lf 8191246156226359771144) (lf 9463472261)) (node (lf 15369281699) (lf 8486276978811053899804) (lf 15369281699) (lf 15369281699)) (node (lf 98531217821735768226848774) (lf 1116991671688314932) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16712016073) (lf 1117009264277127252) (lf 16712016073) (lf 16712016073))) (node (node (lf 1433739) (lf 1026919677798285323) (lf 111060607123476) (lf 1433739)) (node (lf 95669055742090) (lf 8486466129995403804700) (lf 95669055742090) (lf 95669055742090)) (node (lf 16040714439) (lf 1116992771199942710) (lf 16040714439) (lf 16040714439)) (node (lf 8523800663) (lf 1130488178260787212) (lf 8523800663) (lf 8523800663))) (node (node (lf 10256777044239291965446) (lf 900825487650652224) (lf 828755801064947750) (lf 10256777044239291965446)) (node (lf 12148170915) (lf 8486367059599694495788) (lf 12148170915) (lf 12148170915)) (node (lf 2040033) (lf 136347898544186) (lf 2040033) (lf 2040033)) (node (lf 3178773) (lf 1130494776941264932) (lf 3178773) (lf 3178773))) (node (node (lf 8117414157133615890572) (lf 1008923973604081750) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8523276335) (lf 954862082686664756) (lf 8523276335) (lf 8523276335)) (node (lf 15369789635) (lf 9150539933640156676168) (lf 15369789635) (lf 15369789635)) (node (lf 3195211) (lf 16846225512) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1237127) (lf 1116978478555529244) (lf 828747003226963980) (lf 1237127)) (node (lf 56628540203047) (lf 7527091322972686172188) (lf 56628540203047) (lf 56628540203047)) (node (lf 1477237857281687620) (lf 7527136373262611120182) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 69826438324303) (lf 117656200757334) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 9731940489) (lf 900819990092513334) (lf 1044936278686892054) (lf 9731940489)) (node (lf 97318390243469) (lf 1026906485403975708) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698569923) (lf 1008916274136809530) (lf 14698569923) (lf 14698569923)) (node (lf 16712130793) (lf 1130496974890811412) (lf 16712130793) (lf 16712130793))) (node (node (lf 1319063) (lf 105560230330379) (lf 8560289140584953397286) (lf 1319063)) (node (lf 30239992635415) (lf 8412634126500250615852) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224371956382669815962) (lf 8486421113790339317824) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3522845) (lf 1130514568285077542) (lf 3522845) (lf 3522845))) (node (node (lf 14966579351) (lf 119855828156506) (lf 14966579351) (lf 14966579351)) (node (lf 5033746499) (lf 8486367063997741006900) (lf 5033746499) (lf 5033746499)) (node (lf 128108474179749) (lf 1117002667207360584) (lf 128108474179749) (lf 128108474179749)) (node (lf 3490139) (lf 81372987424776) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 548883) (lf 3424627) (lf 6272631650169745866760) (lf 548883)) (node (lf 123708011454621) (lf 1117018059967332363) (lf 123708011454621) (lf 123708011454621)) (node (lf 125907571876035) (lf 8412670159695316156468) (lf 125907571876035) (lf 125907571876035)) (node (lf 9076870068535266394310) (lf 1035940071595622476) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1663115) (lf 981879286095626284) (lf 122055186694156) (lf 1663115)) (node (lf 15637880999) (lf 7527136358968959959068) (lf 15637880999) (lf 15637880999)) (node (lf 8043708269824413548682) (lf 918834387998048310) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 679987) (lf 1117015861346893920) (lf 679987) (lf 679987))) (node (node (lf 46732801122323) (lf 105562444922938) (lf 999900282681540634) (lf 46732801122323)) (node (lf 11745452199) (lf 7084369473998944649260) (lf 11745452199) (lf 11745452199)) (node (lf 12618104422856248672278) (lf 116556688949306) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2105537) (lf 16845553686) (lf 2105537) (lf 2105537))) (node (node (lf 120407194837147) (lf 109960223506504) (lf 13289062470) (lf 120407194837147)) (node (lf 16711622839) (lf 9150566939844758159404) (lf 16711622839) (lf 16711622839)) (node (lf 105785658228184424664121374) (lf 8412697187890150195264) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3260721) (lf 1130525564072607792) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1597603) (lf 3441023) (lf 7453277314084833198088) (lf 1597603)) (node (lf 12013887651) (lf 9329164394) (lf 12013887651) (lf 12013887651)) (node (lf 8412670170696942895236) (lf 981883683269722164) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257865) (lf 8412724220483030745172) (lf 15638257865) (lf 15638257865))) (node (node (lf 7527046286980976582794) (lf 864790093561856052) (lf 7453205263087864905748) (lf 7527046286980976582794)) (node (lf 1044936280432230536) (lf 900805695837372444) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 120960037978252) (lf 981884782781349942) (lf 120960037978252) (lf 120960037978252)) (node (lf 1728691) (lf 1130494775062216712) (lf 1728691) (lf 1728691))) (node (node (lf 12147925125) (lf 125353654517818) (lf 107762877497376) (lf 12147925125)) (node (lf 11879686289) (lf 1008900880973905964) (lf 11879686289) (lf 11879686289)) (node (lf 1843415) (lf 123152416636986) (lf 1843415) (lf 1843415)) (node (lf 3260681) (lf 1130493677161185312) (lf 3260681) (lf 3260681))) (node (node (lf 1279039888305586188) (lf 1035944469373550603) (lf 8781560015069509140550) (lf 1279039888305586188)) (node (lf 12685058221) (lf 7084369478396991160372) (lf 12685058221) (lf 12685058221)) (node (lf 23623114784) (lf 1035933475868033088) (lf 23623114784) (lf 23623114784)) (node (lf 3408193) (lf 16443293766) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11074117765) (lf 954848891969896476) (lf 122054918258696) (lf 11074117765)) (node (lf 11611185285) (lf 6715425576528734748700) (lf 11611185285) (lf 11611185285)) (node (lf 118211393151171) (lf 900819985864540214) (lf 118211393151171) (lf 118211393151171)) (node (lf 7181459499) (lf 9150566962934502342742) (lf 7181459499) (lf 7181459499))) (node (node (lf 1695879) (lf 98965375500340) (lf 828750302432985110) (lf 1695879)) (node (lf 26941055131685) (lf 8265123215508996046876) (lf 26941055131685) (lf 26941055131685)) (node (lf 5839167571) (lf 918839882200645690) (lf 5839167571) (lf 5839167571)) (node (lf 16712130791) (lf 1130496974353940492) (lf 16712130791) (lf 16712130791))) (node (node (lf 14429642899) (lf 954868679756480519) (lf 891813892429758502) (lf 14429642899)) (node (lf 819754100241744018) (lf 7527172396562072010796) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 52232909840411) (lf 8043681241621995257920) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211543) (lf 1130511269615927332) (lf 3211543) (lf 3211543))) (node (node (lf 6375612447) (lf 117654858416139) (lf 6375612447) (lf 6375612447)) (node (lf 1581121) (lf 1026919677798334516) (lf 1581121) (lf 1581121)) (node (lf 1035953273856082082) (lf 963880278534307912) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3391829) (lf 5460866824533992112136) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1188959098322862084) (lf 85770362912779) (lf 84671790792716) (lf 1188959098322862084)) (node (lf 10847144912193109417990) (lf 8486322014807327686684) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 110514274869385) (lf 8265006136212335362102) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911023) (lf 9150593986731289870426) (lf 16040911023) (lf 16040911023))) (node (node (lf 11879587985) (lf 963870384875814966) (lf 8191246163922941165590) (lf 11879587985)) (node (lf 792728653582860428) (lf 85770363551772) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 186922681647172) (lf 1117002666804314170) (lf 186922681647172) (lf 186922681647172)) (node (lf 2056411) (lf 1130514567077117972) (lf 2056411) (lf 2056411))) (node (node (lf 1319061) (lf 1116998270033264704) (lf 909828291207708714) (lf 1319061)) (node (lf 135801968320663) (lf 918828890439909420) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832853149) (lf 7896161332227578953792) (lf 14832853149) (lf 14832853149)) (node (lf 3277089) (lf 1130531060959739942) (lf 3277089) (lf 3277089))) (node (node (lf 53328528777233) (lf 1026943867054456843) (lf 53328528777233) (lf 53328528777233)) (node (lf 14161584323) (lf 8043681235024925491252) (lf 14161584323) (lf 14161584323)) (node (lf 1099004218327990436) (lf 954875279644983372) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3375457) (lf 7231799291609604079624) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1138821) (lf 3408249) (lf 6272640657369000624136) (lf 1138821)) (node (lf 1335331) (lf 125353654730852) (lf 1335331) (lf 1335331)) (node (lf 117111747322053) (lf 8043744285419708792884) (lf 117111747322053) (lf 117111747322053)) (node (lf 9076870068535266164902) (lf 1117004866230616140) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 80999653353768227677749252) (lf 1026915282100977708) (lf 8559964871516177481748) (lf 80999653353768227677749252)) (node (lf 15637815461) (lf 8265006121918684200988) (lf 15637815461) (lf 15637815461)) (node (lf 981897982089117834) (lf 954863183674900534) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2007267) (lf 1117018059967381604) (lf 2007267) (lf 2007267))) (node (node (lf 10182836931262867980292) (lf 112155286781963) (lf 108861986488346) (lf 10182836931262867980292)) (node (lf 11215908654132681342992) (lf 7896026213243641315372) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14430134471) (lf 1035945568885194810) (lf 14430134471) (lf 14430134471)) (node (lf 3195139) (lf 1130491477735243802) (lf 3195139) (lf 3195139))) (node (node (lf 8043492070650799079562) (lf 112159515033676) (lf 999910180299456586) (lf 8043492070650799079562)) (node (lf 1515701) (lf 9150593961442522431532) (lf 1515701) (lf 1515701)) (node (lf 122610245099727) (lf 981890280339488832) (lf 122610245099727) (lf 122610245099727)) (node (lf 3506485) (lf 138002266783818) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1409359877) (lf 117656804573195) (lf 12349145096) (lf 1409359877)) (node (lf 55528894275619) (lf 774704901707366428) (lf 55528894275619) (lf 55528894275619)) (node (lf 47833655337027) (lf 9150593965840568942644) (lf 47833655337027) (lf 47833655337027)) (node (lf 16712016101) (lf 8486529211176512684116) (lf 16712016101) (lf 16712016101))) (node (node (lf 647215) (lf 918833289358835764) (lf 8191102047635353419796) (lf 647215)) (node (lf 58827831877675) (lf 918820094346887196) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449731147) (lf 1008906380545622070) (lf 7449731147) (lf 7449731147)) (node (lf 2007253) (lf 1130512367248523272) (lf 2007253) (lf 2007253))) (node (node (lf 117110136348821) (lf 7114014727) (lf 127554087092256) (lf 117110136348821)) (node (lf 1466419) (lf 94566456180780) (lf 1466419) (lf 1466419)) (node (lf 15101239497) (lf 125351439925306) (lf 15101239497) (lf 15101239497)) (node (lf 3244301) (lf 138001058627616) (lf 3244301) (lf 3244301))) (node (node (lf 103914386186389) (lf 1117009265149542484) (lf 127558247841886) (lf 103914386186389)) (node (lf 4362559543) (lf 8043600170231632674868) (lf 4362559543) (lf 4362559543)) (node (lf 15101304993) (lf 8265060189303468556360) (lf 15101304993) (lf 15101304993)) (node (lf 3547567) (lf 1130534361642156102) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221798021) (lf 963856091493089308) (lf 828743704692031500) (lf 13221798021)) (node (lf 15369281669) (lf 8412526031313100505116) (lf 15369281669) (lf 15369281669)) (node (lf 8486466154191170060422) (lf 981884780365168694) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 876645) (lf 1008923972731666518) (lf 876645) (lf 876645))) (node (node (lf 7600842271574581133446) (lf 98965107228724) (lf 828753600967917590) (lf 7600842271574581133446)) (node (lf 26941055082509) (lf 9150566931048665137180) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107586627) (lf 1008911876090232890) (lf 6107586627) (lf 6107586627)) (node (lf 16577781943) (lf 1130514566540247052) (lf 16577781943) (lf 16577781943))) (node (node (lf 118209782210711) (lf 1008911878707740736) (lf 1044936279760633894) (lf 118209782210711)) (node (lf 1387137825643986964) (lf 8486403088396713525292) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1558295504352788506) (lf 900825485704495168) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326231) (lf 16845668388) (lf 3326231) (lf 3326231))) (node (node (lf 253975) (lf 117656804900950) (lf 253975) (lf 253975)) (node (lf 869298094524989600) (lf 98964502691892) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 55531981545509) (lf 1008916274808094792) (lf 55531981545509) (lf 55531981545509)) (node (lf 3359063) (lf 6272523563778688778248) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1122437) (lf 819749693805658123) (lf 7305631306099873546252) (lf 1122437)) (node (lf 15503646887) (lf 864776894657544220) (lf 15503646887) (lf 15503646887)) (node (lf 1044945627757707400) (lf 9150449851752004452406) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 17248936113) (lf 1026940570264436826) (lf 17248936113) (lf 17248936113))) (node (node (lf 1812111379) (lf 1026920777309929483) (lf 6125039693076896153626) (lf 1812111379)) (node (lf 1433647) (lf 7084360466799689891884) (lf 1433647) (lf 1433647)) (node (lf 186922681532436) (lf 981896874993221690) (lf 186922681532436) (lf 186922681532436)) (node (lf 2105589) (lf 1130534358286712852) (lf 2105589) (lf 2105589))) (node (node (lf 1319049) (lf 918844284475113544) (lf 1071957877793341482) (lf 1319049)) (node (lf 9076626847213796245654) (lf 8412670155297269645356) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832804045) (lf 8486457142587358347328) (lf 14832804045) (lf 14832804045)) (node (lf 3309861) (lf 1130511270018580522) (lf 3309861) (lf 3309861))) (node (node (lf 10625756950164884652048) (lf 123154362876000) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 15235342531) (lf 9150485879449511854132) (lf 15235342531) (lf 15235342531)) (node (lf 57731273482311) (lf 963882478899740748) (lf 57731273482311) (lf 57731273482311)) (node (lf 3514795) (lf 8559964864919107715080) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204359) (lf 3506553) (lf 8191102041038283653128) (lf 1204359)) (node (lf 3422871587) (lf 1117019160754192486) (lf 3422871587) (lf 3422871587)) (node (lf 125907571875973) (lf 963869283418030132) (lf 125907571875973) (lf 125907571875973)) (node (lf 57731273498697) (lf 963886875604074580) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 112711552868493) (lf 94567060553772) (lf 7231817312605183361044) (lf 112711552868493)) (node (lf 12416589961) (lf 9150449837458353291292) (lf 12416589961) (lf 12416589961)) (node (lf 1495237412451287052) (lf 963870382929657910) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2023651) (lf 126452293779558) (lf 2023651) (lf 2023651))) (node (node (lf 12147925139) (lf 116557561364538) (lf 828753601639006240) (lf 12147925139)) (node (lf 11879702701) (lf 819749697295401004) (lf 11879702701) (lf 11879702701)) (node (lf 14967038103) (lf 1008926169741606970) (lf 14967038103) (lf 14967038103)) (node (lf 3293443) (lf 1130500273828397082) (lf 3293443) (lf 3293443))) (node (node (lf 1286173) (lf 112158642372619) (lf 15973417070) (lf 1286173)) (node (lf 16711688377) (lf 9150611975841031946284) (lf 16711688377) (lf 16711688377)) (node (lf 1008928926708973726) (lf 9150593972437638709312) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3391803) (lf 134705745166440) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483134469) (lf 810733698323546123) (lf 107761266884616) (lf 2483134469)) (node (lf 10773348923200854310916) (lf 7895981168451274506268) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 56630687899719) (lf 9150611980239078457396) (lf 56630687899719) (lf 56630687899719)) (node (lf 15638241481) (lf 9150621005030519259220) (lf 15638241481) (lf 15638241481))) (node (node (lf 1302673) (lf 963869282075574283) (lf 1044936278552674324) (lf 1302673)) (node (lf 90068884532267570048622602) (lf 9150539909450900865052) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 13893198023) (lf 1026920779055136822) (lf 13893198023) (lf 13893198023)) (node (lf 8121147495) (lf 1130525561388253192) (lf 8121147495) (lf 8121147495))) (node (node (lf 47832446984211) (lf 136348770959418) (lf 12349374500) (lf 47832446984211)) (node (lf 3557187603) (lf 7896071249239915102252) (lf 3557187603) (lf 3557187603)) (node (lf 1745097) (lf 1117019159478976570) (lf 1745097) (lf 1745097)) (node (lf 3211535) (lf 16845635616) (lf 3211535) (lf 3211535))) (node (node (lf 8117288054694580748428) (lf 981902372551442443) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8523358263) (lf 819754096684089396) (lf 8523358263) (lf 8523358263)) (node (lf 7181492323) (lf 918844283602698312) (lf 7181492323) (lf 7181492323)) (node (lf 3260743) (lf 1130534361910591562) (lf 3260743) (lf 3260743)))) (node (node (node (lf 188423) (lf 1026906486276390940) (lf 5682272791614206427148) (lf 188423)) (node (lf 125906229436549) (lf 810733703289798684) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729259987013) (lf 100062672142390) (lf 57729259987013) (lf 57729259987013)) (node (lf 827437) (lf 1026938371241181270) (lf 827437) (lf 827437))) (node (node (lf 3288473613) (lf 100064886734902) (lf 96767089967126) (lf 3288473613)) (node (lf 97318390292645) (lf 1008892086894460956) (lf 97318390292645) (lf 97318390292645)) (node (lf 14295916691) (lf 1116998268757737530) (lf 14295916691) (lf 14295916691)) (node (lf 206716307161192) (lf 1130534357749841932) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 12416376981) (lf 1035933476472012864) (lf 111061815083046) (lf 12416376981)) (node (lf 9002839869819446395028) (lf 7822338316140471222316) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9224371956933029675210) (lf 7896125303430559924288) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3391773) (lf 1130500274633703462) (lf 3391773) (lf 3391773))) (node (node (lf 10805829783) (lf 1035947770123173978) (lf 10805829783) (lf 10805829783)) (node (lf 1153027619828400288) (lf 7896071253637961613364) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 6778560549) (lf 1035937872572366920) (lf 6778560549) (lf 6778560549)) (node (lf 3490135) (lf 76974940848136) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1138699) (lf 900814492534374444) (lf 91268860657676) (lf 1138699)) (node (lf 11879637157) (lf 981870486714007580) (lf 11879637157) (lf 11879637157)) (node (lf 58829979639883) (lf 900819988146356278) (lf 58829979639883) (lf 58829979639883)) (node (lf 15973810352) (lf 119855224012890) (lf 15973810352) (lf 15973810352))) (node (node (lf 10403094675) (lf 100064887128118) (lf 7305631313796454940698) (lf 10403094675)) (node (lf 3154468903) (lf 8043591158634331406380) (lf 3154468903) (lf 3154468903)) (node (lf 14295802005) (lf 112157300195386) (lf 14295802005) (lf 14295802005)) (node (lf 2007229) (lf 1130494776001740822) (lf 2007229) (lf 2007229))) (node (node (lf 1269787) (lf 1008916276754251848) (lf 12349472816) (lf 1269787)) (node (lf 12416639157) (lf 8043744281021662281772) (lf 12416639157) (lf 12416639157)) (node (lf 53332690034775) (lf 8043744292016778559552) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260711) (lf 1130525563669954602) (lf 3260711) (lf 3260711))) (node (node (lf 123705863954589) (lf 1117015862219309152) (lf 123705863954589) (lf 123705863954589)) (node (lf 55530236715075) (lf 8043699249423435006004) (lf 55530236715075) (lf 55530236715075)) (node (lf 61029808136231) (lf 8412724216084984234060) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457383) (lf 7231817306008113594376) (lf 3457383) (lf 3457383)))))) (node (node (node (node (node (lf 155659) (lf 3482023) (lf 828750301493461000) (lf 155659)) (node (lf 12953329821) (lf 1035953267949748324) (lf 12953329821) (lf 12953329821)) (node (lf 55531042086981) (lf 918833288486420532) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407143526599) (lf 1026932872340865100) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1155211) (lf 954857688331354156) (lf 12349177868) (lf 1155211)) (node (lf 11879637129) (lf 1116978477548388380) (lf 11879637129) (lf 11879637129)) (node (lf 113813212455107) (lf 8412634131997808754742) (lf 113813212455107) (lf 113813212455107)) (node (lf 974899) (lf 1026943868799320160) (lf 974899) (lf 974899))) (node (node (lf 7748434236364146507923) (lf 100064887291958) (lf 828755800259641370) (lf 7748434236364146507923)) (node (lf 11879702699) (lf 9150395803058917769260) (lf 11879702699) (lf 11879702699)) (node (lf 47834326425623) (lf 1035944469373550650) (lf 47834326425623) (lf 47834326425623)) (node (lf 2105593) (lf 1130512368188047382) (lf 2105593) (lf 2105593))) (node (node (lf 85232590957989897477251082) (lf 109960491778120) (lf 13154844740) (lf 85232590957989897477251082)) (node (lf 136902151184567) (lf 8265123224305089069100) (lf 136902151184567) (lf 136902151184567)) (node (lf 69825498701911) (lf 9150548936441364922432) (lf 69825498701911) (lf 69825498701911)) (node (lf 3178801) (lf 1130514568956166192) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597579) (lf 3359103) (lf 7453250292487068925960) (lf 1597579)) (node (lf 15235063971) (lf 136348770959466) (lf 15235063971) (lf 15235063971)) (node (lf 8412670172896167502018) (lf 8486484157588052852788) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 128108608659657) (lf 981901274113589332) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 6346382602072256233604) (lf 94567329153068) (lf 828750302298767380) (lf 6346382602072256233604)) (node (lf 1044936280432230564) (lf 8486403079600620503068) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 112713499443340) (lf 8486484158687564480566) (lf 112713499443340) (lf 112713499443340)) (node (lf 2056371) (lf 1130488177992351752) (lf 2056371) (lf 2056371))) (node (node (lf 10537312389) (lf 119856096297018) (lf 891813892027105312) (lf 10537312389)) (node (lf 11879686289) (lf 918828887084318764) (lf 11879686289) (lf 11879686289)) (node (lf 1761493) (lf 119855223881786) (lf 1761493) (lf 1761493)) (node (lf 3178761) (lf 16845586458) (lf 3178761) (lf 3178761))) (node (node (lf 1279039888305635348) (lf 981901273039798283) (lf 111063828348996) (lf 1279039888305635348)) (node (lf 12953559221) (lf 94566456573996) (lf 12953559221) (lf 12953559221)) (node (lf 23623114846) (lf 1026926276613275712) (lf 23623114846) (lf 23623114846)) (node (lf 3244351) (lf 1130525565414785092) (lf 3244351) (lf 3244351)))) (node (node (node (lf 11074084997) (lf 85771235573788) (lf 8781541966586139164680) (lf 11074084997)) (node (lf 125905692565667) (lf 774704904928591900) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217821735768159698950) (lf 98964503085108) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449960523) (lf 8265123247394833252438) (lf 7449960523) (lf 7449960523))) (node (node (lf 1695883) (lf 1026919680415924276) (lf 127553281785876) (lf 1695883)) (node (lf 94569476931722) (lf 963856089278496796) (lf 94569476931722) (lf 94569476931722)) (node (lf 16040845519) (lf 100064014712886) (lf 16040845519) (lf 16040845519)) (node (lf 7986798679) (lf 1130491476795719692) (lf 7986798679) (lf 7986798679))) (node (node (lf 84023517546408279781031942) (lf 900825487919087680) (lf 7305676356389798494246) (lf 84023517546408279781031942)) (node (lf 12148170899) (lf 864785693569187884) (lf 12148170899) (lf 12148170899)) (node (lf 2040009) (lf 7527172407557188288576) (lf 2040009) (lf 2040009)) (node (lf 3195157) (lf 1130496975964553252) (lf 3195157) (lf 3195157))) (node (node (lf 1302559) (lf 1035945571099918422) (lf 1302559) (lf 1302559)) (node (lf 8523276319) (lf 963869282075623476) (lf 8523276319) (lf 8523276319)) (node (lf 15369789603) (lf 954873080621727816) (lf 15369789603) (lf 15369789603)) (node (lf 3293515) (lf 16846274670) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1368199) (lf 1116978477548142603) (lf 7231817308207136849932) (lf 1368199)) (node (lf 10846928735012479320070) (lf 7822239228152575868956) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12101532526851584983048) (lf 7822284278442500816950) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 13503516619794991923246) (lf 1117010363788755030) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10805715085) (lf 900819990360948790) (lf 1071957876451164182) (lf 10805715085)) (node (lf 103915728511117) (lf 1035913683316555804) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698569875) (lf 1026930672914726970) (lf 14698569875) (lf 14698569875)) (node (lf 17249018089) (lf 1130500273425743892) (lf 17249018089) (lf 17249018089))) (node (node (lf 1237129) (lf 1116998268757737479) (lf 828759099868315690) (lf 1237129)) (node (lf 3691307031) (lf 8486421102795223040044) (lf 3691307031) (lf 3691307031)) (node (lf 15101305051) (lf 918839884214009920) (lf 15101305051) (lf 15101305051)) (node (lf 3178785) (lf 16443031590) (lf 3178785) (lf 3178785))) (node (node (lf 999887088878043286) (lf 119855223881739) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 6644359235) (lf 864790091615698996) (lf 6644359235) (lf 6644359235)) (node (lf 1099005867797004484) (lf 8412670172889455689804) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3539291) (lf 8191020976244990836744) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 548899) (lf 3506547) (lf 6493992579054663139336) (lf 548899)) (node (lf 12953329809) (lf 1117018061242564708) (lf 12953329809) (lf 12953329809)) (node (lf 117111747289283) (lf 954862084163272756) (lf 117111747289283) (lf 117111747289283)) (node (lf 9076870068535266394278) (lf 1035940072937799756) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1155085) (lf 1008900883591462956) (lf 127552744914956) (lf 1155085)) (node (lf 15637733513) (lf 7822284264148849655836) (lf 15637733513) (lf 15637733513)) (node (lf 927853687049044106) (lf 8265096208204882935862) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1666396739890462770) (lf 1035953265735155812) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 29139004465157) (lf 109960223064122) (lf 1044936278955327514) (lf 29139004465157)) (node (lf 16040452267) (lf 7379517379178834346028) (lf 16040452267) (lf 16040452267)) (node (lf 12618104419007622332438) (lf 981902372551442490) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 17248821441) (lf 1130525562327777302) (lf 17248821441) (lf 17248821441))) (node (node (lf 120407060603027) (lf 963882479772155980) (lf 999907981276201030) (lf 120407060603027)) (node (lf 12953526453) (lf 981879285223211052) (lf 12953526453) (lf 12953526453)) (node (lf 123710025195735) (lf 8486484164185122619456) (lf 123710025195735) (lf 123710025195735)) (node (lf 3375413) (lf 1130531061630828592) (lf 3375413) (lf 3375413)))) (node (node (node (lf 7158066364012550996100) (lf 3506559) (lf 96766150443016) (lf 7158066364012550996100)) (node (lf 15235113123) (lf 136348502573176) (lf 15235113123) (lf 15235113123)) (node (lf 8412670172895966150788) (lf 8412724202890844700724) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1908967) (lf 1008922871877861460) (lf 1908967) (lf 1908967))) (node (node (lf 7527046286980775231620) (lf 864790088797028363) (lf 87970862596116) (lf 7527046286980775231620)) (node (lf 1044936280432214152) (lf 8412634117704157593628) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1695823) (lf 8412724203990356328502) (lf 1695823) (lf 1695823)) (node (lf 9224480056518695862450) (lf 1130496974085505032) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14295408773) (lf 126452897726522) (lf 108862389141536) (lf 14295408773)) (node (lf 1581233) (lf 1026915279751823404) (lf 1581233) (lf 1581233)) (node (lf 16711868617) (lf 1117015860944044090) (lf 16711868617) (lf 16711868617)) (node (lf 3293449) (lf 1130494776672829472) (lf 3293449) (lf 3293449))) (node (node (lf 88521223397517) (lf 116557561544788) (lf 122059079008326) (lf 88521223397517)) (node (lf 12685058205) (lf 7527091336166825705524) (lf 12685058205) (lf 12685058205)) (node (lf 15101321437) (lf 1116998268758081600) (lf 15101321437) (lf 15101321437)) (node (lf 3440961) (lf 16845946950) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221601413) (lf 954848888546885643) (lf 127552476479496) (lf 13221601413)) (node (lf 15369347237) (lf 810733698726395932) (lf 15369347237) (lf 15369347237)) (node (lf 127008023109831) (lf 918834384642457654) (lf 127008023109831) (lf 127008023109831)) (node (lf 7181262891) (lf 981902374967394390) (lf 7181262891) (lf 7181262891))) (node (node (lf 1433759) (lf 1116991672695062580) (lf 87970996813846) (lf 1433759)) (node (lf 26941055131661) (lf 8412697168098940895260) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107603027) (lf 954868679756480570) (lf 6107603027) (lf 6107603027)) (node (lf 16712130775) (lf 1130500272888872972) (lf 16712130775) (lf 16712130775))) (node (node (lf 12282224791) (lf 954868683179196480) (lf 909828290939273254) (lf 12282224791)) (node (lf 1482805) (lf 7822320301741961707564) (lf 1482805) (lf 1482805)) (node (lf 1558297154224275530) (lf 8265042170506912530496) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3227927) (lf 1130512369127571492) (lf 3227927) (lf 3227927))) (node (node (lf 2080595991) (lf 1117010364392734806) (lf 2080595991) (lf 2080595991)) (node (lf 4362477601) (lf 1035926877187293236) (lf 4362477601) (lf 4362477601)) (node (lf 1876069) (lf 963880279876485192) (lf 1876069) (lf 1876069)) (node (lf 3424597) (lf 5682227753418909384712) (lf 3424597) (lf 3424597)))) (node (node (node (lf 9740205138888510980100) (lf 85771236130844) (lf 6272613637970259607564) (lf 9740205138888510980100)) (node (lf 88859811120685952352403462) (lf 819740901202378780) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15638012103) (lf 8412580088802280210486) (lf 15638012103) (lf 15638012103)) (node (lf 131407076245678) (lf 1008926171754922074) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 792721505079361672) (lf 981884783653765174) (lf 111060741341206) (lf 792721505079361672)) (node (lf 846773498580123788) (lf 1116978477951549468) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 186922681647124) (lf 109959619084346) (lf 186922681647124) (lf 186922681647124)) (node (lf 2105595) (lf 16442884116) (lf 2105595) (lf 2105595))) (node (node (lf 1220745) (lf 105562176995392) (lf 12349423658) (lf 1220745)) (node (lf 828762948696850582) (lf 7896161321232462676012) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 15101305045) (lf 8043735284817523802176) (lf 15101305045) (lf 15101305045)) (node (lf 3178789) (lf 1130534359494672422) (lf 3178789) (lf 3178789))) (node (node (lf 53330676293661) (lf 1026943869671735392) (lf 53330676293661) (lf 53330676293661)) (node (lf 15235326147) (lf 8412616116499787612212) (lf 15235326147) (lf 15235326147)) (node (lf 1099005867796758692) (lf 8412679180088710447180) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3408225) (lf 7453160220494521352200) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1204357) (lf 3424633) (lf 7305658325498614562824) (lf 1204357)) (node (lf 2617548835) (lf 126450951569419) (lf 2617548835) (lf 2617548835)) (node (lf 125907840344261) (lf 8265105214304626065460) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076870067985174806694) (lf 8043744303011894837332) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 81000833945388945089052676) (lf 1026915282369413164) (lf 6125012668180596998164) (lf 81000833945388945089052676)) (node (lf 12416491657) (lf 8412580074508629049372) (lf 12416491657) (lf 12416491657)) (node (lf 1679437) (lf 954863185017077814) (lf 1679437) (lf 1679437)) (node (lf 2007251) (lf 125352782151780) (lf 2007251) (lf 2007251))) (node (node (lf 10182981046450943836164) (lf 112159514787898) (lf 8191264180520473935898) (lf 10182981046450943836164)) (node (lf 1369121227842879504) (lf 8264961094718503436332) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14430134423) (lf 117654858416186) (lf 14430134423) (lf 14430134423)) (node (lf 3227907) (lf 1130493676758532122) (lf 3227907) (lf 3227907))) (node (node (lf 981871590655615114) (lf 1117004865827602443) (lf 1044946176573243466) (lf 981871590655615114)) (node (lf 16711622837) (lf 1008900882987483180) (lf 16711622837) (lf 16711622837)) (node (lf 122610245099679) (lf 8412724209487914467392) (lf 122610245099679) (lf 122610245099679)) (node (lf 3522869) (lf 2007224) (lf 3522869) (lf 3522869)))) (node (node (node (lf 2483101701) (lf 123154362793995) (lf 1044936277747367944) (lf 2483101701)) (node (lf 55528894341157) (lf 7084324429206577840156) (lf 55528894341157) (lf 55528894341157)) (node (lf 56629748359235) (lf 1008905281033994292) (lf 56629748359235) (lf 56629748359235)) (node (lf 15638241481) (lf 1026937270387376212) (lf 15638241481) (lf 15638241481))) (node (node (lf 81605370723245044590002182) (lf 954862086109429812) (lf 828755799856988180) (lf 81605370723245044590002182)) (node (lf 58827831861283) (lf 7896161312436369653788) (lf 58827831861283) (lf 58827831861283)) (node (lf 6375989319) (lf 8486529194683838267446) (lf 6375989319) (lf 6375989319)) (node (lf 2007221) (lf 1130514566271811592) (lf 2007221) (lf 2007221))) (node (node (lf 117110136283269) (lf 7114014731) (lf 828755800930730020) (lf 117110136283269)) (node (lf 3691421747) (lf 7379562415175108132908) (lf 3691421747) (lf 3691421747)) (node (lf 16711950549) (lf 1117018059967332410) (lf 16711950549) (lf 16711950549)) (node (lf 3260685) (lf 1130512368859136032) (lf 3260685) (lf 3260685))) (node (node (lf 103914386186381) (lf 116557293273172) (lf 103914386186381) (lf 103914386186381)) (node (lf 4362559535) (lf 8264961099116549947444) (lf 4362559535) (lf 4362559535)) (node (lf 1153045214564941984) (lf 8412634141893413404744) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3162439) (lf 16443326538) (lf 3162439) (lf 3162439)))) (node (node (node (lf 7231862348606289805445) (lf 981870486713761803) (lf 7305577262904345001996) (lf 7231862348606289805445)) (node (lf 99517413499013) (lf 8486313007608072929308) (lf 99517413499013) (lf 99517413499013)) (node (lf 8486466157489772093574) (lf 1008906378532044854) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 876621) (lf 8486529212276024311894) (lf 876621) (lf 876621))) (node (node (lf 1187857) (lf 98964502642699) (lf 91269531746326) (lf 1187857)) (node (lf 3288703013) (lf 981870489130188828) (lf 3288703013) (lf 3288703013)) (node (lf 14430150867) (lf 1026926274868150330) (lf 14430150867) (lf 14430150867)) (node (lf 16577650871) (lf 16442818572) (lf 16577650871) (lf 16577650871))) (node (node (lf 7896026205551422750854) (lf 1026926277217255488) (lf 1071957877524906022) (lf 7896026205551422750854)) (node (lf 169328347742228) (lf 900814490588217388) (lf 169328347742228) (lf 169328347742228)) (node (lf 122610245066955) (lf 9150485886046581620800) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195163) (lf 1130525563267301412) (lf 3195163) (lf 3195163))) (node (node (lf 6375596055) (lf 117657073336406) (lf 6375596055) (lf 6375596055)) (node (lf 1153027620096901296) (lf 7379562419573154644020) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7047258181) (lf 1026930673317609544) (lf 7047258181) (lf 7047258181)) (node (lf 3408215) (lf 6493884492663606050824) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1187977) (lf 819749699509993516) (lf 7453205258689818394636) (lf 1187977)) (node (lf 127005875298467) (lf 900805692213379100) (lf 127005875298467) (lf 127005875298467)) (node (lf 1663051) (lf 864791192469504054) (lf 1663051) (lf 1663051)) (node (lf 17248886961) (lf 1035947768177016922) (lf 17248886961) (lf 17248886961))) (node (node (lf 5570207763) (lf 1026920779927552054) (lf 6272613645666841002010) (lf 5570207763)) (node (lf 3288719403) (lf 7379508371979579588652) (lf 3288719403) (lf 3288719403)) (node (lf 14295916741) (lf 1008918473160097850) (lf 14295916741) (lf 14295916741)) (node (lf 2105565) (lf 1130488178931875862) (lf 2105565) (lf 2105565))) (node (node (lf 1515681) (lf 954873081225707592) (lf 8781541985277836836906) (lf 1515681)) (node (lf 1107986675685179542) (lf 954857686116761644) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 14832803997) (lf 954868681233039424) (lf 14832803997) (lf 14832803997)) (node (lf 3162407) (lf 1130512369530224682) (lf 3162407) (lf 3162407))) (node (node (lf 10625756967207516225552) (lf 123152416636939) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 14161633475) (lf 900818889976905780) (lf 14161633475) (lf 14161633475)) (node (lf 61029942616135) (lf 8412697194487219961932) (lf 61029942616135) (lf 61029942616135)) (node (lf 3539297) (lf 5903651732698609958920) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1335431) (lf 3539321) (lf 8781397851398063046664) (lf 1335431)) (node (lf 6644097059) (lf 126452897923174) (lf 6644097059) (lf 6644097059)) (node (lf 125908377247941) (lf 9150548929844295155764) (lf 125908377247941) (lf 125908377247941)) (node (lf 66527500755017) (lf 9150548947436481200212) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 95118293049477) (lf 94567328989228) (lf 7305604288900155785236) (lf 95118293049477)) (node (lf 15637881009) (lf 864776898818342940) (lf 15637881009) (lf 15637881009)) (node (lf 112713566560397) (lf 9150548930943806783542) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023635) (lf 1117019159881777254) (lf 2023635) (lf 2023635))) (node (node (lf 14295408787) (lf 117656804573242) (lf 91270202834976) (lf 14295408787)) (node (lf 12953460911) (lf 9150404810258172526636) (lf 12953460911) (lf 12953460911)) (node (lf 122609976533143) (lf 1026940568519524410) (lf 122609976533143) (lf 122609976533143)) (node (lf 3318163) (lf 138001058578458) (lf 3318163) (lf 3318163))) (node (node (lf 18143888236565) (lf 112159515197516) (lf 1044957171689521246) (lf 18143888236565)) (node (lf 2039993) (lf 1026915281496997932) (lf 2039993) (lf 2039993)) (node (lf 1008928926708908190) (lf 1008911878103760960) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3440955) (lf 138004280049768) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630618117) (lf 810733704162213916) (lf 8191237149027105013768) (lf 4630618117)) (node (lf 10773348927598900822020) (lf 8043555121041219354652) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 98530627489893313900199942) (lf 1026919679543509044) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16712016073) (lf 1035944470984310868) (lf 16712016073) (lf 16712016073))) (node (node (lf 1433745) (lf 981883680853491723) (lf 107762072190996) (lf 1433745)) (node (lf 90068884532267569981440010) (lf 954848891365916700) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14966972619) (lf 1035927976967716918) (lf 14966972619) (lf 14966972619)) (node (lf 8121147479) (lf 1130531058946473992) (lf 8121147479) (lf 8121147479))) (node (node (lf 10256632915856606773254) (lf 9060728890) (lf 1044936279626416164) (lf 10256632915856606773254)) (node (lf 3959873587) (lf 8043645201829859950636) (lf 3959873587) (lf 3959873587)) (node (lf 2040021) (lf 126452293746746) (lf 2040021) (lf 2040021)) (node (lf 3244303) (lf 1130525562998865952) (lf 3244303) (lf 3244303))) (node (node (lf 8117414157133615939732) (lf 981902375839809622) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8523358239) (lf 864790088797077556) (lf 8523358239) (lf 8523358239)) (node (lf 6913024067) (lf 8412670170690432434248) (lf 6913024067) (lf 6913024067)) (node (lf 3342663) (lf 16443490398) (lf 3342663) (lf 3342663)))) (node (node (node (lf 319495) (lf 1035913683047514123) (lf 82472767504396) (lf 319495)) (node (lf 8412526040113556504708) (lf 819740897981153308) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 40136939708425) (lf 1116992771199549494) (lf 40136939708425) (lf 40136939708425)) (node (lf 630829) (lf 1035945569153761366) (lf 630829) (lf 630829))) (node (node (lf 2214731785) (lf 864791193073483830) (lf 909828289865531414) (lf 2214731785)) (node (lf 97318390292621) (lf 8486529180390187106332) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698602707) (lf 105561572507706) (lf 14698602707) (lf 14698602707)) (node (lf 206716307161192) (lf 1130485979774369812) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1237141) (lf 1035933474257109003) (lf 8781559997477323096102) (lf 1237141)) (node (lf 9002857884217955877012) (lf 7896125292435443646508) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9224371956933029675162) (lf 8043699256020504772672) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3440925) (lf 138001058676774) (lf 3440925) (lf 3440925))) (node (node (lf 14966595743) (lf 1035947767908483083) (lf 14966595743) (lf 14966595743)) (node (lf 9445602263833815416992) (lf 8043645206227906461748) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 13134550210374361710628) (lf 1035937873914544200) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3359067) (lf 8190984947447971807240) (lf 3359067) (lf 3359067)))) (node (node (node (lf 106507) (lf 900814492802809900) (lf 828755799320117260) (lf 106507)) (node (lf 12416508069) (lf 1008892084880883740) (lf 12416508069) (lf 12416508069)) (node (lf 58829979607107) (lf 9150485880549023481910) (lf 58829979607107) (lf 58829979607107)) (node (lf 17181819056) (lf 1117012562812010586) (lf 17181819056) (lf 17181819056))) (node (node (lf 12013707411) (lf 1116992772206690358) (lf 7453205266386399789082) (lf 12013707411)) (node (lf 385067) (lf 8264952087519248678956) (lf 385067) (lf 385067)) (node (lf 121510330671253) (lf 1117004865827602490) (lf 121510330671253) (lf 121510330671253)) (node (lf 1810621) (lf 1130496975025029142) (lf 1810621) (lf 1810621))) (node (node (lf 50029725442067) (lf 1026930672914726919) (lf 107763951239216) (lf 50029725442067)) (node (lf 12416639157) (lf 8412679162496524402732) (lf 12416639157) (lf 12416639157)) (node (lf 53332690034767) (lf 8265105220901695832128) (lf 53332690034767) (lf 53332690034767)) (node (lf 3309863) (lf 1130531061228175402) (lf 3309863) (lf 3309863))) (node (node (lf 12953329823) (lf 123154363039840) (lf 12953329823) (lf 12953329823)) (node (lf 46734412161093) (lf 8265060178308352278580) (lf 46734412161093) (lf 46734412161093)) (node (lf 108203214782563847118798918) (lf 1008918473831350348) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3441003) (lf 7305604282303086018568) (lf 3441003) (lf 3441003)))))))
set_option maxRecDepth 524288 in
private def p33235 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8cc11b86bb0dbe32e430c85e89da30acc353869b1da14c6e353869b05660e9419f8ed186720e84928930707723b4498d827f26020de4639531ba4a2022437986930dda1a9c34d86ef06e631cc5dd83d906b6076c07e819a9da31a9c34d8ed12602479c1b98bba9da31bcc34986a717ce31cc1be835887430b2c3778f1b01160b14183830f0cfd0ace15983a11da24c6c1dc931f1e3e4c1413f82911d4e3c6478e805b01c2494c389c7130eed4c7e78b82cd1e3a3c7c34986a3053e17a498e8c73197208dc980531d87060df45f382371b454c6e663930987123c7a768c3a107860ed46d883991e3d0e861d0930907860ed46d8931707323b4298cc2b107a649cc9678ecf05a23d22768c6f30dde0f640ed92731da20b447a553178de61bbc988823307360e3c7508c47262b0d44989c7970f6a207c8e05309a4a20e84353869b260e0ee49848233262609fc1bc8c7326020e6c66283510d764c2a989d2510de61a9c34d86ef26254c2692886f30d4e1a6c377930926270dcc6399311865e0f5a984c6a726120df48f38c72a613494498386f30d261a8c3779309177631cc1cd8cc50d764c34166823705a232e42f4829f07b63b3c987c1db24e54c361a8930b8f2e1ed440f86e0a6131a4c35386a30d360de41c1828d0bd219746d153078d261a9c351869b198e0dcc1bc827f051a17a432e8e96a60b0a7414b8f1d059a3c5a928c1e124a106ce04486ed01fa06cc0cc5303896e12cc96c8f24a6030e0c1c78bbaa5ff3c6c3288f24a3a3474475352fd8dde1a0297dc6a30d3619bc3178612a5f30bdc17c8f5aa5c712dc25992e2a5ef039495c404b817a030c02552ed857602dc9338780a59f4bb49678ecca5eb00cc03652f38dda3de48f48f76a5e320443bd52ef827e3bfa976c2d5059e3d1a975c76b25d3204439552e780be4b32972c6ed096a12e4971cf6523d23d8a970c05d016e4a340a352df8dda140c28485a31ed54b7605b92db8e761c4e389878706313ece414879a8f1717e42fe8fb28e331e2c38c872b00d94b6637692d7a3d23eba96ac0e301c23aa2969c35125a348c436f52cf859a3b22966c03500d948ce91986dea5973d942fe8faaa593208c39952c78dda3c6479285fd23d23c8a962cfaf0a3e3f02961c04d014d056e0ad92b8a5831de495fc8230f014a2e945877aa57b08341ef451f8986147a95dc73b10421cc295cc087008a029a0adc6f30de205840ad81bea56f12d425c8faaa56b1cfc05b52b3816e1cec39f87130e321c9c3dd8005800a01c2958c0b708821cfc957c8110f754ab602f80611ec54aae13492a9842a0b22953c21b04d14a1e943877ca54b0f9428484468a3f1bb428f52a380520b22950d2731e65147e28f85a2a53f3e1c8f48f84a4a30224928529d8b66167a94dc6ef0cfd4a6605b873b0e261e1c18b5297a3d23ec294ac06d000204fa949c095062a1ccc4118788a5234a3405b5289a51202da947c8110e9d4a363a7928b90221cfa944c741250f478c09f4005800a1102942c6511e114a0e04080831e354a060708ebaa4ff3d2c1668f72a4fb20843a5527b80ba00dc06f927980da02dc926d24d0e4d3d367a68eab08be3d3a93bc229059149d60e7813ea4e706bc931527190421dda937c8230ead49b6179926b84460b22934c8210f6d499e411873ca4cb07cc05b924d0ecd498e37681978112065a77acef50342021c76e526184ce497e3a888030ef9497609f806d24b71d2c41087268e8f208c3a35259865e0f7a8eec08d23b91c7e3a9821b04ce1c7c3bf5257a3d2148292ac77f016e1c7c3a152518dda4942929c21b04cd4946080819aa49f0c5405b8787249b208439d4ef5833a067c0d08ef51dba012e02580a6a4971bb425b84b324933ed48f48fbca38f471c36e52478dda4916044819a8f330cbc34047238e461e62907d20f0f35490e27788278fa21b84390c72110391c963928826a4830cbc91fc70d0d0148f60a88374a4770fec25652398d7a187c36e52378302069a91ac7d106721c843ca8352a4670d4c918c8150f2320943c8522f902a1b82914c6b724511f563ea87258e4a204c370522d899a13ba915c6c7087a142a914c34306b5489e0848352a44b1ac438386410dd5488e3468352a4431aec370521f83de16a290ec7cf09dd486e2678550a433169c90bc7cd104a1fba90ac205025606fa909c4d10aa14846413920f90521e3a906c33706a5482e2b58700901b203434747cf90321f3a3efc7df10521d6a904c1050d5d481e3e5920590521f7a901c50b0f96480641487d4a3fb47f435751ff8ebe1e4e40c879286470ccc19180d4a3fb00a401585cca3f70eac38051f9861a0b0a8fbc575083e128a8fac6dd23e7169c8f8c81710321fc28f7c6b30bcd47b626684eca3d7005c0158428a3d3023425e83f10929479e35b838f074e0d628f2c3a90e01478e4018750a3c3031c066802e844b089411386aea3bf01a425e8450a3bb12fc24a51db8cf21a0418584c701a947662b884a8a3af15c425651d58176032410951d3819e084a8e8ceb70a9a3af22cec6b704a617ba2ccc59d01a216628e7c25d049200ba8e6c5790e011fe641287f8a3971a9434b91c98ae21c028e3c813238b20a441351c38d7e1b828e0c6c10dc146fe26d84dd005d46f6114830d04f546ee2be91b989a2153a8dbc43d08c9) (ReplayFast.packedGroup 6 0xbfc93d4005a50e05f415981db03c649440e3805b1dfa3be4787932701be4d0c77f808305fe02dc39d873f1042204439387bb0f520d8c7828f090ca200147894f0581a2033c06480c300b61bb48f484951e0e00b41f083eb04f63c142f88f1188be11023d4d25103c63c3c9a192871dfa4c9c77f82ff03b63be406f81c700b6020c05b874110061ea439f88110f761cec4108727000a3c4c38183cb079e3c0c1428f00800b0344067805b0cde182c95485f11e0e3c442308004a553034406786050cdd4a1e0ed81e324a2071c067805b268e4a1c77c8f0f01be0c049a1935d268a02dc39f88110ef6033c061925304ce4aa477f535da4a24a1c18081db1df2037c9a386a70d3609841bc805b0de61bbc1ed8f01079e23849a4528783b601ac943935d01be4b54799535da68e071c9adc30124b94d5e06780c324a6099c9548f30a4bb016c94a87eb0efe099c005800324b94a1e9a381e3038e033c061805b06024a1c9ab92950fd61dfc929826725523df294ac05b0e5e1d4c94a528786024d1c0ed81c7019e016c06f80d91d8e06cc9988ee11e6203cc9439252a6af0c049a381c701a2033c02d935710061d043be826704da00242f880b70cde4d6625d924aa6af4d1c9ab934f26b14a2e945826ca6b3076c79e5357a68e4944353869b04c20de43769355065e31aa9aac6ed195a4d4e1dc8c54a6a33ce48f48f36a69f1db43a881c70186016c376813f028a03c42be8199033a07d29a6c0b707961d0440187a8a6973cc416e8f2ca68f0d9c0ed925100b61bcc3778ef901be0c049a383db267e0f3c9a4890b078625c29a4d25103b63be41e781e31e1e4d0c0e392dca68f49449a38ec30066078c78793430602076c77c80df038e016c067934524f14d1e92881e31e1e4d0c18081db1df2037c0e3805b019e4d1405b873b10421c9c0d992cd1dbd4d16041807f1dfe4cc476153438dda12cc25b8f0923d23c1a9a0c4b3016d4cfe1b38f00a67b03e40e7808307460d9c0c1931f26774a3c3ac5267802202dc9338714a6733d247b89337811649aa99ac30b0cdd4cce9998f2a85bb088c16e533387463e023dfc22305dd1eae3d587bea663021c16f82c4a65f4b943398f6ea5774aec05b532d8e7a02da995c30b0cf14c3e06f80d91e5e4c3c765532981ea03cc78c92511df94c9e045830c8f5f1ebc1e842dd81160b741635325a5d607ca991c3a303054c869748734a63f03e409f531d89a215f42a8531b8afa3a1a98cc08305714c5e92380fd03891e76412879c8ed7016c06f81c903e604fc947876aa62b1fac39c42e5810e03a417292c28f5f205c3d7430d84520c3416453098fd61c72926c0b7249a01ba0acc6f30dde05740ac83d8a60f133c92147218e421f4293bd1f10b5128b635d86de8fc320943f048179032205a49ac7dd0fea20ba3e6c8250f990c7e19c835285670acc18f8a2d1269479e377866f1da318bc3404a2da4a24c2437986ed0dde3b448f38a2d262a0f5c1ed81db033649cc01482ef05e60b2414c830f0cf5479e98486f30d4e1a6c1bc837304e649dc13f838305d64c5a768d3090de61a9c34d83cd262e1e241bc837304e649dc8f34935a60e3b443c4c3cd126a1e246a14ed18dde1bcc18f93071da24c52983d3070d4e1a6c1399300a62f2cc45d383b9168d4c1e18f82b3262e4c1c78c5317a6121bcc377927726324c5c5988ba707722d1c1c183d6a62f1bcc98b53198de628b498bc2eb04fe3c7a98ac93519b528b65168b30a60f0c7c37986ef04c23b4498353098de6022c04382ef113d4c1e9838d4319b60ef49848c5ca60f1a9c34d893526030e241b851e784fe0baa18fc2b306520c7c5d383b9065e2d1a49ad1e7076a24d28f3ccc7077231ca516cba707862c7249ac3c31b610c7e1948b3085670c7c1598d430d261a9c3518a2d1e3e0a4414f8f170bd234d411b8bd123ce0df449a4a2d9a861a9c34d925126020dcc5165301a4a2350c353869b050a0de4516cc5d077a0cbc66d431f8566350c34986a70d461a6c18f9251145a4c049838cdb077a31741bc837d04fe0a345e88f490bd208dc69a530785960e847b892511e0228b437986ef07060f6c62e81db26320d9c13f8f5ca60328b416583a10de61bbc9808cdb07060e6c1c783db18ba35045e881db066e49cc967823326294c169188350a60328b49288d430d4e1a6c37783bd18ba0de41468680945b49446a186f30d4e1a6c37783d706e624d666d8789877a317218fcf1f1e3a28b418f8f17059a3c6c187929a863f0acc78e8939059609fc14b8ea701c20c7c78c8f1d05f624dc49a8d430f123c6a516c2fb056624dc49c89351a860b2c1628f1b059a4c1478b8ea704fe038478c878984360afc3c187811022208c3bd878924a60ef418c479b86720d421d0c0890f350c7e11182c685670b2c37986ef05660c7c19f83c3076a28b46d883a11e360b141838ed187320f5a1d0ca2d05961a9c928931723ce311c1d0879b858e0b1401480cf248d0e8634986a31dfe3d1c1b382371eb63dcc74b828d0bd10c7e159931b0f3620a4409878f05961bcc353869b0dde3b4498383b926020e84044925106e631cc1eb831f058a3dca983c2b3260e49441d053018d261a8c980838307160df46d88daf17ce1aec36f83510c3208cc2f4931ca6031a4c3518cc718e64c041cd8351198a)) (q (ReplayFast.packedGroup 6 0x1e3478b8fa125863e34070925ca5cb071c06880cf0dda4b94136877f0fd61d0c05b847d0cca3eec7e491e925f54b9606880cf25c94b0e1b38301038e0344067805b250e318496187eb0efe09b4972c5f10cc619bc7e452c380b61d4c98f528781020c0406780c300b60e8c0c08f7d05920b14998821505963b6c13380d90066025498a877ea4af0b2c15c4fa183be3cf278bcf2903be3c523c6c3670f1a3b8e0028f268f1b04ec002857b03ce4d543b583b9030207e4539476b98c216041008c56878304f409d800501a2033c06186ed0d4e1a6c3528f191e5e077c1bc8f6b07821cdc2a68f6523d212547b18521005a14241648f5b0746314c1de8d1a8e6f1bb49aa83b5077a349a1e0c13d1e5e077c7b5924b019e04ec353869b06f2001478c8081038e0344061805b0dda0f047ad82c9058a00b416584951eca153438c832b1eba03849ae47198dda31ac6ca83c98786334a1e0c13d1e5e077c7b5813b000a3c64376869b0d4a0e8c1e08cdf19a615342c48f6524ae33421e0c13d1e5e0bfc0ef8f6b249607ec1e08f5d07a63d7a1e0c0051e3202040e380bd0186016c070924f05960b3c1668ecb25863d12135c05b1f4104f60e3826b027a037c9ad413d84d607a409d800503ce04f406f81c7019e016c78c80f9263e1cdc3b5874f1d9606740cf88111dc61e9c02587191eb60bfc1d183c884d707a409d800503ce0d9c78c8f5f04d60f0238cc2cb00b64cc41708f5d1e8a0bec01b871906290f0639b8ecb000a3c6409e80df038e033c061805b03e60eec3b683c10746200c7ad878d058a4cc416583151eb91cde0028f19010204f406f81c7019e030c02d81a103e60eec3b683a310063d6c39b82c5059600cc04a43bb81f202043b48182827b04f41b383ba8ed31bb43ac87571022208c3a78769028207d428185a50b310eee09e81e9000a1bcc37883b5077a3d7c1dd8171037d0eee0028f19151209ae0cf81711dc504f606f813b000a071c02d83bb027a3c64040931f0e961d4441088030e4e1d0413580b71e2e3d147d0c03700d93c5e06f80bd0186016c036803100663b2c17280a71eba0b8497c47b780664a1a135c0d1019e1bb435386a30d364b947b7866f06f24d541e7878908fa3d747b2932f23d2184a09ec0df000a071c994813d1e3a09ac78b82dd0f6e3c6a135c0df000a071c06880cf00b6085c92e929506061fac795877f04d504f60e39329027a037c02d931f0e9620843938fa125ea3b3a994c0df05f249727d0c05b038e4c7c3a888030efa1d2c410872701be03440678fa124ba01b41818003006e3d64135c26b261f17c43375287834202527accf8105ba3d627d0c1c701be1ede17e925c87773da437986f103d200140e0813d80b6071c09e931f0e962084393875110061df406f81c701a2033c02d925d00da0be417e8303000600dc99c826b266217c43378f80827b037c00281c7019e497417c82fd1e3a4cc478d4005838e034406780c30dda1a9c34d925103c6076c9438005027a0eec1bc930f1ed63cbc97193471eb60e8416482cb005200b40cc8495033a3d9404287b7079e4d547ae934f2662200c765873701291ede971930f03e61dac3b6932910063b8c39b81b3012a3b2a1ddc0d1019e4c9c1dd93451f421eda9a2c0831ef51ede3db9291a64e3dea3dbc7b7027a00140e3805b268a000409f82ff25214d8e02d9278a68b071c02d87b726894d8676381b31dc11ede0ed844381be3cf21ddc1e31f8104f6002928703b6078c0e380d1019e0324061805b0dda0d8c1dd8f6b1e7e4c9c06f8f7d1f36020c17f827f1eae00dc10c927b00da1c9c41087b70e224d7c7dd91e9092a3ec401683e107d609ec0088fa70be204f422f8442a6bf034406784b1096a3ec47e487a98c1619ba399c6511f750eee94381db038e034406780c300b61bb43d4930f1e5e492c97193471eb60e8416482cb005200b40cc8495033a3d9404283bb10461ccc04a8ecb26623d741e7935d85f6493a1ddc73d0ed202dc1dd81f2a68f4a1c971924b261e071c02d8083268b0bfc93c52e3806600d476581b31dc5492e37692e28f53034406787a91f4312ec25b924b1e9b19bc3058fae8f533d3401b87a90f6e2084393932703b6016c7d08f3101be01b29a1c3051f013e863d487bb10221cfc0ed81c700b601ac04182ff268602dc06f92d5050a3cca7a6c7a90f76204439f81db038e016c9a2827f1f423cb404182ff1e994d163d487bb10221cfc99381db038e3dcc041934380b60bfc79a8f4d81be02da7a0c3cf06311ea61b1800501a2033c06480c300b61bb43d48f411e9a088413f827b1f2a0a0c2f891e9092a3e7c7c983e108c211027a6c0d10186016c03586ed1ea247a424a8f4f07c20fac2848f4d087d3e869938f7304fe3d1a7a0c00500b61ea499380d101861bb47a08f731ef24bcc14684950a123dfc1f08fa09e83020c3d4800503b6071c06880c300b61bb417f927b1e6a3ce414691e9092a3d0479b83e10a123e86230843e8f534c9c002817d0566076c0e380850f52194479883051ee609fc782d27b1e8d1ea61b1800500b61ea478285f1254a3e843058f4f04fe3e4a7d0cf5904fe3e82782c0d1019e032413d866f04423d623d4c085264e00140ed81c701a2033c782866f010a4c9c02d85f1254a182c79b87a91eed3c167a18f810f53) (ReplayFast.packedGroup 6 0x60c000800b057e3ba47d88fc923d21cca774c005027a4c9c94181c700b602dc3a187eb100a1cec41087270bb607ec34986a30a9a4924381827d05124ca403885e90cd2187469c4edb81a2033c3768f4d26b23ec49af8f208783067409e93270bb64d1c17f83a3000a4a0c0e3805b0dda02dc39e88230f024d2c1e08fb11f923cfc8f4819f03423eec7798edb0ca2012c16582bc87831bb42a692491dd23cdc8f483c09dd3067c0b4815f1dd149263769248a697176c09e80d1019e3d329a3d2f30a9a3df22edc13d03f6176c9a2c6ef051219e29a1cf31033e3b9299cceff1d863bec02592578432495a997c05b02814ca614282891f3d4c5609e9327000a4bfe15992ff1e5512163288484a5eb001409e93271e36071c02d92f4a5f304f49938f31000a3c6c0e3805b0de61bc476681c103424b947be92f583ca3bfc98f83bb076a07ca972c6ed0e06153456b52dd85fe4d0a96dc0b70e762084393805b252f00e422f806e8bcf12e47e345db886607ec09e9327000a071c06880c300b601ac37886930dda1a8c9549297096e12c47e08f7b1e4e3f147dc81df03ca118424884951e7a3c341f583a308ea179c7d284ad0776339c0ce85db05ca3d5294bc13d25524a5c7e252c783be3f0294bc0d1038e04f499380052506033c33785f108c23dec17f9296a5870af432f8482801f0bfc1d1800d001e062423f82bea56f14243818d1aa567118494bc05b25653e9e25a86ed262a12ec25c81df1e213c868f48fba83f707ec94d4ec5a56e3ed42588fbc83f704f437781fa8ed71cec05b41fba5521a0209ecf6903f63f0476280d1019e1dac33785f1027a077400281c70186016c3768f211e2a037c9818fa7059200b410a84950b1602147924fa7a5063c6c10d858a9e4304f40ee8f211e793e3e06780c3042a086c97a4f2181023b1406880cf0ed619bc2f881c70186016c37686a30d36037c79086190c2610cc8f48f8f042a000c10d82c925e612cc93c4f8f8b163d5e2598fb89e43037c0408ec50ed6071c02d8ee31eae3c847bac0b7079e4b6a7abc0d1019e19bc06184b3096e3d5c1e792f9042a086c16492f29eaf3e3c3018f849e431dac7c58ee38ce63f12762c301019e030c17f82fb1eb63c5c7ae476b8ed61ede18283011edd1dae7e3876b03f6001437687b71ed63ca47628f7d07463b8c25a84b91e234a5c7dd4ee39d8a3df410d80051e5202040e380d10186016c37680b70e7a1cfc41188110f021eec15f86511f7647a424a8fb107c20fac2fe8f111f4d3b160028f290102071c06880cf0192030c02d86ed059200b410a8223092a3d5c7dd8037096a162c05b85f10bfa1cec7d88821250d1ede3b5813d03ba071c02d86f30dda1bbc25d87b707b63b147718081016e1cfc40887bb1eea3c847978f651eba1c0c9614f219e421bbc37981dd07b6033c06186ed042a085c16493390e063cc47bc92c3879e15346ca4f218976071c02d8081016e1cfc408877b0dde1bcc0ee83db04ce0d8c3818f2125863ce42a687369e431c0c96183cf1e421cda961c08109761bb46ca92dd1e4315347c34ee38dde1bcc09e81dd07b612ec00281c71e323c5478e8703079e25c496e4ec5827a07743db84bb000a071c0418ee31e323c5478e83cf25b91ede25d876b000a071c06880c300b61bb43db82b31e323b149418f1b25fe02dc32891e9092a1cfc9638f2307c20fac4088f210f763c42762c005038e034406780c90186016c1649331005a0854762807f006602dc2c5873b0be217f44108f23250f1c9c96147b789761dac09e81dd038e016c04080b70e7620843938ee30f6e09ac9a547b789761dac0e3805b010202dc39f88110f763b8c7ba873b10421c9c39880cf01861c0c943854d1ef20b1499882cb0f6e3b52943c76b027a07747bd8005019e1bcc37886ed26620b740e08ad7034209ac7644fa18dda3de4381854d1cf13dd606880cf0186016c3768477092a00b41f083eb05923dd47ad92f30bfa3c427a5c5fd1ed13b8e38183a318ef19246a143c18dda0f023c6c6511a451dae09e81dd08850f061e08f388b17495413443c18a9a19443818e7c84db198c62e41fb83ca04f678686a70d3604ec09e83c10f1a0de477192e50b1603647d08367027600140f3928701f20d9c18080d1019e030c02d876b0746080c13682670be2085410b866f05924ce47a38f811d9a1c0c17281fb18ed080e0e386ed0efe1dec3f588110ea61e9c0a383cb0b0e162438c82031945162e1b38ee301f20204180813b000a071c02d8fa103ce4a1c7a5821704ce1dfc3bd87eb10221d0c3a987a7016e051c2c583caa62b1bb425a84b926a14a1e00281e71f363e341e98719250e312a972c13d07821e341b3813b0d4e1a6c1bc8ee30602016c0708713262a3e847e4808106021bb49948f7d0746315463092e518b94ca60e380d1019e030c37682c9058a00b41658495249e12d47dd531580b60c041b380e10e263b8c04081c71f8e1c0c25d934c8e270344067866f0be21c4c1364f4b819e1dac1d193391e960f4c38c8c770302160453081fd18d93d2e7b982dd1e951dae376876b18a94b76181805b01c24b7297cc2f901a2033c33785f10e2609a297ac2c91e614b0e229845b00e1202e412880b0d1d3c5e19482c48f1b0f0409e813b000a071c353869b06020d9c1bc93550f12))) (q (q (ReplayFast.packedGroup 6 0xc3c33786030d013c1602d8f631eee022c18792aa80971bb400284c70b46140c02d8fb907ca111c2f8804b0cdd3bd637684c70b461a8c34d830b0cde19cc28c86129de703e41b392e09ddb17f42c541d383a63f02774c5f71a753b6e7b58fc90d461a6c7d88c778c2e11e62fe8d3a857b0c1c99841fb8e66025423c817f82fe00420e9c1fb057a074a3f4c5f7265119a6144860c857b4d1494d41d383f60af40e983a31f8e1bbc334867e8ed30fac07484ac8cd31c0c34d86ed23d21a8c30b8d3f0dde19e47a5829f1f25074e0e98f7b060e07ec94d466580b63ed494b8fa883a707ec3b48665264e4d1c99393590102074c02d92dd016e1d0c3f588051f021c0c37786690bee3dfc144867e8ed3038406c8f7b1f164cc476c466583f61edc37682bd011a4d640e9808100b61bbc05b873b10421cc47e38665058a0b24165802d0926125c33f93311db21cce01980988ccb1c0c0fd93590102074c3db805b016e1d0c3f58805268e3d6c2fe86688bb702dc3a187eb100a19a22c6cfbd0d461a6c30b92cb1a7d110e02d808b061a0b247b2801f005a085411183031ea202dc01b873b0b1620842f8928725950eee07084b1256507ee0fd8fc0857f038406c8ece83f707ec18582f501a603142a681d30102016c3768fb923d212541f58f8b1f5e3e9407084b725b507ee00286f10dda0af404684c10922125401080d507d607ec25642bd8a9a3ee20fdc0e923cd07de045830f059200b437684c109290566337813d8be2162a025c30f1ef500160028f27027a034406786ed02b2077c02592d903ee3d340fd82bd1f763f241d1878c857b07dc37682bd1a4e1c0c06780d1027a012c7a68fc6857b0e8c0fdd291027907de02592d91f7205642a692c683cf3f242848f128097012c352815903be1a6c0ee84330a4204f49938f7b1e1a0e8c7e392b71f81012e352815903be1a6c0ee84330a4204f49938f0d1ef6012c3768fc107461424687404b827a4c9c7bd83a302b2077402580d11e1a04f495486a503be1a6c219852101b2030c03586ed1f823b647e2854d0a1211847dc8ce30922127c23a41598886012e09e800501a2033c37685db00963c8c8f487a92629012e2ed8005027a4c9c94181c701a2033c02d804b02b207740ef8eed1db602dc39e88230eae1e043e281e70f521bb40f391e903ee1ccc3f48f1283ef1bb49798f7d1f021c0c3238e7c83cf3c1c3f48f7682b3012c2ed8005027a4c9c94181c701a2033c02d86ed02b20794776934b03ce07dc8f481fb057a1d5c411873d016e1da41d18d271a460eec3328f42857b0e8c0c341fb819e034409e85db1dda00149939283038e016c15e8ee9016d079e9a5804b0dda06740f381fb0746349c69186651f8d07ee0ce81e72696033c068813d0bb6056477681e5009607ec00293272506071c05e805b0dda02dc39e88230eae1e043e282bf0b1a47a4399c7330fd303e41d181888e673c2400784848b1b0e8c78241e7a696033c068813d0bb6056477681e5264e0af47794159827a056406780d10bb63bb20acd34b027a07ec2ed8edb009600149939283038e016c05b874110061fa439e88230f021d5c94181c703ce05640c383a31ef505660e380bd02b20afc37683a31e0a349c69191e907831c0c39942bf9e863bd41d182cb0312002c15c41598dda3cc49a18f7d1f021c0c2c681ef02b23652025c5db03f6001409e93272506071c06880cf00b61bb402581df1dda4d1c76d80b70e7a208c3ab87810f8a4d2c15f91e907820e8c7d38fbb0e0631da7d3c3a31e6f194400792c28e573c3c2a68f0887833f242a69248857f0a147c9404b8bb604f40e380d1019e1bb41e081e500963bb415f8fa703ee47a43d483a30ed20eec39547699e2612d478443bb80b60eea0fbc1e50bb6001409e93272506071c02d8f371e0e07dc07c87689f4f4c9c7bb87a905793bb617f93271eee1ea496e42bf80960f040f285db000a04f49939283038e0344067805b0dda02dc39e88230eae1e040fb91e90f523ba47768183001603e415f92851e253bb61e0804b07463ba639f88110e9e1cec4108767027a4c9c97a8f3083ef3c1c7bb80f92645012e1e081e503ee4d2c025872b9f4e3d0a025c13d264e176c15e80b502fe06040ce81fb000a4a0c0e380d10192016c0cf81a11f8e12d496c8f091dda3b547d582e500963d44165803704320ae43c188110e2e1cac3a7801100de4cbc1f0845b0a0611423c4c8110e2d0af697984b51f0107de1e081e5027a4c9c77492dd078207947748181033a176c0fd8005027a4c9c94181c7017a030c02d86ed016e1cec39e873f1042208c40887670eae1e043e2874f1de63c148f481f71e863ce4007865109060af424b8093059602b476341f782fe06040ce81e50bb607ec002813d264e4a0c0e3805b0dda067c0d09257265e4c7c28183630b3216940fb92f90c921e2297cc3632492193c3c452579dbe3b0c17293389e0b067479b819f03423bac76982e50096495c7a74ef3800a04f49939283038e016c05b873f10221d3c39d88210ece176c0fd92f31e623bfc7c092f905ca3c12774c19d0bb607ec002813d264e4a0c0e380d1019e1ea479b8f071eee068417f8ed305ca49ec7a743c1800a079c09e85db1db64c9c9a380052506071c02d86ed07460bfc05b83c10e7a208c3ab87812696) (ReplayFast.packedGroup 6 0x3f248f483a30f1a3eea242c3e50909179e73e8e6b0b0e392a221c6ed1a4e34742c38d0e878314240a04317a51602da0e9c2fd24a503ee00780050dda03ec25781d30b460c5c2f38ed283a712bc37681d326b23f2425c84b51e424aaa0e9c4af0dda02c48f48f571f8103ee0e88081000a016c07d83c1062e1edc05b873f10221eec7e381d31f0a03ec1e081d10102016c00283170f6e02dc39f88110f763f1c0e986ed0b46140c2bd92488783003c37686a30d36031c06984c3098e12fc0bf87e91ed23ee430b85fd1cee348473c865107723dec6c7815986560b1207dcf6903a2020402d80fb02b21edc05b800f0dda27748f48fc708860e8c69183c11a4d110e37691e9086607440408fc11dea4bcc18384429deb01a400780050dda1c0c4f48ef501aa0c1c7bd4ef582fa1bcc37880e901da0c3479e81c103424b924eec7b7001e001437686a30d36185c9558ef50bfa27746908e7907461c0c9548f7c9deb1cf44118781001e02043768ef50746086c0ae8d2282b30014058830b00d24a5c7b48f7b0602086c0ac40fb83a2003c040805b0dda03ec3db80b70e7620843938fc11f8e1c0c69383a31ef60b741358f54a56f0e8c3278d2281f707440078081000a016c26084c51f723f047b48faf07ca0c0405b873d0e7e208c40887570f763b8c95284471e1a140c07d4ee38bf63b8a959c08d09214aae3768fb11f6a1c0c69389e507463ddc954c307252f022c1629287865a035207dc16501f53b2e7ad82bd1d9503ee06686a70d3603ec0ab816906e103ee0e880d3018e020401480f101f60b240c4818507464d0a92bc0b7251a05027a7c6ef1e9d074e0e983e187c20f947dc8f4b8dda31de046849483a712e437680050b46140c02d8f4b088d012e3318cfa801f074c002800f01ae038406c8f8b061a0e8c76c808700961fa433292d918ed3e961b38f378ca2317263bc7e90af61a9c34d8fb9258a3d847b4837906ce0c5c62e86511f8d1fa62618fae8097074c00780df000a1bb4025859f0b663cf2332c06706120352025c1d3097e012a186ced9057a3dea058c6a30d361992025c00f01b2038405881d300b6131c0bf8fb91f163b641f282bd1ef60e8c328804b061a208c3dc8c770fd2110263bc0e11f161184994430d8eae1e043e28f36809710cc351869b18ee3da2007c00f00964b620aec6590571012e92b86ed03a6001400784bf0b3e012c37784b91f8e01c41889285061901c604686ed097e12541f583e10102016c7b48fa5043600e422f80710e4e2084388801101ea03e47788f0d02ba3e6292bc6ed03a6001400784bf0b46140c046849507d60f8402582ff03a2020402d80b70e7e20443dd925725b14a1604686ed092a0fac01084910612035407491d6a4af016c21f845f1f493e4e28c8faa8f530c443d4400f83a6003c7c986ed000a12bc2d18ed38a323eba18bc6a30d360c2c3378eed062d003e02582ff03a2074c040800500b61bb405b873d10461d5c3c087c5001e495c79b8ed31f55495e00781d31eb2497492b83111e99497637680051eb2168c28c8fb4a4af1bb40e980051eb2168c281804b05fe15ec7c292499de63d869628f0c827b016c09e4ef383a20204779415980b605627acc4c3098e3ed2007c04b05fe02040e8805b016e1cf441187570f021f140078fb91e6f0e8c17f81d101023cda7a7c311061b19bc3028680801f003c02582ff0102074402d80b70e7620843c381d3000a1bb40bf859f1f1616cc7a08f3c801f0c341848fb900960bfc04081d100b602dc39f88110f761cf441187810eae074c00781fa861b10cc0e986a30d360c347de84c70ccb0c2c33783178ce6184a186c04b05fe02040e8805b016e1cfc40887bb0e7a208c3c0875703a6003c0fd830b1f8d07ee002805b0dda05fc2d18503088e17c43378fc682ff131c7e3404b83a2074c040804b02fe3dec0fb85e725b105fe3768005097e168c281808d092a0fac1f0802d23d2016c7bd830d03ee0b243db8307016e1cec39f882110221c9c3dd8665062e016c21f844708be17f47b0404b83a60014025817f1dda3b120bfd2911eb20c140e881d31ef605fc0fd81d303a202047a74f85800a1bb47698f629e9f0c1402d80b7000a1bb492480d30b46146418bc08b0e7620843c387271f0a0c5c16582c7044609ac7a74317860a0c5a924c08b000a1bb416282cb1da61cec4108787060a0c5c7c241fb860a02040e8805b016e1cfc408877b0e762084393843303f63d949658269000601b20fdc0811ed20f94045805b016e1cfc40887bb000a1bb42fe84470a06168c06982c9042a162a0bfc08b0102016c05b81d3000a0c1c16e82bd058a0b24165821502fe3bb40fd8faa9ddb1bb4769c4c31d9314642d141fb8e7a208c38a873b10421cc4040805b1e9e3b4c01b81fa82ff020402d80b70e7a208c38a873b10421cc476480371dda3d9476583e502fd3bb602d8eec9d931cf441187150e762084398808100b63d4476483e5006605fe0bf80949eb3074c0258fc69deb1cec410872704d63d62025d2910dda001426385a31dea3c1402585191f4d3ea61b3925c9f4f3ebc7c9c4b11f713c1617d83011eb9012e0028ef5098e0744040805b016e1cfc40887bb0ef6012c7c98f771e0a0c3c9874f938dda131c2d1850303a2020428f8f7f1eb63bcc77f4f7f8dde)) (q (ReplayFast.packedGroup 6 0x35c15f8f0506120c3c1dd8f6509233ea478443c1801e001437681d5039601c494e8ef8857f001406f80e125420afa1ddc3e50962021478286ed011200140cd80f124a2016c05b873b0e7a1cfc410882310221c9c38a874f0ef60eec1e08efd25be05021e0c6ed011200140cd80fd01e2494402d821b002200d476f836724a50eee3768089000a066c07e8ee525ce3d6a184c43325f503ee06b800f000a016c37680c701a612bc26384c5078201c4769819b005203f416483e101f63eac7758085006a49e207dc0d701a6031c37680051da6066c01482c907c2494400784c700e2033407d83090be218141dd43e185fe0bec7b843bb9f8a3dec7dc8f8b01060eea184c6a70d361bbc13d8681051a0dca07dc0d3018e1bb400280d71da6066c01482c901fa03c4928800f098e01c41e084af00b63c1407d8083016e1cec0bfc8210e4e03b61e08f6925ce3bc206bc0d7000a1bc4376817f0cd24c9c18480ed07c2023424884950ed21992334c17f001e001437689230cd202348f484951e4600ac0cd46699246035c3db817f001e0acc00286ed0d4e1a6c77a808924a2066c076837901e20c1c33485a30e3e1d043288f928e8349447bc8eff03aa1d0238fc05b1e263e047b781d506ce1c7c7714669860e494400782b300e219a43a092f31e223d94784870306ce318415a831d16411d063768089000a066c0789251001e0acc02d8085096a19447ad8eff06ce04fc3a888030e8202dc06f80d91e6249cc7664669801e01c43768089000a066c078925100b63e047e48ee301064d643a888030e8219a405b4ef5801e001479183e100d24aa2491c17f0dda00147a687bb8b4614b42cf466981be036449140ed8de61bc437680ec87c3003c97f417f801e0acc376817f264e19a41f08f7b0ca23bd2334c0d3019a035c76992510dda031c002819b00521eec351869b086619a2769c00f1e4d05fe007817f00e2034c06380d7000a1bb43db8f4d1e4e49440cd802901e20b2496b83c11da505fe06980c7001e0acc00286ed02fe12fc7938fb90336194401482c91ef53d3634d80d70d4610cc30b800f0d4a3f1c7938f691f8217f492887031e1a14842848e629e870d9c9444ed3895e003c159805b01f6020c05b873f10221d3c77186511eca3b4c7844ee380b63c4c7698f6e81f712bc06980c700b603ec7ad8eff010a0d9c05b928d25dd3b663288efe9da70d9c09f49239e8649cc76e47e99f0217f47ad47bb8d4e1a6c13d828506e51e3617f83011eb5035e1e0830b001e001437986f10dda035c79380ed8112498c0cd801d01fa03b406a43c1801e001406f80d91e7a3b649398f2681af003c2638071098a12bc06380d705fe020c002805b0dda02dc39d873f10422044393874f0f1a3c9c6c7925103360f04786478d801e001402d86ed1e46066c07e92cd1dd50f0607883c081af4a4406b40ed81d203b40e2430da4d21c9a06bc30b000a035c0588069252e3dea06bc30d0616003c06384c1098e13143c680d701f601c418087ba861b036418647bb810a12bc007805b016e1cfc40887bb1e4e363c7719251254a3c3206bc00f000a1bb479180d71eed1e3600780050dda3c6406b8f5a81f7003c00286ed1e4a3de406bd2a3033501c60ea81d91e1e4944794400f800a003c03880e101b2035c07d41fb8642035207dc6ed0d461a6c7c58fc7061a0e8c2428d231a4e3f0432886631f7234848f484bf0fd2185a06bc07101b2038406b800f000a1bb47c58ed9061a0c2c1d180871246035407d8189850a3e6207dc4c503f61bb4351869b1ed23b8c6908613053e3e62038c78d1da6062425780fb001e001437686a70d363d3c1d18f6900e23ebc8f48fb909663d84962836706f23152038c0fb031212bc7a784b1096e3ee40388fc08e331cdc38c4ed39da61e32790c3cf0e313c463768f109deb3ebc8f48fb89da7062407d8f7b1cd712bc0fb8f7f1f4d0c668f4861683131e340e8808100b639ac18c82fb016e1cf441187810eae4a4407d800f01021bb41d189270312061c00580f5033a0ae416582cf059a3bc476c8f551e9e014406080a68003000473bc05b00d90c6618c878d81f64a6a18cc1d10102016c3c682ff016e1cfc408877b0e7620843c38e6b001e3da492983630e6e0c623c6ce6b1ed23dec180808b061e0b2416281d1042a0b2c3c64e6b81f63e2a725c3a306ce31524eec6ed253d1e36040805b016e1cfc408877b001e493c13383630e6d057638185fd1cf103ee00280fb264e0c240ae84af13ba3d349ac800f000a1e347768fae93bb12bc25884b70fd31bb47e08fb9250a167a0aec1d102ba03ec1849327001e1f147a689dd1ef61bb473547c58fd207ec7bd83e10f1a121637683a30e06349a1f0cfc703f713147d7415d81f60c24993800f0102001402d86ed02ba0f8496e80b70e7a1cfc41188110f8a1eec7258fc10b3e4a149488fb907ca12140fd4e4b810203ec993830902ba0f8400786ed1c9639ae1d18d270e063f1a1f0c05b0cde19cc7bd85f107c23f1417f84612561363e2638fc082bb03ec993800f1b1e4b74040805b016e1cf441187810eae003c3768e4b0746348c0c4800b02b9392e94880fa9b1f1bb42608fb9256e3dea4eed327001e0014376878d0b46167c92e928513ba0e8c69186511dda3eaa4eec5191eed1e363768fb11efa) (q (ReplayFast.packedGroup 6 0x1a9c34d80b106f200c404880eb1ef60e8c7b48005027a0d9c3978ea4827b034433980c90de21a4c35180d709460fa4027817f08da0a4c22885270bd210b2075c6f109523dec1d1866901ad02c601880cf01863c5c01880b102fe03ac0ee86f30dde153438c829d07b103ae0f28fc081af1bb462e8c5508f6313a058c03103ca1bbc37881dd0b6e1a9c34d815506e20a7400291d11d7a3abc1d1844281231a6c01880d101621a8c30b80cf01861a9c0488f651f7a4b2c0ac80d101623ef4965869b0d46185c37986f10dda07740f28fbb0e06163473c83a303023de457482bd0381024601880d101621edc34d86a30c2e3b149568081038e033c06186f30de21a9c1dd83790122077c06b813d05620b7415e82c505920704165821503ce0afc7b18efd1e5e3b2c7a283e501f2068401e80db002203ac04a42bf86ce3c1c77c8ec30bfa036c2c541e7800a0afc0f38f631d5a17dc1508f6c83cf0afc0f382a10f150afe3768c5b194e060453641e7800a3ad47518ea90bfa0684536413d8d361a8c30b81e7057e0a841858f631eb63db41d186511dd1035e34d86a30c2e001437986f10dda3b047b78f131f6a0a841b38fcb0bf6316c653933303020af40e08a6c81231a9c34d83bb06f200c406880b1019e030c18480d7027a0a8404882c487771a6c01880d101621bcc35386ef03ba079406b829d06e20f64076871882b30de4784836718b6330c1d183b91ef20564638430b86ce11e41d18efe857f12141d18f3683cf001475783a3092904f609e8f7c806300c40a3c6ef08de05fa048c1e70122051a0f3c69b0d46185c37681e71ede3d8c7b58f6d0a9a17dc65341e78d4a1a6c29086ed057e329c64c878b03ce3ed215fc54d1f921e2c1dd415d94be0ee453040d78d361a8c30b80050dda3ab47608eb523a2057475e40319e4e00c415f84c501ad0afe04583070592007c94b40d7806205fc0b38fb901ae1a6c353837901160c1c1628fc10a9a051e192871881d71e2439a4071a5760262018c03100e2074497f407183a207540388ef70a3e035a018d283057e0c2c97f86050cca1a9c34d83790f1a1bb41d180311eca3c247de805f043603e41b38c6118ba1c0c3318fbb04de130c2d1877f0a061fac3a9814680630e8c21986a70d360de43c686ed092a03ac01883c10e82348c07d865106ce3dba3a0c4330746125407580310dda3b24048472f853a3c0a1e0c4c3078102462a6872b06ce3daa018c3a30dda236446e8c5518ba11f42a680fb0ca211fc07c8f6f1f923d6410d85a30a063bcc0a387510e9e200c408871b0f0a1d6400882b9030600c404882cb033a029c76e46658d360c2c35186170c0a4bfc35382bf06f20e8c3328f651e123ef4965836718b51996302830b25fe1a9c34d82bf06f2199238fca5f077a29d223cc3671e0e3c4c07d84788ccb0e8c24a86650cd33da41b38f0c8ccb1a6c351861718ba316c3288f6f1f6a17ec1508fca892b00147568ea51f4a3b02184c3090929181618592ff0d4e1a6c15f83790f1a00143768eaf1ef23d6c77f8f8100be03e41b384850866181426185a30a06051c3a888030efa0a4c7a3821704cd18163768f7d268e1c0c65644859f021a8c34d8f770c2e1fa41ddc647197d0c2e18583bb1e490c2e15f84850c0a01a42628eed06161a9c34d83790de2125407580d5010e12a437683a311ba249c49c89170e5611ec1b38f648c0b1a9c34d837901ae125406b80b1074605d4352869b0a421bc437785b70cca18147dc46658dda31542218f6b06ce3c3a302c54d1b1d1256353869b06f200143768ead1d4a4744725448586161a9c34d8379000a1bc43768eaf1ef23d6c77f806301d60d9c24284c501aa021c47e88ef095211ec47444859dfe1bb434d86a501ae3ddc2908f7d0a12153464c446f854219e2184c3a3061219446a187031db50c2634d86a30c2e3ed47e4854d05420c221e0c4c908663ee47e0854d0f890c2637683a3090a34847b785fb1f950afe0b3817f800a3aea09ecf810d461a6c7bb86170fd23e82076c54d1f35035e26380b0801f131c7a7400581ae03b4002929b09823d3a002c6ed01da003c002813d00e212fc2d1851d078104f606b8f050dda03b48f48477001e04f44ee8f231ec603849288668827b03b409e86ed23d2023400286a70d361a94769925103360de40158495097e3c347b48fc71f8214841b387030a12328209ec00f000a13047a5802b248e3c9a07dced91e2503b607680d7253503b606b80fb1e9e0c2407d80d70c0a49441e080d701f60c24302808924a20014376819b01fa03c402d813d0b46140c0768efd028205fc3a540ed81f61bb400280d7061218140449251057e066c00e802b1e0a1bbc076846f0cd11246321868081db03ec376800501ae0c24302808924a20afc0cd80fd0e3e0c3c782805b0be21994953877f0fd61cbc076413d81ae03ec184860524a20afc38f830f1e0a016c09e8f5b25c63dac041924b24f104f606b80fb061218140449251000a0afc376819b003a1c7c187802b1e0a19943348741027a12423a0c6ef08df114c2378680827b086c041805b0be204f495384b30efe3c3c3f5836725291c7e78286ef0cde1a043018f63078219a67d48f068ccb3ea477f4605801e3c940078f231efe0eee78d864f05650c2607d80d71e9e03ec76992510782) (ReplayFast.packedGroup 6 0xb1e04582c687831bb42af43bb8dda15821d0c6ed0ac50d86376855c86b701a4229415780ca055a054c0870151029e04380a6815b021c05643598d6617ba18ac6b30bd50c2e35985ec86131ad428042dd8d6e0d6a15fc6b706c10af635b835884df1ac43754195811206520c9c08903250666044819884d31bb42b2420380d211520f9c06908ad079e0348450838f11dc00741bd87e2477a0ddc067237906ce0028ebc8337001475b417f800a3ad20b9c0051d7d01b6992806c82b303849734155837a1bfc0dd413d827a06840cf9058827b41dc0d190ac81f701a422c40f18b3e168426f856281d71bdc37f83d681af0f7437c83d4816f453c1b390de8163161c5be4031a4aa09ba007c1551f2a003c0ba817e801f003c06b8155031202140be86a70d3649441b982b30dde1bcc1eb871908fa00c4993828107c202c41f08f831e6a075402e80e3079e49fc92740b1810a494477c8f0101f60f3c0584031801e05f4353869b24a205541b982b30dde035c37983d70e3211f40c48085011200c409e8f0501d603c406781c702b23e0c0b78f3524d6038c1e7924f016e312c39f82b510223b943a781dc82b3494477c8f0101c64d22078d25102fa0acc782813d00621c6423e80890dda066c0788f0303aa04fc94681e682ab035c0079251000a055475b8f871e120a2c14b8f0500ba3d947a88367042e099c3bf87eb0e7205640ed927324c63b540ce807f01ba0b5401e809482b3003c06b8155000a3adc1458f65052e3d4410b8f0524a23c2402e836704ce1ddc41087870d4e1a6c1bc8f8702fa0acc37986ef07b63ce407183cf18960c5415a82cb07423de20aac17f05160a5c0b980eb8dde1bcc1ed925100621a9c34d837902fe02140be82b31e0a1c6423e847f08f603ec0ea8269019e02f40758f331e5e3cb41b38f8f26ae1dfc3f587430e3a02dc06e936101e60552075c1d51e0a494401880eb0366080c07183cf016e493c39d82cb10424ae43b3819d03e503ae0ac80eb057a0f3c967924e857b3b3c7a48f7105a200f40384269a4a200c478280fb01121bb40cd80f101fa09a47978f2d1dc20d9c10b804104ce0ae600893090efd09a63768089033603f4931819d03aa3c1492880310406038c1e79264840700c47ae8ee71e924cfc10b926103b903ee9288ef91e023bec0e580e3079e493c16582cd07423bfa058d32700c2258478380b101f5079e04280b71f16038c79e41dd81e604fa06bc00501ae0a141438eb282ab010400840d7801e4944353869b06f205540ed927302fa0acc92880d702ea062206bc3d3053a035a09ec13d1e0506260028eb281af1c6400286f11d5a3adc752836708f612a406b4155801e05fc14e832907421bcc37783d9001e4944353869b06f21e347ca871924a200c40be82b30de211ec7b98f0303aa04f406b84a903663d7c929877f0fd61d4c09f80f31de104f61b38f5e81af035c632403180ba017c77e400f800a00c40078ea705163c7a007c0310dde06240aa81dd074606240189327000a4a6c007813d04fe3aca09ec0051d621bcc3768eab05d604f2007c005001e47420eed291006106260c48030830f00b4217415b8296041a0acc0e301b63b3a0aac28f0d0102c626287a8806300c4058800502ea3a9a018c0b11e32017c792808500623c1478e86f30dde0f6c78a81cb01c605540ac8f2b096a3dd20acc0e3079e3c6402f82b30d4e1a6c0ac84b108fa3c8c790836306f21c4c28f4159810a038c0e5805f1ee9055601880b11e323c1478e8f1501c63c9404281cb00be3ca49818f74828f0c3c33740d781ae0ee4646413d859a2caa076c05f04d103ae04586f324da0b12058c6ef006219fc0188005016203ac97e8eb705463e52058c0310162022c18782c9027a085478286a70d3603440ee866f06f217c40ba81df03ba001475691d11d7a3a9402f873704d203e41b3820281d71bcc01880b101160c3c16282c904460bcc09e80e7003e3c140e880811cd6035426384c5255a4bf40a38155054603b40754155861e022c16282cb25024a620a3c0051d6205647c6413d81620c3c04582c5059600c478281d1010204f47b28f871e72017c1e780e31cd6493a09ec03101620c3c09e80d123cd04f6379808b061e0b14164822305e6007c1658f0503a202040028e6b027a131c06a80e5028e3ac209ecf0503a202047c5814701ca035426292ad01020744782813d0e7620843c386ef0d0205540acc54d054603aa0aacf3f01c63d020a3c0051d5a3aa496a805f079e493a058c0b101a2033c33786ef00623b42058c0310162051c00281751d6d051e7bc83a31f0e1bcc37686ef07b63ce41e781470dda334c66f8fbb0b121604668852d19a902c60bf817501623d6c1d180311eba1bcc37686ef07b63cbc1e78cd30a9a051c7b540b182fe05d405840eb8de61a9c34d86ef06e20f5c38c40b1806205fc78286ed016203ac0a3c4c70f7503ae072805f03a202047bd83a3043604f439e88230eae1e0415c82cb257203ac0ce8187030603e4395413d9f163cf47e080e3268103ae072815a81631bbc379803107b61bc437686a70d3612a40e080b1098e168c28e837901d502c637982ef0de21bb437785b71ef60e8c7e0854d14fa33d468e8cd31656024c0f78ec680633c9c01881468123017c99e40319f7200c406780c31e2e))))) (q (q (q (ReplayFast.packedGroup 6 0x55c04680891d863b04299893d0d821c3428b851d0a4e0594134891d124e133c37088150f9a13bc08887b511553b160d2819f20d927261d489c89d870e64760c90d11ba0ef44a14ebf809e02aa75ec6830d12142a16dc79105b60d5a116c22d045e1aba75dc7e10fde16a275bc5b30b413ad602f821708a93ace2b587c89d6313140f94eafa11200ec85e474f80aa1d3a756c60b04f5060e0e780f903053aae22b87289d53017492b4ea780aa00ba752c21905a24c62751c6d50d5d39ae0f0810102ad392e28c84c303e5264e25e899294430d0c1d782dc943715e405281c493e7471438249df8ac620ba4e4c32507bd26b612582bc872304c41c882dc92bf1c2438048c98ade1c0242fc6d10c6a1fde383826e8f93137c1e0439381fa064a105c9df135a082c50d83930a8a27ca1c9c7c910be082c50d808100fe1fdc3dd81ab0352257c08881e90e1223241c987b48fef082c50d8a210aca1fdc29989c91b1f161c2d349df841614fc50d47c98f92277c6c789f314421604042808110521f843f785a69b1f082c2a28a1a8f931f242b686ed0416286c408c6b11021264e1f8835a9033029417944318c760f72213c427003610c2408c7070e011fae027849f0fcb0fac21447dd8fa60cdc2c683508fb31aac18547d18b0216a2105c20b0fa11f1634484ec8f871f34276420b841627cc3858819102220543f0820b13e61fac3f289930f8a1acc3e187008f8b020404286ed0fba277c20f87d88f87204440a879d0f861f123fdc4d906111fa612c835e8fbb020404286a50dda0c243ee420b84161fa2334c63723dd082e3e28085102220543f08081103219a410589ad0f4a277c2b587cd0f3a199404187c31b1e217c05287fb1009363e040807f0f7606ac4af81111192096424ec391057d082e5108081010a01fc105882913be15a418483fb083e12744c94d2182a2347636b852099bf1b5c1b94ca7865e035a64cc5870b51319635483dd23de01541f6842898c30d0c1ae4a17874e0b72502c41f061527763cf8793063d258636b815106e524c62bd83c092471c2c38048198212248c40c89ac92470424040807f1246217c0d5875f102e2042491c10914421aec09a88c90dc220543c8831f1261245e2e3802e91b31be433c48998e1a19e2414c5810aa5082e0408085099613641054825810202143d28823899e208690e87e2903302040418811102a1e743e684ef0ff71a343fd4811a4422882407c70d24b120363f787f10f9a205c27786850dc120260998308900f171c2e2802e900b48ec276480389b20d82400c6b30e011f0e0408083075a1f0a3fec31d250d1fee1d28930841715544ef41fd841607f406a47f5826a0d7a3f9c11103551fae04080850ace15bc3ee47e993261f9632b8a168fbb277c3ecc7a513591f465028655142d1f261d887c59132196450b47c3926223243e0c33907490f5e19283d68f77020403f87b783de06a23dac3a707b11ece3cf87a9902e1b823d2c4cf0aa9002695a800901d91e5e2b583a08f1b0fa423581e68f17013c0544789a56631dc1f591d68f0b03640709082807f037424c803f00e11e0601c845f08820c340374045808a02a23bfc59509be0d823bec1e10202064a3bdc10503251dde3578225005e171412f406d879e072c036477583aa0d9c09f477389be159c2c783608c13181c30486ae8ee31734357476d8aee1c021f9c3f507e61aba3a9c3af057908ee11d84850ea51dae1b380f303a6497c09f47698e3210a23b3c69d04dd1d961a182bc8ec719d4380475d81b200cc73b47598aea1c023abc3b105e1181610c82bb0c0a08f221fc3e3087d1d4602a84288e9f1c64216474b8e8e045a3a1d2eb03e91d0617487008e7f0fa4214473d805a10aa39dc6f90d0106160a0933b03091ce616580aa8e6f11bc3c74733875606fa397c04d01ce0ba40dcc1b9014d1cae2f2842c8abf157c23c471d87d210b238dd25b1ced1c661f783ed0d5d1c5e16580a688a739dc92d84528c0b18143c143778ac6169a01ec0dd007a0b5438b436f86de1a841bb471780fe4a4a038c07f00e1162e02f858a862f017c18b4715839249ea389c2fb1e811c4625992a483bb07240ee46eb83924cba349c07f0e6501ce02d807280df016c03741838102060a133c05f04cd026603f80988577020c15d418581020612220c0610881025603f809489070214241443f80c210fa223c061088d11160308444828301740a0414380ba050a0a2c05d028904fe02e813e89030214240409780fe025a347c819101919ce40c87d88cd320943e44665904a1d7222cc81108b1181640887728bdf20843b54455904211522f6c8210f8517ae3da87b28bd31ed43d2458d8f6a1e5a2b2c7b50ec9158e3fa87f28ac31fd43f2455f8fea1f722aec7f50fa1147e3fa87628a03201c4004495900e1ff2249c8070f8111be414846e891f20a43fd448d8fd62012242c7eb0ee911fe401876c88af208c22b447d90461dc223cc80f0d1d11be404868e80231c6c00844598e2e004222bc71500211156388801080db037c02d806c83a7017c0e9445381f2017493a44518aee4852221c08b23f10f86046848c815f021c05740ab810e02aa1eec6b30bd10d7635b835c86bf1adc1af43d5811a123a1e9c08d092509ee033827a8593022c16442c381160b0a162c08b0589) (ReplayFast.packedGroup 6 0x3da622e903c9ecb0a648094f6383663d6e0318f5a9ec3170c1ee4f5b82e240d230ac3011f5106ce30a8171036518567ad86151ebf11848634f5d8f220d5a30ac0692181184630a869d0c213d6e7ab81b29eb30a648584f579eaa019c85982f901c201948498177215e07247d44f55853e42e20d9d0bb02da06cc22d87ed0a9213f42f04f519ea2118c22f91909ea3461423091888bc301a4289d18d047f117c8c341b388b606cc033806500420074009801f0a06149c7a7845f08c23e5c8cc915121c244a48c3919b0a36144c06f81c9085a1cac2e785e1227a08fc357472b8042004c3954f4f80d24632784c0c91e1108fe01b826b042e1c9c394927d08fa051411f8363069e0d327a6cf4d21fa068c83a4f4d834a067c8344f498dc63d1e39091ec9e8b18e42154f178c461b4c78b4f418d761c1279fc5030b413cf638691fa9e7302942564f37a4ee1b8a79ac13902f506de0db81928367033406480630dda167c0d94f338f220d42778cef10dc53cc67988fe31f9a06847f04f319e623f440d18ff69e6306940cf8fce9e5f033406485a09e273aac03749c783d205ea4bdc4cd245524be4bb811110950e1e368838712f50996135872704ca17ba3c0c3e30f011fb6320839f0a6614fc2a38f29138e1fb478988f88fdb271c06480cd0a6616842a38f2f125e287c79886c9087a1fb2798c98d077a251250fc95d077a287a4e3c6cd0fed24be06480cd0a661684797897b0d721b343f689c7087a287c1e1892e938f151c4c683c3121d1fb606480cd0b42019c4ea89c1138e169c3f691c50e0a17f42fb91649e5f01a48c74f2d86ee20ba794c06700ca0dba50dc3b114353c9e3c883529e4349140aa4f1f8ada1c0278ec2590fb20af2789c8e511e223b478988ea9e2f01a40338f158b86184a2afc6c70abe48aa789c4cd2456169c90087ec8b170be42c540ff820a03fc0df4f11a3c20d6a3e3c4c506b5199e06080bf0cdd12361f583e08907120c333848d0f8d3c3e1fc86ae9e1b15ac244877e830b073c07c819f03093c260da83929e0f13041fc83d49e0b1f7c0d44f018d7a1b7277fc4d71dfb1b5c3574ee58e1e479276ec1510dae14c44f44ed38d0a1a1c7694edb8ae616da501c37f144127a626f836113261482313c5c30c4d275e1ee91ef00aa1f924e2c347024a0d7a4dfc3b1014a0bba206c40d083a00ba4d2c04f015d263e366897b8e1209ba43dc87b0125222e043808b04b20bc243dc08701160c9412582ec8c97092c15f44a580f60aba049c0931dca21ea049c4a50a8a129476d864b0732228c4348ef91332024c44582b5144d222e043808b20fd189e31391ee894b192c252886f9146215632c8a268c8b0b5483f44a58a661c2443784a507561ac476e888b239a2652252c9c510de0e6425288430a4a191442a44a5894a3b2441d44a5938a21bc1cc84a50a66191606380c3011226fc2cd8f00894b0e643848087004e00542998efb11162694137864512f612944c7809307fe10a484244a58ad612924e2c86f073202340438027002a02242bd89c5108614cc77d83bb11de222c42a89a50ad61914214898f12f6024c1ff908a938b0e64384886f1dfe1b3c47ec9bf138a16044eb48ef811a02242b683ba90df21bc1d583990e120f62437c50311fa0e6406380c301123bf42cd89db221a0f0c477818110dd276e50189db0b0e27a2501c57d0b12280a781c3e524cd3c060c0910c9dff19041374efd8a061c241cc88431df609bc77e84a51dd61c241378995094b02340438eff08e6129277fc08d010e009c00a8635085a12aa322c7090c8a09ba77ec56b1dd615ac4ca4efb818e030c04680890d3e16841344ef98ae23b7a77bc21107bd11e623c855d09d93bd632e89ee9de715e425449958cbe2652325c64b1dda196432e8a0a9ddb18e4920464b873221dc776864a911b094c1ee464b910e0cfc360864a8c9b429c84d81a120a9192e046808b0dc220547658883111a202c44f864b0c9a45b2446c08d0112132c267879711193bb677688769de320543c8831e9ddb3bb404380891de220ec1d5812b03853bc6421888d0302470440a87e10a72149c449931d11153bb62ba8eeb9d96220a774d30b06a53b2e32b889e8a2f3b2c1d185169dcf093c1764edb8756021c0448eda9dcb196449c4ee3a6260d4a28bc0870112145a770c8150f221e6a76fc08d010e12a2765c08b1d963b7c0d081a321493b7e76580870116414c0cf906e9dbb02340074edb8ae608340e049958cb2265276cc4cf09dd210e04680890ad2210a76ac7950aba48b2769c4ef1da30d4c767c58d0fa53b36043808b05dd210e26c83a08a2f145c1b390912192069482e4517810e022487a9097034a41820b1c3a91085055e1d482ee81d7055c28b832f0dfe1bdc075816307b53b2e043808b0112418c87b81a52131145e28b89079d96241c1dc88e29d970ed41e189729d9319644314843810e022c42148fd91fa21da439c8730cb2233244dca190cb2226a421c32505dd055e3da851702ae210c1e1886e82af145c0af816902ae059476441578046030c0ab8ec30a2e23be47783c313d13b260c08087011243e483281a521351c8e3708723103d23f632c88fc9d8f16042a84ec3811a0224493c4df07410f6610383d88a2f145c42387b5810e02240af816502a9145e46e80230186)) (q (ReplayFast.packedGroup 6 0x10dc02c800908b600d407987270e5249f43a386eb0b0a10d424f829f230244ec0428eb4886f037c230845f006a03cc22d80592356450c73b82170e4e1ca4242927d093e1bac8d98435010a115a0fac0590012118414c8291230500260e480df01e6056417c872725d249f493886eb087a10e400440b388c202cc0fa8299211d07d6230806703ea0a648b141f581be00d422d81f48167037c230803501e6019c02c8715086e458c05991428e2b037c06680c920f609ac393927d1e9e1bac79f908c886f1ba406f845b006a03cc0d28e770e4e1ca493e87470dd6045c28183e189d215220face77034a01fc18081f4816701fc05940ed88b6117c230803501e6019c02c912d223e44d4076907900fe036414c911b0167085c059826b086a3aaa076c0ed0532446a076c067223e00d402c8217090a127c14f9133224a02141f28eab02b102ce10b807f01b209ac393927d24e23ad40a08437016603b20dbc6e3030b133c78b409988be05dc22d80cd0192008400e81b70ace15c404c85730b5e06541f0912d2352444c8d385090a9a06120dbc5390b4a116c22f846102ee06dc38b8715053e46aa38ac45b08c202ec0338013053e458c89a8743033a069484787eb014e0a448d982df22860214258871522f51d0e0e480df006a1d0a38bc0350176019c0108013224a460c8bf914b01be0724216872b0b9e44ec13582170e861ca40ce81a508fa420c38b823c836f0384230803501e6019c73b872724fa06dc3ba9162836f14e40bb829901c200d473b872724e249f4079845b00ce1d2c0e381b68e97117c8ac912d22820be43a541b781e6038401a8e770e4e49f47a7872925921694002845b00ce00840098429092e1dd488f916103921d0c7b785b1033e41f438081b722091d2e3758217087a03b23a4c38911fd1cc63a5874c8bc30e2447841b980c606e481a4513807601fc07981c91ede036c39a8731251e11642f78263027d06e623f846123361784070917d0bc2037c06c80630312116c05d80690026144c7cb90872252128433b870105ce06e2242c0bb0042004c21580ab0b0a173c1658749090a08f2250c021002612847bf45e1800e00d473b847f08c2466c39485e11ef2001c03290e101e6116c3a392c9006a0324010801d00263e14214858509d2421c08b8f6b033a3dea7c2c0c9003a125c24f9087012e06740d18f7b8326442a7bcc00708fe019487080f300ce454439487470e4e00d422d80590042004c8c9808507ca3ad47bc913d22de1cac2f284e909f610ac08b819d1ef612a27c1d1a1232a19448b84f4f83ae14240a0447f88fe3d3a2c2c0bb0042004c0548429033a161204ac2d501293e060eb813e88ff05dc23f4f59a34a118c8d8461583aa185223fc47f00d244ba2c2c4e9022d11fe7c08f59000e01a48c6806500d243ac0e480f301be00d422d8e770e861c9c39485a524fa1d1c37581170a0613a41cf854883eb072407980df006a016439387290e5a49f42f7874708fe1bac08b81f50a0613a42d285850fda15227c0c007019201a400e819d033e064c88a4f7f89f610a238ac2fd0e291f5635f87d50a1506de064801d036d3df699081589edf06947b74f7b8176004c17080a69ef3020c10d84569eef00ec7b7c0db012d3dae01d81a3022d026601080130ade02627afd1ef1eb71aa41844f5980c601a48214007800e3dba7abc06320113d56034806320863da48274f4580ca018c7f84007800e01a48c6817121811d0e3a18e7683671c2c2db40718b8647ba003c00700d2144c003845f02e242fa019c29f22fd001e22d802100263d5c003842909fa00cc7af806308b60084009842909fa3f92019c45b0042004c7a28007800e05c47ab81b300ca00cc2849092806706cc7ab84b7000e019c0328f6b08c2431c84990b303ae00cc82d849f218a0a7c85c808500b20002019c4971eaa03640198067216601640388f589eaf01a48608171000d099639086e2828b01a403286a90d3a1482006c7d30b1a0d5a003c00709fa42ea003c0630366116c033806500b23d3c25b90bb206a43848a8846103ae14248cd872b02da44f4894803701be39dc393926924fa05143758007001a09942234f518d5a1a842904f178e4213b241ac1ef0b5910ee25b805903ae142441a800181c20be42f78ea90e4e000204cc571085101c617c821705aa01c404c843b0e6a4bc407641c78042004c35a86b30859066e0e3819a83673d5c0d98f5a9e133af42ff41b39eae06cc1fd8f76836700140d98f5708b601a4033806500b200840098f170b6616bc2d88f5101be05c429c9187085a1acc3808f09231a4384885915108c2020407c919b0e5644f401b821704d61c9c93e8455086a1baa7bad30b063d3d460b891289e2f05c48cc41b383661fb44fc8f751e2e27c421e861f0d7a270436e88150f9a3dbc22f85271ea13dbe7ad8f569ea313d44d44f179eae06cc7ba862f1e2e1fb40318f5102e240dc22e90309ea327e422d806302e213f481b8f6f0a913c5e3f6845b00d20084009862f02e23d4427e85491e2e10b27bbc06902e2144a7b7c61f1edd3dd67ab81711e9d3dc640a879124193d5e03490c11ed611848638f6b1eae42ea7b7c62113e23c5c4f5421f843e08742374f6d8dba11bc4094f6b80c63f927b1c9eb0caa27d20d9c0630b4a06cc7f285a51ec5) (q (ReplayFast.packedGroup 6 0x197c601508f86160f7431b8428a11b0134054506f866e41ba845c6571ab5379e32b86551bcd3c0630d8f00a10b04447d2508384ea184a7d2ced31f4940c61949030a0ff198c5f24dfd9bfa3a0c32d8dfe9bfb195c32a8dfca0fb195c32a8e08a0f7195c32a8d62a0ef195c5fc507582223b4c804506f84660d42836c3d520d30fe41f590638c7247ba7a7c5c31e9d418660086571875417e91184f2a0bb0ca434050598cb6384282ac6571ac5414e32d8c02a0930fc425e83d4955f195432b8aaea07b13043375031849e0baa817c00712f9406e19b9304a02721143f9891a904b044441250099f0e1b827fbc123005d3f9691886e29fc716a48f886dc9fc3161c72448098aea1084404495f8752257a4c4c007131125160038944930b001c4c24fdd83020aca7e8c17d0f813f362678fcb814a3f2640286e29f8f0cdc1aa4fc5882e1cd27e0c7af0dc13ef632a8e729f771a341a84fb986520bca7dac6c10dbd3ec60fc80d4900b15e440a87cd10093ebe41787049edb16f435e8f6c9f570c7c9188a2c9f530fe41f591ee845f08bc11183dc8e6f0cdc39b920c9f4f105c31341e187f647ba0cac1e1020206527d2c6e10ed720543c887cd0ed53e8676784ee9f2b4c143714f938c5247ba7c5c6250b863e2a006c00d09dd3e3e31d8f1680e318940384f8d8caa30fa7c5c6cd0c19385e2c085871c2d3e1e7ae88149f0b138c3574f7f829a14827bec4e302a634727bdc655152d3d162668f449ef319546cb46918d221c027bbc4c10371257e358895e9ee31f04907879a9edf16f433186529ed70ee469b4f69945a1b7435f8c209ecb04449164f57880647b27a2c1111e893d5620b830a9e9f18a41ee4f458d7e490a7a1cf7123813b8e19b81111dc53cfe211825b06153ce631b841708e93cbe0ed80d49e570cac0dc4f25884612b2791c61f1d013c762fd81cc9e370e141b74f19800e22c278bc24f06b13bfe12783dc9df70444765c00d09e93ade00389769d5b07bc0d346338c661842755c6551aed373632a8dcc9d5318f41ac4e2d8c720f72552c1db0425280e19382f2939338b432a8e2e911730bc32a8c328f5718e41ac476ba44613ba25ac65517c5120e25a848288fb1afc23e475588c23da23a5c6b51dfd1d0e0ef8eb68e731c2c340471381c61c4a388c0610e21032e0f180ca8e6b15e479c472b8e1a2722349c6cf1df50e461d3839083bb0c44756405d80ba07722f6c0d90d2507de04086ed010a3c948f48f2301063c6c9938f1903ee3cac351869b0bd91ca637681990056065c0688c77001d1c961d6888a8e43197c76547178252280a38ac61712551bae14e82a30cf91a5e32184748c2f020404187c08bdb17f430b820a8b631c848e145858daa0dd4250c6ab0c2512161a8868d09d91206356837488ff496c037405180a204e223ec4cd0a1d110e36386bf0d8a3a7a21bc6d50b8618321f0cbef1b7e044455240e5842e0c04133404581ca0112135c4d90781098e35787190453172c01741cd8d76471c38241b98e1a19fa0acc2290885032e25f85590b3d02ee1d68f1c812b15cc1d88922803f088413d4009809e029a003c0090372001c0328177219d001e00f8065001206e423f800700ce032c01a8461012a125c05d90d721e6417c14f8f6f1efa437205dc095092e037c2308065019a0324033805904c6435c879849f053e43bc86e808509620f9417c81590e4e17b42f78481039a152c2cf90f0812b116c06f8461006a019405d80670042004c13190d721e610ac2e785e5053e434c86e821704d61ca4964847d012a08f439c905e85cf15e40e240cb80c600240328ff0812b069404a401f80ca00240318ff108b611fc004826300ca06e400380cb00ce0084009801f006a118487990d702ee433c06f8539085a1cac2e790d3042e09ac394847d047a0b2c14f90dd059a0b0c86d426380ca3d1422f90e883eb15d418441c78d2e1a4429040ed899e13b205ac4cf0f850266392870480671de4133400988fe001c0dc8009013203b40bb80f308b6019c03180590042004c0e3807f0076412480d900909620f940e481a501b602d424b842909d214e429f811700661d1493e845504c6077205ac03b00fe03cc0e480db016a3dba0e3c45b02ee03cc03380632092406c8048fdd09620f940e481f5205e071c0a087550f56111c2fd829f209d071e031800f0a0614248268f2f094205dc03190090392019c80d81c70196007c2d8870105ce0b0c3b5902883eb0724031904909620214033901b01e6016407182f91e8503b6066802107aa026400481b902ee001c079847f00ce018c02c8497093e07d41f0901b201207240d280db1eee02d639a92c9251e03b40a080b5086a144a1f0c00900c63f720fac06300fe3f72059c5210a91026623f800900c602cc81781b902ee3d5c003809905f2038c0658063003e07d404182c9205107d6031903d00860f8c0e480991eaa03cc02c80ed08ae085c7b240ed8e9a03b4996403381e63aa42f785030e8a00ca076c439028102ce00481b9053e3d5204cc06700c6406a019c3e1022d002623f8007006a06e40bb809901da037c05980091cee117c0339159006a03cc22d80cd01921c9c394927d0bda1d1c7a786eb0b0a458428184350872125c24f859b22ba152c240400981be117c01a8059001207d421b8e770066) (ReplayFast.packedGroup 6 0x4432873d11122ea455c04890e69c33205440987910f9a471498792e525fe1e6c0768cd29c2f1c143618d3d077236aa04cc6bb0131000602f800098eb33741e18c748993385c70c41f9805e07e499684c883f300bc06a81f9031606fa996c599031e0e82995cd6b0cae36c2994c9c506be0d140174e6f9c0611ec7375323839a4c941e19322a64b31cc3318c70a647336c3318cd8a0ff41fc5f3531f945a204c1dc83bd238a31748b18c5a8097012c67e53198e06467298ac6b3061e051c16484c1005a08bc00784290ce21db24f2c9ff13ca15f44ea53138316046c0fc8154a62303540c58154a61f4c3c38249238ae6248a987c3bd0772315c2c08c54a51334bc6928581251148f636b923ca61b34343cd8c12a61735147b88c48a6130294779530382a20dba974c129057d388e690854898a70ee41de8c52830b36cc6d68d591af636540c292389c3338642c48e22a493492497452ff999e0f0c63352fd877a0ee462f52fb9b2616046ce52f98aee3ec60bb81c4840b08147d852f5838205b40e152f38ada0d82977c339066e315a90ccccb19a6333490c8ccea5d73b8451652e99a9e362c6cc8d7f0b124b9e21e918ea5cb2f845eb8bdf17b22f6c2c09218a5c7139c1e052e18d7a398a243d1d90f12121c8ee52df8da6183a43ec00710f94b7611982a4a5b709c41ba52d987d2080a961c6c525854b5e92d86dc9db707a42bd8edaa5ab4adc15e49358d8a24d438252cf8182168a5b7c4cf16dd4b3626784d11c3d4b2e0f49276a58f18845eb42298b9208a2962c41509454b0e90084d10b12143409d8378a577103c1844935926a1432131c6d304c54ae63869310a56f090c128802ea55b19548ac52ab8732203a93cc6d724f14aa632c8da2a54f2e7432c8e94a54b197432a8ba4a2c31b048b052a3866219f2950d20110254a7e05082e6a29f453c74b468f866e1b2c347529d880637b294dc6850aa102c62c080b0a49316049245299880603b22cdc4bf0b353c3e2608f0f18ed4a26944921aa52f15f42d452958d020a4c23a529387e603ea948c0c10b4146064159180862b094c18a528d89c21aba945caf70cb22fca90cc3ff243203b2944c7e30f9e03b28c0c6c50b0e4602943c39f04dd4a1620691eea5070fec1ac528190561c1293fc4bf07a949f61ff91eca4f7137c91d5279871248f293ac659162149ce8f986e0a133426432f865716ed42666f4865916b9424684c9090a4e306fc0e180e70155490e00c802d08512e2e02482a8816b02d45c54ea38d66170c7514b8b9716195c32c8b609d8f133c7635215a4864852936c63924d709541ac526988220c2a933c6c10d7a324a932c4170cd13c962bc80a11e4945768ae8e7aa4c712fc2d05261930a001c32c887ca4bb079c308525b8d761b0435e8cc288a315dc09584511d7e070a92cc12b0611495e92b8c2d0afa308292bc5870b0230520a2c0c90b3e051292ac089010e070a929c6c10d7e31a2928c3070585493e20f83eb07a9492e92586570cb22db2925cba70cbe384a856c27f04dd39362938e4c9c2342b47084f2d8b0e3cb47a04df98daa09d42e186290c1d2e2e5c5865f1bf1489e265868d244d49262c38d7c9e23171c2e18f10a48f16247a052438cb2195c5b1523b8c26183c26281e6a46310643135227a44e0c22917c23325a5263e318898ea4471aec3608cc6a43b3f941ab52159bfe197c5c9520f8cba2d1a8fcc5c720c53f862c08fe09ca716242c08e52a3e3196458451e780f61a5a8f2c12b1ebd477e08490089ca3162472851d1a4ee1b828e6c1092419471e2e3824507b93e1e37082331f0d3e4e2e18f92a37b1aec35e8e0ea25f16f489751b38da61aba8d4c4c10cf9469e32b8c86a34b1b541314b6f89a22dba8d0d06907a5432618990c8a32b196c5fc5185a10a2a5a8c1c4cd1c99144e02f8512a30342fc382517f97161974738517b880613b28b6c3290e71459602a842ca2c7198c3618704a2c30cdc405922ea2bb19645c64b898caa19645c44bfd8cae2ff26fbc6571bed456632e8ba6a29f19645cf514b81ce029a8a1d1132079450626086789da33b4427a513b8b0e1c12897c43d0c3e44ba89ac3fb20c544be89786e0a267123c4094ecb84660fec765512f903612542ff50df8caa437a896c3370d9211ba892c6591c85447e6bb911b8cb22cea48bc35907ba108c48b5115a22a446c32e8e36a237196488acb750caa2dda889d32b0d01442e31c8680a20b4cd434050fd8ac6363a87bca390cb22aa287acea10cb22ea2879c6d506e943c632c8dae9f4313347d0920ca1df36c432c8b4aa1d72bd432c8be6a107170c36a9082a1bb437432a90eaa1bb43745704237846e406e80d91c0a1d7197452350e9866e4c3286fc6591685437632c8a42a18f1c1c86350db811e06b20dcc32f0371435e84290d3a182433e582865d187543260f483d083f70cc40fd507fa0fe2faa863c6d10c8243161c5826ea183195432c8b0095f72bec32c8c0ea17f198433c50b98cc219fa057c04d015d28ee32b8a3aa1670cdc1a84f0f87ee3c3a858c65f160942b632b865916d5429638386350cf1426e3118f4f0c2209f433e50998cb2195c57c509386261a02703c4c101a92e6e8498b9b0cba196c5b44b9b9736197c70350978cbe2ac2708cba50cbe3842849c6570caa19645b25091960a)))) (q (q (ReplayFast.packedGroup 6 0x2ac13e82c50626067435792cd069a04140818155012207a492592490f5e3932228d37f08a200bc8df92088097008429c832f064218e41ee85c704f61aa419883591d7e008421284130eee1be499792cd2496384492d9221102647143bf930f0772012c9b0477fa26e4d7a28dc1770a351dde2bb812b25f2071428dc1750555098e1dc81e5a6da4842010c02104c618e434086f90dee1acc63291f924da0d648f785c503ca1a8c34e86ab07123ca428d811b005e022404392f48a370e2479486f90dee49543bb84f182960dca0f2d23f04661ce40f242638c7200841ac829104fa47bc34e86ab06e200849368331015618e41ac829105260c8419791ef0b8a08cc8fc8f9318ca0794385826302364784337867884c708240aa817b0a5a39aa0f2d3231e424cf496681e523c200bc06185a083cb15b476140218c72098c38580210d0106d60b3836e83374cb498540218c72098c1988ebf03360084190857323d60fec1c48f2909e210a401385c520d20f7414981e5036a146a0f2c20903c913c610480150092014c0f2c17b02aa053c3bf9244833715cc35992e080430cc4190832f04c647ac31c8c650d66386411982550bc60914149827d052210a44eb834d0336009c01083e90d5e1ae42b983fb1f621b4c30886610cd6082406a81b303ca15ec0bd810909e2492a7d8c52d0db138661988ebf0642098c1fd86390d660f7435186ab0d3a1da400a801300a608240aa877f0a37146c925477f8ae6063406a85910365146e7089221016b205405a909884c7098c378851b0c7231943bf82550a920e24888867d098e4c0c139866e8eff18e434086ef0d660f74355869d0ed201241c482ae8a37146c13146f18c723d3c2e18275270a095439f451b8a3609f414893030a91146e31c83dd0d560e244b0854884c747ac31c8c650d661bc43bf823304aa178c12293230852275c1a68027001e098c37886390efe178c4eb8c650d6648fc00791eb048a0d3435786d904663c8428d93688eff1acc31c8f4f07ba1a8c355869d0b8e1da402482a904f60c4433e46f18de247ac31c8c650d660cbc19883211c3208cc12a85e3048a0a4c14893230852275c1a68189004e1c643bf826384c615223bfd3230db23c8497983a10efe078c06a4f21a4963844910921925f620549b687910f36424270cc6f106623afc190863918ca1acc7a783dd0d461aac34e85c70ed209ec02480530556386478386750cde4cbc06892f31e41386633c86f91f611bc631c86f70d021bc431c86f718ca0c8470c82550bc609f421483e927024e1636a8612a70310a41f4932f1c45386619086f10c721bdc6328f4f07ba171499793830f8e388a378c6390dee1a0431c93810ada1bc437b86b3270a10a42e283dd0466492c85f91eb085200b41a687690d720fec7088e1924414e161988ebf064218e42b6801904aa01247a7827b05564e0c33780d11e4305dc79053838c721bdc33c53818dee1e62991cf191312001c80d88e481df01dc0774f838dc220543e6932320364d32655cf8319554dfe2bb812b24a94df62e3824707b94dee99393770c1d08be11782c8a6f31aac34e8370a6ef19b416453478cea426a9a1c1db24893b0e761933d005d4cbe33c84c70cdd4c5e9a38db2a5cb0ee49a152e18e16082449193170dda0344959d2b3001d423e2e3908ea4334b9491088150f221e6c66a8cd30b024862946c6d72519110e22192e0a503199c33f4e5385e20bcc18e82c8836b014c0da842907da0e8260fd13f21120b448b944f181324cbc94087910f9a394c27884cd183d4dd65a393738cae2ce29b8cc430c3e2fda9b7c41309b60c229b6c65f0cb233f297dc3b924232cc432b8b268097197c02551378cbe19646b34ba396f22e342678ba29c2f2fa497d8cdd2422385a322d1670c8a44da944d32f07724a229b5c6670cf94d3e046934ea6d3319497991a920d90516354869d0b8e388c29080eb02894d9e37c867aa6cb41a48d48c76a6bb1bb49ae5361877a0ee4585535f96460f0c586535d974a3bf2693cd2701da34329adc79126b20f0c3cd8baca6b32efc80d8c4aa6af0ed45de527b8d3e49ea971c61125be06f23d7c7af24410c1e0c792e2858b0c1c1624efd89be3bf292ed2df24b94c5e380931703814d5607883baa6a301548f74f21802e049c790534f87d600ba847c019005a423a655cd25078632aa9a6ccad01da325a7a5cf4b001d394e1a8879b066e317a726ce531c9a161c7364f83a5fa394c7c18daea59f02f4967534b899e11e2931d26307414d2666c861f19954cb69968ba8a68f35141da8cc8a68b33542c08cd2828b1a743548f7f02894d0e1de870318aa486c6285211a4221e6a9a0d0f116914cfe635858118d905168f08145005d4cf62b684e7031e4b3499dd27f07414b362b692f307820f540c791e0a3074b348c18e28a67306341e053358daa2e943574c75a5fa31d205bccc91d42385473f847b016d31361dc8c4ca2af1aec3708099102615ec8e29157261d4cce1da82b5198d4c8e60980ed18594c7e98f9322a6631364979532f9af20ee4685532d9d420ad46a24f858dae3e128bac3dd0d560af2886c345068e00ba5d2c34922192e8e5d28ba316662c1c5bc85bd0d860ce423c5171829a05ea8abc4df25e5444621483e91c4544361a5802e812345c48a990e30122) (ReplayFast.packedGroup 6 0x32ac2dc846e8bc3133429e89a88bab08cc90e45858d561a741ba4473867211ba1f3c0070ba90da61f3861906d2385c4fc86bf0dc2204c900800712fa14f44d4847d0bf627c423988f113fe0f0c494447380d2019c03283890b090f9e003897d06d2385c4fc86bf00ca1b7440992010a7a26a4266847d0baa0f9c2f090e487cf11cc003897d0a7a26a470b89f90dba204c41b806500b21754872839502ee05c410f88c321a242548b080df006a04341f38f128bab190c4be4473800e25f470b89f900ca018c7f58ff507120e5414c84730c7a23c44618fe91fda27ac2ea916086d3019c03290d51c2e27e435f8389072a23c41b488c28e4715a43804369866e1c8c1b44e178a8e40ba693c0a905e532ae4e0866907f610648f689a897473d6c18549ad845a0b2248bc37f05b90ae610b82b901c903be31780ee91df0ebc974488d8c864902407c57525890c1e2b683068eff0ca412582ae8e5f0eb44d6467589a206042a84521a3de471c206437982220c7a163c3ad0e0107760298428835f47fc18f418b8a7232520a6d1050cf102ce2e1888c804318e401083af04a645d41ee86ab02e20d7a010c021016605261d880a5049e3ee2059c0210af218e40598eed029a05244a28007131a0ee4487414d8e16444c33c8f93207a128a0a4c639004215e40598ef904c6471c208802f0c721c2c3408331222619e4104811b0a5a06cc8ed84c7031605240d7866f1e9e170c13e923a828b021c04684aa8203022404683a081ff0dcc13f8378816f2e947c240b3804215e431c80b3083e4792059d2610042098c2bc8639238e02cc8f786a90d461aac2e280b7028a00bc8f08089011a030c07888ee816f18e405991ef0b8a1aac35491c70042098c2bc84ad010e00bc08d80ff0c7247bc2bc81010a92171434e86a903ba128a059c02104c618e48e38411016e1aa435580b3028a4d3c01780890f2d05162bc811b060e063c08383a1029a052424485a0816702dc010841104c602cc01180c3018e3c440a241dda3d2477429041458b3e05142a4418582960dd2059c639004202dc2f18411122e046c35586a9016603fe083814d0a9102ce31c8021016e178c20889170b861a7435585b90d520fec776817d020202cc07f838906e503fe2a480ff030a332473f8e451d3e3124364833726950616944934081ff496c37088150f9a1f8407f934d030a0ed469340ff81fe4b948ab40ff83ba4c7c07f809883bb4cfc1e1934481670404010841123d2477405940b7804215e476f80b681df0c84336867c816f00841318639238e104401783dd016e1be40ee84e7031e1e5c3f58489222603ba0eec54903ba1be408d8ef30e5e1a04149829122e1077663b84c111b102de01082630c72471c208802f023615e405b84e7031e1e5c3f581c2816f02dc2a441af8d3e1a8408340b78042098c31c91c7082200bc1ee8eed0d66053433a80b70712066e5d28cde816f02dc01740ffa64a0f0c9a440b78efe003c1fd8579095202dc0a684e302360fec1638579033a07a40d781070d4205d407f8763055a0c440ee8205098e3dfa07fc2330cfa0c4c13e860f21ce03fc877931724b63f0207fc0ff17464bf487840ffa4b61b8440f85eb07a24c9480d907e816f003c271811b046606fc8b880ff02fa0a4c357867d0d7219840cd80b718e91dfe2bc823307f60a4433e866102ee003c271811b037e03fc0be86af0d721b4c0cd80b725fa385a33ac4e3023608cc010841107f615e431c87eb26ca31dc8f491dd03860a442608f7f1efa05f48cc86b92632066e7c1819a858b107c8f74263884649b20fec3891e5103be046934f26260354102833101dd008631c80210762093c19490311e9e0d64179804f262a19f20fcc6d504ea48ea0d8c5c5082647ba081c3ab041a203a055c35907ba17142144021804218e491f924b0123098c3d7404b884a49b2010c0210a72012c7c9802109fa13dc0558f4f052209f4149824504660cc475f84250826170c1628639033a040c91d86a10daa4c8c0fc81b102ca041c8f0802f0e86210c04889db11f907e60aa8e6b02f5040e2938020816f02648ab933f07864d62055c04b1e9e0a4c148818904fa091411983311f263afc01084250826170c162832f062615dc31c86b312461c0433a934725be183c92e92e309861ae436a91e12662048c93881c5020207a40558cab016d02ae3708fc1102a4d6c995404b858a012c05585c7048a09c41a48230815718e402581f9004213f431c8321009607e408183311d7e008421284130aee1dfc0558023003a38640fe93109c331c2c1988639065e03448ed81b303d20c4c9258e112442207c2f583d10f5f44dc9ba40aba3c202aa3bfc6b312461bb48d0800e83f30d648f7827d05224de2081c04b058a0c840108639082610943bf80ab26fe040c0919261174a07e4017477f884a104c31c80c7019a2e940fc8413084a47841c4814b0eef0dbc13e83dd08a31aac34e83728207109420982c506420cc49bf85270712080c7948ba5020607e62e3824504e208c2081c577084a149c75f81c526fe104c359802f237e05d499e818923421c0433a81f88097008429c80210aee18e402591e4815719bc46c404b804213dc31c833106421acc010832f0096095412282930522062411993230826178c29386d908a21be499782030256)) (q (ReplayFast.packedGroup 6 0x20ce85581a1213d20c6838819f20c91d260d190f88a9b41142a690408d9f0e0c65345f383c6064a2d8c5e30be5157e2e1862507b90fc625e83f101f513c672185391d15112e1d4832505d5106e30d8600857f0ea41cc92b8843f04c415f40b38abe2dac3678b5f0d7e02cc57c8619043e2d34310861f16ca2d9c7c985c31e9e08cc8748b1103f206c4378421f8c32087c9208b38843f087c3998b10843f02cc57c86cf16be157c5b5821f0c3201ec8e188150f222204441838908362d9430d8b6704ea0aac119874888370e24334926d238e1aac34e85c509e200ba10fc55f16d6087c5b3861b16ca10645ae83fb0d9e2d7c205c5b123d9087e0598af9043e157c5b5840b162210645b285d92035102e10f840b0836220444186d504ea2e942258b6116da1b3c5af855f16d64b0c40991c28897102c20d888311022e9436a86b50d9e2d7c2af8b6b0dda13642b486af0a6a112a10fc3fb043e2d720c3c055030e097a10fc6cf16be157c5b5821f16d91e0610383ab25551d263cd8b268d9f14c40598af90abe2dac5a6862116ca187c5b38b6d0d763d3c1198f9321d22c4429386f08be7015412f455f873e157c29f8b5c8abf157c2a28b628abf1864383826f0d9e2d7c26680b315f21b4458883370d9a2d9c35c8b6d0b0e151c5a6855f21fa17cc7d74397872e094c3a482bd0df21d9e3b383dc8e931aac1ee43ef872a0fba059c0b3162203f459c8733877a2db216ed10d005e047416e46638e1619e207ec3a7071e4ae2059c0b316d61864368866281670d0c1be80b301fa2d9a059c61901662e6a331c3810fed03f630c888111061af430d861f16ca2d3412982bd06ba0f741ac91c70dfe0424206841901fa2d742f0930716c10fbe12991c70b3a0f741ae83ef00a6047401745fd826a2882225c6190a061aa42f0844b06c22db48248f070bf9112e0f185c316ca18845a6861916da1684335844b0bf9184635e86630e0917f633e8611065e2ce413a83bd1621178635483c107420fe493f450da1260f42283c1ff01ad11fe386832f0c7219ea1edc65d14810efe386910a86f70dec914426b87520cac38683da843f3d1c91041db83b6064a0f8c05b249903362b4826a81933b5418f406fa4ee470a018c3690a1a178401888d5238601662c391f28063178428680cd019216841b4803100b207c40b881770712223c037890283e30da41c48007111e240c47288f9013219840f8406f9382001c033806500c6161c04c821f21b2448480e806f2169087e03480650bfa27ac89890ed218601be06f805d006a11fa02cc50d0bc200c41b491c3000e033406485a100b2161c1de80990cc21afc1cc894500de287c0f8c06900ce18ca02cc50d0bc200c41cc893f12dd00c61b491c3102a1f3400380cd0192168401880590e6607c202cc03106d2470c40a87cd000e033406485a100b207c6435898c80b3001c034806700ca161c04c918f22a619844dd836f11f218cc472403186d2470c40986bf019a03242d0806900ce019402c8f290e92223c418890311be0264871918f22a607c418284b9077e141c4dd821f00611d261b491c3102a1e4435f806700ca018c19b873312de42cc7748233021205ec0f488331f811cce033858713e1178628688bb0bc204244ea86bb1eea247a2f0c5e113ea27522f0c50d117627541b485e123e648822f0c00712f227544be853d13423e944db88510bc215b410387328bc3178447683c3123d1786064806500c600741c2817b040e064a286c50d1d7e273a286c0cd019216841b4806700ca1d240b887810fda233c286836f11fd14360b88e4d145e219428683670bc11e061b48e1711851d261b48ec3000e1d244aa87ec8e9328bc1cc8969077a1d22286c4cd0d8a01a4033806500c6143449a8ff321b243b43eb84b90bfa037c3e6878123d93b0e1b4806500c605ec0f48ebf1186233c4328e4d9c9a26c2432c06700ca16a43f787cd245a21944b48e1986de386275fc3691c2e1fb2726c53d1311386647f83bd145d385e00389558a8e2552655c36912d21fb436789530b0e25ba49fc3b5127d16ae1c4836e83e320742b181f10b55253e1da891890670c4c152406f9066204c90088150f9a019c03180590a7a253c91684cd23da0434286850b07c60d9c037901c93ff14c44a249f991da0ed448f49f592a60ee448f49f180ca438c1b3915293d701a403190450bfa41424f2c111241926de088853d134121ae29e806500c626dc9168109022205ec103886a86831334285406f902a204c40e87cd0ac647b42d4803901be01bc39384550682170423749c18cc202624ddc5fd1e3921960328063021204440bd820710c924a61cc89289353117c8d5497d86d227942c38581137525564bc8587131924a60338063065e190c15648f1883219a2461ca2f0b0e273a447c8ed0b0e240a41bd27724710f9e08884f486d3001c4be83690a6227021b4cf6307ce27c41b48503019a032403480670c52170c9c288f113fe16841b383690bc20e641de89548bc301a4033914d0a12454a1f3ce1713f207f4478883707ce230c19b800712fa17847b689f487cf0f9c0338063072a0aac129824b13d61974447483787ce385c4fc806700c6186c4f588371186094c1ca82aa906f07f44788e1713f2187c4be861b13d6178428186bf066e1b8440a88130f9a) (q (ReplayFast.packedGroup 6 0x230441f88b5119a11ec09e444584a63d3a09ec08d010e022409e844521fe06948354445811a021c044813d214111062ba841f02890b56043808b0ead03c600a802501e10a2e1d88ecc839f0ca40b5c9950e4202ca078c32904bd03ae0468087082e129a049c093144e03ac0b5817f0ad603c20bfc6ed018e030c046808926a905ae51389fd1462031c06189e30b3e03c42c0808d011205ac434817f127a0604327911682ff21a404580892212060449e416b811a021c7794093818e009c04985470a66079a0a0c08701161be417840eb8126031c01380eb0a5615040f340eb9df203aa078c657133103ae4cc8657144d03161948a2f1d99024e04980c5218e0df41a1872f10dd0316049887b1d82024c43d89068127186404983290e763b32049c093018a228c0498855018b0e7c86386190282073c8638619028203ac03580c50d9a05aa062c619018a431c03580c70116009413d82ad02fe0ca433780f10516229c4a1428b87720ef446e417f82fe288a0e7c973121a0f0c471417f877224ca0b5c0c30172021c0118015011209bc2a2853f0dee1be497a82131e69055e30c84611eb105061c389ce81b712c478140938126431c06d40f1839e17e42fb914681b7036c0ab80f901e2024c0458a27143a228c0b5893d056a0e240a0416b81b6055c07c88a3144e24f415a817f02d609fc57c417f810e022c145817e82c3035c0b0836e839f45dc2fd914882af024c863832910dd05068a285fb22d503c604980db0c32420a049c0db0c32024c078832f0282073a078c0db01260b5406380c50cde055c0788ada85ab0a4c14e8619065e0f7434e87f7039d0b367a6883282d7021c04582d502d63f4c1668fd682d70b3c168900e8127024c0b581cf920225b41da893c82d7036c06380c50c32050433787070cf5055e06280c70cde009413d8157164d0506383814081e303c450c81578bf605aa0a0c5c30d9a184c8568f608127021c0458157012503e6043808b1dcd036e06d80f90282274a0aac6a10941050638380c5004a18641cf807b04de05d4366816702de09ec4e78155028218744738913076a251a0aac0870112055447b885d0a2e24b20c1c08d01121a7c3498567074105fe140864481b7036c07cc0f9218e05fc0b1865d114505fe518893d077225b207cd0c7141d036e06d817f01f205ae062802504f6022c04490151ff2273c1d18ec081f317ec50385fb0caa2862078c0eb018a009413d80c7011619bc07880f90bf6050647d8a23078624ca07cd0150ca2407a078c0c5004a09ec0468fef203221ac1b388fa81b705fc4da8b3902d203c406d8ff081e3022c078902901f2210c0468087004e005404483a31f9e40040b58541085a3ff42538755028105ae06380c30a661682078c0f91086031c0138f4b0186023400a8089030603c42d0856b0a5e10bc0b541839086009c00a8541085a05ae3aa891281f3031c061859f0a56168a06dcb3903aa17c4030808d010e01f4045808901f2412c7ef9005205612c41d182ff039e1ee4957926f256a060c06d81a3201605ac7f341cf811a412c1f284b1004e0054220845b08ba40fc29f842c81f307542f8808d004e00540458089096e142407c9001204e0e8c17f81cf088e11141f1845b207610b442185370a4a23f20e7c08d0116409c0438fdb096e018403e87b9255e4afc95a8ea501ba4044148902c81f317c404480f92005050624c897481f3073c07c85090e221ef48f1814096731b3430c87f6914f4ccc4534af98116408a4dac9b5071226d4518890107320ef44b649b5946218644da86d50a9926d648083bd139e25b22a6c2750c261aac1b842d59faa403416a902082ff186457c8b39144e02348208a0f02fe3be42a68999136a262c200903896731864366839f0fed2be657c89d3073e2ce24e9ca270caa283a4dac027002a2664217847b1086278a2a6c027002a3be41e7847482ff28c4507817f018e030c0468027002a02244fe854d01e2167c2b58843133210bc4da8407207115360448fff011a41142a6858713c6274c26f8268967318643fb80c7018a0094368866f04f62c9e82385f9202d2be650e839f20652b6e0459025011a41048238651144e3e2c50c4a2f8df22552510c6ff0df2105c31b84ad06b20b943404a1f805a00ac1a649f584ea0ca43178389054d27c612588ee93d715d420f8f5b140917ce01584e50f2e17cc1b042478b8e091c50249d5875a092c1754353867a042c1a945eda64217b24e7c1630125124637a849093831fe44ddcf330d16177a10ec0e11f11085e10b821d06a126de36092d1216525f62ef868b06a12556321905c861b0c34039493f893e10ba49acadb022238c248fc6b30d6a1c7248ec65715d5240e1908273055923fe336867a87030e0442f476da2aa0d9c87245578d6a0ec43b643f787ee155c63b473d80321cf205bc0b7005d23e636890c491db01ec15448d5974a46921e7c42f0a6a10aa01ec3cf05f600f2391c6b50dda1c8a467c5811e8122ee35f857d23e920c68f684cd24051d2645d87491061230e2bb83088ecb0df43b248bb834a20c2455cdad19b20f0c638488f861e0b22441c38304ea0a9a440c581238a481494d870490d721ac8ad85f722bd21ae2fd85f92359219643281a3033e41ca432d067034a43ea419c83320ad214648e81111155) (ReplayFast.packedGroup 6 0x44ec30ec70d0c3a1e62303c4df0dae1acc3e483610efa41a468e89e90c0e3e4c7a78055266911fe582847f18752c1632e82bf16092266623856f18661aec4da861904d64b2c36e42238446223a416c6cd1ec209fc78a43778af6311c35d83768c3b18645828c47105a197440b8c3b145a18d462243778ade18742818c3311320ddc30c881d1ed23a9a44cc56f0c3a30cc623889917ce29646224be78e0e09bc47c839d17760ef45f348998c3a1a7444c8c0f1d4a31143668c410a8e2fcc21e883107f6100c8f78c3a9d4b15bc6198a59a3e6470a44ccc47113229645e883b907862f9c5dd870d07b30eac1ec4899913214fc62248998ade30cc8e18099103a19842b1921f11322f9a30ecea50c393aee330867c9d4b3a9460e8c470e1a14cc62290bf01313a967528ea78c823112752c619188e073433081b90ee5148631e85209cdf06f42514e17882e18f478b4e078c7a2cd23edc2751e3515be2a2856f18891dce3ed8be68de31bc47c9456f8ade18765f387db188d15be30e86ff0ade15c42b38c0f1806196c61d91a121220cac3b9461d8c3a381c1598e171806393610887d69c2f125c848865b1dca1acc61d4e078db6150c30e8021041a30ec3eb905291931ad44644773988e18743858e07145a20543e68773180615c425191cb07f60d840768c288ee7385c8f680ed183a1dcc6144e178e160ffc2038bf3187618dc3404e078e1627ce30c86808567296437682b317a2060461447db87722f423ebc70b0ae216da30ec70b0c3a19e433f86390652433a30ec61d188a15ec3308099188d18ae20f8f928c3b14ac2bd870b183a14dc2a08c0f17e618743158679188e19843eb87cb1eae47b461d83fb1f251f5e36289f28c3b307429b8c0f099a15045f9857b18821b1c21e922b0fae1f6c3e684950c3a42947ab8c3a8c3b31042a08bf30e16198430e8e07187518762dd861d0bfd381e31a90a5098e05321ebc3a90e1a0f5a0d3c111034d34fe2b5848b082212aa68dc655241d337e6bd8111153d33262cb883a994f172c1644c6d849e3d3c0a3903098d318e477f4c5b81064bb2626c6ed1e3d2db619c8354870f18ec1c34b6b8caa2d5a5b3c3c316652d9619f880a96c715ac76e4b5d9dc248825a5c6ab06960d249424b398d663cfc9ae4b35882e0d62593c61b0d7a4b4a247c6c72402123c7844af98d8e3af43004adb832606640f18360859f023c1678644946312b42b58c77094d0f661c283d8944f18dc1ee4a23876a0f0c6ac40db810a036a05cc0b90186084a50ec271247928661c482732605283e32d86571d2d282e1d487229177201c12c830a89f713ec2ba88bb0a7e385245dc65711750fce1f98202917713ec29f8ea089f7282c2b48e7d0ade3a2c27d853d0a4e378c73288bb0c42187c74b8f931d39282e2b484fb0aea15bc5078e6f0cae37ec29e85271b7a37d445d86211416382a507c575141e195c29e8dbc941f15a427d85750ade195c6fd8e030caa382c7c98a0b237a1b7440a87e12376149c6fa4a0b8c32187c8f785c31c1d104e12c86ff08261f663ec835e940f139c27291ce93fb314c63449e398ea33224eac5811d761542477c39511dd0fe61fc83d293a71c2c8e448c98e1623224e7c24d1f71135e26b84db03f1148629091c7100e103493549b58e1a0cac34049af875a44341af449d874e12724ccc6f70959261e1a1837f025a0d724bac34306fe25824b9c389260506fe1d881be8c6709d431947e9875a1fa23b2c3ad04961d924b6c08d00ce0c44703494782221a4a2cdc1e30b35250e34f86ad06e524fe31c83ee89ff044491a84f48827104c21284ff265104861d6834702421fa23fac6ed0ad60b1e35b82c68eff0e543bf43af875e1fd249ec6551a5924ce2bb9258923f08cc50249139f4e008212bc257026e0d7a486c24f1e9d00f60d2803c920f03cc1b382b892030fa40f348fd897e156463b48fb98ee0f542b583c091cf182c471c4c501f51d0e28c874285f7072c17d85ee8e331c64753400b8016099a1fbc4bf07ed237619489d488373c04899841a8c9b1d2432648c19ed6369245acd7311570ee4682489790f6225c32e88a2914f22ac69f83b51985228e65e889f9b4e0ed469c48978cba21fe43f8c6f110f0f0c66b487f877a0ee462c41cf91560ef40e7487b90e62c3459183c3169521ce9b08b21076a2cd2437cc75262d21ae63683c319a9106e2dd841a90ab35e454e811117d120fe32d8b6a907715b499c48338af2128a410c749214d1fde1c48cde8f7b0f5493f83d301a2064c1e04757809e1acc35a87568f73014c09c475787d624fa078c0f105e11c86027891e8e230fac2164693899e20842a7465187720ef462b459f8b3e05fc06a45a3877a313228bcc971a1a0ed46bd44b79a3632841da8d88888f197c5ad41cf8772316a0b5c70711f103ae8268461235d03160f792368127031422380930db603ac010816b0882073c30f889b1e9e08cc1298873096e20ec83a8886896f3b2432c9075135d073e43f8659130d03e626b91b281d7031407581cf01f205aa0e7c0c501d6073a062c4b7018a195432e889e893304d424c40c5812612dc31080c50caa261a25bc4b712b624b41dc8a14896f058c44b86591415128613a82ac89330ebc2bb925485170054012825f01e20a2a223c32901f10dee1bd887a827b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8f63b7823c835f149c3f683b1035e0ee455f41af8636149c3f683b91c561fb456e81ef0772043c18d83b10a4e0eb4165818105da06bc30c81ef0c4214343cd8bc10f2914360f78181076e0ce437c8c1d0dc21a1430287ad0a1918163ce87e1074a18142aa4c1d83de301640e8bc18ac616b2176c1ef06721b8c7ca8815103e08cc332879d0bd61edc1d283d1011e0bb256ec52d07621fb41dc8bc102222b725e0c7ed0a5a149c53ac3b91c65181632786048fdb149c1d483ad076229d418d852d0fda2f2c5278bc9178a07bc2678bc107f613b43e687ef18071f445ea4bc1875a0ec436d8c03075a1fb45e2831b1792133c2988bc122f618842ae881d145a2f52601cc4117e51fb61d883ad0f7a249c0a883b107121b6c1d68c4708a219546348bf28f7b0ea41d683b10f7a29d429383bd0fd929d653a8bbf0222149c6674bab921a35ca3dec31b07520ec41da83ad0786149c3de4b398652442a0d7cdc7155a2fdc0d78dd294bf297c8f742ed85620bb256dc2331ec1054e0a98106956b1fb41ab4a738caa0aca0d7c181022206ba52fc80704b60d62510c52f1a99278e62589e5177d249e5d58a5f022231423f6cbd51512044468647bd9b2a2fac6bd8cdf0f791c7e2cb871e8f930904126802e8b2f165c3e48a9e8f7347ac3dc47c9878629823ded2351db11dee7d28cce8c934d5c5ea42ed86260bb220dc6bd0835165e1dc83b514e516566b083ff1a9d163e3bd91fd03250c6e298831a8717192415d437395da4214721431b87621bfc60e838b0f92165c2ca858f13c61b5c26f86ff02020e247948373063628823a0c40309fd0e2e3a0838b0f920ec42c7857b13c6149c3de83ad0752431c7048e01156637ac6b48c051b76100c614921e8e831bfc1d88c1d0f92165c2ca858f13c61b5c3de84df02020eb41d4874107123ca41b9831b066a1dec4938a21237a1fb437088150f220d4411983b10df2300c93f82ed00364a040544a219e520ec437f85f3174a300c051824d05d91d0637f89e3076230741c4827506dd1bf632a8e128dd3195467e438b93c60e2429387c907161bfc1d88c1d0b2e278c36b87bd09be04041d683a91e520dcc355877b124e1ba41fd83eb16721fb437e8cff156613fc6f546fd8e821bf4678908514f11d0663a8d5a8dfb0ee455a90851bd91ba635589e30f7a137c37f8101075a0ea437e86f30df20c2c119874104b62e948f78d3f0c321ba43f6cbd917860ee460346e98dd2288470a46e9866a3e521c5c6ff0762149c26f838b005617142f98adb0c76275a1c5c3b10f92163c2bd87ed0dfe30744f186d709be04043748ba507160dca374c6ff076230743e489e30dae137c00b825b15b610c4355837324fe1ba4211835898eb421454647c9945e31d44f186d707621bfc3e4877d06de09d44f44c2f985e29540f78be298eb0e244f14c5f99be488442a49e38a4e0ec41d683a918be31d46cd83b5077229cc28b81111f4a278c2978c8109fe0fec2018f8f10fd366e63a83a9075a0ec42938c5f1b360ee45de4db389be2a9410985970781366e63a83a9075a0ec429383b518bd31d61d683a918ea2eb45f583b10a4e0f0c62f41af835e069a68ecf791b3531d61d485331a3a31d46d94d1d87520eb41d8852718be3474530908518cd34763608f750786337a62fcc5f199e2efc53a81110a663e9466e4c5f98be2f541de8baa98bf14cc7528c5f0222347262fcfa518be3512752cea518a1347653d8d1d14bd317e1de8c511f4a317a753ca891a1a42146a24ea5877a343268ec111077a2a22636c2b3188f2a140888d08988b34144f28a8098074c9c1b7459f85124c9c176432786020bfc8a2431b86360c9c2cf47bd8a4e300c3de8c418c723c5a3deca2f092e137c1d886ff23d62b6c1f587bc98770fec27f43559d9e0d52601c5270cb6195c1d883ad0a66300a619ca97022235ca614d21707cd307628e877d0f91303e71d908515c921fe43f88a298072b841598e95210a38da498c17d12612fce5e68d051502421469b49ad8d421a6435386ad135908b635586a10d4e1ab4116937a93b7210c4ed4adb95b60e82082c10503312f9e26885890a152f4635f84d10afa1b74950850a97773ef473d4b058d821aec6504a219ad20ee467f4a0b823e04bc01749f18caa392246ac14b11a91dd6362913a81f31ad407c45f3891617ca3b9c0290ee91a56354877287e71a541f948cd8e1a282a3a1c4c30e85095e1d68256919715d495d45b1872a27c2113c2270b61226632192a290070e1428344438db6110a3ccc56910050e5e31d83968eeb005c99e477389ca49ea30ec6ed1df9110e35d84428c0f06f4254459b8ab2166a005d28f25e2002c3ba45db809e0fac24f842a89031a7c24041d983b21c0c2ed43f38d3a1aac35183f28adf04cc09182288567311c15987728a9f153c23b883288ff052c0bd4387899a20121bbc41f036247bc35485c7118620247fb42b3988e0acc5dd83c317a10ace1598c0321622c1461d8387188a18743038c2908fe1984623856f18663cb460e84df06ee1c341d48a0b1c461314636461d960a30ec31b89b521220ace5828c3b070e31141598c290c0f15bc619847f0cc2311c467858111321872159cc47160a30ec1c38c450d760ddc23f86610ade30cc3c082b30e1a232c466856b10020ea45108607183a) (ReplayFast.packedGroup 6 0x165c2a0806700d20dfc03182ad065211d411393852036237a2cbc37f00ce018c15545958a820dfc033806500c60dbc46f85a9055608cc2ca861b0b2e255a2d4c6431289165e129901b1159165603380650ed915064a289690e0e0dfc31f8541195609ba1bfc96f06fe27fc4a9437f86fe237c1e1890886ff0dfc28189450a8600c21c8c37b0a72149c018437b87320e4424e837b07960d1c2ca92b70b2e225432c8a088b2f195432e889c8b2b0e641e583910d5a232c5cd4565a09e26a48d8437b874e04c41bd45619bae19645a9455d99ee197c5964553883e15d47af45518696050a110c5c704420f720d1c551034606848574551a0b6067c83c452f811e0baa286d32705d513ce0448f2e86e7495c1b98c2281bb421c06e917c89cb42240d2912a89ab1c3433d43e7811e0bca1aac3e702220d5225cc6bf160912ae041807f010a420224dd1bf06110f8e1f1849a816f4a3405b449b80c212e495844598dda1abc21fc4e709ca00ba15dc3eb11f9086e10d82fd05750b8617088ec87970eb4325437182b20dc21d1c4c107a90e2e38f859715110dce61b8589182d0c6e7288e86861b3b8436e42ff8d6a1d6206fc03501be39da01cc45f087e00e418642e38e1615c434084a901d2002215bc63714be4df4206423b8d421aac30740098952002425141af835e382432f8b9c835f197441f41aba54a4a9a0d3c41f188104661a5815a820b2474559408f8a660ec4039808f03d60412047c52d00e60c6c299808f0476069c69781191cda060408883790f2a147c0d541a7834e01cc299831b1cf619540f58e72834f069c11d81af09d2023c0f783b10a66060415b87cd0fde1f4475342b7835e08ec132c1111db1069e11d81af0222023c0f78073063614cc0d3875f0f261f3c76c83791a4906be29380730a66023c68583b91c89023e11d80730a5a0c6c1d883a90dfe06bc66a8d8b152a36740c085251ae214bc1bc8111099e1e3c3ca92050a3e15743d287f309e611dc04783fb095616520d7c31b07520ec411d8073035e364c5498cd30a4a35bc1328d8d0e822882132c1af06360ea41d880731b2614946b78cd3152608ec61d8f8e83d70ca40f541af8a6601cc1d481af0a4e35e20d7c23b00e60ec41d683a9059606bc2998cdd03022a720d7c533099e13a466e8a9d12ce21540d78ed90f821f2c3e982ff240a15942c685510f4a069c5b6857f0b06193c0f6821918b508ee299831b075a0ec40398a5b18562f4c0c0823b04ca1f8490d85271821099603983ad07520ec4296823b17d2296c61a87ef243d08ee1d6852d00e60c6c6158c350b0231220f5c6f9221506be3cf87cf1db106ae1dc8ead1d1904662938e30820b2b8c32a8aea80e7041408c80731de2186437c905c828705443fb41198a4e14b4039810502323e946814119820a01cc293814307623e9408c8a7a8287149c082807307521dea08cc1ef02320f447e087ad0d0e3c9a08cc6f9062627cc0f78115980a1b8a087c5a319dd0416039852d06360eb41d48105021e2f2c5df8bc9022a149c5e2411583de2034601410f8a5a0c6c1d68073021e308c2938c0b022a1f2c76c41158dfe0eb418d852d00e6041408785270232308c6058181240a1e9423b8115102a19940d5808f093612ac5ff41199846302c26783fb09e6157440e8115a44230da087c31b075a0ea41328105075a0ea40398181021e07bc08a852717b63b64903921a822b07bc2c08bea821f48dc3af87cf1db2043c2938bda821f149c0f54105875a0ec452783a9056d01ce0d78151075a043c298831b07621fb43de850307520e24082811503d205d41b982e3071606048658ffb047603cc0a180350ebe1d348f187cf0e8e1cb408c807308c603b21c5cbed0c42187c612890d184d0b8e37188150cca08ec0c0826584ca2f7a11dd0cb1ff606a40798143006a036438d411587620c6c0d78389020a054408783ad07521fb43de8503022a0adc1658749033e0b8c17490cb220e440c07981430082086411d4115835e0544084838902f60ec418d8105021e1fb43de8503219a03cc0a1874d0e8e04521b9c10f075a0ea43f683b1056f29441dc8a5c822b433407990f902120dbc1d1828122464464171804110420452082c10512c109961dc8c2c83d70ee460941af8f7a0eb4087831b176a0ea429683b1149a2eb45db81ef0fda06042938bb1099e27545de410f8a4e0ea40d782651aee1fb40d7852d06360ea41d882651ae235bc547850d0c0a135434287bd05961ecc0c0810b021e25344a88339074a0bfc15b837308b2154c3c187a70ac21f841c5882f0fde3d042d481eb0795181634283a907622a3c0c083391aee1ecc32783a48a1b0ea40d783b104ca1fb418d8d6f151e06042968d710a1a205436d83b1075a0ea462f450d8fc215441b9c5811af509961d4831b076206bc0888a93099e09943f6833906e608cc28686190dc620543e680ed07f60c2c2e18a9b1eda2a62286c3591ec20f741fd8a990b721af423c437387520ec40d781110fda2d7454f4265835e0c6c1d883a906e613a40888c331526133c132853115150dce29383a9035e0bb67558d72835f14c43f6833906360ec429381af02220ee45568ad7099e099457282ed0c3e243457442ed899e1b8c7ca881504661f3407683fb0616170c1b98f6d15d10996310826522f5)) (q (ReplayFast.packedGroup 6 0x3962494c76506fe247659786591a6924661dc8bcc8bef1af42fb8d391426284471d8e5d06723e9426691c30226043440a88131016480400845f7877234146898587099a17dc796413f8faa17641bf88eb1b4e36042c3813e8fab176430f837f11d614c46ed8ce7077235422ecc37f047634cc1bf823b11d636841dc8e928a17197c702437f8faa14c41bf823b0c36142c29e8e3e8a17186c11d85c11cc50dfe3ea853104760dfc91088150f9a186c2ec8d150a1614f46834909a44220742b18909077234aa484c9090b0e0ee490f8a8292130ee468a437f86fe1f54298861b0476242438b890f87722f3a484c61b0476242461887650cba2e42484c53d0c3608ec484890f14ae1d9432e8a44921f161c30d921f0fde175c1dc87cd23da341a484cc1b0eca19745c0437f91d61f54298861b047633646c189090d76186c475823b06fe19745f287651689242629e8d748fab08ec30d86211bbe08ec310861b11d6354c1dc8ce88bef17dc3ea48ff8ace1c0247ecb01210a2dd2475c61924810c6e18d8e688c1b137c664444f8cd6113c30648e58e1a024c30c832311fe035205ec0bd2521237e35a86ed09b21aba46ac6b50b2e1d3245dca0f1c1513262648f40916f365c4678d8c826f1bd43404125826e0492458cd490c4235ca456c33109e5227635d858124e5225637b867a90fb01545c5485584ea25ca426d2c717c51fde31087f690972fdc3108c3e907f0acc32a8c18905f360432a8d849043371c3108e3a8a9b0ce411993048943346c403423b871209d436a80930c324c042a6836f047613140a7866d01aa07ec03b84a08beb09d436a85f48bb317645ae45f586864c022e0d1c3102a1f3428545bf87e211d2285c5d723d90dfe19c84cd06fd0496092802e830b0d2c0c2413f8d7a49ca008c4cd0d7a17d42e085bf08fa142c00881d723c604fa40cc123005d20360918006900f4aa45a1425184a2261a3fdc58700dd1fc671a8c39210a2b7a3f6c3990fd907f63f887fb078607f23fec1e904d50076108801c8ff71fdc6ed444b8562112a3fbc6551bc51fc663d865518f91fb63878ef68b4710b41f591d8821f043c631810f1446332a087c10f076a168c640406980d237623e9cf050aa90dee098837a8f9702fc8e947c984661eca3ded0b3241a08cc08487b3943643242ca416d876205b226bc6a909ad089e1138bee815b03a4056449b84660ca42ca4007800e126a279c00709e511660038458887f001c21f40b7800e02da3d4c0070f911e9e0038a0a856f001c15b4795800e23522b7c0070add0dde003837683f7001c0fd4413800e104a3c1c00716951dee00389ae8edf001c503476d800e22ea3acc007127d08a600382288e33001c38c419b800e066a3a6c00726691d1e003880687df001c1f742dd800e0b72290c0070a41081600382048e5b001c9a7471f800e4d7238dc00722191a1e0038ba48c9f001c95b440d800e1032325c0070ff90c8e00383228c7f001c8ed45d1800e473a06ac00701a900be003802e8b2f001c8df449d852a19fa1f0d2970fe21afc3d4439b899a1b1c2dd84788723044406441558cb605521bfc5d10bae11e21b4cb59063b19646f042f18ac208de32e8b6a844f0f847d241fd99ce1954675416d814a0bc2033c0671b6e055632a8db882734cdc17740698caa3782033c65b0cae375a032cc81046e2d6a031c00725a900761cc80d68027001c0528595063a0cb42bc8a1b038613cc98484891ca600a49a1400782aa004c1cd8155002601940318533003a001c29f85471e323adc4bc890f01920424497820702f5007600985470b2e0e5c009c155065e004c49481548027004c29c801c80631204184401d82aa0e640098527003a004c0188155093a094c1c8401d9312001c084806700c60a9411981fd11ca470440a87911f8e3c641bf8253044d004e1b48069002605540b683a70c7d004e1b48155003a004c09c83ab040e18fe38683de86d30e640aa406993120554033806500c618fc1b4817b0a9207a4103800712ee212c156861903fa239436086dd1fc620542bd879100d2285c4f288b08c7f26240aa806700c618b4003897710960a9431f823320ea22c231fc1550e1e0e9c77b462d8e1e0eac95e4605899a2d921d7c135075e1ab4461406980d201947a8437f82aa019c031832506fd16a62b487fa844f260432e887c82ab05541c4822688770ec417542278876089a2cbc007130219544c24595876220622a0c6890bbd10ee2a1836902aa0e542d2859486ff092c15241558b2e05541bf85a906d218142a089a10d7e470c40e85630c5a21340f7843b243d18b64d086bf00ca018c316817b021204a445b8f75123118b60f4862d116e1c5c4a788ea8c5b26848e1881f0bd6019c03183d106263ca447592dd2035150629885408c0b14f42a0437f8b2e15041bf853d1361165e0aa837f0b2e019c0328e188b2f165c1b485a98a8615022cbc06500ce0dbc0aa85410b2e14c44fc443b82aa01a4033806500c647548669127223a401c21d8fc08b2f019403191c3099a20543e684ef0212271c60291c28b2b14c401842c78e160b1a2a0cf29044d0dfe7948547044f055400388e5077a26320aac9450b2a25743168597046625142ca895d0c5a165c033806912c605541bf82270e5e094c86f4227915a25142ca895d0c5a) (q (ReplayFast.packedGroup 6 0x19645858af114660d5619c83548fef044476a407392f2201c008850b00e6324441083bd116101ce40380730c321fdc4bf884a80e701cc40389790a16245c00884b90c320ca4370881d130243f41de87391b2d26061de8d80922f004430c8c9b0652245c8e1497f875a08b248bc81d21fa1ce4657484d922e32f2039c80700e6213430c822d8d6e092c1ca88dd045a0af2426c807109a208442587f780221fdc65e8329210a2b9480d82330b2a22ea426c979100e25fc1de8807065225e4285897f1ae621346d19221102a1e444f28a97203608cc2ca905492ff01cc0088bb9192232e4842922114d620543c886571f4a321c0848013014a08cc7dd880492f318844bbc01103f9201e00881fd0c42201c65e8d3911d60ed46d349438c4200444a1496f87862cba4b1c3c31a690196403884b229e00443108064900f00444b188eb046e201c63d4963802218844758943100f0ef440349439632196465c491798b20ee463748e383d640c2447c6db0a91071610281c4904f170c78a83e9247502ce89b80b30cae2d1a3c1cf8706b11d462b9870f23f507862dc81e08e3f10fc1b043f188ea0fc49498833094e0304053462d87060c94316425584aa09140174125868604c448b40ff8b8a171c092401181fe150c00843758ace164c2db401181fe14e400841858766232209fc7890237383432f8ba0821b377432c8b548023004407f870b1672004407f86db0042043438587510f061864340829104fa1c7c12a813f030a47bc1fd924b0db6008408d41858022024c34e81850e8d053e0a783748f07004407f86db0042043438f813f0ea21e0a3c4c6570cb202ca3c1c6db004218641ac83fb0236492a3a8c52d01fd1c7e30c8944821b186436a8f930b8609d43788411021a48ea228c82709d90dd6100817a82371f0c08d9091213213340888a3d0cb22b1a086cf4f0c321c2c34082e51f26015436b85c3089e1acc04987510e3e1e2417140ff81fe00440498521029603fc008810d11e21a7430c841906b2024c290923100561e0c291888f06ea0a5c1488450911f09f414084518cfa238c34b410d802218648e3810d088f0ca40f5824f05d6223c33e411b92de2054910924a821b043400880ff12ee024c29084470c321e0c1c489630296046c29884511286289c0838233031e492c44e92148eef2f2c1dc8be0821b25e407f8011012614840a58963071201ec4758977088e1864298810d12fe05ea086c777021925fe1198109088611448f783fb12ad25e600880ff0c320e2403d80930a42052c3bb82ae92ef03fc00886190c4e1b5413a846b1e29227622186e1103a158c44e490f88861b8440991c505660dcc04c9163121e41fa44ec5a7113a0dcc2c38b5d1a1d25be3e684f521312586471867892bb1e2c074936a92af1b8440a87cd09ea402483b82b2821b043433e49098cda209e26784cd182a1a3426784cd06aa2b02336c82709d909e636a866d04f2183a3e1d221102a1f0c84c48e79af62a7c83a8bea888f186404984470a4116762538a31095a13049c14447a4ca171434e8b3500f60e2479c81850a6209f4473867c8427029c172936a827f18648e3809306fa0d0c129859d07ba0d742e2812503b903fe30c801101fe04fc36d8021071223ac4b08527088625bc48482130dc220742b18957088e36f24abc61f15d220d47444909802203fc47586db004218641c4896f1212255c4ae496f865207ac12782eb264e0a9a4abc96f12ae36d432f8b5092df28e432f8aa092af30749104909827e00444b080ff11d61b6c01085270c3e24244ab49618022258c4b04969954e37048428bf092c7024c30c834307dd258636d8011027e03fc010896126e2258c30f89679b8e421455649639c7e421457449618db615240a88389002218644b186bb0dc220543c886db0a920e2400d85c501563bfc1198961066a0d44848496388a21d424aecd470cae35523a8d1ef0ea20f724abcd650cae36a24a9c5a120da1e62086c7cb0cce0434337494da11a0bba382c0930c32170601787470ac310448f7423b9462450425340ff8db6004407f823b0a91142e30c89b484ef161c90f423b812618640a1c1b1083e154c8f785c70f4d03fe008809301fe10442118687028503fe0a886d7002218641ac91ef0d5603fa109cdad0c3e356209fc6db002200847c98f4f10aa01542e186d5012618642a481b124761a1c13b88d5005e165c3d3872902b5044e060810d81a2084a008c0110a7204fa008c13f0a8608ec2e0894d0886142c30f8dbf1b9200443b285608023133430f897f13060d8c5f791c3102648047d28113021a00442398ce68a17253411d88eb0b82253c09f86191d26395c28591c310264714382450b9c6a2b7c7a28c390eca2e644a2850a8e0b1aec38586630d02198418987051db63f024a7cda10c3e35422e0c23b0c3618846e0894d0b82372a4a6c52d027d2516385866322860b8a49fc6211e4524a632b8e048fab264c71145f79732196474745d98cb61954706437f8cba19545d0413f86fe17dc2ec861f1bb614f409f45f78bee04fc2ec861f06fe0ee429e8ce68bef04fc2ec861f06fe23ac29e8d50827f0dfc09f8e8711d6365c1dc8d28827f0dfc3ea85d906c604fc49485f7187e1d948a7492986c60dfc2ec87d5027e17dc1bf8919077224a2497cb7f0cb2) (ReplayFast.packedGroup 6 0x102436c834d005603ec34b83fb0eaa13521a6c34d0e324a4c34b4451887e163c1e044098976024c07780d500ca01ec204861901660ca44aa86f90f0608cc33e86610dee004425c877f22da127c370881510261f348e28c7709460fec26a84510991127e059806512aa1be419486190cfa19b4051807b0f06090411986610dee1bd4377801109721dfc04985f3087e1ea43cb8191093e23ec34b857b0866182419a86e1013220544098791240225e41a88341107d1e0e28682a88cdb0ca417982ef04824dda2ecc61b0bb1006600c82411a4d076615b83ad03b1142e5f590851af51356336897883b309640ec811d06bd073e0e788a6897714c4032448b894e28c434b848b23d109b671b908515c1089e86e90d7222902ce059850b249502ce0328543016507663558345068e103433440b389aa089c0ec850b002212ec92d80650126148401587730dc2204c059811b238a4c3c1de83b904d9142e11381d90976019430c86b3082e3c9493286a30d561a741f8c07b0a620fc2113c4bb044e142a3aac01110fe186c0e74705802232f430d8cc28b3b199c44c450b8a16186c8a7450b86fe3a4a0ecc1d92496076426a80b3077a00443c483b918b9076626a84bb00ca0044285859d1146186c0ec8cc28b3b019425d850b044f135400882268a17024c30c8521166a105c015859d0427013410944d580ca004425d8619073201ec00fc32f055e0ab400f831109a912ee03284bb2462142a2fbd01b17c117463598f3c8aa7164c0fd44bb8976142c7c98f4f07f608cc12987c32495142e25d8b9a889324f469444098812112434b44bb897601947d38011112d089e11384a08977223403243ef8f9a47b484c4227877a03e20ecc89f0cba21ea0d3c4bb03b103e607c8b190caa2c7207cc6590cba32e2039c3c3199d019603280730126186412983dd0d560fba039c97700e6019407c8011027f1864086c8dd04960ca40dd8395054d03e603980f90c3e04fa07cc22700ca024c30c8263238e1c141a383ee80cb142c07c80730c3201945f8861b17de0434620841f0ba207aa086c50b2516019628580110db623bc07c80730c3201940d3850b12ed0196285880700ca043435e8552821b142c039810c8a1703e403986db0c42187c2858c390042188430f8c390c32069c30f87548a17187c31080730db6142c2fb80211d1e187c31080110db6008465b86c10dc220543c889290c3e18840088cb7065241bc2ca411b9162046c32b8d65076a33ea285c0f90bee253c039850b0c32069e0d381eb865207ac620824f12ba0bca285c61f0c42004465b8adf127e057428545f7844e01cc30f85f70d8204fc2a9c0f90c32107c2a981090f0517de30f87f0844f187c31080730bed03e607c8943044d174636d8bf10c3600845f742278ba203e40398011044e370463c861b1b7e2ce43868dc7077a35224a6c94d05d5089e2e880f900e6004430c89690c360ca411381eb12a5258e0888ed0929f1c2c30c905c81f3174430f862100e6186407c83b112de253c4b18c3892df0ec430f86210c3238d44b1c329049e1654179809f0155253e36d80210762187c3108073002232dc74786c10dc220543c88fa52166195c084823300263812285c50b129d03e62e880730022186407c81eb0652254e127903103760a9c0bc82a88fe3004445845d18ba24a2c2e887f11287004436d88ef804207f2410cc7d0cb22c3a3f8c5d10fe23d0c87b811110411fc60088c79210a298a2e8c0730ba21fc4475c6db004122de6d48659168922c665f865916351fc630f86210bed174630f80730ba21d5615986591605174603980f90c3e00442e88eed0eaa3d0c0888a83076a2a623aac0731aea0ed468345d19926421453640f98c3e18843f8407380e6243407c897689bb09242cb42c589ba1742039c75501f2186403982c5100f201c5a6865716ad201e32c865f1b711d5607c82f0858b170c16246d384a623ba10fc253043d057660e91c081f303e4486815c83cf3d0445b83bd03cd113e2ba84a883cf3f84657415782ae1d5482141e3a06a11848c6415d82ba258a0cbc6190cf9057628580f981f214e403940f992863d3c12989431e9e08cc30c80730b860b1440380931286004447586db00423e4c30c80730b860b144d281b11e9e254c07c91c703c61e9c0ae81e701a219ac08981970cfa0a4432641e780221b6c4a1802111d6186403985c3058a254c0ae81e30d76079c330921501664c3c4ef883483cf01cc30c81b103ce426a0f1cf9309b215a40f1866b089e0d84261909a889f412484d41e3a49e078a07cc6190b860b147a7823303621b4c2278f4b01f20cd44584953991a197c59041e389b215a41b083a103c6254a4b1c0110c4221fa4a1c9430c4225bc32c89631d2d25be4b78b9e92ff0c1c12a43558dc220543e687910b8647bc7b083fb04661212039c073121a01cc7a7825306a925e6609901b192d0d5647580731e9e0d54119801115f6406c6338c510772325a1aac073088a0d523e1c8b10d1a1f0a336c4b90dc220543e691ed0cda3282458d221260a42421aac07311d61b6c0108f4f04663e4c1fd801106aa406c45888e7122f0ed45ea466d8cda406c2668c2091630ef480d90ea9097196415948219b8619645a74807a03642423cbc43f03221e5a1aac80718ba0acc1aa8a6e900f)))) (q (q (ReplayFast.packedGroup 6 0x102c266821f08ca369c8e883410eea0f1c1e281ed07c5087e36086df102a16f45b28cd68217087c0398019068a0d5436086dd1026480440d8495102a1f340858bdd17ae2f6c8f6836507f63e4c5f2410b8b9e1b0436e88132402206c24a88150f2248348598233008219647a7837313ca042c6a48d6d12a235d42de843d047a44b21b9ca8b15222a3c1b28a9886ab0d141aa865717b2196420f8c4115e90d562e780190d821b7440d8495102a1e44409920d2166042411989eb1e9e483402086590cae351c4a48d5d1aca2a342de843d225a042c11ec60109a63ad410b823c868b0d1400c86c120f61b7425088130aea471432a8d1d1b0235441b9835488cb161c6d3442f903a158c40d84930b4e14142324373865218bc6d38ebb0ee90d5636086dd1036124c6d0842f087a0fec232421f80e600641aa86370a7a087c188d2650d3a1aac3518fa7082e18dc359831104c60fc210fc6c10dba205410f87910d820cdc845813513ca2a421aac0730a7a0d1625a8655230a35ca15bc4110e3501ce03980fb03c3150c47541358f9a13348f681e1101503ee32a88871b4d01ce03988eb0bad01ce2eb80190d8204d436e881500e635c46bf84cd0cae35847d38d990b7a2d9466a40738bae006436081350dba205415b8fa700e63f1432c88b7167a03ec59142b78bae006436081350dba20543e6854f2116195c26e8d5d129618dc15b84cd06ee0d14090837314b10d16360833706aa1762090c72504b204843f486ab068a103418545d99eda35922ebc019026a41ec32a8d731b0213347e590de8a9f04240948f4317b648b45ee41358b1e04ac2a785d7083e27ac09a82330bed153e00c86c10dba20543f0812b0bae107c4f58933026a16a411984cb20362f7c5ee857d0a9d175e36d865709ba252c19645b189b24cec066458f8caa21fa2b0c655234d0b1e3768567058d04ce7e28020824704cc0918746865b15dc010863700ca0adc20c937d04b6203205fc0bf065a26b41754521877a382a286c197021a094c07f84dd8cb24dca26ac777186d132632b8cf8898b117c81b410d8c7204321b2c4cd0d820d9225dc63d04a62cd223ec2530f550d962de8f6d087a18041b2847c885f2f8c6d085bd085d127e2bb830b174647e42e281331031126632c8b3c88a319546c04445883e1eaa217c8150f22204c913912c8827195c93a44098cbe2c7207fca05088203fc4f54257875a271418a830b0d56095a1d7c43d232104fe31e813e80270ec400943a78e1619fa1c7c6c517cd08161d38204826b126409a40658c6e01921bdc56b0be50dde015877286bb17142b0434d89b6232a15cc05f120d036e02f82b880c3018406d406d8c4a20b201bc03700d90b3e18982ce85f7038c17d434788820dda18dc72508250c56392876c85c332e432e8b1c85bb0ed45e1422d8c522b6c80d42238766200210fc65717b108161c7821f06f5079e05189ce832f065c1d6862f045906fe04e8a02832f11142fa80fd112d051e201840119e1018e1ca871b05ba00a4031413f84a604fc1ca835d023a148209ac135075e230c12e84dc827f1aac1a28347081a0c5209cc6e11f822054189866521b60bca039c0731af502ce1d483250fd9026e6488bb9210a29aa032c41906b10066032853d0166186400c809b02724c2419489bf0cfa46a40a34139813600640598619014a0ec4194866d0cf9026e059809b0b620062077cfe10635026e05980190762019400886190652027c07780bf013604e4179409f86522434127809e81df02cc00c861900ca0ca41d88011136a03bc04f82330eaa065c621861b187d03be05983290c3219f433086810dee26d400c807900ca45b41d8809301de19ac06a81e7048204fc0c6843f074241241ea83eb23cd04fe008813f05663e3435d92210132204c3bb91c50b024c3c5ef413f80ca14c40088233097206fc370817d102a204c3c8813f0f36112432a8d431102348a0dfc011046612e4049820523be06fa0cbc0110bb204fc2c6881f0dc21b0435e8cb6827f1e6c8598c5881f716f4302409f91da06ec17540798762027c4e740198166186400c832d0e7619f403c809d05e6088c1774079803202cc0328619065a1cec03c80fb04961e0a07dc61900ca02cc1888019065a1cec4da80110a6212e420481e68033006400880fb01661864032832912aa46a433e86f7094612a433583fb027e019430c80b3065219f43358a2f062200444da819705d608cc3aa853109a9065e0dd82e0803302cc30c806501f626d40698011065245b41888a2f0d0219f400c807b0dee198433584c7098a130413d877f0d2e23b429883fb10fa10bc1f6823306c2065c26a40fb8166019430c80fb0623243470b81ea83cf14344764197802212e43708813238a079c26485d7121103ee059861900ca01ec3bf916d0db622341948011012612ec07d81970db20c443c18019129a08cc1268147059219ec44a80cf0dde1bd42d08451069a1c14473901b122d0d3600884b90dc220543c8890f113a4bbc1a843118c3201940598011097201ec3bf832926ce19bc188840911d9065e05980fb06520d3400c894d26ee065a204c23300220e2c43f865b0bae19544ab8de902220aca1a6c0b3145e019207dc4bb01661864032807b0efe223419480110db6024c4aa86ef0dea1be43c182330482) (ReplayFast.packedGroup 6 0x4ca090c6db175a319c842833f14c1047e41a8a4c813703c405f806300321b8c40a881f0f2217ac32a80f918de2ee404d8c911f963e9434681090f920d42078c063017e0484220841f0aea006432c815d176e2c5c12380f10212047c097921d0e8e247a0aec01900c61b8c40e8563017e048432c815d161a0b7441a8a3282bb006403186e3103a158c40a87910cca204c05f8441083e149c2ba824702ba08f40788109023e04bc12b87471766175450240f181e22e8a12bc6bf088215d4084811f025e13e43a38a050466402452681ef078e0f845da423d80c62eb492992271f2631c42de84731895057620f8734824302fc03180190caa03e46378caf0242149c64d41218dc620742b18121106a29aa090c0a502560ec41738cbd03d2326205fc01900c6095c12d815d0db61b8c32b8413102a320c1d682590f9a08f41af908f0d5602fc729830b02421e2a0aec6db0cae104c6418baf210a299412e815d1909097637188150f9a204c35f84cd23da0fec7c98c890b7a11cc627425b80c6104c031825703d61b6c32c865711d20cb4588425780c61582124ca4702222dda039ca47022201ca085c44102620b12039c53916ed018e0318073076a0ef46a140fb93d6107c12380f184b6001a039c0631b620f0c66d406381e2018c32c887280c701cc085858f011e018c08580f10032163c03980fb0db604cc36086df102a1e441c589e5077a192207dc527077a145a078c0f10cb221ea078c073021603c404780fb00c71c9410f812d023a0c542088062843f09641af821f0d5649a211ec109025a0d0210fc2590e4a0d7c3bd86ab1e7d04d676c80ed02120fec3ec40f180e600640788527026a1b0436e88150f220b8a09ac10b026a076636d833e826b1284078c6db01e201cc08580190d820cfc29386df102a1e4409a83c325fe278c1c541358a162a7a078c135003201cc08580f1047904d6293807281e3149c07886551b1a3f346b940f1811e022c360860d1e1a192c2ca82330dbe20543c8865521662f8a045c08b010e03c4177410b8216087c0ec410b826a07ac085413580e6042c293809f0269042e08581d989ba07640f5907a824304a4090802083b301cc83d86db02bb008404fc08f013d046e098825680e7057403981d906aa046a054c39501521a9c3974073823601cc00c824904ba0d1c36086df103a158c1b988350cb20ed459643738cb20ed451a43478e4a043212ec655076a0ef469c424982361b4c0aec0730caa05720ecc11b026207641a380ff088215d420f824904ba001a1a3c073023607640988257043f196432b873283b3046c039821f06e505761de88a2813f18dc04f411b823607641a3815d1df20d1410043118a8600820aec347023605740ec8311111d0d9655b8ab9087a2a8a1a3c11b03b20d1c84881eb921a07aa1a3c11b02ba076436080190dbe20544db82330cb2195c7a787ab03d60fec1a341eb8c7207aa1a3c3ef16bd046e0ec86db02360cfe01081ed8d6618dc7d39265082e1a8c355869d1e4a04cc1f8411b83b21b6c08d8020826b093c1b2411b83b2046c0ae86c100321b7c40a86370cae2fe45fd8135067e2f0a08dc1d902ba00644db82331e9e07b437f856d0cb2195c1a3811b06cb18e403c80aa868f08cc31b8a270b72458404f836483db07640ae8019136e08cc84788eb144e16e48b081ed0cb2195c1a3836596de2d821a3c6370762027a0f6c37703d9046e36080190dbe204c900881b092a196432b9099169a046c1b28b5e83db18dc51383590d520404206415d8a7205740ec8073003207b416e834707c60ed45e343e3883e3e4c36086df103a158c40a83e3081630c461185bd09a22d945e5440ba43e15f41da8bc887c7107c22085a9023e04bc3a39062878f487c4988eac868f0ef452e42dd8c720d1a0f6c15d00e6195c16e415d8a721b040398019136e08cc0ec81ed0dbe20543c8920d021227ac1da865714f2057467b41ed83b214f447541d983da076403986550db60ed45f943c59bce421455741ed8caa076400c81ed18323034266865721823f2c60041ed8caa1b0403980190dbe207c2f588150f2219640f686570f7a14820ecc53903b201cc32a83c5076a34a21e2c655077a057457241d980e600640ec83738caa19640f6c3b5165d07660ec8233136e19541de8c3e83b304ac009810b8caa195c290407383b2042c0f6807306ab094c08685430f5600540138ef9085101ce0f6810b00e61b0400c86df102a1e441a281d905c719641aa42018c720d7417186630e7213040fd8c770402164c3eb435595ea28dc4f28b3a868b1c2c59c40a98d6e0eb41e5824b06521cbc4e9812d05e602fc05441ed8caa36040ec8d7300321b0436e88150f9a48b4084834503da12821a2c1d900e6006411ec6c10dbe20543c8865517c62a5c4f28d7283b314e4085410d8eb2094c3558e2c8217076408586c100321b7440d8813092a480411e850d021a126432c8b3b166e102c1b283fb1f2622da1a0c11d09ea0fec18a410d847a042c12c8f4f02190c6e20f85a8858b107c07f834d058a07d212bc31b0e4a096412b87e926de109438d423d88a21b0432a8d1d08ca49ca10fc13103db0e541e541d983da042c03981d9062213720ecc72503b107b622d80730d82006436f8813238a480429e8f7b0caa34746c089591ae6)) (q (ReplayFast.packedGroup 6 0xc4c20e83fb0122006415a908f0d561a7405a86b306ee15b40bf821a816b02d4371431391d602420f5c0910ae63bb436d8021068607c4385863707620c4c33c814d098e06cc29481e908863f043d741298d7e1af44e54091865a019477680190796110c36e881d0ac602440f583a707be0fec18581290b8a0f847018e0f1b7a10f45e8899f07ae37ea1f0c6571b622bb441a8e8a87bf110c36e881d0ac60e9c40d849307be195c74e91b71bc507ae04883cb065a019400c87ab08861b7440d849307f607ac6fa83df9c1e46dc6de41eb8b4a13a432b84f0812307ac776809087af1e9c2d443cb8a4e0cb21d3ce551b1220d456543a189a211ca196c1eb00a6006484c909106820cb432c909682471aa409188c2872f0e0c1eb4395a64e4de41ee438b8b42131c33f4161870a0582117c22f059218f492191f886fb014c848437380ca00821a1c6b312461a8c15a434182223b4c3b586dc865b28ec523431b9fca2792173ceed00c50b162f6875c85771bfc17942b5944e00820d0c70b0341094e276909884a31c3c0d042439632197c64342258ace0f0210dc74708b1080637b85e083e318dc39c41d383a64b0410d4045808a04720cbc2250ee102fe08480be8217042c64f86c71981042e36486cb1cc102fe18d80be80a7065c02940ff809e394a029c053218e0b9a029c0530e2e0b9a029c20105ce1d9402981ab05ce042c07f8765097618e44a2854882170b9c07f810b0eca07c2100c97505cd07c602981aa83db0a041b7415b9c3e38f421e8dc481ff0e5410090c7072a08043b280ff072a08043b28053072e384209fccd71a5207bc5404131856a3a5207fc1af00a7014c3b281ec80a7065c0ad825300a603fc25d81ed06860df43a989750c722514447405382b611f40ad825303da0df46308131027e014c15d413f847e04fa0adc19702b625d40f6415b858a14e407e81ed072a0b145cd801108861b7440991c502b6210c250832d11360d5450a80ef22c5056e0988c61048648a437c834d04a215d42fe834301fa165c327814b02b607c43338009154a13040bd829b02990b165cd81ed0e2e09441a085710a860d7c16282e386620b8a1afc0a701d20b8a1a0c6db068215221aace97068f0ee469a434181fa07b438b825117360044221859d0dba029c40a87cd09424454196834107f647b4497434180f6122c25384bd23cd0cb632a865d062b2e9c1dc8b3085df1afc35e8e5685c30b8416e42e7872a0802125c24b0ca221aa171c667074d0b8683e905885bb41f474a42cd81a609ea162d1d70e22002215eceb10cf10aee31c80aa856f2b0c21e8ade856b34dc15a8b9c84bb018c708425b8caa39ea125cd311b3e0ed465a423d896e27f41e18c5319a1080610083cb04960ca446e932702de0a9210fc21f047a38e212bc06310dd091e28b92ff07720ef4628420181fa08041cb8896847f2654775423d87fe100c704421f8802100c6f5420181fa07b443741f1893a19e20f6c0fd00c5078e134914111f50786366922483431bb447f418ba4a20564156415d86f615ac0bf802e82af4c6c73a4139a4c60f0209ac20707bd04ce870836722a104b61668f3108be219482d812d03424272096d0a908be42aa094c5c7061503660f880d9210d0486029842c823f182c758411d82ae159208dc4c31201045613f923a821b078c8cd40f1a31a08fc81a40bf93d6110420f857526de12b40268007048e029c0608c7723ed02ee26c85b107d60e82054c6bd0d7e360a04fc3b91a65026e35f912e80c7026c031810d191603c405480bf013e02ec08e410d81e202a403180bf0136331c00c8a2d102a197c3e68b1d02360eb412c82c7192a04d465440a980c603c405f809f015203e2078c063013602fc04f8a6f056642140c540bf80c6026c6598c73013e29bc0f780190229027e36d809f062202fc04f85730412018c04d82e1076202943eb91d703820aec98440bf813e14b404d80631916027c6638019193a14e464a8a2d102a1f3493e854318f9027e031809b0db603c404f8c8b017e31f4010809b00c6149c64a8019197204342018129198e28b440a87f90f9a19748bd8b1d0d12004c11985de817f026c031809f19161b6c0f6809b00c6027c64580f10a4e325400c86db197204340948cc7145a20543fc80bf014a1cd4009880507f608cc2a0410d80c6026c2938c9500320acc1708fa51f960424911868d245e004a04fc06301361b6c32d8cb9004203c4031809b0cb632e404f840881e3026c0318c9d19661afc00c86dd103a158c2d38587198d02fe58e865d03da32e204dc09b0a5a02fa05dc395017502fe04d80f1017e0d54086411d9df20802086c063017e043432c811d14662c4c5788f451629047607883450135043604d81e101e102fe29c809a81770eb410f872504b202ec15e812d056d026e0318019017e026c078811d0cb221dc086411d82160eb410f8259021204a408e812d062a0fec37188150f9a13d46338c8f14ce07bc09c8f4f24cd03c603186551099026e04d80f1017e018c08f81210cb22c5a090cbb7191e1b6c842813314d1047e078809b023e02fc03186db0cb22c4c5789085067e28ca08fc0f1013602fc03180190dc620742b1812102ba047c00c8063017e03c404d815d047a42141c5423d82420574371881d0ac620d4533415d8db6) (q (ReplayFast.packedGroup 6 0x13060a4841488eb170c8f7878d00d90fd634082930cd24a541fa8474896b2b2421e8aaa83871aa42f1830882db15e41d880a5038605b200dc02d0036097a246c6cd00e2157c25a806d00aa1cfa23cc46b00d9112e22587c088db340c2368a751ae111b6386846d16e62ce44e4446d8cb238ba17dc71305f61e1a22cc539084d10fe26380d4885718d48528707098e08040a6441d8c6e0082110c6250441070e0e182b11fa1105612780b484431b4435886ed00e23e9c2e1842308221abc22c82210d2907460e581d121f10f562bc83b110220cfa1e9c4cf02221cda1dfc3bf1b5634f41dc8e9e879f4acc3804123804218dc09143bf9d3619547768e90874713dc2164393805e1a1c96d437388f22c1a16bc2d707a108966fc806284031b3425a41158b861894366811483271f343c883ca832306446a5832f1b9a0efc6e441919b9e0ee467140cb8c8226d2060c6df145a1af46ef408d9f520f4c7d4808d074619f2046c32f0182080411280cb1f5202344bf80c104023ea4046819107261df47d4822507aa044c0c9431981e63e020c9c293052205ea060cfa907ba0d6405a85c71e0e0f5485288d90182064c1b9831883270f747838fa907aa034446c90a50b8e0d64100855b044a032c1e791eb0042064a1e7c0b501820d6420e92cd06331e2c7298e108403080418c83dc84033ea4354927f0402078a1e0cb67163d0c6618c8fa907450c667d4808d0cf20f5437b84bf0782139c12a4225811a1c2c34086792226130478391ef07ba123402a82250ace156445681b2844b154c1128245087d06460c8825481cf039c84642d58e0e18d40a642a98032055e1f886d502ad0a2e338870082af055c1f8862f04ea0b54307828b079e24cc16a83f10b9e1a9426d82a906322352154c62f07e2135c352827505aa4e142bb86b5082a1d8c2158471055110ae2e7824117350f3e145815709ee0f3a20ac5cf07622e6a1e7c5cf0d6a0fc431782d504ea4e1418c83e908561d3423681728517055c02985cf05150b5602985cf079e0a2e14582d517350f3e35485770ade0c242e483f10b9e105421583cf0a4611ac31986610caa196c6ff8df31e5a384a20ac5cf063301e45cd415787e215dc0ab86a9063205142b788c286330fc40ab86a91012172435182750d6a0e242c287b50f29055e3178157082a103c29381f882af18bc35a827512661a9435684d909ae203c787831881df055c0778e5c88eb258423a44f1882e0082271c1bd25b2128a26ec6031d61055e077815680cb381c03244c380ca12f620f8358897727ac03244b78052005c12f44b58c4a09ba23fcdc5025a2af20d1c47f005d048e20c812323dd054e0d1910103463b1485140b78d0e00bc05b872902a5129e376856b12bd054e1a58152815b4bdc05680af055d129631c91c704c6170224fc6d51f26188c24f432b8222208c195449f84ea209a067c0cf12d903ae07591b4893b111405a44998c52170c1ae81f889170fcc96c91ee88fb2b9423e8c3e88231044211868688fb044471d4127876214e410480a5024e168c8eb447996f20444524447388062fe2232c4cd0d8e11e2228c6c3087a161c418422f845e4a7209cc5690271110e06a8f77001104e626c8138885f09d48794425833e4c72209c5890ce9103623b800888170d2450e415389c6054a204cca7264e4e1202bc07500ad033e06780d10cdd04be0a58119154a05ea02bc0a3025e108402b440785d64c9c15243f1878a018a1f7c5bf10650f8e0b7817514350b1681b82c5211104d6192813481c3038481a43df8d361a42093c127253d04d61d5839902690f163c082b48657060476342b580c60ad431085cf111a07f215ac0530caa0ad419583c50566331c9118d430dbe26dc40a85d30a4e2d9473288cd09a239f21e2c2b3056a390c1a08aec8657456415ac65500a60f7c15983ef078a0f8c5168813238a20543c8870d06560fc44f283c31a12233469682b51a450fc638683a9210a325446682ff18ba3f7465443ef94de0f0c54243e387c6173c1e180f887c7197432a8b3087bf0f7c1f0c66103710f7e1e281cd0af639321e2c053003229cc32d82db046619544db8c8a85b702d416d813f1c160eec05a82db027e09b66b183b919f104fe02980b507760b6c13683c50cae368c50783b9027e34a43fd8d1287af0ee454043c5816a0b6c32b826d20c239645708f450a7238da136c0530a4e0b6c05a826d20c10b6e029865b0caa384c1f083d70cb60b6c1dd83c507be004451688150f22204c35d83e307721e6c6b085d30bba11cc293853d1aba10bc6a343e3999a33dc0f785270ff633ca1efc3df17b10f8629c83d780a6196c1eb8a730caa42146f443df87722f0a1ebc65515610f2e08883570bba417a1e2ca8d077229e216dc3bb00c506b616d81ac877702d415f8b9a874f190c252439580a629ca1b3c4031e910d0e197862f110502ee2b480ba80170d9c00541c5a4aa07120d3c305034d0ae602082b8865b0a0c2cf400b8602002a189c3990a0d0c3e10780d684db0f1413642b5a172233a117c4070802371a10dc11d02f2466a0f5c089011a0eea0bfc3ab189902d67a7806481231cb438f406581220c4c03283b1016a10649bf849e816b024418980650c6e0ec4173832911c61e0c1178395061e1baa032c31300ca0c4c75486db03d6) (ReplayFast.packedGroup 6 0x289213fc27f119a26ca13fc08100fe1fcc3ad8fb304c7185c49d425d8caa2892116c4350905088e3dd883c82e305c402641fd8f7e0bca045c08f00a6022a0f8c70d0aad05ce7cf829702e507b614b81ec83d7077c21f40a78a5e029a0eec5e50e9d074610181f3005a0b320d9c6551cbd06860298c1a832b2ee40888a6a8317397468983b91b0105c618f804482c71c1c320905c82b71e6c0224153884a4a5a0a7c7dd09d9053682f8109002608cc4be414380221b7a09fc0110dc504f632a810680b31afc02c86dc825b1c1c7c9820108f2003a094c3ed074500d67d38498803f00d400f40659e9e019206cc44101b104762208142822b0e24205409183d60242083c00d01fd030608380ff218e042c08a8f930f5608cc060811d16b1030600c80c1102a1e443cd8ceb0cb22c9208ed0c706390456863802102163bb4403841f022a259c6f24115822a2a2c1dc8a76822b04541dc8ced210a338208acd57210a3522085c639238e111a083c0ff1042010c07d806318fd03fe07f8ce6820b004451640ff83fa03fc6a8839705e103fe1dc8dda81f71c3459c404d89aa1c340268b39111503a60c0804481570ee402240558c821c1c82e804d90962bfa022c449007201142a38d2e808b00e40228065049e03a2022c0391f4e33dc32b8d2c8073112401c80ad1a5e11b467280451a56187c0298bcb0682008453f4045815a00e402a846d08923e4c01083fb14fe3bec0264039889218d401c80451a5500e602a8053218e2f2c62b90b30f1e431c62b8053179602b4299803880ab015411980ab01d32cb432c8d2c815711240568149076202d48478d2f0c6a0d6407f80aa80ab0134056846d14fe044411980e91a5e01543838619015a11b4224835907f63b4447c92ee80ab08cc53f80e91a5e11242af80ad08da29fc088823301d234bc224863b08924a0c056846d00aa3b441c692ee81d302b4236805300320d045e540d98aea03ea056c53f1a5e11246728053179602b462b86c101b234ac30f86dd102a1e4483791cd09750366029822d179502b622480ad0c561124486855c815b14fc69780110892339469586390a4e3444245843d07124642049c34108d901566958ce50a66462468892d9075d01360298bca808b1b34383826f1f2601b423583e90a66080408a8f60808718d4383905c8073344423684cd225a16f4696402787123e7200fc03b00863f6200ec497027d003e2e186250d9a10c47c98707104e09fc100400d8c72003c0f8801f1e9e170c7c9846b001a1a7c13e8612801b088c0068567001e07c438585b70b220dd408081fa801f00342b3804d003a003c1b085910b26040438581fb2215003e7d4800e803f00342b382230e1616dc2c8814c803b1364632400f801a159c026822324fe06ca006c639001a013434e800f0732007a007c00d0d3a47bc02685390a86095c21483e9004e47ac92189d707ba1a8434d8c650a8a0684111800f1d460084029824f0316240c17180ad00a212ac0bd814f032a0db406a9151095e0c040e88044801f0134006869d07ba003c0318545049e3842006c00d001f0cbc00e400d801e0034026801f87ba151401c400f801a013429c854313ae003c359804d0a8614e4632800d0342088c8f791eb00a60f742a2825708520c44028817b032a093c921818b13ae02b425583e9004e1abc00f86f11206053c1b582e301aa074419384af008b043485d9035006a036200fc04d0446018c3268104801b15142a180210a7201342a18055015615140d08223001a007c0ca817b073200e6127838904b900360b8815f0d46013435986ab0a72150c02a87690b8614b41f983f9034203a40068019206e465c8cf9191231243942598509007100360b881090a7201342a180ab046614b42a29183008a00347148e411bd6056c23d918a808b15142a181290342047200fc539009a150c02a80ab04661a8c35986ab0ed2170c29683f307f2171c2e285b918ca15140d08223003e024c017811900c60efc085810702520114096847f15d62b5455984b508f60ffc8d1412980a62fd2083c1071b8a374455583d318fd041e022812d08fe2acc5388ac907fe0cdc23240938b860fcc049810702521b8c40a879100a604f4049834f061a0d5c4288846820f021c4c5812d10d1007e35585c30b8e1714632801f005e058c11f401f820e04640b4801e80ab49b42a285430042013402a80b5009e17142a1853903ba005c2a28223020a06640a94257a6a20f720d0c543009a1acc31c81a107ba0d6435186ab0d3a012429c8768834318e4149873881d3150c07486390e1619e4263804d0a6e12340a640e98e1616bc02686390d020ca433c84c72482014c359802107660f3a026c2230fae1c2c02686350a5642942159113098e11d4337404d8e16013420e802109e2244c29483f5166901360268f4f0e160684074834504c6029a0d0c04d04461c2c3eb8f4f0ae212a425f86390299013611187d71df215c4359870b03421bcc02684a923ae121c1f583f7097e178c2f2805506ea1ce40a683230e9a095a026c1a10ae21c2c174804c8343088c3eb85710d661c2c0d0848716720136172804d0d01088e029821104121c2c2da817502ee0d140c48222809b179431184ad009a0d7a074c0e9250100fe0c0921f03de1edc3d2857f0b060f441db82d9007d))))) (q (q (q (ReplayFast.packedGroup 6 0x431c29981e11c5632b47278e7908060cdc1cd414f8a66393c1cf8053185a14fc86392251c5632b434e84cd20c638b41fd8233029d050e0bf8143171d05fe32c8e7c8287014c61681a915ae4214715817f028506a636d845b0042050a0bfc24f0939050e73a86551cf9021673f80850cb637ea042c4e90db6050c029808482870fc4008865d171e1b8c0528815100a1fe43c887cd0d0a1a340a18c2d029a177496941438e2e0fc2082c053185902167158ad7185a04447d28e7e8107191416782d1227102067aa80b480ff0ccc187407d821205b2007c00f0caa01f440a81de80fb014c3ce8204801f01fc00782591455003e007801900fa1ffc40b86e280fb003c03f83cd00c60414105807d0442003c03f83cd00c6170c7a7862304f2003c00c808501064cdc046917880fb003c03f83cd00c6041410586db00fa0204042808302fe16e434186890d16050c40a87910f3a1f840d486b312263d3c31181f70466095c1ae85550e9a0e941a881c10ede22a20e0c053117d05fe007807f079a018c082820b010a020c329866102fe06a6509807f077224aa0bfc00f00fe0f341124105801e01fc04280830d7a3dbc0a18a13102a196432b800d0cca22944ce8a0102921eec436407f801e01fc0bf8019020a06a47da88f4820b003c03f81c1078a19540828a2a8353003c03f8105142605fe77681c080ff070403f88150f3a014c0d4817e8443195c4c841a98f3a1954102417f8e2a231203fc6b3102a1f843328081010a01fc0d4870d001a011402988a904420ea44a08829124a05fc39190128353014c359800d102a1e7430b804d0e1a1f843328081010a01fc46b8829117e05fc41e81a903d209ac43886590409088643c8659126d08161598617126d07060ef81c11029077e00780190dc507063ce805304fd003e0298221001e07040ef805310e1077e102800f0382077c44887bb0ebe1e4c12e826310ea279429f88848383077c029825d03820a5c02682230e0e1904332853311ae460445e429784ba0e7c0ef8205058e0a5c29f9225066e1974236869d12c644d44f642c784ba431c10287bb058e1d6c7d9861711b50b1e10287bb0a3e1ec43af879303de0b5c8594297a18e23ca131d0c704b908160e0800f05ca20e2007c25d0a7e077c029800f03820814040808500fe0a5c45f88af107a013413184cf03de1f4a14bc29703be097400782050a660b1c088882506010b1e4d3846d12a20b8c3ef87ba852f003c0e08081010a215c42787a50fce17a430b884484ff22bc30b890a84b30ee449b400f801e250412e81c104b2014c41e86170f3e1e4c13f884f052e210485982c70a66214a163c2330f9e133434791ed0b72174c1fd830b10b50a5e30b879f0f9e09740e08081010614cc1c68f7110a647b42ee885f10b509fe29f825c84b3097429f800f010201fc4dc827f0f46147c3f9825884ff003c30b825884c7014c45c425980a6235a110c25d03820814040807f109222bc48586170f46147c3f9853f12a1077e2a2825c801f0814007893707722592007c25d040a003c383822104b2242c45783c30702077a12cc3b91152195c3fa8914844308841dc8258844319544ac400f801e185c11082598caa24aa110c25d001e185c102890b04c601f40428083001a01143dd87610cae140448a8f6f077a082c11088da801f098c12e8081010a01fc04187a10f46140428f86551ede082c12c82970fe609fc48d800f1255096612e820504b225643dd82c713d90a5e0e08205115e088c462800d009909fe12e8205010201fc3f9827f12b226ac3dd853713d909fe12e80810106157c1198f7084c7070410288450772212212cc2590abd09760e08867040a25ac12e89fb0f761d6c7d98263127507060e0893b040a07044b5805311a209fc45080810106185c1798f710f3a042411987ad0f66265c32b8a2484ff0a5c0e0c2050382431c13f890b0786238213fc1c1218e0ee41de88da8383431c0e041df91c20ee446d41c192e225041da8904819b15b40e080cd03be04e2102c2050a8a09fa0fbc72903ed09fe102825d84ba0034506420584fe0b64174893b010a020413f82d905d2278410289b30f4a1f9c2f482638c2e0b32102c2d904fe0ba44f08085040a46ec29389d0840b09fc16c82e9040a23443f385e904c50ba602982e886032494179c9dd0c2d0ba617488bf0a6626f44f390fd0f46185c49242e98a7e151c1ce85330e120b8c3f385e905d2185c17942e985c61f8c33987cf117a22cc45c84d10afa45ec4bd82e911890bce17187e30ce61f3c48d89211222133c2be917b12f624ac174c20104150b8e04080850f4a46ec4d142d984fe27ec4ec853313861344040808500a6155402a87e70bd2185c022427f84fe0b640298081010a01fc04182e300aa280402289f710b2185c3d087a30a02147c7b786550fe6082c4f6846d001f14ec292800e85c70b8c49b8655125618d44da865910f10b8e17482e31456196432b88a5094e2672174c08100fe0ba425390d321ba185c3d1851f0fe614fc88a42e981962e6a171c635136a0b8a172c65910c10b8e31a870905c6196415986170f3a460429989cc85c718d438488710c2e1e748c0853311110b661d587090d62313213fc6ed04fe219c2b68a250caa1744506427f84fe0b3602988d084ff09fc45082978cb2) (ReplayFast.packedGroup 6 0x39a2033c0c100ce00345c44067818200348bf405580aa03ac06580850022019c03780b100ce043c042858701f627c2058c10f0b4a179c033805501d6032c042801100df07343308f2a80cf01bc0298067020e03fa037c10f01d6032c042805500a6048409680b116fa01bc0f486ce825b043c02a80eb019604fc40e8563102a1e7404280110cba347c5678e4906723eac9758c99033e0b4c1d24121829e2bf2087c053021e0acc32a8659184a03ec57e410f8a4e03fa083c0eb0196021435d805500220704119844505b503fe07580cb03be195432c80ff01f607da07fc0eb02fe032a075d0c700a9032e8ae80c1872e01567768055056a329404283c31a3d015677680551ce6015412d406790962bf202ac5450a8e0164029853f073a14cc02a8067182a3024021898f184a309c20184510285019e0218067018214cc7248ca5040a2b3a060c53f00863892033c53f00ce19740658b7080cf01540428533073a151c02c840300ce258c3a0833718a9019e5608451131e2b4202ac53f0a66014c02a8acd194611b41028e46806f18dc7038fa7082e0d7410989990475009e50786fd1c15003e0298c3e80033e5c0bc8001004e1242000ceb9001e000401386f5026e19fc28c84dc801f01640078fa308be3eb2007cfad0002019c2d980371f6e12c479d80271f12016c00740379e76009c7c486b30d6a0fac3ab812122ca3b5c7778f53034a00da033c6b500021ac42a4851d1e16009c09b8027043a019c30a8f668003000478581691f2d0006013849100023e5c37d86f50d621ad42a481770b6d0006060800103ae3efa060c0271f1100060138491026e18bc09d81c71326140c75c8fbf1f6e12cc03380011ecd01a60ca8c9080cf0a347cb4027804e03ac75c40278182009c37d806701fe01a430340ff8d660ca45cd40c181823f0c013805908c23eb2075c29d1f2d030614f8f9680d306f439084a2804f190c197806900c600640134067865e019c034c3290d621acc0d5406780c6019c34c927880cf0a147cb405980ce01a4065805880d3043c863805880cf016402182f080b301a402c81070182173c1f8813f102a1974033865501d62aa40c985391b850306029813d05650166096805901fe0d8c02981550cb2030457b415581820aca07fc06905ce03fa096c059021603fa02cc06907e2014c09f8815103a158c0aa82370caa37546f182b300b22aa40c98dc30a4e363c0c8405987e2014c159813f102a1f343c887f90032029402c8dc31f4a04b47e440599bc600642938059032105362c387fd00dd04b6275814c824f04ac0e240eb81fe14e438580110a5a049c0c88b5b169e0b1c1dc83d9166d01a61b4810b00d10346026809315b1031e62289268187406c121407f873201fa05ec01921a603e486e831b222902365428659146901b632189b48087010c3838635001a01b429980c3017a18fa036c0d105aa010c383812d0402146403640438a66151c129832f00a6010c38386350d6603ac376823d052209bc0c1808d2416129418383b2811b18d43838253047a0a44137869d20c61a7c0e780eb218e0cc41978053001a078c04680c725e639ac55287b902f508f61298635039e471c19090c7025a09ec1cf82aa839f1c1c31a8293053a1d9a075c7070c6a4a1c34e906307f6094c21882930a7e431c09682bd065e003411e810f048e073c12580eb08a215f40a142538e0e18d434041e3811a1e620d9c79106f1031e0f18fa904d1030e06180c70b41068609f92d682b7056c02640ed888a152201fc13f103e17ac40e8563102a1f843e687910cca021498681a1009a2fac5ea8a5d11a600fc07641a18f362ad20b1c0d904a637c206cc1a10366395c0b18149158a036470d8257210a1c1c1df42578366395c59c816281b306cc72b816301b2163440f82cf097a095c59c42cf8366395c127816284af186437386e3077d03660b181b31cae0364084831f1a29058e0b18b8084a7195c72f41638cb2397a040d11f01023aac1278d728103094c2368d7b04ae161c6b685811ade1bb42bd81631af2020475580631ae61b5c05a8e070ad63acc1ea877d13d1095e0b18d79010235d46bd86c304a649cc236416382c6447a129c00d05d902066bb911b0caa2eaa01ac49f121a48c401a813f102a1e442e1808104660d443468fa70f9a3e4c1fd8252806b170c01a88f1093d00d601a8053027e003402688150f9a0b3c7c985c30c46095c15982d11e5a198421b846b0e7d0b4632b8bfa859f30846098c0723da49f41fd862717ed0b3677a8892858f0d9c592403384f200ca007c00f05f5069e00781a68573003c15c4297801e4d8a06dc00f01b50006007800084ff003c2c54279801e115a131c00f08a9097600785ee84b3003c95a4225801e0c5a111d189098a4642110c4210b2d047631c811c8417100423942058fee27920fbcb71210a28fa0bfc17f1c49077e56990851c4d070636f88150f22077c1ab80bf0381077e36f88150f221e6c53e90851a01070600c86df102a1e443cd8d230353195c67a417fa10a2b3a0a7c65d184904161278064810b021473f81430a8e374a042c105010a05fc5c74085810a39d40a78e2b035205248428ad68353021420a8e74810b1b6c0428e2b029f050c29e8dd28287050c73f81a9029e39d20d4c1431cfe0e7c0298c2d0a7e)) (q (ReplayFast.packedGroup 6 0x4401f8073002608cc39a83fb137501ce01f839507e204fc40a810909363d7201fc03f078a04fc40a8655255a1974039805307060cbc386879105662cc45c9831f0f361e04401865b049208cc5b4853d068615d402c837f0a4e138c5c1838b0b0e4b9a039c053070604fc40a879102060acc5988073063d01461b08054809b1afc1d0403f8cba346c32a8314804b204c90091c5102a1f849238589060a13441c7922b045a46e200fc4ad25ee03c200ac52d0156215400a401b837e0b6a00ac045004a02ac0298527027e20742b188150f2207a400d8055002a08cc0ad87d1007d00560558389002a05d4194808f080d006e0228025009a006c00a808f0156014c2938011003e0b6c0df856b1b65007e2a881db02a20e241b180510f5207b413e82830a620dec87290bd206e443c0738427003e1e14229404d92e602aa012c0ab022a00540228025049a0c9416d80a307cd0096055838500360544012802b03350096055801b002a00bc27081ff041e286406a844d1a4207ac795401b8116005605580530a4e011400d8025002a008c166825f05b6024c0ae805502421604091401b8a4e02ac09f88150cca01140f4801b012615ec5b18055024203440918581009a11b456c81110359048e6078c3e824304fc40a87cd0cba04842c08a4b161209945bd41218cba04fc40a87cd0f22013423683cb1481024e0f480450156149c04940d191fa290a049c0111e6e013404983db01a1006e29380ab02a21b5c008804505b6061c1c484b700360e4c03a853100b20484091851509020a0c111412381560114690835b0f8e06e4089412180b21d0c07840f98a7a0022022c045015714c4004404582421c5c104804d008a04fc40a879d0f22081c07c865d0cb602ac03e8d610772380a07cc2090242081c07c412183d2301409f410f8caa3422055cb9701562d0207ccd9701563a1a065c6ef0269019e08780cb024234dc74c80670259032e0658539021d032e08781211b4a03e41088ae31c72032c05981228197043c0908da5027a032a087c1ab1d3234dc09681211b4a0ea4098810f0b3201547428e991cb6161c1c28f9b026e38e438682ff05b904de0908da5070a34dc07c8e9906562b8c103872a821f04c472d80f91a6e04846d2810f15c604dc46683911c7104de0d781211b4a1bb409b413d875206aa098c131027a04846d2853100b234dc07c8a190286043c57185271c7213fc10f8f0d0cde06e20a1c5271d32015474280f91a6e04846d28e3906561e04571413d824236940a887da826f15ac0d580ff875203fa098cd371d3204b61e18cba824701540d787d70ae215ec2968947259e1032090cf6b1d31043e74c88c10dda15b41d580ff8e1a02f2033cda50c5a369438783ab0ae6019c1ef813107061a9c1b88f7281f3014c61e40e9902a204c3f091c52376191c3ba40bf860e0242021c82f0086361c0298bdd01fe03a404c813f102a1e4405f82db046603e205fc0bf105d03e63cd8cd0817f03e46c380ff013204fc40a879100a62f74074849d046602fc1ab40f980a62f740748a9101f2361a074c0ff01d200846c040e981d2048440a879d0f22014c5ee865d021e2cf2074cd5d1b0e196c32f80e91b01048607f8d87020f04fc04c40ff81fe361c0838d810032014c5ee8d890cba28b459e88150f221e7432d8d5d021f334403ec79b063e08cc03e41079b0e041459e86591b0903fe548805317ba361c29e80f9a10a0202075c6db024503a62608b3c800300040ee40d780020a2a05bc001016d032e0008250818f00040cb409580020252061c0010e310306000861c817b000438040b18ad6015204cc0631dda002203fc22f00b10026004806280cf00043a8400980d214e41e282bf229e002403f8059057e03043c0856b00ce0f0c0588099008902c61e28d1281330f847964067878a32f46578c9b0b0e0e64033407f8a4e01a607e82bf0f0202f2033c32f078a32f435d88f700fe035c18981e908863f8c41b80d311ca32da004c3c500ce030c3c08009181e02c402a858107c20262004c52d018208443c083c5018603f415f80670972002423e80690dc220543c883c3018d00262b88055078a1f5c2bd92cf001211dc3498f431921030e29c8527078a1e0415f8067097203e407780551e861b8440a881d0fc2158c061921321ba054c07440c39cba0f0c68940c18f020b6c11983c5057e030c03340b1878a32bc56c8ee308d90216106826a80cf03f41e28c3f17720f0c5e640558162019c0428055079231aa037c0f100b101568638085016201bc03180cb0cb2032c02a80eb01fe030468f81490351030607f805501d601bc09f88150f22041c3cd831f0466042400980b50181041e07f805301d6032c02a8c2502922ff207fc655019503ae59580b107722cfa065c0b11b220ee469140c180de015400c8e71145a3eac9758815021208cc3ce816d1bed02c63c0805481534bac0f240558152431c0428055077a02149a98055815214fc02a808100aa02c463580551526014c5ef811101523e842998d7c8163431c054c05500ce364c02a805317be2a4c84280811b22006432b86551abe363431c85270c56130c05482330381019e03380b11a4619640858b2a8163019c69186551a3d01be5dd8e7b0cb2042c5c640678772021202ac05500ce03045c3865d1dda) (q (ReplayFast.packedGroup 6 0x1b6c0768039016a01cc1fd81b700aa15ac09f88150f9a13b426581010822108c06085510e8d01fe1fd848480e701cc8928b7a80e700e403986591dda02041dc8d0880e700e4776808107722ca2024c2e7007100fe00680398072004c8a7891d0f020ee4250403980a6089a019cfa5005700ac0198053002600ac01c82bf12322f8a015c10b00a63bb4015403980a60acc8f880130216003a019c05321a500b60098f6506f2344a015c2b30cb22bcc57a83b9161100a629e8098804b204c8e288150fc200942c491b90c8e491a013c013072e0ee454b4009801204fc40a879d0f22014c009807d187e0ee45f140238032004c830802725d6132469a4017827e204c900881b092a00441b1843d245617fc300850f0606099c92f83188027196c0148017002600fc01583b10a4e0aa401680231ad635746b28a2d1026471401988c91ac2161c3088d6680671bb46b380550b121842016c0cb03e100ae15a80130caa005c01f8029005a23340298cfd00aa0ad409f88150fc2005c29380130056301c5fd841314a500b616d8233002235ac66692eb17b20eb409240298052004c37440298052008c00980170a4e13a41ca8339005606744cd8df502ae1afc0d08e0f2466204c2dd8b27008211bc11a84d301ee098c3a281168057004c15a82db0a9a04fa014c0130caa0ee467e402380220fc200bc3f100a6005c09f88150466196c32a879100260acc3cd8cfc802f004c01185cf084e0e248c3801700520204009802300b201fc1dc81468053173c0118013084e01642018389230d008e049803e802f00fc00b806d00b1005e09f88150f9a1e443fc80110026014c1dd82330046177c3e280168047082c3cd8146802f27048ca401380e601641ca83f1027e20543ce8791002200fc0098655002e01f468b85270936342420189c0802f008c32a8013002e0e541f8813f102a1e4401f85cf06f62a144318ac70f360c7c0478233021204540f389f50b9a02da011c655002e15ac376839507e204fc40a803f0046149c0c9802b1c85008e1ca86550026005c1f88011007e345c1a08e1d119a010c1dc8e6480271954011839507e204fc40a8791007e004c7ae831f0051004e01183f1027e20543e6807300b23d5c00b83950f22004401f810900261e6c0194013821200b4011803f0466004c576402d80460fc409f88150f9a01cc02c8f57002e0e543ce8791002200fc01681090caa00cc03e8abb0772233454d40339a1200a42d483fb138100b601183f1027e20541ca8791007e3d7418f86550053126c542402387e204fc40a87cd00e601647ab80170ad61bb41ca881d0ac61e44332803f0046195401584d90052042418f88cd19b60f1c29c8038805734241dc80ff010100a61f88023027e005c32a881d0ac600fc01483b9119a0fc4008813f102a0e5400b85a907f62704119807300b2206c249803f13ea46dc6d44029807e173c466853919b609dc2244023804619546a140238caa0fc409f88150f220e543cd83390d7e204c2e9846f09a60fc409f88150f220e543cd8235047208cc1a9807300b20d8c01f8a2913ea09e474e8779087a039420d4017872a0fc409f88150f22204c02a80230f36005c2e9804c802f008c00b802b07e200fc2938395027e20543c8879b046600b41dc865500523612016c5270caa3992015c3f1027e20543c8839500460c7c08480170f9a01cc02c80552532173c0158e210712054400a817a80570fc409f88150046015401f87cd00e6016494c83b9057e0202014c3830115008e1f8813f0046149c02a807300b2125c32a8d17004a350a00bc16f002d008e1f8813f102a1f34039805900aa4a64087401780660fc4039802d005600fc2e78017085a1cd4008834b0056005c011802900b20e240a5842f0b9a02dc101821b008f0a3c1b7403387e200b400b8023005201cc1ca813f1036124c40a801101a20fec4e082330712052c1b78287051e02aa016c06b00aa01cc02c839507e204fc40d8493102a00442e7803307f6012432a89c1008e00b4216852708ce0e5411c823300e601641f8803f014e345c21e89f51a75029e1388349046604fc40a879d0f2205b418f80a704621a7498040a784e210cc1b182b105821f0407a8181158e10f421a8ae701b610241519150808f0fc4008813f102a0e544e082330caa1f34039805900aa4a643ce803f008e05b40538e4315760ee40c0844b0101029e2ba834d1dbe00ba023c9391a120d34017403387e204fc40a87cd00e6016402a9299072a1e4401f80330466011c12086550f3603446844033807e03540528199007e0fc41b18011027e20543c8839500e601641c480e700aa00cc99381b481474c9c4b9403387e201cc1c4803f013a0294051813f102a1f3402c9299072a1e44008836305960bac05386ff02060a3c8a8805f042e04848b490b722ce441c1fe840505f203d401941218caa074a081c389217a443c153827504e205d427180d1225646440cf836481cf0b7c14382a122a244fc8c490bd221e45cc02f821704720ff407a82fd0065035601f84ad06520aea068c575028a001a055c57507120164157806b00ea05bc00383fb08d101ce1f8803f00e608cc049c32907120e9a039c0730a7a0e541a783f1027e20543c886550f3631b47ae408b864a0ea42034073872a0fc409f88150ff2) (ReplayFast.packedGroup 6 0x3abc19e835700b206c41b182450096003c274859704aa052c08c90e5007244ac08987cb09e601dc0864039834a1cc402e4031802e006a012c011071242f2011c017004e04fc40a8791046604241ab801b800e0df200bc11d0031001e003800505b6093c11980530045001e00d80190a720014014853d0a4e001c127824107120934119813f102a1e4402c80530026056c018834d004a1a1c0be877d085e005c52a879b1501005e00982ef00a604fc40a879102b620742b18665007200ec3cd83511a2634cc345868d0676005a01dc00f002600140298c2f0b5900e6007805300260d5c7568be280630064014813f102a1e443328005001e014c00981090f4e0d5c1bd8be314aa2f340628054804b001c12682410032006c2cb8029069a04643d4401b803214e40148389000e093c119813f102a1e44002800f00a6004c044808710ba231c1ab80b90e91001e00c85751dbe015c00c85750a7a149c01884e30072009400382870512006a012c01900520e2429e805909fa05bc0784007803200e429c80070d0200641a6802904e2165c1478025013a0cb201cc01900520e2419481b5054900c600c89f50051006e00c80290a7a01641c4810c800f006429e80070842042c09484fd0052050420783fb000a1be400d86ef027e206c249801100b20ca4464802500d611a2015c019008e00a2012c389000a003c1528271025e00ba003c0190a7a149c2ba8e6f004a05043178006804b050400c80290a7a149c02c857509c6001c1c480f1051e05bc0b38030800f006401480110a7a01642ba838900ae088c0b781670612001c004c2710901001601580490cb200fc0128039013204fc40a879d0f22003c0298013000a00245f1807d16850026002803f00260ee45cf8039001e00fc0048024800b00fc00c8013165e0ec49bf8025014a0ec400c8527007202640228421081e1a1c002803b065216642ca81fd0dda03340c780c2809300fc009800f06aa368a002c0190a4e012400c80390132001413a803b004a0114210813f102615dc03180650d56172c02692c3017e0152026c5b9007e00e404c813f1026014c0098a15187e08a4026830700a9019600c80390132140c0128045081e0192031c019007202640028503004a0114207806300cb18bc0fc4063800a00fc0098019004a01142108039013204fc4968d391a6a08a4183805501d202b2002c03f001e004c03185030072011496c8059087a001404c8389231d001600c8039013200940228421081e15dc09f881b09260fec02c8011007e140c21e8edf0d0e119c002806b002600ec07784d9060e237c979883b018e00bc115848903f60e24152403b807e00e404c813f1026004402c80130d721b5c36a802b009201a401d866100ca026c21e8e831d2e161c2474069807e00e400780130af6018c04c813f1026480440d84950022016421e8af90a22098409d85aa809300fc0078013031500ee01d8049233100ee0158025003200e404c86d7008a103c34f8421007e125c1b1819d0026276c077830725e620ec01785db0912085413881fb0cfe1be403482f50092454406e812b04ce1de49649087217600ec04b404980720122034c0190aee049a032c03901321b5436b803f004a004c06c8e931e5a3a02031cda1013e3a4a024c3890131011600c8933004a15dc2568025003215dc0a280390d5a1a7c04c80a10b2e09c4980403f83b2009601f802506ee006426c86ed007215dc02980450a4e0ca403c809512661cf405d8091031a168406982c9087608cc0114045973600fe0128019108603aa012c0390db6008402a80190072003c00985271176009432b83471b45009604c813f00b2004c0128dee807314f400c402d8a6a0262007c781005a0154013800f027e20543c88eed00660d0c1c1832f0e1a00ac00c88030a4e0e2c09c87990efa06e433380cf06dd00ce0298013046624743cd90d2805b00ac01383831dda152c00c80130a4e03bc2cc9198805714e400c400f801e009e0148018801f0ea41928383001e08cc1758407264e0582007c0b3021604fc40a87910032149c029801302b6009c3cd8c19029a003a013c10b0032149c0098d13029a34e200cc039021600fc01c802b00260064013813f102a1e443ce8033021200b40528a1b00fa01141c38d12805b018c01c8027005a0124034853100c901a609f88150f220e24029815b065208cc1d340658032009c09f881d0ac6004c2d385871a261e04021c3b90085018e00988ba809301640168027027e004c01f8019009208cc40e80391bfa22ec1948781087643f4051818a809304fc40a87cd0f2200ac00983510f361a3427683ff19f100b600c8027005a00e41c48189012900b600c8027007e0e242a180590072021400983e308b200b41ff826d1c1500b67c88094804f018c3c08019804e00fc00c80530026048a00cc0190056004c1a083d7152d009e0098019007e00e401580530752048c51688150f221f3403492ab002a00b40138a80807f00e408580131c7622d401f8039075202cc4478015255500fe01c806d007204140098d73002600e408288ab1c7500e600c802b009204fc40a87910f9a01cc01f823300fe012409f88150f2200ac01f82330f3600e403986db0c723e4c1ab8111011a00840f2853100f60fba01fc0390f5600e403280b5007e)))) (q (q (ReplayFast.packedGroup 5 0xec0218026800b001400e802507720202002c4cd000a008400c80170772006a010c111245a03243e6802900721fbc13b401581fa003c32c8033003e00540188013111a008402480c8800b00142778ecf02e101968cd8065206901a6029801280b310d402c406788720162032c46100b1018e22e805880ab118c02c404d89be0152009c00f0cb21954009810b0099017632c800e80af11c4725403381f60046008800e8047003c08580118caa0132007c0230022003c1dc8032800b001449a404d800a019a025c00521e901260028372808f00141e04045800a0efa01fc00505c100ee0028d188073001466e4035800a2922019c0051b5d00c60028b78805f00145ca402d800a2d22015c005175100a60028d44804f00147334025800a3912011c0051a81007e0028b32803b0014685401b800a2a7200cc005150d005e0028aee802b00145c24013800a2c1a008c0051d41003e002800f1a823a841e183971989003e0028eed0355002608e80079c22001600c8005002e0b6c2228019000a005c16d80290aea001c0078053071200240c48011054a008c15540118032001400b82db002210842078009002a00a41c4857504e23b7c3d381a280230064002801705b600a41c4853d00b215d40038527002609d400840138032001400b82db0a4e002401483890a7a01642ba8007055618bc008c4e3003d002600c8005002e0b6c014838900ea05bc0b3801103ea0024068401182ce0064002801705b600a41c4807502de0d3429c801b0d0e10bc293800725ee01ac00a853d020e206c249801100b2004c1fd8467056e00ac27280248037005400d8005001e004c42e895b03de27ba00ac1750032001400b82db0aea001c0148389001e014c0c4801d002a0a94011c677076602f200ac01d0032001400b82db00520e240c48575002a001c01184212296103c0078053002609c413982891dbe1e9c29c8221005e0464227859b210e46641d982c301ae020c8ce8703173d007600c8005002e0b6c0148389002a001c01184212296004400e851b058a056460f40238032001400b82db00520e2429e857502ea008c27182750c5e0aaa011c005002e0b6c00c857500520e2429e8059000e007a00dc01900520e248944017800e0014007801900a6005c00d8299053606240c2401b802e006c0088053000e0014007801902e6061200dc02d0031005e00c801701f2005c003813f102a1e4401940178466001c00c80270022005c011803120c6070c27d80a9003500c600b8007047e006420c80270bc608cc09f88150f2200c41a883350c7200441c48f9f0e9600d496c8005000e005c05790890046) (ReplayFast.packedGroup 4 0x4cc14b81672069003e00280070a660a0481a805b001e17c413e917d01c20a0c8cd800d00aa047c8c3919d0236069c8cc400f800a14cc007828302d5003e14081d105060032003c0050c820784863800f02ce05bc0ba90e1217644a40e480f3000e0044143917c800f0014007816721c205bc85d913d03c219048a880132326001c8c683e50571001e0029151001e059c320919b218e07842a285331d62015c8ce91990bf204cc003400f800a190400782aa8027001429981bd231a14fc8cd8065002617ec031816702de05d403a908702c6461c87090bb22521f940338059092e144a009c0050a6614fc3f581bd230e018c8c64011800a038c89e8041233614cc29f81bb03a245bc8c6821905ee018c030918723261fac01e9086801f001481a85330a7e05ac8cd800d00aa07448c386cd0abe109c38e9287009e1bdc303400d80ca4632004c0050d9a18944138070800f058c6588587198500160118011001200140038005021600fa002c011021601a41a7800d067e001401b804b002602c400786590062007c0248035036620ac00a80451e9e3b2c7c940158be201348b1857b008e1f5402840138026012c19f8069001a0174018802f065600d2009c05d003d00160078659002a00140a4802b005a0ee400f4005801a00540298013000a)) (q (ReplayFast.packedGroup 2 0x1b94318863b03e601bc0008a1f22c90026002800f000e14cc29f8293052a40d48cd800d00aa461c96c83e900124592005c4af22fa0044007915105f2017c00a825d04b21c9c00590e102ce057c0b290352176037c894401583aa072c87081652251004607080e302ea44a2001c00f22a20be413f82250006) (q (ReplayFast.packedGroup 1 0x43840ba91290392001c14d919b001245f4008800b001e4544299801303e6464c8c684b10bf6000a000c0050012002c00780070a6614fc7cc8053055a) (ReplayFast.packedGroup 0 0x20e7c0024001800a151c00290c7000a0784002800102ce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33235 : (runProg 6 (evenMask 217) (s33235,get4 s33235 0) p33235).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h31 h40 h46 h54 h64 h76 h84 h93 h104 h108 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u95 := (R u31 Z1553 31)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s33235 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3806,Z6773,(R u1 Z5 1)⟩,⟨(R u76 Z791 76),(R Z4671 u127 127),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1724,Z5367,Z1724,Z1724⟩,⟨Z2637,Z5736,Z2637,Z2637⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4210,Z6976,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z999 84),(R Z4973 u93 93),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1893,(R Z5453 u127 127),Z1893,Z1893⟩,⟨(R u120 (R (R Z2930 u104 104) u118 118) 120),Z5838,(R u120 (R (R Z2930 u104 104) u118 118) 120),(R u120 (R (R Z2930 u104 104) u118 118) 120)⟩⟩,⟨⟨(R u65 Z424 65),Z4364,(R (R Z7302 u40 40) u104 104),(R u65 Z424 65)⟩,⟨(R u31 (R u7 Z1146 7) 31),Z5202,(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨Z2187,(R Z5543 u93 93),Z2187,Z2187⟩,⟨(R u126 (R Z3210 u118 118) 126),Z6192,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨Z609,Z4490,(R (R Z7718 u40 40) u104 104),Z609⟩,⟨Z1424,Z5280,Z1424,Z1424⟩,⟨Z2404,Z5619,Z2404,Z2404⟩,⟨Z3519,Z6492,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3866,Z6818,(R u65 Z27 65)⟩,⟨(R u65 Z840 65),(R Z4707 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1756,(R Z5389 u127 127),Z1756,Z1756⟩,⟨Z2680,(R Z5760 u127 127),Z2680,Z2680⟩⟩,⟨⟨Z291,Z4247,Z7062,Z291⟩,⟨(R u84 Z1015 84),Z4991,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1968,(R Z5480 u127 127),Z1968,Z1968⟩,⟨(R u121 Z2957 121),(R (R Z5871 u117 117) u127 127),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z472,(R Z4387 u93 93),Z7420,Z472⟩,⟨(R u120 (R u84 Z1215 84) 120),(R Z5221 u127 127),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨Z2241,(R Z5561 u93 93),Z2241,Z2241⟩,⟨Z3337,Z6264,Z3337,Z3337⟩⟩,⟨⟨Z654,Z4554,(R Z7767 u28 28),Z654⟩,⟨(R u31 Z1458 31),(R Z5303 u117 117),(R u31 Z1458 31),(R u31 Z1458 31)⟩,⟨(R Z2452 u127 127),Z5638,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3594,(R Z6568 u28 28),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4063,Z6863,(R u1 Z43 1)⟩,⟨(R u84 Z891 84),Z4930,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1788,(R Z5408 u117 117),Z1788,Z1788⟩,⟨(R u120 (R u84 Z2710 84) 120),(R Z5784 u117 117),(R u120 (R u84 Z2710 84) 120),(R u120 (R u84 Z2710 84) 120)⟩⟩,⟨⟨(R u71 Z322 71),Z4284,(R (R Z7153 u40 40) u104 104),(R u71 Z322 71)⟩,⟨Z1050,Z5021,Z1050,Z1050⟩,⟨(R u71 Z2019 71),Z5501,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3022 57),Z6028,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4419 u93 93) u127 127),(R (R Z7541 u40 40) u104 104),(R Z515 u12 12)⟩,⟨(R u57 Z1250 57),Z5240,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u108 Z2285 108),(R (R Z5582 u93 93) u117 117),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3386,Z6344,Z3386,Z3386⟩⟩,⟨⟨Z702,Z4594,Z702,Z702⟩,⟨(R u31 Z1564 31),(R Z5328 u93 93),(R u31 Z1564 31),(R u31 Z1564 31)⟩,⟨(R u57 Z2522 57),Z5667,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3656,(R (R Z6680 u40 40) u104 104),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4107 u117 117),Z6919,(R u7 (R u1 Z101 1) 7)⟩,⟨Z917,Z4953,Z917,Z917⟩,⟨Z1828,(R (R Z5430 u93 93) u127 127),Z1828,Z1828⟩,⟨Z2825,Z5809,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z340 7),Z4319,(R (R (R Z7252 u28 28) u40 40) u104 104),(R u7 Z340 7)⟩,⟨Z1108,(R Z5043 u117 117),Z1108,Z1108⟩,⟨(R u121 Z2123 121),(R Z5522 u93 93),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6112,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z577 76),(R Z4453 u117 117),(R (R Z7624 u40 40) u104 104),(R u76 Z577 76)⟩,⟨Z1340,Z5260,Z1340,Z1340⟩,⟨Z2345,Z5601,Z2345,Z2345⟩,⟨Z3455,Z6420,Z3455,Z3455⟩⟩,⟨⟨(R u71 Z742 71),Z4643,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1659,Z5345,Z1659,Z1659⟩,⟨Z2589,(R Z5703 u117 117),Z2589,Z2589⟩,⟨Z3735,Z6732,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3833,(R (R Z6788 u40 40) u104 104),(R u1 Z13 1)⟩,⟨(R u76 Z797 76),(R Z4678 u117 117),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1739,Z5374,Z1739,Z1739⟩,⟨Z2656,Z5741,Z2656,Z2656⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4219,(R Z6999 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1003 84),(R (R Z4978 u93 93) u127 127),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1899,Z5459,Z1899,Z1899⟩,⟨(R u57 Z2945 57),(R Z5846 u127 127),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z440,(R Z4370 u93 93),Z7340,Z440⟩,⟨(R u71 Z1161 71),(R Z5207 u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2207,(R (R Z5547 u93 93) u117 117),Z2207,Z2207⟩,⟨(R u126 Z3303 126),Z6212,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z625,Z4506,(R Z7746 u28 28),Z625⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5286,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2413,(R Z5624 u127 127),Z2413,Z2413⟩,⟨Z3546,(R (R Z6514 u40 40) u104 104),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3881,(R (R Z6824 u40 40) u104 104),(R u65 Z31 65)⟩,⟨(R u65 Z849 65),(R (R Z4717 u117 117) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1760,(R Z5393 u117 117),Z1760,Z1760⟩,⟨(R u84 Z2696 84),Z5766,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨Z295,(R Z4259 u93 93),Z7074,Z295⟩,⟨(R u84 Z1019 84),(R Z4998 u117 117),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z5484 u117 117),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u121 Z2961 121),Z5972,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z478 76),(R Z4394 u93 93),(R (R (R Z7448 u28 28) u40 40) u104 104),(R u76 Z478 76)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R Z5225 u93 93),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u108 Z2273 108),(R Z5566 u93 93),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3352,Z6284,Z3352,Z3352⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4562,(R (R Z7809 u40 40) u104 104),(R (R Z676 u30 30) u46 46)⟩,⟨(R u126 Z1541 126),(R Z5312 u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z5643 u117 117),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3610,Z6628,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4071,(R (R Z6869 u40 40) u104 104),(R u65 Z65 65)⟩,⟨Z899,Z4935,Z899,Z899⟩,⟨Z1794,(R Z5417 u127 127),Z1794,Z1794⟩,⟨(R u54 Z2723 54),Z5790,(R u54 Z2723 54),(R u54 Z2723 54)⟩⟩,⟨⟨(R u71 Z327 71),Z4295,Z7173,(R u71 Z327 71)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5027,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R Z2024 u104 104),(R Z5508 u127 127),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u57 Z3033 57),Z6048,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z520 76),Z4427,Z7577,(R u76 Z520 76)⟩,⟨(R u121 Z1276 121),Z5245,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2289 108),Z5588,(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨Z3418,Z6360,Z3418,Z3418⟩⟩,⟨⟨(R u7 Z710 7),Z4603,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u31 Z1574 31),(R Z5332 u93 93),(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨(R u121 Z2547 121),Z5674,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3672,Z6708,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4116,Z6925,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z940 u20 20),Z4959,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1844 u40 40) u44 44),Z5434,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R Z2850 u56 56),Z5817,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z363 71),Z4328,(R (R Z7267 u40 40) u104 104),(R u71 Z363 71)⟩,⟨Z1119,(R Z5050 u127 127),Z1119,Z1119⟩,⟨Z2136,(R Z5527 u93 93),Z2136,Z2136⟩,⟨(R u108 Z3117 108),(R Z6132 u28 28),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u108 (R u76 Z582 76) 108),Z4462,(R Z7644 u28 28),(R u108 (R u76 Z582 76) 108)⟩,⟨(R Z1365 u28 28),(R Z5264 u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2380 126),Z5606,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3470,(R (R Z6432 u40 40) u104 104),Z3470,Z3470⟩⟩,⟨⟨Z758,(R Z4648 u127 127),Z758,Z758⟩,⟨(R u65 Z1689 65),Z5350,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2608 u118 118),(R Z5713 u117 117),(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3754,Z6750,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3854,Z6800,(R u1 Z18 1)⟩,⟨(R u76 Z803 76),(R Z4689 u127 127),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1744,Z5380,Z1744,Z1744⟩,⟨Z2662,(R Z5748 u117 117),Z2662,Z2662⟩⟩,⟨⟨Z259,Z4227,Z7037,Z259⟩,⟨(R u84 Z1007 84),Z4982,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1921 u117 117),Z5467,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2949 121),Z5855,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z459,(R Z4375 u93 93),(R Z7361 u28 28),Z459⟩,⟨(R u71 Z1174 71),Z5211,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2214 u44 44),(R Z5552 u93 93),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3317,Z6228,Z3317,Z3317⟩⟩,⟨⟨Z638,Z4531,(R Z7752 u28 28),Z638⟩,⟨(R u76 Z1432 76),Z5293,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2429,(R Z5628 u117 117),Z2429,Z2429⟩,⟨Z3564,(R Z6540 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z35,Z3915,(R Z6840 u28 28),Z35⟩,⟨Z859,(R Z4732 u127 127),Z859,Z859⟩,⟨Z1764,Z5398,Z1764,Z1764⟩,⟨(R u84 Z2701 84),Z5772,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u7 Z306 7),Z4266,(R (R Z7090 u40 40) u104 104),(R u7 Z306 7)⟩,⟨Z1023,(R Z5008 u117 117),Z1023,Z1023⟩,⟨(R u7 Z1990 7),Z5489,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z5988,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u76 Z482 76),(R Z4403 u93 93),Z7471,(R u76 Z482 76)⟩,⟨(R u120 (R u84 Z1227 84) 120),(R (R Z5231 u93 93) u117 117),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R u108 (R u76 Z2277 76) 108),(R (R Z5571 u93 93) u127 127),(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨Z3372,Z6304,Z3372,Z3372⟩⟩,⟨⟨Z681,Z4582,(R (R Z7825 u40 40) u104 104),Z681⟩,⟨(R u126 Z1546 126),Z5317,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u108 Z2486 108),(R (R Z5649 u117 117) u127 127),(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3618,Z6644,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4086,Z6882,(R u65 Z69 65)⟩,⟨(R u84 Z904 84),Z4939,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1813,(R Z5421 u93 93),Z1813,Z1813⟩,⟨Z2735,Z5796,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z331 71),Z4307,Z7200,(R u71 Z331 71)⟩,⟨Z1082,Z5031,Z1082,Z1082⟩,⟨(R u57 Z2095 57),(R Z5512 u93 93),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3048 121),(R Z6064 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z529 76),Z4431,(R (R (R Z7592 u28 28) u40 40) u104 104),(R u76 Z529 76)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5251,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5592,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3427,Z6380,Z3427,Z3427⟩⟩,⟨⟨(R u31 (R u7 Z719 7) 31),Z4615,(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5336 u93 93) u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u54 Z2561 54),Z5685,(R u54 Z2561 54),(R u54 Z2561 54)⟩,⟨Z3713,Z6716,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4191,(R Z6936 u28 28),(R Z164 u20 20)⟩,⟨(R u84 Z945 84),Z4964,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u108 Z1853 108),Z5438,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u120 Z2909 120),(R Z5824 u117 117),(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨Z387,Z4342,(R (R Z7284 u40 40) u104 104),Z387⟩,⟨(R Z1127 u118 118),Z5193,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z5532 u93 93),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u126 Z3198 126),(R (R Z6152 u40 40) u104 104),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R Z4467 u127 127),(R Z7649 u28 28),(R u108 (R u76 Z588 76) 108)⟩,⟨(R Z1389 u95 95),Z5269,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u126 Z2388 126),Z5610,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3489,Z6452,Z3489,Z3489⟩⟩,⟨⟨Z778,Z4654,Z778,Z778⟩,⟨(R u65 Z1698 65),Z5358,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2613,Z5720,Z2613,Z2613⟩,⟨Z3760,(R (R Z6759 u40 40) u104 104),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3861,Z6812,(R u65 Z22 65)⟩,⟨(R u1 Z817 1),(R Z4696 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1752,Z5384,Z1752,Z1752⟩,⟨Z2666,Z5754,Z2666,Z2666⟩⟩,⟨⟨Z270,Z4235,Z7056,Z270⟩,⟨(R u84 Z1011 84),Z4986,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1931,Z5473,Z1931,Z1931⟩,⟨(R u121 Z2953 121),(R Z5862 u127 127),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z464 u12 12),(R Z4382 u93 93),(R Z7401 u28 28),(R Z464 u12 12)⟩,⟨(R (R Z1207 u20 20) u56 56),Z5216,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u108 Z2220 108),(R Z5557 u93 93),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3322,Z6244,Z3322,Z3322⟩⟩,⟨⟨(R Z650 u93 93),Z4548,(R (R (R Z7760 u28 28) u40 40) u104 104),(R Z650 u93 93)⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5298,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R Z2448 u127 127),Z5633,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3579,(R (R (R Z6552 u28 28) u40 40) u104 104),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4055,Z6856,(R u1 Z39 1)⟩,⟨Z884,Z4925,Z884,Z884⟩,⟨Z1770,Z5403,Z1770,Z1770⟩,⟨(R u120 (R u84 Z2705 84) 120),Z5777,(R u120 (R u84 Z2705 84) 120),(R u120 (R u84 Z2705 84) 120)⟩⟩,⟨⟨(R u71 Z318 71),Z4275,(R (R Z7123 u40 40) u104 104),(R u71 Z318 71)⟩,⟨Z1044,Z5016,Z1044,Z1044⟩,⟨(R u7 Z1996 7),(R Z5495 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3018,(R (R Z6010 u40 40) u104 104),Z3018,Z3018⟩⟩,⟨⟨Z491,(R (R Z4408 u93 93) u117 117),(R Z7512 u28 28),Z491⟩,⟨(R u57 Z1242 57),Z5236,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 (R u76 Z2281 76) 108),(R (R Z5576 u93 93) u127 127),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3378,Z6328,Z3378,Z3378⟩⟩,⟨⟨Z692,(R Z4587 u127 127),Z692,Z692⟩,⟨(R u31 Z1557 31),Z5321,(R u31 Z1557 31),(R u31 Z1557 31)⟩,⟨Z2507,(R Z5659 u117 117),Z2507,Z2507⟩,⟨Z3644,(R (R Z6656 u40 40) u104 104),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z88,Z4095,Z6895,Z88⟩,⟨Z908,(R Z4948 u117 117),Z908,Z908⟩,⟨Z1817,(R Z5425 u93 93),Z1817,Z1817⟩,⟨(R u62 (R u54 Z2781 54) 62),(R Z5803 u117 117),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4313 u93 93),Z7224,(R u7 Z335 7)⟩,⟨(R u54 Z1092 54),Z5036,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R u121 Z2115 121),(R Z5516 u93 93),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z3069 u127 127),(R (R Z6084 u40 40) u104 104),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u76 Z573 76),Z4447,(R (R Z7607 u40 40) u104 104),(R u76 Z573 76)⟩,⟨Z1336,Z5256,Z1336,Z1336⟩,⟨Z2336,(R Z5597 u127 127),Z2336,Z2336⟩,⟨Z3445,Z6400,Z3445,Z3445⟩⟩,⟨⟨(R u31 (R u7 Z725 7) 31),Z4623,(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨(R Z1655 u95 95),Z5341,(R Z1655 u95 95),(R Z1655 u95 95)⟩,⟨(R u54 Z2573 54),Z5696,(R u54 Z2573 54),(R u54 Z2573 54)⟩,⟨Z3719,Z6723,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4199 u93 93),(R (R Z6941 u40 40) u104 104),(R u84 Z186 84)⟩,⟨Z961,(R Z4968 u93 93),Z961,Z961⟩,⟨Z1876,Z5444,Z1876,Z1876⟩,⟨(R u120 (R (R Z2925 u104 104) u118 118) 120),(R Z5831 u127 127),(R u120 (R (R Z2925 u104 104) u118 118) 120),(R u120 (R (R Z2925 u104 104) u118 118) 120)⟩⟩,⟨⟨(R u1 Z398 1),Z4350,(R Z7297 u28 28),(R u1 Z398 1)⟩,⟨(R u7 Z1135 7),Z5197,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u108 Z2166 108),(R Z5536 u93 93),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u126 Z3203 126),Z6176,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u108 (R u76 Z592 76) 108),Z4478,Z7676,(R u108 (R u76 Z592 76) 108)⟩,⟨(R Z1393 u95 95),Z5275,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u126 Z2394 126),Z5615,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3500,Z6472,Z3500,Z3500⟩⟩,⟨⟨(R u76 Z785 76),Z4666,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u65 Z1704 65),Z5363,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2620,(R Z5728 u117 117),Z2620,Z2620⟩,⟨Z3776,Z6766,Z3776,Z3776⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3823,(R (R Z6774 u40 40) u104 104),(R u1 Z6 1)⟩,⟨Z794,(R Z4672 u127 127),Z794,Z794⟩,⟨Z1726,(R Z5369 u117 117),Z1726,Z1726⟩,⟨Z2645,(R Z5737 u127 127),Z2645,Z2645⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4212,(R (R Z6987 u40 40) u104 104),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1000 84),(R Z4974 u93 93),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1894,Z5454,Z1894,Z1894⟩,⟨(R u57 Z2939 57),(R Z5839 u117 117),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4366 u127 127),(R Z7310 u28 28),(R u65 Z427 65)⟩,⟨(R u7 Z1148 7),Z5203,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2189,(R Z5544 u93 93),Z2189,Z2189⟩,⟨(R u31 Z3231 31),(R Z6196 u28 28),(R u31 Z3231 31),(R u31 Z3231 31)⟩⟩,⟨⟨Z620,Z4491,(R (R Z7725 u40 40) u104 104),Z620⟩,⟨(R u84 Z1425 84),(R Z5281 u117 117),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2405,Z5620,Z2405,Z2405⟩,⟨Z3521,(R Z6496 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3868,(R Z6819 u28 28),(R u65 Z28 65)⟩,⟨(R u65 Z843 65),(R Z4708 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1757,Z5390,Z1757,Z1757⟩,⟨(R u120 Z2693 120),Z5761,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨Z292,Z4248,(R (R Z7063 u40 40) u104 104),Z292⟩,⟨(R u84 Z1016 84),Z4992,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R (R Z1971 u104 104) u118 118),Z5481,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u121 Z2958 121),Z5956,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z473,(R Z4390 u93 93),(R Z7424 u28 28),Z473⟩,⟨(R u120 Z1217 120),(R Z5222 u93 93),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u108 Z2270 108),(R (R Z5562 u93 93) u117 117),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3339,Z6268,Z3339,Z3339⟩⟩,⟨⟨Z657,Z4555,Z7797,Z657⟩,⟨(R u31 Z1461 31),Z5305,(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨(R Z2453 u127 127),(R Z5639 u117 117),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3595,(R (R Z6610 u40 40) u104 104),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4064,(R (R Z6864 u40 40) u104 104),(R u1 Z44 1)⟩,⟨(R u84 Z892 84),Z4931,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1789,(R Z5411 u127 127),Z1789,Z1789⟩,⟨(R u120 (R u84 Z2711 84) 120),(R (R Z5785 u117 117) u127 127),(R u120 (R u84 Z2711 84) 120),(R u120 (R u84 Z2711 84) 120)⟩⟩,⟨⟨(R u71 Z324 71),Z4286,Z7155,(R u71 Z324 71)⟩,⟨(R Z1072 u117 117),Z5023,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2021 71),(R Z5502 u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3029 57),Z6036,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z4420 u93 93) u127 127),(R (R Z7559 u40 40) u104 104),(R Z517 u12 12)⟩,⟨(R u121 Z1265 121),Z5241,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 (R u76 Z2286 76) 108),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨Z3388,Z6348,Z3388,Z3388⟩⟩,⟨⟨Z703,Z4595,Z703,Z703⟩,⟨(R u31 Z1566 31),(R Z5329 u93 93),(R u31 Z1566 31),(R u31 Z1566 31)⟩,⟨(R u121 Z2535 121),(R Z5668 u117 117),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3661,(R (R Z6682 u40 40) u104 104),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4108 u117 117),Z6920,(R u71 (R u65 Z115 65) 71)⟩,⟨Z928,Z4954,Z928,Z928⟩,⟨Z1834,Z5431,Z1834,Z1834⟩,⟨Z2836,(R Z5810 u127 127),Z2836,Z2836⟩⟩,⟨⟨(R u7 Z342 7),Z4320,(R Z7254 u28 28),(R u7 Z342 7)⟩,⟨Z1110,Z5045,Z1110,Z1110⟩,⟨(R u121 Z2125 121),(R Z5523 u93 93),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z6120,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4454 u117 117),(R (R Z7625 u40 40) u104 104),(R u76 Z578 76)⟩,⟨Z1341,Z5261,Z1341,Z1341⟩,⟨Z2346,Z5602,Z2346,Z2346⟩,⟨Z3456,Z6424,Z3456,Z3456⟩⟩,⟨⟨(R u71 Z746 71),Z4644,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1663 1),Z5346,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2596,(R (R Z5704 u117 117) u127 127),Z2596,Z2596⟩,⟨Z3737,Z6733,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3835,Z6790,(R u1 Z15 1)⟩,⟨Z799,(R Z4680 u117 117),Z799,Z799⟩,⟨Z1740,Z5375,Z1740,Z1740⟩,⟨Z2658,(R Z5742 u127 127),Z2658,Z2658⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4220,(R (R Z7011 u40 40) u104 104),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1004 84),Z4979,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1902,(R Z5460 u117 117),Z1902,Z1902⟩,⟨(R u57 Z2946 57),(R (R Z5849 u117 117) u127 127),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z446,(R Z4371 u93 93),(R (R (R Z7357 u28 28) u40 40) u104 104),Z446⟩,⟨(R u71 Z1165 71),(R Z5208 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2210 u44 44),(R Z5549 u93 93),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R (R Z6214 u40 40) u104 104),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z626,Z4508,(R Z7748 u28 28),Z626⟩,⟨(R u84 Z1429 84),(R Z5288 u117 117),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2418,Z5625,Z2418,Z2418⟩,⟨Z3547,(R (R Z6516 u40 40) u104 104),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3882,Z6826,(R u65 Z32 65)⟩,⟨(R u65 Z853 65),(R (R Z4719 u117 117) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1761,Z5395,Z1761,Z1761⟩,⟨(R u120 Z2697 120),(R Z5767 u127 127),(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨Z296,(R Z4260 u93 93),Z7075,Z296⟩,⟨(R u84 Z1020 84),Z5000,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z1975 u118 118),Z5486,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2962 121),Z5976,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4399 u93 93),(R Z7451 u28 28),(R u76 Z479 76)⟩,⟨(R u120 Z1223 120),(R Z5227 u93 93),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u108 Z2274 108),(R Z5567 u93 93),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3353,Z6292,Z3353,Z3353⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4567,(R (R Z7810 u40 40) u104 104),(R (R Z677 u30 30) u46 46)⟩,⟨(R u126 Z1542 126),(R Z5313 u93 93),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R (R Z2479 u40 40) u44 44) u64 64),Z5645,(R (R (R Z2479 u40 40) u44 44) u64 64),(R (R (R Z2479 u40 40) u44 44) u64 64)⟩,⟨Z3613,Z6632,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4074,Z6871,(R u65 Z66 65)⟩,⟨(R u84 Z901 84),(R Z4936 u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1797,(R Z5418 u93 93),Z1797,Z1797⟩,⟨(R u54 Z2725 54),(R Z5792 u117 117),(R u54 Z2725 54),(R u54 Z2725 54)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4298 u117 117),(R Z7178 u28 28),(R u71 Z328 71)⟩,⟨Z1076,(R Z5028 u127 127),Z1076,Z1076⟩,⟨Z2083,(R Z5509 u93 93),Z2083,Z2083⟩,⟨(R u57 Z3034 57),Z6052,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z522 76),Z4428,(R (R Z7583 u40 40) u104 104),(R u76 Z522 76)⟩,⟨(R u121 Z1277 121),(R Z5246 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2295,Z5589,Z2295,Z2295⟩,⟨Z3422,(R Z6364 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u31 (R u7 Z713 7) 31),Z4604,(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨(R u31 Z1578 31),(R Z5333 u93 93),(R u31 Z1578 31),(R u31 Z1578 31)⟩,⟨(R u121 Z2548 121),Z5675,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3707,Z6712,Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z141,(R Z4118 u127 127),Z6926,Z141⟩,⟨(R Z941 u20 20),Z4960,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u108 Z1846 108),Z5435,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u120 Z2857 120),(R Z5819 u117 117),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 Z366 71),Z4330,(R (R Z7273 u40 40) u104 104),(R u71 Z366 71)⟩,⟨(R Z1124 u118 118),(R Z5052 u117 117),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2145,(R (R Z5528 u93 93) u117 117),Z2145,Z2145⟩,⟨Z3119,Z6144,Z3119,Z3119⟩⟩,⟨⟨(R u76 Z584 76),Z4463,(R Z7645 u28 28),(R u76 Z584 76)⟩,⟨Z1381,Z5266,Z1381,Z1381⟩,⟨(R u126 Z2382 126),(R Z5607 u127 127),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3471,Z6440,Z3471,Z3471⟩⟩,⟨⟨Z762,Z4650,Z762,Z762⟩,⟨(R u65 Z1692 65),(R Z5351 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2610,Z5715,Z2610,Z2610⟩,⟨Z3756,(R Z6754 u28 28),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3858,(R (R Z6801 u40 40) u104 104),(R u65 Z19 65)⟩,⟨Z808,(R Z4691 u127 127),Z808,Z808⟩,⟨Z1746,(R Z5381 u127 127),Z1746,Z1746⟩,⟨Z2663,(R (R Z5749 u117 117) u127 127),Z2663,Z2663⟩⟩,⟨⟨Z267,Z4228,(R (R Z7048 u40 40) u104 104),Z267⟩,⟨(R u84 Z1008 84),Z4983,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1922 u117 117),Z5468,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2950 121),(R Z5856 u127 127),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z460,(R Z4376 u93 93),(R (R Z7372 u40 40) u104 104),Z460⟩,⟨Z1182,Z5212,Z1182,Z1182⟩,⟨(R u108 Z2216 108),(R Z5553 u93 93),(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3318,Z6232,Z3318,Z3318⟩⟩,⟨⟨(R Z646 u93 93),Z4535,(R (R (R Z7754 u28 28) u40 40) u104 104),(R Z646 u93 93)⟩,⟨Z1433,(R Z5294 u117 117),Z1433,Z1433⟩,⟨Z2431,Z5630,Z2431,Z2431⟩,⟨Z3566,(R Z6544 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3923,(R Z6841 u28 28),(R u1 Z36 1)⟩,⟨Z864,Z4922,Z864,Z864⟩,⟨Z1765,(R Z5399 u117 117),Z1765,Z1765⟩,⟨(R u84 Z2702 84),(R Z5773 u127 127),(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨(R u7 Z314 7),Z4267,(R (R Z7102 u40 40) u104 104),(R u7 Z314 7)⟩,⟨Z1025,Z5010,Z1025,Z1025⟩,⟨(R u7 Z1992 7),(R Z5490 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z5992 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z484,(R Z4404 u93 93),(R (R Z7474 u40 40) u104 104),Z484⟩,⟨(R u120 Z1228 120),(R Z5233 u93 93),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u108 (R u76 Z2278 76) 108),(R Z5572 u93 93),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z3373,Z6308,Z3373,Z3373⟩⟩,⟨⟨Z683,Z4583,(R (R Z7835 u40 40) u104 104),Z683⟩,⟨(R Z1547 u93 93),Z5318,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R u108 Z2487 108),(R Z5652 u127 127),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3619,Z6648,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4087,Z6889,(R u65 Z70 65)⟩,⟨(R u84 Z905 84),Z4941,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1814,(R Z5422 u93 93),Z1814,Z1814⟩,⟨(R Z2745 u61 61),Z5800,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4309 u127 127),(R (R Z7210 u40 40) u104 104),(R u71 Z332 71)⟩,⟨(R u54 Z1083 54),(R Z5032 u117 117),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u57 Z2097 57),(R Z5513 u93 93),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z3058 121),Z6076,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z535,Z4434,(R Z7594 u28 28),Z535⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5252,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5593,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3428,(R (R Z6382 u40 40) u104 104),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z720 7),Z4616,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1649,(R Z5338 u93 93),Z1649,Z1649⟩,⟨(R u54 Z2567 54),(R Z5686 u127 127),(R u54 Z2567 54),(R u54 Z2567 54)⟩,⟨Z3715,Z6717,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4192,Z6938,(R (R Z165 u12 12) u20 20)⟩,⟨(R u84 Z948 84),(R Z4965 u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u108 Z1858 108),(R Z5439 u117 117),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u120 Z2911 120),Z5826,(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u1 Z389 1),Z4343,(R (R Z7285 u40 40) u104 104),(R u1 Z389 1)⟩,⟨(R Z1128 u118 118),(R Z5194 u93 93),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5533 u93 93),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3199 126),Z6160,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u76 Z589 76),(R Z4468 u127 127),(R Z7650 u28 28),(R u76 Z589 76)⟩,⟨(R Z1390 u95 95),Z5270,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u126 Z2390 126),Z5611,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3491,(R Z6456 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R Z779 u12 12),Z4655,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1700 65),(R Z5359 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2614,(R Z5721 u117 117),Z2614,Z2614⟩,⟨Z3762,Z6761,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3862,(R (R Z6813 u40 40) u104 104),(R u65 Z23 65)⟩,⟨(R u1 Z823 1),Z4703,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1753,Z5385,Z1753,Z1753⟩,⟨Z2668,Z5756,Z2668,Z2668⟩⟩,⟨⟨Z287,Z4236,(R Z7058 u28 28),Z287⟩,⟨(R u84 Z1012 84),(R Z4987 u117 117),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u54 Z1934 54),Z5475,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u121 Z2954 121),(R Z5864 u117 117),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4383 u93 93),(R (R Z7406 u40 40) u104 104),(R u76 Z467 76)⟩,⟨(R u84 Z1209 84),Z5217,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u108 Z2221 108),(R (R Z5558 u93 93) u127 127),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3323,Z6248,Z3323,Z3323⟩⟩,⟨⟨(R Z651 u93 93),(R Z4549 u127 127),(R (R (R Z7761 u28 28) u40 40) u104 104),(R Z651 u93 93)⟩,⟨(R u84 Z1438 84),(R Z5299 u117 117),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2449,(R Z5634 u117 117),Z2449,Z2449⟩,⟨Z3589,(R Z6560 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4056,Z6857,(R u1 Z40 1)⟩,⟨(R Z885 u20 20),Z4926,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1771,(R Z5404 u117 117),Z1771,Z1771⟩,⟨(R u84 Z2707 84),(R Z5778 u127 127),(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u71 Z319 71),Z4278,(R (R (R Z7132 u28 28) u40 40) u104 104),(R u71 Z319 71)⟩,⟨Z1046,(R Z5017 u117 117),Z1046,Z1046⟩,⟨(R u7 Z1997 7),Z5497,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3019 57),(R (R Z6012 u40 40) u104 104),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z493,(R Z4415 u93 93),(R (R Z7517 u40 40) u104 104),Z493⟩,⟨(R u57 Z1244 57),Z5237,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u108 Z2282 108),(R (R Z5577 u93 93) u117 117),(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3382,(R (R Z6330 u40 40) u104 104),Z3382,Z3382⟩⟩,⟨⟨Z699,Z4590,Z699,Z699⟩,⟨(R u31 Z1558 31),(R Z5323 u117 117),(R u31 Z1558 31),(R u31 Z1558 31)⟩,⟨(R u57 Z2509 57),Z5661,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3645,Z6664,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4099,(R (R Z6896 u40 40) u104 104),(R u7 (R u1 Z89 1) 7)⟩,⟨Z909,Z4950,Z909,Z909⟩,⟨Z1818,(R Z5426 u93 93),Z1818,Z1818⟩,⟨(R u62 (R u54 Z2789 54) 62),Z5805,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4315 u93 93),(R (R Z7233 u40 40) u104 104),(R u7 Z336 7)⟩,⟨(R u54 Z1095 54),Z5040,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u121 Z2117 121),(R (R Z5517 u93 93) u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3071,Z6092,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z574 76),Z4448,Z7612,(R u76 Z574 76)⟩,⟨Z1337,(R Z5257 u127 127),Z1337,Z1337⟩,⟨Z2339,Z5598,Z2339,Z2339⟩,⟨Z3451,Z6404,Z3451,Z3451⟩⟩,⟨⟨(R u71 Z733 71),Z4624,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1656 u95 95),Z5342,(R Z1656 u95 95),(R Z1656 u95 95)⟩,⟨Z2576,(R Z5697 u127 127),Z2576,Z2576⟩,⟨Z3721,Z6725,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),(R Z4200 u93 93),(R (R Z6954 u40 40) u104 104),(R u84 (R u76 Z187 76) 84)⟩,⟨Z969,(R Z4969 u93 93),Z969,Z969⟩,⟨Z1879,Z5448,Z1879,Z1879⟩,⟨(R u120 (R Z2926 u118 118) 120),(R Z5833 u117 117),(R u120 (R Z2926 u118 118) 120),(R u120 (R Z2926 u118 118) 120)⟩⟩,⟨⟨(R u65 Z415 65),Z4352,Z7299,(R u65 Z415 65)⟩,⟨(R u31 (R u7 Z1137 7) 31),Z5198,(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨(R u108 Z2173 108),(R Z5537 u93 93),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u126 Z3205 126),Z6180,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z593 76),Z4480,(R (R Z7680 u40 40) u104 104),(R u76 Z593 76)⟩,⟨Z1421,(R Z5276 u127 127),Z1421,Z1421⟩,⟨Z2401,(R Z5616 u127 127),Z2401,Z2401⟩,⟨Z3501,(R (R Z6476 u40 40) u104 104),Z3501,Z3501⟩⟩,⟨⟨Z787,Z4667,Z787,Z787⟩,⟨Z1712,Z5364,Z1712,Z1712⟩,⟨Z2623,(R Z5731 u127 127),Z2623,Z2623⟩,⟨Z3784,(R Z6769 u28 28),Z3784,Z3784⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3824,Z6776,(R u1 Z7 1)⟩,⟨(R u76 Z795 76),Z4675,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1728,Z5371,Z1728,Z1728⟩,⟨Z2646,Z5738,Z2646,Z2646⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4215,(R Z6993 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1001 84),(R (R Z4975 u93 93) u117 117),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1897,Z5455,Z1897,Z1897⟩,⟨(R u57 Z2940 57),Z5841,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4367 u127 127),(R (R Z7327 u40 40) u104 104),(R u65 Z430 65)⟩,⟨(R u31 (R u7 Z1149 7) 31),(R Z5204 u117 117),(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨Z2200,(R Z5545 u93 93),Z2200,Z2200⟩,⟨(R (R Z3232 u61 61) u64 64),Z6204,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z621,(R Z4498 u117 117),(R Z7741 u28 28),Z621⟩,⟨(R u76 Z1426 76),Z5283,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2406,(R Z5621 u117 117),Z2406,Z2406⟩,⟨Z3522,Z6508,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3875,Z6822,(R u65 Z29 65)⟩,⟨(R u65 Z845 65),(R Z4715 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1758,Z5391,Z1758,Z1758⟩,⟨Z2694,Z5762,Z2694,Z2694⟩⟩,⟨⟨Z293,(R Z4251 u127 127),Z7070,Z293⟩,⟨(R u84 Z1017 84),Z4996,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1972 u104 104),Z5482,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u121 Z2959 121),Z5964,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z476,(R Z4391 u93 93),(R (R Z7439 u40 40) u104 104),Z476⟩,⟨(R u84 Z1219 84),(R Z5223 u93 93),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u108 Z2271 108),(R Z5564 u93 93),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3341,Z6272,Z3341,Z3341⟩⟩,⟨⟨Z663,Z4556,(R (R Z7798 u40 40) u104 104),Z663⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5308 u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2454,Z5641,Z2454,Z2454⟩,⟨Z3596,(R (R Z6612 u40 40) u104 104),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4067 u93 93),Z6866,(R u65 Z62 65)⟩,⟨(R u84 Z894 84),Z4932,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1790,(R Z5413 u117 117),Z1790,Z1790⟩,⟨(R u84 Z2712 84),(R Z5788 u127 127),(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨(R u71 Z325 71),Z4291,(R (R Z7158 u40 40) u104 104),(R u71 Z325 71)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5024,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u71 Z2022 71),(R Z5504 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3030 57),Z6040,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z518 u12 12),Z4422,(R Z7568 u28 28),(R Z518 u12 12)⟩,⟨(R u121 Z1270 121),Z5242,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 (R u76 Z2287 76) 108),(R (R Z5586 u93 93) u127 127),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z3412,Z6352,Z3412,Z3412⟩⟩,⟨⟨Z704,Z4596,Z704,Z704⟩,⟨(R u31 Z1571 31),(R Z5330 u93 93),(R u31 Z1571 31),(R u31 Z1571 31)⟩,⟨(R u121 Z2541 121),Z5670,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3663,(R (R Z6684 u40 40) u104 104),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4114,(R Z6922 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z935,Z4955,Z935,Z935⟩,⟨(R (R Z1839 u40 40) u44 44),Z5432,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨Z2839,(R (R Z5813 u117 117) u127 127),Z2839,Z2839⟩⟩,⟨⟨(R u71 Z361 71),Z4322,(R Z7255 u28 28),(R u71 Z361 71)⟩,⟨Z1114,(R Z5046 u127 127),Z1114,Z1114⟩,⟨(R u121 Z2126 121),(R Z5525 u93 93),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u108 Z3105 108),Z6124,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R Z4455 u117 117),Z7630,(R u108 (R u76 Z579 76) 108)⟩,⟨Z1355,Z5262,Z1355,Z1355⟩,⟨Z2347,Z5603,Z2347,Z2347⟩,⟨Z3458,Z6428,Z3458,Z3458⟩⟩,⟨⟨(R u71 Z749 71),(R Z4646 u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1672 1),Z5347,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2602,(R Z5707 u127 127),Z2602,Z2602⟩,⟨Z3739,(R (R Z6743 u40 40) u104 104),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3837,Z6794,(R u1 Z16 1)⟩,⟨Z800,Z4687,Z800,Z800⟩,⟨Z1741,Z5376,Z1741,Z1741⟩,⟨Z2660,(R Z5743 u117 117),Z2660,Z2660⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4224,(R (R Z7028 u40 40) u104 104),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1005 84),Z4980,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1919,(R Z5463 u127 127),Z1919,Z1919⟩,⟨(R u57 Z2947 57),(R Z5852 u127 127),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z450,(R Z4372 u93 93),(R Z7359 u28 28),Z450⟩,⟨(R u71 Z1167 71),Z5209,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2212 u44 44),(R (R Z5550 u93 93) u127 127),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u126 (R u120 Z3305 120) 126),(R (R Z6216 u40 40) u104 104),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨Z629,(R Z4510 u127 127),(R (R (R Z7749 u28 28) u40 40) u104 104),Z629⟩,⟨(R u76 Z1430 76),Z5290,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2425,Z5626,Z2425,Z2425⟩,⟨Z3548,Z6524,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3883,Z6833,(R u65 Z33 65)⟩,⟨(R u65 Z854 65),(R (R Z4720 u117 117) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1762,(R Z5396 u127 127),Z1762,Z1762⟩,⟨(R u120 Z2698 120),Z5768,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨Z297,Z4262,Z7076,Z297⟩,⟨(R u84 Z1021 84),(R Z5001 u127 127),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z5487 u127 127),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u121 Z2963 121),Z5980,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z480 76),(R Z4400 u93 93),(R (R Z7463 u40 40) u104 104),(R u76 Z480 76)⟩,⟨(R u120 Z1224 120),(R Z5228 u93 93),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u108 (R u76 Z2275 76) 108),(R (R Z5568 u93 93) u117 117),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z3355,Z6296,Z3355,Z3355⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4571,Z7822,(R (R Z678 u30 30) u46 46)⟩,⟨(R u126 Z1544 126),Z5314,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R Z5646 u127 127),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64)⟩,⟨Z3615,(R (R Z6634 u40 40) u104 104),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4082,(R (R Z6875 u40 40) u104 104),(R u65 Z67 65)⟩,⟨(R u84 Z902 84),Z4937,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1802,(R Z5419 u93 93),Z1802,Z1802⟩,⟨(R u54 Z2726 54),Z5794,(R u54 Z2726 54),(R u54 Z2726 54)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4300 u117 117),(R Z7192 u28 28),(R u71 Z329 71)⟩,⟨Z1077,Z5029,Z1077,Z1077⟩,⟨(R u57 Z2086 57),(R Z5510 u93 93),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3046 121),Z6056,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z523 76),Z4429,(R Z7590 u28 28),(R u76 Z523 76)⟩,⟨(R Z1282 u93 93),Z5247,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2310,Z5590,Z2310,Z2310⟩,⟨Z3424,Z6372,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z714 7),(R Z4607 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1606,(R Z5334 u93 93),Z1606,Z1606⟩,⟨(R Z2556 u117 117),(R Z5676 u117 117),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3708,Z6713,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4119 u127 127),(R (R Z6927 u40 40) u104 104),(R (R Z162 u12 12) u20 20)⟩,⟨(R Z942 u20 20),Z4961,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1848,Z5436,Z1848,Z1848⟩,⟨(R u120 Z2858 120),Z5821,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 Z368 71),Z4334,Z7275,(R u71 Z368 71)⟩,⟨(R Z1125 u118 118),(R (R Z5053 u117 117) u127 127),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5530 u93 93),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6148,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u108 (R u76 Z585 76) 108),Z4464,(R Z7646 u28 28),(R u108 (R u76 Z585 76) 108)⟩,⟨Z1387,(R Z5267 u127 127),Z1387,Z1387⟩,⟨(R u126 Z2384 126),Z5608,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3472,Z6444,Z3472,Z3472⟩⟩,⟨⟨Z773,Z4651,Z773,Z773⟩,⟨(R u65 Z1694 65),Z5355,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2611 u118 118),(R Z5716 u127 127),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3758,Z6756,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3859,Z6806,(R u65 Z20 65)⟩,⟨Z811,(R Z4692 u127 127),Z811,Z811⟩,⟨Z1749,Z5382,Z1749,Z1749⟩,⟨Z2664,(R Z5752 u127 127),Z2664,Z2664⟩⟩,⟨⟨Z268,Z4230,Z7051,Z268⟩,⟨(R u84 Z1009 84),Z4984,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R Z1923 u117 117),(R Z5469 u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2951 121),(R Z5858 u117 117),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4379 u93 93),(R (R Z7378 u40 40) u104 104),(R Z461 u12 12)⟩,⟨(R Z1203 u20 20),Z5213,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u108 Z2217 108),(R Z5554 u93 93),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3319,Z6236,Z3319,Z3319⟩⟩,⟨⟨Z647,(R Z4540 u117 117),(R Z7756 u28 28),Z647⟩,⟨(R u84 (R u76 Z1434 76) 84),Z5296,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨Z2438,(R Z5631 u127 127),Z2438,Z2438⟩,⟨Z3569,(R Z6548 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3939,(R (R (R Z6843 u28 28) u40 40) u104 104),(R u1 Z37 1)⟩,⟨Z873,(R Z4923 u93 93),Z873,Z873⟩,⟨Z1767,Z5401,Z1767,Z1767⟩,⟨(R u120 Z2703 120),Z5774,(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R u7 Z316 7),Z4272,Z7104,(R u7 Z316 7)⟩,⟨Z1032,(R Z5011 u127 127),Z1032,Z1032⟩,⟨(R u7 Z1993 7),(R Z5493 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6004,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z485,(R (R Z4405 u93 93) u117 117),(R (R Z7481 u40 40) u104 104),Z485⟩,⟨Z1235,(R (R Z5234 u93 93) u127 127),Z1235,Z1235⟩,⟨(R u108 Z2279 108),(R (R Z5573 u93 93) u117 117),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3375,(R Z6312 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z684,Z4584,(R (R Z7846 u40 40) u104 104),Z684⟩,⟨(R u31 Z1554 31),Z5319,(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨(R u108 Z2493 108),Z5656,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3620,Z6652,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4088,(R Z6891 u28 28),(R u65 Z71 65)⟩,⟨(R u84 Z906 84),Z4946,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1815,(R Z5423 u93 93),Z1815,Z1815⟩,⟨(R u62 (R u54 Z2777 54) 62),(R Z5801 u127 127),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4310 u127 127),(R Z7217 u28 28),(R u71 Z333 71)⟩,⟨Z1088,Z5034,Z1088,Z1088⟩,⟨(R u57 Z2100 57),(R Z5514 u93 93),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z3059 121),Z6080,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z538,Z4442,(R Z7595 u28 28),Z538⟩,⟨(R (R Z1312 u28 28) u58 58),Z5253,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5594 u117 117),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3430,(R (R Z6384 u40 40) u104 104),Z3430,Z3430⟩⟩,⟨⟨(R u31 (R u7 Z722 7) 31),(R Z4618 u127 127),(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨(R Z1653 u95 95),(R (R Z5339 u93 93) u127 127),(R Z1653 u95 95),(R Z1653 u95 95)⟩,⟨Z2570,(R Z5689 u117 117),Z2570,Z2570⟩,⟨Z3716,Z6719,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z4195,Z6939,(R u84 (R u76 Z181 76) 84)⟩,⟨(R u84 Z952 84),(R Z4966 u93 93),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1867 u104 104),Z5441,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u120 Z2913 120),(R Z5827 u127 127),(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u1 Z392 1),Z4347,Z7294,(R u1 Z392 1)⟩,⟨Z1129,Z5195,Z1129,Z1129⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z5534 u93 93),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3200 126),Z6168,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u108 (R u76 Z590 76) 108),Z4472,(R Z7651 u28 28),(R u108 (R u76 Z590 76) 108)⟩,⟨Z1391,Z5271,Z1391,Z1391⟩,⟨(R u126 Z2391 126),Z5612,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3495,Z6464,Z3495,Z3495⟩⟩,⟨⟨(R Z780 u12 12),(R Z4658 u117 117),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1701 65),Z5361,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2616,(R Z5724 u127 127),Z2616,Z2616⟩,⟨Z3763,Z6762,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3863,Z6815,(R u65 Z25 65)⟩,⟨(R u1 Z825 1),Z4704,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1754,(R Z5386 u117 117),Z1754,Z1754⟩,⟨Z2669,(R Z5757 u117 117),Z2669,Z2669⟩⟩,⟨⟨Z289,(R Z4238 u117 117),Z7060,Z289⟩,⟨(R u84 Z1013 84),Z4989,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R Z1946 u40 40) u46 46),(R Z5477 u117 117),(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R u121 Z2955 121),(R (R Z5865 u117 117) u127 127),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z469 76),(R Z4384 u93 93),(R Z7413 u28 28),(R u76 Z469 76)⟩,⟨(R u120 Z1212 120),(R Z5218 u117 117),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u108 Z2222 108),(R Z5559 u93 93),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3325,Z6252,Z3325,Z3325⟩⟩,⟨⟨Z652,(R Z4551 u127 127),(R (R (R Z7762 u28 28) u40 40) u104 104),Z652⟩,⟨(R u76 Z1439 76),Z5301,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2450 u127 127),Z5636,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3591,(R Z6562 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4059,(R (R Z6858 u40 40) u104 104),(R u1 Z41 1)⟩,⟨(R Z887 u20 20),Z4928,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1773,Z5406,Z1773,Z1773⟩,⟨(R u84 Z2708 84),Z5781,(R u84 Z2708 84),(R u84 Z2708 84)⟩⟩,⟨⟨(R u71 Z320 71),Z4279,(R Z7135 u28 28),(R u71 Z320 71)⟩,⟨Z1047,Z5019,Z1047,Z1047⟩,⟨(R u71 Z2016 71),(R Z5498 u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3020 57),Z6020,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z509,(R Z4416 u93 93),(R (R (R Z7526 u28 28) u40 40) u104 104),Z509⟩,⟨(R u57 Z1245 57),Z5238,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 (R u76 Z2283 76) 108),(R Z5579 u93 93),(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨Z3384,(R (R Z6332 u40 40) u104 104),Z3384,Z3384⟩⟩,⟨⟨Z700,Z4591,Z700,Z700⟩,⟨(R u31 Z1560 31),(R Z5326 u127 127),(R u31 Z1560 31),(R u31 Z1560 31)⟩,⟨(R u57 Z2518 57),(R Z5662 u127 127),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3647,Z6672,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4100,Z6901,(R u7 (R u1 Z99 1) 7)⟩,⟨Z910,(R Z4951 u127 127),Z910,Z910⟩,⟨Z1821,(R (R Z5427 u93 93) u117 117),Z1821,Z1821⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z5806 u127 127),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4316 u93 93),(R (R Z7243 u40 40) u104 104),(R u7 Z337 7)⟩,⟨Z1103,(R Z5041 u127 127),Z1103,Z1103⟩,⟨(R u121 Z2119 121),(R Z5519 u93 93),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z6100,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z575 76),Z4450,(R (R Z7618 u40 40) u104 104),(R u76 Z575 76)⟩,⟨Z1338,Z5258,Z1338,Z1338⟩,⟨Z2342,Z5599,Z2342,Z2342⟩,⟨Z3452,Z6408,Z3452,Z3452⟩⟩,⟨⟨(R u71 Z736 71),Z4630,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1657 u95 95),Z5343,(R Z1657 u95 95),(R Z1657 u95 95)⟩,⟨(R u54 Z2579 54),(R Z5698 u117 117),(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3722,(R (R Z6726 u40 40) u104 104),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z194,Z4206,(R (R Z6966 u40 40) u104 104),Z194⟩,⟨(R u84 Z997 84),(R Z4971 u93 93),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1885,(R Z5450 u117 117),Z1885,Z1885⟩,⟨(R u120 (R (R Z2927 u104 104) u118 118) 120),(R (R Z5834 u117 117) u127 127),(R u120 (R (R Z2927 u104 104) u118 118) 120),(R u120 (R (R Z2927 u104 104) u118 118) 120)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4356 u117 117),Z7300,(R u65 Z418 65)⟩,⟨(R u7 Z1141 7),Z5200,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 Z2177 108),(R (R Z5538 u93 93) u117 117),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u126 Z3206 126),Z6184,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z599,Z4486,(R (R (R Z7692 u28 28) u40 40) u104 104),Z599⟩,⟨(R u84 Z1422 84),Z5277,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2402,Z5617,Z2402,Z2402⟩,⟨Z3503,Z6484,Z3503,Z3503⟩⟩,⟨⟨Z788,Z4668,Z788,Z788⟩,⟨Z1715,Z5365,Z1715,Z1715⟩,⟨Z2632,Z5732,Z2632,Z2632⟩,⟨Z3789,Z6771,Z3789,Z3789⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3830,(R Z6783 u28 28),(R u1 Z12 1)⟩,⟨(R u76 Z796 76),Z4676,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1729,(R Z5372 u127 127),Z1729,Z1729⟩,⟨Z2651,(R Z5739 u117 117),Z2651,Z2651⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4216,(R (R (R Z6996 u28 28) u40 40) u104 104),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1002 84),(R Z4977 u93 93),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1898,Z5458,Z1898,Z1898⟩,⟨(R u57 Z2941 57),(R Z5842 u127 127),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z436,(R Z4368 u127 127),(R Z7333 u28 28),Z436⟩,⟨(R u71 Z1158 71),Z5206,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2204,(R Z5546 u93 93),Z2204,Z2204⟩,⟨(R u126 (R u120 Z3301 120) 126),Z6208,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z623,(R Z4500 u117 117),(R (R (R Z7743 u28 28) u40 40) u104 104),Z623⟩,⟨Z1427,Z5285,Z1427,Z1427⟩,⟨Z2407,Z5623,Z2407,Z2407⟩,⟨Z3545,Z6512,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3880,Z6823,(R u65 Z30 65)⟩,⟨(R u65 Z847 65),(R Z4716 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1759,Z5392,Z1759,Z1759⟩,⟨Z2695,(R Z5764 u117 117),Z2695,Z2695⟩⟩,⟨⟨Z294,(R Z4252 u127 127),(R Z7072 u28 28),Z294⟩,⟨(R u84 Z1018 84),Z4997,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R (R Z1973 u104 104) u118 118),Z5483,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u121 Z2960 121),Z5968,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4392 u93 93),(R Z7446 u28 28),(R u76 Z477 76)⟩,⟨(R u84 Z1220 84),(R Z5224 u93 93),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u108 (R u76 Z2272 76) 108),(R (R Z5565 u93 93) u127 127),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z3351,(R (R Z6276 u40 40) u104 104),Z3351,Z3351⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4559,(R (R Z7803 u40 40) u104 104),(R (R Z675 u30 30) u46 46)⟩,⟨(R u126 Z1539 126),(R (R Z5309 u117 117) u127 127),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),(R Z5642 u127 127),(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64)⟩,⟨Z3609,Z6620,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4068 u93 93),Z6868,(R u65 Z64 65)⟩,⟨Z897,(R Z4933 u117 117),Z897,Z897⟩,⟨Z1791,(R (R Z5414 u117 117) u127 127),Z1791,Z1791⟩,⟨(R u54 Z2722 54),Z5789,(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨(R u71 Z326 71),Z4292,(R (R Z7165 u40 40) u104 104),(R u71 Z326 71)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5025 u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u71 Z2023 71),(R (R Z5505 u117 117) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3032 57),Z6044,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z519,Z4424,Z7571,Z519⟩,⟨(R u121 Z1271 121),(R Z5243 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 (R u76 Z2288 76) 108),Z5587,(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨Z3413,Z6356,Z3413,Z3413⟩⟩,⟨⟨Z705,Z4602,Z705,Z705⟩,⟨(R u31 Z1572 31),(R Z5331 u93 93),(R u31 Z1572 31),(R u31 Z1572 31)⟩,⟨(R u121 Z2542 121),(R Z5671 u127 127),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3668,(R (R Z6688 u40 40) u104 104),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4115,Z6924,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z938 u20 20),Z4956,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1842 u44 44),Z5433,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R Z2848 u56 56),(R Z5816 u127 127),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z362 71),Z4324,(R Z7256 u28 28),(R u71 Z362 71)⟩,⟨Z1116,(R Z5047 u117 117),Z1116,Z1116⟩,⟨(R u121 Z2128 121),(R Z5526 u93 93),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u108 Z3114 108),Z6128,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u108 (R u76 Z581 76) 108),Z4461,(R Z7633 u28 28),(R u108 (R u76 Z581 76) 108)⟩,⟨(R u31 Z1358 31),Z5263,(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨(R u126 Z2377 126),(R Z5604 u117 117),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3469,(R (R Z6430 u40 40) u104 104),Z3469,Z3469⟩⟩,⟨⟨(R Z754 u95 95),(R Z4647 u127 127),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R u1 Z1675 1),(R Z5348 u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2607 u118 118),Z5711,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3741,Z6745,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3840,Z6795,(R u1 Z17 1)⟩,⟨(R u76 Z801 76),Z4688,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1743,(R Z5378 u117 117),Z1743,Z1743⟩,⟨Z2661,(R Z5746 u127 127),Z2661,Z2661⟩⟩,⟨⟨Z247,Z4226,(R (R Z7029 u40 40) u104 104),Z247⟩,⟨(R u84 Z1006 84),Z4981,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R Z1920 u117 117),Z5466,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5853 u117 117),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z457,(R Z4374 u93 93),(R Z7360 u28 28),Z457⟩,⟨(R u71 Z1171 71),Z5210,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2213 u44 44),(R Z5551 u93 93),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u126 Z3306 126),Z6224,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z632,Z4520,(R Z7751 u28 28),Z632⟩,⟨(R u84 Z1431 84),(R Z5291 u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2428,Z5627,Z2428,Z2428⟩,⟨Z3563,Z6528,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3885,(R (R Z6834 u40 40) u104 104),(R u65 Z34 65)⟩,⟨(R u65 Z856 65),(R Z4730 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1763,Z5397,Z1763,Z1763⟩,⟨(R u120 (R u84 Z2699 84) 120),(R Z5770 u117 117),(R u120 (R u84 Z2699 84) 120),(R u120 (R u84 Z2699 84) 120)⟩⟩,⟨⟨Z298,Z4263,(R (R Z7077 u40 40) u104 104),Z298⟩,⟨(R u84 Z1022 84),Z5006,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1977,Z5488,Z1977,Z1977⟩,⟨(R u121 Z2964 121),Z5984,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4402 u93 93),(R (R Z7469 u40 40) u104 104),(R u76 Z481 76)⟩,⟨(R u120 (R u84 Z1226 84) 120),(R Z5229 u93 93),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R u108 Z2276 108),(R Z5570 u93 93),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3357,Z6300,Z3357,Z3357⟩⟩,⟨⟨Z680,(R Z4576 u117 117),(R (R Z7824 u40 40) u104 104),Z680⟩,⟨(R u126 Z1545 126),Z5316,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u108 Z2481 108),(R Z5648 u117 117),(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3616,(R (R Z6636 u40 40) u104 104),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4083,(R (R Z6876 u40 40) u104 104),(R u65 Z68 65)⟩,⟨(R u84 Z903 84),(R Z4938 u93 93),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1808,(R Z5420 u93 93),Z1808,Z1808⟩,⟨(R u54 Z2729 54),(R Z5795 u127 127),(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨(R u71 Z330 71),Z4306,(R (R Z7197 u40 40) u104 104),(R u71 Z330 71)⟩,⟨Z1079,Z5030,Z1079,Z1079⟩,⟨(R u57 Z2089 57),(R Z5511 u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3047 121),Z6060,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u76 Z525 76),Z4430,(R Z7591 u28 28),(R u76 Z525 76)⟩,⟨Z1288,Z5248,Z1288,Z1288⟩,⟨(R (R Z2316 u46 46) u61 61),Z5591,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3425,Z6376,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z716 7),Z4614,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u31 Z1614 31),(R Z5335 u93 93),(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨Z2560,(R Z5679 u127 127),Z2560,Z2560⟩,⟨Z3710,Z6715,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4120 u127 127),Z6934,(R Z163 u12 12)⟩,⟨Z943,(R Z4962 u117 117),Z943,Z943⟩,⟨(R u108 Z1852 108),Z5437,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z5822 u127 127),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R Z386 u104 104),Z4340,(R (R Z7278 u40 40) u104 104),(R Z386 u104 104)⟩,⟨(R Z1126 u118 118),(R Z5056 u127 127),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R Z5531 u93 93) u127 127),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3195 126),(R (R Z6150 u40 40) u104 104),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R Z4466 u127 127),(R (R (R Z7647 u28 28) u40 40) u104 104),(R u108 (R u76 Z587 76) 108)⟩,⟨(R Z1388 u95 95),Z5268,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u126 Z2386 126),Z5609,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3488,Z6448,Z3488,Z3488⟩⟩,⟨⟨Z774,Z4652,Z774,Z774⟩,⟨(R u65 Z1695 65),Z5357,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2612 u118 118),Z5719,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3759,Z6758,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3860,Z6811,(R u65 Z21 65)⟩,⟨(R u1 Z814 1),(R Z4695 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1750,Z5383,Z1750,Z1750⟩,⟨Z2665,Z5753,Z2665,Z2665⟩⟩,⟨⟨Z269,Z4232,Z7055,Z269⟩,⟨(R u84 Z1010 84),Z4985,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1924,(R Z5472 u127 127),Z1924,Z1924⟩,⟨(R u121 Z2952 121),(R (R Z5859 u117 117) u127 127),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4380 u93 93),Z7385,(R Z462 u12 12)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5215,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u108 Z2219 108),(R (R Z5555 u93 93) u117 117),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3321,Z6240,Z3321,Z3321⟩⟩,⟨⟨(R Z649 u93 93),Z4547,(R Z7757 u28 28),(R Z649 u93 93)⟩,⟨(R u84 Z1435 84),(R Z5297 u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2440,Z5632,Z2440,Z2440⟩,⟨Z3570,(R (R (R Z6550 u28 28) u40 40) u104 104),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3947,(R Z6846 u28 28),(R u1 Z38 1)⟩,⟨Z882,Z4924,Z882,Z882⟩,⟨Z1768,(R Z5402 u127 127),Z1768,Z1768⟩,⟨(R u120 Z2704 120),(R Z5775 u117 117),(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R u7 Z317 7),Z4274,(R Z7108 u28 28),(R u7 Z317 7)⟩,⟨Z1041,Z5012,Z1041,Z1041⟩,⟨(R u7 Z1995 7),Z5494,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6008,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z486,(R (R Z4407 u93 93) u117 117),(R Z7502 u28 28),Z486⟩,⟨(R u57 Z1239 57),Z5235,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 Z2280 108),(R Z5575 u93 93),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3376,Z6324,Z3376,Z3376⟩⟩,⟨⟨Z686,(R Z4586 u127 127),Z686,Z686⟩,⟨(R u31 Z1555 31),Z5320,(R u31 Z1555 31),(R u31 Z1555 31)⟩,⟨(R Z2504 u104 104),Z5657,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3642,(R (R Z6654 u40 40) u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z87,Z4091,Z6894,Z87⟩,⟨Z907,Z4947,Z907,Z907⟩,⟨Z1816,(R Z5424 u93 93),Z1816,Z1816⟩,⟨(R u62 (R u54 Z2780 54) 62),Z5802,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨Z334,(R Z4311 u127 127),(R (R Z7222 u40 40) u104 104),Z334⟩,⟨(R u54 Z1089 54),(R Z5035 u127 127),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u121 Z2112 121),(R Z5515 u93 93),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3060 121),(R (R Z6082 u40 40) u104 104),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z545,Z4446,(R Z7596 u28 28),Z545⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5254 u117 117),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2332,Z5596,Z2332,Z2332⟩,⟨Z3443,Z6392,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z723 7),(R Z4620 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1654 u95 95),Z5340,(R Z1654 u95 95),(R Z1654 u95 95)⟩,⟨(R u54 Z2572 54),(R Z5694 u117 117),(R u54 Z2572 54),(R u54 Z2572 54)⟩,⟨Z3718,Z6720,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z4196,Z6940,(R u84 (R u76 Z184 76) 84)⟩,⟨Z958,(R Z4967 u93 93),Z958,Z958⟩,⟨Z1871,(R Z5442 u127 127),Z1871,Z1871⟩,⟨(R u120 Z2922 120),(R Z5828 u117 117),(R u120 Z2922 120),(R u120 Z2922 120)⟩⟩,⟨⟨(R u1 Z396 1),Z4348,Z7295,(R u1 Z396 1)⟩,⟨(R u7 Z1132 7),Z5196,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u108 Z2164 108),(R Z5535 u93 93),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u126 Z3202 126),Z6172,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u108 (R u76 Z591 76) 108),Z4474,Z7672,(R u108 (R u76 Z591 76) 108)⟩,⟨(R Z1392 u95 95),(R Z5273 u117 117),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u126 Z2393 126),(R Z5613 u117 117),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3498,Z6468,Z3498,Z3498⟩⟩,⟨⟨(R Z783 u12 12),(R Z4659 u117 117),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u65 Z1703 65),(R Z5362 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2619,Z5726,Z2619,Z2619⟩,⟨Z3764,Z6764,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3864,Z6817,(R u65 Z26 65)⟩,⟨(R u1 Z827 1),(R Z4706 u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1755,Z5388,Z1755,Z1755⟩,⟨Z2674,Z5759,Z2674,Z2674⟩⟩,⟨⟨Z290,(R Z4240 u117 117),Z7061,Z290⟩,⟨(R u84 Z1014 84),(R Z4990 u127 127),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1957,Z5479,Z1957,Z1957⟩,⟨(R u121 Z2956 121),(R Z5868 u127 127),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4386 u93 93),(R (R Z7418 u40 40) u104 104),(R u76 Z470 76)⟩,⟨(R u84 Z1213 84),Z5220,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2233,(R Z5560 u93 93),Z2233,Z2233⟩,⟨Z3326,(R Z6256 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z653,(R Z4552 u127 127),(R Z7766 u28 28),Z653⟩,⟨(R u84 (R u76 Z1440 76) 84),(R Z5302 u127 127),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R Z2451 u127 127),(R Z5637 u127 127),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3593,(R Z6564 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4060,Z6860,(R u1 Z42 1)⟩,⟨(R Z888 u20 20),Z4929,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1787,(R Z5407 u127 127),Z1787,Z1787⟩,⟨(R u120 Z2709 120),(R Z5782 u127 127),(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨(R u71 Z321 71),Z4283,(R (R Z7147 u40 40) u104 104),(R u71 Z321 71)⟩,⟨Z1049,(R Z5020 u127 127),Z1049,Z1049⟩,⟨(R u71 Z2018 71),(R Z5499 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3021 57),Z6024,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4418 u93 93) u127 127),(R Z7529 u28 28),(R Z514 u12 12)⟩,⟨(R u57 Z1248 57),Z5239,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 (R u76 Z2284 76) 108),(R (R Z5580 u93 93) u127 127),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z3385,Z6340,Z3385,Z3385⟩⟩,⟨⟨Z701,Z4592,Z701,Z701⟩,⟨(R u31 Z1563 31),(R Z5327 u93 93),(R u31 Z1563 31),(R u31 Z1563 31)⟩,⟨(R u57 Z2521 57),Z5666,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3651,(R (R Z6678 u40 40) u104 104),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4103,(R (R Z6912 u40 40) u104 104),(R u7 (R u1 Z100 1) 7)⟩,⟨Z915,(R Z4952 u93 93),Z915,Z915⟩,⟨Z1822,(R Z5429 u93 93),Z1822,Z1822⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z5807 u117 117),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u7 Z339 7),Z4318,(R Z7251 u28 28),(R u7 Z339 7)⟩,⟨Z1105,Z5042,Z1105,Z1105⟩,⟨(R u121 Z2121 121),(R (R Z5520 u93 93) u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6104,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u108 (R u76 Z576 76) 108),Z4451,Z7622,(R u108 (R u76 Z576 76) 108)⟩,⟨Z1339,Z5259,Z1339,Z1339⟩,⟨Z2344,Z5600,Z2344,Z2344⟩,⟨Z3454,(R Z6412 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u71 Z740 71),Z4631,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1658,Z5344,Z1658,Z1658⟩,⟨(R Z2584 u58 58),(R Z5701 u127 127),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3733,Z6728,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4208,(R Z6972 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z998 84),(R Z4972 u93 93),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1888,Z5452,Z1888,Z1888⟩,⟨(R u120 (R (R Z2928 u104 104) u118 118) 120),(R Z5837 u127 127),(R u120 (R (R Z2928 u104 104) u118 118) 120),(R u120 (R (R Z2928 u104 104) u118 118) 120)⟩⟩,⟨⟨(R u65 Z421 65),Z4362,Z7301,(R u65 Z421 65)⟩,⟨(R u31 (R u7 Z1143 7) 31),Z5201,(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨Z2180,(R Z5540 u93 93),Z2180,Z2180⟩,⟨(R u126 Z3209 126),Z6188,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z606,Z4489,(R (R Z7707 u40 40) u104 104),Z606⟩,⟨(R u76 Z1423 76),Z5279,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2403,Z5618,Z2403,Z2403⟩,⟨Z3505,Z6488,Z3505,Z3505⟩⟩,⟨⟨(R u76 Z790 76),(R Z4670 u127 127),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1723,Z5366,Z1723,Z1723⟩,⟨Z2634,(R Z5734 u117 117),Z2634,Z2634⟩,⟨Z3805,Z6772,Z3805,Z3805⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33235 ok33235)
