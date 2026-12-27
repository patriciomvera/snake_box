import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s34524 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359067) (lf 90117) (lf 90117)) (node (lf 106113677910173) (lf 819749695282135084) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115288670369) (lf 1103473177297993736) (lf 106115288670369) (lf 106115288670369)) (node (lf 127008828350631) (lf 7674737324360576057356) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1663115) (lf 116557292929035) (lf 1663115) (lf 1663115)) (node (lf 15637880997) (lf 123157382692940) (lf 15637880997) (lf 15637880997)) (node (lf 129207314768067) (lf 1103486373450989606) (lf 129207314768067) (lf 129207314768067)) (node (lf 9372026984762366017710) (lf 828750302701420570) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 3422773267) (lf 1035933474257109003) (lf 3422773267) (lf 3422773267)) (node (lf 16040452267) (lf 8634112154473037873206) (lf 16040452267) (lf 16040452267)) (node (lf 14698569923) (lf 5534689829625983565832) (lf 14698569923) (lf 14698569923)) (node (lf 25233924214) (lf 7674737338654227218470) (lf 25233924214) (lf 25233924214))) (node (node (lf 1269787) (lf 7822194192156302082076) (lf 1269787) (lf 1269787)) (node (lf 106115288719541) (lf 1144050653250650188) (lf 106115288719541) (lf 106115288719541)) (node (lf 105785658223678075989245982) (lf 1044942874816839688) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3326231) (lf 8191291221909447508030) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597575) (lf 3424613) (lf 1597575) (lf 1597575)) (node (lf 1335331) (lf 981879282807177260) (lf 1335331) (lf 1335331)) (node (lf 15235342531) (lf 1103490769752735756) (lf 15235342531) (lf 15235342531)) (node (lf 61030076801099) (lf 828753600833699860) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 385035) (lf 100067638165515) (lf 385035) (lf 385035)) (node (lf 11745468587) (lf 126455917625430) (lf 11745468587) (lf 11745468587)) (node (lf 1695823) (lf 1103496269726875696) (lf 1695823) (lf 1695823)) (node (lf 132507191877809) (lf 7305649331493499338784) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14295408787) (lf 139646433067019) (lf 14295408787) (lf 14295408787)) (node (lf 12953460909) (lf 8043735284817523802176) (lf 12953460909) (lf 12953460909)) (node (lf 9003002018649834291348) (lf 972859992011096072) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1720444884563640414) (lf 882806693846089776) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 15944730714125) (lf 1080962877085319196) (lf 15944730714125) (lf 15944730714125)) (node (lf 1581241) (lf 1008926169741606998) (lf 1581241) (lf 1581241)) (node (lf 193520556818512) (lf 1044957168468213768) (lf 193520556818512) (lf 193520556818512)) (node (lf 3227943) (lf 1071975471858434118) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630683653) (lf 3342703) (lf 4630683653) (lf 4630683653)) (node (lf 1351717) (lf 9371927868729675431980) (lf 1351717) (lf 1351717)) (node (lf 13222035588) (lf 1103473178237517846) (lf 13222035588) (lf 13222035588)) (node (lf 1071985919098699946) (lf 972886381095862292) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1695879) (lf 126455917625355) (lf 1695879) (lf 1695879)) (node (lf 3288702989) (lf 1053968768722354278) (lf 3288702989) (lf 3288702989)) (node (lf 14966972619) (lf 1103492972534120516) (lf 14966972619) (lf 14966972619)) (node (lf 2007251) (lf 8191237162221244547104) (lf 2007251) (lf 2007251))) (node (node (lf 47832447049751) (lf 126450683002891) (lf 47832447049751) (lf 47832447049751)) (node (lf 12148170915) (lf 9150593972437638709312) (lf 12148170915) (lf 12148170915)) (node (lf 1558297154224275530) (lf 8781388844198808289288) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3260675) (lf 936853188446388286) (lf 3260675) (lf 3260675))) (node (node (lf 990879889489084564) (lf 85767678951452) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1564735) (lf 1117024657037197398) (lf 1564735) (lf 1564735)) (node (lf 1013431976714698912) (lf 8191020978444014092300) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3309887))) (node (node (node (lf 1122439) (lf 3449251) (lf 1122439) (lf 1122439)) (node (lf 15503646887) (lf 1080963978207559734) (lf 15503646887) (lf 15503646887)) (node (lf 5436399685) (lf 1103503965234642976) (lf 5436399685) (lf 5436399685)) (node (lf 140203907735787) (lf 891813891356016662) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 9731940489) (lf 100064618528822) (lf 9731940489) (lf 9731940489)) (node (lf 3288719403) (lf 9371810780636921724982) (lf 3288719403) (lf 3288719403)) (node (lf 131956429430990) (lf 134705745363024) (lf 131956429430990) (lf 131956429430990)) (node (lf 8121147447) (lf 972891879727824932) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805747849) (lf 1117015861950873696) (lf 10805747849) (lf 10805747849)) (node (lf 65424633159703) (lf 131948912230476) (lf 65424633159703) (lf 65424633159703)) (node (lf 14832853205) (lf 882806691161735176) (lf 14832853205) (lf 14832853205)) (node (lf 3244301) (lf 936859785516154954) (lf 3244301) (lf 3244301))) (node (node (lf 10805829783) (lf 9150638988642703196188) (lf 10805829783) (lf 10805829783)) (node (lf 12819292335) (lf 9371981940512506298464) (lf 12819292335) (lf 12819292335)) (node (lf 23891558468) (lf 7305658327697637818380) (lf 23891558468) (lf 23891558468)) (lf 3342667)))) (node (node (node (node (lf 286731) (lf 3490139) (lf 286731) (lf 286731)) (node (lf 123708011454623) (lf 8633895976193365557292) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115221553312) (lf 1103489669972656136) (lf 106115221553312) (lf 106115221553312)) (node (lf 9076870068535266394310) (lf 7674755338759085572108) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 81000833945388945089052676) (lf 136348502523915) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 15637815433) (lf 136351522422860) (lf 15637815433) (lf 15637815433)) (node (lf 1053962173196812426) (lf 1103496269055787046) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 9372022478413690945710) (lf 7453250302382673575962) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14161191059) (lf 116557292929100) (lf 14161191059) (lf 14161191059)) (node (lf 1450033) (lf 9150666024534118629430) (lf 1450033) (lf 1450033)) (node (lf 186922681647124) (lf 828743704423596040) (lf 186922681647124) (lf 186922681647124)) (node (lf 136904835801273) (lf 1044949473899970598) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10671595675) (lf 8855211860285916020764) (lf 10671595675) (lf 10671595675)) (node (lf 12953526455) (lf 9150566961834990714964) (lf 12953526455) (lf 12953526455)) (node (lf 140202833862863) (lf 972886380290555912) (lf 140202833862863) (lf 140202833862863)) (node (lf 3277083) (lf 7674755369545411149892) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1335443) (lf 3408231) (lf 1335443) (lf 1335443)) (node (lf 2886000675) (lf 1116987273641558060) (lf 2886000675) (lf 2886000675)) (node (lf 1613893) (lf 1103512759985618956) (lf 1613893) (lf 1613893)) (node (lf 1630363545428901930) (lf 7674638249566820237332) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 647215) (lf 12080218123) (lf 647215) (lf 647215)) (node (lf 11745452195) (lf 139650057355350) (lf 11745452195) (lf 11745452195)) (node (lf 7449747535) (lf 1103512762401538096) (lf 7449747535) (lf 7449747535)) (node (lf 132506789224625) (lf 7305676353091263610912) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10537312389) (lf 1008922873824018516) (lf 10537312389) (lf 10537312389)) (node (lf 132504104607917) (lf 8855392024062220468288) (lf 132504104607917) (lf 132504104607917)) (node (lf 65427317907479) (lf 7674539163777948139528) (lf 65427317907479) (lf 65427317907479)) (node (lf 140204310388959) (lf 7305766433879904206896) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 2214830101) (lf 819740899189112860) (lf 2214830101) (lf 2214830101)) (node (lf 12819259563) (lf 1117012562409111638) (lf 12819259563) (lf 12819259563)) (node (lf 123710025212121) (lf 5903624713299868942348) (lf 123710025212121) (lf 123710025212121)) (node (lf 3162411) (lf 1044949476315889738) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221568645) (lf 3457393) (lf 13221568645) (lf 13221568645)) (node (lf 99517413499043) (lf 9150638997438796218412) (lf 99517413499043) (lf 99517413499043)) (node (lf 1630279) (lf 134704671146006) (lf 1630279) (lf 1630279)) (node (lf 131957302050988) (lf 8191291198819703324692) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 7600842271574581133446) (lf 128654940913675) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 130304007577771) (lf 1080992565509881962) (lf 130304007577771) (lf 130304007577771)) (node (lf 16040845519) (lf 134705745264708) (lf 16040845519) (lf 16040845519)) (node (lf 2023603) (lf 1044943975939096608) (lf 2023603) (lf 2023603))) (node (node (lf 84023517546408279781031942) (lf 139647037456470) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12282388627) (lf 9371999937318829768768) (lf 12282388627) (lf 12282388627)) (node (lf 12765570287405265141786) (lf 7674593206973476683784) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3350935) (lf 891820490707484740) (lf 3350935) (lf 3350935))) (node (node (lf 1302559) (lf 1116978477548535836) (lf 1302559) (lf 1302559)) (node (lf 11732417495893667069982) (lf 8634085152666482901082) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 843875) (lf 6272586616372495335436) (lf 843875) (lf 843875)) (lf 3211591))) (node (node (node (lf 1122313) (lf 3187075) (lf 1122313) (lf 1122313)) (node (lf 11208532105) (lf 954868686199095360) (lf 11208532105) (lf 11208532105)) (node (lf 180325276237892) (lf 1103478676735262756) (lf 180325276237892) (lf 180325276237892)) (node (lf 132507192058063) (lf 127555698081814) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10805715081) (lf 1035927978913873974) (lf 10805715081) (lf 10805715081)) (node (lf 3154468903) (lf 1144014369366573110) (lf 3154468903) (lf 3154468903)) (node (lf 1080987069898670224) (lf 134705745477726) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 7986798679) (lf 855785095410728998) (lf 7986798679) (lf 7986798679))) (node (node (lf 14563844233) (lf 1053968763756265483) (lf 14563844233) (lf 14563844233)) (node (lf 135802505339063) (lf 1035947767908483148) (lf 135802505339063) (lf 135802505339063)) (node (lf 14832803997) (lf 127555697967112) (lf 14832803997) (lf 14832803997)) (node (lf 3244303) (lf 127557308973136) (lf 3244303) (lf 3244303))) (node (node (lf 12819095707) (lf 864790096044884012) (lf 12819095707) (lf 12819095707)) (node (lf 17114325151) (lf 9150666047623862812768) (lf 17114325151) (lf 17114325151)) (node (lf 1892455) (lf 7453250294686092181516) (lf 1892455) (lf 1892455)) (lf 3457357)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375457) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 106113677893777) (lf 7822284272944942678060) (lf 106113677893777) (lf 106113677893777)) (node (lf 5033746499) (lf 134704671031304) (lf 5033746499) (lf 5033746499)) (node (lf 9076870068535266164902) (lf 1044949472155140108) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 6346382602072256233604) (lf 1035913683047514123) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1044931881714614408) (lf 1008922876843917396) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 42336231399437) (lf 1103512761730449446) (lf 42336231399437) (lf 42336231399437)) (node (lf 202317723713584) (lf 882806692369694746) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 12013756563) (lf 119856096297036) (lf 12013756563) (lf 12013756563)) (node (lf 11216124826914795126800) (lf 981890277923455040) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 117112149942421) (lf 7674512142180183867400) (lf 117112149942421) (lf 117112149942421)) (node (lf 9187586568371679461560) (lf 891813892698193962) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 14698127515) (lf 864790094971142172) (lf 14698127515) (lf 14698127515)) (node (lf 16711622839) (lf 8634112170965712289876) (lf 16711622839) (lf 16711622839)) (node (lf 1144037465621479630) (lf 972888579313844232) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3178785) (lf 999917877686157380) (lf 3178785) (lf 3178785)))) (node (node (node (lf 872488965) (lf 3391851) (lf 872488965) (lf 872488965)) (node (lf 11476967587) (lf 9150539918246993887276) (lf 11476967587) (lf 11476967587)) (node (lf 5704818755) (lf 134702523645972) (lf 5704818755) (lf 5704818755)) (node (lf 130307900137643) (lf 118759605043220) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1302673) (lf 12080300039) (lf 1302673) (lf 1302673)) (node (lf 1417261) (lf 1080983769416859738) (lf 1417261) (lf 1417261)) (node (lf 6375989319) (lf 134704134553680) (lf 6375989319) (lf 6375989319)) (node (lf 1085498367650955440) (lf 882806692772347936) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 14295408773) (lf 1053958868151468043) (lf 14295408773) (lf 14295408773)) (node (lf 16174686353) (lf 1053947873035206720) (lf 16174686353) (lf 16174686353)) (node (lf 136904298930389) (lf 7231844327605877866504) (lf 136904298930389) (lf 136904298930389)) (node (lf 140204243271902) (lf 7674737344151785357360) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 88521223397517) (lf 864776895462899740) (lf 88521223397517) (lf 88521223397517)) (node (lf 12752142506) (lf 1080987063388209238) (lf 12752142506) (lf 12752142506)) (node (lf 123710025179297) (lf 6493920523659648335884) (lf 123710025179297) (lf 123710025179297)) (node (lf 3211569) (lf 1071975472529522768) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11074183301) (lf 3391859) (lf 11074183301) (lf 11074183301)) (node (lf 99517413499013) (lf 864791196093382710) (lf 99517413499013) (lf 99517413499013)) (node (lf 6912925767) (lf 1103478676064174106) (lf 6912925767) (lf 6912925767)) (node (lf 62129856929839) (lf 127557845549076) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 3288473613) (lf 136351522422791) (lf 3288473613) (lf 3288473613)) (node (lf 130304007577765) (lf 1144046258828066928) (lf 130304007577765) (lf 130304007577765)) (node (lf 6510223437) (lf 134704671539270) (lf 6510223437) (lf 6510223437)) (node (lf 1108019663920054450) (lf 936849888569327652) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10805764245) (lf 1053962166686400523) (lf 10805764245) (lf 10805764245)) (node (lf 1098979476296319140) (lf 1035944469373550668) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 122610245066907) (lf 7305676339897124077576) (lf 122610245066907) (lf 122610245066907)) (node (lf 3383707) (lf 999906881764573252) (lf 3383707) (lf 3383707))) (node (node (lf 6375612447) (lf 1116978477548617756) (lf 6375612447) (lf 6375612447)) (node (lf 12953575607) (lf 9371981937213971415130) (lf 12953575607) (lf 12953575607)) (node (lf 7181492323) (lf 7453178237092054122508) (lf 7181492323) (lf 7181492323)) (lf 3342663))) (node (node (node (lf 1138699) (lf 3383707) (lf 1138699) (lf 1138699)) (node (lf 15637815463) (lf 1035933479491911744) (lf 15637815463) (lf 15637815463)) (node (lf 1663051) (lf 1103490771363348516) (lf 1663051) (lf 1663051)) (node (lf 140203773485287) (lf 1044942875756363798) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 14027071633) (lf 1053942377691824182) (lf 14027071633) (lf 14027071633)) (node (lf 7449468967) (lf 1053942375477067830) (lf 7449468967) (lf 7449468967)) (node (lf 6107603027) (lf 5682227753418909384712) (lf 6107603027) (lf 6107603027)) (node (lf 16712130791) (lf 936849888703545382) (lf 16712130791) (lf 16712130791))) (node (node (lf 14564139169) (lf 1144040757645852683) (lf 14564139169) (lf 14564139169)) (node (lf 100617327796375) (lf 1053965465221333068) (lf 100617327796375) (lf 100617327796375)) (node (lf 69825498701915) (lf 7674701293364533772296) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195157) (lf 130856380727406) (lf 3195157) (lf 3195157))) (node (node (lf 14966841503) (lf 981883686356729900) (lf 14966841503) (lf 14966841503)) (node (lf 1581121) (lf 9372026982006338224234) (lf 1581121) (lf 1581121)) (node (lf 131407277777123) (lf 891813890684928012) (lf 131407277777123) (lf 131407277777123)) (lf 3391829)))) (node (node (node (node (lf 1335429) (lf 3490145) (lf 1335429) (lf 1335429)) (node (lf 15100813457) (lf 9150449846254446313516) (lf 15100813457) (lf 15100813457)) (node (lf 14161584323) (lf 1103463281961631756) (lf 14161584323) (lf 14161584323)) (node (lf 16712016103) (lf 828747003763834900) (lf 16712016103) (lf 16712016103))) (node (node (lf 774704907278172292) (lf 94567060389932) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1400875) (lf 1117009267901005908) (lf 1400875) (lf 1400875)) (node (lf 12248998395249496195084) (lf 1103486374122078256) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 132507192107217) (lf 7674737332057157451802) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1243008891726479364) (lf 128649974611979) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 132503030849709) (lf 1080969471202000960) (lf 132503030849709) (lf 132503030849709)) (node (lf 9003002018649834406084) (lf 828744803935240200) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1941725) (lf 7674737340853250474026) (lf 1941725) (lf 1941725))) (node (node (lf 1286173) (lf 981883685282988060) (lf 1286173) (lf 1286173)) (node (lf 136902151184565) (lf 9371999948313946046548) (lf 136902151184565) (lf 136902151184565)) (node (lf 1144037465621381278) (lf 8781587002582412951560) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3326241) (lf 972891882009526342) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1409392645) (lf 3539307) (lf 1409392645) (lf 1409392645)) (node (lf 12013854883) (lf 8486484153190006341676) (lf 12013854883) (lf 12013854883)) (node (lf 5704884293) (lf 134704671129620) (lf 5704884293) (lf 5704884293)) (node (lf 1071986469458690250) (lf 972885281584218132) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1433739) (lf 123157383012448) (lf 1433739) (lf 1433739)) (node (lf 3020251173) (lf 1053965470187470944) (lf 3020251173) (lf 3020251173)) (node (lf 14027448519) (lf 134706147819630) (lf 14027448519) (lf 14027448519)) (node (lf 811091) (lf 127555698163744) (lf 811091) (lf 811091))) (node (node (lf 117110136348821) (lf 119852807929867) (lf 117110136348821) (lf 117110136348821)) (node (lf 3691405347) (lf 8634058116775067467840) (lf 3691405347) (lf 3691405347)) (node (lf 136354476007636) (lf 1044923083607244808) (lf 136354476007636) (lf 136354476007636)) (node (lf 1148553160883421374) (lf 972891880533131312) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 121506572230797) (lf 8633941003393546321948) (lf 121506572230797) (lf 121506572230797)) (node (lf 104465551409306) (lf 1144040757645852758) (lf 104465551409306) (lf 104465551409306)) (node (lf 123709890896033) (lf 7305577262904345001996) (lf 123709890896033) (lf 123709890896033)) (lf 3309875))) (node (node (node (lf 73735) (lf 3252619) (lf 73735) (lf 73735)) (node (lf 10847144907794593103878) (lf 981884786405228598) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1035941177349128326) (lf 134702523744288) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 110620845065368920025317422) (lf 828753600967917590) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5435957257) (lf 139650057355275) (lf 5435957257) (lf 5435957257)) (node (lf 1062946280693907596) (lf 864791189785149494) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6510223377) (lf 1103503968053215306) (lf 6510223377) (lf 6510223377)) (node (lf 2023543) (lf 7674737337554715590692) (lf 2023543) (lf 2023543))) (node (node (lf 12416458903) (lf 1035951066443415563) (lf 12416458903) (lf 12416458903)) (node (lf 1098979476296204436) (lf 1144030862041055308) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 999920078253867162) (lf 7231916385199915925512) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3260681) (lf 118760544862278) (lf 3260681) (lf 3260681))) (node (node (lf 4228112407) (lf 8486511165991677591580) (lf 4228112407) (lf 4228112407)) (node (lf 106115691372703) (lf 9372026973210245202010) (lf 106115691372703) (lf 106115691372703)) (node (lf 15504007331) (lf 7453205258689818394636) (lf 15504007331) (lf 15504007331)) (lf 3490121))) (node (node (node (lf 614411) (lf 3506559) (lf 614411) (lf 614411)) (node (lf 12416589989) (lf 1144019870549000256) (lf 12416589989) (lf 12416589989)) (node (lf 99740291179273090748661770) (lf 134705745002532) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 140203773485231) (lf 1044943975268007958) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1543675923) (lf 954868679756480523) (lf 1543675923) (lf 1543675923)) (node (lf 12819243183) (lf 8634058111277509328950) (lf 12819243183) (lf 12819243183)) (node (lf 6107586579) (lf 7453115184498247565320) (lf 6107586579) (lf 6107586579)) (node (lf 16577781943) (lf 1071957877524906022) (lf 16577781943) (lf 16577781943))) (node (node (lf 972878685320429716) (lf 1144046255204073483) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 9076653869361651925142) (lf 1080992560946430028) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 105784551419033653416149022) (lf 7453367386077380771848) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3211543) (lf 7674737351848366751806) (lf 3211543) (lf 3211543))) (node (node (lf 10625756950164884652048) (lf 1080962878159061036) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 4362477601) (lf 1103463281693196296) (lf 4362477601) (lf 4362477601)) (node (lf 131407277777063) (lf 7453340366678639755276) (lf 131407277777063) (lf 131407277777063)) (lf 3359063))))) (node (node (node (node (node (lf 155653) (lf 3391835) (lf 155653) (lf 155653)) (node (lf 123705863954589) (lf 7822239236948668891180) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115624272048) (lf 1103478674856214536) (lf 106115624272048) (lf 106115624272048)) (node (lf 135805726941383) (lf 972886380558991372) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1155085) (lf 9060401163) (lf 1155085) (lf 1155085)) (node (lf 15637717129) (lf 126455917625420) (lf 15637717129) (lf 15637717129)) (node (lf 981897982089117834) (lf 1103489671985922086) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8855513644349823500462) (lf 7305631313796454940698) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10134659219) (lf 1053947873035026443) (lf 10134659219) (lf 10134659219)) (node (lf 12819226791) (lf 8855491097756464660534) (lf 12819226791) (lf 12819226791)) (node (lf 14698569875) (lf 5903624711100845686792) (lf 14698569875) (lf 14698569875)) (node (lf 25233924214) (lf 972886382303821862) (lf 25233924214) (lf 25233924214))) (node (node (lf 10404098780955983101962) (lf 774704903586414620) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12416639157) (lf 981901273039814740) (lf 12416639157) (lf 12416639157)) (node (lf 123710025195727) (lf 8781532959386884407304) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162395) (lf 7674737355146901635140) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1204363) (lf 3457381) (lf 1204363) (lf 1204363)) (node (lf 2617548835) (lf 1008900880974053420) (lf 2617548835) (lf 2617548835)) (node (lf 14161633475) (lf 134704671064076) (lf 14161633475) (lf 14161633475)) (node (lf 61030076604459) (lf 7231871355800711905300) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 385031) (lf 105565196386311) (lf 385031) (lf 385031)) (node (lf 11611234467) (lf 128654940913750) (lf 11611234467) (lf 11611234467)) (node (lf 5436465227) (lf 134704671359024) (lf 5436465227) (lf 5436465227)) (node (lf 132507057856721) (lf 828753601639006240) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 99516339626131) (lf 116557292945492) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879686289) (lf 8265096213702441074752) (lf 11879686289) (lf 11879686289)) (node (lf 52232641470487) (lf 1044917586049024008) (lf 52232641470487) (lf 52232641470487)) (node (lf 1720444884563640382) (lf 891813893100847152) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1946378261) (lf 1116991674104348700) (lf 1946378261) (lf 1946378261)) (node (lf 16711688377) (lf 1035947767908483158) (lf 16711688377) (lf 16711688377)) (node (lf 193520556818464) (lf 1071984263790706696) (lf 193520556818464) (lf 193520556818464)) (node (lf 3260711) (lf 1044957172628963398) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630814725) (lf 3375473) (lf 4630814725) (lf 4630814725)) (node (lf 1315075282931302404) (lf 8855446056262632734764) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 116561454579844) (lf 1103478675795738646) (lf 116561454579844) (lf 116561454579844)) (node (lf 16175177963) (lf 8191246162823429537812) (lf 16175177963) (lf 16175177963))) (node (node (lf 1433759) (lf 126455917928550) (lf 1433759) (lf 1433759)) (node (lf 3020201997) (lf 1080990366486626406) (lf 3020201997) (lf 3020201997)) (node (lf 16040714443) (lf 1103496271069052996) (lf 16040714443) (lf 16040714443)) (node (lf 2007219) (lf 1044942876427452448) (lf 2007219) (lf 2007219))) (node (node (lf 10256632915856606773254) (lf 128649974693895) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12148170899) (lf 9371954901322555981888) (lf 12148170899) (lf 12148170899)) (node (lf 1558297154224275482) (lf 828753600028393480) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3293443) (lf 118760007991358) (lf 3293443) (lf 3293443))) (node (node (lf 990879889489084556) (lf 1008892084881031196) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 69823350956087) (lf 1144046255204073558) (lf 69823350956087) (lf 69823350956087)) (node (lf 1013431976446263456) (lf 1044916486805815308) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3350935))) (node (node (node (lf 1237127) (lf 3473785) (lf 1237127) (lf 1237127)) (node (lf 8486322024707295297670) (lf 1116992775226589238) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4765294601) (lf 134705744969760) (lf 4765294601) (lf 4765294601)) (node (lf 132507192090831) (lf 909828289865531414) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10805715085) (lf 100061329932299) (lf 10805715085) (lf 10805715085)) (node (lf 3288719399) (lf 954863182198439990) (lf 3288719399) (lf 3288719399)) (node (lf 123159329751184) (lf 134705074339934) (lf 123159329751184) (lf 123159329751184)) (node (lf 8523800679) (lf 1044949473765752868) (lf 8523800679) (lf 8523800679))) (node (node (lf 12416458901) (lf 1117015860944044043) (lf 12416458901) (lf 12416458901)) (node (lf 11437512784544503578646) (lf 136347495612492) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14832853149) (lf 891813890416492552) (lf 14832853149) (lf 14832853149)) (node (lf 3326221) (lf 127556906319946) (lf 3326221) (lf 3326221))) (node (node (lf 12819112095) (lf 9371999917527620468764) (lf 12819112095) (lf 12819112095)) (node (lf 12819292319) (lf 8855491120846208843872) (lf 12819292319) (lf 12819292319)) (node (lf 23891558436) (lf 7674593209172499939340) (lf 23891558436) (lf 23891558436)) (lf 3375437)))) (node (node (node (node (lf 548875) (lf 3244383) (lf 548875) (lf 548875)) (node (lf 10805813393) (lf 9150404810258172526636) (lf 10805813393) (lf 10805813393)) (node (lf 1597507) (lf 1103490769484300296) (lf 1597507) (lf 1597507)) (node (lf 9076870068535266394278) (lf 8191264172823892541452) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 81000834017446539126980612) (lf 98966515712011) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 15637880969) (lf 139650057355340) (lf 15637880969) (lf 15637880969)) (node (lf 8634058124478159274122) (lf 134704671277094) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1974385) (lf 7674611231267590848538) (lf 1974385) (lf 1974385))) (node (node (lf 10403111059) (lf 9060401228) (lf 10403111059) (lf 10403111059)) (node (lf 62126769446957) (lf 9372062982216054931510) (lf 62126769446957) (lf 62126769446957)) (node (lf 1531270608053633044) (lf 7010429355525432049672) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1121531563521933528) (lf 1044957170481479718) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 120407194837147) (lf 9150359765465805717532) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953526455) (lf 8634085149367948017748) (lf 12953526455) (lf 12953526455)) (node (lf 140202833862815) (lf 8191246156226359771144) (lf 140202833862815) (lf 140202833862815)) (node (lf 3293467) (lf 972891881875308612) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1597587) (lf 3424615) (lf 1597587) (lf 1597587)) (node (lf 3422871587) (lf 1144008871808434220) (lf 3422871587) (lf 3422871587)) (node (lf 5704818755) (lf 1103464382010146836) (lf 5704818755) (lf 5704818755)) (node (lf 1630361895557480490) (lf 882806691967041556) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 81605370723245044590002182) (lf 12080734284) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 15772016811) (lf 1008926175378800730) (lf 15772016811) (lf 15772016811)) (node (lf 5302214727) (lf 134703329247300) (lf 5302214727) (lf 5302214727)) (node (lf 1085498367919587536) (lf 828759099197227040) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12147990677) (lf 1035944471588290644) (lf 12147990677) (lf 12147990677)) (node (lf 132503030833297) (lf 9150539929242110165056) (lf 132503030833297) (lf 132503030833297)) (node (lf 65426780905495) (lf 972862191034384392) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310388927) (lf 7674728336952530599984) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1946329101) (lf 7822239228152575868956) (lf 1946329101) (lf 1946329101)) (node (lf 12819259547) (lf 1144034160575987798) (lf 12819259547) (lf 12819259547)) (node (lf 123710025212113) (lf 6051198665889813790732) (lf 123710025212113) (lf 123710025212113)) (node (lf 3195179) (lf 1044957172897398858) (lf 3195179) (lf 3195179)))) (node (node (node (lf 10000375941) (lf 3482023) (lf 10000375941) (lf 10000375941)) (node (lf 12148121765) (lf 9371999926323713490988) (lf 12148121765) (lf 12148121765)) (node (lf 5839052867) (lf 1103503964563554326) (lf 5839052867) (lf 5839052867)) (node (lf 1957999) (lf 1044949472692011028) (lf 1957999) (lf 1957999))) (node (node (lf 1187857) (lf 128654941184106) (lf 1187857) (lf 1187857)) (node (lf 95119232770189) (lf 1117021362528911466) (lf 95119232770189) (lf 95119232770189)) (node (lf 1712209) (lf 1103512763743715396) (lf 1712209) (lf 1712209)) (node (lf 1859795) (lf 1044949473497317408) (lf 1859795) (lf 1859795))) (node (node (lf 12282159251) (lf 139646433148939) (lf 12282159251) (lf 12282159251)) (node (lf 1466531) (lf 9372062987713613070400) (lf 1466531) (lf 1466531)) (node (lf 122610379350171) (lf 972868788104249352) (lf 122610379350171) (lf 122610379350171)) (node (lf 3482023) (lf 909834889216999492) (lf 3482023) (lf 3482023))) (node (node (lf 2214846491) (lf 1144000075715411996) (lf 2214846491) (lf 2214846491)) (node (lf 11732696719620923834398) (lf 8855446081551400173658) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 876643) (lf 828747003226963980) (lf 876643) (lf 876643)) (lf 3227975))) (node (node (node (lf 1188959098322862084) (lf 3219847) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 15637733541) (lf 105565196566592) (lf 15637733541) (lf 15637733541)) (node (lf 180324605132808) (lf 134702523777060) (lf 180324605132808) (lf 180324605132808)) (node (lf 132507192058031) (lf 7305793441184017317910) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 11879456905) (lf 1035927976698888203) (lf 11879456905) (lf 11879456905)) (node (lf 4228243499) (lf 954863182332723254) (lf 4228243499) (lf 4228243499)) (node (lf 131956429430928) (lf 1103512765488545886) (lf 131956429430928) (lf 131956429430928)) (node (lf 7986798647) (lf 882806693175001126) (lf 7986798647) (lf 7986798647))) (node (node (lf 14564139157) (lf 1080990361923141643) (lf 14564139157) (lf 14564139157)) (node (lf 101717107859607) (lf 1080983764853276748) (lf 101717107859607) (lf 101717107859607)) (node (lf 1008927827197329564) (lf 1071957875511640072) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3260687) (lf 1071971072872398928) (lf 3260687) (lf 3260687))) (node (node (lf 14966579355) (lf 98967589847084) (lf 14966579355) (lf 14966579355)) (node (lf 140200551833775) (lf 9372026976508780085344) (lf 140200551833775) (lf 140200551833775)) (node (lf 61029808136231) (lf 828759097855049740) (lf 61029808136231) (lf 61029808136231)) (lf 3490125)))) (node (node (node (node (lf 1106053) (lf 3408225) (lf 1106053) (lf 1106053)) (node (lf 123705863938193) (lf 8486367059599694495788) (lf 123705863938193) (lf 123705863938193)) (node (lf 97322144410151951708749891) (lf 1103503963624030216) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 9076870067985174806694) (lf 8781587004781436207116) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 702640716170477700) (lf 98967589584903) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1044936279761125512) (lf 1035944474608189524) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 44535388872717) (lf 1103503965905731626) (lf 44535388872717) (lf 44535388872717)) (node (lf 1657386792661942320) (lf 891813891624452122) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 14161240211) (lf 123154362794060) (lf 14161240211) (lf 14161240211)) (node (lf 11216124835161333678096) (lf 1008911876090331200) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 121510599237781) (lf 972858892499451912) (lf 121510599237781) (lf 121510599237781)) (node (lf 1121530463204868280) (lf 936849888971980842) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 14698143899) (lf 98966516105244) (lf 14698143899) (lf 14698143899)) (node (lf 16711622839) (lf 8855473099850629562452) (lf 16711622839) (lf 16711622839)) (node (lf 1008928926708908190) (lf 1044946173351772168) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3211553) (lf 127557845942340) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1409359877) (lf 3441003) (lf 1409359877) (lf 1409359877)) (node (lf 12013838499) (lf 9371900847131911159852) (lf 12013838499) (lf 12013838499)) (node (lf 5704884293) (lf 1103486372243030036) (lf 5704884293) (lf 5704884293)) (node (lf 131407411962059) (lf 7674701299961603538964) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1433745) (lf 12080300043) (lf 1433745) (lf 1433745)) (node (lf 26941055131685) (lf 1117012566435889242) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731143) (lf 16443441336) (lf 7449731143) (lf 7449731143)) (node (lf 1085497268139327664) (lf 891813892027105312) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 14295670933) (lf 1053958870366240852) (lf 14295670933) (lf 14295670933)) (node (lf 132504104607889) (lf 1116998268757917760) (lf 132504104607889) (lf 132504104607889)) (node (lf 15101272277) (lf 7305631303900850290696) (lf 15101272277) (lf 15101272277)) (node (lf 140204243271870) (lf 972886382974910512) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 121506840682651) (lf 7822284264148849655836) (lf 121506840682651) (lf 121506840682651)) (node (lf 12752142490) (lf 1117015860944044118) (lf 12752142490) (lf 12752142490)) (node (lf 123710025113761) (lf 828743704692031500) (lf 123710025113761) (lf 123710025113761)) (node (lf 3244337) (lf 8781650092559614853200) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13221666949) (lf 3424627) (lf 13221666949) (lf 13221666949)) (node (lf 810742502000967812) (lf 100067638345782) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 98531217821735768159698950) (lf 1103472079396962336) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 69826572574823) (lf 1044957169273520148) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 5435957261) (lf 136351522545784) (lf 5435957261) (lf 5435957261)) (node (lf 130304007577741) (lf 1144050656874578040) (lf 130304007577741) (lf 130304007577741)) (node (lf 7583965261) (lf 1103503967784779846) (lf 7583965261) (lf 7583965261)) (node (lf 2040053) (lf 118759605174308) (lf 2040053) (lf 2040053))) (node (node (lf 10134659209) (lf 1080983764853276683) (lf 10134659209) (lf 10134659209)) (node (lf 1098979476296319124) (lf 1053958868151468108) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 122610245001371) (lf 7674611221371986198536) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178761) (lf 127556503666756) (lf 3178761) (lf 3178761))) (node (node (lf 2080595991) (lf 1144000075715493916) (lf 2080595991) (lf 2080595991)) (node (lf 12953575599) (lf 9150639022727563657306) (lf 12953575599) (lf 12953575599)) (node (lf 7181459523) (lf 7674539165976971395084) (lf 7181459523) (lf 7181459523)) (lf 3408201))) (node (node (node (lf 106507) (lf 3408255) (lf 106507) (lf 106507)) (node (lf 12416508041) (lf 1053947878001426496) (lf 12416508041) (lf 12416508041)) (node (lf 58829979623499) (lf 1103496268921569316) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407411994831) (lf 7674737329858134196246) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 14027202705) (lf 1080963973643681803) (lf 14027202705) (lf 14027202705)) (node (lf 7449600047) (lf 1080963973643943990) (lf 7449600047) (lf 7449600047)) (node (lf 6107619411) (lf 828739306377019400) (lf 6107619411) (lf 6107619411)) (node (lf 16712130743) (lf 118759605190694) (lf 16712130743) (lf 16712130743))) (node (node (lf 14564139145) (lf 1080992560946429963) (lf 14564139145) (lf 14564139145)) (node (lf 135802505322663) (lf 1080987063388209228) (lf 135802505322663) (lf 135802505322663)) (node (lf 69825498701911) (lf 972881982243979272) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227925) (lf 1071978769453793374) (lf 3227925) (lf 3227925))) (node (node (lf 1318945) (lf 1008905284121002028) (lf 1318945) (lf 1318945)) (node (lf 4362592305) (lf 9372063010803357253738) (lf 4362592305) (lf 4362592305)) (node (lf 128108608643271) (lf 909828289194442764) (lf 128108608643271) (lf 128108608643271)) (lf 3424597)))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 1597573) (lf 1597573)) (node (lf 15101075617) (lf 9371810775139363586092) (lf 15101075617) (lf 15101075617)) (node (lf 15235326147) (lf 1103469879031496716) (lf 15235326147) (lf 15235326147)) (node (lf 16712081641) (lf 828750302298767380) (lf 16712081641) (lf 16712081641))) (node (node (lf 253969) (lf 94563771711499) (lf 253969) (lf 253969)) (node (lf 10994466657705893576714) (lf 1144030865665278036) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1495239061920104460) (lf 1103489672657010736) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 132507192107185) (lf 1044943975536443418) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10182981046450943836164) (lf 131948912148491) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12953460911) (lf 1116998268757835840) (lf 12953460911) (lf 12953460911)) (node (lf 9003002018649834406036) (lf 7231799291609604079624) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16376496348) (lf 8191291210914331230250) (lf 16376496348) (lf 16376496348))) (node (node (lf 18143888236565) (lf 1008905283047260188) (lf 18143888236565) (lf 18143888236565)) (node (lf 1515701) (lf 9150666041026793046100) (lf 1515701) (lf 1515701)) (node (lf 1144036915530023070) (lf 999917873659625480) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3195173) (lf 1044949476047454278) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483134469) (lf 3162479) (lf 2483134469) (lf 2483134469)) (node (lf 12013887651) (lf 8634058105779951190060) (lf 12013887651) (lf 12013887651)) (node (lf 5704818693) (lf 134705744871444) (lf 5704818693) (lf 5704818693)) (node (lf 1071986469458690218) (lf 8191237155624174780436) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1695883) (lf 123157382692875) (lf 1695883) (lf 1695883)) (node (lf 3020251149) (lf 1080987067951743072) (lf 3020251149) (lf 3020251149)) (node (lf 14966989007) (lf 1103489673596534846) (lf 14966989007) (lf 14966989007)) (node (lf 1666396739890462770) (lf 7305766425083811184672) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 7822230220957683957892) (lf 123154362794070) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1378131176212152338) (lf 8855419045659984740416) (lf 1378131176212152338) (lf 1378131176212152338)) (node (lf 1794139) (lf 7231862342004387381256) (lf 1794139) (lf 1794139)) (node (lf 3162371) (lf 127557845778480) (lf 3162371) (lf 3162371))) (node (node (lf 88521223348365) (lf 8855301932278463594524) (lf 88521223348365) (lf 88521223348365)) (node (lf 532525) (lf 1080992560946430038) (lf 532525) (lf 532525)) (node (lf 123709622460577) (lf 7453151215494289850380) (lf 123709622460577) (lf 123709622460577)) (lf 3522871))) (node (node (node (lf 188423) (lf 3375481) (lf 188423) (lf 188423)) (node (lf 10847144912193109417990) (lf 1008906384169500726) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 126457193447558) (lf 1103489671583268896) (lf 126457193447558) (lf 126457193447558)) (node (lf 110621361578709332567638062) (lf 7305658333195195957270) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 3288604689) (lf 100060658843659) (lf 3288604689) (lf 3288604689)) (node (lf 1062944631225090188) (lf 8043645207327418089526) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 101553901350691461298487312) (lf 134705745313866) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 8523817079) (lf 972886382169604132) (lf 8523817079) (lf 8523817079))) (node (node (lf 14563942551) (lf 1053965465221333003) (lf 14563942551) (lf 14563942551)) (node (lf 1499191) (lf 119852807929932) (lf 1499191) (lf 1499191)) (node (lf 999920078253801626) (lf 7305703361494888349704) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3293449) (lf 999907981276201030) (lf 3293449) (lf 3293449))) (node (node (lf 6375596055) (lf 8855446047466539712540) (lf 6375596055) (lf 6375596055)) (node (lf 140200686117047) (lf 9372063002007264231514) (lf 140200686117047) (lf 140200686117047)) (node (lf 15772442819) (lf 7231862344203410636812) (lf 15772442819) (lf 15772442819)) (lf 3162443))) (node (node (node (lf 1155211) (lf 100064618266635) (lf 1155211) (lf 1155211)) (node (lf 11879620745) (lf 116560312827980) (lf 11879620745) (lf 11879620745)) (node (lf 99740291233317385788735498) (lf 1103512761596231716) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 140203773452495) (lf 972891878788300822) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1812111379) (lf 981890277923356683) (lf 1812111379) (lf 1812111379)) (node (lf 16040468655) (lf 9150566945342316298294) (lf 16040468655) (lf 16040468655)) (node (lf 14698586323) (lf 7674476113383164837896) (lf 14698586323) (lf 14698586323)) (node (lf 1144050661371723958) (lf 7674728331454972461094) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 972878684649324680) (lf 810742501396021276) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 9076626847213796245654) (lf 1117021358502264908) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 105785658228184424664186910) (lf 7674728314962298044424) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 3227927) (lf 972886383914434622) (lf 3227927) (lf 3227927))) (node (node (lf 87046201075363972919820304) (lf 1116991675178090540) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 106115691389105) (lf 1103464381204840456) (lf 106115691389105) (lf 106115691389105)) (node (lf 135805324288199) (lf 7674701295563557027852) (lf 135805324288199) (lf 135805324288199)) (lf 3408215))))) (node (node (node (node (node (lf 286725) (lf 3440987) (lf 286725) (lf 286725)) (node (lf 12953329823) (lf 819749695953223724) (lf 12953329823) (lf 12953329823)) (node (lf 106115624272032) (lf 134702523547656) (lf 106115624272032) (lf 106115624272032)) (node (lf 131407143297191) (lf 8191246158425383026700) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 42334217805837) (lf 123154362793995) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416589961) (lf 128654940913740) (lf 12416589961) (lf 12416589961)) (node (lf 1053955576127045770) (lf 1103490771497566246) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 9372026984762365821102) (lf 7453205266386399789082) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10403094675) (lf 1080969471201902603) (lf 10403094675) (lf 10403094675)) (node (lf 16040452263) (lf 9150639002936354357302) (lf 16040452263) (lf 16040452263)) (node (lf 1744981) (lf 6124985639985762959368) (lf 1744981) (lf 1744981)) (node (lf 3080313) (lf 8191246172719034187814) (lf 3080313) (lf 3080313))) (node (node (lf 85232590831888008332066826) (lf 8486276978811053899804) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12416639157) (lf 1053958868151484500) (lf 12416639157) (lf 12416639157)) (node (lf 140202833862875) (lf 7453376393276635529224) (lf 140202833862875) (lf 140202833862875)) (node (lf 3195163) (lf 972886384317087812) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1335435) (lf 3506533) (lf 1335435) (lf 1335435)) (node (lf 2885984291) (lf 1053936877918847020) (lf 2885984291) (lf 2885984291)) (node (lf 15235375299) (lf 1103503963892465676) (lf 15235375299) (lf 15235375299)) (node (lf 1630363545429098570) (lf 7674593213570546450452) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 385055) (lf 105565196386315) (lf 385055) (lf 385055)) (node (lf 129204227498147) (lf 131953475846230) (lf 129204227498147) (lf 129204227498147)) (node (lf 5436465223) (lf 1103503966308384816) (lf 5436465223) (lf 5436465223)) (node (lf 132507057856689) (lf 7231871362397781671968) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 117108525670547) (lf 116554004594699) (lf 117108525670547) (lf 117108525670547)) (node (lf 16174686381) (lf 8486457142587358347328) (lf 16174686381) (lf 16174686381)) (node (lf 47834326425623) (lf 7231817306008113594376) (lf 47834326425623) (lf 47834326425623)) (node (lf 1720444884563509310) (lf 936849889374634032) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1946378253) (lf 1144013271868620828) (lf 1946378253) (lf 1946378253)) (node (lf 16711688377) (lf 1053962166686400598) (lf 16711688377) (lf 16711688377)) (node (lf 1585320401457250336) (lf 5534689831825006821388) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3309863) (lf 1071984267951456326) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9463472261) (lf 3408241) (lf 9463472261) (lf 9463472261)) (node (lf 11611185315) (lf 9150593961442522431532) (lf 11611185315) (lf 11611185315)) (node (lf 116561454579844) (lf 134702523662358) (lf 116561454579844) (lf 116561454579844)) (node (lf 15906726061) (lf 1044943975133790228) (lf 15906726061) (lf 15906726061))) (node (node (lf 1695903) (lf 128654940913671) (lf 1695903) (lf 1695903)) (node (lf 97318390292645) (lf 1117019163505655910) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966972615) (lf 134704671522884) (lf 14966972615) (lf 14966972615)) (node (lf 2023651) (lf 972886381901168672) (lf 2023651) (lf 2023651))) (node (node (lf 10256777031044682629126) (lf 128649974693899) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1499315) (lf 8634112159970596012096) (lf 1499315) (lf 1499315)) (node (lf 1558297154224209946) (lf 7231871349203642138632) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3318163) (lf 999903583229689918) (lf 3318163) (lf 3318163))) (node (node (lf 990878240020267148) (lf 1053928081825824796) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 69823216672815) (lf 1144050653250650198) (lf 69823216672815) (lf 69823216672815)) (node (lf 1013430876934635680) (lf 8781316788803793485836) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3547567))) (node (node (node (lf 1368199) (lf 3506553) (lf 1368199) (lf 1368199)) (node (lf 11879637157) (lf 1144014372990861366) (lf 11879637157) (lf 11879637157)) (node (lf 5436399625) (lf 1103512761327796256) (lf 5436399625) (lf 5436399625)) (node (lf 132507192090799) (lf 936849887629803542) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 11879456909) (lf 1008906381149601846) (lf 11879456909) (lf 11879456909)) (node (lf 4228259887) (lf 981884780365316150) (lf 4228259887) (lf 4228259887)) (node (lf 131955422773392) (lf 16443572440) (lf 131955422773392) (lf 131955422773392)) (node (lf 8523800663) (lf 828755801064947750) (lf 8523800663) (lf 8523800663))) (node (node (lf 14563942549) (lf 1117015862219309152) (lf 14563942549) (lf 14563942549)) (node (lf 105015777091751) (lf 139646433149004) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101305045) (lf 936849886690279432) (lf 15101305045) (lf 15101305045)) (node (lf 3162383) (lf 118761215950928) (lf 3162383) (lf 3162383))) (node (node (lf 14966595743) (lf 9150666010240467468316) (lf 14966595743) (lf 14966595743)) (node (lf 17114325175) (lf 9150639026026098540640) (lf 17114325175) (lf 17114325175)) (node (lf 195719646969892) (lf 828755799320117260) (lf 195719646969892) (lf 195719646969892)) (lf 3391821)))) (node (node (node (node (lf 286739) (lf 3318163) (lf 286739) (lf 286739)) (node (lf 12953329821) (lf 9371765739143089799212) (lf 12953329821) (lf 12953329821)) (node (lf 4765294659) (lf 1103492968507588616) (lf 4765294659) (lf 4765294659)) (node (lf 8781695141208057757862) (lf 8781559983183671934988) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 95118293082253) (lf 98966516621340) (lf 95118293082253) (lf 95118293082253)) (node (lf 828759099600830600) (lf 116560312844372) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 44535388921925) (lf 1103503965637296166) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856716849) (lf 8191120065332397817882) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12013723795) (lf 5771984907) (lf 12013723795) (lf 12013723795)) (node (lf 62125695672337) (lf 954868679756578880) (lf 62125695672337) (lf 62125695672337)) (node (lf 186922681532436) (lf 7231790284410349322248) (lf 186922681532436) (lf 186922681532436)) (node (lf 1121531563521933496) (lf 7305703380186586021930) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10537361555) (lf 9371720694350722990108) (lf 10537361555) (lf 10537361555)) (node (lf 136902151184567) (lf 9150593983432754987092) (lf 136902151184567) (lf 136902151184567)) (node (lf 140202699612367) (lf 1044943974328483848) (lf 140202699612367) (lf 140202699612367)) (node (lf 3326235) (lf 8191291225207982391364) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1597603) (lf 3457383) (lf 1597603) (lf 1597603)) (node (lf 6644097059) (lf 954857684774584364) (lf 6644097059) (lf 6644097059)) (node (lf 565315) (lf 1103473178103300116) (lf 565315) (lf 565315)) (node (lf 131407546245323) (lf 891813891221798932) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1187979) (lf 116560312827911) (lf 1187979) (lf 1187979)) (node (lf 15771984035) (lf 1035947773143072858) (lf 15771984035) (lf 15771984035)) (node (lf 6375989323) (lf 134703463465030) (lf 6375989323) (lf 6375989323)) (node (lf 1085498367919587504) (lf 7231916398394055458848) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 14295474325) (lf 1035944469373550603) (lf 14295474325) (lf 14295474325)) (node (lf 12953460881) (lf 9371900858127027437632) (lf 12953460881) (lf 12953460881)) (node (lf 12618104422856248672326) (lf 1044919785072312328) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 140204310257855) (lf 972885283463266352) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10477894764999764770828) (lf 819740899860201500) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12819194011) (lf 1035951066443415638) (lf 12819194011) (lf 12819194011)) (node (lf 123710025212065) (lf 6124985642184786214924) (lf 123710025212065) (lf 123710025212065)) (node (lf 3244331) (lf 999917878491463760) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11074117765) (lf 3506545) (lf 11074117765) (lf 11074117765)) (node (lf 11611185285) (lf 9150666019036560490540) (lf 11611185285) (lf 11611185285)) (node (lf 6912794691) (lf 134705744887830) (lf 6912794691) (lf 6912794691)) (node (lf 62129856929895) (lf 8781587009179482718228) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1140957193) (lf 131953475846155) (lf 1140957193) (lf 1140957193)) (node (lf 130303739125901) (lf 1144042960293183594) (lf 130303739125901) (lf 130303739125901)) (node (lf 6510223439) (lf 1103492972668338246) (lf 6510223439) (lf 6510223439)) (node (lf 1859763) (lf 127557845647392) (lf 1859763) (lf 1859763))) (node (node (lf 12282224791) (lf 1008926169741606923) (lf 12282224791) (lf 12282224791)) (node (lf 1466515) (lf 981901273039798348) (lf 1466515) (lf 1466515)) (node (lf 121510733373595) (lf 1044926382142177288) (lf 121510733373595) (lf 121510733373595)) (node (lf 3514795) (lf 936856486981271620) (lf 3514795) (lf 3514795))) (node (node (lf 2214846487) (lf 8634031075386093895708) (lf 2214846487) (lf 2214846487)) (node (lf 96114251527134608588390430) (lf 9150593986731289870426) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 811075) (lf 7231817308207136849932) (lf 811075) (lf 811075)) (lf 3260743))) (node (node (node (lf 1122437) (lf 3416479) (lf 1122437) (lf 1122437)) (node (lf 12416589991) (lf 981890283963367488) (lf 12416589991) (lf 12416589991)) (node (lf 180325276237832) (lf 1103486373316771876) (lf 180325276237832) (lf 180325276237832)) (node (lf 140203907735759) (lf 7674728322658879438870) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14026940553) (lf 1053942377423388726) (lf 14026940553) (lf 14026940553)) (node (lf 7449468971) (lf 8634031089679745056822) (lf 7449468971) (lf 7449468971)) (node (lf 1728595) (lf 134706148212846) (lf 1728595) (lf 1728595)) (node (lf 7986667575) (lf 891813892429758502) (lf 7986667575) (lf 7986667575))) (node (node (lf 12416458889) (lf 1117019159478976523) (lf 12416458889) (lf 12416458889)) (node (lf 105015642841255) (lf 1117012562409111628) (lf 105015642841255) (lf 105015642841255)) (node (lf 1826911) (lf 7231979435594699227144) (lf 1826911) (lf 1826911)) (node (lf 3293455) (lf 122060287705182) (lf 3293455) (lf 3293455))) (node (node (lf 12819095703) (lf 954862088592457772) (lf 12819095703) (lf 12819095703)) (node (lf 140200551833759) (lf 9372063005305799114848) (lf 140200551833759) (lf 140200551833759)) (node (lf 13208400242012121219142) (lf 7305703363693911605260) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3342673)))) (node (node (node (node (lf 1138821) (lf 3440993) (lf 1138821) (lf 1138821)) (node (lf 123708011454621) (lf 8633941012189639344172) (lf 123708011454621) (lf 123708011454621)) (node (lf 13356277955) (lf 134705744773128) (lf 13356277955) (lf 13356277955)) (node (lf 136905372803303) (lf 7231799298206673846292) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 774698310208405636) (lf 98967589584907) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1044936280432230536) (lf 1053958873117704276) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1495239061920104516) (lf 134705745051690) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 202317723467824) (lf 7674701303260138422298) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 7748434236364146507923) (lf 123151745384459) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879702701) (lf 1035933474257207360) (lf 11879702701) (lf 11879702701)) (node (lf 119311307415701) (lf 8191020976244990836744) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007277) (lf 118759605223466) (lf 2007277) (lf 2007277))) (node (node (lf 14698111123) (lf 954862087518715932) (lf 14698111123) (lf 14698111123)) (node (lf 12953526453) (lf 9371981933915436531796) (lf 12953526453) (lf 12953526453)) (node (lf 1144037465621479582) (lf 972891877848776712) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3244321) (lf 1044957172494745668) (lf 3244321) (lf 3244321)))) (node (node (node (lf 2483101701) (lf 3457387) (lf 2483101701) (lf 2483101701)) (node (lf 15235063971) (lf 1053936877918928940) (lf 15235063971) (lf 15235063971)) (node (lf 630853) (lf 1103489670777962516) (lf 630853) (lf 630853)) (node (lf 131407411765419) (lf 7305793440084505690132) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1695889) (lf 119858847760395) (lf 1695889) (lf 1695889)) (node (lf 3288703019) (lf 1144034164200161370) (lf 3288703019) (lf 3288703019)) (node (lf 7449862223) (lf 134705074077790) (lf 7449862223) (lf 7449862223)) (node (lf 974947) (lf 936849888300892192) (lf 974947) (lf 974947))) (node (node (lf 99516339626117) (lf 1144030862041055239) (lf 99516339626117) (lf 99516339626117)) (node (lf 8855301943827497320592) (lf 8265123235300205346880) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16711885013) (lf 7674566185375712411656) (lf 16711885013) (lf 16711885013)) (node (lf 140204243140798) (lf 8191246178216592326704) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 86322065875085) (lf 8265006121918684200988) (lf 86322065875085) (lf 86322065875085)) (node (lf 12752076954) (lf 1144037459110920278) (lf 12752076954) (lf 12752076954)) (node (lf 123709890961617) (lf 7010429357724455305228) (lf 123709890961617) (lf 123709890961617)) (node (lf 3260721) (lf 127558248759390) (lf 3260721) (lf 3260721)))) (node (node (node (lf 13221798021) (lf 3473779) (lf 13221798021) (lf 13221798021)) (node (lf 1368103) (lf 954863188640956470) (lf 1368103) (lf 1368103)) (node (lf 127007486173379) (lf 1103473178908606496) (lf 127007486173379) (lf 127007486173379)) (node (lf 69826438324327) (lf 7305631311597431685142) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 2214731785) (lf 136351522422795) (lf 2214731785) (lf 2214731785)) (node (lf 792728653582860428) (lf 864791189114060854) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 62128917192781) (lf 134705745281094) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007253) (lf 7674728330355460833316) (lf 2007253) (lf 2007253))) (node (node (lf 14563860629) (lf 1144034160575987723) (lf 14563860629) (lf 14563860629)) (node (lf 9002839869819446395028) (lf 1080980466318344268) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 120410684874907) (lf 972870987127537672) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211529) (lf 1071964475802632260) (lf 3211529) (lf 3211529))) (node (node (lf 4228112411) (lf 9150566931048665137180) (lf 4228112411) (lf 4228112411)) (node (lf 12953575583) (lf 9371999951612480929882) (lf 12953575583) (lf 12953575583)) (node (lf 15772475619) (lf 828750301761896460) (lf 15772475619) (lf 15772475619)) (lf 3424585))) (node (node (node (lf 221195) (lf 3441023) (lf 221195) (lf 221195)) (node (lf 15637880999) (lf 1080969475765698624) (lf 15637880999) (lf 15637880999)) (node (lf 58829174300739) (lf 134704671260708) (lf 58829174300739) (lf 58829174300739)) (node (lf 131407411994799) (lf 972886381230080022) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 7674638256168252833928) (lf 105562176585792) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11879702699) (lf 1116992771199778870) (lf 11879702699) (lf 11879702699)) (node (lf 5839151171) (lf 7231754255613330292744) (lf 5839151171) (lf 5839151171)) (node (lf 17114783975) (lf 999900283486847014) (lf 17114783975) (lf 17114783975))) (node (node (lf 828750302433935496) (lf 1117021358502264839) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 7010591510958326464662) (lf 1117015860944044108) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 69825498701903) (lf 1044939576281907208) (lf 69825498701903) (lf 69825498701903)) (node (lf 3277077) (lf 130857454469230) (lf 3277077) (lf 3277077))) (node (node (lf 53330676293661) (lf 1035926881885274156) (lf 53330676293661) (lf 53330676293661)) (node (lf 4362592289) (lf 9372063014101892137072) (lf 4362592289) (lf 4362592289)) (node (lf 135805726957799) (lf 118759604977676) (lf 135805726957799) (lf 135805726957799)) (lf 3473749)))) (node (node (node (node (lf 1204359) (lf 3375461) (lf 1204359) (lf 1204359)) (node (lf 123708011454609) (lf 954857684640301100) (lf 123708011454609) (lf 123708011454609)) (node (lf 13624729795) (lf 1103472078054785036) (lf 13624729795) (lf 13624729795)) (node (lf 136355549880550) (lf 7674566191972782178324) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 385041) (lf 981879285827190828) (lf 385041) (lf 385041)) (node (lf 90068884478223274941366282) (lf 119858847760470) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1495237412451287052) (lf 1103490772168654896) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 132507192074449) (lf 7674755346455666966554) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10537312403) (lf 136347495530503) (lf 10537312403) (lf 10537312403)) (node (lf 16174686383) (lf 1144019866924712000) (lf 16174686383) (lf 16174686383)) (node (lf 9002984002601856041108) (lf 7305586267904576503816) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2089087) (lf 1044949474168406058) (lf 2089087) (lf 2089087))) (node (node (lf 18143888236557) (lf 1035926880811532316) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711622837) (lf 9372026969911710318676) (lf 16711622837) (lf 16711622837)) (node (lf 1843297) (lf 127557845450760) (lf 1843297) (lf 1843297)) (node (lf 3162407) (lf 999917877820375110) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630618117) (lf 3285391) (lf 4630618117) (lf 4630618117)) (node (lf 15235113123) (lf 8855419034664868462636) (lf 15235113123) (lf 15235113123)) (node (lf 14228693186) (lf 1103469879702585366) (lf 14228693186) (lf 14228693186)) (node (lf 1071986469458493610) (lf 1044942875622146068) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1302663) (lf 123157383045216) (lf 1302663) (lf 1302663)) (node (lf 3288703013) (lf 1117015864970772576) (lf 3288703013) (lf 3288703013)) (node (lf 16040730831) (lf 134705745215550) (lf 16040730831) (lf 16040730831)) (node (lf 2023669) (lf 7305793446681575456800) (lf 2023669) (lf 2023669))) (node (node (lf 1237015) (lf 123151745466379) (lf 1237015) (lf 1237015)) (node (lf 12282405043) (lf 9150566950839874437184) (lf 12282405043) (lf 12282405043)) (node (lf 52232909905995) (lf 7674584199774221926408) (lf 52232909905995) (lf 52232909905995)) (node (lf 3195139) (lf 891817192172601406) (lf 3195139) (lf 3195139))) (node (node (lf 121506840682637) (lf 9150449837458353291292) (lf 121506840682637) (lf 121506840682637)) (node (lf 532509) (lf 1117021358502264918) (lf 532509) (lf 532509)) (node (lf 1013431976714764496) (lf 7674512144379207122956) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3162431))) (node (node (node (lf 319495) (lf 3408249) (lf 319495) (lf 319495)) (node (lf 88859811120685952352403462) (lf 1035927981933772854) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 126457663250566) (lf 1103490771094913056) (lf 126457663250566) (lf 126457663250566)) (node (lf 110621361578709332299202606) (lf 7305703369191469744150) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 5436088337) (lf 954863185621057590) (lf 5436088337) (lf 5436088337)) (node (lf 1062946280693858444) (lf 8633941017687197483062) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 132506252353743) (lf 1103512764146368586) (lf 132506252353743) (lf 132506252353743)) (node (lf 8121147495) (lf 8191246171619522560036) (lf 8121147495) (lf 8121147495))) (node (node (lf 14563860617) (lf 1080987064931844192) (lf 14563860617) (lf 14563860617)) (node (lf 30239992635415) (lf 123151745466444) (lf 30239992635415) (lf 30239992635415)) (node (lf 990912328639266970) (lf 7674638242969750470664) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3178765) (lf 127556637884486) (lf 3178765) (lf 3178765))) (node (node (lf 6375858207) (lf 9150593952646429409308) (lf 6375858207) (lf 6375858207)) (node (lf 140200686117039) (lf 8634112177562782056544) (lf 140200686117039) (lf 140200686117039)) (node (lf 15772442787) (lf 7674584201973245181964) (lf 15772442787) (lf 15772442787)) (lf 3195211))) (node (node (node (lf 1269899) (lf 105562176487435) (lf 1269899) (lf 1269899)) (node (lf 15637815461) (lf 12080300108) (lf 15637815461) (lf 15637815461)) (node (lf 120410416439491) (lf 1103478676869480486) (lf 120410416439491) (lf 120410416439491)) (node (lf 140203773452463) (lf 127557845565462) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3422724115) (lf 1008911876090232843) (lf 3422724115) (lf 3422724115)) (node (lf 11745452199) (lf 8634085132875273601078) (lf 11745452199) (lf 11745452199)) (node (lf 14295916739) (lf 972854494452875272) (lf 14295916739) (lf 14295916739)) (node (lf 2039929) (lf 972885282792177702) (lf 2039929) (lf 2039929))) (node (node (lf 972878685320429704) (lf 6715389547731715719196) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 9076653869361651826838) (lf 1144042956669141068) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 105785658228184424664121374) (lf 972885280778911752) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3277079) (lf 1044943977952362558) (lf 3277079) (lf 3277079))) (node (node (lf 10625756967207516225552) (lf 1144013272942362668) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 106115691389089) (lf 1103469878763061256) (lf 106115691389089) (lf 106115691389089)) (node (lf 128108608413863) (lf 972885281047347212) (lf 128108608413863) (lf 128108608413863)) (lf 3424599))))) (node (node (node (node (node (lf 155659) (lf 3473755) (lf 155659) (lf 155659)) (node (lf 15100813471) (lf 8043600165833586163756) (lf 15100813471) (lf 15100813471)) (node (lf 106115624206496) (lf 1103486371437723656) (lf 106115624206496) (lf 106115624206496)) (node (lf 135805189808295) (lf 1044943974596919308) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 80999653353768227677749252) (lf 126452897726475) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15637881009) (lf 131953475846220) (lf 15637881009) (lf 15637881009)) (node (lf 1053962173398212746) (lf 1103492970520854566) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 9372026984762097385646) (lf 828753601236353050) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 12013707411) (lf 1144019866924613643) (lf 12013707411) (lf 12013707411)) (node (lf 16040583343) (lf 9371999931821271629878) (lf 16040583343) (lf 16040583343)) (node (lf 186922681647172) (lf 6493920521460625080328) (lf 186922681647172) (lf 186922681647172)) (node (lf 136905775456473) (lf 972891879862042662) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10404368998033136959498) (lf 8633850931400998748188) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 136901614297269) (lf 1117009263874195540) (lf 136901614297269) (lf 136901614297269)) (node (lf 123710025195679) (lf 7674737322161552801800) (lf 123710025195679) (lf 123710025195679)) (node (lf 3244315) (lf 1044943978355015748) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597579) (lf 3359079) (lf 1597579) (lf 1597579)) (node (lf 6644080675) (lf 1080958476085723180) (lf 6644080675) (lf 6644080675)) (node (lf 8338874188302428700867) (lf 134705744805900) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1630363545429098538) (lf 7231916391796985692180) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 647199) (lf 12080218119) (lf 647199) (lf 647199)) (node (lf 15772000427) (lf 136351522422870) (lf 15772000427) (lf 15772000427)) (node (lf 6376005711) (lf 134705745100848) (lf 6376005711) (lf 6376005711)) (node (lf 132507057660081) (lf 7305658338692754096160) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 117110136283283) (lf 981901273039798283) (lf 117110136283283) (lf 117110136283283)) (node (lf 106114751766673) (lf 8634031095177303195712) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232641372183) (lf 7305604282303086018568) (lf 52232641372183) (lf 52232641372183)) (node (lf 1720444884026638398) (lf 118759605272624) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 18143888187405) (lf 7084369465202851627036) (lf 18143888187405) (lf 18143888187405)) (node (lf 2039993) (lf 1080983764853276758) (lf 2039993) (lf 2039993)) (node (lf 193520556703776) (lf 5682263784414951669772) (lf 193520556703776) (lf 193520556703776)) (node (lf 3326247) (lf 8191291228506517274698) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11074084997) (lf 3441009) (lf 11074084997) (lf 11074084997)) (node (lf 12148056227) (lf 9371954890327439704108) (lf 12148056227) (lf 12148056227)) (node (lf 14228693124) (lf 1103489670912180246) (lf 14228693124) (lf 14228693124)) (node (lf 16175177901) (lf 972891878654083092) (lf 16175177901) (lf 16175177901))) (node (node (lf 1695919) (lf 128654941151338) (lf 1695919) (lf 1695919)) (node (lf 97318390292621) (lf 1144040761269928038) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040714439) (lf 1103503967650562116) (lf 16040714439) (lf 16040714439)) (node (lf 2023635) (lf 8191246169420499304480) (lf 2023635) (lf 2023635))) (node (node (lf 10256777044239291965446) (lf 131948912230411) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12282388643) (lf 9150639008433912496192) (lf 12282388643) (lf 12282388643)) (node (lf 1558295504352788506) (lf 7305658325498614562824) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326211) (lf 127556101013566) (lf 3326211) (lf 3326211))) (node (node (lf 990879889489035404) (lf 1080949679992700956) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 69823216672799) (lf 8486511200076538052698) (lf 69823216672799) (lf 69823216672799)) (node (lf 1859683) (lf 7305586270103599759372) (lf 1859683) (lf 1859683)) (lf 3457347))) (node (node (node (lf 1630343) (lf 3539321) (lf 1630343) (lf 1630343)) (node (lf 12416508069) (lf 105565196484672) (lf 12416508069) (lf 12416508069)) (node (lf 5436383241) (lf 1103473179177041956) (lf 5436383241) (lf 5436383241)) (node (lf 140203907735783) (lf 118759605059606) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14026940557) (lf 1008906378532012043) (lf 14026940557) (lf 14026940557)) (node (lf 7449485359) (lf 1053942375476985910) (lf 7449485359) (lf 7449485359)) (node (lf 1080987069898670224) (lf 134706148081774) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 8523800631) (lf 828759099599880230) (lf 8523800631) (lf 8523800631))) (node (node (lf 12416360585) (lf 1144037459110920203) (lf 12416360585) (lf 12416360585)) (node (lf 105015777091735) (lf 1008926169741606988) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101304989) (lf 118759604944904) (lf 15101304989) (lf 15101304989)) (node (lf 3211535) (lf 999913478834339920) (lf 3211535) (lf 3211535))) (node (node (lf 10671579287) (lf 819754099771097132) (lf 10671579287) (lf 10671579287)) (node (lf 17114325167) (lf 9371999954911015813216) (lf 17114325167) (lf 17114325167)) (node (lf 23891312676) (lf 7305676342096147333132) (lf 23891312676) (lf 23891312676)) (lf 3440973)))) (node (node (node (node (lf 548899) (lf 3342687) (lf 548899) (lf 548899)) (node (lf 15100813469) (lf 864785691555921964) (lf 15100813469) (lf 15100813469)) (node (lf 5033730115) (lf 1103496267042521096) (lf 5033730115) (lf 5033730115)) (node (lf 9076843046387410583718) (lf 8191291194421656813580) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 95118293049477) (lf 85770967367708) (lf 95118293049477) (lf 95118293049477)) (node (lf 1044936280432230564) (lf 981901279079645268) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 44535388921869) (lf 134705745018918) (lf 44535388921869) (lf 44535388921869)) (node (lf 202317723713616) (lf 7453277323980437848090) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 14161207443) (lf 119852807847947) (lf 14161207443) (lf 14161207443)) (node (lf 11215908654132681342992) (lf 105558888251456) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 119311307530437) (lf 7305577260705321746440) (lf 119311307530437) (lf 119311307530437)) (node (lf 1121531563521802424) (lf 882806693443436586) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 120407060603027) (lf 819754098697355292) (lf 120407060603027) (lf 120407060603027)) (node (lf 1515703) (lf 9371954912317672259668) (lf 1515703) (lf 1515703)) (node (lf 140202699612319) (lf 8781541966586139164680) (lf 140202699612319) (lf 140202699612319)) (node (lf 3522845) (lf 1044949475913236548) (lf 3522845) (lf 3522845)))) (node (node (node (lf 7158066364012550996100) (lf 3359083) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11208532131) (lf 8634031084182186917932) (lf 11208532131) (lf 11208532131)) (node (lf 5167947843) (lf 1103478675661520916) (lf 5167947843) (lf 5167947843)) (node (lf 131407546245291) (lf 936849887495585812) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1187975) (lf 116560312827915) (lf 1187975) (lf 1187975)) (node (lf 8633859947400709554314) (lf 1053962171652587610) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7449731147) (lf 134703731900490) (lf 7449731147) (lf 7449731147)) (node (lf 1085498367919390896) (lf 7305703374689027883040) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 12147925125) (lf 1035944471856726100) (lf 12147925125) (lf 12147925125)) (node (lf 16174817457) (lf 981890277923536960) (lf 16174817457) (lf 16174817457)) (node (lf 12618104422856248672278) (lf 828750301493461000) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 140203773386943) (lf 8191237171017337569328) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 88521223397525) (lf 8633895967397272535068) (lf 88521223397525) (lf 88521223397525)) (node (lf 12013887643) (lf 1053965465221333078) (lf 12013887643) (lf 12013887643)) (node (lf 123710025179345) (lf 6272559594774731063308) (lf 123710025179345) (lf 123710025179345)) (node (lf 3178801) (lf 127557846040656) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221601413) (lf 3359091) (lf 13221601413) (lf 13221601413)) (node (lf 12148056197) (lf 9372062976718496792620) (lf 12148056197) (lf 12148056197)) (node (lf 5839118407) (lf 1103473178505953306) (lf 5839118407) (lf 5839118407)) (node (lf 69826572574827) (lf 999917874464931860) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 2214731789) (lf 131953476067440) (lf 2214731789) (lf 2214731789)) (node (lf 97318390243469) (lf 1117024661063794800) (lf 97318390243469) (lf 97318390243469)) (node (lf 7583965263) (lf 1103496271203270726) (lf 7583965263) (lf 7583965263)) (node (lf 1728691) (lf 828753601907441700) (lf 1728691) (lf 1728691))) (node (node (lf 819742003734659206) (lf 1035947767908483083) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 99517816152213) (lf 1008922871206674508) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610245066955) (lf 7231889363602151653384) (lf 122610245066955) (lf 122610245066955)) (node (lf 3547567) (lf 118760410644548) (lf 3547567) (lf 3547567))) (node (node (lf 4228128799) (lf 1053928081825906716) (lf 4228128799) (lf 4228128799)) (node (lf 11732696719070564040734) (lf 9371954915616207143002) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 811043) (lf 7305604284502109274124) (lf 811043) (lf 811043)) (lf 3293511))) (node (node (node (lf 1187977) (lf 3359103) (lf 1187977) (lf 1187977)) (node (lf 11879637129) (lf 1008911881727639616) (lf 11879637129) (lf 11879637129)) (node (lf 180325276221448) (lf 1103489671851704356) (lf 180325276221448) (lf 180325276221448)) (node (lf 140203907735727) (lf 972885281718435862) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 11879587985) (lf 1053942375476805643) (lf 11879587985) (lf 11879587985)) (node (lf 4228243495) (lf 981884780365398070) (lf 4228243495) (lf 4228243495)) (node (lf 5839167571) (lf 5460866824533992112136) (lf 5839167571) (lf 5839167571)) (node (lf 17114800375) (lf 909828290939273254) (lf 17114800375) (lf 17114800375))) (node (node (lf 14563942537) (lf 1144040758250029158) (lf 14563942537) (lf 14563942537)) (node (lf 105015642841239) (lf 1144034160575987788) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332690034775) (lf 7305766411889671651336) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326223) (lf 15571026104) (lf 3326223) (lf 3326223))) (node (node (lf 14966579351) (lf 98967589929004) (lf 14966579351) (lf 14966579351)) (node (lf 9371810785588483047582) (lf 8855491124144743727206) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 13208400242012121219110) (lf 7453277316283856453644) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3375445)))) (node (node (node (node (lf 1204357) (lf 3473761) (lf 1204357) (lf 1204357)) (node (lf 12953329809) (lf 8855301941074556616748) (lf 12953329809) (lf 12953329809)) (node (lf 13624713411) (lf 1103512759717183496) (lf 13624713411) (lf 13624713411)) (node (lf 16175145191) (lf 7674521155976508391444) (lf 16175145191) (lf 16175145191))) (node (node (lf 774704907479523466) (lf 98967590363180) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1044936280432214152) (lf 1080980470881976404) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 12248998395249496195084) (lf 134702523875376) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 132507192107241) (lf 1044942876024799258) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1220629) (lf 126450682920971) (lf 1220629) (lf 1220629)) (node (lf 106114751783085) (lf 1053947873035124800) (lf 106114751783085) (lf 106114751783085)) (node (lf 121510330671253) (lf 1044916486537379848) (lf 121510330671253) (lf 121510330671253)) (node (lf 2007261) (lf 127555698245674) (lf 2007261) (lf 2007261))) (node (node (lf 8043492070650799079562) (lf 98966516187164) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953526453) (lf 8855491114249139077204) (lf 12953526453) (lf 12953526453)) (node (lf 9371954918371161129118) (lf 1044949471886704648) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3277089) (lf 972888583474593862) (lf 3277089) (lf 3277089)))) (node (node (node (lf 4630585349) (lf 3506539) (lf 4630585349) (lf 4630585349)) (node (lf 11476983971) (lf 1116987273641639980) (lf 11476983971) (lf 11476983971)) (node (lf 696389) (lf 1103490770289606676) (lf 696389) (lf 696389)) (node (lf 129207851638955) (lf 7674728321559367811092) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1302667) (lf 119858848161882) (lf 1302667) (lf 1302667)) (node (lf 26941055131661) (lf 1035951071677956192) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027448523) (lf 16443572408) (lf 14027448523) (lf 14027448523)) (node (lf 974931) (lf 118759605141536) (lf 974931) (lf 974931))) (node (node (lf 117108525670533) (lf 1144030862041055243) (lf 117108525670533) (lf 117108525670533)) (node (lf 1466419) (lf 8486484164185122619456) (lf 1466419) (lf 1466419)) (node (lf 16711950553) (lf 972865489569316872) (lf 16711950553) (lf 16711950553)) (node (lf 140203706269886) (lf 1044943977012838448) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 121506572230805) (lf 8486367050803601473564) (lf 121506572230805) (lf 121506572230805)) (node (lf 11946770586) (lf 1080990361923141718) (lf 11946770586) (lf 11946770586)) (node (lf 123709890961569) (lf 7231790286609372577804) (lf 123709890961569) (lf 123709890961569)) (node (lf 3309873) (lf 130857454731374) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1105927) (lf 3506547) (lf 1105927) (lf 1105927)) (node (lf 10846928735012479320070) (lf 100067638427702) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 113263053914246) (lf 1103478676466827296) (lf 113263053914246) (lf 113263053914246)) (node (lf 110621361578709332567834670) (lf 1044923084546768918) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 3288473609) (lf 136351522578552) (lf 3288473609) (lf 3288473609)) (node (lf 1062946280693907620) (lf 7822284278442500816950) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 7584096337) (lf 1103512763877933126) (lf 7584096337) (lf 7584096337)) (node (lf 2007221) (lf 8191237164420267802660) (lf 2007221) (lf 2007221))) (node (node (lf 10805764233) (lf 1035951068658057312) (lf 10805764233) (lf 10805764233)) (node (lf 1098977826827436180) (lf 1117009263874179148) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 999920078253867210) (lf 828759097586614280) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3227913) (lf 936857586492899398) (lf 3227913) (lf 3227913))) (node (node (lf 6375596059) (lf 9371927859933582409756) (lf 6375596059) (lf 6375596059)) (node (lf 17114341567) (lf 9150666044325327929434) (lf 17114341567) (lf 17114341567)) (node (lf 15504007363) (lf 7305631306099873546252) (lf 15504007363) (lf 15504007363)) (lf 3457353))) (node (node (node (lf 352267) (lf 3473791) (lf 352267) (lf 352267)) (node (lf 15637733513) (lf 1116998272784728128) (lf 15637733513) (lf 15637733513)) (node (lf 99739700883462732043010058) (lf 1103503965503078436) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 140203773485263) (lf 8191246163922941165590) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1204243) (lf 105558217064459) (lf 1204243) (lf 1204243)) (node (lf 11879702695) (lf 1144014369366655030) (lf 11879702695) (lf 11879702695)) (node (lf 5839151123) (lf 7305541231908302716936) (lf 5839151123) (lf 5839151123)) (node (lf 17114783927) (lf 127555698212902) (lf 17114783927) (lf 17114783927))) (node (node (lf 972865490509791368) (lf 1117021358502264843) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 9076653869361651925158) (lf 1144037459110920268) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 69825364451415) (lf 7305793433487435923464) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162391) (lf 1044942878440718398) (lf 3162391) (lf 3162391))) (node (node (lf 10625612834976808796176) (lf 1053941280394788908) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 35738356162593) (lf 1103458883646619656) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407277777095) (lf 7305766414088694906892) (lf 131407277777095) (lf 131407277777095)) (lf 3490133)))) (node (node (node (node (lf 1335431) (lf 3391845) (lf 1335431) (lf 1335431)) (node (lf 8265006124671624773776) (lf 94563771973676) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 14161600707) (lf 1103473177566429196) (lf 14161600707) (lf 14161600707)) (node (lf 1925227) (lf 7674584206371291693076) (lf 1925227) (lf 1925227))) (node (node (lf 647185) (lf 1035922479140667403) (lf 647185) (lf 647185)) (node (lf 10994736874783047434250) (lf 123157382692950) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1495239061920055308) (lf 1103492971191943216) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 132507192074417) (lf 8191291202118238208026) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12147925139) (lf 136348770959436) (lf 12147925139) (lf 12147925139)) (node (lf 132504104607919) (lf 954868679890862144) (lf 132504104607919) (lf 132504104607919)) (node (lf 9003002017000365523092) (lf 7674521149379438624776) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 69826438225983) (lf 1044957170749915178) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 2214830107) (lf 1053941279321047068) (lf 2214830107) (lf 2214830107)) (node (lf 16711622837) (lf 9372062998708729348180) (lf 16711622837) (lf 16711622837)) (node (lf 53332689952801) (lf 1071975467697684488) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211559) (lf 127557845958726) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483200005) (lf 3309935) (lf 2483200005) (lf 2483200005)) (node (lf 8338730055520019054755) (lf 9150566939844758159404) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 116561454579844) (lf 1103472078725873686) (lf 116561454579844) (lf 116561454579844)) (node (lf 1062978719843958954) (lf 7674737328758622568468) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1433735) (lf 126455917895782) (lf 1433735) (lf 1433735)) (node (lf 26941055082509) (lf 1144037462735044704) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893198023) (lf 1103490773510832196) (lf 13893198023) (lf 13893198023)) (node (lf 2007267) (lf 7674728328156437577760) (lf 2007267) (lf 2007267))) (node (node (lf 47832446984211) (lf 126452897726550) (lf 47832446984211) (lf 47832446984211)) (node (lf 1482931) (lf 9371927879724791709760) (lf 1482931) (lf 1482931)) (node (lf 52232909840411) (lf 1044925282630533128) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227907) (lf 909831590682116158) (lf 3227907) (lf 3227907))) (node (node (lf 720662262378037388) (lf 9371810766343270563868) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 368669) (lf 1144042956669141078) (lf 368669) (lf 368669)) (node (lf 1013431976714764448) (lf 972858892767887372) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3244351))) (node (node (node (lf 581639) (lf 3424633) (lf 581639) (lf 581639)) (node (lf 12282355879) (lf 1053942380443287606) (lf 12282355879) (lf 12282355879)) (node (lf 1035941177349128326) (lf 134704671227936) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 132507192090855) (lf 882806692101259286) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 5436219409) (lf 954863182198259723) (lf 5436219409) (lf 5436219409)) (node (lf 1433647) (lf 9150449851752004452406) (lf 1433647) (lf 1433647)) (node (lf 132506252353681) (lf 134704671621200) (lf 132506252353681) (lf 132506252353681)) (node (lf 8121147479) (lf 1044943976207532068) (lf 8121147479) (lf 8121147479))) (node (node (lf 14564139159) (lf 1080987063388209163) (lf 14564139159) (lf 14564139159)) (node (lf 34638307581975) (lf 128649974693964) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101305051) (lf 972874285662470152) (lf 15101305051) (lf 15101305051)) (node (lf 3195149) (lf 1071965575314260038) (lf 3195149) (lf 3195149))) (node (node (lf 10805829787) (lf 9371954881531346681884) (lf 10805829787) (lf 10805829787)) (node (lf 140200686117023) (lf 8855473106447699329120) (lf 140200686117023) (lf 140200686117023)) (node (lf 1053968771877191842) (lf 828753600296828940) (lf 1053968771877191842) (lf 1053968771877191842)) (lf 3244363))) (node (node (node (lf 1400971) (lf 9060319243) (lf 1400971) (lf 1400971)) (node (lf 12416491657) (lf 119858847760460) (lf 12416491657) (lf 12416491657)) (node (lf 129206509461699) (lf 134702523793446) (lf 129206509461699) (lf 129206509461699)) (node (lf 9372026984762366017742) (lf 6272613645666841002010) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1812127763) (lf 1035933476472012864) (lf 1812127763) (lf 1812127763)) (node (lf 12819226795) (lf 9371954895824997842998) (lf 12819226795) (lf 12819226795)) (node (lf 14295916691) (lf 1044912088490803208) (lf 14295916691) (lf 14295916691)) (node (lf 25233924214) (lf 8191237165519779430438) (lf 25233924214) (lf 25233924214))) (node (node (lf 972878685320413320) (lf 774704902915325980) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 9076653868811560468630) (lf 1117024657037197388) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 105785658228184424395685918) (lf 8191237149027105013768) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3293463) (lf 972891881472655422) (lf 3293463) (lf 3293463))) (node (node (lf 10805829789) (lf 7084369473998944649260) (lf 10805829789) (lf 10805829789)) (node (lf 106115691323553) (lf 1103472077786349576) (lf 106115691323553) (lf 106115691323553)) (node (lf 131407143526599) (lf 1044942875085275148) (lf 131407143526599) (lf 131407143526599)) (lf 3490135))))))
set_option maxRecDepth 524288 in
private def p34524 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd5636b835486af1b5c1ab448581021212244c0810911098e0328262855f01fc157470b8da61c2a28dc6d50a35053e031814e812301ec048409780f6025a290c6d50a41147636a851c8a331b5428c451f8daa147a1a9c6d706a50d6636b835886a31b5c1a8470d8da61c32387c6d30e1d044e03e8112832f01f40cb445b80ce116a22ec06708b9407e378901e9fe71b5c7f94fef883a3fba7e1c0651f85442e3ca81f6a17342e4035510980ea03ec0cd8182a20f176c017509981ae4262882c6430d65440e071809380f6024a3d8c2e501b60fdc18747a98f520a7a3d5c7b10f5544062dd84e888bf019c22f50ff8ef61efa87ec5b103ca166287dc64505b143e63308736a1ef03c427247c1901a1f0287ac6c70e69398e777835f1cc51f863e187e0a0bb1d743c1c8690f051e9682e825c8e8700443a187a4a1e703e40a150f180fa07ac87550ef8056005c2214445805a11123b5c6170d59096602e825881571dac05550ed81e612e406450eb81e643a625d80c8a1cf422c04550e586360322871c31d01911dd641e8774a1c301dc84e47c98f0a1f2286fc38f06ed437603285fd08b9432620890c8a1b72f545e48573174941e683c80aaa0b70ba482d50d98f921f7643587dca1af01fc17a80c8890f0204243432b8656032283dc0ab20f60512245c0810915435603282f70191434e1af906aa1a30d7c84e50cf8062022a866c7570f591dbe3b780aa879f1c7c1e750cb80b20512864c62308f51d963b280aaa18f0cbc20350c5a0ba0962428c86d10a21aea860c0592181430e3ab87b2a18300d403550bf81aa0b8c83550bd80b24152841c3f7062541ae02c9083101a1e9412b800d000a41aa841c0590eb61dfc8415079a0f2096a85dc77b0f0d41c600880ab20e21cf23e8c7c30fa1422e84580aa8ecf1d9c05550b9a13e07da85bc7570ec142d6279856f0a850a6e03b829aa1671fb43e18762a12b1b6c2b887ba859f01ec07282cf212942c610681c08e931d243f64743901a1d0a857c40302c6101a3a6c74d0fed42b6439880390da200a42fc86110bd1db63b680aaa1571ffc40d88788fe321b43f84ffb8c2e1aca3d4c7a91ff60c3a854c215080d429e37285730e4921be438886f2099429625e80c8a113038484450a390d21ea2850c2290bd609723d0c8590f41427e3ca875790b21d5a84cc05d2131427602d80ab20f6052284dc7ab0f620c4284cc03300d51d7e435875ea0af415c18850979f962072831c6bb20c6207284ac04d0121421e03b805d0452421c14e879f212721ac3d55079a0f21e82848c2150811423e02e9086a11b072c0ce80ab0112422e3b288690eb9422603d804501211d2605587490edd1da63b480aa8f9721643e5508784520962842c4110a4e114a841c06b0006050a840c087061e1d7c3d8c86b0f6141fe040907d896e03223dbc7b701551dee42c877aa0f71dec83cc8590ed11ede3b58ff702851d163a287b6a0ef19544fa477790d21dda833c05b006a035482ac06b015641543a94789907a1e223ced0670f3941d60e98142a0e721a43ce478590d61e12838c86b0ecd41be3c881f8a0db036c0fb80ab20aa1e423bec77d107a1e8a835c14300d641a63bb906790d21d4a832c7930ee321ac3b8506390e2213a830c7450f49417e439883190da20c282ec7a501561d143b6505b8452095a82cc30f20af02ac3d7905590d21d92424c8770d221d2e3a588489f9b1b6c7e650538cce1cca3ddc4d720191d3e3a787baa0a31fdc381874d8e9a21923a8c75110dd413e36e86fea09b1b6c39250478dae411a3a8c75110b61c0a825c0f1043d412637484510a59411e19e8352a08b1bcc369838d0e1d410e369861b0e19407e369901ea0831b6c381503f8fe6142281ec6e70e4940ee09590398da60cfc1cf8352a06f168481ac7f110da204a819c20b205d40c60f9902f825a0702816c4f30a8540ae1cd90298daa0cfc0998352a04f1b4c1d1870e90a7214c35d47f390c21fca812c6ef0e65408e2c49014a0431fbc400c8711001407e30a870aa03b0874064501b842a171280cc52d0fde1fe643887f8a02f0ecc1da834b055d177e2ef86d0a02b0ccc18f80c88bbf00a401585dea0270bf415750118e421a3c807c86f10e2210a806c6ff20171684275c85f10c22052270c4e1016a13aa804c4ef0a0d08ce1198231076d401e1d983b7200b01fc11882ff055d400e1eb83b29fbb10747ee5001810212fc20e848a9fff1b5c1ca83509ffb1e747fdc8690f5d3fe626281ef0b251ef643487bc88af019c22b4ff7907a1df27fac5f30bf61b427f9c33f06a13fc605d80c1005d08d611982350da13fbe03384bf08ad3fb635586b305f63fae26480c89fd307942c947118de21c427f3c4a309b516962b885a48e271b4c3894fe58da61bbc3874fe38b663f8625d84e89fbf0bec3434fdd810212fc2414fd98102105c7ec459589721166033841508b116462ca80c50b213f6e25c84e89fb312dc2414fd78972115a7eac4730c513f4e38085e31fa3217440fc86d103d3f3e23985469f9b1c04391885b1f9721c44374fc98d8e1b041c985370e1d044e0898196942f1b8438149bb877a0efc50b498993760eec4c44fc789fa13fc0174fc586161a527e1c23705fa098a7e0c56f1f7f13cc2a04fbd89a23ee27ddc4d309ae2dd27dcc45108d1) (ReplayFast.packedGroup 6 0x217c39a91e38db21bbc381896ca3c31cc436c86ef12da1c0c42e8831236947664b591d90db21bbc4b6870110ba1f948ee8916a3bf04cc46051dd80f201cc8edc4d30935476673189590b0a13ec2ab86d50e6a1cc418384c30d0618b438d51d780ea01e42a384f31281475603a80790abe15944a791971259474e35f8638a3a30a9c31d4e639cc620dc3f591c780f201cc8e389169cc7398c8e7d1b512d146b60b581c09cc7398c8d691caa39b0a9c1d851cb8e36472636b88c09cc701d403c80731cc622442b48563125a253c48b9197100e1fa48e3c4d10935398e73183bd1201398e73183d70e6619844b591c7238622428e3c07500f215a42b1892d129e245c8cb91bd238b1fa440351c3877e227c46082a723830cfc1d851bf86521aba8d6ce6300f201cc8d6896b2336190c3238837122e1fac24e8439125a227c1dd83bf12022244460833f07ae04e439983b106ae0c048ddc231055d46b673191ad237546f603c8073235546ee8da91b712d146e61ca8ff2a36f191444f83bb1202230419f83d70e6618bc1d851b580f201dc8cc51ad80f201cc41b87eb235946ce37f91b190be20ca8d7c3210805398e73186ef12da1b6403c80730e0621743f28831233625ac8d6c9172357135424d51a98e5a0eca731c9410dde25b437b88eb0d7a01e47318901142e21744018fc1129e1c6c2b183bd1121398e4a086ef12da1bdc36c86bd0d9201d41eb8e63129e469e85a91a5a3422012731c8eb00f2400c1d8871b0a9a064c0ca8fc3029e398c1cb88c0a34707cc20251a190be1c0a8cfc3d70e65467625d84df0191466e03c80770c8625a48ccc5cb0c55465e2788546a32b01743e787cb20c2464e3b4800904b1464603c84af0ec9463e03d80e3019146360278092a317079407890e8a313069c04347c18baa18e21e4c2e507ee1db43e083c8a30f159c0e351859e663cb62318f2ca3070114049518185f61a848bfc4bd0d0545f603e85890b0a032400e819682271544089517b87ee073c85c517983b20d7c0a1508d81ae0ba4114908ca1370acc112909aa2ef16d438d51758d4213a2883c5dd220d45ce29d85928bff17fc30186d0a2e317a422e516f8096024a8b6c6d50e3545ae2b4871aa2d30be419a51678842107c3685165837a024a79fc35f01f2416c3be81429cc7398c79f5163837a1c6a8b0c2d30129457e33687308f3b088c860879d04ad457619e8350a2b7129c3b25159882a3f5a8abc06303da03228aac64322a7198431e51518d4e1c6a8a7c0cd006201aa8a6c0c709c5452e07f8182a2930fbc1a283b6a28f191c16d514587aa03228a1c2f903e243aa8a0c1f11fd544fe34386850baa18fa89ec663019144ee081814ea27300ac22b513783f202243af8792a26b106c22151278062067485c47b98992449a209c4130f713fae1838feaa267131422e51318ee61d82897c5d50c1d44b6321863ea13f427c0fc512b882a44a62628456a24f1cbc889512589260222891c1451fee1d0288fd11d223d448625c84e2a23f038c272511d8d461c6a14fc2e1053e426288dc41508ad44660168440853f0a7c3a951178da61c6a88ac527029141be3b2906ea2270c1c34351118856046a85dc14521760612887c7750e810a7e114829ea11b0adc018908ca21b08d41295103898e116214fd0a3053d43ce25c845ea1370b8484d829ca1db1cbc18383eea1cf1ffc35d50cf9002150283cd0790eb9432e00290c98eae01aa862c415088142fe0738094a1431054221508d853a433403547a980ee0acc11287a8a0d341a4035441b8836106436850878a021572842c8190b41420e2b481c29377034401d82bf1375420607884e2a0f31e0c0c141bb809606ec881437d8f3e424c14f437586ea1b241be5067856202523d4c2e10f5126ee0399080931301cc873487180ba4312436c05d20f121ae067908c90d30734833486185ca420a42cc0792191215e02f90a090ab12b48424853839a43ca427c06721d9212e0e690ca9083073485f483f80e6433a41ec2e9210d01ae02c806a830701d40c1425780ba095a045c07301150a7603b829c830b01d40c2418780ea061a043c073010d11e603c847888a7017c229425d80ba097212dc05d04b5052602d8148828b016c0a2414780b6051a0a1c05b028511de03c8476811301cc044483b89aa125214fc077053d11ee03c847a906b26ec4c4482b90c2214a410c86110551ff643087fc8fab21843ea481b90c220823f2c86d0fc91cfe42c873e8ee721643b9476590d21d9239dc8690e751f6e434883a8f8b21a43ed478f8f8a1e3a40cc81b1031202640d88088fff206c3ff47f790361fda3f5c81b0fd51f6640d87d88827212c209482f909620d2416c84b10591fa642587e88faf212c3eb48239096208a3a3c8710e8d209e438882e901f21c441347c38f862102406c7c3101d1fb63e187ec8677203419d47c7901a20fa3cbc83d0f2d1cf6435873c8f3721ac3cd46bb90ae1aea3dcc8550d751d1e42786ba88271f1c209433b8f720cea008c74700211d063a080108e7f1cfc008473d8e7a004239dc73b002142e606a80592171416e02e905aa0eb03fc02d9074a06715a481951098396442286ec4b921b9404e03f90128e231b4c3884fd780ce3f5a7edc0ed1fb53f8e0788fe289070204241409980f6026204ac07b0129)) (q (ReplayFast.packedGroup 6 0x23ae1d18712918304ac1a9489f84960d42448c12b10730e6c1a9478f872e0d4a24bc5650e3506b62b28518824701cc03a8e6312e240fc4b681231122125c41c882f0f1e21dc1de83bf1202227c4608399067e3fcc1a98117035a07cc202840907820f44168832911d624b44b586e712d225063278722892f125c8e7892d8246224481f896d110e01c41de83bf1202227c460839923860cfc153835306a20f541db80510492041401781970bb6120431f4497824622448da89690c8a0efc44f4123892e048c4a7903f12da24b429b8958925b398c4b8903f12da01d403c857123e2201440187f30ffa204c2d08535125a250427890090dca11842964123a07e25b4369856302461c6a48bc2ff07dd048e8ec896b1cc625c403c8077024619144b489170c5220dc3f591dca3df160c242508789f61462091d1ef0ac640fc4b6888700e2227c1dd890111820e64091813503220cfc7f983b70462401c3189087005d47668f7856323b147be2b1903f12da1b4c8f7896b0e36191c8ff51ef8ac640fc4b686d30e3647f48f7922312b147be8fe903f12da01e403991ef0a62466a8fece6312e201e403b87e3104e18a490e51d9a07e25b4369807900e6483438d51d58c861c6a8e5c41d08bd125e731897100ea01e4039849712b2472c8ea892d0ac2245c8ec894ea397125c8e5889f23fa40fc4b686d30e36191c48b84e112d610d42698f8aa397484c8e54497a07e25b44438071245a125c44f83bf0776224448088c1042a0e64917c5c50b7e10248a18404892f48b481f896d0da601e4039871b0c8e191448b896b12d210d424b522d8aca4754496522b8bc2481640d8832892f134c24b51fda396245c8fe8517085240fc4b686d300f201cc24e87e3104e46d44b4920523f2227a914c053088148161df8891027223028fec917085201e40399205125910f621e801b088d125e24b91fd2369489e0278417087d472e8e5892d00f201cc48b8433240b481424e521d92d219148ffd21d113d4756913895923aa201448b87f3086647fa913c07900e6245c2688433092e48163f387f323ff40244a051cb9cc625c403a807900e6466c4a791cb0aca245c4ac91d989a247c440387e90935472e8cd894f1cc625c428d91d91282202440186e50aee21e44098725239625642d084d1122d472e363903f12da1c3c81f896d1cc625c47e483a5240a23aa8e3c5710b45466e2b084fb0a3540fe81f885d23fd40fe418903f2336200c8e3895923aa472a912c33f076d471e3f291c6a07f200c3f2903f23aa471c4ac5223a37a245a8edc7f1103e178435c8506a07f25ac3f2903f00f201cc48b91db10061f9403c807323b2147c21484d3093115262bb8548a44313ec28f521f867e0d5a90ec3bb077e24044608891067e06441a981c107fa0eca90dc191038948663f28812a42f0cbc3565215a3fa18a2908c5730b45482e3f98506a36720bc315503fa422253c81f8959022e46cc46086d70e3615948ea8917125a201427887f30872142a8d9d20b236625aa909c3bf112204ac460520ba422253c03a80792336191c41b889f10120efc8cb920aa42301e40399211236625ac906d19b0c8e20dc48b889f0fd64832908d03f12b2157c8e5520f867e482615383b6a367398c4b886db00f201dc90487eb241e25a48d98628a41f01e40398645122e227c906c49d077e10e4905c891118204e449652099cc625c436d91fa8c53193c31452078d861c6a902c3c31201480e10a8404a07f40fc03c807323fe21743f2849b122d48062b191dea3ff398c8208970a3fb209c3f151f78fe215cc8fac8130b41477e0c88558a07f40fc8ef892ca3e315c42a251d980ea01e427684fb23b140fe08b903f10261fc48fb850ca07f045c81f894f1cc625c436d807900ee47c42cf91f5112247f428486b90dfe217442d88311f961c941e0862b238625a28fece6312e21b6c82851fb90ca1c0a81fc07500f2465c278903f100947e6322871aa3ef10e448b51f58ac6167c0f98e6312e21b6c0c881c300961c0c08b8e6312e21b6c443807100f201dc42e885b0fe220c47e585090e4a13b435c83c10aba0ecc083834b005e12043158968a3e347c42d151f3865e10228f8ce6312e215cc4a051e390ba1c0a8dbc4fb0aad463e36385569cc7398c8e5918f100e20bc402885f236a25a48f191b69cc7463c40387e91cc6256403c80730aca47be48b91dba3ca24b2195c3190655472635e871aa31f01d403c91c909da463c8ecc547129d463e8ec8e6312b2476c8e486c70e62198433691d5110e01c403c807300ee14048c784850ab5463e36387310cda19bc39a855503d2032426f83ad0b82463c6f451ed8cde19b406491e923d7137c2e051d78cde03228e4d1c923ad47a610982030191475e8ec8e6312b2476c8ea871b23ae191c4a7889f0ab20efc0c88890a3cf04e41ab51e1825a146a8edc07500f215b42c2894f128213cc2a451d992d6398c4ac91d500f201cc03b91d7129e161448b91d90ab6155c36387350e62192c8f089690c5220dc3f591daa3c307a41838e6312b2221c038807900e601dc33b80c9239618bc6f480e7231e17028ecc91723b224b473189590b0a47848f387310c5a472a8f3c07900e61b64377896d0e0621743f291e5887212728f0c07900ee25a48f0864b098618a43418833060e) (q (ReplayFast.packedGroup 6 0x358a9a5c0610042004c232846126954d5e7d88d62a6ab0e449a148ff874e23fa9a9c6ef0e194d462e485e0a69f0ca4204534d88863ec29a5c4431ac14d26033934908ca119c71a534980ce018468784611a194d1e19f83529f6311942338f489eff008400984429ee71bcc1c6870c91ff22fc030870d11fe4d242328da09e8b019c0308d9b08ca3e72495c3a7125522fe1d388be9e17019c0308d9f0bd636224b7c0bd00ce018c73d8f9906be17ac7bf90ed1f6125261e0837e91ff030405e88fe927f01846cd48bf917e24ae06080bd1eda1c3c47fc6ef0b3123a612e877d0291238605784e291bb02bc06084e2917f22fc38488e1018202f403285991dea22fc47088dd017a03042cc870900ce3d9c95e8f5b0bd63dca46ec8bf0e12238406080bd0a6a166406080af0042004c7b384e90c2a24ac22184371ea122fe1d3853526864b0445f88dd11d122fe47092c1268602f40608599017e4d2445f83ef1e8a23fc3758451127d23fe47f83c312dd22fe05e88e1018216649a4870d0d921b643789347127e11442028165120222fa49fc0bd018216640328949127624fc2d088111f961c842f58f0aa68f0f049a5845112924d1c49d534b92de4d1c4ab534980ce3d6a9a3c6d9268b1c948428878a6871bcc38653418ac606440e0533f80ce01943338610a67b0f5c20353378ac61c6a999c06500c60f941a2837e91c314d41d3933691bb2394470933311b94cde06080af0042004c99b84e9088601846b2806726773d5c99cc4631e994cde3779042a66b4ba48fa50e78dd2439c824533389de41242d087f910214af606080af25794cc606080210a9a120a997c2e310e14cb61a283b2a0bb034c0eb81a10a7e449482e931ca657088c994c2f104b14c9e2b48518a64b3fc422f5323898e117a990c0b501661cbc344531f882e120a1ffc0ef07fe087c2d8817aa63b03ec0d08184a6371bdc39953198a7e061a98bc07700ea354c1d68d28879f077417983cea62b074c07f8148a627109436853118aa63f72987c2e904b94c3617b82c7046e0aba087c10f029d42ee0e980ff033642ea186c5eb00f2188c114887104b220f43d3830d26171f0c32c52a7a54e19625dbc4c30c6610942424af38dbe1b8436c8af3176e2e9c2c283e50e692ede36f86e115e60f945db4fd5a3d24bd25dbc6df0d6e1b6437086dd176e2bcc399864b0ce20d145dd83b107660a640c08b611f9e3f54984c82f100d4c1e1c48404a60b018c030821b02ed4c0e42e881f0bc14c0633392ff8dea1cc297ec4fd08814bee37983910e1d4be621b92f78b96178297ac5670b814bce1c29046a5e31bdc1ed8734a5df10d42f052eb8ae24bac35c86b725db189482f8720a5d715c491192d6a5d310dc8ed52e787461c32972c8450d294b8e38c92e1838607040258094a5bf172496ec5e1092a4b6e3f58824a5b3172c915d22b0c494b5e2b88540a5ab19342e88624a5a714cc8cd4f5f9eaa35ac2318f5ea5a3350c77592cf88c63bb2966c81b108d4b2e29a870ea59301ec03e820d037d414e37a9052a58f158c0e152c589a61a3a961c08100fa158c2ad51278396449a960c6f10e194afe2089070a57b1a7427452bb8436102295ccfcb0e451d3e321874ea56f10e495ac6bb25671fdc28352b18c961c8a70dc65f0d59386670d8e19033a36ca951c55f25454abe03d807f0652219a956c71905b14a8603d807d25414aae25792a98cba4a9e3e3876ca54b172c2f152a3810201f42c2855aa543159c10a81c2a53f11cc2a0529d810201f42b09298a53711cc315529989f615728a9c719038517c62f886d090cf191c16c474f810201fc8a943638dc20d8c381874f10cd4a5e13d8408a52b15c42a15293841a1012948c07b00fa159c947c20f03854a364158874a517013c04a52898da208f41db50d98956104422990d908f51cee02e82230e754a1e25784110bd6114a942c0ff20f54a0e03c84ad0ec94a0617781dd0ed149fe1cb927d825e0d6293dc0e5058e025293cc61f055d49de3718722a4eb078c064527381de07960f280c8a4e33d3c2338f64a4df131c22e526d8d5212e4272486f90de216a935c5cb1fa549a6524926787762d1a932c4f10a85498e2f38fd10e0149861dd8b4aa4ab495459e525f94622cae1dd8b2aa4bb172c2f2525ba482032403e83b69f1310d42398f88a4b32c9c92bc3bb145d49561dd8a3ea4a71a44928c74b10c5493e8568542a49b03c40718dbca4970acc14d509b8d1a188c84d52498062123c04452478a7e11da922c60504c5452e0e9914aa48743243b050b7a16e021a920c07f05fe032291fc0f901fe369a91ec73d0ea941ee02d907aa19b433414d523b856e48e6114829aa46f175c37c86d0a46b02d4059872f0d091eae170830f0f560a6a14ec2e1044a0acc14e523383ce042c0a751cb897e472a918c627245f0f04916c2990761488e4048879100e20bc32786250d6a1c8290ec3d1068a0ec2909c4e50b8147768ee8408a41b011404a51ff9f961c828d1c3c12345404626a9010a3fb086c2b2922ea3bb450c2e2484990921c8a8ecc9690ae640fc1e087f1080a204c8e7c1f30b45470e2e485e2a07f13bc2844e63901e20724b4c4ef12d125c62b990a712db168c4b5c81910f125a6853850912b31fcc43a494f8a6e159c2df492d86421022480c39d06a5) (ReplayFast.packedGroup 6 0x13647ce85b31d8a03547ac883f22623e1401b806b00c6019c73a85b31d8a073406a80651e06030405f80bd00ae00843a987590f2e07f41f882871e660b8c42083f706b63dec1f790ed0b0a3e848c884831f2d419e05780c109c93e760338f9c9e5f019c7cf82871e65394e0ec90d29c9b22e403380611c9a362403080210026365423084411af921be43790409c9f01846b34e4d89b222e449f80af018213942d58061182244746ce4e4b802642fc721c6470e3538ee377870a9c6719c43994d838042004c36a84429af3008400989298a2e10fa45cc4d900c222e449485af0b6a36840308c131a1124a629584d9117224a40308e3308c205ac2998f7f1ac134ee25280611c76353c03b82e91a761a5c9ac86a51b0635e41868d589c7702fc030801f1c760abc32186311a7601e46bc4e3b8c8e0b3469d807319e938ce45c80611c6614aa714c1912659242621b84351211385e37b93329253018445c80671c2e14aa45cc4d90a5624a445c4e1d818202bc68ac6a309c924a62318467085203040578067125216bc2da8fa319a63412494c067125122e626c852b00ce22e42d7816b0a663dfc7d88f4c92af3af42328ebe9173019c45c816b1eb522e623288b90b6a14cc4ab495d850e3cba4abc0c1015e3dfc7ca8cc71a0922e60b58f668c233d342d78f5089b320fc4ae84d91a2a255a26cc8b9117e14ac26c852b12ba22e47148e1d018202bc0308e3b1ac211843088d649c7722e40b5852a9c533874030816b1ad1387645f80671c3a05ac26c8e2c9c3b00840098e1d0a2a110a70ec465018202bc033861709d224a60b5933a917322e44944d1588a224ea494c83f00c224a468a8f7f086e35f268ac83f117e25844ae846312523454382495d907e019c89888b912524d6c21b8f849227257426989129c2f05ac6b148b9907e14ac09988b89a03019c0328f028a57019c01080130a56340471f84412691345642e8d0b8fe21432680c0670a5630dc72180c1015e340446e85ab1a0934060338e448a570304057852b08ca34047288e4b1ca6340e2d784e29a0314ac2328d0111ba39242328e2f1c8e38741d082871c2e38a2680c52b08c611946818d0b1c6e34047234d0b80c601842d785b302ed342606080af1a0b44742724d039c9e38ec680c021002614cc21f422b845a08ac3a347a58dfe1d1c42d452b80c234242958d0302e2344a295c0611a2a018c0f981770a5616bc2998d111efe4d22295c06300c234040e680651a0a34545fc883f018202f40338057117e221449d85990b26258429c84510a4a14ac22784fb0ac2255c28f86f511ba344406e86ff10ba207c72686d10c260cdc39788511a1608b4177835f0f49393621485c70bc120fe06080af00c216741ff883f1c9a138c6884e4d8b3a393279ec2811a79393606080af107e138c7264f358fb22192726c3ff00c2365403083ff1c6705ac6b2486b80ea21aa712c7dd0f3d387e17790d291a70a1c79c483f907e0ffc45f8f110736234a308c61709d1183630886c50c1938761408e1e9c2f019471282e301ae088c0318e17017a05c470e81cd10824304869835b0ea638cc83990ed04b217ac7264f11a0161c1276ec02100261b542218c349d8f00c482a483f87fe0304057883f09c638ba41fc83f02ca0ffc06080af1d8d20fe0318061107e05f2763c4e31ec920fe45f85390a2a20fa716cf5308c63d7241fc06707fe237499d4775a23a454414a43ff917e019c030934d0eea358c7d88f5907fe38b426cc5150a710ffe3ba8067269a01846b18f591eb6018c73080651dda134426c84d7117e02f408b803301f23b1c3a987550eb61ddc3af87710e8a45e479e883f1be23b740ba83ff03323c1608d85050a713b7603380651dda02bc0098f2305c63a4e8338310907f01840338d630066045c05e8063011220fc0cc81a703423acc74983ad07fe3c4415b8f229d8f01840338d63006601aa3bad34d00ce018c3ba93631ced1dd69af877522624d22702c0af0026024a3bac8bf09b213449a6865b21ce14e42828171015e019c009803301f24d8c7638d571c0a1dd40cc80928eeb01940338f050066046c3ba87592182426476e82791e69355e0d38d56a6c7196c45f934d26be439c29c80c1017a164c27d85612262147a741d3631d0606846eb5363834e066c6e753618e0a1d363a69008a6bf196c0b5934d21cf019c23391311f0942ee98187049adf1b6c390465b89ae13449a6806100ce362c43f80651a8e018c68e84cd09b2030405e8057004236240b581711a1e34cc07c81cd2176164c2cc853b0e3a4d7c3db87670ede0d741af87dd0f8635bc3978d8f0cb6197430f85d121ce13d423b84851b094d7e032806700c2351c17882ef1b1e1cbc6b750bb80c2019c0318d1d039a03e40328d47018202f483d82f105d20bbc6c78d511ade1cbc2cb853b075a42ec6934d3b8c3a0a1c14085e91ab234ec9aec223265d4d6e45f8538a67f1bd499f534d88c2119445f80c1017a01848988d7d1ac235fc9a6859309f615840b5851ea6b30304010892aa69b018423084650a7235f2954c41108ed4a160e992849e1701940308d4b00ae367c78582f125514d2e2b0871aa263008400984409aaf0224898811a9257190c24248ff85e20b8c6b5869f1aad22fe45f892b11fe1c2429a806700c20084009934b269a)))) (q (q (ReplayFast.packedGroup 6 0x3dfc6bb822d0a5306640d3809319ed08b626c804100c2019c1158d8701ba018c68e81cd0022167407c80651a8e015c0fc87950ee61dec08d885309de10ac1ae83610a5a1fec3ff885110ca08b438288890e7d148e0d3913684570044030806709b2045c0108013045614cc21f89091aed11ae01c80cf1aad08ae115806100c605da115c06100ce16ec6c4401191ba01840338d63074e01840338d8709b2358c0318d1d1b1205c469988990b3e129c291852901ba03e40328d4712c211ac02086ff10b608ac489888500ae1a2c21a842d09b61fb4008489980ce01846c484d9022e030405e8d8b117e0ffc2c9853912c213ec2b086df0a3e10a4235c6ff1e6a11aa26cc0c1015e136427188e12262019c03088991ac635842308d64913344c4470889891ff019c0308d311a6a118469948b980ce01846c68d8108c2365a44cce471a211a5e2308d488c5f33ec2308cf48aff35642308d5c89b3238489888b909b202fc033806300c2015c00f859d1c2a226447f8d071a8215fc6bb8d331a3a343c2dd871b03b6361c0dd84a719ee3634039803d01a6124c1438d5b05c61d244c4868d05620adc6c78d510c5e0aba2bfcd411a0e018c030857f1a1a346c69881db0a4e16ec38d8d7b0376242c6c08cf501a634ea2bfc0610afe16ec69c8d411a0e3b6a2bfc40d08c212c46a08d070b3a030405f806100ae344468f8d351b2e076c293871b037633ec1438d5d19e61f4440684530afe17a42f5871d1b321a5c3434cf380e60b8c068876e91ff226447091311172019c0308d631ac234bc23085bb1ac9226670a859d11c244c445c84d900ce01840e88899180a358c6b084b11ad211842068d650b6a346447f8e4b19e523fe06080af00c2015c03980cf0ede23fc2724d1980c2019c6b180631a32149c25880c1017e1f4440684530afe17a42f5871d1c7e35aa44cc8e1226222e426c806700c2341c6a088991b1a07cc76dc56d1a12170273ece4b19ed226645c88e11a0e44c46a084d90ada07cc2e088991c9703040578e4b09c9226673e88e100c2226467f4e7d917213642b681f3226223846a085c11a0e34226a0c5b502d6344268fc06300c2346c2308d1e9a2301849a48d109a0f01840b58bf892474944347490b80c21c242988d81124610cc4854899917244c44708061113205ac686489989b222e489888e11c2a018444c82811a0d226603088991a0f05ac68b48999c5a149c0308287113205ac6834899881a11840678073096207440f9859d0ada030405f806100ae0b8c3b787d1101a114c2bf85e90bd61c7471a82dd11320afc69e8d411c7f1a743434e35818202bc38a87191a0a1702716c0c1015e018c0308bfb1a36118468f8d230b6a341270ac8e1226222e4033806500c2351c6a284611a9235342da806100ca300468448e19c2a22e40338e2d1c6a23842da8e3f195a1c6a71fc5b500ce05ac61b871a91c303044708e359c6a119c70a88b900ce3d5c0b58e3e9cf70d7c4204e4fa13e01aa716ce3508ce38547168e4700ce38fc70e8e449c5b38d42339131018202bc033933b1a2a38b2726c75300d5391e0b588b89c830afc0454e398b76237271ace15226222e40338f4902d638d271bc8630e09388e1438f2a9c2b136445c913108c6119471c8e1502d638da70ac0631c2a149c7114e379c721194231913109b20304057806700ca018c99d8e5f1dd6139444186a91e41388e25880c1015e019403180571dba38dc70a8e2311ba13940ed85b50d52392c7138db700e6000a71ec5b5223938e623191311172019c716816b1c791d263a484da9af3088c12b4d378ca617b2689c653078649da680cf3508d1234e3c0880d0afd22e645c8d0100ce01847188d671eb235e42318f4e91733404010801d002622e42b38565087e234c1cd813a92531b7c38148b991ba22e2469c06700c2344c72084631c7122e668084d900ce00840098e4f1c8e234c45c8f9908ce24a47c248d38ada39340b185ab00ca018c69b84651e0e39ec44188d29c9b058c2e14d0189b215b47268e7d1c9e391c68088b90b7a058c69b4d019c9e3e840338f9f1a0215b40318f991e6639d425382e305023b6c2de81631d8a167c44288689f43019403184651e0e39ec4418f389cfb0304057806326be4d8c2318fa126ca341473e536589b239349af936308c64d949b388831e754d9e9b1935f08c63e84684536580ca44c477e536380ce334438d90670d463e7a441c4b100ae076c29388830007035c171876520f61d4c001806aa6bf01846b388dd09b24d7c2b681630b7d39367268e51050e38c2723c06726be39042328e46a6bf01846894e4d80c239349a6d34d1acd4d6e8988d60a69b019c7ac846322623d3a727c0671c9e3d647cbc4651ec916ae29585aa9c9b393426c4f2f88c63e4a726c56d02c616fc46e883e9a6f018c0308d371b2a34842cf8527127522e603380611b1120fe18482870b5614ac79745ab80c23672295c4651f5d136629584d91172393441f846508c616ac7cb50e79e9e0a1c7c945ab9af23e442d58f8a9f2f393441f88b91f2d3e7611488709f2f118c7d08f9d1f2d3e866c18cc49f3b118c06080af226234147c94f9788c61194010801308823e2a41fc8b91c9a20fc033802100263e6423384411f0920fe45c8067107e3e7a7bdc2e9211d20fe72688b900ce) (ReplayFast.packedGroup 6 0xfbc107865b0e3a16f48be8d5f21da34ac0e985788283018400884751b2a11846be80ab045603f426c80f9094a10040328d4b017e02f4057835b06be35cc1f7871d0b7a43b40a0917d1a5601d432d81d30af2357a32dc01108ea03f414385aa8af301846cf80df0d1a3c2a0a0c20f015703f400884750b56184426c80f900c236542528401018202f40578057043e06642bc8781028202ac83d87890a4e24fc8a58fe9032234aa0a0c06101fa11d46ca87db03b6050432d893a8fb703f400884750b5601846ca84d901f212942008781017a02bc10f85790c22015c3db81db0cb60e3c472461180ca01846a582e30c211e0603080df0c230a1c6af457980e601d467e81b11a55100603280611a96015c20083fd1abe35cc17180df06be07643db838b10f511d600884d9018202bc23a84e2899f1dc408c447581f202f40578061003a004c2ce85b31b36076c2588527053e1e04107880d111e15e429d81971a5606840498cfc81fb018407e87db1aca0044230935a81fb004406080af08ca03f406a84cf1ede3da423a8eb8899f03f406a80d7019a004423284630c223c947908deb099e3aaa308c0c1015e184435484e48c23019c008846522624cea07ec4d9006601ac0088465018202bc07e8f6f1ed211d430840fda26203f23edc611018202bc23a80612699184626c811700c601840ba45d3a2ee138a14fc1db0a4e051207ec7530eee0044232846309b2018c7a78f4d1cbe03e407e85bb0c223ac4293884a81fb004423180651dd611947a6875b0e8a1d4c3ed9073018202fc057806700c2007c27492bd0d161aa47af8f21096617ac1738311211e196415892791e1d004606080af00ce004407e829f0ba644c47d884751ead174e26c8063053e018408b817a853f44c414f44f58eaa1dc4209c0af0042004c049843f0332104a267cd83018202bc0099165223d10ae17180d71ca50a7e07e801100ce0a7c7cf8e3906c50a7e07e801100ce10ac0b8829e885703040578d1511ba16e4033842b0e3511d62dd84e2885705c466843639f0e119c7cd429f9f0a119c7cc40fd80ce03f4759829f1d5e0a1c76443618a0a10fa1aec1d91c3d0a7e26c806700c603f472a80f900ca3a9c759801121320b8c3a990a30eee45e475d829f06ba375c74183ad24763aa21aec4d9002203f40338eb3053e06640328ea721321d6c3a282e301ae02bc009809105620ef4187429f80ce018c72a80f900ca3a9c84c87530eaa1dc4019811b0a0a3dfc75e843308563b241408ea110fe1cea07ec4d9002200cc033806500c6133c14f836106ba02940e681cf1cc2396c7398e5d08ce0ffc84c8e6b1cea39e43a987550e1241cc3b88f7f0a0a046c00680fd04ae0d8c299896086bb004426c80d50066019c032806308ea3d5c7808e731e6203e484c87551c9e1dc42ce811b0a0a0d747cc44758022136406a803307fe393a209c50502350d8614f801101aa1364019806700c60d841ff841312163982209c36107fe004414f84d901aa00cc485841287ff16741ff441380ce018c1438e7886c30a7c267801109b2019c7ab806300ce39cc0e680f901aa00cc41f806b1c9e1d542ce8771023614141aec3a70a710a7e267801109b20354057806700ca018c0098199034e066c14f8f011ce6380474c81cd01220ac41ae82cf058e3b6478c90c104460ba4866435d80c6019c73980651e023cc467a909921a61d4c7bc90a3075a48e478c429f89b2069c0cc8067015e018c009829f0126371a14fc19909b2069c03380af00ca004c14f80931bc10a7e0e684d901f20664008846719e6069c06a803300ce015c7028df11c0e0a1c6f68cf52132210486987530eaa0d841ae8df70eee0eb44258de700ee0a7c45f876509ea11d42e9841299eb019c17182ef05d23ca41d68f0c99e7066403380af0026024c741491385d221a2485c1cd1c9d222629687ff23f514a60e680d51c9d133e26781cd00c6019c0e88e7709b2018408b88dd0b5e05da267c0c1015e138c00884d901aa00cc29484ce910b16d47254529a1921e52267c59d002203540fc80bd0332007403384d9099e3a0c0cb855f034e14a47018e070b5e38d2294c06718421c6a267c1991c090046033806109b2018c6058d631a3a03e40088d89111234cc0e681450ef61e5426785291b0e16d444280cf1cf922162da859d00c2019c0318d1d039a302c0fc81a71cf914a62ce806100ce018c68e81cd01f205143bd8795015e004c06e852903f1133e030806700c6347426c8d630022222469981cd01f205143bd879511ba361c06e83ff03f206640d384cf19ed0ffe2cf83fe899f0374030806700c634740e680f9028a1dfc3a28ff700ca351c05780570026024415889131aa2242c16384d7099e356c44282e30155244e030806700c634740e680f9028a1de484980651a8e0ba491c490b815e004c04882b100ca019c0308d47058e356c17180db062122660d3889891c302bc00982cb012122fe03b82290e79226606780889113019c03081711b1100460308067002236222d4c0390342046a116c7730f0d08ae01080130aca10fa008c06100ce08ac6c380111ac6136406080bd015e008400e80130a6614dc0b8822d0b52157c2b38d8b032e10fc24180931a4e35dc6c28cf700824172116c4d900c2019c0088d33045602bc00985c10ada)) (q (ReplayFast.packedGroup 6 0x238618080c891bb13542d048bf80f225147e0895091771b241d848b98612101a447c21b0b7d221e10a92f4910b064426c48838d92400a440c34506ed21fe1d3871290f7169c34a81f3061210223c0c781115120fe298870e8f0320fc44a887b119a1e0421a807900e6134c24d87e710360af42f3483f80f201cc322883e90fb46947e0487b80f201cc43d478180f201cc3c088cd10f7190c41fc8c9115246d441b87eb086a12723c0c83f119246d43c08123107e232403a8079106e20c440488450d22192c32788d925fe15b42a288b50b0a22ec43d88a88f0320fc46480790c9a1e0496a483f915210d441f487b89aa46f434a87eb109920fe322889500e622a403c849d0fce217c40d85e10d6a1724091883f0dfe235241fc6190de24b9c1dd88a48fb70f6c98d4781906221143484771806645ea39dc33f07651a5e89d817e8d03130c18086350d0519fe26481f10e5e165a32dc229261d18be028813a8c233d8c7ba86231e2d176621c925c8ba70efc4fd45ab8aca146a1b1c46506c515fe1db82c5200d14ae6ce852b1f3d104e01884128af301840708fea828f1df40a3452384460bbc12b44f581c2460a26cc4fb0ab111d6368841b089b176401740bd8db602f2225c5f7264508de11b90128827033485b806a880313042a9859687ff0e7c38643698ace390a117c22f04c508ae33f80c70d01030615382d6815f1b742e493030e01004e2f59328802302bc009801100c6030423191311cdd030603180611a4102be00980af0022237411540af802600441b483ff08c610042da8063018202bc38d91311a2a39c2200c0631b06311a1ffc013002244c471643698022004c115d13100c6347c23184651cd903f62788506817b1d4439040ab8072148a052c5af22e5004e898801280af154c0cb4013814a02ac07e84d90022030405780bd0026138c0b88057045603e42d785331212073403280611a8a35646bf82e301b6149c258907a845701845fe8d391c3a030405785d283ef16742714143839a036c83d41418daa1b4c29c405780ae0304057806109c621fc2998885110210cc604405780ea01e4039806117ee33c467c93311a1233fa009c011014a050403080bd0afe0b8c05580fd02e223fc06d81cd09b203e402b80131af61034020836907fe08ac0a181f7117e1cf40cc81a71aa6088c31788e11a790ffe030807700ea21f46a98d29075a101a1b4c14105c6036c03083f71ae24c5c0308d7b008210340e68141117203e402b81430e7a088c79e41438ef2050c3b34013802202940a08061017a15fc17180ab01fa05c447f80db039a136407c80af002611841ff840107ee35b41b481f90332069c049862e88030b8c06d81cd00c2015c0fe879504561dec03b807522f2353c69283ad1ad90da60e680f900c2015c115807700ea353c1d68d2484571e543c8877b0eca050e2278144817b029407e801109b202f414388b88283019403086971a8902f6030828720ce1a846d1806500ce183403080f900ca015c13c8d4d1b0234fc2f5840d0082088c44387432655029605580fd02e2004426c8463014a02f48988ec302820a1c756414180ca44c475280f9018202bc84c87530eee0a7c6818ec0817b0294008846309b202ac07e8057028202f446e803301f216bc06a913120d20a7c4ae8f9482830294008846309b200cc05580f900ca23742d78141053e44c477f414181aa41a2052c01109b200cc05580fd02e205040a180d5014a08ac035846508c601941b48efa8457035423184650066015c05e822b00d6388c1b4c03301f213d2115c46508c644c47c740bd839a035407c909905c61d4c3ab877720e6212c228844f2325029623280a5017a0a0470840bd81aa00cc11540a581aa119401980f900ca015c05e83691e12029477140bd81aa119406080bd00ca378c6ee90c10ea61ddc839829f109645e470784511bf61664995872f1c250da638480d5006603e40d3806b0eaa1dc4782422b80d6069c0e680d500661d543ac875f0f2e021c1dd81f6814b01cc052414388c6019c8988956814b088c05290c1089648f2052c22300e6033486087530eee41cc39d8145089a029412c41418a661674231846502e205040a1822b050e3e3a115c465015e019400982871e123b2c1158199034e3844913809104f23ea41638ee300f212ac4898f1c8457073406a80331c9d050e010801308863caa0a0c53308ca118c0a08f7f1f1d050629981710502035c019806b0ea641cc3bb80f900ca3dfc23284631df63afc76a82e31096088c22882588157136407c80fd0022045c03280ab08ca05040a185ab1e0e4c141438f3901ae426417187530eee41cc1408ee10f3a088c1ad8259053e25bc7d6414389b2045c031806102ee44c40a085b30156004423180651dfa3e4487388831e59050600880ab09b2119401980f901fa045c05e80af00ca018c030817711ba16ac78383a1043e06641438f392132133c3aa40ab89b2045c031806102ee03f400884d900c211d42d58d9508c212946be861102821e040a181d9015635ca0a1c0f900c2015c0a187b70ef201cc0008771082633f2055c0fd01560da49998061002211d46ca84611afa136408b80c1017a076c7a28f7f2336166a055c14100c2004423a8d9508c235f4055822b01fa136407c84a5080202fc05e80af10f6) (q (ReplayFast.packedGroup 6 0x413c5414d8793d63bfc4fa4cf39b0e242c679899519e6349c79f4f7989963c3632586ae99e7361c4858d2719e63c327bac6db1ec7478c40f92f69e1b25ec238899f1db7264c21c85cb1db6178415d8f0c9217158c4854cf39a4e33cc7984f5f88464c4a7a2c32f1b1d3ae630682650d6137c62e886550c4933ce6c38ecb1a4e11c46f88eb90a9a0ed41db83c10d9a0d142e583bf0ba627f44f386e719e6192c32a8e1313e93ae66f88d27222e174a6f8cd270b96255c21c83bf1e3227f2679c72320be18924aec7e7103617824abc3bf13d508ee1de8eb882c7255c4ae8cf3046e02044b081910386031c062847d1fe215640e2901704761b1c0a88163041a0dec1f74d879be2361a79fc3bf13d937c6693829908e237c475f899f1d7e264c4bd843923323cf6419883710361fac2ec82c3093937c66938df09e73130c0644df1853211c46f84f338df222026f8cdf11e630efc4fb4df1877e37c44f54f2f877627da785c4b70986186c3554eb9877e27a24abc0290056255a699c04d0125349e0408ebf1a663cbc78591170a9a0ed41db83451d72349c6fd848500420cac06482d901ce186c3594d279e5e349c1f74eb981620314242801b01263ae2785cf0b1d7e3cc46a48d3e9e633c2c75f8d331a4e34fa794c32505ad3c2e75f8f291e624c0478589a29e633ca46a49301077a29dc5338eff14e13ca675f8d331a4e3ca2797c0b3018e0c6424282d91e57006c0494d278652363c16b82d9009a024c05980e71a4d3ca675f8d3d1d7e394c75f8f2b134a3ca44c94f2d85ae0b64359824d01ce024a795c3bd14f2299c794c5cb1e3b10e478cc5e11e2f3f448204f0f8bb23c3696d849c9e17264c77f899c9a8f476c6a34f0993260ef45334f078abe1c6a6c7c4b71b1d3c0628181950ab13b6640d92ee9ab3134468e4d339a6635646a4c3d71a921cd42a688829ab334cc6ac8d8788e20a6454a91991066206c2e592ef14f5356675f8d87133e2b3454284391e022b2c88b855f15722a14566899f065211c476c88131ab2101c0f985a30ae62a8a6acc3c11ab13c1625b84849e0310e436d847123c63b663f287f11db1361e14c84711b0d3bfe21c80ae9df70f94771c6f70e69384e30a8e129dc30c943594edd88724022699c4711d7e0a6469f8d3d1db60ef45338d3314d53b6e4c98df1887237c276cc50d0356127276ac345246d395672a8acc9a6710e48cc84ef1a653b2e20e84bf09093b0636783b29d7f158c6b6c1911ad93af60cb9148917722ec39a4ebb876207a40cb4eb9864a0b62693cd27237d3abe44583bd11493ab625b85bc9d5715dc2a04ea9818a0fba753c5a309d713ac37f4ea58ade1eea750c83310364bda74cc80323e93a0e19282dc9cfb1b9c1e1872283ff07fc0644e798aee2a7a6cccad31b322af273bc2610c1939d635a86fe9ce703c40e14e718fee2092737c6f50c2539b68d28e049cd726741de8a709c3b38744cc4e619c46354e6a988749cbb0de472dc1e70216065a72ac3c314bd34ee1eb8d3a9ca7268c1de8a769c9f0f449964e4b89861a126cccd991c09391e42e87049c830f0471fc181076538e64188e35908a1a3a716c4d70d1d388e37186530e412e465c88b969c3b0ef45364e1587c60de2709c6f10c112e463298b9097bf193c32a8bde9727193c32a8b929c23193c32a8ac29c0b13c496b4e0389e24b5c36d91a49c03141c29684610b4137ee377915e9b0f172c6c392f89bef13c48cb90210a0d37c62e58d870bc137b68e4915e975b15dc5d64deba3b621726f3c57110dd378e1f2932c9bc31b241d94ddd85061aca6ebcfcb19f5371e9388d669b33172c8d988069b1f130c35746978d2e05f26c5c5a709d61c126c3d2050c552e563268b949b0b11442f64d838c9e02f26bfd0410dfe1b7c5544d7b886e40226bbc32105b935ce3fb86df23f535c63fb8865209d35b62ac86c10e3535ae3278fcc9ac726841de8a749abb429c5514d5b8c52193c41788770e45356655c899f152a2b345518969035225c26abc9a5077a29e26a9c85f2081354610d85c09a9f194c93b4d49a3921cd26a3c85d2081351690285e29a830c043584d3f932a0ef45344d3d933e0ef45394d3b8e6e1cd437a86809a6f1bbc39a4d3583be087a699d20b106534c618086849a5f1b6c3708a649a5700440644d29a082285c5324d279ff61a22186c2e10619349602a84408157033c0554d1f8dc634da68ec43525bd346e02e92809a33076479f436389960d8a2bcc07b0af1030632280c08b5303ec2d44d1580763902688cf2f1f3d343e32792ea83af075c98c494f841e253a686c0d322493426079926c9a0f00e48c4454989e61522430c0db10c12166255885890af0bb442b485580be215249dc563127522162b08884880307ac200405783d6015a44cc039113133fe1d292ca99fb0c149224cfb878640f267cc1f121d933de073916090a7016c4294cf582564bca089c1eb02250266323864319e6026405a8097012a244c00d84888133191c3218cf3090e1214489801b013133ce484895d012933c6026825292df121c24284fb082e147a4b0c487090a108c8ef495d8032006c4abc2af018e121249fc7190e621cdc36383ad0ab1151e35c8546927706442ad49138e32242e0c885590d9e0eda484c0b3016a0abc016848491ff131406448e58992) (ReplayFast.packedGroup 6 0x1b542b088850e36191c484897b8ba6268a484c09909f615842ac819323661b5438d89090c8e221488f897b134a11c483b511fa366026427d85610ab2064c36a871b1212191c2e5911f077e45244f5511f8c8e447a8fdc4351ec547d62b084fb0a32466c20b922892130f5c48451b3a3660264442823aa3bf12dc8e4c5330b7946fe06d935c88eb1be423a51b38132464e36a8647269546262b084fb00aa3906028851e878f3904826409981320f1c54a51658c360e8c197828e9be319546f8905f24ed0f1e1e3848722ca37ec244842509864004709809908e22a3c54d8a93151a15dc67951838da60d1437986d0a2fb191c8df517387de0ec2805d00b20810ee61a283b8a2cb026454c916501324c0454985d1078e2a3c238904f10ba20c48cc86250532192c39886c9151a13cc53d904f10ba200c7e78181076d45962e5809915362a6453d9149886a3c6287acdf11f4320cc42f904e9c0b0eec4f64cf39be2417c67941a3a04227da04cc0991c0a068c1e38dfb090d38161e383d71c0a1cda787c4ef1daf10dc4aed2f9256620920d1c3c70132121c24480c7005a068c157895c9c3b159c0cb83b69b0f13bc5d4495da2be1b2498084711b0e0edc0c083bb14da257453341a3878e068c2434e058986121a4c8c3d70e6e22ec261866f1c3a122a11dc23b1f41257621c8df68347191c87a4099878e068c38c86470132121c25b85c1018e122401682af0056031410d820f12b902661e3848709121094261900108e2026470981a5078e122421284870986400404c8e1308e22642701ca7f155635645564ddb94e20eec4fa42bb841a071a04cc3c708e2380c23883c70346191c04c8489082e006c0168253057645226ccc6c913f7185c30442bb85762af454489fb156636642b8843905723b5a15dc5cb22ca3c3c7028a810872389c8cc82b90576376a8b2c9f31c0a27c28a4c471151627f455a843909e2141c71387f52332208c15c85d8a23f0efc4fe41a3878e45240d141a595722a146ac8ac08347068c0d29165078e447c76d899f13ee221c8105165878e06942388e03959a2abc5658e031571458621b8506834b06941e391499e16121a4c8d1371322207497c49919002209c4c85137957e2a2c6ac8ac69db712dc24341a5a23e06940d183c708e2121c25b8edb041e4bd276dcedb12f5447e1e3911ea24b172c428511f890e43d61928d8ea1db21e46794f459e8a29ba679c6550dc61c820d2c3c7034a33ca873c70321c72174866c81f25f142de21c91da9e6709847994e0589e2172c36d8e050ae220144038809105620bc43c8337233248bc82650778b96410442e881f1062178c15c919899e733cc1e384711d7a3cfc83b8a771c0629ba83bcf451c063fae1dd89fa9e8b0eec4f94f3f94da3c761dd89f09d7b27f41dd8a789cdb3c745884cf39d7a0f1c2388e6d151233cc5594e6d9cda2a046798aaa9cdb1b6c2e58e6d1e1f3c7453f4cf389e233ca75ec3c708e22ad42788a8b19e710e428387f510461fa441785d9093a4664120808305320b6a0d1ccf303463cc270ec02d055d33ce1e38199090e12dc26191bf034634f241bc2af0761068e1e381a3034b3d1424341a3878e066423884870912031c05a80c50056006c20b80930276068c14c895c834706648cc88371c3a0ef4404919714ce068c0d284391b6d25760cb895c932337c45568e05156d257675e83b4878f33cc38c83c712ba427c489890907ae34fa4aeccf30c8e43341e3893f93da0efc4ca43c799e6191c23883c72602244c49f895d133d24fe67983c71e1e2642489c71912262584261893e93231c6484f890907ae1c547f593010c8e11c46c38991077629da4c8cf3f0776389c4c891990532244a79fc9931e7e244c42e829920ed361e6c389fa92134d6432380810e6e22ec261866f121203227f5c6ef1a6e37ec3988485176e108c2ac83ab0da13dfe14c91989e1f33cc1e383bf1e1d3cf61eb88ba9e1f191c78789fb1a6e0f5c11d4f0f8c8e4c046c343c799e6191c86683c71cef267c4f4c6471e610dde1a2921d07a21bcc1c6823706ed0f1e6798647219a11c41e389e90872389c8cc82bb05723c3a713c4391e7927a61df899291270eec53343c799e6191c866847113d627f473b84391efe33cc32384710f0225ec4f585cb077a27a4373843911261c64780868b1fd6192c34d84c30c4a121441b882f0036105c3f588770276127424a87210e46034c0d584a7078a0f1c82b8e269fd7191c4f585cb216e10e4238832f0d62132c24a8feb0fcd434e2b98720a19b1c640b18912933b0efc4ce50c98de60e341bb4e778c8e1c5423889eb13fa279c2e58439068a3dfc37c90b71cee130c5db848508461b4285bc4390c2a3c644fd4e779d9639da7bfc6470b963dfc915509f83260fa487a8558a133203c42d50938b921b747e9508f8dba297283bc831233141a619784029c0320643ff87f70dca13bc2b98e00a0cf1be41bd45558aaa1b4282ec331019140861dd8a72a0270cbc3574ffb8c2a1c327f5c81b25f13eb6569865515893ea619890e29bdb1bcc30d8dec9eff41dc4fe4ded87221c326a4c26121bd349e377873099e7349c6798f7f1bda35247d0c97b077626426f6c5631bda25827c8c49d25b617927bfcd2719e6352411d495d950a27dc5608439010a17244ae849c9e7f))))) (q (q (q (ReplayFast.packedGroup 6 0x22140c884d1086a443e2ae856d08e24aca6f0d10f1126134421a8473092a1f8c40083bb1bc14fee2398494a21f1b4c5348a670ad2134421a84730e36347424a864914e21fa49808817221d4fd69f893f7034610dc1dd93f513dd4fe61d39352a7ef29cc21b8a6b27eb13bc4ae53f1873a4fc49a94f7f88e610e407e8df70fea06044178f7f076d4fce2b481390a420d5c02a841b08814fc619f86d3073a186c1a883530c92401c0db871aa7df0e749a953ed8ade168a9f5c80110394fa673885e6a7cf0cfc803839d1fe54f1619f839927894f962698494a7c713bc95a53e1a17e462c0e14b4b8b3202d410692e296672ccc5a553df8776293c4b48a36966725a459953dda00e2cc60958356946b2cc41dd8a34a7b71b7c8d353d9818a138a9ebc64b0ada349a9eac1890992164a9e9c6f50e654f4619f889091830e5c46053cf8982121a57fca1715fd4f363279244a79711c48cb53c987762d0a5a0ca4507762d029e3c3bb16794f168038350a78728a49e0c3bb16354efe51983bb16594d361dd8a3a945728ac1dd8b1c817f0cfc9c2802f269a02fc1f791c0a77b2d241dd8a4aa3ef47dc80453bb8ae240de21984d1206e03f29dcc8050fe603f29dbc3a323e54ed62b98e22a767013c0e253b1874e1c329d7c64f1cf94eb68b3860ea757245c05881e325c5245e1db8917076543b640490eca35b05c48d6480f901e210a9d4c64d17c14e9e17a83b0a74b02d42cc53a38c9e1b9c390530f87ae4c3a9d0c3ef202d4e7e2608484a73b15b449d510f8ada16823d6c339221e0462108c211065a101a14dc2250e7e1eb414d539b87ae4e6274cc5711d324b5a9ccc3a12525414627884730866134428384950f131fa43fa4741a0a203f20c1c1830f121d025c6cb75171a2f347e78be4a72b0e2c9ca5397838207140718094a72b0f44949539389aa193c3474445803211129c8d21d046e1bdc938538f80920a4294ac4f125294e367028a68a7171b745634b8d979a13c45c65389a14e40f457a51f5816e47d26abd3711aad4da62c88f6c85534cec1d8423f803e08fc15480c8a69b4da49a6538788ae18329c2c07d004a48aa9c1cacd0ae22aba819c569025a40cc94581c4a6271bbc1eb92eb204a13242c980b726254e06243937f8982130c693537d88e6224e44989eaa6f717443268626a6f31b8436f8a56a6ef0eec4f3537593de0eec5355373955e15bc5515371898216629b7c47325014db69b58ab50ade2aa29b5c5730ae22a729b4c0bf055d4d9e4fc83bb14e94d9691581c1038a00641088094a6c7078c0e0535f87660ed403f933aa6b701f403f83b4a69b4cec0179349831a48aa99dc34b069a00ba999c07d00f60712998c20b038e03840bb4ad98dc21b7c56c530f876a0ecc03f86c9261d220e44192eaa6530f5c202531988e64af298bc2f5055d4c4e0f591f4a61f0f5c80b83b5260b0c043995303868a0f9437b923706fd4bce2648732a0cb046c83281f8a5d70f5c39a52e7882e121296fc64f1add4b562398d0ea2cb15a48b252bd8ade3a647e052318ba219549189276a567125490c85a0a50313447d352798422101a15dc12d0575352637c8d48a4e30f441c58880a4db06047e7525389da1462922d253208148f6329868ea477183c3059239898e115a8fac0c303e2405a755c4f31d5547263798345076208dc8e451658a6a380a89bc61925811c4630c8710a1eb045c0f981c0a00306046f14f3d868a0f941d84f0b8ae6168273bc4511a3d384e20b84889ab314b469dc7fd10092c1e69d8f3c93231b6c3708b06834b06bc0cb40998132355c6ac89091aae121c26184b7034a45f42448417084602649138d3c834b24246ab8489084a121c261900108e226445658e13034926464848d570912121c06389f715722abc20b8423098612dc04c80810346264456686db0ae2404c38c851f20820efc42d899f1f961c941e090f49c0704b42904d578132158444289090daa39dc38d4909813224246ab85650a6216f425b8edb090a13ec20b81ac9aaf47d448484870912006c211802d09863c2c3238253018e10948008e132306098c6fd916508e2355c89b8e030ae233cc6ed51f58132242429a91f49aaf2afc5378a5b1aae2ada8e4c393110146ce1e190a69aaf0f0c6f84909813224246ab8d598aca3b6c8e44d579aae11c48d9930115122af46ac8ac4a367242424484250846121c2618d572002026436a847115662af4569857119e62b1476a89fb14c61b245538fc1100e20244178879233248bc81e50f5a02e06bc8634fa19fd629da57dcafb167a0f0c5ed4d998aee15c45d94d579212026424384c31aae4c048af87370d920f5c8d984890056121c36a84710b9636642b4871b0c8e376c827885d1e8a207c40188310bc6466415c89f11bc33f044f74d99818a11c40cb83b7053246647d08e6a9aaf24242448417084602646ab9227090e031c244802d098612dc8be842500560314800808108e2065c80b8d99078237846f8899d933a27d26f0c9fd077e26926abc9090912105c21180990daa489c2448425084600ac24384c3018a031c8008471032e355c87a8de11cd548de11b83b09b333664915c3b7076648a617f82aea44f15a4096851ea4172174902c81f25dd378676a83ef1bc227ea8efc4d10b4146ce2b291dea23f1b341d849098132) (ReplayFast.packedGroup 6 0x49c437c8ad30ae22b2c5538ac521da42d2315d1b906ee22449e38b4103022a9c92790b50782201c1d8882f053218aa5a0c57107660edc1e08299271221cc418862b9596172c5a0862aa78f4ef41bb889127362b4a9dec89124c30ddc7d051b9827e0ddc4488ab31fd706441d986d509f62214a02872d251102fe123824f070602fa7d6c6df0dc22bba69dc247049e00ba5c6c6db21cd283636d81910766401c1e08357022e1c0c42e885b0fe23f2c2849417209913b63d68b8d141a13b456693ff156913b650687ad171a2b343d6940509da3b5a506c8c114192e3650687ad11822a6a598c2411ffd283609f87ad1d7a4efc50693bd149e090469d4a0da77a2cc41dd90e314192cc62e58ae10dc22cc41208fd28bb30fbc18383030c1904fe1bb813f0bb22af209fd4190bb21eb409f8345066e1b3c1bb8ad306ee2b2c53185cb0dce501455984f10ae220ac4028541168311cc5444b33874247ca09fcfeb283217641bb87ad16662b2c1bb8ad30b9604fc90e82371c9e060490e829915664a54403882f0c4e3eb437c9270827f0ddc56983770332298c5598b41030204fa5a0c57107660f0481e88730fe25002599cad303220ecc1e0856326ca045c4b48aa695bf1eb4505c6cf2809176619f941906ee282c5f28b3315be46e4120900703022dd45c693eb0bb12cce1bb8b4114174ea45054adf867e506a505ccf51415293e1c18ff294170cfca0c87ad06ee2ccc56f8a4f147e286450583c3215a06049ee4adf86ee1eb4a0c926107762b7a930d26716660cfc9e3873b030249841dd8b3d252a201440d812b06ae090421b925ca78f2ccc19f83c1282a401c0c09261278e42b62b89295215a40f2599c33f03221cec80383c106ae045c9ef8b32a8330ddc54c93a92831506e0c890071ffd50661bb925ea82f15b42769200a46f19b491b5415867e2cc2a07c9f713ce438e8718a16a81b0eec53654078cce4c0435691430d554fde3e2875c9c6f208c71b536b95b61b8437f8b11216e2172887c2b328150ad615a8845103e20c495282b98572502a7e8c3bb14d13a86750940a9a773f4438248d181be1a3417390568f5b4e6c9b544318532192c313413f954e2acc46a88d11596298c277856f216a172c376910f1a762014218843b027e1fcc41587ad207d4ea619f88c0a6d74f447a293d126d64ea47f593c51e5e4de49fb83bb13e227bc9bed37d10f94fde0c88de30776279c4f78a1709de21743f8850727cf10e44494feba7524f441bb8feaa78b0f9437b838f1c4d4ea69b593d127ed4dae9e8938c9fa33f449524d45903e1fc49528d450a112c7e239887c945b2c7c1dd8a2ca693192438d53138776280a7fdc6f11ff54ae69f5925ca46f19bc80a9279019134ee69d8542a19f471424a4b8fa19e20725a5d2b910850dde1bb8b4b171e2ae28b2c3c1249d389e1a2923711012d2e5a5837722ca4c4c5c78abf15562a7c27985771c2227cc5408a9108e610e42a08e27100a466440d82b924b92e3ea0b916496ef2f3c5bb8f7f171d493e37284f30aee493c392516586ee40ec7a2502f80524d22716c57716b9355e69b93f50b252d2e2b181910da6355c98793c50e362d2c3244bdf97be4ea45f54d5783220ddc9f38f4496970644a0286cf07660f5436985630e36355c5a5893a9c2315a4a064de1830207023ecc7d910490ddea0383771bc24daca0c902f0ae238441d2820d080a0f04a0a88730fe2200c5428e2d0ad22a5421c80fc9c2340bc1d2820d080a0f042b8837728364edc708496d92da1c92817cacd0b962aa44fe8a8b08e63f044028807103620bc31582b924ba17642149165153538b655190b5030240bca084e11a81e1c9443b874b1c5a27e415c941d1c2138b63278e2ca8370e941068405078215c41bb940f28361c92a0ec3a3226d506e84b92a4a81b33fc363940ca82b429c81e8af0a6d73784a0a940728322abc9b58ab1041a4edaa09ca9d151e3b7453f536b956a4dac327941310ee1d2c7165413a746504aa0cd407282f1b4c19f8399278a0d4c0db81af0e364edc3245415a80e378436981910ac6501438d86cf076e0ecc1ea8b4b02c550465518a9520bf25c487a89689c233844393d40b20be1c9aa03cde12076501ca0a8893282215c40d1937508e63f04404880310f2204c85383f50b45505653c8a6703464dd42e584730dca13cc7e08805100e2024415882f10f20cdc315922f214d501e81d94071e7d143628685d91a8b045c1208356856b172c34882b5057a3514a055413a8262e94577864f23920f0439354138dca429c39083c10c9e472457c5411877627f25d3c5710ae62e9aa07c6e50dce295aa06c12d0a6a146aa05c5cb0c4d5026708864d158d501e6f085630322501436386cf24560edc00c8237272e058c8fa8599122e02d41c9809506f605440e15289a51248aa0b1c5630322058c2ad54058ac60644900855d23ea4dc2a01c9fd12d227baa00c43701f94cd626b9334a7ff10dc278895ca7eb40942648d36a77304e40e34d3b9a7614ba959c4c10b2549961f39025060247026f0cde1261e064498942c3886e27c453f84d10b42204c40f87e50bb20b0c24f510fa77249926f0d3f103464fd49f88de12566224c21a84d107763cfc4f681910ac613ec8878884a53315a40c89298a7fb486424a52b394d229b4533856909f6)) (q (ReplayFast.packedGroup 6 0x230454c4a35820208542b38913a4560edc9b281c3003249ec85f89130811258692f816324aa4f0c7bf926882c706444b089170202159c0c8922b00324e5c1d983b705fe08dc016801f270a058c107858327c21714242815502d61574363837a92c304042b380c50b0e258449d4a2d87064eaa515c1010ace445c3248a2b042a4eda515cfc903020644515903b155e49645668a3509e215dc2a188050fe64f9c07e4a2b9f92064481d8f3f145643b45164a2b9f9206042798a2b0aee2b7c80191652391400e2bb84f314d2150c404887919f64c4a515d3bf1efe28aa7e4c1010ace445c1d9922b076e4eac11e8fc9230538060c491f49b071b943738af49adb0a64a054d29816a166a595c3e903120eca505d19d14152b7e2a188050fe65002514c3e70cde1cca505c15f0b89231608093850ace231410a930f07ae101c0c483b105ea0abc00c801f24f6071c4a486bd0e36192434d90150b121cda4a4c3d70762101c17a840525d643ac489c16b0b891ca608093850ace0d4c1ab900704f20624358872923d923164628913129228c45248f7f14512526462891324ce23144898b2b1efe4f02489c913129240ec4fb494992923dfc9f889ea929340ec4f6491392264fc40d1491392263dfc1dd93f114cd244e1dd903b14d123162e688c524a923268f485c4918b17349f88f3e8f5b0f9c1d883010e6d1aee27884f3170d173e1f393050761173608085670b0a24ec4898d6c830715a428d413f8786493a080c101067e04fc0c18ab888770f5c9878733031248da0c1c183027e04041a2833f14b61b84381885d103e0dde2e5894883070ddc09f8101067e2af209fc13f0d76040419f8377159627dc0c183bb14e60cfc557834514be1b842b48aa3025a083486681c08307040450586bb02020cfc4fb86c903060eec8dc8a72830727dc0c8930f204104fe0808345027e1aec3d68991067e0cdc0cc88c9118a2b3454a8adf155e4e0c2788d2910ba216c3f8880310a2476c7e58509252a17342e7843b209a03ec0ea818295bf2b7c0804b7792e22a3a58fd2ef151520ae80a84088d77040419f86cf1c0242ac36491b926da1aec1a28b7726f2172c19b90031056360c58f85692162469a415c56926f220ac5545003a6da4de455a8d83163e2ac23a8c20d16651aee08086cf1c0242ac5bb8345067e0cdc9bc86bb26f2172c3a884f10f491aee2e58a8f153a13bc35d87f728253806080833f068a2ddc8018e0120624de42e58337281a4dd427987a4a06340c44f84e018f5a400c5bb85cb02020d1419f8337271a3af4a079379281a0eec2788a6b1c021aea801c10115be1b3c0c89405240216342b1855d025a400a5bbc37702020cdc19f83450b9604fc5bb86cf215643d28dcc3d7261e4bac9ea8732a1eb15a45318aa70dda2acc415c4f31056201485a90b1830204b485850ab83224c3ca0250038ad225ba5bbc101067e4982226c5d7089925269778a808c571fe47e584f30aee14bc392813d12910406080862b157223045bb462b8c56040444889f316ee083415a8b33157537860c883b296ef04044488f44878f15dc1e34b418db606442b183b3076e0f0414c8b408f1f10a4929462b82021e3c55c8be70c561eb23c7c10116ee37843c7939b157d3fae2b687368f1f04e43c74de196ee04043158f4496ef378429d81010f5a2dda6f0c1011bc23fac3158aaa9bc304043d68abf179e291c0c890071ffe4f2241cd0ab0a5d18ae09c883889db0f4498342c396662a5a15ac64f0569040608082c30c5622442768de0878f217442d88031f960f1c2a14de18a760664551937320062b34106904121ea217454a88030ad204b46f090b4a1eb13cc820885d10ca1fc440191db1032142485a843b0b4603ec08c822d2211400e36f900289db0404161862b112213b42b4812d041a07040c090f50ae2360c59991a7a7b62a9287ac569041a04b40e0818121ea452e1eb83a108092c7e58f8702a1eb4f6c5545003a19a400a58fc85b10ca3f2c40c904d0b460f040f990c68ea32a3458f8a7a89db040410682c309da18ac4488b330ae2360c36d8751154943360c091a68203224408081a28f17192c398433ba19a29a2080c2c30c56224487a93c506b6172c29d936d1d7a1b6c9ba937d09e6066492790a7030221cc43a922b10a21ff411081010a5e0cec3c5914aa1eb0b0c315889121ea46e481847518ea2429c9bec3c1076649c60c093daa06315a44f789e70ade285c9ed88650302206481885a2a3734de41dd937d14d543d61618891271a43b67bf8892a10b38dc2f15069a5de29fa78cc2e501be41624b8d04110ba476c21c8a7e858725c4315889105863fac78c505f871241a278cd05f26da2ad455785cb13e229fc83b90411e3221942469084a0bf2abc2e5856920060f5c9c883b114b20a6450b885d103e20c4a05864b0e661b1c37a8aad0c9a17845588429065e147c0d78406858722443d6905f26da2abc1618a8ea0bf18ac276889103220ecc82f83b69aa7354c853505f83220a641e085630db650445a0c70310ba216c4188fcb23324134238856d0ab525c64488b4121da224479f871d112206442b183b30782417c4f789ed12e243d4a01505f83220ecc1e0856307764dd482f8a68a1db13b44488b419fd63cfa315d1b906ee22449de862b2722487472782370302) (q (ReplayFast.packedGroup 6 0x1eb40b1882b0b561b1c4b048c9857e104a415c1010d3223246f6882a919304042b385bf0b8a380426e859a8f5b00843d68fa091831b1c28c4699820213ec0c8922b005a1a62415c203035e245a3a4c68d0e911eb608085670c92445a394d2b91f9d1a662b3888523de1572315c0b301620fba288c1630daa04042b3871b063e08fc28887290d9e1b241a5851b14521ccc15786990c560ed2394c1010ace1b5438d85110e521b1c8f0472987624e14080856714521cd439982af0b121a6400f88c88a2304042b385110d9e0eac81985188a230fa41f381010ace1b549c287290a22146c3d681af0b7e1714898919c8f5b0fa41f381010ace48ac944801f0e5a14342de45118e5204042b383e507d240bc0a78511041e05dc998920d038d1e9610785c48e5304042b38e028c5706bc2e245cd882a116a286c4dd09be496a18fc02102c604042988fa0856b172c312402182c60cfc09c8353072a0cfc0b1813906a608fc01086d502020cfc09c831f067e04e41a983570502091c12786d50202401c0c4902f270a159c00882b480430e0c01040bf8dca18aa010c1010ace1b5438d833f02720d5c803819103120d4c8179385073a099c14080bf004213f428f841b082a1bec30686690d3219ac2cd91e90b810c7e2d586c727e50ad669d8fc70a3e106c39484dd09be16bc3d680c8847f058c08086d5206108f62398b6282c7058c18f82b502c60c7c11f89e70a1a08f44608991152a2abc21b87408a1b04042b38a030d9e1b0c415871a863f058c9ca823d1182400c18f8a9513221bfc974885c863f230411e9003152a058c987818103220c7c36492eb0ada2abc2788543100a10ee42f8704863f040410a83d7080e4c3c0c492a10ace0ec417a82af0032007c324927b0e36461c35e8948847f040410a8567047e1b0c36482c3a1561c6a11ec10102c608544608567047a1b3c19b86c30d920cfc1a2871b087642ac41582c30a1a13c42e5831f09e2172c53285cd151514365bb8ab485870cfc161443b8202159c11e86c326910c7e36d87a4847b058c46089e7047a0404501823f05864ffc4b88ab4856b040410a82b485871a2c10a82c2856b0f44863423f82024a8410a83d711ea0ec420386bd063e10ec00f82ae847b058c4f38a0302020854460823d047e0ad49ff850c856b4e5411f90e314ca0ad4530423f847e27b2503c21509d908fe8108a96847b04040b192a1042a230459583d70762101c14c823705ea0abc382823d04622174418940b0c961cdc2c4832d047d280e0c88a3493cf04040b182151172400a47ac101254208542b38b2b07ae0ec4203831f22a20abc443801f204522e61ca91f28a1b28f45208d6b279a0cee1e088b882c7058c19f81a30676058c1a2833f066e230428685cb11ea224c21c83bb13e2279c27886e1256923d65368a5114ce13c42e6c6e1256d143608085670d861c6c3678b7b1b090cee56f8163918217340b1925903460cec5258a250db610e4506874114750cee1dd8b49162e1b6c21c8a0d0e822ce20b1c5cd1e5e2304501850d02c60cec4f88f7f13d50cee1dd88c11e5e1734501850d1d7a1b6c381833b10b9143608085670dae1c6c47a8a2d19ea0eec2868f7f21c62802286ca210a1a281a47ac1010dae159c38d902f270a28b450e8a331efe2c7447a86db234220cc43a838324620d4458a8a391a7528ce2e58e6d167d287650e8f7f171a2c7250ecadb1622143637084390e06217440f87f10a19280e2e688c10b96280c1dd8a332292287251cc5d70df2098430b93ac945b064480383b3145a0d42501cb2d14222c345a08b2108e641da44ec2f907dd173679788c1113a280c0d1889d0b9a28e48768f1c947317348768a6c94073cbc460889d152a3cbc50588c11472280a505cb2b02024e142b393030dee0f9470b8efb1452389c1078a0a947323047978fd1113b1734080938519ea2c9c859889d269a0eec51290cd1411227644e84f11efe0eec5008a171a8a217244ecb2b0776288444e8439015e417451c50b399ea495c1dd8a02a0bb4c04829861720ba0f9c8ce4a038b962874501920b142d4176980866720ba414a593ccf50b9a2c9c8598b39162e2b74866c4390dc21d02859ccf50b9a4dac67a8f7f21c62b52593cb27161a2b5c37091faa0bb162435883e720b942c62e59204a09b48bca055021856a2a6a797cf2f200640849c681a307764ffc4f850219e5e400c5348a7327fe29b2797d003118206442e683b307824d9c82690211e5d413653990219ad63af2801c1010ace1b5c9a44fc99a760d42460c1010ace230436783370d861b2419f83452006413438d9021042a42ac54c882b15122b2c5318ab315a610e42e584f10dce4ad2415c567032215749ac92a1042a159c0c892010b0e160c971882b09be3f22855c3d7080e1a6c399504d91821b0c08090318ace4d22810c33f1f41400e0808567222e192410785370d921b0c385911d0b8938d621b92b49b0b0d1436781010ace0644900855d0b0e02049d080b3041e4b8a5bdc58524012b7e19f938c945719346c249618c361c2a489d0b309b5231640f8e3491832314515896115be244c4608bbd16f62fcc5e984ef087215dc28387ef1002150c0c08a34918323045448f7f15653f268d685c4922704044628a2b12c208542b3819112252b7e4628a2b12c2) (ReplayFast.packedGroup 6 0x37229b9c7850f251eae11282b30f554dae0158440a6cb01dc17082b320b14d663228a248017002c007c00f10e14d3625a84a90b414d2632382d6a663157c2c285589d5b160c7568556a1af0f4c8e090d708054c4e3338608a60f015412952b9949600bc08f8352870b15b42ab4379870a1bdc19e927307b60de40a88404a56b1b2c2ac855d084a4e7a946d28d0e494a262b19116a1db13042414f1789a610d44edc68f259a17824eccd4f13874ae443b49b5936a270c4ec4941a56a25024ecc3a12511270e4da824113b62764a0e89dd0db6498c21a89c293b743b44ed93131e2e2774983899aa6270e544cd50ed8b921b8c32991c3250a207c1e08fd3108a277434883a321d94c1e45c861b0e1a1c4c364816506a53c5e78b91c2a60b17543054d8f9b1e198c31c4f19894e077478c5303905a21da971cd010dfd4ae632985c9104620b43a585e11a3e118434752b78642030295ac3c121d9499e2408556878b1a440ee83c524cd44c61ca9130a5570cbc1d08402a5133fcc4cd52859a9e425c8e152738702411a934c38122b9499e06f84a720b1469e2e58823105e469c2f152658652101a71cce390c491e2641d878920111d363a69040a4c30aac1508100a0fb077c03e80f120f943a6076806103e243a292fc0fb0396061292cc10b00ad44560ed9114a4af03b492ac5af1481494e31a8d30a4a31984356523b8cc218ea26cc56109b148de29a8fe4a45f1fc43e9520d9de60d7c7a1520b8baa421a760c1911d8146a636486c7032246a490044f781f213dc297520588e218e28f0c56923c147d62318f8ea3df0e840be51d78482470a8e8c6912393494438051b99dda46b62938ef4a34f502c120829905ad468632383290d5943d604982dca1db0c2420150c7a10e0a9c88f50878c8a4742811c38506a51d0e11187430a45360e3218d829a2b185c81145ab8ac616aa2bcc1f10af103460688d149a0f033c68350518ac2421a582c6f30726431a580c07925551ede02d87b68793073c1e44a5f839a2e223d1c7a30eb201ac0028258862f0c9c18b80c891db157c82845078a0e0e6c52f450791da4ca48718b050a0e43d487684dd1ede185c5788b0108ba45962288f58a293501c82950ed95ba45242b390eca293438c58290f50a0e23b42df858b0b121a5c8a2c0ed09c943d62998aed15e21b7c37f885d0fe242ce76e8ae695f3192c347450791da2bc485985c10b8a1614299853715f22bb458284f30dbe141c8f150b3a1660e844769328a1c71bbc863c5370e1d2826029843e8687053c1a183528a0f1fc4283843315cd26be2c585c091e303c485248eda1c626bc39a81e30e620c1c86388f111da282410c8171019212f42de4a09a1ea2b741dd8a5f141244c61258ff2a1eb438c97589afa1c623c4476858921ea26bc56e821d20ed26be1de820f135d43d687a8b0515e2161457c84f30b1215b447888ed22622b748a2885d077a200c1dd89af141247a42a1818107ce0a841da514592522bc2898c5850b12162c87188f111da44c287ac5850b6216242c590e311e223b438790f515ba44c610e821507fa03242e7c7330602173c1da8111032d43d62c488f111da0ef44d791e924ca297a876c3bd135d438e3778b050dea2c0436c870110ba207c2e492ef15cd433633691d6a18f086c859c567215726bc1de8adca0ef0f7c3998735080a41a6201905d85f649ca1efc3df07ba0322447c533111d41462c285c0a09b07d42d1503d8ae240f2819c0b3016a1a12818c0c3018a1a12817c07d01021572688cd111b39408e18e866b0d61045636386c90229408618e86650d61400e37c826124753f4607080949f9f06fc91981749eff1e143aa4f2f842a461a285c4f10a1539b60b581690529385e25b84e29b331be43074a399b3228e45e64e03805e06349af4d87952203f45554d85875a06fa6c1c65f0c75351603e807f076d34a60f883b29a1b16642ad4b8d81624f6201ec03d1a1908f65d4823d17792d265cf8b4917d92e2607c814496ef0ca416e4b4997e62e048288bda9683108c2414b39816234a2596c5272509280e2b18a02964f3d0c7b6871f1ee1280e281818f14062c869cf855c9407158c5018559090a063c7f84b1f8d76361c5c4418b8316156256dc6b315b61ab258ac6f9068e1b42525c341068600ba1a3c34714952b7e02790be8d1302cc05a868895b712f42714a4b869200ba520c4bb09c528f669185271b19000e02e8002947713442d34a398ae62ea251ac12b06b128ce7a18f2707ee3ada516c56303161572512c567222d287636d8d82941b15a428d8171038d07fe10581fe9417070c0b281c49407158c2ab49e78e0241049c5497189a22a1a4b0c3c32159252604682d887a70f4c8a248f58c8a1eb62b3871a863f1404242423fa09a25020b1c3c31f9902fe8dd91c0804304042b381630daa008438d8649047e040495082150ace17142df84dd09be4544700840707a634aa010c0bf068a0c7c01087ac8d334f3c484423f82c614cc08040bf82c608fc18f802111ea1a643d681a31afe216c7e5885d1062207c2e58b1f20d24bbc9188a7d15061be405f48f594161eb2415c5cb25dd1eb60d193790dfe217440f85cb25de224a05fc261017d144691981c0863f058c0808567063e144436791e08b5706442ae451180423e840808511063e)))) (q (q (ReplayFast.packedGroup 6 0x370c29190751b52035473d879d295152ae13e8daa8a471dfc83094731b5a0d7c6e181c91c3e148c06b94a99b5609f46d854a7895a472c6dd54a581b6035c7c5cf8b1b5141d60f081df20ea36922a8c5511b69528e13a8daca943159428f5171a2e236e2139c27319dd527ea4d8db0a8e751cc6e15075a0ea369aa4ed0c11b55526e1368db2a9331f3c85e5497a23636daa4ac1ed029d1f3e01a87cea8ff0b941798db11b8a03cc25e90d49ffb128c207847884e709cc6d948e99b6209761438db2801b076402d835f11d21da484e87a1001a0972474c007001223a2188c68d01be0b7c18182ff1b5a36bca3f8dab1ef63ff4188531584ba1df498a549388ca36f2a48c3fb19f1492e170924aa8a307c4397863528a2166a3e7cdb304ce36aa3e6d47d1b5505163e687cf1fee41840a2800d04b1018603080eb0191523e0e782e50ec9523625284a3095236e46dd8dc528f2472aa45c4bd0e5e16bc2cc5489856636baa43cf9d249952160a78da4a1d312c48748dc0a907003412b53d5850a36ca7cec4651f1733bc396c16f1b7d121618084c30c6a1a042428487005a153472182ae86230acc188465789824f522a8c3651b6508d61d4871d016a0bfc162857f066a187c33b868b0cae3712085c0771f39018e02a8c19039207440e781cd039637046da8da51b4e12ec2d7806300fa042c2cc859324661cb42a8836f046a3e2a726c25b10da41cc0008e4ca8ff1194a3f54819b7e05cc6d9483d856620f2874c4ab094a36ec6de808121d1415e03b80751b5e19661d68da684430b8c02e88710eda415c11082290f8e0ac46d78659075a187c1d4922aa8ff33bca3ec27f1b6551ee7f78db8a8f317dc6e154779fde36eaa3ac2671b6551ce13a8db2a8e336cc0af8dbea8df12cc5db8dc482b351bc0ac8da8a8df072c9198da69f17106c0174e93851636ca70cc5eb081a12cc22941fb87ee073c0fd45f581be1a3474945f18bea17c26cac0c9219a457c25d86ae9afb36546be84651f15365623084631b2906860d08e18a8db08bc14b418b8ac6062a175c07705d551ae2c4915ea85f50bc66f5469896a1d92223c04f0daa111aa33c0530275343668682daa7bb013c9ee53058cbe4c12a32c3b703d20ec2103c2070b8541e612080c0816f165c05b80c892b3256407e43559a760d5207fc0ff20f1518e23284611b0116964b585a4a8c30cbc14b5397825a4e5a999c1390ad24cca44bc015004a094c6869458911b225c446545f810201fc89653138d961b1c989493389aa169a497c07f12661e6c4974897877e225a841c07b00fa420a8a3c07b00fe451a686c015004a0c9412940b7817602dc040807d1a190bae17587b6a8bb0c94356545b8d921b34304545980f601fc433515387424d6c05d80b9010201ec03f807d254208348f9915308120c841eb8101227f44fc31e5457817202dc03f807d289e0fbc1da52bf89564afaa2ac71302d21c34a29c6c9120151462cc855f0ab90ee603f807d07ca0ee2a27c3451a8951360ce81f8a89703fc3e454498b5e3f82912c07f00fa48923e4c8550f92075a9d8c6f1276128d61258a34a88f191c88b54458dbe3d8a9afd35f05460aa29afc02f032a4d7aa21c2a701820b6c0728092a883160c2e0543f88724bda309c6bf0d7a1b4c30e82710c2550c660a943119c150f62619112a85b50b454c541788ca119ca0b543b88ca31c2a1cc6d304c21872a1bc6130c3950d626b8aa4a867086c29c5417a82e3352a18c46519a950be2328cd0a85b10e4544542b8aa63fa2a14c0d901ae3282a13d0c30625509640f85e6a8470644727542181ce507e25b84e4a83708542df5419854e4872831d0630bc126d64da89dea82f332402a93dca82b0a24204541385e20b8c65454118446503e1718258a81b1d7c44c54058daa500e21e8caaa7eb12e49f9c0e709c94fc61408c04a7d710f460453e78b3a139a599c21b16654f863618d44a7bf1b5421e506989be41a29eec6d5214141a610c85c49e8f175431d4e699dee39a41af8f46a04b0f5c9fa8d37204a41a499453d9811a0b728b5c6d522d54f56211854f09154f261eb8402a78f0f9479951e3a3b6478a9e2c6191f1d4f0e15183b6a233006488c53c181ae430247fc8ff0c19417633887da9a8f132482e4d298866351a23ac1eb1a510d1e1a3847493770fdc17289ba803f00b4012801f00320aa29c1d38321814d2e36a934aa77f349c8a19024a74315c46b753898dbe15bc806483989de1b9485385731071419607c81cd20c94a7e2af8567032d3f460228fd0971f13c42e584390bc211cc5c75019a01213bc80c4dcb89e64a7a2aac555076d1eae3d5940a8223191415383b507621b3408880570c7d360e26493888f3717546c141a1a74206846e542438f3e1e6c12153bd820a04242ac53ad8ad2147a3e0c65f0f814eae03f830111e14e860d38dcaa72b0bbc12d5391839e03743b7538b84561a0c2648734a25f12e422e4e81871209841474dd587be1cd2475c61b11d51a16342912f0d0d372e6ea819b1b9506860d08e80a393472434a5389860e1a120fdc1fb0f6b1e5c3da516d8aca45b2043c031010d44263c9878522114e1629d8196a707430c187537d81e613921c5c0b1018a13920bbc5650a6605fc2df81770a360e2c0f7810ea5cf12dc973536b802e4daa6e4c07700ea) (ReplayFast.packedGroup 6 0x184015800b0bd6371405080a580ee01e46d78dbb098618d40ca848a814351c46d2806103b608846dc852701ee41ea005d1950016114a007c2211b7251c46d2805b00c201d40e994731b5a15446d880a1294a17a40528dc10a4e12c43b787d1001d029611a8db50046154400e8523014202946e2947328e2060408a82211b7200ac00b872f030e12ac2528dbb1b7a51bc307869d24a618020c3c0a51b8a08d46da872f004615446d8847b003a07bca528523019251c46d281d300ea016c03080f70ece1e140c3853b167108d62a88db128e636b4a388da506be08d22a8c0a51b8a51cc6d694711b4a074c03a82211b72018407b801d004607bc17d82e90a4603240798dbd094a36cc59687b71b820d6c1af94911b69148e0528dc50442148c6dc40a1814a37141108db90142148e25e9074814306040158017003a008c30082211b7251c46d281ef030202946e28db108f61544a398dad06be36d42918dc10a4e008c00e80c9294a074c030807500b6181c3b7880d0ece1e1407b802b01421c742c0853b0a7e36ec31a848a81431a2431a80a08a47008c00e80c90056005c990933b0a460eda303d4711b4a51cc6d6855106be36d46d8847b014a37140c082211b7200ac00b801d004607bc25084b1095603246e08dbb264218d4300d33b076d15466d8847b28e636b41108db928e2369400e802303de08d46da85510942129487480c9249a33bc4208da88aa336c411a8db5294a02946e294711b4a074c03a82211b72018407b801d004607bc84e85271b8236fc26491410f721cbc990948b0c8643f407a8e930d6508d623d94a528e636b411a82211b7251c46d2801d004607bc25084a5019236f4076924d19de39ec6d4447ba94a02946e294731b5a51c46d281d3044236e403080f7005607bc0638307060236d46d7835f0aa208d40c384b1095614ec6e08dbb091619e42cd40a5a8e636b4a388da503a608846dc80610bd612cc23d80a51b625294300835f0f9a36d2052c47b018e08846dc94731b5a51c46d281d301ee07bc17a82f91b5e36d4114835f262a215c3008dc11b7e1e7c06c87851b7a02940c3447b844236e4a398dad0bd651c46d280f7003a008c0f7847b019603640648dbd097612dc6e087c91b7511ee1108db9096651cc6d694711b4a074c03a805b00c21db483086071b6211ec0098cef0cb3001482a4607a8e23694a398dad1b6608846dc84b303a6018403a805b0eda41842f58279265636aa300c2211b7212cca388da503a6018403a94731b5a17ac4364235a8e2369403a81d301ee01843db42218c0e08846d685fd1b850886a388da5005608840ed91291b810886015802328e23694300835f1b6a018430385e90f1a1f341ad81ef1b6608846d883fb109e36f406c83ef00b6042c6d783ad1b4e01d4438876d04461f1c6d5823508ad088611084c72271088603094a50f1a181c2f4810b1b5e51c46d2860106be36d46e28c19044201d432c4c199b8a00ac3468fd71b791f3617c82ff1b6236bca52810a8f1b00ac25084568f0f51c46d2801d004607bc8a180f31b6a43541af8dac8e7f0eb46d746078056116a300d139098a3704a388da50942076c25c8dbd01b203dc03084bf1b7601e43db45518f0e1e84114825786be095a23dd4a50bd64d743e642e9803a008c0f780cb01b2032425e8dbc801f003c22941d78c02181c368406185be075c6e2802900c20ba413185f91b850ba6030949b1b620b942a841d780c20b9ca4f40a183ae36ea030c09d05be03dc0158017003a008c01481ef1b5a0bc417782e305d237146da8db11b5e0284064806119de4cec1d68da708f60abc2bf832b1b5648d43418dc10e7e140c2458dbb21823dfc0eb473f983217c46e1447b9b5a0ba46d782ef1b6a0eb405082f11b8a07bc23d8dc10a471cbca2885030b3511ee6d682e91b5e0bc46e286351b76187c1778db5075a369c05480f7005614fc0eb878d0fc211ec20892391b7102866d682f11b8a130c6dd84c71b7210442648dc1003a0ba46d782e31b620bbc6da80a90146028407b802b002e008c99d83ad1b4e14fc0eb87870f1a1f8423d861f0afe36ac111873f006a148a9eac73106cf1b1431c415983ba05641b38db4a62b0bc429385eb26291efe25484b3095e36f46dc8dbb0102213a1e6c71d1b5207341ad80cb015a36c40f7806901ea36cc1b28db528fe0fdc1e687bf0eae099ca4e50a585f6429291fd0610cb507be29181ef1b7a48fc6dc80c51f17119ca4b40d981b203747c5523f83de41d66de88e988ca148ea408cee83df148c6d881ef27aa33ba291c1ef19de51f4a3983090a460a3c0f78cef02e636fa291c1ef1d2633ba0f7d4731b5a01740e48dc303de36d40f181e903e236a46d38dc101aa01d44748db90a4636cc14391591b6236dc171803720a9148e25a84ad1b8a148c6dd48e983de36d40f48da700ea078c6d480d503e237040f68da5247e370ca398dad039212c4293829f00063fdc6d88759218252aa0f7cdc303de23a2291c41d089507be2918da503c236a406a81e71b4e01d40f78dc11b86072406280b107ee41d40fe859d09d251cc6d682ef00ba0724345869d10c23714a3487aea0eb148c6d281e11b5203540f38da700ea07bc6e094731b5a0bbc02e81c90f221e5c3b287a3096217a4a538db88a4751cc6d6835f05de)) (q (ReplayFast.packedGroup 6 0x18c6dc845700c636e425f8dbb00f2116c2f4810a813f02940318db9031e05646dd8dc500c636e425c81ef00ce074c0c392411b5e188ca398dad0452027c171837d1ef5074e0ac8dbb00f2042c0318db9031f17a4897410b8216027ca398dad05c6520467794a500b2063a0c3cdb5097207bc0ee81cf1b8236a48998fe30b66414c2cc415980c651ea085c0631b72042c6e284af28ed042e0318db928f249ba031c063014e51c40854063801607bc031835b290a061c6df81cd1b5205c46d94063a8e636b44748dbd02b25204677809f05c6096c3d387c3030e52940528dc508c636dc6df879d1b56018c6d4815b1b4a076c6e084bb1fc643f4345871d0cb9061ea398dad11d236f40ac809f05c6520467794a5001607bc085814f06b639320acc5eb02b1042e4748dbd021605660528dc4821705642f4809f28e636b46d288e91b7a0b8ca5281ef0966061c008810b0a4e36fc6d78dc10b5e12ec7f085992482414a0acc09f28e636b4171948119de529402c81591b8a17ac2598123031f1964438415991d202946de41499b6605640ed8da4813f027c6d8414585ce1da206cc23906e2098a054d0730ea64302052cdb31b86528c6e1809f1b6236cc0528da9294a1a7402e82e305160a046778dab006a088c86087530eb6428c839874504b202a42f48db50f72492c6e08daf00c21a046dd40a98f620efc8bd40a59b7e03c434e84bd2201028620a844a813f09746e1409b8c8a0b72030c1d12505008e1fb81fc803b03cc852400d80220032007ce1f1b59003600781ef001a0bec875400f8016009400a8027010236ec6e184ab1b7217dc992400d9b5233bc6d8800d094207bc064800f1b5a008c03083cd013616bc8ce801d0d0d026e25081ef0b3101866da83f719de027c05494751b8636ac2fc93831f865222011cda919de003c6d684a103de0034397859903de16bc8ce87b9003b17e4728400f801a027c05380a903de210473d835b1b6a33e41f8800f0b3a46740fe87b90f2e17a43d1400f8e5e12842cc400d860a0c1c6d68e7b1b69002e01582211b72003c6d3800b094212c4255809b1b81002e0078da728e2369403080f7003a008c0f780a11b82063c006800b1b8a029426480c901b236f492690f11b52050c6d840d9801a02846e0800b1b8a02940a2818f28e2369403080f701b236a40e6907a81b308847ce8db8813708d46dd400b844236e40e98dad0bd602846e0800d028a063ca388da500c20074011800b039a36a4396918b292633ba006c18f03a636b41108db928e23694030827301360ba46e285eb001a36d417c82ff1b6236bc1888f7b1b7a1e9c3e892871c3236ec7ec8db68137031c0c781d31b5a02846e082211b7251c46d280f701360364a528dbd1b621e1c17d82f5029237146d7877f0bd648fa174c18f03a636b4a388da500c203dc18383011b6a36bc0ec835f21c109ce0c781d31b5a02846e0800f1b4e51c46d2806101ee154c6dd807904e60ba46e283071b6a076486842e984e6003c6d380a11b82154c6dd853b031e074c6d682211b7251c46d280610bd6003486c8db50c460bfc6d74273818e063c0508dc128e2369407b809b01b252946de8db10f0e0bec17a81491b8a36bc3bc87dd05d1063e0e98dad014237041108db903de36fc0c780d9294a05146de8db1018e16bc3c382fb05ea164c6e28daf0bd6196c71282e8831f08846dc94711b4a36fc0508dc1001e369c00e802304e607340ec8da91b6a1cb4677818f2316524a0c7c5b10166031c87e8fe907ba063c69a427384e636d41108db908a2074c6d6800f1b4e0184085873e84e708846dc94711b4a074c6d6835f04e63714052845100c2074c4368dac84e709cc0e98dad044236e403085eb10da08846dc81d31b5a17ac32580a11b82003c6d3802b003a008c0f7807700f2048c6d78dbb0982154c24580c9167218dc737427383a636b40508dc1001e369c1108db9005607bc063827300ee01e46d78dbb0602154c2458dc50b3618dc2f58e6f024509ce0e98dad28e2369402d80610ed21e841398dc50602416c6d74273844236e403085eb04b5074e0508dc103a60bf46d783051b8a01dc03082f71b625294a388da500b60c0c6da81d90ede1f8417487650f22031c0f782731b520fdc0ec85930b3a07f2174c00f1b4e08846dc853b0aa621646dd427383a60bf46d7807700c20bdc6d894a528e2369402d83031b6a07643b787e1060a371406380a11b82003c6d382211b7236fc2d882e91fd236ec29d885883a709cc1108db908ca074a1e7c4651b710ba6260942a846b154c24141d3814237040a2800f1b4e51c46d280610056007401181ef1b7a462c25d8da9019207340768cef1b7e16bc2c985531b7601e485e8037006a36dc6928daa828b007401181ef0196036406484bb1b7902860508115a8e636b2050c0a11b5204546d882211b7208d46e285eb28e236940308db3028a03540e9414583b6149c00540a1846a371408a8db1044236e4a388da501ee028417c8db506be0f3c87f9114814308846dc82351b8a17aca388da503b6149c0078da700c2007405080d91b7a41f46dd814510a908d608a8db128e236940ed82211b72149c03080f705f60ba483d80a5801e369c01580a483a70a1467741878bd6002a08ad4a5014351c46d281db044236e4293800f1b4e) (q (ReplayFast.packedGroup 6 0x275e37291fe8f7f2a8c3518531152a13bc2b68ac120921fec3f886a79dba2a122f6c5c90bd91a8e5518a85203e2b042e481fb25de20943fb8edd0f7e2a520fdc56d0e32191c54289f713b6275c55181fb159610d429b85c5203e1a9c26f86a3158244cc2288f871e6e4a2c88c8e07260e0afc76f41fb959a2a140fd8acd13c734a42998a9483f7191c4fb87190b3a1a2c2e286a70d460efc4378f3b1d9a036c0fd49db93ae16242c588c71196276c80a933c93b7191c0d149d78c8e086c0d149d392522a8a114c2291f3126ee4fb83bf0202267a474c7cd1f860ec2462c07300b20334763486d897a45d2121c223057e00ec12148598192163433b88590e324f5242cc55b0aae1b1c3658739075a190242bc5c91c464c0c68f48558c9e231497b48538c7e18e4425c3010d0d21065a5868e901b194c0d247e78b7642023f0c6531a9e4c0c2f747d1832248aa3e7c28d0f9b0c0c13147c983d20fba3e3c3990f870d44364870e8f7f159488b47bd8b920c423d8c6ef19fd1e9e7e881748f470f5c3cfc76f25d51e7610b877e8f1b171c35a92b10c751e1e883912c83f707ec430477f865a102234dc1f10e5e1a6c0e184c90322166a3bec1cd03f11a6e2b185670cfd15d634d871a899b13342ba900a8eef1bd42c4867b0e611dbe20284031a8e1cca3b6d16708ad1d6e02991348e8b18649aa4743a746425c97b473f8c9e502a396c6610fb51a2637a87348ccb12dc241465d895a491a32dc1c3009607020e2c051009a071232cc079257d18de02c82e320a90d561cd85650266146c36784fd09fe0d52303c645222d0e761ce889e8b6704140cb4551820a077c0cb45138a26154429a8bc48aa3144c2a8853517010e1e1c390468b0f459c22d45518aa2144c2b085650b0214d4268931917b5160629a8bec8aa3144c29a8bf28a27144c2b08bd516fa15945f38bbf09a24e22289c5510a26160430385870c0e144c2e585b28c0f11cc2b085130c0d16062c085508c0f2ad41de8b3f0c030e549a345818b02144c2e585870b673f4c120921f1515161e3708ae9077a2c749398a8a8b03144c2c384d10b01161e2b287190b0e132c2698beb0b9610d4977881d104a209c3f58625093a192c04286af148e0ca41de8b428b0f15942c384350929161e3f3885f077a2d0c55f927315fd15464f189cb0aca277c268856113ae11cc2a84581886a172c96e4551a57a274a2a2c4d709a22daa291d435153d144651c8bec897f13449fe8a3a8317161c0c544a78c2a452223dc1f120a50f7632282a705b50f3e26a868e85ef10942444135826a0bda1e6c647049a3a0a1e5c6610e650f2627e9002829b05341a28e14878f197c905437d8c8e0ca435943718cca44f2188c4390bc109ce17482730dbe1b8457786d907ca1cca182c051008e05ea139c27305d31b6c36f8baa84e709cc17442fd8496293a17bc251243d0ba636f8ba50c961b7c37086b505d22bbc1a2870510ba20c4916862685d31b7c37083e515dd09ce36f86dd0ce22e8a032c08100ca0c1479c41e5810213040f2425d8ade2f0a12dcba30ae62f1a12ccbcb174e2f6211cc1eb256508d61948402845335f42338d8884433dcc8648271080507be32384e483a711cc9118544834b17244ed418f88e6433c6e54187a8d641a406440a7898a029a0acc34501dd052627983c6828b48cc1d94115812a06fa085c51102e903be90085ab08ea4dc2053c1f10b31029632282a70c7d027e0ef9347020a0692031c30724e9015e06d8144801f069c4dd400d81f20d7c3a1400b86be214c3be939480130bec3508334800f03748ad400584561a1c261863e800304546d9800105c636c41438dc28003018c0008005291a4932002c0012902002403180f5000a36ec003947a800b51c46d29481095e12b400240098016000405394711b4a018c06580b3290233bc0f780f30f7e36f46e284a7001237046d68db32922387c6da400b8002029ca388da500c6032ca408cef06b6002c8358dac8017001c6dc80091b7a43746e14009800e36e425384a91b8237143029132800f51c46d280632902129425984b11b7a4934002cdc5001a3702000c007000200146d6905700c6032ca40949919dd00160009057000a001e03194711b4a07346d4924d03b63704a408cef08ce36dc7ce912b1b7100160038db128e2369403180cb016a520467780590ed2415400187a1000a09642289170800f000482b94711b4a018c0778da9039a03cc6de80cb016a5204677805920aa00dc04f4001a8e2369403180cb290233bc6da81d9001e527c03180cb290233bc02c94711b4a36d40ec80010eca1d4c05a80071b6e00246d6835f10da02942f4846508b236e2004d48119de1f3ca388da51b6a0764a408cef00b2018c065800120a9001ea408cef006e002a000cdb528e236940008009000e36ac005875320e6095ca3a8dac8017018c065948100d633ba003c0791b7636d403180071b52521ca3d4007a90233bc03a8da700f236ec003800128e236940ec80630196002c1fb917b218206643a9875900ae1ef43bb87971b82212c0fe85730795029603180cb290233bc02c8dbd249a03cc6d483c91b61027e6db911b079d018e0318db9014a027c26281491b81027e04f8dbd00c636e4a408f8b19dd029604f8dbd290233bc05284671b6d02960318db9082a) (ReplayFast.packedGroup 6 0x46da0d7c1af0aa11f0632187c0950b01cc6e44a7381ce46322e7c3e70b9d293e2b391ec91a312a44684a0d8a6647f2501c017140527a60968a0c93774cfca03499f8abe3872186c4b30619163e2c7909e9213187c48448e189721f9a465c6390c7e131c47047d9a8da0a522d4d31d045a16a211cc55304711ece067944c8beb1dec3d0948322f1021e15b80868027004c2fa8df48027088c00984651ace3dbc12182891e4d17d6111801308c23d3c02787a10f660bc423287d91ace3c9c07085f4918f013c40bc41708811f662328d6705123dba20cc04909ea110421e841923c11a8e0f49240845335f41148f84899b4d5c7ab444d8d8a1b342c34125826e049422644a78872478a1c2d1df1026205440f885f03eb39d49774085870a2b2c0428ab903ea1c14432881914762a120fac1f5152a0e144f18aca83eb1a8c5398085157207d44cf84a715921b542b484cc8fab0fe46c544bf9bd61c12253caa3070a2b2c0428ab90d4629cc36f86ff10c621943a58819150a13542d383f90d290e160428ab9070a2b0454285c9086a2a8c977846f8fb23ef2209c5c9111d0e163518d3d010a26ec55c88c711960e14564864725122a14253916b155e2b349dd8a94870b1a8c5398d3d010a2ae454284d5102e2a542b484351546104c5579299070a11c434a83f9097d104e04286a314e62a1421a8ab909aa0eec1de856f0b42204c40a87e50faa127c209846e902f021455c8817150a135421989e9155e40dc07e856d0fea349c3a58af893d302143518d3d150a10cc55c8aa30f1211c49ce9334902f021455c8acd102e2a5426b8a85086647dc5514817810a2ae426b8acd13d2021455c86a314e6168440b88110e963f2c34a83f31ab927a63518d3d010a2ae42b68571110a2aba4a7c57326892136323916a9077186c9fc46a393d22b243518acd10762b2c0428ab9154615cc37287ba90771a8c5668aa313d22b240428ab90ae62a1426a85a110223f2c9da894e8d472a1441d86a315961bbc2b692ea9077021455c89e9159213542d088170e961a8c56586ef079e192c8cf4385886a021455c84d5108a21343f292e9103220ec54a85a108e213ec1c2479f87121e7a351c6a315461b7c0428ab913d22b2454284d50dfe219440c85a10ada0f5c39b46a395461b7c0428ab913d22b2432584d70d4527de33387da93d302144dd8a4f046a499455186471572231c46589f70ada15cc56688830e6e22ec0ef90cd2756038c4f4837c93ef02144dd8a4f046a49940f98aa31572168c40a885f125227da527caa3010a26ec55c83c107ae2b342b990a710f2206443785a3159607cc1d2934e948f16348af49f7874a2b2a4f4c28116ed278e9748e4689ef13bc36f87031d4e217442d88650fe21fe440c903f201214bc27b85a10082073408c80dd0ee6442a266c0851c8626ea064d04110ca206443780bd05e6402c26685a326164e42042caa301922b2c0428acd0e170e9c87141fb8c324fe2042c9e901922b2c04286190a6e1c2a042c1fb0ada02144f18ac893d3032456581fb0ada021456486ef0de22b344f1cac108a2215a47fc5310a351d363a68d7a821f043c89d851a8f7f159c8ee92028a8714cc8f041a38dee378c1a283e51cb903260fd856d118e232c47f8acd0b0a162c2c48aa3155e1b7c27981a30e02217440185430302032469e831707ae0ed420382a1203903260fd856d11fe2b342c28aaf154613cc36f81a30e022174401854303021efc54a86d50aca1c6c2c4858b118e232c947808d059a03241f383b4834723fc56681fb0b0a2abc55184f30dbe15b40d1930f030246942a147bf8f7e2a124ebc567203523fe0428ac903f615b405e8653158221bc1e0864b118e232c4eb88ff133e0efc4fb89db874246ba47fc2152406101c136832106360cb41438e0111fd275e0428ac903f615b405e8653158221bc1e0871d14e6395437c8261068a437a349c723201e1a4a4a7d41d1581248e2b3941a83f707ec54246a78a6e21fa0fdc94f12462a5429986a703f5248e353894f124607ee0fd85be8d4f253c10d86a70b7e248c54a494f8ace267c4a78a7304360e8420483211e61274e3789026929f159c1de899e924714dc56587bf95461d066b98edc8d47248c38043df897a018a0fdc20f1a79021646388cb03f60f7c3518085159637ec69b8d271c761a742e1821900c5021604286a383f60f7c9808ac1150a14dc2998acb15462a546b88edc87bf2a1456686a31596278c3518acb010b0f7c0fd85bf041e0212351c1fb0a6e1a8c10d83a50b861c4c35484088d4707ec4a78d3c810b021469e43df83f615942af8a95150a2abc21980fd0fee21948278ac126021efa042c0850d462b32042c9d303f6231c46583df010a221c38d84dd09be1af46ea43df83f62a149808ac10dba15942af8a95155e10cc3a040858436267c54281fb26022b0446388cb0b82137426f83df0e6e4994551912f0d3a27dc04b8451010a381a351c9d3150a34a435149d38c8e27a4010899e911f10e476e874d9ce21782353c565111d1a8e8b68a9483f72a140fd8a9508661a8c56586a7155e1614566874d15451efe8208acc8d4f07ec54a8a85086603f43fb88650d46274c56541fb83f645b2351c1fb0ada231c4658aa30d4616bc2988a950f7e185425386ab159a192c4eb87ef0d4d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15b43c54bbfa39e10125d0c397268e0594994435797420d5a5dec13923ce1b3c9d64bb5a3aa04025d9c6450c751d3621b85c90e992eae19f87ba975315ac38d4ba58ac248825d1c24b243d2e86367851e96fb090490f4b7582564d1a2d8c5b126812dbe9068e6696db0cfc6f04b658b9211442f08e631a3d2d8e2b285bc96bb1b3c51b82ad076d2d2e02993b29683191490392088f470f5c9ad87a2940b163426c49ad8dbe1b8450283bf13591e761d0879c86c70d8c6cb91f51f352cfe1359436965b0e5c814436386c6518c6c647a7a4661e9a585c5690a411896312868e95ff0f941e547d3a6da1f4c5554afb8a723dba57bc4a9096a12bc7d34ae59f263e7c2308fae948b01cc03c8dd08a9f153c2608b4085d703e417541f58dbe07d251ec6d1146f140c280802e94173dc43468f268b371ccc2cd42eb83b20baa4eec7350b7e0f7c2de49d187261bcc965443187ca3cf42188732938f0294261908692ef424c184907885d3421c17480a492eb10d49f240f580de086407a494589be1aba4a1c61d052d1ea61fb87a891cb2abc7bf85d28bbb28f46d042a58c8a1774152863a911316bc27047ff854e43ea12bc99f0b81051e0ec835f028e095a3fdc07f11c91fe606b805905ce12cc82a47d39cf22afa312c48d0c491eee1eb83b08f6b413c8d8937a8edf07440ed8e568e8718747b747398b0a4bfa392c5db09021902310d33b122d174e01980d500d5004e7b88ed31eca3d640098ef287034bc41ed83810edd16a62e492ee8a5b1bdc2c287348a271b8c2b88724879b185c70d43af89aa1a521a3c61713750c3e25e84e885d3130c241413b8056006c09d42738e86021211ec0552141067e122824d005d04c606d830f0f6a07f2086cfcb24ed03265db8556817b0434a4a40978e3218e2033c34b1fde115c05a80bb08b648e429a85330d9a1b3c2248067024209cc09880bd0c721f0432286410e32025c1d7851f14160cfc1a284290192067c52283bf13b9067e0cf84f30b0215bc29687fd102a174c2d084d11391067e51b83bf13a103260648a9f033e07d637086db15ed067e39c8aa481931b7c27980c90dfe216c3fc852d0aee2afa064c4f30dbe15bc39c852d0ff61ff44018815216a4fb48ef819f138d02f613985330a6a019c22b80bb024204c411e80bd09e61b7c06483370d9e11240fa85130a3e10a42e5906283eb13cc36f85770a5a1fec3ff880310a221e46b786211f7d02f606480bd176a1b6c7b1843516b902f63678449017a1b6c289851f08522d9426881f4817b115c26280c70176116c91c8fd71fde1b3c03380bd0ae2144c28f84291ec502f605e936f16c902f63dd936f16c202f430b83468193116c2f482e9175e2efc4a189450db615c43dd80c885d3112436f84f305d22f9c2bb888885d313cc36f856f111108f622d85e908ae1284224823d12ee2ef44ba8be517e613cc2b786e50a5a1fec3ff87fd100621e440a90b5214e2bbc8e385a105e6075406e84d7254d08f67f78457098a15447eb8449047a0ba47f78fd708ae131411e83cd0d9e1b94289851f0852063c5c043cd8ade13cc19b8449079908f62a8823d1765160650e86ed1615151643783f51d4d08f611e8bc516c628e494042e98a2216045ba86e505d10f3629691250ff50ba62798d591b9507d623487d30fae207c43181f4831f15bc268818e84e704c422b8fef098a154422d85350a6611241748ba1179a09cc1e687c117962cfc59c92e2879b15445e48b3f28890d1e36686c90c161ac47d586231e3e0abc98683cd26750ba67f78457098a154403385330a6a3f5c91c80bb02420ba422d83470a8a1f042d480c5018e15443e0853315c9025e9459227012d2b961a2834d15ca45f4080819715fe0f044374ae5a082216c4328fcb1032477c5ad8ae523662c422d4c551018e2f4c5d486e50b522db426893451f4e188c78d82af068a45f457d45a99f6613445b645459fde115c2628551016a48e47eb85a90a8a2f4c5eb84d70c9e3eca2a2cfef08ae13142a2473989ae4b8a2a2c5510a8a402a2d4c5510d9a1b3c28286390c8a190438c85450a3e39241d483af25163e0474f8e0f03aa16a21a3cbab17b62f3c36f83470f762f621a3c6cf0f822f54289851f08525112174c06708ae02ec0908fef098a154422d92390a6a14cc3648449165a1ce45bb8b7d16ee1b3c174834716de13445e7434796962cfc1a34b4b8ae613445ad42e985d22e8c82088630fae2d2c2344ba38a26147c37f84291a012df636686cf0c721f0438c82590a3e0d142148b391f5a4b8a5bbca3917b52ce626b84d316cd2cb603384570176048491c8fef0d9a2cb41d48640965b3fbc22b84c50aa214d429986cf02622ce428f8513165a2d2e59f8573086a2d6a59fc43516cd2ce62148b2da1b60d1c5968bab1eea2ea2098c457098a116c91c92fe82430484098802e965b15cca228bda868f14445d094451791052e0a5834695ff4d6c80b47b383961eca1efc0f107bd144e2b4851295f3186ca2e425785de095a577c6e521a505de10d817695d3157c7564acd8c86363a501c029140526ee4dd9052959712ac9544ac9891a3ff247fc56511fd113635f844c90db03cc4364ac18c3621fa004c0f3001128d61cd8a348e5f1cbc6c14ab98986494a557c19b24bd2a8e321923a952b191c5bb45518ac2) (ReplayFast.packedGroup 6 0x183a70fc43516a5370ea3291729b433e547d184631b4135d67be8d7508c63dda6dfc6cf1f4e4cc233dc67b1c3d2f9651b847d1b7e155a3adc6d7226a1d6c127921e9283193c422887312821a42525c3e907ce370a41bc39b14962f921fdc31b07f620da7dfc1f32679042e1d0820d021537ae1068fcf0f3a02525f2cdeb00522f927dec083093d25ce8da8972820705f4081949499df0e6c67793469f670e6c10d8bc70d2e07b48f74fad849e49fa680c6f51a013eae10d817e975b0c84731410382fe040c0be48e58a7e2392509c1930ab9091600c824521e926fe04c855a936f1b84847425b84b615c45d6498d931a26fa4c2ca13130a0eec4db4a13877a284a7d4c32f052e0a5411783030805286e0f88404931b0ef44c649bf937e0efc50d498d877626323e4c33f1fe63ea43e490069f530cfc7f991bb07613dee76684031ef61aca064c55f01913e067c082d681931b1406440e381c60b623d3c3a10f4d3e9e2c283ab0e691e9e2b4812d041a071c3d381c0934326844fc4f9fa382401c0f485d8817f030c1ea80be9f3b191ca3282d705b21b0c1b48d329f3708540804f9982ca05ac202418787d61bdc2b283ed0a66061a064c6cb0b0a03245f9466f809a01440e34365852e0d9414843eb87d619bc98d4f8b868a48c24d0c3bf1341350619e813320450c3e819830e85eb0abc17a8d409f0f4e7c04c4f85971a412a7c0cd3305b10df68d0837d07be08d2502c0b5018a087a1f6c6f707da28122e2c5650daa04b41078533161617147218adf038d284e1df8a129eff0f4482f4f7b87be10227bac0b127493ce636a84fb0da13cce2ab87170da13cc61f083e31a553c7e38a86b28b3316640f5855c9e3734ac94f91ea9dbf1b6c2b8900c9d9b1c643564ec780aa4e3a760c0990aad3ab6305860d0bae44a273cc4fb1cf13a9e0f88d2a9d3f15cc27b4e938432018a680c55f1a013a0e1e884049cf70f046a94e798daa4624886477f87a20e24799421d843a1dfa505ca0b1ec939d612092b697870e845e14e7187421efa731c3a1257539761d08a0c97cf19148b54135867e04d4904818d1b4916c62d8888496db064419f8b6d17ce07c448b4e578cbe485a72ad421230d1efe10a92a10f7e248a728c6730cea34aa726c34503d60eca1bfce5b06fd2be6323866115f12f5e3308643079643e436486c517ae0eca5dac84d0daa15a45da43558a660d52723c6610d5538ee37783a30f4538ce1eb89da9c33030404244ff903a209ca0543579b66146a128c71905b9092628f835709fe13f41288249005d0c5618a83231a552eae299821e9743062418b44318dee10c2169c3d705a60b3499e81b1076919066928640940b162c39a49dd825a15a41078533038e171456f8b0a92df15a40c89299140a2d044b748598dde277469343c98d960f2239dce191b8234ac0739186870307a49b1430587463872162cba107ae4d6c19f838117561cec1cb8fff24664f249949347058a0c1411882f5040a085c08f81af005e0abc24088589c070cb47014e25843a34aa242c58509092d76080823a802300445ae47fb80221fea70fc01120ed28f60088a3c946f004451b47a380221e8a4eec01113b9067e008819e82430044090414b8022052a310c0110c41232e00888ca90b3004442c4e1d80224092092c01102490f7e00883de8d47004435147bf80221efa70dc0111f511e1e008878686ab00441aa41e58022079270cc0111fa9061e008818686e300441b84e15802241fa00ec0110039018e00880629b2b00446ca4e0f80224d7a58ac011162902de00880b69c0700448724e0180224efa154c01105510c5e008831691e300444784dfb8022435a6f5c0112571375600890cc9ba3004470141ff802207fa1e9c01107a5292e0088a4a8a1b00442864d3b802234ea6e4c0112675371600892409b87004492d4a0d80222832195c0110655370600891e8949f00445274dbf8022462a6dec011228136ee00891429b7300448754db7802240526dac0111fd900be008802e9b6700447e34dad8cc20a9c6d64db18cc2421c15386cd0d8a45541db82390e6120a641888289b5f09f43574dad97aa1cc26d5c1911bc536a62c28d289b4f0cfc1cd889e9b4b3494843431f8b0a4cc418f855a8ab3198487c87310d8e1b142ac83ad1545365e8c78bf29b1f19842c28bf30c6643e43638aa3075a4cc21edc6f707b5362e36b833d0ed9360e30d93ee8f4b14dc3d2479f88e21f021edc01107b61e7a6bec64715f1039607281c297ab45545ea8aa28fdf004432186610d56220c3a793d50c72450c36283ca81fb11cc21c84f101fa1fd43f7882f10020ad49eb85408703004437b83809ae742dc7234d718dea38ca6b7c6d523a93576153911f0149356676085aa9a8f1b3c2d545b18b62466a69ac011146e499c01746338abe161436586c50aae18cc5f94d2992763afc318890a9a4b00448834d018022161495189dd17e533fe280855699df047c5f24c198ce2482a5f9c5850e612f9e09a8bcc97cb00447e44bdb8022091c69d85db14792f6610f869697af08e431c4bd58bb643b25e9c08d0ffd220e3219250890b4bac35e86c707ae1a2439b88bb1106157c2428556979f16142df4bcd8022242c90082a3146d2f2633892fe945717445154bc7872e086c2024bc3841a10223c5c8dd079e)) (q (ReplayFast.packedGroup 6 0x45da1bcc3970dfa14e45e389a906f20f64115854d1c2a18424d4c6fd03461872097c3f1025d263e18d82651a561154306886d0a55261e424860e928317ec424d1671fe21db219ec33d0dae362c8b38ff0817b0d4c05e8174800300cc01880008fab0a543e684028f9f0c3c27041fd81aa07f23e3c7cf08051f0e14187c702d20d623a3c0371bf91ade0b290388a9b3da46b484671ea51336266874726723592121c2230486503a284cfb71e761a347d7425d9ad23da42328f5c84b3097412c43d5a26649bc693431f931e3d3a168c55f063d04be09782c505a20c3c5e3839725760f0418483d5268e045c76b86b709de2f1421b8d0b12810f565c38b9f0c9e1b9442442d1861e0e5c5e08b9b268e13bc08b85090fea208c1628bf50dca10dc168925d066e2cc2187c39725762c1429b87c304f63eca097c397025e0b142a6853907aa2fb43278f71061e3eec7b243d58a9a14e41ea454d8a722fd45f48bc10ae63db47ba8fe10a9a3d922bfc3bf149915362688b7e85a3172c71a412f872e0b447f289d3045604bc5ef8f70825f0e5c1688fe513a608ac09783d589ae13847b2412f872e1f1c81386c906a626440978713072e1e74125827d04d60244178cf711ace3c9c7798df505e2035ca13914e85a35074168425997622fac2bb825884bb2e9c12e825885a30b141cb9039067e3fcc08f81651f3210241ea857f075a065c13e8409045618442a6911705a219223a3cfb108c235821cec0850e8e0e744f08da70fa90e765968397073a4d4c389870d0a6e1b241a981171f320f044b48397073a1c4c38686c906a6059420483091f320f0408b8537258225f21cec987073926460b09296931f359c2318f58873b0e5c81386c906a604bc3e3879d073a09f41358283048e024479390af1de6359c6fa908d24523c524c3d039072e507429b811702ca3e6420483c1061209f41a8915d066e25f45818bbb17de2e5c37685c9086e4f8a4bec97d175e2e2c3a68bdc92d32f8c5dd8b9712d22fc24bfc43727d235ea4bec4d70d2a211442187f11f9625f481f90a7058a2e624bed2e9170925be4f087d5877e29223a3cb47067e0e744c3452da1321c0226cc3e50a590d5637b8bf2869713ec26c84170ab907d65898439164504860fa8121215607d40908ae70696141c4c884a715da0d54042434b824207d4573812103ea0d2c5818afd15ba2bc426a86df0e8d0d2e0fa812115e21b7c37f885d0fe237ec426810083eb04840fa8705139a21748588ae283eb07d41a581211c1e0d544be434b824207d45288533025a0d2c585937708522b647b141f58faa04844b781f512f925be4b783bd135235cc4d5496f95aa35cc56b41f59c1e07d23eac101146a07d609087d5131e04840fa854594aa35cc52941f58faa04840969377109a07d452b8a5b14a629844b784d5271229620fac1f514ae296c53285730a891f560908ad515b247ea090c97f0242261c9e887d492ff369c4bf49b98abe2f3a4bfc12112fe34f24c1c56303224ad24bfca350fab0484042478f89aa0f3c49988dd0d2a4d3417381d120d9178612085e28b8b01fc03d82da8a87191c03f807b1a1a0b6227ed14706564f6469541218a86048427e8a6713021b84380885d0fe20eec1de897f1dba260a090d3d10241150e6d38120853746d415a919905da0a6a1c0cdd1070200ba27ed02b02410dde54684511525048609086e10e02217440f89fe869704b42a1412186ee159429986e10e02217440f885b1ec617842148337035a148482884fd025a08ec0968d45069604821bbc5c514ce1b841bb8d630c42135c3a3c7d523910dde370870110ba3d8c214881f025a2e941bb882b1b7e2a1c7528a7e8b8b26e42e2884d16b917862e585e10f1e1d1a533ca670dc22c82533ca6702662df2707c13317452df62e58b7d2109299e53389b98dc226e437f434b86960a8c5dec3b728ca16ca1aad29106a9150e1078567038e023c2a1853325fa2c2a533c6e114ce2c8637f885d103e273470744d989f62c8426c4a678dc21bfc42e881f24d63d8c415824108522ef45334621877a266a1c0c18d070218824d3ca91094e2a024bec97d134d29464c78a509f474ddc5284f198c9e4f346b592df1e321a3a726c4d71445383e4158b0c9bf742cc5764981877a0eec4c0497d877a0eec4be498f877a263a6dfc82b14f933be19f8cee979b0f8c7264135a44a04d2522d2c31799160636f8580810f03340434a038d9236fa3d2c5670f4919662b1921a871b00ac501436f80ea291205ec36f017908861c68220801b0174006463780be19620eac0d70c6d03fe0ea80fe95d748946fd45cf8186173a517c0db291d001e0e8800694571914a214a15a6b6383a154d35b0551283e3748a2a93ff20ac8738a7a939f134c7e249b990ba207c4158f08935b3d4c7ae84611ed1068e0d1877f03464ea40d18b2d072a44c47f99347135a090408b86ff10ba49ac3f889b9077e4ba451741a39b4e0e6c36b9225067e40ac6778ff3268e2244016801b0bae090408b8987254a49ac41286b70db21b7c36d86e10fee28f44c6850903462baa4e6d0e70d6e3b5a4d3c9a7077e27fa4dcc9cd207e273a4d9ca11077e26ca4d8c97f13620efc507497f87760ef44bf4987930e28541df89b8930f0eec1de89869f2b191c8b64f7d877a27127bbc4270d8e) (q (ReplayFast.packedGroup 6 0x31c70a412f887a00ac016812f084e05448bb838b0c921204288412f887a28dc288838b0999027e9128cef005a4d1c8148da7067e024436b809f059e410c560861b0d8e1b143788169087a23a414a831d06621f248ea856b06e6120409742cf813e4894677833f0dae0b3c23f8421205210f49a3872502d22b94037809f059e4894677802b1fe6369c19f874701221b5c5c684e30a221bec0638bdb0f911c962109029087a19ae29c8d1088434894677833f013e0b3c81480911fe61b5c141842108ff1bec8b34421887a14e42108228859f3fcc9128cef2052369c04886170a720b3c23f841d08aa1f043e480b309c6345223fc60d1d7209a4210cf85171a1a5a167c65f0cd61f2204fcda70e8e4894677802b005a4d1c814833f0122027c167847f0e4a10848e5845d2266031c05a80c50f92144446587191a691c96270843d0bfe05a42708ae48c07134c7c745ff887a0d8a23fc0911fe64894677833f0dae0a0c23f91670e0e142622e80b5018a2f6223fd029073b13840a842cf813e40a429c8742813f40a49a3922519de0cfc36b809f0c321bc4388843d09c2459c0b48362813f489467785d70122369c3a3802b005a3fcc814833f0dae10f42708539013e14040d7830d04f609a403782cf1fde17fc22a850908fe04841ce447f8a021c9431c82ab0e32284c69542cf8bae0cfc7bb860d09022ae47cf41af850606ba04fd029244a14e4270843d012233bc2eb8ff3005600b46d3833f0e8e1b5c288847f0ad61644295871b013e0a0c1348987059e180c28482591f69027e04f81e302050b1616282968e8f093c93e470d886a10dc5ab46b79b5e1aaa334c9b11ae619064c089b28c630f044c68835250a2612300c649269515fe30d87128a57030c05883348a23065c48b44f789c2133223fc649175111f698b82370529027e19f83b32466027c0be43ff8b220e5c7b6439d8afe279212dc25b17a215bc5dc439984b62f821cbca390a222ddc2b78bc4872b10d421b8b4e86fb0a5c2fe828c86a312ec2724343a2ee138219ec52b21420c32095d31f10a50246300812b01210c3e21b91f6861b3e4c7d784671b390bc62b684f6859f3ddc316860c81232cb404840bd871602f2162c5f9051906be4a08228834718c41db40bf858a4d3a04bc3511a8502461ca8ff3035e0e547f980bf0122190c1978b330f3a2b6c45c82050f3a2ccc19786431f5a0e5430d85390686047c91283711a4a404c56690808123091c1ca8091012e4aec0d185391469068e7b9941d0fa9025e0488fad012e068c10d8205244a20dc270832d0a56263c2e689d283470e5404b84051d06040a05ec4e5097a385405d8640812f068c18d8265065a02441238fad017e14e4a198bc7017a10f408f8155244a20dc69283f105e20b3c1b18fef226649bc04b85c0859f0b3c272912f111216d41c584bd08fe368469a85b3061a0c3c6a68d8d1a46364c6d18d2d0bd6512a187c4631d923a6c8938e0685e30bc41b1845507a50bc6272838b109e12f430641a3861e02442708395283a15342e6825c8123091c7d6839504fa4aec048861d0a720bc42048205068629340d142f1872a09f495d84e081230e5413e826b04963eb43e7941d0f3a0cf421e809107e226ac9378a0b05e10cf613e86b706790dce32186ab1c2e18e21accf591f2e359a1a8ceed08ca3bc2002c0050c750d0631d863d0102349219ec39908110c4e30b87c6834710f41144151887a133205fc0bf072e05440d181af872e26449a3415182a20e5c05f81af28c10c367618e971bfe449c6c041af817e0544186811f072e01441a792ab11720cbc1238165052a06bc3ea8373067a1d6c68841afa5560e5c1978295060622e410282470f3a0d3c44f8051023e489469d8d2b200e115433481af1d723b345f2430d872e0d4c36483ff017a081410d8539068502f61cb80bd08090b16957837c82a30e5c05f81510506068e1ac816123e505461cb80bf166622e419786170c3614e4102834302a249a41a883410f8d054605f88b902a20d3c08f8fad0f3a092c04892ab200a09ac123861b166614e41028617065e0e5c34583f10dae0e7403e81af1a760b141e88aeb08fa1bec3ad8849034608a4189869d0976357c6908d891b22367c6aa8d9b03b60c321cec34f0496401a1a1d04706850c4e8c282e3062600c43a341a38346352a189c0d70626430c035412fa4de109a05fc0bf025e0e5c386839d25760a245d689ff12dd0e7605f839d0e1b0e5c3e19454817f0e547f9870d072a2f1c10d80bd023e08745d690051d063ecc1a786d7017e401c4cf8aeb07b251042d9470d8e1a0e7629c839d14691c361ce8395025e4fe4389870d25823dcc36483511202091c08b8f990faa0f04184897d12d10e761f8812f07390d0e1a1817a873b26a41ce4a4d8dae0d3c08f8940946b0e547b749d39f2636746888467225e3eba0d1cefd08c63c0a097c12f0346274c4ffc3971fe60e5c37e827b25762bea4e9c1a3072e274c1ac81612829274e14181a293573d647b284611e9d068e1cb81a31fe51846081840486f31b5c912833f1479068e1cb812f0dfa26a40d1821b15f5068e09789a9072e3dbc1258247049e04bc1cb86fd0a722f1c05e9005069e10f41cb86fd0a722f1c05e811f25760c6c10e81a313521b5c1bc83d70df621241b183d98c92) (ReplayFast.packedGroup 6 0x914189809f09fe109c1f8904110ba218c42d893f103e20c43a58fcb05620c840608085109e46d44538f1886272a6c6b98a8a848b3dfc04f83a1065e1e7469786ff10ba1f1c3238a95017e091427a83129303172473b496f865e185c74044ff92de2eb404f84fe92fb27bc1df899692df2eb404f893e92d30f5c6b8493f927e35cc2eb4209a6b60824203494f8aca35ba1a5c56106950bbe1af82ee863b0e9c18e4941874237aa491c07d1e3519ee37a867a816302c47ce4901a44a2db2006c03f001917d6372894e85df0bbc2fa41599b560562474cd6d010911f623e89b49093118c662442790922a1a174c2a7022222ea025c2a71456109c025801700362e9417486cd1d764822164d16b07a20b2490e44978daa125a45cc2a71aba0ed486384c31741001632282a7210e51947288004913f29fc9d08f791dbd224640f888d90560212429d04110ba207c43186470652464c8d3864b0d5e132c4158a811dbe29fa427d43f10924e4c54848499ae62a5a41bc64f0c4920d61d4850c892f191424b47d58b5211a68ef84d1086a20ac2b88573092a436423441778a6605da3e7c4390bcd1f1e974893e82ef04b43df87c702ed1d2617387488f93468c8e347c79fa2059c79740298052065a3e1c36302e626b20dfcfd1037d1e2e04f8b5c8f0f1cc48bf92f48eb74b149f2864b24091d1e04f8d3e86a3275c1a889228e870e241e891ae857715a415d4729842a159c970435181e60d420bec16902f91c962328d668413082471246fb939e2a2a343ca91150210cc6c3463193e20efc4cc460385ce036c0e890588c030f5c5eb45d792ae264a27fc88d1cb913f64cd847d877e27ca22ac2891cc504c617283f70261109e515804f07b907860f58d2a82ff05fc0bd81e1029d0ff604f823a86ff0dfc1d9439b811a39ca1c1c4bd09761cda164c2c921510de627f92a486e70a9c3018dac86632c6c5a3847316790bf633c86771a55093e40988450f15091e32384fc836b19342398e38829b11cc7c841278c8e02cc18c82ff1f01030e0f983fd1fd6168a04fc091036a027c19f80c305fa0e0c1309067208e33d40aa871106e5030e213809f0dea0cfc91286d70736369c67788910e8e3fcc9a3802d0bae11541bc80c2823f0cc44a2409fa7a2027a064c1ff1f9d027e1cd80c9013e0cfc44f81b50122049c1cd8ff3067e227c08f80c9013e09040da809106e61bcc3188e26824f37b41b9411f8736032404f8ff3049e48940a69347067e1b5c23e86f3023e2f6a064c127029a0e6c7f9824f048e11f49a98d830dde0f54141843d06f2032427b4127829a0e6c7f9824f048e0cfc44f934708fa049c6c18600829b0e6c7f9833f113e4d1c120809108fa1a1c04f8ded0de605342d9863107651a1e1cd93471fe6091c127833f113e030c23e812726a6360c1ea8283087a438c27b4127867e489436b81271b66349436891830dde109a23ec39b067e227c23e426984d20dd2334c4731a3903d637b83ed28d6386c69584df01e9095e1d8850d04ad190633286aa8c7710e439446038d8a2a8a23ec1b501220dca125c63b0c7a176c24141b5812211f417e81210496180c19f921f241206d41ee460388fa024417e81210496180c025ca2b00960f72301cba308f915ae1b8863a88ff00bc240878688fb11f41cd847f0266411a23fc47d19ea11fa288c5c90bdd11f619f8891073640a4213809102421b5c19f922519de0e6c7f9845508f911fe048866888fb26144d88eff0c8111562ed86f50ce2459c737826b0c110abe22d8d10818748ac2d980c3055e51921b9c3730776115223ac64b25d911564de83bf1431109e1cd809e84c7031c131442189724df21ccc0f322d24e9c19a437393160ef450c433da4de44bc355431d8a6a15fa087c1e1021d027e5ba809e859f06442b185010902157212dc0c71d5105160a28b93172107b636386c5084d071e2fb861c835f02cc05a868682fb3f440b781c6828b2e745ca8b98825f096c1cc409f813e48946779029067e024436b812f083a459c0be81450e2606bc37d87c102421c340ebc43d1e9d06be814809f025e05f40a28713067e1b5c9128cef22ce107c6d3874701221bec0eb845503da01bc272843d035d07b619e937d0529051604f812f02fa0cfc36b922519de459c20f841d268e40a46d3809102d205140eb829503da1f0418e87c883db10f4015852b122e144494f8557111215320d7c835136219a4386860282fb0cfc36b922519de459c20f802b012217ec0a2912f08ba05f45748510828b14dc37d412fa052369c0488145025e10f44d8864108663e4a097c145013e04bc9a38ff3244a33bc01690291b4e0cfc04886d702d217fc2da91d522a211f47368f9f11d1051604f812f205210f47f9922519de00ac19f80910dae0a0c0d78145045105f623a8206828b44742af85b90a2205f40f68144835f10f471e84cc825f40a421e809f268e1d1c097922519de00ac0168da7067e024436b81af1a2201bc572838b09ca245c28884b709764a7c67f41af82d20d8c2da9177071616bc3248d350a2104be814843d013e3fcc9128cef050604bc29b870f0d8e1b142138229071612dc87b8696825f3fcc1419029087a027c6d38747244a33bc015802d067e024436b861d0bae04bc0d7838b122e144434b929f0a0208647f190f70aae)))) (q (q (ReplayFast.packedGroup 6 0x4de1d386028003000403541258bd612cc99740c980be01e4255876880a30b8c6bc4047808e013437c8047009a1b5402880c9024a07149d681371daa1b5458a41c58c2e011c1e4804c824b011c02682610c2e01443058617008e013413080511b3215a436a90c50aea3b1a064c047009a098430b80510c16199c04f889712de515a028c6cd1a8a1b2c2b481250a3e10a42e390ba809b0bc409040478c861754a2f861713761f0432f879b0ad21b5415387ad1fde1824a2d86c723c2489c077817d118e3f644f4825c801308c4004856705d2006c02a804700a2013433786590426080c064823723760bd406383010b764e1c15740c980fe190c8ea80c906e2474a004c101013e002411882e9260e16c4678801b008e19640e2856901921f0429c82ae838b08c4080809f19e216c432c82e9008e006c004930724c201fc33781c503be08bc155865f26460d8a155c23105d2011c04f86b104f24c1c2a6422f813e4c1c3218665210223c431c84b90d9621ec33540c98c8618d4320400985d20144026898d019237b4174804d00a2011c00d81010556196433287c1045e190c30d8751074e0a54821800906cd03266f6861b05d201340288047046201fc17a8643220a408435b82790cc60322174c231013e094a10ac3d7042a0ba24c7d2090d9a02922f3c435258a4b342f3492d874224b24c6c20f230d262e04f8a62930f17dc93746a18d4238024c2cf5f1e09120e7af848292d702cc8a64957896a12cc7ad493f8de61c3a499c28905060b7245cd13324de1cc22efc5df09a2134c52145df9c9a289a1a4c3490bbd038e0718f808fc31b8c3f040f587d603d2456d1332396116c20f8556915715cc453c5a112d6388a43dc253260e39022b5c84510f50f8e1a283250c8e1ffc8e69209054e02341f1889f0ad500161a291cd0c4e48241f0889f000a0c8c5e9489f8bb60634692819f011e0f72110c34507a20882448cf5f0911221e2b4813716964eb22a2c4370a89214e21b8a7a88df10d423785a882b313ec0ac46e989ae17d22a2c4510dd2402480c87f50ada20b42a28730909f0d148e644278df2098421348498dc611442b990188f8f13448fb47b5970210e45cf465b805a400a313c34507ca4732301c5350e2117b626b880c8b63014412945458c9617b2213c61726090f3e1a0863f0986018a00fc2a3003d0d4621b843516190bc604f801085a7037c06b8d64842b22e43ff420190923342061c321178500463e380110e0a2174418881f0676030c8b582010642191404285cb254a090410a8a8707ae0b4c16a82990c4e1ed432593d315050856382885d103e0cec061916b04021914446420186761e9c061c01106761f1c382885d10c61d2c06182010a8a1b844d3842707e2219440c82b1042a4ba453d42158fca42dc46e91bd075e0f3c49988ad096a180a100c321109d030e3e380110e0a219440c88630e960fc419d8199042a151421386e1134e0d4453d88ab07ae0404061830923a2192c39b82f114f9030e1eb9279267a4f2410082fd01850d461d7893306123efa10ac33b042a452c008434b832213ec1a5922682ef09041e0878d0bc50046008832117860cea008c33b00221e9c189401186761e9c1a883c110de15b43e38177067608348a9810100221b6c2d889a6802306442b192010cb60042154c2a91ba116c682088651032218c3eb885d0fca207c3ea8a7f212a2a1a1a8d399067505de5d6817700420cea0bbc33b02ee398c196833b25420c6c39481891a5606343e383510ace10f41d09203075a05f40858129017a221c26284cc834716c40c882cf253204dc6e481a2909f085499e47c78ea20cea3d1c3c125091ae61a6819e855b0a9c6e142a9855a0aa2312cb43077a277a19dc09f067504368e1810d10390cee3128f090c4a0cec5408a530dc2264c02582410e02217442d881f10060efc7e592a513d60214322884f0baa3f4c35c83c7054e029460c920b150e11c4545864b25ae1e349228a7f07820c2424087ff009a285219dc84f0c4a294c3708993009609043d18a871fa61c042e5885b010a3f2c4ab82a7183219149058a8b0436192c3c6833b24891e8e4278625009609043d1885d103e4a943e38084909f1894025824121262a0a3d1ca1714a51896025824126f218923cec617017d1896380824590ba207c21a85e68097012c122809f1e11012e04f8625077a012c4cb4625848a29ac025c245047610d4a2293611a7a012c69f45d78dee2bfa1e6c6430799168e2b68bc8848b091427fc4ff1c660e8404f83d70f464f2499492ab0db20c240f989a10dfe218c432874b10321a4432587370ada168c27e44eb8b96193c78b447d90ba218c418874b0c490916122847d013e13fc5688abf151626941df83a113fa0c84201840907a207cc69784eb1265091623e8245013e2a2c4d283bf13fa012c7bf80851a5e47ea23ed04110b63f2c431874b048a027c1f8879d08fa175c45388a9150e0ac478c804b010911f6820885d013e13fc1f8847d06420304448447da082219440c88630fae21743f2881f08f91e76820885b1f96091404f84ff065e213c2eb8a810c8e1e7223ec09f08f9213e1978245013e13fc42788531c31213e82088651032218c3eb885d0fca207c04f84ff07e211f63ea847c8f8f190c30b8e568f3b464c44f4245813e) (ReplayFast.packedGroup 6 0x1eca098c00700fe36f477a80311c420f7c25e8ea30d46036c0e88e87033614fc0fc9373155d045672c80f9053d03ae0188e21000e003c0988ddf05624a2a070c52701170a747794053887a3bc47758ef300a603a40e48eeb0b3a3bc40188e211fde3bbc03c84a3091a05bc751815d01ba02ac72c8ddf00b613d40cc85670efa41bc4d787930f321f743f68ac909b6187c328868b20623be2029cef31dd63bc4029846702de350a029cef31dd63bc475180e91fde0a747758ef11dde1234251807901ba16740188e21000e016c0e680ab1bbe01ec27a81990efa41bc3c9879905be1f743f68d2b1592136c26386511df100c677982c100623bac28a80528063022c07081691a860cb46ef8031019a16740758ef10b7616d42d78ea31dea074408a8eef095a103c248819d1d0e0d3c0fe82b7037e1f7a15bc3f11dde0adc63f84770a7616cc0f48ee907ee3b9c8a8852a869f1e540dfc757229d06760ce81be822b3fbc160408b869e3bc415b81691a860b042338eeb1dee14540458114869f001c07082c118fe12e40f79176865b001c15b916e85830cb41608eea865b05a49678d42861b33dc8bb42f59fde025a15bc2b705ea3baa180cef905ce3b9a15bcef3085203842b3800718fe05a46a184671de24b4477b84b91a09038677981691a86038477582b708ce3bc215bc0e11de605a4003912125a104261a7862e81c3038421e408b8212041c20a8c7f0115045604f946680a7014c85040e19de6145477580e11de203ae0b480e988ce350a070c00701c24484779816925a1038628b8c7f09c2034688e8ef681173fd422d40879dd20ea477240079de63bdc0038987000e02d477c808722363baa043c08b1dea021c77884a90196119c6a180eb01c203a47738ddf1d461a3424980d10b3e244a045c0871de212a400380cb22563fbc7758eef08ce01e42468d4302de03ac070815d1d463b9c6ef8e5901a20b9c02d81cd2115001e0438ef10196025c77680eb01c203a402f84a508c23b9c6ef8ea31dd63bdc03983010ebe001c77c82e70ece00ee0e6829c800f03ac773805f010e3bc425280e91d4603846ef807306021d745178ee90ec61fb43e28049019604540458ef5000e3bbc2088acb08f214ec30f867f0e5e16743458fe6800f03ac77380e91d4603846ef8073145e3ba463f841700763b9400382b6853b057472c408b81d63b9c0708ddf0092021c77880e91d460c0408a87630fda1294065859f03a2136c345808a807718d41d486570be24c82003c03b214601cc0438ef1016a0b8414e886b000e187c7438ef50aa6122a08ac087022a3bc2180c04901a20456247811481a3034415bc2831d9d022e024808b022b205c777408b809203846ef807301d23a8c0758ee7010e3bc4252805f019602d40598c7f091e10441418ecf0076034415f875d13121f1451782e108f23ba4772861f1a621a0c1d4872b0be2106c08a408781ce03b46ef8d43229e021c77c80ed01e23a8c0738ddf01e63b9c05a80b30ea61f14779808b1c420adc77a830122b23bac77b869d0bee112c8e5868308163bbc30f8491095a11e2180d2d10583145421e42b79de616bc77b869d09c1022e3aa875f0582341a043c0ed06024b440458ef506023bac0798ee705ce03b46a1805901ce377c01880f11d463fbc77784af092221ac7438087229d022e0798ee705ce03b46a180e71bbe00c403980f11d46032c25a81d12179021e3aa875f0ea60c0477580f31dce0b9c0768d4300b2039c6ef803100e603c475180cb061a28bc3b28ee9039a396404584911dde49640cc80870635022e04582b706370eb4772430d896612bc77693111ddd0c0677991591dda12cc0798ee705ce03b46a180e71bbe00c403980cb217a03c475181d1039e072c0e68ef51dd23a1c72c85af24660f947ba42e998761c6a15dc19116810a866e287fb0b35092623880a5113e263a09cc569027209220d7c2a105b1044632282a7218e35740888b07098606bc7ef8f80855f065423f42ad92b240f2155c09f158904d615691cd060e04d2137c0d520dd081e04f8b63087a16f438c8567040e012c137830d00960a046e3426f84f63772103cac104de1a7c5b1843d15ca131c46b82071c3509be2de85670e32170c359861b0436394a132c09f010908de0bc82f514e506fe20784910cba4fdc044415389763a9a08ac50f088501b6197831b065a0e84106823704ca0aac036828904de06fc180811509920abc174867b0d0a380c90186c7145a164208ac32f065a0e8411b82ab051206fc190811515ca3f4415d843c822b0aac197832d074208dc0368289037e0c841328115041a05f438c8567080a04041d6863c822b08340a9836302d204521b1c20d02f20bd45724301841a009c84192c9087e05a457242ab837e4e641e883a1065e0cb41068237099a4e640f88321055605d417ac12d087908de11b92031fc108de6dd92a1046d06fe8a981be85d315e434d42af8f724a4a0dfc20d074213140df42ab829e44ec00b894084cb08341d08081098206fe50d8e0282a7054c0df42618462040211bc0bb09cd08c61c483d1080a08341c483d108060e241e8823104ca09f41ba840502b63dba118c04b013e5064110897a845f192c7e64203874e48da086c655021902fe1d180be838b23ac30d93b702de3ea205fc61b017d)) (q (ReplayFast.packedGroup 6 0x1dec04592d0802f005c0448eef00663bac20780311c4200ec25680451bbe006c77680410fba10cc23b401b800e31fc00d4045881e124444c93f708ed006e7eb801b0972011489087ad012501160f790be808300240448eef007612b40e8807900be021c3b34017806238840198eeb008200ec0448eef002e3a1c07d819b0a7e01a408d40179de600cc775803b03a2022477780311c4231fc00b859d0146377c04a80d501b6350c77380450619025600b8ef3012a39640ae809c81471244055409d9de616d42ce800900660224777803b095a07442b680791a86016413781991cb6155c96885011fad025600b859d001200c471080331dd601040448eef007612b40e88079000e03e483280eb20f606646ef85271dda3cac7eb4017802e1382045c15d01c20612043c0d501b608e200bcb8d1de600cc043801701164b4477b84b908ba185429c408b811613d46ef408b9de600240198eeb01123bbc01d84ad03a201e40188e21019e124415b8094802f3bac0448eef006238840038ba5032e005c07b80930231021e0438009006238840198eeb00820224777803b095a074403c8d4301aa42f2043cef301123bbc0438ddf02ba0a7a043cc7f03720342034c22d155d002677980691a86002400380871dda3f5c00d82df0972009c69580891dde31fc0ae808b1d0e0a7c0f48ddf1dd20b941798ee71df20c34436408b80d2350c01d800902ba396404e80891dde00c4710819b0a7e2abc3c18791038207da043c0e1007501a6034803318fe4b4477b84b908ba17dc2fd8ef90eda0bcc1768086801300cc0048e5901164b4416f800709723f5c22e802722ae3bdc77485f705e63be2045c08b0013028c0448eef00663bac20780311c42010401d81d100f203e452f9123033a350c0df8ddf03ce3b9c17081311dca00f414782cb001242220f3c04504f63b3c112829c82630224777800705ca0b841738ee91dca3be409884bd27cd06767fb8759033900f6354869d060100ce0198e590062388401d803d14be1dec3ca822703ce02743be859d000e06fc6ef8adf09c2138c19284bd0601079e01d80331cb200f40188e2101f2022477784ad03a207cc03c8c7f20f6050c06780d51dce377c6a1804515be08dc67b8325068500f6293803c80670224777803b095a074403c80311c42034c6a1803301aa0b0474381e7217a01f400382df1a5612f477c82f305da0c6c77442c19a8600c471080891dde239401d4227806238840cc81a714e6377a08ccddf01d712442354095a81a1d9a01dcef31dea022477780790062388404a8eed00be12ac20881191de200e404b80dd08c2377c01d8eeb1dee0a24141815d1dce3b3c72c803f01f203ac77485791df20b9c34687b7028641c437684510a4a0ce4113928d160103ae0448eef00f203ac26b8861145e1eba08cc1191de90a7693d8ee4807300c471081a7007104660039254812b07cc0038031012a44ac2628457083e0464a508052823344cc89b8118834316642c84119898a115c20f801b000e00c404a912b0a722e949d68ff90b26024c0ba81eb1bbe068414e4095898a340a044cfef0112377c08c8ea3006238840d38039012a3bca15bc05b01ff016472c815d1a85022607f81191d463bcc0038c7f096e025420e8fdd2842022489041199de604640b782b68473350c77382891ded03fe08c8eeb1de2118407f41199de600c471088c71bbe3fbc08c8039034e3a8c0a5c16f012d04667798fef058102264958f06807b45647764039823200f401c80311c42022407d8e8701f2396402a807d18fe025c20a823d1de6116c919850f029500e601c81198062388404480f90115034e0ae8ef280730a4c1968d430062388477880d3007201ac3aa875f24920d3c777408981123bca07fcfef1dd9022677880d30062388401c80891a8603fc7779243249103fe17a8089807a3bc406980311c4201240b78ea302ba396414e8eed094a04647778417011200e41b090648113020477880d30b3a167c77a84c104723a1c268805b0062388401c8007011221ac07f82df1d4e3ba208cc0d30072123c04487610ee6046214ec03d02de3a8c0ae8e59039a3bc40188e2122563bd47f7859f1dde123c055403d9de200c471080391dd6119c01e8d430ec21dcc77981190062388407c829c80cf105429c850f00ce1b421a7c0071fde025c354941e865b350c76788c91dcd0b0625b80950fce3a8a15bcd431dd6119c7788ef3096e1f9a14fce59037e07340188e2103e60a7c7758491015616740fb429f9cb200c48ac81791dda495c8d641f7800e448452091b8837f00c471080f9034e00e452f84cf0ef1061652f8e58812b3bb425b800718fe06140fb8d4324ae13942718ef5037e377c022809506d213d20fbc0311c4201a406a819d0eb21e5c0fb8199034e377c53992d083ef12dc00384e3038316742d781f903a23bd20cec0310ba638820c2c1f30062388474380fb0336072c0ce81c10f261e140c2829f25a107060f9819d1a8603540188e211d0e072c0cd84b7000e07dc0fc419d9d0e12dc018800709c616d40ce8ddf008a0704049429f8a763f620fec0f90a4e234c14f41bf8b3a06fc75185bb1de506fe03984b100be00c4710800703a2033c0d3906f03f20b7c3ca8e150ef6079c72c8527171106760188e210b3a3bcc2dd8ea32212) (q (ReplayFast.packedGroup 6 0x3d1413082f0819f040427e409381262a0407089f7156e10d406740e19502038455e8abf0db610d40204093957a2a7c36f8a810126027404240939576024c325864f0fb62afa070c09d1579033e0578abc81972a04064864d156e1d142e58a81157a38dc97740c98b963c5a049c5cb0c3e1c0423e804081130c640d74065a6a2207c422881d1f96194c6a7880d1c46344c1e24063873e4b2a00bc65324890026a048690800316140008bc9090a024c032809f0012121472940098012000437a92a30eee005c9a040098abe16149de809f00021ce433e8bc90d1234043bb93012546059429988ed0012156c2ab81e9075a1b04695801d01ce064431782d507b100260008d0102ca23b42c28bc90dea002436086cf1309002604f80010b0a2f246808b7b01c1000600080630a6e26e2000c55f0b1e03dc03188ed2546022495180f700c623b400e855f137222b406792d301d6161438e853b00121b1c37b872b0aae4cc4a1092330c3a03fc0b9859d242610f40658d751b4207740008e451e6e3b247038d8d034e1dc2000c4b10afa202c3ab80011a2e07f4691400981f64a8c07b806311da0074075800901d234ac07387ff019104561c78cb681f703dc2c292a3149e033c03188ed0abe03ec39a86c71caa155a07fc17501da484a07dc0f70b0a4a8c067806311da03ac183873a81ef161406792d300c61cdc1aa8bf30d8e4cc41d681e92466157c2ab91cb0d9223b42ce853b1e020f9c12b8e152842032c0768d270e3a187421e8da10ede03dc40587570ef600042ee8d391a46297c68b40f78afa15ec22784b51f4903ae2c2855f096e12f46cb40cf819e03dc33c806311da157c2c28559137205a495184d90b1e007429b80ea81ef157c2c28485019e15643198a0300c626e447681691a4e0d545f987370d8e4cc41d68bb307ce0e64075c61d02d61f62074c0090d062fca067c0cf0abe16149de806311da03ac5f984bd01d20b42075c8ed137216142af86c70aae027c070c0e11e0903a603185850e6a00245f981e912461a0a070c5330275033e8d48063137223b40b4855f0b0a4ef40048bf3097a033c2ab93310316248c3c391cb090218b43d6911722da187450480d3982a034666a84631991033e0c886c100c623b45f984bd001216142af855b019e1e1c31687ac819f363c16840658abe1614951853710b1018e2c28efb00c6019406780d100c5019604f8d8f0b0a157c0328bf281a34a8c3368e92819f027c0318d8f0b0a157c39a80658d8e3b02031c485254616142af80631a6e1cd439b86c70c96155c99884712466077c10c82fd00ca033c06884cb02420aac069861d1cd1034e09085071612172471c40d1a5ce16ec69b91cb02da187468840cf8b0a34dc24287370e6a1b1c99881df25460bf4090855f0aae019491984710c9616f430e80cf02e239a2067c2ab0a0e2c2457a8a0f10520ad2031c21900c5032624283fc80c74a8c2c2855f019e032403140cf83c60f9c2af858517e61b1c2ab91cb1a4e12149518d2b1c2a46a45748bab019d03261ef80c9098e16f438580cf82de18742ff40cd89a616a421a92db093d025e5598097154d03262c684c30aa102ae17e8da4812f025c54440a38ca62604407868e813b08c417840979b96021204ac9e113aa11cc4e440939df60482045c34506fd022626f8dd4810f16e42d682070d5d01a604f809880cf191c0c885631c86378c8d486c3064a291c75f8de1149633e41cd86ae80c30644327873f056a0a6423880539a8e0eda027c09f14ad00465528011152e0116494885d0fe235ea008caa5150e10d40088abb1252219440c88630fae21743f2881f0dbe2a1c0578041158611a48ef85a315a101067b18084807b08c40424011807a2ac427d804114c20134008833b14ea285c42d8fcb1b522b4467d856d24010106382885d103e00f45588a8725de171c2e48ac30df20d1479c403d8a7600f4568904100820d140a48aa480832b44530804d002229d49b381630c8a0a9c325824b04b6431a01ecaf30aca233c01e83db002100f6381885d106229d436a83bb13f247e4042804d0b9610c201dc6dd0a5a17ba01cc02500fe005404082530c8a18fa019c08f05b100c62b182ba8037027c54840179b8200262c28bf3060e1cd2003c0171de2001c0048ea311c23bca00bc01b1dd6005c074401b8036001c77b8c7f0b9a17ec2f98ef30c32019a00dc01b000e014c2998ef280374564003c0091d46001c0ad8ef2800f001c96880178012006c75140079cb2005c7788eed00123a8c01c8ddf00663bcc06680311c4203e40448eef095600247518079000e16ec2708a4103ee3bd40ed907b007a3bda01cc0171de200247518c7f14e606f401c8ef30b761dd4270403982de1062019cd43003705bc779401789960024751814b1de500260188e21000e00ec0e880091de200e406e859f1bbe005c775918d033207e43ca877b00663bb400d81148067002401c8ddf002e3bac02790c4803700240698096802f002401d8ef10b3e03740448eef095a074403c848d08ce350c2308ef31dee3bb40ae82891cb23b9c02d8749130e3be2004cef3001200cc775803b03a2022477780311c42005c00d8ddf019e124444c80a30ec21d742b7877b00c2297c07f401b9de60024019803b03a2022477780311c42006c77680870192) (ReplayFast.packedGroup 6 0x4f6c08d81f7830211c44c741efa6f21c0442d8fcb009a0cec6b98a8d14aa00c48d98a9b18320dcc0f74135867e04d20f7c04d0dfa26dc07f84d51ae647244bb8a92819f07e406781f7077e07bc19d8d41134907be0678bb5040e07dc04f81ef13cd081e06781f7008e027c6bf81ef90c61d2c04f81ef03f207dc1588a8b15a20ebc1858101013a29e20fcc20703f2410442e881f0096090404f8219813a062a103c1f905e20ac413041f983f2027c0fb80cf28ae0ac408080ef0ad21f4c43783c1040e0ecc3678887272d081e15880cf012607dca2b810101de06049ba93db1e7d03be27d82cf032203bc4438dc8819f027c0fb80cf05623af406783bf01260ac41dd93751d3e4e32067c3bf05620fc4178809f040e033c13089971d3e2652103c09f05e207dc1df82b104c226920fed38d03f735cc44941f783f607bc38288651032218c3a581f7013e0efc15886fd07762d7445288a3112635cc53486d50ad247543c780fe83f707dc0fcc09f056208ea0fbc7050dfa0bc404f81f701fe1f6c325885d10c6207c418874b0d2207e482e81fb2126230c1ed41fb813e0bc43ed864b0dfa07dc07f88630e960af434841f9810a443c0c541f785e21f6c325809f0e5a02142e58705210a217441882b883df027c04941e9877a222a05cc07f010202e405d913e81c7191c19480e3269d079e19d8e52805f00bc6e493c2838309fc134401f803e04020c1cc310e350126290804906ad04ae50e85811789040e1d187130c36027c0c18fe5208a04ac53281030ca6172478b8a528257060c081870f0d921c44822812b13b20f041d883b31f8648cc5b7412b82063f94554812b017e11bc5454183813e04ac5438183017e11bc0814183813e2a920bcc45b08ba00b41314103813e1c440bc81031526230c5064179813e1c440bc8fe5158e040c5498e11017e15cc4ce81830ac24da20c1c09f017e05e47f28711158e15cc0818a93208a297438786c70a32511c303842904e62b0a0bcc7110279040e3888103027b027c5504103813e040c3888fe5158e04ac8ec80be8257086c389904508120a243084103820604f438786c9022e0d4c388812b152605e4787897f010a39d44ce412b8e26186c09e87111fca045c38786c711fe466c28d87190a3a060c36483530d8a2b1c05f8aad15062b0c96a80850256271c4ce4179827a1c3c364811706a61c44550413d8e26186c0bc813d0e1e1b2408b83530e261b1c3888a8d030623fc28d851d0e3213842e68359050613d46bb897c82f305e4475813d1fca070408b87110e1e1b1c28e85cd22c9070600d81c1026211bc5ac41c188de2d5209ec13d0e1e1b2408b83531fca1d34554413d827a05e608b871308aa3eaa09ec70f0d92045c1a9813d017e23ac55284370bd904f638786c9022e0d4c05f857309de070438781170db21c4c09e88390a5e0f043fe8815177d04f609e817902f607cc4b6835f04ee3bca0e0c57f03821c3c364811706a61b6436387111fca411452e8a610ca6079c47f919b017e294c3e9901083cf411438786c9022e0d4c52a90450e221c3c364835314ba1d3452b41c19fca1c3c364811706a6411453241038e264114070820d282a040a0dfc28104f21ac20d7c09f0021067604f80fe8337191c30d8ee080a70644029418ba54a021209cd3330271061604f8a92810f16dc043414b8c020402098c4d71155046e36f887c821310cc3e34107820e042208cc6431c8d03fe0088ace81f700d485e40f78f862b92075c3a50a6e1efa070c3a52525024e05f8abd0012024c55d8f7f05e102fe0048093157602fc0704093801203ac55b941d00122af41788093010a0024a0c80e081971d2c3f4882325de10d42e3875a81270024065809304422af2049c0cb00121bf404940cb80120bc455e80cb01ee1ec455f40f789d62a02065ca9f1e1e006a004c0f715762a0407d8085001213ac55f4009819600240fd8ab6819703ec04280f715762af4065812081f729bc31080fb0036002455b80f715762a0426984e1086603fc21e93c481ff03ec00d8a811ae62af207dcbe701c103de0708009156e0f1c04280f7157a03ec4e6801a81f703dc55e8009156e29bc023862081ef29bc31080e10c8e4a2407b916b003503de0428a81155603843238009156e185428284330d0e1fd43f493fb09963b82004c5e914de03dc55f8009157a279c42d8fcb01fe296c73e8cfb0c9615b407081210c8a0a9c863908704b61b2c19d92010495002607b8abf0bd229bc07d8abb0236344c6a78a5b02320d140429231106221141f98008823703dc55f80fb13862aea07dcded01f5046607083c1109d03ee07b8a6f14b60c7400d80e1157e35f43258e7d01f621ca07bc0f701d62aec0708af9010a174454080f701d62aec977881d104e0384323861b1afa0c9432586b315b6502c073829905b103fe07b80eb1bda2aea07bcabd0dba03dc00d870110ba03ee40f87bd150103de0758abb14de0384426862081d7038454085c909a610d42d48f17104a207c325864d0fd6211404286950c8a0a9c184863d0ffe11c4041849881c33d14067c0cf157603ac55b80e1157a2a7c22880f70f6214d455f8b6510ae10a482887d281ef1d3400d40cf819e190c0708abd117a03a47a240eb9e8a0384a0e8abc81d31b4c38d861b065e0e8c7bd40e189fa))))) (q (q (q (ReplayFast.packedGroup 6 0x40a0e9cffb04da074a0f0c47b2601074e37793010cce185475641b98e3a04220dbc09f155906ce04f8ab08213042404f8a8f017e1bbc04f93f9153a18642a28aac827f0fc4091c09f1e7d046e04f938c8213080c05f407187ae01c460c8110817f027c55a40798976078203ac09f156501ce15382af241101c61eb8215054e22ec863808d076a07ac17e40658012019201ed3092535002601e83bb00e2002442e86ff0dbe226c03980790c4e01c4004885d0dfe1b7c820894a80e701cc04f88a080e7002442e8a1700e1002604f807500e6200c03c803d07e201c404f80bf001207a401888b303ee22d205fc49700f101ce039809f115101ce3f28073017d01e60388265236a10ec419407580ea00f6038803d0e0201c436f86e111c601c436e81230efe08e2039c07900e6479201ec23900e20bc442e8831047246d404f803c80e301c4084809f1d5d03f66f1854b1df502fe04f88ae80ef14dc560407183de04240fa809f00e208e403ac3bb112901c605f807900e601c403a83931be501d605f807300f201c403b8de906de0eb40c4811b00ea355c2c84075817e01cc03c807100ee37a4153836f075a37e469b8e0b01fa15a403a40fd80e201e403980bf1c1601dc6f482a706de0eb469b8df901fa01d6a23807481fb01c403c8073017e382c03b8de906de0eb469b8df9023606cc11b81b70372376203ac11b04b2074c11288fd0786239a038d03b023602fc03a80731fba01c415393cf1db60bdc70984890132108c8c180fd1b9e37342308dd281fb046c9c0813e80e340ec08d80bf150a062411380fd00e24e049e78099027f088409f822d043503f61d580fd26fe096a113c07300ee0e4c6f240fd8da6121c24187ff0de61bbc44e407180e21ffc15390c7150a130c07e41b980f201cc38f8e0d097a38242cf83f511f906de05f807300f20dbc03b8de9075a37e40c482a7023601c42cb81b71c162134a23832b046e06cc6f78dd907ee23ec2b888fc836f01cc03c80771bd234c42cb8e0d1c161c7c0e9413f823606dca238221043604fc11340fd83120c5205fc0710da606e405f80fd011a023c2b1858f266e2914166858d076a0f9c69540fd80e2023c04681fd0da601d403c807727023a24166916b22c603f20fed209054e0d341da83e9015503f603a807900ee4e047448e85058e3a3c1fc88f711f623e407e8902817f06e403a8079017e191c4269289046e07f448a88f7121e47c42b88807101220bc43c91b519f6246446d8345241107f603a807900e6094c4a681fd0035094e03c807304a6249c21c849d0fc6209c8da8951241e22d2129c07500f201cc8f88571100e20243f4882f10f212748da843911f224c467d9209068a237a11bc07500f201cc4aa8921126e07f68cb88070fd2479205fc1fd017e074e4b38227124102fe0dc81fd046e02340478253129a02fc0e98577127902fe904833f017d094e038807500ee08949048645054e1b341a684e106823a2c1da83cf1b7a39fc2cf8e8c844b01e4112890f1a1e246211bc07500f2257c482897912a647c42b88807101220bc43c8cfb11e60d14904897283fb06e411b81fd120a246c4bc84d104a60f041e1932d11e5094e2b184e1011a023c03a807900ee3a747458e9505fe291426081f1016d07f604781fc8473027c45241fd8ac601c40188a45071a4ad42b6802f0a02460c480823911ee240c0fe89068473236403c80770472246446d86e70786356a11cd1bd03fa1f8c6eb88ee846f158c0dc808f00f201dc47e895f12ce08dc0188a45256a256c2a7864f0c52460c41788e710ee39f211bc0710aba140c280802e83a701d448a895b12be259c0e9894c845b089c112813f070e2332113c07500f201cc4bc8955129646ac8e290b4827f089409f8904844b01e403991ab03fa1f8c40088be827f01d44a988f3027e251a110c6d300f201dc47e895b12be259c314882f10ee4ebc47381910de60d14448421b80f2246c49089191a1e064448741b9837208820fac09f03e9042608481ef040f14dc08141f58f022892084c1f5040e07bc03883a5043638740818535124e24e44aa8109121d086e081853500ea01e41128925043637da112c071074a040c29a82251c3a200c4098075044e24dc3e4924e844f13cc0818535044a20143f99160844b01d403c91971f822492103c1f512c6081c4a64221813e1e0488b420780e20c144b3893d020601d403c8549100a1fcc29a8d7b003507d60fa81ef013e02fc04f87812696081a10dc4331219081e46c88af1152042445941fd80f201cc03b9215235507d671d81ef813e235208dc6d3013e1e0499b40af8676013406586d50ad247e417881ef02360bc406580af013e3e8a057c6e1070a15b419d804d05e202bc2b4843509a21c0442e886310ca207c3f287d71032127c3ea8a3b01063af40f993b8815f027c21a80af1792376a08dc0cf0676032c08d8a2303ea15b44428a210ade287a0fac33b019e013408d8a011446032c37085690daa40348ea85de82370cec06585690daa47e402640cb8236013417880cf03ea07f45868a1115ae10d432286e109a202bc3818b2510ba218c3f280cb092a1e7c59441fd85e20d4425f41f585e207d425f801a83ef4f6c0fb8fc083f3027c53541ef813e3d1208dc09f009a0cec178809303fa07bc53e803114fe) (ReplayFast.packedGroup 6 0x508466c41dd81a600741b29439071e0a32011c287003a1b4c01181dd19d231dc652861d04ea17a4646941120e61d4c9e041dd83e20e841f74023803a102465a81f107dd003e1438c1517fa05042d78c13004607443698c150c3a17a40698bff003a300c600824304f62fdc25694211819002e16f828705be002c0698bff180e0074601800f0bd22ff40e781a91802090c13d8bf70942039ca1084e9181a16bc2568c1283533054011c2751809002e00582ed05be034c00e829702e200746538cbd006a1c5c38a8c63039e0fdc0b590b903520ba2005c2ed05be003c2f480d304fe09e414381410b3a16bc0ba8275050a002c06b93c10ea61d6483987972822323462a8c8103ba008a005c01d1932315c63e800b18850a1e36986d50b7614e213cc165022e007413c85fd050a0df213cc01d02d60b14143827927be32fa13cc01d04f2326462b8ca9188612cc179820284f301649e0875327be32ec62d8ccb096609e213fc2ed006a0b7c00780d3003a057c0ad837d058a4f7c65684631976326c6658c5b039e09fa176c2df001e034c36a8c7918da0bb417acc7108c610f463742ed803a31a406b85fd06fa319c0af835d187d0b7e16f86d518220b966688463087a331216fc0d318ea00740078ce50bfa17a46518c8b04864fd4611400f81a6138416f8c1518f232f400e8ca705ca16ec2038c6307ee0bb466a800f01a10bb636a859506a23322172cce505bf1b4c30e400f982a00d400e8ca705ca1c5c36a871518c6073c16f84ab19b6111c20b8c271412003c17442df982a007465380d704e5034e9ef80d2853b1b5c0f34285803a05ac0af8bf9185e30b4619842b1855034e142828101a60a14140829d182a339414084b90d7e1af413382df0c16117216fc03702be3134035c01d194e323c17180d700b20e3c0b883a106ba01ac6318cbd0ea6073467c822519d212b47f78cda853b0a141408cc8850b501465b8c05006e0a1465c801d192e1b4c36a826b000e0a746598fef0a7232bc2d785bb095e32d462c81d103a90a7635f86bd0da62cfa142c285180a0a1e2318cac850b32dc0e3c6d3038d007600e8285051232da00ec01d180a0a1c60a401d8daa10f414e82871956007414e8d09050e119c658429d8daa10f400e82df08420a7216fc01d1fde1b4c38a86d7064a0cbc19e87c1022a3e8214ec29d19c1007616f8287195a0b7c143846519620b7c9f086a90c260e2c00e42df8daa0b2e21e80d0858f1184157c43d1991045608a81208543338460a943122060a762338cc8849b300460585eb182d08fe6588465195906ae26881a9035628ec90c849e807b00f494a42398ae213c4946418d811a023c42783451e6248244e3818d1a490856120804a842707dc04940f78c9e03da0fecfef1196175422641fb8a860f8a07bc83310ea08fa065c1db0a4e0852045c03b0116032c382885d103e0ae404f92f91a79032e01d82b90e8d022e37e82b90076027c0f38627047500ee01d808b019502ae153864500f60b6c3ff8323049a02ac4c7808103f902ae153864500f60b6c12687ff064601f4055407b80f6023404781fd015706340c480aa81eb00c41b9403b8076189c07a40cfa71a033c157403b9e7a36ac14c870510ba20c404f89e3010a172c01d40e5864a191c4a48d948117022c07286fd03f5022e04580f505be084c33b811b0116039407a856705be47e460c86fd0c3a22e466a843d199203dc23191451829084e2b391f90d7e421a0fdc38f023607ec65b8f6f087a0f9477d8345047216bc3b689ac83f74f1c30e40f5853a0ae404f81fa81cb022c08d80e5058e0fac1f6811b28d6027c2a18d2b011a03d2072d46b0ace000416f86610796190c398824b0b160eb4150821301ca2512163c08b0bae0082045c2b9013e08ec19d862701160cec000811b07ca0d142e787331a924e2a045c09f0a86191c19d83eb023651ac1f68001065634ac26f804b0d6609ac1f2808a82370b1c15e82cb0572027c0fd811a85c30eec4f542c78dde1bdc16f811b013e0b1c55342df8572048214ec09f05724e3208dc6ef053a0b5437b82b902420cec2b386bd23f2046a16ac6f701960b2a168c2bb26790af636286c905790b3e15d932885971bbc37a82ab013e2a9c54c841315110b1e7878084858304044bd42bda39a1cac84342bb857238ec1eb820d013e276c4bd42b9a73613fa11cd2f30e6901b60368bc28423084417e42378b4a144a03cc1db046d014603c81eb1b6900ee53d808525362a3a00bc6530b920d6c382803b1cc2005c8498fcd10c60144416874b0f42347c91e84a501be08e215bc09f14d10a7e3bf829f0c2e109c11d89830cb61f4214fc23b053e27b4157c9ef0e8227aa14fce29078236ac38288630e96004414f8d6b10de02142b68d28853f1bec53c429d813e2a62137c6bf286d0026004826e824b002409240fb801203ea13fc0090ff109ee00491be83ab00240ea4279801228ba02bc00900ad0036004800c84e7002485e426d801241c2134c00911a1098e004935c828700240a140038012000a12bc0090f6d094e004932e8473002468d4237801241ea116c0090e79089e0048766844b00243b2422180121da210dc00910e10856004909c8407002443441f789ae25c20fac589054107be7a382aa826710d4429406380c604cca2941e98a6a)) (q (ReplayFast.packedGroup 6 0x1c62c82e700b6076c25a804301f2088c06d8057044e08b43b991108153000c36986c30d7a0a2c13b837b0539028600e8c968017002c0508009003a1c5435786bd0e621c5c35f86c30d82339c65185bd19c6337c668868d04b23fbc79940a181423394005c0030e2e1b4c36a800b0a7102862248009003a1c54357806b80061af4369827704dd00d6001828b19650026004800302e60a2c6724023800605cc0b38c38801300d400e8c97004632c406f800900061b4c65b861d04ee0a0c2f485f7000e31ac65682e30446129410d8cb302de057462c81cd1889008e25e800301da1394004c0090d3a32da004c003003a1c5c78f8cb3001232b42fb9133001705bc2e0400999621b5423094028007002c60880090daa1b4c0018c0b27be3024230800f181d002e004800b0046000c8958cc480070024001801d0e2a05042d7806a8047002c0118003003a1c54035cf1f130e1aba011c6d50da61c3404580090016000c03584c50e2e1b047f785af0341002e004856d0da61b5421e82010016119c231870d199e16bc788839480171b5421e820100121b4c005800f8b5e14e2004c6d500460024172800f0012000c035cce50c2e44ba004c6d5087a003c05081710166008c001801d01a205040048c5718c6057c06b869d187a31940ed82e7096a01ac07d8c5280d70a0463140098daa1b4c386859d08c600dc00e871500121ab466a815f189a14a40cc804b04ce01aa004c69d006e118c06981d101aa137c2ce80590152335c17384b502d603ec0048c3718e206640d38d33184102a601b81a9096a12b40548cdc835307440ea81a905ce09d464841a983a2035413940d383a2035400e8ca70d3a32a425a8273003a504c13a8c7c81a3034406984b5095a332c66091cb0cbe3b2a069c17118b6034c665869d1991034e0e8801d1936035c38a864b05ce1ab407d828118dd03460b88c5b03a2007464d805901a232fc34e84b11996015c3bd815f188e149c0b58b89186902ce0508023001e000c0598c4b02be338a059cce302e231840e6801d194a33a434e8ceb05ce035c9ef8cc7006e118c1398cd3095e3364054c61723950286011800f00061b54659814109ba10f46558463195a32dc30b845c806b1b4c36a85391965008e6088c130046003c5fd86d30daa14e40508c0b0a4e00d460240a18daa1b4c21e8c090e1a132c22487051e6a11b201acc0b0962017c00e8c0300061b542dd843d17fa30240e88c15081a1a7460b80570f96114c13a824c804730140af8c10801f000c00e87150d5e3c7c4c38023047e50bc38b86d30daa003a011c7170da61b546088c05001f14e40b885c0801732fc66184651811000e36a800b27d6002c60a93f10006002c607846118163054369861d0bee305c25485e91822008c06f800f180200741468bff02be098c5fd81cd02e22ff2005c023001e000c00e86d32852002c6448ce10c3a17a46588281006a31ca005c00f0daa119c005843d1905002e23284670016505c1408cab0daa08f4656400b80460b8c233800f000600743698291051a1874054800b18de31d49ee80a12256057c60e8c7b18ee30fc25481db118902a62f4801d285200d605494108047000c00e8ca11806007423393df1935003e001800f19c209d4658400f801e008c01a80b301a60e3c7e140d384ea00746538c7905663252059c03504ea008c00e81a9001e02cc7e1836506d600740018059194e32f462681d904d20a8467640b3806a09d4011801d000606a4a14800f194e31e464a94310542472c676909b19b500d6011801d001e1b4c4a14023835209aca0b400f800606a400785fd19c21b5423382ae801f000c0d4943104ea08fa005d43b18e5000e0018c1101a6000c63a80030da6339430e85e9001617f425c801d1946322c12193f31845002e36a82e48007003c00580d3003a1b4c36a80030c3a0d9414887cd005a111487980d08007000c011856d001e0a1c069801d0bd202cc0e38c6b18b2325c1be8cb9006a03540e882e712ae09ca0e3c287003a09d40af81c718d2315c6548c7d188612d4a098202838f016406b81c718a631ec63381d1096a015c8658252838f071c25a84ad1922337412194211851071e06b81c718aa30f40ed8262838f035c0e88263192231041738202816700746538c7918c60a5c676815f05ce12d41018c4c80070774011800b001e034c00e84bd22260b1400183650165000e25e91130da61b540e385f90a720e3c0af84bd222617a41838287003a1b0c73183ef1b860eb40e48ab904f2000c6388c5d190a3334256827a8007035c2588003187e098c62040038962149c0018c872896313a13cc01d193a310c628944b193d0776011856d0016034c00e86bd0da61cc40ee83650c3a0e3c16241dd804615b435e8731001e034c00e86d30daa02cc30e81c70bf2077464e8463087a326a0eec56d0d7a1b4c36a853900021cc433885e9050e0bd406b856d0d7a1cc425e86d501164fcc00e871505ba077415f8c1f18363084171822303a212c410d41dd8da61b545248a3f27fe28c2059c4bd003a1b5414882cb0c0a33f4016845e8047002c00780d303ba02cc01188890d7a1b546748731038e334c231843d198d02ce00580d3003a1b4c05980c7060e0bfc18184e9052216bc30e8c77194a32346758c930bd2090c41e8c250c46) (q (ReplayFast.packedGroup 6 0x217440f804b0482027c10c8d3e8077027c382885d103e00ec120813f02b21f3c382885d103e216c7e580211e1205042a180750315056609f870510ba207c01d8241254a008442d8fcb238634fc0a0892f00ea021201dc70510ba1fc404f8159001e500401d801b14f61c14432881910c61f5c42e87e5103e1f540a0403b804200ec0254159804203840254143856e35cc58e414181160c4a09fc13f04820274068c70510ba509421b80d0827f1d4402540d1903e4a9470f9424804300841788f7f01a103be2ab800e81a3008417882b901a206bc04f8231010a193c326877f158d034637e819d0042027c178870510c61d2c348868f01be2174418881f07e208c404287ab0315033e6d580ee8043027c022823b00421c1442e87f1019e08ec2b3813f01163af49c680d126ce005c6ed81412802003a0a0c345053d033e067813f827e027c4ee823a827f02bc04f823b26ea04fc0ac800e827f027c7a280af027e40049ed413f9d7a41049ba8149068a011209bcd8505b1048e1eb83b4823b227c05240e18c8e038203dc07b07b904567a88f4b0a7e3a42085c0010b1607d2084c103047503ee070800e81db20c440f85cb106e4bda001c003069103ae0018f0681d3000c2c340e180064cda06ac0030585034e0018a3c81a3000c8ea40bf8006155205ec003226902ce00187ac8147000c721407780064472036c0030e35011604f806d05e2011400180af0676048447a8fa30dc20b84253938c808b02bc19d82f1024201dc022929d03464d2a022c2f1056e02bc03b80010146129c0228b0e81471b6c3708ae080ef0bc4007806d01160adca0087f710ca410450b8ae080db0bc400180af0676048447a89dc80af1984398402380061d441d08e712122480c2b3821d00da05f417c8d510e52042c1d68129023a1eb405e8648801f008c0598057001e01dc26587a5166a134458840778166015c0518b3b004606e405f80b300ae01dc18e8b35165e0c3c15b40a38166015c59780a3166e008c0dc80bf0166015c30c81370d4e0adc1878b348147008c0dc80bf0166015c0518b2e816703440598023001e034c0f480e100362e0c1e084d10bea0422069c00f00460e9410680b30866141406a868b087a034a06ac023276e06ca069c0d1016613847a684d109a62f2a068c02301d6003a059c023001e03ac059802316ce2d3406881b9086e02fc5ad83a510923fec5b440d196d6003c0118b6712222d6c1d280e11c3a0f0437480be8167008c708800e815306343ff4057813e015a03ac645054e213c0c6817705b5015e02b8a59004601d43a28aac80eb015c52c80231bda2ac403a81b9017e1724054825507e61f82054c05714b2008c6f68ab1072206e405f89d900461bcc054407580ae29640118ded15620e4437981b9017e01d455686e30ca61a44423884310423f2c288927704aa02a61e0888080eb1d140114057813e3c7402b809f1562003c01181b9017e0f0c373835b07e229fc03a9359054e024c26a80a90d9a421c052864b08e239f4349887306121f9487d8083093502a615386450762370c12d8307049501d604f8a7f00ae2ac401181b9017e13ac042406b8c9e021202bc023001e04fca23864722d606e405f809f033635f41928a8f14fe132c32584391cfa21cc3f28831093e020c95687ff11d100ee0018368806b06341ee402380ea008c36e809f0e02217440f85a914fd008e0078035004602fc03a803b013e011c5564023800601d40118057024200d400780af0ace475202bc34500ea1c1442d8fcb10ba20c402b923100d606da050c3f5242101ae02b80750e0a217440f8035001e011c035943f013e29fa035c09f151d015e035809f00ad016e1e0822e80af021401a81fb001d00d603a80350e0a217440f809f010a20ac53f4035813e2ac403a805b2082216c7e5809f004629b4035805714b2058c689864b0069015e035809f116e015a035c0230245016e04f8023017e29b478e80ab001d015e002800e806b482c556402380ea008c3a182f0804701d404e8075001e3e6c27682f0803b192c32981ee801f027c4cc83bd14da003c55981030372007455880230a62024c53f8b3909c216443e9843503563e3428a8e48804726640078ab3077a29b400e81b91562040c547853701261f4c99a401d9332003c5598631116e0ef4536864701d1003e4cc870510ba207c1de8a6d013a08540c5400b813e012c120870510ba207c11d9093254a39ac1e38d3c8013027c045833b07ca3b8c98d86f7179a19b402580090b26000c2b08e431cf100261dc818680070024001800b05160574659400b8012000c0ae8ce48013002467280350013002c0048003003a1c54011800f0d5a015c36a8ce1058e335202bc0ed2891003e011800b0012007436986d50e2a015c00786ae80af0024035402380160024001801d0d7e1af436186d30daa1c540a0912b1fde18e40b992bb00ae09dc1bd81210045015e00e92bb0e2a002435f86390da61b5408a80238e1a32aa005c05b0012007438a80570d5a002c001871702e605b40118ce7194631246718c5f0b7e03e417384b51fb6050c2938cd080b732dc02bc00305060a2c02d805718d5016e00181691965015e001828b00ae05bc659405780064f7c13b828b003a102405481990142002438b87151972311465a8cab0306) (ReplayFast.packedGroup 6 0x4b1c0424061813e0244042800f054e09942e582ff0532021c0198647012a0fa44268089019e02d40468247026e090408b925d103a209441387f72536142c0304095976a0282044c3e90271021e19280870112191c0598f9501d600cc067809505b20b5c27a80a9068a0d340838281029e05d2054c3b7177a396c1408174812b0c9404386470166049c14c82a7075209942868f0d1d41022632380b3024e3cb441a86b2810f0c9432380eb1f2a02cc04880b105320a9c067826525ee20744139199012a0ef4068407784ca1abc32580cf1d4100ce1928033071e02440198077010e078c105813907de096c18382ff269242040df4033806601de04f8091010900cea2c80770782024432380a907ce0c1c17f83e101121ac49a4803316ea06f40dd81b1048208cc1c08617005604741a08265021a0102054d459010e078c048820b03fe04e412d80a9010e01dca2c8b75041607fc0658265176a035c071893b001e033c21e8f4b1ea214f42398ed700c1038e262815081af079448440cb810e05bc5da80e280ef021c0f1809101e2087ca2c813900ee05bc4b581531c2a24ec089407783c6024404380f1043e191c0658303011206f403b82948197078c04380f10122087c09c945907be054c69583ef09420d6c5da80f12242033c21e8f211e923d547a8831f1ac20b9c0ad816501ae397c71580f9019504e6a2c864707ce213416a8d94810f191c04380a281232eb40484135a5ee20943f587f727f65004030409181220e8429c80e3819e075a048cf95026a21341d0892d0f3a07cc08e813922fa132c07182a70782464c007809104ca0f5c04982370cd2010a09cc3a10f3a04744968205042e04d41e09193001e213404892af0652191c32583711baa09948d3809301c621dc2898299008610d47504135874208d200ecbb507e20212004c009003904be00482c08257002409541218012262a04bc009012d02560048094823b0024155411380120ffa07ec0090f6903de004897a81db0024a1640d180120cc2067c0090e1902fe0048b1e815f00241cb40a180122d2204ec0090d75022e0048fa0810b002472940758012247a039c00911ad01ae004896480d30024553406180122d5a02dc00915110136004891c8097002453b40478012298a022c0091531010e0048b8080830024569403b8012268a001c6f707ca3b8c5e69053068a0ecc051811301fa000c0cb403580122b4c03580fe804313ec0074017940e0982002c3e300090046193831707a6064c1da400b814a0a9c05f4009808a00840058011009600d4382885d103e027c44680088023008400585c50c8a513c026400b8012090412287048013002403082f08013005c004800b02421c141a2885d10be207c41880110b964a9403a82410096479c2188a8a8023005c0058b5f0dbe2c5c090870510ba207c1a28f7d002209048f380848023005c0109263085204e40c5400b802e0084322800b161e0ef48b589c08017002c010864522da005a005c0210c8a005c0578627068a213c90483c1269645ac0c0800f249e4f6c3124009802e0084005800900220cec02587050482217440f92a500763e540208b1d161e2c5c5898e7b109d010600b80210016004419d804b04821c1442e881f254a00ec7ca9193013a393c0078b5f24e22dc201dcb19013a2de2008c00b002e00840088b1916c20bc416494231c9e2dcc938800e8023005c42680208013002c00b82b900122c62005c00b013e005c008800980422134004400b8086410442e881f002e008401d800b1f2a2de497b92a50852090402581390021002e01d904110ca20640058b6116e60284020400b87e20484820885b1f962174418871d002e01a4039886f00b615b47c585510016011c0974073802e0fc40908069068a4104432881910b63f2c42e88311006207c1e0932d0762060414c8073254a3e2ca0582410e3e012c0238191027a40b4007407396be2dc485a8573001e413494c89c480d31c7403983c1265a10040344073a082217440f8017004221bc2b6809900b64bdc9528429048204e4025405b96be354c5b8403b802e008401d884f078221bc7e6864b054a125c020805b001e379c716405b868a513c06780732312012a020cb611aa62dca01dc0210e3a0fc4057833b026a3e540084017808a022c010870510ba207c01d80170082191405c805b0f9e090401a804a80b7010400b805b00421914382885b1f962174401881f068a213c1539209078206047e6878d0c9618f42389197001e00c42f0804a80b7010401d808b0042191405c8061002e1c1442e880300b60d149048181077a272c018811d2796003a020c03b0e0a022c00b804110be027c1a2808500222a2c03ac6db01ed0106382885d103e0c4435a804080c31d0c010405b8116050a020c439013e0102021c09f1515005e021803b16aa022c5ac801716a21b6c382885f00420d1407b8b53109e016c90540438076010c04f8a96808701d409f8043001e027c042809f01161c1442e883100c22a6a021c075027e0d14045870510ba20c4401881f00420ac406880ed126a2e642e592f708e64a6c021842f05320a6c1db84f924d903b61a2870510c61d2c42e80ed02922e12068c07501a204fe1a28021289e1c1442e8803103e482401a803103020474120800f08e2151c2f140758e0a)))) (q (q (ReplayFast.packedGroup 6 0x2eb404f80f7140e008a004c00901dd004604f8ac6801f160c007400b8ac6003a004c561001d00161d0941d0389000600282650012000c07f805b0002024c26a800b001e11cc95e80688017004403480010126016c004800301fe002c02280ed0f11002e004800b0dea0054325919f000a0d2c04240158012000c07f805b000a032413240118012002c37a805b000a0994039847108e6003c719804b077a00ec4c185ab0ac6014c367806d059a0a8c06981290cb1002e004800301fe016c000809309aa001413285cb023a19340d281b51c7203b40078471253238cc042400180b600141328009000603fc000800f08e6002c08e864d086a4b62005c05b000a099400485cb000603fc005864b1e2d002e004800504ca000c07f805b0002003c23992ff0ada025c40387e912e9002600580ff000a0022005c05b0d16001401a80108013024404280910096000c0208647005e02cc049801d008a00246ac800f00160ed41d88181068a2584023400b805e00246ac800f00060244025864701660074022809304ca172c02082990016011c37383c3047242b419b8e3e801700bc0048d59001e000c048804b0c8e02cc00e8045012609942e58041265a060401e805a801300bc32380b304ca172c001804108e23e1c04c8425083a15b42008cf307664cb408e86c9008e27ec3738474800b01cc153800501fe024401780851aba431c1da84c3176e06241958015011a219a002c645054e1a2c0398005010a01c402080090462011c373800b001e0c8406082410062482c2ea86750ce60294238803310e61c84391857107820824049403186420304120868b023a1e8c0884005818601cc002824900610016025800501560102002c8730c8a0a9c03980091cfa001402340318016003c40f8803007200c40204039983201ec8eb811c8067207c01980411832470c08e40339006002c00780319d5601a2014caef00d100462698041258a210c7e588450fca10d442a82650bce0904008802900960c847de809a80530f0473e884f008d00462698f170d6a2102005c00b07ba19142e280310182027c1538029138e004404240298052020c2ea80cd0239002e026809f057a00cc01c80a50016120435c4033854e1b342ed8d450065013602682410052421c32585e6809b191434580b9054e1b342ed8033876e06540cf4029813e016a00ad45f06e1000e00a861b000600cc04f8bb5023600a4070802f01ea003c39a82650ada01145c7805a805300a41f88043813e022a014c09f1076012c00180330122052a001c003013e08ec0018015006618041eb930f059e0aec99e869f0d4a01b439987370a961b240f5802907f5000e00180331b61000e00a809f0006186c04881e6804f3acc3848ec4802b009c00a86471dc1009e01980150232009c377809f025d009e00a8119013e00cc021802716b9010e00a811900661e2c38c82bb01a9009e00a86b3145204641eb930f25d60ccc9ad8050802b00540198b8c802b00cc4b58033004e013402b80430c8e028c00a8adb0d5a039c325886704a20a64120837904c9005600a8db923021a84017873680af220c3f780f31c2901361eb82bb267a0e0c6db404380661e2a013c033013e01f403f874f02462d7404f8542802b414c1eb8667002a009c323876a804f0054019809f079a2d7200ac1e126020054013858d1c35009e01386430066027c0e9800f04ca016c21a8093031e01a2013c347002b199c0198015004e020405680bb0e9e138c021800f009a1aac30a806b04ca01d422084d11f1101363a7803320a6027c32383d716b9010e05d8033015a138c013866708ae185c35593130e3240ba019c70b013e016c019804302361c2c000800f04ca172c23980bf009a1cc42b685411db22012026c70b0002003c13284730c96199c15a804d0239010e000800f0e16010c32586670cc204741328473056a0136419881b0b51010e385809f22da191c045919f22da190c38586f5023a1b24000800f04ca172c2d4881d104e4a6c14c87ba806719843218001129e046c02b8bd5023e042a017c02f010e027c0488bb5010900be01786471e52027c0178087012200cc1f483e705aa02142a180e48067027c0178087078200cc020879b023a090404885c901da024c2f28085103a00c47e58513001d00ce0488241013e00bc01983c104ca0214026811d008606040c88061001d010e1328043001e01046f8847300b5010e2e580530ac611c40e18df10106010c07e8f90809b024404f8085005e01340c8805312160edc76581f1068a185c2ec404d813e0904132800f009a0604030c04500b613c431d404d805e0edc00782650b96021c120802f0782191c19b8345064a0b64041804d001e02bc04e812b251901362e5804301fa0532017c3250122027c042804d001e027c1d680330ac600bc0e1404d854e027c043809104ca02145da80cf009a132c09a404d80660a9c043809100c2027c29d83c1053209940428bb500ce10f40678699075a0ac41c78f4b1e9a04547908eb11d2211cc2b681cb009a09a439340678122021c14c82a700c21c7404f808505fe0fbc5c68647176a01da030c09f00c20eb4019809101120214017c2a707520a8c1d682ff00fe021c048898300ce158c1c6808d011e2ed44df802f01a610f40f880b7098213140f640898122) (ReplayFast.packedGroup 6 0x1324002814f1eda3d0c7338527028d003602884cb0012016c02c8f4f1d6e11847ac845d2266131c0028f6d0b862c9c2cf803280130144004806309c2005c0048063013e084a004c05900460014025800f001205ec00a828304ee001c7a18e311cce3b4c216800c8013083c0048023018a016c0ab814f003e4dac18f40159e9e002421e400f813e00240078161007a1b243638023018a016c031820f003e08a47f185b9096e03bc00e802c801f43bc10794668013014400a8023005600640bd800f00620024460400f825a0172004c023005605ec06280310d924dac096802d001e4e14004402d80b2008c0628038803301640118005002a02ec0b080490a361b1c018801900b900ae00a810e804b024c26b8ac28047018c87b804b00b6005c011815702c20a2414182771e4e38c406f845d1cce005c02d806300b2004c7ac9113109612947a18b6f05d63c52011cd6708ce11947a784591eb1007e034809f08b600ac09d817e801f031494f8023001d006601680250032007a000c19b000101ae9a1800080d324fc0004005800a096a033d0430001018e2bf800080c30f54000405d800a281202dc711000101667f2800080af00143154055800a4dd2029d3530001014697d8000809b14dc000404b8e260002023c6f30001011600281f88087001415b4041800a29c201fc00514f100f63878000807714d4000401f8552007a01cc005122d00de2fa8a8c8053001421b895d1bb639ac0558b44802f000401c8041006e01140148016806f0004020835b0076001c01c8f650a6e3fbc7b080431e4a0b8c01e80371aca05740b4816f050639940e08e2f1d6a4fe407c80a7039a095c2568f66806f00040218f25007a00ec00382e3008200e47b2853526aa186411e845d22663d342508f67006e09cc7b281db03a200fa020c041008b00e41418f6880830004021804100763d9429a82950c3211740a84043807209f47b44041800a000425080391eca14d479280411e82096c37793530c320a0c45c8150808300f401d800705c601747b28041044a08843a982ef1cca05740aa815b1aca38bc2e98eb480833d940ec81cf007f39940ad8eb4807b3d9416980db02de3ad201dc03904d63da201cc0010072186c7b44039800200147b2853500760954021803d051a0a4c30c803f130e11742e68f6b0176031c05a8038807f000401e80411ec900f601e82891ed100e60628f4d066a00e432281fc807b00047b2815d1cca05a471780f91da200fc0b78eb5039a00f47b0803b0446095402e8f25051e0b8c06d86190c6e3d5c937913308b63dac57b840b04d9010e000803d1ec23b4401d82231eca1bbc9a9861911723d5c021815d02d205bc1448e651c5e3ad479281cd007e03e406d82e30c6d010e00086ef1eca4d4c30c88b9008314d40a8403d80023b4401d82231eca14d47f7803d26a6054400086191eca3fbc7ab808102ba05a40b7806f051239947178eb51e4a03e40e680db05c604947b586811e2634647a08dbd1ece12c42938078807b3d947f78f571da200ec1118255007a3da40208f25051a05740b78e651d6a073406d81251ed608aca1e86810c3e3d043d48f12808300047b28fef0a6a0a240a8403d80021bc430c828f0c1a183c17d85d51c9500ee003803b04ee3da201dc0011da23d9429a8d6500b200ec38382710c323c9416993c10ea605449378fef02f203a47b58f6104be03641b682e7232239940ec8f40807700049aa825d276205e201cc4370289002606280b5018e12ec0044033813e2afa013c00107aa11440138ec8806320fc000402f8dc61b9409e40058002027c01983a5040e024c002802f151a00e4552402f8002027c1038093000a07dca0e8033007a00c453d802f1505001600280008063000404f82070126134401e941d006600c454b802f158500c6000820709c2027c04984d1007a5074019803100761bbc1ea843d049e3e0c3f89009008100ee000941d013e081c049803300762a6a018c001013e081c049803d283a00cc2b988ab0b4200c45494041813e00cc1bb403d813e00cc099403b813e2aa45688ac709ae00ba002cded000900e626b843723b6204c2b54035a26e0002004ce15001100ce0f48000802b000443f8001074e0004019870f0d8e005428b89d10ad21c649b5817f09ea24ca019c00100c615a40844015800206b428c932700660e9c000870f0e261c44379801509ea0a0c144825080670004010857f09c100861d38000802b000408185090451002601080088003027c0008014806340d4804402fa01248bc7dc4029868a015437989d10179008e0ef9384802f3d346b284631ead005607b8023002e000400a82610f4d005e00080150202027c03480ed008a016c80487f1102600a432180168053024c07f841309aa04744b48f0b0081005604f8001002a022a007c00f0b79008e0008042802f03ec04f804509e2024c00b80410ae2008c07f805b09aa000408088a711ba3a6408e881108e217547e586390c9600a2011c0010ea2010a00bc0fb22d6046c00080b30202027c04583d7233e4d6c00b8b2b0421005e000809f01160b44184916b0236467c325802f013a008c00b8337023a1724348884510a21bac090402f80060672011c0b3013e000408089690115005e000809f002e022a000c09f000100760829384802b)) (q (ReplayFast.packedGroup 4 0xd4017809f012615cc005809f086e00948fb4001800e00d4001802f00120004022809f012601042b9800b88a210dc80c4001800e00d4001802f0012027c21b80930002013c1e182ad00aa0ef4051800b132d000604f857323ee406426583bb08a200044fa40078012003c001801b000e003404f8a54801b010c04f83c3006e132c0008e04800f000c0078009003600d404f8a8d030a04c454b400380120044001800d000e00440048003013e148a003c01100060024270800708a2004401a806100a600540138013002e0a241fc8f22802f001401d8150802b001401d8011006a0184001800902de0e72008c007000a027c2e4803b15362aa44478a8a800f004c01a80090022000c002809f01262b0c012803b152610dc8ed8813000e169a008c0350021004e022809f007e00d4002809f002600ec02184ef0051004e007874d0085003e01d800480130134002c0510009001e21b91db07f24b92002c00500b6027c0208005008a001c00b805b225e4592002c06300b2002402b8007002e00142724009801228cc00380170012018c1c5804b05121a5a006c4e1002d001e004805b001a173475b80dd00a2132c03180591eb2017c25287251ede0a2414182771e4e3b4c009800704464dac007911310963d0c5198f15039e4d92007c059018a) (q (ReplayFast.packedGroup 1 0x13dc1a280e8800700140ae8001008e0d141bd827700d5000604f80350006001c000800b008a04f455283bb086e013c4588064801700240018001000e) (ReplayFast.packedGroup 0 0x21001200d40018001008e019c002803b087a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34524 : (runProg 6 (evenMask 217) (s34524,get4 s34524 0) p34524).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4605 := (m.poolC true [42, 52] [2] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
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
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h36 h44 h50 h52 h64 h76 h84 h93 h100 h102 h107 h114 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s34524 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3733,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z787,(R Z5211 u102 102),Z787,Z787⟩,⟨Z1649,Z5978,Z1649,Z1649⟩,⟨Z2655,Z7017,Z2655,Z2655⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3935,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1011 84),(R (R Z5366 u26 26) u102 102),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1914,Z6414,Z1914,Z1914⟩,⟨Z2873,(R Z7297 u28 28),Z2873,Z2873⟩⟩,⟨⟨(R u1 Z404 1),Z4451,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u71 Z1171 71),Z5499,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2126 121),Z6731,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7613,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z599,Z4927,Z599,Z599⟩,⟨Z1421,(R Z5752 u102 102),Z1421,Z1421⟩,⟨Z2427,(R Z6861 u52 52),Z2427,Z2427⟩,⟨Z3430,Z7788,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3778,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z811,(R Z5260 u102 102),Z811,Z811⟩,⟨(R u65 Z1701 65),Z6074,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2731,(R Z7097 u28 28),Z2731,Z2731⟩⟩,⟨⟨(R u7 Z309 7),(R Z4255 u26 26),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u93 Z1051 93),(R (R Z5385 u26 26) u107 107),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1977,Z6514,Z1977,Z1977⟩,⟨Z2914,Z7404,Z2914,Z2914⟩⟩,⟨⟨(R u76 Z470 76),(R Z4551 u102 102),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u84 Z1219 84),Z5609,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2188,(R Z6760 u44 44),Z2188,Z2188⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7689 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z657,(R Z4949 u26 26),Z657,Z657⟩,⟨(R u84 (R u76 Z1437 76) 84),(R Z5789 u107 107),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6881 u52 52),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3501,(R Z7829 u44 44),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3825,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z864,Z5291,Z864,Z864⟩,⟨(R (R (R Z1761 u100 100) u102 102) u114 114),Z6182,(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114)⟩,⟨(R Z2771 u125 125),(R Z7154 u44 44),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4295 u26 26),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u30 Z1090 30),(R Z5408 u26 26),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u71 Z2018 71),Z6606,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2952 121),Z7465,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z512,(R Z4603 u107 107),Z512,Z512⟩,⟨(R u121 Z1270 121),Z5636,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6805,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3323,(R Z7736 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z5003 u102 102) u107 107),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1553,(R Z5814 u107 107),Z1553,Z1553⟩,⟨(R Z2504 u128 128),Z6898,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3611⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3861,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z952 84),(R Z5324 u26 26),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u36 Z1819 36),Z6338,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2853,(R Z7250 u28 28),Z2853,Z2853⟩⟩,⟨⟨(R u71 Z361 71),(R Z4334 u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1132 7),Z5442,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z6682 u52 52),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u57 Z3022 57),(R Z7557 u44 44),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z583 76),Z4666,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1361,(R (R Z5722 u102 102) u107 107),Z1361,Z1361⟩,⟨(R u126 Z2380 126),(R Z6840 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3375,(R Z7754 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z736 71),Z5052,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u93 Z1590 93),Z5846,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R (R (R u50 Z2581 50) u52 52) u54 54) u58 58),Z6964,(R (R (R (R u50 Z2581 50) u52 52) u54 54) u58 58),(R (R (R (R u50 Z2581 50) u52 52) u54 54) u58 58)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3739,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z794,Z5218,Z794,Z794⟩,⟨(R (R Z1658 u94 94) u128 128),Z5998,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2660,Z7022,Z2660,Z2660⟩⟩,⟨⟨Z269,Z3967,Z269,Z269⟩,⟨(R u84 Z1015 84),(R (R Z5371 u26 26) u102 102),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R Z1922 u102 102),Z6430,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2877,Z7337,Z2877,Z2877⟩⟩,⟨⟨(R u65 Z422 65),(R Z4514 u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1182,Z5506,Z1182,Z1182⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z6738 u28 28),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3117,(R Z7625 u52 52),Z3117,Z3117⟩⟩,⟨⟨(R u93 Z628 93),Z4934,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u84 Z1425 84),Z5766,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2435,(R Z6865 u44 44),Z2435,Z2435⟩,⟨Z3446,Z7803,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3786,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z823 1),(R Z5266 u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1712,Z6098,Z1712,Z1712⟩,⟨(R (R Z2743 u54 54) u61 61),Z7123,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4271 u26 26) u102 102),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u93 Z1060 93),(R (R Z5389 u26 26) u107 107),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u7 Z1987 7),Z6530,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2923,Z7427,Z2923,Z2923⟩⟩,⟨⟨(R u76 Z477 76),Z4562,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1223,Z5614,Z1223,Z1223⟩,⟨Z2208,Z6774,Z2208,Z2208⟩,⟨Z3254,Z7698,Z3254,Z3254⟩⟩,⟨⟨(R u30 Z664 30),(R Z4955 u102 102),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u93 Z1484 93),(R Z5794 u107 107),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2481,Z6886,Z2481,Z2481⟩,⟨Z3517,(R Z7835 u52 52),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3829,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z895,Z5308,Z895,Z895⟩,⟨Z1765,(R Z6218 u44 44),Z1765,Z1765⟩,⟨(R (R Z2821 u102 102) u114 114),Z7164,(R (R Z2821 u102 102) u114 114),(R (R Z2821 u102 102) u114 114)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4299 u26 26),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1106,(R Z5412 u26 26),Z1106,Z1106⟩,⟨(R u71 Z2023 71),(R Z6622 u52 52),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2957 121),(R Z7472 u52 52),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z519,(R Z4618 u107 107),Z519,Z519⟩,⟨(R u121 Z1277 121),Z5649,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2321 u61 61),Z6813,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3328,(R Z7741 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z705,(R Z5010 u102 102),Z705,Z705⟩,⟨(R Z1574 u29 29),Z5819,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u57 (R u50 Z2509 50) 57),Z6920,(R u57 (R u50 Z2509 50) 57),(R u57 (R u50 Z2509 50) 57)⟩,Z3644⟩⟩,⟨⟨⟨Z141,Z3866,Z141,Z141⟩,⟨(R u84 Z999 84),(R Z5342 u26 26),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R (R u36 Z1839 36) u44 44) u52 52),Z6358,(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R (R u36 Z1839 36) u44 44) u52 52)⟩,⟨Z2857,(R (R Z7255 u28 28) u52 52),Z2857,Z2857⟩⟩,⟨⟨(R u71 Z365 71),Z4350,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1141 7),(R Z5463 u102 102),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2081 u100 100),(R Z6702 u52 52),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u57 Z3032 57),(R Z7588 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z587 76),Z4695,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1374,(R Z5727 u102 102),Z1374,Z1374⟩,⟨(R u126 Z2393 126),(R (R Z6846 u28 28) u52 52),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3385,(R (R Z7761 u28 28) u52 52),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z745 71),(R Z5195 u26 26),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u93 Z1595 93),Z5850,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2613,Z6976,Z2613,Z2613⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3758,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z798,Z5237,Z798,Z798⟩,⟨(R u1 Z1672 1),(R Z6014 u44 44),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2664,(R Z7029 u52 52),Z2664,Z2664⟩⟩,⟨⟨Z294,Z4103,Z294,Z294⟩,⟨(R u84 Z1019 84),(R Z5375 u26 26),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1931,Z6446,Z1931,Z1931⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7354 u28 28),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4524 u102 102),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1205 u20 20),(R Z5600 u102 102),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2171,Z6743,Z2171,Z2171⟩,⟨Z3121,(R Z7645 u28 28),Z3121,Z3121⟩⟩,⟨⟨(R u93 Z635 93),(R Z4939 u26 26),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u84 Z1429 84),Z5779,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2448 u107 107),(R Z6870 u44 44),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3469,(R Z7812 u44 44),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3803,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z843 65),Z5275,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u50 Z1720 50),(R Z6130 u28 28),(R u50 Z1720 50),(R u50 Z1720 50)⟩,⟨Z2755,(R (R Z7133 u28 28) u44 44),Z2755,Z2755⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4277 u26 26) u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1076,(R Z5394 u26 26),Z1076,Z1076⟩,⟨(R u7 Z1995 7),(R Z6550 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2929 u128 128),(R Z7445 u28 28),(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R u76 Z481 76),Z4575,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u84 Z1227 84),(R Z5621 u107 107),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2280,Z6785,Z2280,Z2280⟩,⟨(R (R Z3258 u125 125) u128 128),Z7713,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z680,(R Z4980 u102 102),Z680,Z680⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z5799 u107 107),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2487,Z6890,Z2487,Z2487⟩,⟨Z3546,(R Z7845 u44 44),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3835,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z907,(R Z5314 u26 26),Z907,Z907⟩,⟨(R u36 Z1773 36),Z6250,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2829,(R (R Z7168 u44 44) u52 52),Z2829,Z2829⟩⟩,⟨⟨(R u7 Z337 7),(R Z4305 u26 26),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1115,(R Z5416 u26 26),Z1115,Z1115⟩,⟨(R u36 Z2041 36),(R Z6638 u44 44),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7526 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u76 Z573 76),Z4635,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R Z1336 u94 94),(R Z5712 u102 102),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2334,Z6822,Z2334,Z2334⟩,⟨Z3341,(R Z7745 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z714 7),(R Z5027 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u93 Z1580 93),Z5831,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u57 Z2518 57),Z6926,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3651⟩⟩,⟨⟨⟨Z194,Z3881,Z194,Z194⟩,⟨(R u84 Z1003 84),(R Z5347 u26 26),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1871,Z6374,Z1871,Z1871⟩,⟨Z2862,(R Z7270 u52 52),Z2862,Z2862⟩⟩,⟨⟨(R u71 Z369 71),Z4356,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1148 7),(R Z5477 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2089 57),Z6715,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3046 121),(R Z7592 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z591 76),Z4707,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1381,(R Z5734 u102 102),Z1381,Z1381⟩,⟨Z2404,Z6851,Z2404,Z2404⟩,⟨Z3413,(R (R Z7765 u28 28) u44 44),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z751 71),(R Z5200 u26 26),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1606,Z5870,Z1606,Z1606⟩,⟨Z2640,(R Z6994 u28 28),Z2640,Z2640⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3762,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u76 Z802 76),Z5245,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u65 Z1694 65),Z6030,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u84 Z2701 84),(R Z7058 u28 28),(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4218 u107 107),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1023,(R Z5380 u26 26),Z1023,Z1023⟩,⟨(R Z1947 u54 54),Z6498,(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨Z2907,Z7378,Z2907,Z2907⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R Z4539 u102 102),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1212,(R Z5605 u102 102),Z1212,Z1212⟩,⟨Z2183,(R Z6754 u28 28),Z2183,Z2183⟩,⟨(R u126 Z3207 126),Z7668,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z652,(R Z4944 u26 26),Z652,Z652⟩,⟨Z1433,Z5785,Z1433,Z1433⟩,⟨(R Z2452 u107 107),Z6877,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3475,(R Z7823 u44 44),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3809,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z851 65),Z5287,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u50 Z1729 50),(R Z6154 u44 44),(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨(R Z2766 u125 125),(R Z7148 u44 44),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4286 u26 26),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u30 Z1081 30),(R Z5399 u26 26),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u71 Z2010 71),(R Z6566 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2945 57),(R (R Z7451 u28 28) u52 52),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z485,(R Z4591 u107 107),Z485,Z485⟩,⟨(R u57 Z1250 57),Z5628,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z6791 u52 52),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨(R Z3263 u125 125),(R Z7723 u44 44),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z687,Z4987,Z687,Z687⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5810 u107 107),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2495,Z6894,Z2495,Z2495⟩,Z3560⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3854,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z940 u20 20),(R Z5319 u26 26),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1814 u100 100),(R Z6310 u28 28),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2848,(R Z7217 u28 28),Z2848,Z2848⟩⟩,⟨⟨(R u7 Z341 7),(R Z4311 u26 26),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1126 u94 94),(R Z5434 u107 107),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u36 Z2048 36),Z6662,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z3018,Z7547,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z578 76),Z4655,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R Z1340 u94 94),(R Z5716 u102 102),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R Z2344 u125 125),Z6831,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3355,(R (R Z7750 u28 28) u44 44),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z722 7),Z5037,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1585,Z5836,Z1585,Z1585⟩,⟨(R u121 Z2548 121),Z6940,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3658⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3885,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1007 84),(R Z5351 u26 26),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1894,(R Z6394 u52 52),Z1894,Z1894⟩,⟨Z2866,(R Z7276 u52 52),Z2866,Z2866⟩⟩,⟨⟨(R u1 Z389 1),Z4431,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1163 71),Z5484,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2102 57),Z6725,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z3059 121),(R Z7596 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z595 76),Z4727,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1390,(R Z5747 u102 102),Z1390,Z1390⟩,⟨Z2423,Z6857,Z2423,Z2423⟩,⟨Z3424,Z7777,Z3424,Z3424⟩⟩,⟨⟨(R Z780 u12 12),(R Z5205 u26 26),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u30 Z1620 30),Z5958,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2646,Z7003,Z2646,Z2646⟩,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3735,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z788,Z5212,Z788,Z788⟩,⟨(R (R Z1654 u94 94) u128 128),Z5986,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2656,(R Z7018 u44 44),Z2656,Z2656⟩⟩,⟨⟨Z247,(R Z3939 u107 107),Z247,Z247⟩,⟨(R u84 Z1012 84),(R (R Z5368 u26 26) u102 102),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R Z1919 u102 102),Z6418,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2874,Z7300,Z2874,Z2874⟩⟩,⟨⟨(R u65 Z415 65),Z4455,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1172 71),Z5503,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2128 121),Z6733,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7614 u44 44),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R Z620 u29 29),(R Z4928 u107 107),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u84 Z1422 84),(R Z5753 u107 107),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2429,Z6862,Z2429,Z2429⟩,⟨Z3441,Z7798,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3780,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u1 Z814 1),(R Z5261 u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1703 65),(R Z6086 u44 44),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2735,Z7099,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z312 7),(R Z4261 u26 26),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u93 Z1054 93),(R (R Z5386 u26 26) u107 107),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u7 Z1981 7),(R Z6518 u44 44),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2916,(R Z7413 u28 28),Z2916,Z2916⟩⟩,⟨⟨Z472,(R Z4554 u107 107),Z472,Z472⟩,⟨(R u84 Z1220 84),Z5610,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2202,(R Z6762 u52 52),Z2202,Z2202⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7690 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u30 Z658 30),(R Z4950 u26 26),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u84 Z1438 84),(R Z5791 u107 107),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z6883 u52 52),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3503,(R Z7830 u52 52),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3826,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z885 u20 20) u26 26),Z5295,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R (R Z1762 u100 100) u114 114),Z6190,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u126 Z2800 126),Z7155,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4296 u26 26),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u30 Z1093 30),(R Z5409 u26 26),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u71 Z2019 71),Z6610,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2953 121),(R Z7466 u52 52),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4605 u107 107),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u121 Z1271 121),Z5637,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6808 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3325,(R (R Z7737 u28 28) u44 44),Z3325,Z3325⟩⟩,⟨⟨(R Z702 u94 94),(R Z5005 u102 102),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1560,(R Z5815 u107 107),Z1560,Z1560⟩,⟨(R Z2505 u128 128),(R Z6899 u52 52),(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3613⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3862,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z969,(R Z5325 u26 26),Z969,Z969⟩,⟨(R u36 Z1822 36),(R Z6342 u52 52),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2854,(R Z7251 u28 28),Z2854,Z2854⟩⟩,⟨⟨(R u71 Z362 71),(R Z4335 u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1135 7),(R Z5454 u102 102),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z6690 u44 44),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u57 Z3029 57),(R Z7559 u52 52),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u76 Z584 76),Z4667,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R Z1364 u28 28),(R (R Z5723 u102 102) u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2384 126),(R Z6841 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3380,(R (R Z7757 u28 28) u52 52),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z739 71),Z5053,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u93 Z1591 93),Z5847,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R (R (R u50 Z2582 50) u52 52) u54 54) u58 58),Z6966,(R (R (R (R u50 Z2582 50) u52 52) u54 54) u58 58),(R (R (R (R u50 Z2582 50) u52 52) u54 54) u58 58)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3753,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u76 Z795 76),Z5220,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1659,Z6002,Z1659,Z1659⟩,⟨Z2661,Z7024,Z2661,Z2661⟩⟩,⟨⟨Z270,(R Z4059 u26 26),Z270,Z270⟩,⟨(R u84 Z1016 84),(R (R Z5372 u26 26) u102 102),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1923,(R Z6434 u44 44),Z1923,Z1923⟩,⟨Z2878,Z7338,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4518 u102 102) u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1197,Z5508,Z1197,Z1197⟩,⟨(R (R Z2161 u46 46) u58 58),Z6739,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R Z3118 u128 128),(R Z7630 u52 52),(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨Z629,Z4935,Z629,Z629⟩,⟨(R u76 Z1426 76),Z5770,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2437,Z6866,Z2437,Z2437⟩,⟨Z3447,(R Z7808 u44 44),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3787,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z825 1),(R Z5267 u102 102),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u36 Z1714 36),Z6102,(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7129 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4272 u26 26) u102 102),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u93 Z1064 93),(R Z5390 u26 26),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u7 Z1990 7),(R Z6538 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2925 u128 128),(R Z7434 u28 28),(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R u76 Z478 76),Z4570,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1224,Z5615,Z1224,Z1224⟩,⟨Z2209,(R Z6775 u44 44),Z2209,Z2209⟩,⟨Z3255,Z7707,Z3255,Z3255⟩⟩,⟨⟨(R u30 Z669 30),Z4956,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u93 Z1485 93),(R Z5795 u107 107),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2482,Z6887,Z2482,Z2482⟩,⟨Z3519,(R Z7840 u52 52),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3830,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z901 84),Z5309,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u36 Z1767 36),Z6222,(R u36 Z1767 36),(R u36 Z1767 36)⟩,⟨Z2825,(R Z7165 u52 52),Z2825,Z2825⟩⟩,⟨⟨Z334,(R Z4300 u26 26),Z334,Z334⟩,⟨Z1108,(R Z5413 u26 26),Z1108,Z1108⟩,⟨Z2030,Z6626,Z2030,Z2030⟩,⟨(R u121 Z2961 121),(R Z7481 u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4619 u107 107),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5652,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2325,(R Z6814 u44 44),Z2325,Z2325⟩,⟨Z3335,(R Z7742 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z707 7),(R Z5011 u102 102),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1577 u29 29),Z5820,(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R u57 (R u50 Z2512 50) 57),(R Z6922 u28 28),(R u57 (R u50 Z2512 50) 57),(R u57 (R u50 Z2512 50) 57)⟩,Z3645⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3868,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z1000 84),(R (R Z5343 u26 26) u107 107),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R (R (R u36 Z1842 36) u44 44) u52 52),(R Z6362 u28 28),(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R (R u36 Z1842 36) u44 44) u52 52)⟩,⟨Z2858,Z7265,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z366 71),Z4351,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1143 7),(R Z5464 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2082 u100 100) u102 102),Z6706,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u57 Z3033 57),(R Z7589 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z588 76),Z4699,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1375,(R Z5729 u102 102),Z1375,Z1375⟩,⟨(R Z2396 u102 102),(R Z6847 u28 28),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3386,(R Z7762 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5197 u26 26) u102 102),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1597,Z5851,Z1597,Z1597⟩,⟨Z2632,(R Z6982 u28 28),Z2632,Z2632⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3759,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z799,Z5242,Z799,Z799⟩,⟨Z1680,Z6018,Z1680,Z1680⟩,⟨Z2665,Z7030,Z2665,Z2665⟩⟩,⟨⟨(R Z295 u102 102),(R Z4189 u26 26),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u84 Z1020 84),(R Z5377 u26 26),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1937,Z6482,Z1937,Z1937⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7355 u28 28),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4526 u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1207 u20 20),(R Z5601 u102 102),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2175,(R Z6744 u44 44),Z2175,Z2175⟩,⟨(R Z3123 u128 128),(R Z7647 u28 28),(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R u93 Z641 93),(R (R Z4941 u26 26) u102 102),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u76 Z1430 76),Z5780,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2449 u107 107),(R Z6872 u52 52),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3470,(R (R Z7813 u44 44) u52 52),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3805,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z845 65),Z5276,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z1723 36),Z6134,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2757,Z7140,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4279 u26 26) u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1077,(R Z5395 u26 26),Z1077,Z1077⟩,⟨(R u7 Z1996 7),(R (R Z6554 u28 28) u44 44),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2930 u128 128),(R Z7446 u28 28),(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R u76 Z482 76),Z4576,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1228,(R Z5623 u107 107),Z1228,Z1228⟩,⟨(R u76 Z2281 76),Z6786,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7714 u44 44),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z682,Z4981,Z682,Z682⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5800 u107 107),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2489,(R Z6891 u28 28),Z2489,Z2489⟩,⟨Z3547,Z7847,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3837,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z915 u114 114),(R (R Z5316 u26 26) u102 102),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1791,Z6294,Z1791,Z1791⟩,⟨Z2830,(R Z7170 u52 52),Z2830,Z2830⟩⟩,⟨⟨(R u7 Z338 7),(R Z4306 u26 26),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1118,(R Z5417 u26 26),Z1118,Z1118⟩,⟨(R u36 Z2042 36),Z6642,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7527 u28 28) u44 44),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u76 Z574 76),Z4639,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1337 u94 94),(R Z5713 u102 102),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2336,Z6824,Z2336,Z2336⟩,⟨Z3351,(R (R Z7746 u28 28) u52 52),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z716 7),(R Z5028 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u93 Z1581 93),Z5833,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u57 Z2524 57),Z6927,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3653⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3882,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1004 84),(R Z5348 u26 26),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1879,Z6382,Z1879,Z1879⟩,⟨Z2863,Z7273,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z370 71),Z4359,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1149 7),(R Z5478 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2095 57),(R Z6721 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3048 121),(R (R Z7593 u28 28) u44 44),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z592 76),Z4711,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1385,(R Z5735 u102 102),Z1385,Z1385⟩,⟨Z2407,(R Z6852 u44 44),Z2407,Z2407⟩,⟨Z3415,(R Z7767 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z758,(R Z5201 u26 26),Z758,Z758⟩,⟨(R u30 Z1608 30),Z5871,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2642,(R Z6995 u28 28),Z2642,Z2642⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3763,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u76 Z803 76),Z5246,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u65 Z1695 65),Z6042,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u84 Z2710 84),(R Z7072 u28 28),(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4219 u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1044 u29 29),(R Z5381 u26 26),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6502,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2908,(R Z7381 u52 52),Z2908,Z2908⟩⟩,⟨⟨(R Z462 u12 12),(R Z4543 u102 102),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u84 Z1213 84),(R Z5606 u102 102),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2185,Z6756,Z2185,Z2185⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z7679,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨Z653,(R Z4945 u26 26),Z653,Z653⟩,⟨(R u84 (R u76 Z1434 76) 84),Z5786,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R Z2453 u107 107),(R Z6878 u44 44),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3489,(R Z7825 u52 52),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3818,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z854 65),Z5288,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u50 Z1732 50),(R Z6162 u52 52),(R u50 Z1732 50),(R u50 Z1732 50)⟩,⟨(R Z2767 u125 125),Z7149,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4287 u26 26),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u30 Z1084 30),(R Z5400 u26 26),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u71 Z2012 71),Z6570,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7454,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z491,(R Z4594 u107 107),Z491,Z491⟩,⟨(R (R Z1256 u26 26) u29 29),Z5629,(R (R Z1256 u26 26) u29 29),(R (R Z1256 u26 26) u29 29)⟩,⟨Z2295,Z6798,Z2295,Z2295⟩,⟨Z3317,(R (R Z7728 u44 44) u52 52),Z3317,Z3317⟩⟩,⟨⟨Z689,Z4988,Z689,Z689⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5811 u107 107),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2498,Z6895,Z2498,Z2498⟩,Z3579⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3858,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z942 u20 20),(R Z5320 u26 26),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1815 u100 100) u107 107),Z6318,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2849,Z7220,Z2849,Z2849⟩⟩,⟨⟨(R u7 Z342 7),(R Z4327 u102 102),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1127 u94 94),Z5435,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2054,(R Z6666 u52 52),Z2054,Z2054⟩,⟨(R u57 Z3019 57),(R Z7548 u44 44),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u76 Z579 76),Z4659,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1341,(R (R Z5717 u102 102) u107 107),Z1341,Z1341⟩,⟨(R Z2345 u125 125),Z6832,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3357,(R Z7751 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z723 7),Z5039,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1586,Z5837,Z1586,Z1586⟩,⟨(R u121 Z2550 121),Z6951,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3661⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3915,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1008 84),(R (R Z5363 u26 26) u102 102),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1897,Z6398,Z1897,Z1897⟩,⟨Z2868,(R Z7283 u44 44),Z2868,Z2868⟩⟩,⟨⟨(R u1 Z392 1),Z4439,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1165 71),Z5486,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2115 121),Z6726,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z3069 u107 107),Z7607,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u76 Z596 76),(R Z4921 u26 26),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1391,(R Z5748 u102 102),Z1391,Z1391⟩,⟨Z2424,Z6858,Z2424,Z2424⟩,⟨Z3425,(R Z7778 u44 44),Z3425,Z3425⟩⟩,⟨⟨Z782,(R Z5206 u26 26),Z782,Z782⟩,⟨Z1637,Z5962,Z1637,Z1637⟩,⟨Z2647,Z7004,Z2647,Z2647⟩,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3737,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u76 Z790 76),(R Z5213 u107 107),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5990 u28 28),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2658,Z7019,Z2658,Z2658⟩⟩,⟨⟨Z267,Z3947,Z267,Z267⟩,⟨(R u84 Z1013 84),(R (R Z5369 u26 26) u102 102),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1920 u102 102),Z6422,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2875,Z7301,Z2875,Z2875⟩⟩,⟨⟨(R u65 Z418 65),Z4459,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1174 71),Z5504,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2136,Z6735,Z2136,Z2136⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z7615,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z621,Z4932,Z621,Z621⟩,⟨(R u76 Z1423 76),(R Z5757 u107 107),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2430,Z6863,Z2430,Z2430⟩,⟨Z3443,(R Z7799 u44 44),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3782,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u1 Z817 1),(R Z5264 u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1704 65),Z6090,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7102,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4263 u26 26),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1056,(R (R Z5387 u26 26) u107 107),Z1056,Z1056⟩,⟨(R u7 Z1984 7),Z6522,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2917,Z7415,Z2917,Z2917⟩⟩,⟨⟨Z473,(R Z4555 u107 107),Z473,Z473⟩,⟨(R u84 Z1221 84),Z5612,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2204,Z6771,Z2204,Z2204⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7692 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u30 Z660 30),(R Z4951 u26 26),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u76 Z1439 76),(R Z5792 u107 107),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6884,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3505,(R Z7832 u52 52),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3827,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z891 84),Z5296,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R Z1763 u102 102) u114 114),(R Z6194 u28 28),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨(R u126 Z2807 126),(R Z7156 u52 52),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4297 u26 26),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1103,(R Z5410 u26 26),Z1103,Z1103⟩,⟨(R u71 Z2021 71),(R Z6614 u44 44),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2955 121),(R Z7470 u44 44),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4607 u107 107),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5643,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6810,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3326,(R Z7738 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R Z703 u94 94),(R Z5008 u102 102),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1571,(R Z5816 u107 107),Z1571,Z1571⟩,⟨(R Z2506 u128 128),Z6900,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3620⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3863,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z997 84),(R Z5326 u26 26),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u36 Z1825 36),Z6346,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2855,(R Z7252 u28 28),Z2855,Z2855⟩⟩,⟨⟨(R u71 Z363 71),Z4342,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1137 7),(R Z5456 u102 102),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2079 u100 100) u102 102),(R (R Z6694 u44 44) u52 52),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u57 Z3030 57),(R Z7568 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u76 Z585 76),Z4668,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1372,(R (R Z5724 u102 102) u107 107),Z1372,Z1372⟩,⟨(R u126 Z2386 126),(R Z6843 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3382,(R (R Z7759 u28 28) u44 44),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z740 71),Z5054,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u93 Z1592 93),Z5848,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R (R u50 Z2585 50) u54 54) u58 58),(R Z6972 u28 28),(R (R (R u50 Z2585 50) u54 54) u58 58),(R (R (R u50 Z2585 50) u54 54) u58 58)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3756,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u76 Z796 76),Z5221,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u1 Z1663 1),Z6006,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2662,Z7026,Z2662,Z2662⟩⟩,⟨⟨Z287,(R Z4060 u26 26),Z287,Z287⟩,⟨(R u84 Z1017 84),(R (R Z5373 u26 26) u107 107),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1925,Z6438,Z1925,Z1925⟩,⟨Z2888,Z7340,Z2888,Z2888⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4519 u102 102) u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1198,(R Z5598 u102 102),Z1198,Z1198⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6740,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R Z3119 u128 128),Z7636,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u93 Z631 93),Z4936,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1427,Z5772,Z1427,Z1427⟩,⟨Z2441,(R Z6867 u52 52),Z2441,Z2441⟩,⟨Z3449,Z7809,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3789,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z827 1),(R Z5268 u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u50 (R u36 Z1715 36) 50),Z6118,(R u50 (R u36 Z1715 36) 50),(R u50 (R u36 Z1715 36) 50)⟩,⟨Z2748,(R Z7130 u28 28),Z2748,Z2748⟩⟩,⟨⟨(R u71 Z318 71),(R Z4273 u26 26),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u93 Z1067 93),(R Z5392 u26 26),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u7 Z1992 7),(R Z6542 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2926 u128 128),Z7436,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R u76 Z479 76),Z4571,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u84 Z1225 84),Z5616,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2210 u44 44),(R Z6777 u52 52),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3256,(R Z7708 u44 44),Z3256,Z3256⟩⟩,⟨⟨(R Z674 u46 46),(R Z4957 u107 107),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u93 Z1487 93),(R Z5797 u107 107),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2484,Z6888,Z2484,Z2484⟩,⟨Z3521,(R Z7843 u44 44),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3831,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z902 84),Z5310,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u36 Z1768 36),(R Z6226 u52 52),(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨Z2826,Z7166,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z335 7),(R Z4303 u26 26),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1112,(R Z5414 u26 26),Z1112,Z1112⟩,⟨(R u36 Z2035 36),Z6630,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u121 Z2962 121),(R (R Z7484 u44 44) u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z525 76),Z4623,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5709 u102 102),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2330,(R Z6816 u52 52),Z2330,Z2330⟩,⟨Z3337,(R Z7743 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z710 7),Z5017,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1578,Z5821,Z1578,Z1578⟩,⟨(R u57 (R u50 Z2515 50) 57),Z6924,(R u57 (R u50 Z2515 50) 57),(R u57 (R u50 Z2515 50) 57)⟩,Z3647⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z3875,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u84 Z1001 84),(R Z5344 u26 26),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R (R u36 Z1843 36) u44 44) u52 52),Z6366,(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R (R u36 Z1843 36) u44 44) u52 52)⟩,⟨Z2859,Z7267,Z2859,Z2859⟩⟩,⟨⟨(R u71 Z367 71),Z4354,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1145 7),Z5469,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2083,(R Z6710 u52 52),Z2083,Z2083⟩,⟨(R u57 Z3034 57),(R Z7590 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z589 76),Z4703,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1378,(R Z5730 u102 102),Z1378,Z1378⟩,⟨Z2401,Z6848,Z2401,Z2401⟩,⟨Z3388,(R (R Z7763 u28 28) u44 44),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z748 71),(R Z5198 u26 26),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1598,Z5852,Z1598,Z1598⟩,⟨(R Z2634 u52 52),Z6985,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3760,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z800,Z5243,Z800,Z800⟩,⟨(R u65 Z1689 65),(R Z6022 u52 52),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2697,Z7045,Z2697,Z2697⟩⟩,⟨⟨(R Z296 u102 102),(R Z4191 u26 26),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u84 Z1021 84),(R Z5378 u26 26),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6486 u52 52),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7365,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z436,(R Z4527 u102 102),Z436,Z436⟩,⟨(R u84 Z1209 84),(R Z5603 u102 102),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2177,Z6745,Z2177,Z2177⟩,⟨(R u126 Z3204 126),(R (R Z7648 u28 28) u44 44),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u93 Z644 93),(R Z4942 u26 26),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u84 Z1431 84),Z5782,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2450 u107 107),(R Z6874 u44 44),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3471,(R Z7815 u52 52),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3806,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z847 65),(R Z5281 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u50 (R u36 Z1724 36) 50),Z6138,(R u50 (R u36 Z1724 36) 50),(R u50 (R u36 Z1724 36) 50)⟩,⟨Z2761,Z7145,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z322 71),(R Z4283 u26 26),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u30 Z1078 30),(R Z5396 u26 26),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u7 Z1997 7),(R Z6558 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2939 57),(R Z7448 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z483,Z4585,Z483,Z483⟩,⟨Z1232,Z5625,Z1232,Z1232⟩,⟨(R u76 Z2284 76),Z6788,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7715,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z683,Z4984,Z683,Z683⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5801 u107 107),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2491,Z6892,Z2491,Z2491⟩,⟨Z3548,(R (R Z7849 u44 44) u52 52),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3839,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z917,(R Z5317 u26 26),Z917,Z917⟩,⟨Z1803,Z6298,Z1803,Z1803⟩,⟨Z2836,Z7195,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z339 7),(R Z4307 u26 26),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1123 u94 94),(R Z5432 u102 102),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2044,(R Z6646 u52 52),Z2044,Z2044⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7541,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u76 Z576 76),Z4647,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1338,(R Z5714 u102 102),Z1338,Z1338⟩,⟨Z2339,(R Z6825 u44 44),Z2339,Z2339⟩,⟨Z3352,(R Z7747 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z719 7),Z5034,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u93 Z1582 93),Z5834,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u121 Z2544 121),(R Z6936 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3654⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3883,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1005 84),(R Z5349 u26 26),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1883,(R Z6386 u44 44),Z1883,Z1883⟩,⟨Z2864,(R Z7274 u44 44),Z2864,Z2864⟩⟩,⟨⟨Z386,(R Z4426 u102 102),Z386,Z386⟩,⟨(R u71 Z1158 71),(R Z5479 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2097 57),Z6723,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z3055 121),(R Z7594 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u76 Z593 76),Z4713,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1388,(R Z5736 u102 102),Z1388,Z1388⟩,⟨Z2409,(R Z6854 u52 52),Z2409,Z2409⟩,⟨Z3417,(R (R Z7768 u28 28) u52 52),Z3417,Z3417⟩⟩,⟨⟨Z774,(R Z5203 u26 26),Z774,Z774⟩,⟨(R u30 Z1609 30),Z5872,(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2644,(R (R Z6997 u28 28) u44 44),Z2644,Z2644⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3775,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z804,(R Z5258 u102 102),Z804,Z804⟩,⟨(R u65 Z1698 65),Z6046,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2713 u100 100) u114 114),Z7077,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩⟩,⟨⟨(R u7 Z305 7),Z4222,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1046,(R (R Z5382 u26 26) u107 107),Z1046,Z1046⟩,⟨(R (R Z1949 u46 46) u54 54),Z6506,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2910,Z7383,Z2910,Z2910⟩⟩,⟨⟨(R u76 Z467 76),(R Z4545 u102 102),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u84 Z1215 84),(R Z5607 u102 102),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2186,Z6757,Z2186,Z2186⟩,⟨Z3211,(R Z7680 u52 52),Z3211,Z3211⟩⟩,⟨⟨Z654,(R Z4947 u26 26),Z654,Z654⟩,⟨(R u84 Z1435 84),Z5787,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2454,(R (R Z6879 u44 44) u52 52),Z2454,Z2454⟩,⟨Z3498,(R Z7827 u44 44),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3823,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z856 65),Z5289,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u114 114),Z6174,(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R (R Z1759 u100 100) u102 102) u114 114)⟩,⟨(R Z2769 u125 125),(R Z7150 u52 52),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4288 u26 26),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u30 Z1087 30),(R Z5401 u26 26),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u71 Z2013 71),(R Z6594 u52 52),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2949 121),Z7461,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z493,(R Z4595 u107 107),Z493,Z493⟩,⟨(R u121 Z1265 121),Z5630,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2306,Z6801,Z2306,Z2306⟩,⟨Z3319,(R Z7734 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z693,Z4989,Z693,Z693⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5812 u107 107),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R Z2501 u128 128),Z6896,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3606⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3859,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z943,(R Z5322 u26 26),Z943,Z943⟩,⟨(R (R Z1816 u100 100) u107 107),Z6322,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2850,Z7241,Z2850,Z2850⟩⟩,⟨⟨(R u7 Z343 7),Z4330,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1128 u94 94),Z5439,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2064,Z6670,Z2064,Z2064⟩,⟨(R u57 Z3020 57),Z7549,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z581 76),Z4662,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1355,(R (R Z5718 u102 102) u107 107),Z1355,Z1355⟩,⟨(R Z2346 u125 125),Z6834,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3372,(R (R Z7752 u28 28) u52 52),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z725 7),Z5040,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1588,Z5843,Z1588,Z1588⟩,⟨(R u121 Z2551 121),Z6954,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3923,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1009 84),(R (R (R Z5364 u26 26) u102 102) u107 107),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1908,Z6406,Z1908,Z1908⟩,⟨Z2869,(R (R Z7288 u44 44) u52 52),Z2869,Z2869⟩⟩,⟨⟨(R u1 Z395 1),Z4443,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u71 Z1167 71),Z5490,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2117 121),(R Z6727 u44 44),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3071,(R Z7608 u44 44),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z597 76),Z4922,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1392,(R Z5749 u102 102),Z1392,Z1392⟩,⟨Z2425,(R Z6859 u44 44),Z2425,Z2425⟩,⟨Z3427,(R Z7780 u52 52),Z3427,Z3427⟩⟩,⟨⟨(R Z783 u12 12),(R Z5207 u26 26),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1638,Z5970,Z1638,Z1638⟩,⟨Z2649,(R Z7012 u44 44),Z2649,Z2649⟩,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3738,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u76 Z791 76),Z5214,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5994,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2659,(R Z7020 u52 52),Z2659,Z2659⟩⟩,⟨⟨Z268,Z3955,Z268,Z268⟩,⟨(R u84 Z1014 84),(R (R Z5370 u26 26) u102 102),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R Z1921 u102 102),Z6426,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2876,(R Z7322 u28 28),Z2876,Z2876⟩⟩,⟨⟨(R u65 Z421 65),Z4467,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1175 71),Z5505,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6737,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3105,(R Z7623 u44 44),Z3105,Z3105⟩⟩,⟨⟨(R Z625 u29 29),Z4933,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1424,(R Z5759 u107 107),Z1424,Z1424⟩,⟨Z2431,Z6864,Z2431,Z2431⟩,⟨Z3445,(R Z7801 u52 52),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3784,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u1 Z821 1),(R Z5265 u102 102),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1706,(R Z6094 u52 52),Z1706,Z1706⟩,⟨(R (R Z2741 u54 54) u61 61),Z7120,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4269 u26 26) u102 102),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u93 Z1058 93),(R (R Z5388 u26 26) u107 107),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u7 Z1986 7),(R Z6526 u52 52),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2920,Z7416,Z2920,Z2920⟩⟩,⟨⟨Z476,Z4559,Z476,Z476⟩,⟨Z1222,Z5613,Z1222,Z1222⟩,⟨Z2207,Z6772,Z2207,Z2207⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z7693 u28 28) u44 44),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z663,Z4953,Z663,Z663⟩,⟨(R u84 (R u76 Z1440 76) 84),(R Z5793 u107 107),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6885,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3506,Z7834,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3828,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z892 84),Z5297,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R (R Z1764 u100 100) u102 102) u114 114),Z6202,(R (R (R Z1764 u100 100) u102 102) u114 114),(R (R (R Z1764 u100 100) u102 102) u114 114)⟩,⟨(R u126 Z2813 126),(R Z7163 u44 44),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4298 u26 26),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1105,(R Z5411 u26 26),Z1105,Z1105⟩,⟨(R u71 Z2022 71),Z6618,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2956 121),Z7471,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4611 u107 107),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u121 Z1276 121),Z5648,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6811,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3327,(R (R Z7739 u28 28) u52 52),Z3327,Z3327⟩⟩,⟨⟨(R Z704 u94 94),(R Z5009 u102 102),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1572,Z5818,Z1572,Z1572⟩,⟨Z2507,Z6910,Z2507,Z2507⟩,Z3627⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3864,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z998 84),(R (R Z5341 u26 26) u102 102),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u36 Z1831 36),Z6350,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2856,(R (R Z7253 u28 28) u44 44),Z2856,Z2856⟩⟩,⟨⟨(R u71 Z364 71),Z4343,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1139 7),(R Z5460 u102 102),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2080 u102 102),(R Z6698 u44 44),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u57 Z3031 57),(R Z7578 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u76 Z586 76),Z4671,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1373,(R Z5725 u102 102),Z1373,Z1373⟩,⟨(R u126 Z2390 126),(R (R Z6844 u28 28) u44 44),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3384,(R Z7760 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z742 71),(R Z5193 u26 26),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u93 Z1594 93),Z5849,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R (R (R u50 Z2586 50) u52 52) u54 54) u58 58),Z6975,(R (R (R (R u50 Z2586 50) u52 52) u54 54) u58 58),(R (R (R (R u50 Z2586 50) u52 52) u54 54) u58 58)⟩,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3757,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u76 Z797 76),(R Z5236 u102 102),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u1 Z1666 1),Z6010,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2663,Z7028,Z2663,Z2663⟩⟩,⟨⟨Z290,(R Z4086 u107 107),Z290,Z290⟩,⟨(R u84 Z1018 84),(R Z5374 u26 26),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1928,(R Z6442 u52 52),Z1928,Z1928⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7347,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4523 u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1203 u20 20),(R (R Z5599 u102 102) u107 107),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2164,Z6741,Z2164,Z2164⟩,⟨(R Z3120 u128 128),(R Z7644 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z632,(R Z4937 u26 26),Z632,Z632⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5773,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2443,Z6868,Z2443,Z2443⟩,⟨Z3458,(R Z7810 u52 52),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3801,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z840 65),Z5273,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u50 Z1718 50),Z6126,(R u50 Z1718 50),(R u50 Z1718 50)⟩,⟨Z2749,(R Z7132 u28 28),Z2749,Z2749⟩⟩,⟨⟨(R u71 Z319 71),(R Z4275 u26 26),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1072,(R Z5393 u26 26),Z1072,Z1072⟩,⟨(R u7 Z1993 7),(R Z6546 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2928 u128 128),Z7437,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u76 Z480 76),Z4572,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u84 Z1226 84),(R Z5617 u107 107),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z2212 u44 44),(R Z6783 u28 28),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3257,Z7709,Z3257,Z3257⟩⟩,⟨⟨Z679,Z4962,Z679,Z679⟩,⟨(R u93 Z1490 93),(R Z5798 u107 107),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2485,Z6889,Z2485,Z2485⟩,⟨Z3545,(R (R Z7844 u44 44) u52 52),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3833,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z904 84),Z5312,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u36 Z1770 36),Z6242,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2827,(R Z7167 u44 44),Z2827,Z2827⟩⟩,⟨⟨(R u7 Z336 7),(R Z4304 u26 26),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1114,(R Z5415 u26 26),Z1114,Z1114⟩,⟨(R u36 Z2036 36),Z6634,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u121 Z2963 121),(R Z7491 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z545 u107 107),Z4631,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1322,(R Z5710 u102 102),Z1322,Z1322⟩,⟨Z2332,Z6821,Z2332,Z2332⟩,⟨Z3339,(R (R Z7744 u28 28) u44 44),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z713 7),(R Z5025 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1579 u29 29),Z5822,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u57 (R u50 Z2516 50) 57),Z6925,(R u57 (R u50 Z2516 50) 57),(R u57 (R u50 Z2516 50) 57)⟩,Z3649⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z3880,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u84 Z1002 84),(R Z5345 u26 26),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R (R u36 Z1844 36) u44 44) u52 52),Z6370,(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R (R u36 Z1844 36) u44 44) u52 52)⟩,⟨Z2860,(R Z7268 u44 44),Z2860,Z2860⟩⟩,⟨⟨(R u71 Z368 71),Z4355,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1146 7),(R Z5473 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2086 57),Z6713,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3045 121),(R Z7591 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u76 Z590 76),Z4706,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1379,(R Z5731 u102 102),Z1379,Z1379⟩,⟨Z2402,Z6849,Z2402,Z2402⟩,⟨Z3390,(R (R (R Z7764 u28 28) u44 44) u52 52),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5199 u26 26) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1604,Z5863,Z1604,Z1604⟩,⟨(R Z2635 u52 52),Z6986,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3761,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u76 Z801 76),Z5244,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u65 Z1692 65),Z6026,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u84 Z2699 84),Z7048,(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4192 u26 26),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u84 Z1022 84),(R Z5379 u26 26),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1946 u46 46),(R Z6494 u28 28),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2905,(R Z7375 u52 52),Z2905,Z2905⟩⟩,⟨⟨Z440,(R Z4535 u102 102),Z440,Z440⟩,⟨Z1210,(R Z5604 u102 102),Z1210,Z1210⟩,⟨Z2180,(R Z6746 u52 52),Z2180,Z2180⟩,⟨(R u126 Z3205 126),(R (R Z7650 u28 28) u52 52),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z647,(R (R Z4943 u26 26) u107 107),Z647,Z647⟩,⟨(R u76 Z1432 76),Z5783,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2451,(R Z6876 u52 52),Z2451,Z2451⟩,⟨Z3472,(R Z7819 u44 44),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3808,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z849 65),(R Z5283 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u50 (R u36 Z1726 36) 50),Z6142,(R u50 (R u36 Z1726 36) 50),(R u50 (R u36 Z1726 36) 50)⟩,⟨Z2764,Z7147,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z324 71),(R Z4284 u26 26),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1079,(R Z5398 u26 26),Z1079,Z1079⟩,⟨(R u71 Z2007 71),(R (R Z6562 u28 28) u52 52),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2940 57),(R (R Z7449 u28 28) u44 44),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z484,Z4587,Z484,Z484⟩,⟨Z1235,Z5627,Z1235,Z1235⟩,⟨(R u76 Z2287 76),(R Z6789 u44 44),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7716 u52 52),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z685,Z4986,Z685,Z685⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5808 u107 107),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2493,Z6893,Z2493,Z2493⟩,⟨Z3550,(R (R Z7851 u44 44) u52 52),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z88,Z3840,Z88,Z88⟩,⟨(R Z938 u20 20),(R (R Z5318 u26 26) u107 107),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1813 u100 100) u107 107),Z6306,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2847,(R Z7200 u52 52),Z2847,Z2847⟩⟩,⟨⟨(R u7 Z340 7),(R Z4308 u26 26),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1124 u94 94),Z5433,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u36 Z2047 36),Z6650,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7543,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u76 Z577 76),Z4654,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R Z1339 u94 94),(R Z5715 u102 102),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2342 u125 125),(R Z6829 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3353,(R Z7749 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z720 7),Z5035,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u93 Z1583 93),Z5835,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u121 Z2547 121),Z6939,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3656⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3884,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1006 84),(R Z5350 u26 26),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1893,Z6390,Z1893,Z1893⟩,⟨Z2865,Z7275,Z2865,Z2865⟩⟩,⟨⟨Z387,(R Z4427 u102 102),Z387,Z387⟩,⟨(R u71 Z1161 71),(R Z5480 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2099 57),Z6724,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z3057 121),(R (R Z7595 u28 28) u52 52),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u76 Z594 76),Z4715,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1389,(R Z5737 u102 102),Z1389,Z1389⟩,⟨Z2413,Z6856,Z2413,Z2413⟩,⟨Z3422,(R Z7774 u52 52),Z3422,Z3422⟩⟩,⟨⟨(R Z779 u12 12),(R Z5204 u26 26),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1614,Z5954,Z1614,Z1614⟩,⟨Z2645,Z7002,Z2645,Z2645⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3776,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z808,(R (R Z5259 u102 102) u107 107),Z808,Z808⟩,⟨(R u65 Z1700 65),Z6050,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2719,Z7090,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z306 7),Z4235,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1049 u29 29),(R (R Z5383 u26 26) u107 107),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6510,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2911,Z7389,Z2911,Z2911⟩⟩,⟨⟨(R u76 Z469 76),(R Z4548 u102 102),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1217,(R Z5608 u107 107),Z1217,Z1217⟩,⟨Z2187,Z6759,Z2187,Z2187⟩,⟨Z3231,(R Z7685 u52 52),Z3231,Z3231⟩⟩,⟨⟨(R u30 Z655 30),(R Z4948 u26 26),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u76 Z1436 76),Z5788,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2463,(R Z6880 u44 44),Z2463,Z2463⟩,⟨Z3500,(R (R Z7828 u44 44) u52 52),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3824,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z859,Z5290,Z859,Z859⟩,⟨(R (R Z1760 u100 100) u102 102),Z6178,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R Z2770 u125 125),Z7153,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4294 u26 26),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1088,(R Z5402 u26 26),Z1088,Z1088⟩,⟨(R u71 Z2016 71),Z6602,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2951 121),Z7463,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z509,(R Z4602 u107 107),Z509,Z509⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5631,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2310,(R Z6804 u52 52),Z2310,Z2310⟩,⟨Z3321,(R Z7735 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R Z699 u94 94),Z4990,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5813 u107 107),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R Z2503 u128 128),(R Z6897 u44 44),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3609⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3860,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z948 84),(R Z5323 u26 26),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1817 u107 107),(R Z6334 u44 44),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2852,(R Z7249 u28 28),Z2852,Z2852⟩⟩,⟨⟨(R u7 Z344 7),Z4331,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1129,Z5441,Z1129,Z1129⟩,⟨Z2076,(R Z6674 u44 44),Z2076,Z2076⟩,⟨(R u57 Z3021 57),(R Z7550 u52 52),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z582 76),Z4663,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1358,(R (R Z5721 u102 102) u107 107),Z1358,Z1358⟩,⟨(R u126 Z2377 126),(R Z6835 u44 44),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3373,(R Z7753 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z733 71),Z5041,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1589,Z5844,Z1589,Z1589⟩,⟨(R Z2556 u114 114),(R Z6961 u28 28),(R Z2556 u114 114),(R Z2556 u114 114)⟩,Z3665⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z3931 u102 102),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1010 84),(R (R Z5365 u26 26) u102 102),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1909,(R Z6410 u28 28),Z1909,Z1909⟩,⟨Z2872,Z7295,Z2872,Z2872⟩⟩,⟨⟨(R u1 Z398 1),Z4450,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1169 71),Z5493,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2119 121),(R Z6729 u52 52),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z7609,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z598 76),(R Z4926 u102 102),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1393,(R Z5750 u102 102),Z1393,Z1393⟩,⟨Z2426,Z6860,Z2426,Z2426⟩,⟨Z3428,(R Z7787 u44 44),Z3428,Z3428⟩⟩,⟨⟨(R u76 Z785 76),Z5209,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1640,Z5974,Z1640,Z1640⟩,⟨Z2651,(R Z7014 u52 52),Z2651,Z2651⟩,Z3722⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34524 ok34524)
