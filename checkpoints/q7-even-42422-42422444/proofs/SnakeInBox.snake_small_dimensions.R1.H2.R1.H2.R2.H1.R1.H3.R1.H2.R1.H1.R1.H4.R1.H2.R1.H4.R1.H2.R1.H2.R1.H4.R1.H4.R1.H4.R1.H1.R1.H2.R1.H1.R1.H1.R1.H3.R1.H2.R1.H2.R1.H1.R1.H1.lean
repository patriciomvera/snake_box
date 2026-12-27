import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s29392 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 963853892469833752) (lf 8191327260602071187536) (lf 155653)) (node (lf 11476967587) (lf 963856087936204828) (lf 11476967587) (lf 11476967587)) (node (lf 57729796874311) (lf 1053958868151468104) (lf 57729796874311) (lf 57729796874311)) (node (lf 9076870068535266394310) (lf 8191020976244990836744) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1155085) (lf 102263641669690) (lf 1155085) (lf 1155085)) (node (lf 8633913990596238000266) (lf 8855355984270085161004) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7449731143) (lf 123159664394326) (lf 7449731143) (lf 7449731143)) (node (lf 16175186152) (lf 8191246156226359771144) (lf 16175186152) (lf 16175186152))) (node (node (lf 86321931657363) (lf 1053965467436007520) (lf 86321931657363) (lf 86321931657363)) (node (lf 34638307581975) (lf 8265096207105371308084) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610110881943) (lf 1130494775867523092) (lf 122610110881943) (lf 122610110881943)) (node (lf 3482023) (lf 7231871356900223533078) (lf 3482023) (lf 3482023))) (node (node (lf 85232590957989897477251082) (lf 105563317338136) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115691405495) (lf 1008908577555415098) (lf 106115691405495) (lf 106115691405495)) (node (lf 12913153249393756454942) (lf 138001997414448) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3359063) (lf 7969849215037097885734) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1335435) (lf 954848892238331932) (lf 1335435) (lf 1335435)) (node (lf 12148056197) (lf 128653330300956) (lf 12148056197) (lf 12148056197)) (node (lf 99135754527523827993837576) (lf 1080990361923141704) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16175145191) (lf 6272631650169745866760) (lf 16175145191) (lf 16175145191))) (node (node (lf 7527046286980976582794) (lf 12886007872) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1433647) (lf 123156845821996) (lf 1433647) (lf 1433647)) (node (lf 131956429430988) (lf 128657893703776) (lf 131956429430988) (lf 131956429430988)) (node (lf 1859795) (lf 7231799293808627335180) (lf 1859795) (lf 1859795))) (node (node (lf 7822122132367603810436) (lf 15704612970) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8120623157) (lf 9150620987438333214772) (lf 8120623157) (lf 8120623157)) (node (lf 53332287348809) (lf 1130517865746268182) (lf 53332287348809) (lf 53332287348809)) (node (lf 3211543) (lf 7674737329858134196246) (lf 3211543) (lf 3211543))) (node (node (lf 10537361549) (lf 7896161310237346398232) (lf 10537361549) (lf 10537361549)) (node (lf 1597507) (lf 1080966172667232314) (lf 1597507) (lf 1597507)) (node (lf 15101321433) (lf 1130525565012131902) (lf 15101321433) (lf 15101321433)) (node (lf 3473761) (lf 8560289140584953397286) (lf 3473761) (lf 3473761)))) (node (node (node (lf 10000375941) (lf 1008900883859898412) (lf 10000375941) (lf 10000375941)) (node (lf 3288653833) (lf 819749696221659180) (lf 3288653833) (lf 3288653833)) (node (lf 1053954476615417994) (lf 1117004865827717196) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7584194667) (lf 7674593206973476683784) (lf 7584194667) (lf 7584194667))) (node (node (lf 1187857) (lf 1138760) (lf 1187857) (lf 1187857)) (node (lf 1071961176664260774) (lf 7527109350565335220276) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 48933972254741) (lf 1130484879457419272) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130743) (lf 8560054939110678544396) (lf 16712130743) (lf 16712130743))) (node (node (lf 118209782145171) (lf 7822194189957278826520) (lf 118209782145171) (lf 118209782145171)) (node (lf 11511308769138041061400) (lf 963870381587365942) (lf 11511308769138041061400) (lf 11511308769138041061400)) (node (lf 123709622509781) (lf 1130531060154433562) (lf 123709622509781) (lf 123709622509781)) (node (lf 3309873) (lf 747687701318516772) (lf 3309873) (lf 3309873))) (node (node (lf 1302683) (lf 123155503644696) (lf 1302683) (lf 1302683)) (node (lf 1613893) (lf 12885491776) (lf 1613893) (lf 1613893)) (node (lf 15772442787) (lf 1130525565817438282) (lf 15772442787) (lf 15772442787)) (node (lf 3506545) (lf 972885277557686320) (lf 3506545) (lf 3506545)))) (node (node (node (lf 4899151881) (lf 1116991672963498036) (lf 4899151881) (lf 4899151881)) (node (lf 58827831894059) (lf 8633941012189639344172) (lf 58827831894059) (lf 58827831894059)) (node (lf 121510062301381) (lf 1080980466318393428) (lf 121510062301381) (lf 121510062301381)) (node (lf 1080995317913796782) (lf 972852292208689160) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10134659219) (lf 117657073041494) (lf 10134659219) (lf 10134659219)) (node (lf 12282388627) (lf 105565196386356) (lf 12282388627) (lf 12282388627)) (node (lf 990910679573217476) (lf 1130484879725854732) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1007675) (lf 7453232284685629177876) (lf 1007675) (lf 1007675))) (node (node (lf 5972893705) (lf 819738699897421848) (lf 5972893705) (lf 5972893705)) (node (lf 9224227823600260169882) (lf 1080963973643976758) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 52232909905947) (lf 1130522264866586662) (lf 52232909905947) (lf 52232909905947)) (node (lf 3424585) (lf 7969903257133114802212) (lf 3424585) (lf 3424585))) (node (node (lf 15100780697) (lf 8855211860285916020764) (lf 15100780697) (lf 15100780697)) (node (lf 56630687899719) (lf 123158187999296) (lf 56630687899719) (lf 56630687899719)) (node (lf 108203214782563847118798886) (lf 6272523563778688778248) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3441021) (lf 7674737355146901635140) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 548899) (lf 1053925885017407512) (lf 8781650092559614853200) (lf 548899)) (node (lf 12013854883) (lf 10469572636) (lf 12013854883) (lf 12013854883)) (node (lf 57729259986953) (lf 1008923970718318664) (lf 57729259986953) (lf 57729259986953)) (node (lf 9076870068535266164902) (lf 7231799291609604079624) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 81000833945388945089052676) (lf 1053944576715079738) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941055131661) (lf 8265096202707324796972) (lf 26941055131661) (lf 26941055131661)) (node (lf 62127843418185) (lf 9150666042126304673878) (lf 62127843418185) (lf 62127843418185)) (node (lf 974965) (lf 7969903241739952013320) (lf 974965) (lf 974965))) (node (node (lf 117108525670547) (lf 15033171979) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015642742935) (lf 116560312827956) (lf 105015642742935) (lf 105015642742935)) (node (lf 122609976533143) (lf 1130514567077117972) (lf 122609976533143) (lf 122609976533143)) (node (lf 3227913) (lf 8560036930209727168534) (lf 3227913) (lf 3227913))) (node (node (lf 102814874558611) (lf 83568924098584) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115691372703) (lf 12482838586) (lf 106115691372703) (lf 106115691372703)) (node (lf 123160269340830) (lf 138002668585008) (lf 123160269340830) (lf 123160269340830)) (node (lf 3490135) (lf 7674728331454972461094) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1597603) (lf 1080949681804935196) (lf 1597603) (lf 1597603)) (node (lf 127005875298467) (lf 6862999537914772619308) (lf 127005875298467) (lf 127005875298467)) (node (lf 50033081294923) (lf 1117021358502264904) (lf 50033081294923) (lf 50033081294923)) (node (lf 136355549880550) (lf 7453223270889304653832) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 647199) (lf 117656804573256) (lf 647199) (lf 647199)) (node (lf 3154468903) (lf 128654404042796) (lf 3154468903) (lf 3154468903)) (node (lf 131956429430928) (lf 128658296356966) (lf 131956429430928) (lf 131956429430928)) (node (lf 991349) (lf 6125012663782550487052) (lf 991349) (lf 991349))) (node (node (lf 7822230220957885309060) (lf 6641530511643681980440) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 991287) (lf 9150666023434607001652) (lf 991287) (lf 991287)) (node (lf 48934106505241) (lf 1130493676758532122) (lf 48934106505241) (lf 48934106505241)) (node (lf 3277083) (lf 7969930271034297679894) (lf 3277083) (lf 3277083))) (node (node (lf 121506572230797) (lf 116558433779736) (lf 121506572230797) (lf 121506572230797)) (node (lf 5570617411) (lf 126456320278586) (lf 5570617411) (lf 5570617411)) (node (lf 15101305041) (lf 1130517868833275972) (lf 15101305041) (lf 15101305041)) (node (lf 3424615) (lf 1044928579018031146) (lf 3424615) (lf 3424615)))) (node (node (node (lf 13221666949) (lf 11543830572) (lf 13221666949) (lf 13221666949)) (node (lf 7046750217) (lf 7084387488397454164012) (lf 7046750217) (lf 7046750217)) (node (lf 44535388921869) (lf 123158993305676) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584194605) (lf 8781397851398063046664) (lf 7584194605) (lf 7584194605))) (node (node (lf 3288473609) (lf 1008918476045942860) (lf 3288473609) (lf 3288473609)) (node (lf 7583834161) (lf 8855274923874838855732) (lf 7583834161) (lf 7583834161)) (node (lf 12544308434414017740820) (lf 1130494775062216712) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2039929) (lf 7969885229540465754124) (lf 2039929) (lf 2039929))) (node (node (lf 7896026202252887867526) (lf 8855211858086892765208) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 34638576050203) (lf 1116992771199664182) (lf 34638576050203) (lf 34638576050203)) (node (lf 123709622509721) (lf 1130507971080994852) (lf 123709622509721) (lf 123709622509721)) (node (lf 3277113) (lf 8191102056431446442020) (lf 3277113) (lf 3277113))) (node (node (lf 10671579287) (lf 9150638986443679940632) (lf 10671579287) (lf 10671579287)) (node (lf 42336097181701) (lf 9150503900445091135552) (lf 42336097181701) (lf 42336097181701)) (node (lf 15637979301) (lf 1130525566220091472) (lf 15637979301) (lf 15637979301)) (node (lf 3252619) (lf 972891874627551280) (lf 3252619) (lf 3252619)))) (node (node (node (lf 79174032212100) (lf 100064618414134) (lf 79174032212100) (lf 79174032212100)) (node (lf 90068884532267569981440010) (lf 963864884029227052) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 936861435992506508) (lf 9150593983432754987092) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 131407344877742) (lf 7231979435594699227144) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10403111059) (lf 1035945568885194763) (lf 10403111059) (lf 10403111059)) (node (lf 4094074901) (lf 98962086887476) (lf 4094074901) (lf 4094074901)) (node (lf 990910679573102740) (lf 1130494775330652172) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 892989) (lf 7305793440084505690132) (lf 892989) (lf 892989))) (node (node (lf 10268893321) (lf 9150404799263056248856) (lf 10268893321) (lf 10268893321)) (node (lf 4094124061) (lf 123157516910646) (lf 4094124061) (lf 4094124061)) (node (lf 12765696388194831515674) (lf 138000118186026) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3293515) (lf 8781623046772594769956) (lf 3293515) (lf 3293515))) (node (node (lf 12953264273) (lf 810733699665920028) (lf 12953264273) (lf 12953264273)) (node (lf 98531217821735768159698950) (lf 128655746220096) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 128108608643239) (lf 7453115184498247565320) (lf 128108608643239) (lf 128108608643239)) (node (lf 3383707) (lf 7969930296323065118788) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204357) (lf 10201686040) (lf 1204357) (lf 1204357)) (node (lf 8338730055520019054755) (lf 116558702215196) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57730333745221) (lf 14362001480) (lf 57730333745221) (lf 57730333745221)) (node (lf 7584161895) (lf 8191029983444245594120) (lf 7584161895) (lf 7584161895))) (node (node (lf 112711552868493) (lf 105562176553024) (lf 112711552868493) (lf 112711552868493)) (node (lf 90673421238059478307651596) (lf 963864884297777196) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 101553901350691461298487368) (lf 15033172058) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 111830139851395718072385586) (lf 8781587002582412951560) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 99516071190661) (lf 1117019160485757030) (lf 99516071190661) (lf 99516071190661)) (node (lf 1107989974220161190) (lf 1035926877187555380) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9076770979996205891734) (lf 1130493676490096662) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3244301) (lf 999881586956959766) (lf 3244301) (lf 3244301))) (node (node (lf 837755303000948874) (lf 1080947480969412632) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 864796144299327646) (lf 8855355991966666555450) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1843297) (lf 122053643190320) (lf 1843297) (lf 1843297)) (node (lf 3473755) (lf 8191246172719034187814) (lf 3473755) (lf 3473755)))) (node (node (node (lf 2483101701) (lf 837764098019508268) (lf 2483101701) (lf 2483101701)) (node (lf 1035927981061849222) (lf 810742496966901804) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 58829979607107) (lf 16643981384) (lf 58829979607107) (lf 58829979607107)) (node (lf 109412288176133265261609034) (lf 8560027915313891016712) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1302673) (lf 123154631229512) (lf 1302673) (lf 1302673)) (node (lf 7449468967) (lf 7084369478396991160372) (lf 7449468967) (lf 7449468967)) (node (lf 6107619411) (lf 131957099724906) (lf 6107619411) (lf 6107619411)) (node (lf 8121147495) (lf 6272640659568023879692) (lf 8121147495) (lf 8121147495))) (node (node (lf 84022336846697872777953286) (lf 7895909108658213191704) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 8120705077) (lf 837769592289312822) (lf 8120705077) (lf 8120705077)) (node (lf 53332287332377) (lf 137999044444186) (lf 53332287332377) (lf 53332287332377)) (node (lf 3522845) (lf 8781623039076013375510) (lf 3522845) (lf 3522845))) (node (node (lf 121506572181645) (lf 9150548914451132366872) (lf 121506572181645) (lf 121506572181645)) (node (lf 14161584323) (lf 9150666026733141884986) (lf 14161584323) (lf 14161584323)) (node (lf 1892579) (lf 1130534361507938372) (lf 1892579) (lf 1892579)) (node (lf 3457387) (lf 8560262121186212380714) (lf 3457387) (lf 3457387)))) (node (node (node (lf 319495) (lf 98965106786356) (lf 319495) (lf 319495)) (node (lf 303113) (lf 837764094731173932) (lf 303113) (lf 303113)) (node (lf 12249124497688531386436) (lf 9150639015030982262860) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 13503521126143666798638) (lf 7674611221371986198536) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1187981) (lf 13691347020) (lf 1187981) (lf 1187981)) (node (lf 3959857203) (lf 7527136372163099492404) (lf 3959857203) (lf 3959857203)) (node (lf 119311307530389) (lf 1130511267736879112) (lf 119311307530389) (lf 119311307530389)) (node (lf 136905708339416) (lf 8781695091172493295628) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 13745439023113) (lf 7822230218754297856024) (lf 13745439023113) (lf 13745439023113)) (node (lf 94905178115550791936065562) (lf 112162400469046) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 136903762026649) (lf 1130496976098770982) (lf 136903762026649) (lf 136903762026649)) (node (lf 3277119) (lf 8560054952304818077732) (lf 3277119) (lf 3277119))) (node (node (lf 14966841503) (lf 6641602571436743295004) (lf 14966841503) (lf 14966841503)) (node (lf 13758931139) (lf 9150539929242110165056) (lf 13758931139) (lf 13758931139)) (node (lf 15168209060) (lf 1044953869060997208) (lf 15168209060) (lf 15168209060)) (node (lf 3449251) (lf 1071975465952673840) (lf 3449251) (lf 3449251)))) (node (node (node (lf 106507) (lf 1008906381149601846) (lf 106507) (lf 106507)) (node (lf 102815948431523) (lf 1080958476085690412) (lf 102815948431523) (lf 102815948431523)) (node (lf 5436465227) (lf 9150639019429028773972) (lf 5436465227) (lf 5436465227)) (node (lf 62129856716849) (lf 7305793433487435923464) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14161240211) (lf 14362435670) (lf 14161240211) (lf 14161240211)) (node (lf 12148162724) (lf 12080185396) (lf 12148162724) (lf 12148162724)) (node (lf 65427317907527) (lf 891789699885613068) (lf 65427317907527) (lf 65427317907527)) (node (lf 3187075) (lf 7674755343157132083220) (lf 3187075) (lf 3187075))) (node (node (lf 119307280490633) (lf 9150422813661565763608) (lf 119307280490633) (lf 119307280490633)) (node (lf 4094074925) (lf 136351656640566) (lf 4094074925) (lf 4094074925)) (node (lf 14832804045) (lf 1130514568553513002) (lf 14832804045) (lf 14832804045)) (node (lf 3178833) (lf 855775192826642470) (lf 3178833) (lf 3178833))) (node (node (lf 1008893188419813520) (lf 98966515908636) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 1035945575395639430) (lf 954875276826345544) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 135805324288199) (lf 5534689829625983565832) (lf 135805324288199) (lf 135805324288199)) (node (lf 810731505138958360) (lf 7969930297422576746566) (lf 810731505138958360) (lf 810731505138958360))))) (node (node (node (node (lf 1204359) (lf 864776899690758172) (lf 1204359) (lf 1204359)) (node (lf 12148056227) (lf 10469720092) (lf 12148056227) (lf 12148056227)) (node (lf 48933703852041) (lf 737352) (lf 48933703852041) (lf 48933703852041)) (node (lf 66528037642313) (lf 7305604282303086018568) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 112711552966797) (lf 1008911878707740736) (lf 112711552966797) (lf 112711552966797)) (node (lf 11611226276) (lf 1116987273641672748) (lf 11611226276) (lf 11611226276)) (node (lf 101553901350691461298454544) (lf 15704342618) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2023603) (lf 8560289124092278980616) (lf 2023603) (lf 2023603))) (node (node (lf 117108525670533) (lf 1080992562758418538) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653868811560468630) (lf 8855446060660679245876) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287348821) (lf 1130507970141470742) (lf 53332287348821) (lf 53332287348821)) (node (lf 3260687) (lf 8560145016600784257046) (lf 3260687) (lf 3260687))) (node (node (lf 33537051025421) (lf 8265060162915189489688) (lf 33537051025421) (lf 33537051025421)) (node (lf 1581121) (lf 8634031091878768312378) (lf 1581121) (lf 1581121)) (node (lf 1585320401457315920) (lf 1130512370872401982) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3318163) (lf 8191291208715307974694) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9463472261) (lf 918828891312324652) (lf 9463472261) (lf 9463472261)) (node (lf 319525) (lf 8855247897879028072492) (lf 319525) (lf 319525)) (node (lf 129206375243971) (lf 9150548943038434689100) (lf 129206375243971) (lf 129206375243971)) (node (lf 1126030764498763978) (lf 7010510420318724866056) (lf 1126030764498763978) (lf 1126030764498763978))) (node (node (lf 1302663) (lf 131950724382792) (lf 1302663) (lf 1302663)) (node (lf 16040452267) (lf 819754094268170292) (lf 16040452267) (lf 16040452267)) (node (lf 14430134467) (lf 138000118751274) (lf 14430134467) (lf 14430134467)) (node (lf 7986798647) (lf 7969741114352389636108) (lf 7986798647) (lf 7986798647))) (node (node (lf 100615582834835) (lf 6715389545532692463640) (lf 100615582834835) (lf 100615582834835)) (node (lf 532505) (lf 8855301946572114755638) (lf 532505) (lf 532505)) (node (lf 66526963769417) (lf 1130514567479771162) (lf 66526963769417) (lf 66526963769417)) (node (lf 3162411) (lf 7674593216869081333786) (lf 3162411) (lf 3162411))) (node (node (lf 6375596059) (lf 10201284632) (lf 6375596059) (lf 6375596059)) (node (lf 15235342531) (lf 963875879145504832) (lf 15235342531) (lf 15235342531)) (node (lf 15772475619) (lf 1130531063107223622) (lf 15772475619) (lf 15772475619)) (node (lf 3408241) (lf 972881979022753840) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1368199) (lf 1035926879670681652) (lf 1368199) (lf 1368199)) (node (lf 7046832137) (lf 8855274919476792344620) (lf 7046832137) (lf 7046832137)) (node (lf 121510062301387) (lf 136353133035596) (lf 121510062301387) (lf 121510062301387)) (node (lf 132507192090799) (lf 882780298319101960) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1712273) (lf 1008922874092453972) (lf 1712273) (lf 1712273)) (node (lf 12148170915) (lf 8265006135112823734324) (lf 12148170915) (lf 12148170915)) (node (lf 121510599237829) (lf 1130522262853320712) (lf 121510599237829) (lf 121510599237829)) (node (lf 16712007896) (lf 7969669061156398088212) (lf 16712007896) (lf 16712007896))) (node (node (lf 5972893719) (lf 8633886957998994522136) (lf 5972893719) (lf 5972893719)) (node (lf 1126004372998078634) (lf 8265105215404137693238) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 9150593986187843240088) (lf 1130512369261789222) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 3162439) (lf 1044925280483147812) (lf 3162439) (lf 3162439))) (node (node (lf 12953313433) (lf 7822194192156302082076) (lf 12953313433) (lf 12953313433)) (node (lf 13758931077) (lf 117660629778496) (lf 13758931077) (lf 13758931077)) (node (lf 61029942616103) (lf 1130534363252768862) (lf 61029942616103) (lf 61029942616103)) (node (lf 3219847) (lf 7305793463174249873470) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1155211) (lf 1116992772475125814) (lf 1155211) (lf 1155211)) (node (lf 129205167055019) (lf 918828888023990316) (lf 129205167055019) (lf 129205167055019)) (node (lf 5302214727) (lf 1117010363385856086) (lf 5302214727) (lf 5302214727)) (node (lf 13577312605488510795824) (lf 8191237149027105013768) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 46731190542357) (lf 136348502523994) (lf 46731190542357) (lf 46731190542357)) (node (lf 1499191) (lf 8855355988668131672116) (lf 1499191) (lf 1499191)) (node (lf 103367511405016791359471638) (lf 1130525561656688652) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3285391) (lf 6272586621870053474326) (lf 3285391) (lf 3285391))) (node (node (lf 50031738724379) (lf 8265006119719660945432) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356244535) (lf 105565599039546) (lf 35738356244535) (lf 35738356244535)) (node (lf 1826911) (lf 1130531061228175402) (lf 1826911) (lf 1826911)) (node (lf 3424597) (lf 972868784883105830) (lf 3424597) (lf 3424597))) (node (node (lf 1008911880117485712) (lf 8633913981795782049820) (lf 1008911880117485712) (lf 1008911880117485712)) (node (lf 48933166964805) (lf 1117004865827602504) (lf 48933166964805) (lf 48933166964805)) (node (lf 135805726941383) (lf 7231790284410349322248) (lf 135805726941383) (lf 135805726941383)) (node (lf 83572212432920) (lf 8560262136579375169606) (lf 83572212432920) (lf 83572212432920)))))) (node (node (node (node (node (lf 548871) (lf 1008889888475185176) (lf 8560262142076933308496) (lf 548871)) (node (lf 12013838499) (lf 1008892084880998428) (lf 12013838499) (lf 12013838499)) (node (lf 44535120453641) (lf 1080980466318344264) (lf 44535120453641) (lf 44535120453641)) (node (lf 9076870068535266394278) (lf 6124994647185017716744) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 42333143932933) (lf 102263910105146) (lf 42333143932933) (lf 42333143932933)) (node (lf 8633913991695749628042) (lf 9150503889449974857772) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7449862223) (lf 126458199326806) (lf 7449862223) (lf 7449862223)) (node (lf 16175186128) (lf 8560181037701221892104) (lf 16175186128) (lf 16175186128))) (node (node (lf 99516071190675) (lf 1080987064931844192) (lf 99516071190675) (lf 99516071190675)) (node (lf 105015642841255) (lf 8486457135990288580660) (lf 105015642841255) (lf 105015642841255)) (node (lf 119311441649815) (lf 1130496974890811412) (lf 119311441649815) (lf 119311441649815)) (node (lf 3514795) (lf 7453232285785140805654) (lf 3514795) (lf 3514795))) (node (node (lf 85232590957988797898440714) (lf 918817891968155672) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 106115691405487) (lf 1053944574500208698) (lf 106115691405487) (lf 106115691405487)) (node (lf 12913148743045081579550) (lf 138002265882672) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3408215) (lf 8191210143922015158310) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1597579) (lf 963856091493089308) (lf 1597579) (lf 1597579)) (node (lf 810742502000967812) (lf 9150666010240467468316) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 99135754527527676485877768) (lf 1117019159478976584) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16712016103) (lf 738665108900970504) (lf 16712016103) (lf 16712016103))) (node (node (lf 7527046286980775231620) (lf 112159514787912) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3288719403) (lf 126455380754476) (lf 3288719403) (lf 3288719403)) (node (lf 123159329734800) (lf 9150666047623862812768) (lf 123159329734800) (lf 123159329734800)) (node (lf 1859763) (lf 7453160222693544607756) (lf 1859763) (lf 1859763))) (node (node (lf 7822230220957885309074) (lf 16644104312) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 532535) (lf 126455917625396) (lf 532535) (lf 532535)) (node (lf 66526963769431) (lf 1130522263792844822) (lf 66526963769431) (lf 66526963769431)) (node (lf 3227927) (lf 7969885235038023893014) (lf 3227927) (lf 3227927))) (node (node (lf 14832345243) (lf 8265096191712208519192) (lf 14832345243) (lf 14832345243)) (node (lf 4765294659) (lf 12482986042) (lf 4765294659) (lf 4765294659)) (node (lf 15101321425) (lf 1130531062570352702) (lf 15101321425) (lf 15101321425)) (node (lf 3490145) (lf 8781650069469870669862) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11074117765) (lf 1053936880133685292) (lf 11074117765) (lf 11074117765)) (node (lf 7046832167) (lf 8264961094718503436332) (lf 7046832167) (lf 7046832167)) (node (lf 128656485138570) (lf 13690945612) (lf 128656485138570) (lf 128656485138570)) (node (lf 7315742797) (lf 7969741112153366380552) (lf 7315742797) (lf 7315742797))) (node (node (lf 1140957193) (lf 954875280517398604) (lf 1140957193) (lf 1140957193)) (node (lf 4362477613) (lf 837768492777685044) (lf 4362477613) (lf 4362477613)) (node (lf 12544308436063486623812) (lf 1130485978969063432) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16577781975) (lf 972854491231944716) (lf 16577781975) (lf 16577781975))) (node (node (lf 118209782210711) (lf 7895981166252251250712) (lf 118209782210711) (lf 118209782210711)) (node (lf 34638710399003) (lf 1008906378532159542) (lf 34638710399003) (lf 34638710399003)) (node (lf 136903762043093) (lf 1130534358689366042) (lf 136903762043093) (lf 136903762043093)) (node (lf 3375413) (lf 7453232293481722200100) (lf 3375413) (lf 3375413))) (node (node (lf 1302679) (lf 9150620972045170425880) (lf 1302679) (lf 1302679)) (node (lf 42336097181763) (lf 7896125303430559924288) (lf 42336097181763) (lf 42336097181763)) (node (lf 15638225093) (lf 1130531063375659082) (lf 15638225093) (lf 15638225093)) (node (lf 3359091) (lf 936857579513495600) (lf 3359091) (lf 3359091)))) (node (node (node (lf 79791760533807327459983364) (lf 12080701492) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 58827831861283) (lf 9150449846254446313516) (lf 58827831861283) (lf 58827831861283)) (node (lf 114912724033677) (lf 1117009263874228308) (lf 114912724033677) (lf 114912724033677)) (node (lf 1080995317913796782) (lf 999873890375565320) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10403094675) (lf 1008923973335646294) (lf 10403094675) (lf 10403094675)) (node (lf 12550824099) (lf 918833285130944564) (lf 12550824099) (lf 12550824099)) (node (lf 990910679573217428) (lf 1130485979237498892) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 2056427) (lf 7674593213570546450452) (lf 2056427) (lf 2056427))) (node (node (lf 10268893333) (lf 7527091320773662916632) (lf 10268893333) (lf 10268893333)) (node (lf 4362575931) (lf 1116992771199811638) (lf 4362575931) (lf 4362575931)) (node (lf 52232909840411) (lf 1130525563401519142) (lf 52232909840411) (lf 52232909840411)) (node (lf 3457353) (lf 7969930278730879074340) (lf 3457353) (lf 3457353))) (node (node (lf 12953297041) (lf 9150359765465805717532) (lf 12953297041) (lf 12953297041)) (node (lf 98530627489893313900199942) (lf 9150620994035402981440) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108203214755541699262988326) (lf 630578717843881992) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3473789) (lf 7969885260326791331908) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080947482513244184) (lf 8560289168072744091736) (lf 77978150488493595035746308)) (node (lf 15235080355) (lf 9150503880653881835548) (lf 15235080355) (lf 15235080355)) (node (lf 48933703852101) (lf 1053959967663112264) (lf 48933703852101) (lf 48933703852101)) (node (lf 9076870067985174806694) (lf 7305586267904576503816) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 81000834017446539126980612) (lf 1116994971498381370) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 24741897609229) (lf 8634031084182186917932) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388905489) (lf 131955757547606) (lf 44535388905489) (lf 44535388905489)) (node (lf 1007735) (lf 7969930263337716285448) (lf 1007735) (lf 1007735))) (node (node (lf 117110136283283) (lf 15033524320) (lf 117110136283283) (lf 117110136283283)) (node (lf 135802505322647) (lf 8265105214304626065460) (lf 135802505322647) (lf 135802505322647)) (node (lf 9076798002144061571270) (lf 1130525562193559572) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3260681) (lf 7453250300183650320406) (lf 3260681) (lf 3260681))) (node (node (lf 6862900449933387776138) (lf 1008889885857742872) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105015911309487) (lf 918836584605384762) (lf 105015911309487) (lf 105015911309487)) (node (lf 15034212510) (lf 118755108257840) (lf 15034212510) (lf 15034212510)) (node (lf 3359067) (lf 7969876236634862157862) (lf 3359067) (lf 3359067)))) (node (node (node (lf 7158066364012550996100) (lf 1116978478555529244) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127005875364007) (lf 810742495758942252) (lf 127005875364007) (lf 127005875364007)) (node (lf 58829174317131) (lf 15704342600) (lf 58829174317131) (lf 58829174317131)) (node (lf 61030211084363) (lf 7674584199774221926408) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 81605370723245044590002182) (lf 117657073008712) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228243499) (lf 9150666019036560490540) (lf 4228243499) (lf 4228243499)) (node (lf 1728595) (lf 9150666050922397696102) (lf 1728595) (lf 1728595)) (node (lf 958549) (lf 6272586616372495335436) (lf 958549) (lf 958549))) (node (node (lf 1237015) (lf 6715317487938654404632) (lf 1237015) (lf 1237015)) (node (lf 8120623129) (lf 131953475846196) (lf 8120623129) (lf 8120623129)) (node (lf 66526426882073) (lf 1130494776270176282) (lf 66526426882073) (lf 66526426882073)) (node (lf 3375389) (lf 8191291199919214952470) (lf 3375389) (lf 3375389))) (node (node (lf 10537312397) (lf 8265105198911463276568) (lf 10537312397) (lf 10537312397)) (node (lf 6644359235) (lf 8855491099955487916090) (lf 6644359235) (lf 6644359235)) (node (lf 15101272273) (lf 1130522266879852612) (lf 15101272273) (lf 15101272273)) (node (lf 3457383) (lf 8781541985277836836906) (lf 3457383) (lf 3457383)))) (node (node (node (lf 13221798021) (lf 11543863340) (lf 13221798021) (lf 13221798021)) (node (lf 401445) (lf 837764093523214380) (lf 401445) (lf 401445)) (node (lf 42336231399437) (lf 9150621000632472748108) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315497005) (lf 765686706665242632) (lf 7315497005) (lf 7315497005))) (node (node (lf 5435957257) (lf 1053954472319729740) (lf 5435957257) (lf 5435957257)) (node (lf 91882494649641645491191824) (lf 9150422829054728552500) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 12544308436063486509076) (lf 1130496974085505032) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 8121032793) (lf 8560226075896518934540) (lf 8121032793) (lf 8121032793))) (node (node (lf 7896026205551489900678) (lf 9150359763266782461976) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 32439015923739) (lf 12214403126) (lf 32439015923739) (lf 32439015923739)) (node (lf 136903762043033) (lf 1130514568150859812) (lf 136903762043033) (lf 136903762043033)) (node (lf 3359035) (lf 8560036937906308562980) (lf 3359035) (lf 3359035))) (node (node (lf 12819095707) (lf 128653061865496) (lf 12819095707) (lf 12819095707)) (node (lf 46734143692805) (lf 112163071557696) (lf 46734143692805) (lf 46734143692805)) (node (lf 15571108036) (lf 1044949470611832912) (lf 15571108036) (lf 15571108036)) (node (lf 3375481) (lf 1044949469739221040) (lf 3375481) (lf 3375481)))) (node (node (node (lf 83572078723204) (lf 918834388602028086) (lf 83572078723204) (lf 83572078723204)) (node (lf 96218878664867) (lf 94564040376364) (lf 96218878664867) (lf 96218878664867)) (node (lf 990906280989769868) (lf 123159530176596) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1974385) (lf 7305766411889671651336) (lf 1974385) (lf 1974385))) (node (node (lf 12013723795) (lf 1053959969877868630) (lf 12013723795) (lf 12013723795)) (node (lf 3557072917) (lf 1008905279020531764) (lf 3557072917) (lf 3557072917)) (node (lf 1761367) (lf 1130496974353940492) (lf 1761367) (lf 1761367)) (node (lf 1711434936395595836) (lf 7674728321559367811092) (lf 1711434936395595836) (lf 1711434936395595836))) (node (node (lf 14563877015) (lf 100065759117336) (lf 14563877015) (lf 14563877015)) (node (lf 4362575925) (lf 126456051843126) (lf 4362575925) (lf 4362575925)) (node (lf 15101305045) (lf 1130507971483648042) (lf 15101305045) (lf 15101305045)) (node (lf 3342667) (lf 765703199339659302) (lf 3342667) (lf 3342667))) (node (node (lf 15101075609) (lf 8264952078723155656732) (lf 15101075609) (lf 15101075609)) (node (lf 127008023044291) (lf 9150666030031676768320) (lf 127008023044291) (lf 127008023044291)) (node (lf 135805726957799) (lf 7674476113383164837896) (lf 135805726957799) (lf 135805726957799)) (node (lf 136348770959367) (lf 8560226106682844512324) (lf 136348770959367) (lf 136348770959367))))) (node (node (node (node (lf 1335429) (lf 774704907143184412) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 9150548916650155622428) (lf 1351717) (lf 1351717)) (node (lf 48933166948361) (lf 128649974726728) (lf 48933166948361) (lf 48933166948361)) (node (lf 66527500755017) (lf 8781325793804024987656) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 95118293049477) (lf 105562444988480) (lf 95118293049477) (lf 95118293049477)) (node (lf 90673421238059478307602444) (lf 9150548925446248644652) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 101553310987325458780586000) (lf 15435874394) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056439) (lf 8191327221019652587528) (lf 2056439) (lf 2056439))) (node (node (lf 117108257235077) (lf 15436144742) (lf 117108257235077) (lf 117108257235077)) (node (lf 1107989974220161174) (lf 1080962874132348980) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9076798002144061472918) (lf 1130494776001740822) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3162383) (lf 1044917583901753366) (lf 3162383) (lf 3162383))) (node (node (lf 837756402512576650) (lf 1116976278525247512) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 864796144299262110) (lf 9150503897146556252218) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1585320401457315920) (lf 138003608223792) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3490139) (lf 8560181054193896308774) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4630585349) (lf 864785695783780396) (lf 4630585349) (lf 4630585349)) (node (lf 1035927981531652230) (lf 8264952087519248678956) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 99739700883462732043010058) (lf 8634031101774372962380) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 109412288167125515646877738) (lf 8781388844198808289288) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1433745) (lf 126452897726536) (lf 1433745) (lf 1433745)) (node (lf 7449600047) (lf 7527091336166825705524) (lf 7449600047) (lf 7449600047)) (node (lf 14430150867) (lf 136355146301546) (lf 14430150867) (lf 14430150867)) (node (lf 8121147479) (lf 7231871351402665394188) (lf 8121147479) (lf 8121147479))) (node (node (lf 84023517438318590189256710) (lf 9150287705672744402968) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 434201) (lf 9150422830154240180278) (lf 434201) (lf 434201)) (node (lf 66526426865737) (lf 1130507970409906202) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227943) (lf 8560289131788860375062) (lf 3227943) (lf 3227943))) (node (node (lf 990878240020267148) (lf 117657945423896) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15235326147) (lf 131953878499386) (lf 15235326147) (lf 15235326147)) (node (lf 1925347) (lf 1130514570432561222) (lf 1925347) (lf 1925347)) (node (lf 3285391) (lf 8560289142783976652842) (lf 3285391) (lf 3285391)))) (node (node (node (lf 581639) (lf 954862086109429812) (lf 581639) (lf 581639)) (node (lf 7046733833) (lf 8264979109117012951084) (lf 7046733833) (lf 7046733833)) (node (lf 12249124497688531386380) (lf 128656551526476) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 13503521126143398363182) (lf 7969759126551875895304) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 14026940557) (lf 963886877550231636) (lf 14026940557) (lf 14026940557)) (node (lf 3959873587) (lf 7822284277342989189172) (lf 3959873587) (lf 3959873587)) (node (lf 121510330785989) (lf 1130512367248523272) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712122600) (lf 6124994653782087483412) (lf 16712122600) (lf 16712122600))) (node (node (lf 1677910037) (lf 7896017195049270280216) (lf 1677910037) (lf 1677910037)) (node (lf 105015911276715) (lf 7896161326730020814902) (lf 105015911276715) (lf 105015911276715)) (node (lf 136904298930329) (lf 137999849750566) (lf 136904298930329) (lf 136904298930329)) (node (lf 3350935) (lf 909817289648767012) (lf 3350935) (lf 3350935))) (node (node (lf 10671595673) (lf 6862963500321660567580) (lf 10671595673) (lf 10671595673)) (node (lf 14295802051) (lf 116561118134336) (lf 14295802051) (lf 14295802051)) (node (lf 15570862244) (lf 1130531064315183192) (lf 15570862244) (lf 15570862244)) (node (lf 3473785) (lf 1044957166320730160) (lf 3473785) (lf 3473785)))) (node (node (node (lf 221195) (lf 1035927978913873974) (lf 221195) (lf 221195)) (node (lf 129204227498147) (lf 1116987273641525292) (lf 129204227498147) (lf 129204227498147)) (node (lf 5436465223) (lf 128657088397396) (lf 5436465223) (lf 5436465223)) (node (lf 62129454063665) (lf 7453367386077380771848) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7748434236364146507923) (lf 123154631229530) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12148162708) (lf 918833286070501428) (lf 12148162708) (lf 12148162708)) (node (lf 52232641372183) (lf 1130512367516958732) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195139) (lf 7969930269934786052116) (lf 3195139) (lf 3195139))) (node (node (lf 14563877001) (lf 102264782405656) (lf 14563877001) (lf 14563877001)) (node (lf 4094074909) (lf 864793389076840506) (lf 4094074909) (lf 4094074909)) (node (lf 14832803997) (lf 1130517867088445482) (lf 14832803997) (lf 14832803997)) (node (lf 3342673) (lf 882796790993518630) (lf 3342673) (lf 3342673))) (node (node (lf 1008911880251736216) (lf 100066027552796) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 126458200121478) (lf 963882476215304264) (lf 126458200121478) (lf 126458200121478)) (node (lf 135805324288167) (lf 6051198663690790535176) (lf 135805324288167) (lf 135805324288167)) (node (lf 819738704125280280) (lf 8191291226307494019142) (lf 819738704125280280) (lf 819738704125280280))))) (node (node (node (node (lf 1335431) (lf 85770967253020) (lf 1335431) (lf 1335431)) (node (lf 99517413499013) (lf 123155772080156) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729796874249) (lf 1053965465221333064) (lf 57729796874249) (lf 57729796874249)) (node (lf 8121098345) (lf 7674539163777948139528) (lf 8121098345) (lf 8121098345))) (node (node (lf 6346382602072256233604) (lf 1053947875249963072) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11611226252) (lf 11543461932) (lf 11611226252) (lf 11611226252)) (node (lf 132506252353741) (lf 16107044954) (lf 132506252353741) (lf 132506252353741)) (node (lf 2056419) (lf 8781650052977196253192) (lf 2056419) (lf 2056419))) (node (node (lf 117110136348821) (lf 1117021359509012586) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362526773) (lf 9150593965840568942644) (lf 4362526773) (lf 4362526773)) (node (lf 48934106603593) (lf 1130512368188047382) (lf 48934106603593) (lf 48934106603593)) (node (lf 3293455) (lf 7305793441184017317910) (lf 3293455) (lf 3293455))) (node (node (lf 1279055281468424212) (lf 8855355973274968883224) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 4362592317) (lf 116560715481146) (lf 4362592317) (lf 4362592317)) (node (lf 193520556769360) (lf 1130514569895690302) (lf 193520556769360) (lf 193520556769360)) (node (lf 3375457) (lf 8781587019075087368230) (lf 3375457) (lf 3375457)))) (node (node (node (lf 10000343173) (lf 954857688331354156) (lf 10000343173) (lf 10000343173)) (node (lf 2617548809) (lf 9150395803058917769260) (lf 2617548809) (lf 2617548809)) (node (lf 128656552321218) (lf 117661435084876) (lf 128656552321218) (lf 128656552321218)) (node (lf 1126030764498763946) (lf 7231871349203642138632) (lf 1126030764498763946) (lf 1126030764498763946))) (node (node (lf 1433735) (lf 136348502523976) (lf 1433735) (lf 1433735)) (node (lf 12819226791) (lf 8264961099116549947444) (lf 12819226791) (lf 12819226791)) (node (lf 14430134419) (lf 16845283376) (lf 14430134419) (lf 14430134419)) (node (lf 7986667575) (lf 8191102043237306908684) (lf 7986667575) (lf 7986667575))) (node (node (lf 118207768879251) (lf 6862963498122637312024) (lf 118207768879251) (lf 118207768879251)) (node (lf 991297) (lf 9150449851752004452406) (lf 991297) (lf 991297)) (node (lf 53332287234073) (lf 1130517866014703642) (lf 53332287234073) (lf 53332287234073)) (node (lf 3195179) (lf 8191102050933888303130) (lf 3195179) (lf 3195179))) (node (node (lf 4228112407) (lf 8634085116382599184408) (lf 4228112407) (lf 4228112407)) (node (lf 14161633475) (lf 1008911876090298432) (lf 14161633475) (lf 14161633475)) (node (lf 15504007363) (lf 1130534361642156102) (lf 15504007363) (lf 15504007363)) (node (lf 3441009) (lf 1044939574134423600) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1630343) (lf 1053941277911760948) (lf 1630343) (lf 1630343)) (node (lf 860169) (lf 9150422824656682041388) (lf 860169) (lf 860169)) (node (lf 114912724082829) (lf 8265105231896812109908) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507192058031) (lf 891787497708060680) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1204243) (lf 1080980467862077524) (lf 1204243) (lf 1204243)) (node (lf 12148170899) (lf 8486367063997741006900) (lf 12148170899) (lf 12148170899)) (node (lf 121510599237781) (lf 1130525561388253192) (lf 121510599237781) (lf 121510599237781)) (node (lf 2056315) (lf 738671705970737172) (lf 2056315) (lf 2056315))) (node (node (lf 1677893641) (lf 8855247886883911794712) (lf 1677893641) (lf 1677893641)) (node (lf 1126004372998078618) (lf 9150548930943806783542) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1117012018962530456) (lf 1130514568285077542) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 3227975) (lf 7969849213937586257956) (lf 3227975) (lf 3227975))) (node (node (lf 15101075615) (lf 7895981168451274506268) (lf 15101075615) (lf 15101075615)) (node (lf 14295801989) (lf 1053947873035239488) (lf 14295801989) (lf 14295801989)) (node (lf 57731273252903) (lf 1130534363923857512) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375485) (lf 7969876249829001691198) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1269899) (lf 12214919222) (lf 1269899) (lf 1269899)) (node (lf 6862972516324592599178) (lf 8265060173910305767468) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6375989323) (lf 14362034262) (lf 6375989323) (lf 6375989323)) (node (lf 13577312604388730732592) (lf 8560172030501967134728) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 46732801155093) (lf 1106010) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228309031) (lf 9150503893848021368884) (lf 4228309031) (lf 4228309031)) (node (lf 119311441748167) (lf 1130534357749841932) (lf 119311441748167) (lf 119311441748167)) (node (lf 3293443) (lf 7674539171474529533974) (lf 3293443) (lf 3293443))) (node (node (lf 50031738740763) (lf 8486367048604578218008) (lf 50031738740763) (lf 50031738740763)) (node (lf 96111964126363120197550110) (lf 918836583665827898) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332690034775) (lf 1130534359763107882) (lf 53332690034775) (lf 53332690034775)) (node (lf 3473749) (lf 999890383049981990) (lf 3473749) (lf 3473749))) (node (node (lf 2885984291) (lf 9150422815860589019164) (lf 2885984291) (lf 2885984291)) (node (lf 57729259987013) (lf 13690830920) (lf 57729259987013) (lf 57729259987013)) (node (lf 135805726941351) (lf 7305577260705321746440) (lf 135805726941351) (lf 135805726941351)) (node (lf 918817896196046872) (lf 8560289158177139441734) (lf 918817896196046872) (lf 918817896196046872)))))) (node (node (node (node (node (lf 286739) (lf 1008889888743620632) (lf 8781623070961850581072) (lf 286739)) (node (lf 15235063971) (lf 1053928081825792028) (lf 15235063971) (lf 15235063971)) (node (lf 57730333745223) (lf 1117009263874179144) (lf 57730333745223) (lf 57730333745223)) (node (lf 8781695141208057757862) (lf 675614714117668872) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 42334217805837) (lf 102263641817146) (lf 42334217805837) (lf 42334217805837)) (node (lf 1417261) (lf 112161729380396) (lf 1417261) (lf 1417261)) (node (lf 1712209) (lf 9150639020528540401750) (lf 1712209) (lf 1712209)) (node (lf 132507124957392) (lf 8781541966586139164680) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 117108257235091) (lf 15033171975) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015642841239) (lf 8855392017465150701620) (lf 105015642841239) (lf 105015642841239)) (node (lf 135804250415255) (lf 137998641790996) (lf 135804250415255) (lf 135804250415255)) (node (lf 3383707) (lf 7969741119849947774998) (lf 3383707) (lf 3383707))) (node (node (lf 85232590957989897410068490) (lf 954846689523990552) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115691405471) (lf 1080966172667084858) (lf 106115691405471) (lf 106115691405471)) (node (lf 123710025162911) (lf 114357061681200) (lf 123710025162911) (lf 123710025162911)) (node (lf 3424599) (lf 8560145025396877279270) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1335443) (lf 1008892087766876188) (lf 1335443) (lf 1335443)) (node (lf 6912663591) (lf 131951865233436) (lf 6912663591) (lf 6912663591)) (node (lf 99135754527527676485861384) (lf 15435874376) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136905372803303) (lf 7231862342004387381256) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 253969) (lf 116557292929096) (lf 253969) (lf 253969)) (node (lf 4228259887) (lf 8855491092258906521644) (lf 4228259887) (lf 4228259887)) (node (lf 131955422757008) (lf 131956428636256) (lf 131955422757008) (lf 131955422757008)) (node (lf 1728691) (lf 7674521151578461880332) (lf 1728691) (lf 1728691))) (node (node (lf 7822230218758660702340) (lf 16644137080) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8120705079) (lf 9150639001836842729524) (lf 8120705079) (lf 8120705079)) (node (lf 53332287348761) (lf 1130525562327777302) (lf 53332287348761) (lf 53332287348761)) (node (lf 3277079) (lf 8191246163922941165590) (lf 3277079) (lf 3277079))) (node (node (lf 86322065875085) (lf 8634031073187070640152) (lf 86322065875085) (lf 86322065875085)) (node (lf 5033730115) (lf 123157785346106) (lf 5033730115) (lf 5033730115)) (node (lf 123709890961617) (lf 1130534361105285182) (lf 123709890961617) (lf 123709890961617)) (node (lf 3514795) (lf 8781695105466144456742) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221601413) (lf 1080958477897957420) (lf 13221601413) (lf 13221601413)) (node (lf 319497) (lf 8633895976193365557292) (lf 319497) (lf 319497)) (node (lf 1679437) (lf 8634085144969901506636) (lf 1679437) (lf 1679437)) (node (lf 7315742765) (lf 8191102041038283653128) (lf 7315742765) (lf 7315742765))) (node (node (lf 3288473613) (lf 963882479772155980) (lf 3288473613) (lf 3288473613)) (node (lf 7583703085) (lf 8264979113515059462196) (lf 7583703085) (lf 7583703085)) (node (lf 12544308436063486623764) (lf 1130488177992351752) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16577781943) (lf 1044912086343614476) (lf 16577781943) (lf 16577781943))) (node (node (lf 6715326495144419672198) (lf 774702704831594520) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 33539064422427) (lf 1053942375476953142) (lf 33539064422427) (lf 33539064422427)) (node (lf 119311441764505) (lf 1130494776941264932) (lf 119311441764505) (lf 119311441764505)) (node (lf 3506485) (lf 7674593222366639472676) (lf 3506485) (lf 3506485))) (node (node (lf 1564831) (lf 126454038577176) (lf 1564831) (lf 1564831)) (node (lf 46734143692867) (lf 8633995066380284166208) (lf 46734143692867) (lf 46734143692867)) (node (lf 15638225061) (lf 1130534361910591562) (lf 15638225061) (lf 15638225061)) (node (lf 3473779) (lf 972886377069330480) (lf 3473779) (lf 3473779)))) (node (node (node (lf 684626317392527492) (lf 12080734260) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 90067113590792198824411146) (lf 105564659515436) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121509793800333) (lf 14227816532) (lf 121509793800333) (lf 121509793800333)) (node (lf 131957436268718) (lf 1044909887320358920) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 12013707411) (lf 1008923973604081750) (lf 12013707411) (lf 12013707411)) (node (lf 12550824083) (lf 954862082686779444) (lf 12550824083) (lf 12550824083)) (node (lf 972894631594852500) (lf 1130488178260787212) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2056379) (lf 855765297221992468) (lf 2056379) (lf 2056379))) (node (node (lf 84122774184073) (lf 8633895965198249279512) (lf 84122774184073) (lf 84122774184073)) (node (lf 4094124085) (lf 12214550582) (lf 4094124085) (lf 4094124085)) (node (lf 12765696389844703002698) (lf 1130531060959739942) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3195211) (lf 8191327236412815376420) (lf 3195211) (lf 3195211))) (node (node (lf 15100780689) (lf 94568469331996) (lf 15100780689) (lf 15100780689)) (node (lf 98531217785703672605851654) (lf 126456722931776) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108203214782563847118569510) (lf 7010393326728413020168) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3506557) (lf 8560181070686570725444) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1106053) (lf 1116976279800709144) (lf 8781695132953935151192) (lf 1106053)) (node (lf 12013887651) (lf 112160655638556) (lf 12013887651) (lf 12013887651)) (node (lf 57729796874309) (lf 1080981565829988424) (lf 57729796874309) (lf 57729796874309)) (node (lf 1908841) (lf 7674521149379438624776) (lf 1908841) (lf 1908841))) (node (node (lf 81000834017453136398098442) (lf 12483354682) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 26941055082509) (lf 9150539918246993887276) (lf 26941055082509) (lf 26941055082509)) (node (lf 62128917192781) (lf 136353804124246) (lf 62128917192781) (lf 62128917192781)) (node (lf 974931) (lf 8191291192222633558024) (lf 974931) (lf 974931))) (node (node (lf 99516339658901) (lf 1053968765970890854) (lf 99516339658901) (lf 99516339658901)) (node (lf 135801968320663) (lf 9150548929844295155764) (lf 135801968320663) (lf 135801968320663)) (node (lf 8191327264458147414166) (lf 1130534358286712852) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3178765) (lf 7674611229068567592982) (lf 3178765) (lf 3178765))) (node (node (lf 711654513434574986) (lf 1035911484024619032) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 105015911309471) (lf 8486421110491804434490) (lf 105015911309471) (lf 105015911309471)) (node (lf 123160269340830) (lf 118755510911024) (lf 123160269340830) (lf 123160269340830)) (node (lf 3391835) (lf 7674737338654227218470) (lf 3391835) (lf 3391835)))) (node (node (node (lf 872488965) (lf 10470121500) (lf 872488965) (lf 872488965)) (node (lf 819750800901554310) (lf 7527082324569524437036) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 58829979623499) (lf 1117024657037197384) (lf 58829979623499) (lf 58829979623499)) (node (lf 61030211084331) (lf 7969732104954111623176) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 1187979) (lf 9328869448) (lf 1187979) (lf 1187979)) (node (lf 7449468971) (lf 131952938975276) (lf 7449468971) (lf 7449468971)) (node (lf 5839167571) (lf 136354877866086) (lf 5839167571) (lf 5839167571)) (node (lf 958517) (lf 7969732107153134878732) (lf 958517) (lf 958517))) (node (node (lf 47830433718291) (lf 6862891440528599253016) (lf 47830433718291) (lf 47830433718291)) (node (lf 532533) (lf 136351522422836) (lf 532533) (lf 532533)) (node (lf 53332287332425) (lf 765696606900404250) (lf 53332287332425) (lf 53332287332425)) (node (lf 3391773) (lf 8191327228716233981974) (lf 3391773) (lf 3391773))) (node (node (lf 14832345237) (lf 8634040080386325397528) (lf 14832345237) (lf 14832345237)) (node (lf 13356277955) (lf 9150639005135377612858) (lf 13356277955) (lf 13356277955)) (node (lf 1013431976714764496) (lf 1130525565414785092) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3359083) (lf 8560226092389193351210) (lf 3359083) (lf 3359083)))) (node (node (node (lf 73735) (lf 819754097288069172) (lf 73735) (lf 73735)) (node (lf 3288637449) (lf 7527109346167288709164) (lf 3288637449) (lf 3288637449)) (node (lf 44535388872717) (lf 126457528238156) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 7010528434717234380808) (lf 1957999) (lf 1957999))) (node (node (lf 5436219409) (lf 1117004866834595916) (lf 5436219409) (lf 5436219409)) (node (lf 1466419) (lf 102266661453876) (lf 1466419) (lf 1466419)) (node (lf 121510599237843) (lf 137997836484616) (lf 121510599237843) (lf 121510599237843)) (node (lf 13872496543863466164312) (lf 8560262104693537964044) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 7896026205551422750854) (lf 94568200896536) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 94905178124558541550665770) (lf 8265060179407863906358) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 136904298930389) (lf 1130525563267301412) (lf 136904298930389) (lf 136904298930389)) (node (lf 3522875) (lf 8781397866791225835556) (lf 3522875) (lf 3522875))) (node (node (lf 12819095703) (lf 9150666008041444212760) (lf 12819095703) (lf 12819095703)) (node (lf 11953832472922519257092) (lf 7896161332227578953792) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15571108004) (lf 1130534362313244752) (lf 15571108004) (lf 15571108004)) (node (lf 3408249) (lf 999917870841004080) (lf 3408249) (lf 3408249)))) (node (node (node (lf 83572548509830) (lf 954863185621057590) (lf 83572548509830) (lf 83572548509830)) (node (lf 102816082665643) (lf 1008900880974020652) (lf 102816082665643) (lf 102816082665643)) (node (lf 990904631520952460) (lf 9150621005030519259220) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129856913489) (lf 7453340364479616499720) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14161207443) (lf 1080981567373705302) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025196665124454420) (lf 1080962874132201524) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 52232775720983) (lf 137998104920076) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056413) (lf 7674737328758622568468) (lf 2056413) (lf 2056413))) (node (node (lf 10268876937) (lf 837753099614896152) (lf 10268876937) (lf 10268876937)) (node (lf 4362575917) (lf 128655075131446) (lf 4362575917) (lf 4362575917)) (node (lf 15101305037) (lf 1130511270018580522) (lf 15101305037) (lf 15101305037)) (node (lf 3440973) (lf 7453250308979743342630) (lf 3440973) (lf 3440973))) (node (node (lf 15101075601) (lf 8486313007608072929308) (lf 15101075601) (lf 15101075601)) (node (lf 117661100425350) (lf 131954281152576) (lf 117661100425350) (lf 117661100425350)) (node (lf 131407277777095) (lf 8559919828922833928200) (lf 131407277777095) (lf 131407277777095)) (node (lf 702645113813434392) (lf 8560262135479863541828) (lf 702645113813434392) (lf 702645113813434392))))) (node (node (node (node (lf 1597573) (lf 810733703893778460) (lf 1597573) (lf 1597573)) (node (lf 3557138469) (lf 117658213859356) (lf 3557138469) (lf 3557138469)) (node (lf 57729259970569) (lf 131948912263240) (lf 57729259970569) (lf 57729259970569)) (node (lf 8121032807) (lf 6125012661583527231496) (lf 8121032807) (lf 8121032807))) (node (node (lf 112710479093893) (lf 918839886428602432) (lf 112710479093893) (lf 112710479093893)) (node (lf 95119232770189) (lf 117659287601196) (lf 95119232770189) (lf 95119232770189)) (node (lf 101553901283135817486237712) (lf 1080992560946430042) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023651) (lf 8560262102494514708488) (lf 2023651) (lf 2023651))) (node (node (lf 117110136316053) (lf 15435874315) (lf 117110136316053) (lf 117110136316053)) (node (lf 1107986125593821334) (lf 1116991671688183860) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9076798001593970114710) (lf 1130496975025029142) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3211535) (lf 7969849206241004863510) (lf 3211535) (lf 3211535))) (node (node (lf 1286173) (lf 10201137176) (lf 1286173) (lf 1286173)) (node (lf 864796144030826654) (lf 112162668904506) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 193520556818520) (lf 138004279394352) (lf 193520556818520) (lf 193520556818520)) (node (lf 3539291) (lf 7674755353052736733222) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1409392645) (lf 94567060275244) (lf 1409392645) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 8486313016404165951532) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291233317385855918090) (lf 9150539935839179931724) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 131407411765419) (lf 6272640657369000624136) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1302667) (lf 128652189450312) (lf 1302667) (lf 1302667)) (node (lf 11745452199) (lf 7822239241346715402292) (lf 11745452199) (lf 11745452199)) (node (lf 14295916739) (lf 136355548954736) (lf 14295916739) (lf 14295916739)) (node (lf 8121147447) (lf 7453232280287582666764) (lf 8121147447) (lf 8121147447))) (node (node (lf 84023517546408279848181766) (lf 85772107743256) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 991285) (lf 102266795671606) (lf 991285) (lf 991285)) (node (lf 48933972287513) (lf 1130511268944838682) (lf 48933972287513) (lf 48933972287513)) (node (lf 3260711) (lf 6272640667264605274138) (lf 3260711) (lf 3260711))) (node (node (lf 2080595991) (lf 1053925882802683928) (lf 2080595991) (lf 2080595991)) (node (lf 13624729795) (lf 136351925076026) (lf 13624729795) (lf 13624729795)) (node (lf 1859779) (lf 1130517868967493702) (lf 1859779) (lf 1859779)) (node (lf 3309935) (lf 882809985133166640) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1122439) (lf 963869285632622644) (lf 1122439) (lf 1122439)) (node (lf 401417) (lf 8486340038001930223660) (lf 401417) (lf 401417)) (node (lf 12249124497688531337228) (lf 9150666036628746534988) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 13503516619794991923246) (lf 8560054936911655288840) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1187977) (lf 963886877818667092) (lf 1187977) (lf 1187977)) (node (lf 12282405043) (lf 7896071253637961613364) (lf 12282405043) (lf 12282405043)) (node (lf 121510330785941) (lf 1130514566271811592) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712122584) (lf 7305586274501646270484) (lf 16712122584) (lf 16712122584))) (node (node (lf 1677910025) (lf 8264952076524132401176) (lf 1677910025) (lf 1677910025)) (node (lf 105015911276699) (lf 8265096208204882935862) (lf 105015911276699) (lf 105015911276699)) (node (lf 1117015867454570708) (lf 1130507971215212582) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3547567) (lf 972867685371478052) (lf 3547567) (lf 3547567))) (node (node (lf 12953313437) (lf 7084324429206577840156) (lf 12953313437) (lf 12953313437)) (node (lf 14295867589) (lf 963875879414054976) (lf 14295867589) (lf 14295867589)) (node (lf 1892455) (lf 1130534362850115672) (lf 1892455) (lf 1892455)) (node (lf 3506553) (lf 1071978764487606320) (lf 3506553) (lf 3506553)))) (node (node (node (lf 352267) (lf 1080963975187660854) (lf 352267) (lf 352267)) (node (lf 129205167038635) (lf 11543314476) (lf 129205167038635) (lf 129205167038635)) (node (lf 6376005711) (lf 131955623329876) (lf 6376005711) (lf 6376005711)) (node (lf 13577312605488510992464) (lf 7674728314962298044424) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1220629) (lf 128652189450330) (lf 1220629) (lf 1220629)) (node (lf 99517749035156) (lf 8265060178308352278580) (lf 99517749035156) (lf 99517749035156)) (node (lf 103367511432038939215151174) (lf 1130517865075179532) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3219847) (lf 8191327227616722354196) (lf 3219847) (lf 3219847))) (node (node (lf 972861642219094152) (lf 864774696171208728) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4094009373) (lf 8633941019886220738618) (lf 4094009373) (lf 4094009373)) (node (lf 14832738461) (lf 1130522265135022122) (lf 14832738461) (lf 14832738461)) (node (lf 3375445) (lf 909818389160394790) (lf 3375445) (lf 3375445))) (node (node (lf 1008911880251736208) (lf 7084387479601361141788) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 1035945575395639430) (lf 112156226453576) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 128108608413863) (lf 6124985639985762959368) (lf 128108608413863) (lf 128108608413863)) (node (lf 864774700667502616) (lf 8560226107782356140102) (lf 864774700667502616) (lf 864774700667502616))))) (node (node (node (node (lf 1597575) (lf 85771235688476) (lf 1597575) (lf 1597575)) (node (lf 12148121765) (lf 126454307012636) (lf 12148121765) (lf 12148121765)) (node (lf 57730333745161) (lf 1117015860944044104) (lf 57730333745161) (lf 57730333745161)) (node (lf 7584161865) (lf 8781343808202534502408) (lf 7584161865) (lf 7584161865))) (node (node (lf 7526974222789667537028) (lf 1080969472745799744) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 95119165653132) (lf 8634085127377715462188) (lf 95119165653132) (lf 95119165653132)) (node (lf 132505178579089) (lf 16643981402) (lf 132505178579089) (lf 132505178579089)) (node (lf 2056403) (lf 8781695088973470040072) (lf 2056403) (lf 2056403))) (node (node (lf 117110136283269) (lf 1117021359777448042) (lf 117110136283269) (lf 117110136283269)) (node (lf 450613) (lf 123157382692916) (lf 450613) (lf 450613)) (node (lf 66526426882133) (lf 1130514567211335702) (lf 66526426882133) (lf 66526426882133)) (node (lf 3326223) (lf 7453367393773962166294) (lf 3326223) (lf 3326223))) (node (node (lf 1279055281468375052) (lf 9150503878454858579992) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 4362592305) (lf 117660227125306) (lf 4362592305) (lf 4362592305)) (node (lf 15101321437) (lf 1130517868430622782) (lf 15101321437) (lf 15101321437)) (node (lf 3408225) (lf 8191327237512327004198) (lf 3408225) (lf 3408225)))) (node (node (node (lf 11074084997) (lf 963864887586111532) (lf 11074084997) (lf 11074084997)) (node (lf 7046750245) (lf 98967589650476) (lf 7046750245) (lf 7046750245)) (node (lf 112163810721930) (lf 1053954470105006156) (lf 112163810721930) (lf 112163810721930)) (node (lf 1126030764498567338) (lf 7305658325498614562824) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 1433759) (lf 136348770959432) (lf 1433759) (lf 1433759)) (node (lf 16040452263) (lf 8486322028001467220020) (lf 16040452263) (lf 16040452263)) (node (lf 963886882651390098) (lf 138002266234954) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 16712130791) (lf 7453250294686092181516) (lf 16712130791) (lf 16712130791))) (node (node (lf 100615985504407) (lf 774702703623634968) (lf 100615985504407) (lf 100615985504407)) (node (lf 8120705049) (lf 105565330604086) (lf 8120705049) (lf 8120705049)) (node (lf 66526963769369) (lf 999883787524096026) (lf 66526963769369) (lf 66526963769369)) (node (lf 3309867) (lf 7010528444612839030810) (lf 3309867) (lf 3309867))) (node (node (lf 6375596055) (lf 8855446045267516456984) (lf 6375596055) (lf 6375596055)) (node (lf 15235375299) (lf 1080969471201968192) (lf 15235375299) (lf 15235375299)) (node (lf 15504007331) (lf 1130517869235929162) (lf 15504007331) (lf 15504007331)) (node (lf 3457393) (lf 891820483057057840) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1122313) (lf 1080962875676033076) (lf 1122313) (lf 1122313)) (node (lf 1400875) (lf 102266124582956) (lf 1400875) (lf 1400875)) (node (lf 121509793849541) (lf 8634040113371674230868) (lf 121509793849541) (lf 121509793849541)) (node (lf 131407411994799) (lf 909801896485978120) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1812111379) (lf 1117009264881107028) (lf 1812111379) (lf 1812111379)) (node (lf 12550856883) (lf 8855301945472603127860) (lf 12550856883) (lf 12550856883)) (node (lf 119311307415701) (lf 1130531058946473992) (lf 119311307415701) (lf 119311307415701)) (node (lf 1007723) (lf 7969732111551181389844) (lf 1007723) (lf 1007723))) (node (node (lf 48929945329673) (lf 9150395792063801491480) (lf 48929945329673) (lf 48929945329673)) (node (lf 1126004372998013082) (lf 117659958689846) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1117015867454570648) (lf 936839989810561062) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3260743) (lf 7674737337554715590692) (lf 3260743) (lf 3260743))) (node (node (lf 10537345169) (lf 8486276978811053899804) (lf 10537345169) (lf 10537345169)) (node (lf 954875284410613892) (lf 12885639232) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 61029808136231) (lf 6051162634893771505672) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391869) (lf 7969885257028256448574) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1400971) (lf 12214951990) (lf 1400971) (lf 1400971)) (node (lf 8633859947400709554314) (lf 8486421102795223040044) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7449731147) (lf 8634085150467459645526) (lf 7449731147) (lf 7449731147)) (node (lf 132507192074449) (lf 7674737322161552801800) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 46732801187861) (lf 1138778) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228309015) (lf 112162266251316) (lf 4228309015) (lf 4228309015)) (node (lf 119311441748119) (lf 1130485979774369812) (lf 119311441748119) (lf 119311441748119)) (node (lf 3318163) (lf 8191048005539336503318) (lf 3318163) (lf 3318163))) (node (node (lf 85231410240267290920763402) (lf 8855301930079440338968) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11732417495893935505438) (lf 954865381221662778) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 52232909938767) (lf 138001460478000) (lf 52232909938767) (lf 52232909938767)) (node (lf 3490133) (lf 1044926379994775590) (lf 3490133) (lf 3490133))) (node (node (lf 2886000675) (lf 102265050841116) (lf 2886000675) (lf 2886000675)) (node (lf 40136939708425) (lf 963886874261880904) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407143297191) (lf 7674512142180183867400) (lf 131407143297191) (lf 131407143297191)) (node (lf 954846692946640920) (lf 8560262138778398425162) (lf 954846692946640920) (lf 954846692946640920)))))) (node (node (node (node (node (lf 548883) (lf 1035911486239457304) (lf 8560289163674697580624) (lf 548883)) (node (lf 11476983971) (lf 1116978477548503068) (lf 11476983971) (lf 11476983971)) (node (lf 48933166964745) (lf 14227767368) (lf 48933166964745) (lf 48933166964745)) (node (lf 9076843046387410583718) (lf 7010438362724686807048) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 80999653353768227677749252) (lf 102263910252602) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055131685) (lf 7896161321232462676012) (lf 26941055131685) (lf 26941055131685)) (node (lf 53331750395977) (lf 128657222615126) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175136976) (lf 7674755336560062316552) (lf 16175136976) (lf 16175136976))) (node (node (lf 99516339626131) (lf 15033491552) (lf 99516339626131) (lf 99516339626131)) (node (lf 100617327796375) (lf 9150539922645040398388) (lf 100617327796375) (lf 100617327796375)) (node (lf 118211661586583) (lf 1130507970007253012) (lf 118211661586583) (lf 118211661586583)) (node (lf 3178761) (lf 8191102048734865047574) (lf 3178761) (lf 3178761))) (node (node (lf 102815008792731) (lf 963853888912949272) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115691372719) (lf 1116994970222919738) (lf 106115691372719) (lf 106115691372719)) (node (lf 15034212566) (lf 114357464334384) (lf 15034212566) (lf 15034212566)) (node (lf 3473751) (lf 7305793449980110340134) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1597587) (lf 1053928084040663068) (lf 1597587) (lf 1597587)) (node (lf 88859811120685952352403462) (lf 136349911810076) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663051) (lf 1080992560946430024) (lf 1663051) (lf 1663051)) (node (lf 16712081641) (lf 7305649318299359805448) (lf 16712081641) (lf 16712081641))) (node (node (lf 253963) (lf 116557561364552) (lf 253963) (lf 253963)) (node (lf 7449485359) (lf 9150638997438796218412) (lf 7449485359) (lf 7449485359)) (node (lf 1080987069898653840) (lf 136354475212896) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1126035161941164210) (lf 8191029985643268849676) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 7822230220957683957892) (lf 6346382606463792283672) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 450585) (lf 128654940913716) (lf 450585) (lf 450585)) (node (lf 66526426882121) (lf 1130534358420930582) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195163) (lf 7674755344256643710998) (lf 3195163) (lf 3195163))) (node (node (lf 121506572230805) (lf 9150539907251877609496) (lf 121506572230805) (lf 121506572230805)) (node (lf 5033746499) (lf 8855473085556978401338) (lf 5033746499) (lf 5033746499)) (node (lf 15101305049) (lf 1130512371275055172) (lf 15101305049) (lf 15101305049)) (node (lf 3359079) (lf 972870983906361386) (lf 3359079) (lf 3359079)))) (node (node (node (lf 11074183301) (lf 1116987274648551468) (lf 11074183301) (lf 11074183301)) (node (lf 860199) (lf 100067101294636) (lf 860199) (lf 860199)) (node (lf 44535388921925) (lf 9150593979034708475980) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584194637) (lf 8560036922513145774088) (lf 7584194637) (lf 7584194637))) (node (node (lf 5435957261) (lf 112159514902604) (lf 5435957261) (lf 5435957261)) (node (lf 62126769446957) (lf 8486340042399976734772) (lf 62126769446957) (lf 62126769446957)) (node (lf 102762974708232082422267924) (lf 1130493675550572552) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16577650871) (lf 7969876222341210996748) (lf 16577650871) (lf 16577650871))) (node (node (lf 7895918115861830975622) (lf 8633850929201975492632) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 34638576115739) (lf 1080963973643829302) (lf 34638576115739) (lf 34638576115739)) (node (lf 136904298930391) (lf 137999715532836) (lf 136904298930391) (lf 136904298930391)) (node (lf 3522869) (lf 7969741127546529169444) (lf 3522869) (lf 3522869))) (node (node (lf 1826975) (lf 8855491081263790243864) (lf 1826975) (lf 1826975)) (node (lf 46734412161093) (lf 8855355995265201438784) (lf 46734412161093) (lf 46734412161093)) (node (lf 15235326117) (lf 1130522267685158992) (lf 15235326117) (lf 15235326117)) (node (lf 3506547) (lf 1044943972181000240) (lf 3506547) (lf 3506547)))) (node (node (node (lf 684626317392527492) (lf 864791193073483830) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 90068884478223274941366282) (lf 954857684640268332) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 990906280989769924) (lf 8634085149367948017748) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 131957436235950) (lf 1071931485487235080) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 14161191059) (lf 1035945571099918422) (lf 14161191059) (lf 14161191059)) (node (lf 1482805) (lf 963869282075738164) (lf 1482805) (lf 1482805)) (node (lf 990909030104334484) (lf 1130493675819008012) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1007677) (lf 972858889278455828) (lf 1007677) (lf 1007677))) (node (node (lf 119307280507029) (lf 8855256894083166552088) (lf 119307280507029) (lf 119307280507029)) (node (lf 4094124077) (lf 8634085132875273601078) (lf 4094124077) (lf 4094124077)) (node (lf 12765696389844703002650) (lf 1130534359494672422) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3260747) (lf 8560262117887677497380) (lf 3260747) (lf 3260747))) (node (node (lf 15101075613) (lf 6862999529118679597084) (lf 15101075613) (lf 15101075613)) (node (lf 98531217821735768226848774) (lf 9150639008433912496192) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407277777123) (lf 7231754255613330292744) (lf 131407277777123) (lf 131407277777123)) (node (lf 3539325) (lf 7969903274725300846660) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1138821) (lf 10201653272) (lf 8781695136252470034526) (lf 1138821)) (node (lf 15235113123) (lf 9150539909450900865052) (lf 15235113123) (lf 15235113123)) (node (lf 44535120437257) (lf 1117010363385823304) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129454243913) (lf 7969669054559328321544) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 95118293082253) (lf 12483387450) (lf 95118293082253) (lf 95118293082253)) (node (lf 90673421238059478307651620) (lf 116559775957036) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 62128917192777) (lf 1053965465221333082) (lf 62128917192777) (lf 62128917192777)) (node (lf 1007699) (lf 8560226073697495678984) (lf 1007699) (lf 1007699))) (node (node (lf 117108525703317) (lf 1080990363466727526) (lf 117108525703317) (lf 117108525703317)) (node (lf 855784546461073558) (lf 117659824472116) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9076798002144061571222) (lf 1130488178931875862) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3195149) (lf 8191120063133374562326) (lf 3195149) (lf 3195149))) (node (node (lf 837756402579759242) (lf 1053925882802536472) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 864796144299327662) (lf 8633995063081749282874) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 14967029918) (lf 138003205521456) (lf 14967029918) (lf 14967029918)) (node (lf 3440987) (lf 7969885243834116915238) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1409359877) (lf 837764092583575559) (lf 1409359877) (lf 1409359877)) (node (lf 1035923583015338118) (lf 7822230229749414133804) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 58829979639883) (lf 16107044936) (lf 58829979639883) (lf 58829979639883)) (node (lf 61030076604459) (lf 8191093033839028895752) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1187975) (lf 123154362794056) (lf 1187975) (lf 1187975)) (node (lf 4228243495) (lf 136350985551916) (lf 4228243495) (lf 4228243495)) (node (lf 6107603027) (lf 9150666053121420951658) (lf 6107603027) (lf 6107603027)) (node (lf 2023543) (lf 8560027917512914272268) (lf 2023543) (lf 2023543))) (node (node (lf 47832447000599) (lf 702645109585575960) (lf 47832447000599) (lf 47832447000599)) (node (lf 4362510361) (lf 7084387493895012302902) (lf 4362510361) (lf 4362510361)) (node (lf 66526963769429) (lf 1130496975293464602) (lf 66526963769429) (lf 66526963769429)) (node (lf 3490077) (lf 8560262110191096102934) (lf 3490077) (lf 3490077))) (node (node (lf 14832345229) (lf 8855401009271242670104) (lf 14832345229) (lf 14832345229)) (node (lf 13624713411) (lf 128655343566906) (lf 13624713411) (lf 13624713411)) (node (lf 7181492323) (lf 1130531062973005892) (lf 7181492323) (lf 7181492323)) (node (lf 3391851) (lf 8191327239711350259754) (lf 3391851) (lf 3391851)))) (node (node (node (lf 188423) (lf 864790093830291508) (lf 188423) (lf 188423)) (node (lf 7046832165) (lf 7896044227642150830124) (lf 7046832165) (lf 7046832165)) (node (lf 59928551661581) (lf 8855491109851092566092) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129856929895) (lf 7305676339897124077576) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 9731940489) (lf 13691314252) (lf 9731940489) (lf 9731940489)) (node (lf 3691421747) (lf 864790089333997620) (lf 3691421747) (lf 3691421747)) (node (lf 119311307530437) (lf 1130507969201946632) (lf 119311307530437) (lf 119311307530437)) (node (lf 136905775456473) (lf 8781623033578455236620) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1253401) (lf 810731500642664472) (lf 1253401) (lf 1253401)) (node (lf 94905178124558541550665754) (lf 8633995060882726027318) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709622493337) (lf 1130534359360454692) (lf 123709622493337) (lf 123709622493337)) (node (lf 3211583) (lf 7969759141945038684196) (lf 3211583) (lf 3211583))) (node (node (lf 14966579351) (lf 136349643374616) (lf 14966579351) (lf 14966579351)) (node (lf 117111747289283) (lf 8265096213702441074752) (lf 117111747289283) (lf 117111747289283)) (node (lf 127558517031076) (lf 1130525566756962392) (lf 127558517031076) (lf 127558517031076)) (node (lf 3424633) (lf 1044953867785797680) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1138699) (lf 963870384875814966) (lf 1138699) (lf 1138699)) (node (lf 129204361732267) (lf 1053936877918814252) (lf 129204361732267) (lf 129204361732267)) (node (lf 990906280989720716) (lf 126458065109076) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 62129856913457) (lf 7969849198544423469064) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12013756563) (lf 14362402902) (lf 12013756563) (lf 12013756563)) (node (lf 99517816152213) (lf 1116991671688036404) (lf 99517816152213) (lf 99517816152213)) (node (lf 48934106488855) (lf 1130507969470382092) (lf 48934106488855) (lf 48934106488855)) (node (lf 2048220) (lf 7969885233938512265236) (lf 2048220) (lf 2048220))) (node (node (lf 14563877013) (lf 8633913979596758794264) (lf 14563877013) (lf 14563877013)) (node (lf 4362575901) (lf 131953610063926) (lf 4362575901) (lf 4362575901)) (node (lf 15101304989) (lf 1130512369530224682) (lf 15101304989) (lf 15101304989)) (node (lf 3457357) (lf 7674611237864660615206) (lf 3457357) (lf 3457357))) (node (node (lf 864778000343957648) (lf 9150395794262824747036) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 126457193447558) (lf 136352327729216) (lf 126457193447558) (lf 126457193447558)) (node (lf 131407277777063) (lf 8781280757807751200776) (lf 131407277777063) (lf 131407277777063)) (node (lf 810731504870522904) (lf 8560289157077627813956) (lf 810731504870522904) (lf 810731504870522904))))) (node (node (node (node (lf 1138823) (lf 837755301926486044) (lf 1138823) (lf 1138823)) (node (lf 11611185315) (lf 1080949679992815644) (lf 11611185315) (lf 11611185315)) (node (lf 57730333810761) (lf 136347495645256) (lf 57730333810761) (lf 57730333810761)) (node (lf 7047274569) (lf 7010456377123196321800) (lf 7047274569) (lf 7047274569))) (node (node (lf 112711552835717) (lf 105562445135936) (lf 112711552835717) (lf 112711552835717)) (node (lf 95119165653132) (lf 1053936877918961708) (lf 95119165653132) (lf 95119165653132)) (node (lf 101553901350691461298487312) (lf 1117021358502264922) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2023635) (lf 8781623031379431981064) (lf 2023635) (lf 2023635))) (node (node (lf 99516339626117) (lf 15436177510) (lf 99516339626117) (lf 99516339626117)) (node (lf 1107989974220062870) (lf 12080332852) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1777753) (lf 137998776008726) (lf 1777753) (lf 1777753)) (node (lf 3244303) (lf 8191210135125922136086) (lf 3244303) (lf 3244303))) (node (node (lf 15944730714125) (lf 7896125281440327368728) (lf 15944730714125) (lf 15944730714125)) (node (lf 860289795624386718) (lf 8265096210403906191418) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 193520556818512) (lf 138004682096688) (lf 193520556818512) (lf 193520556818512)) (node (lf 3277151) (lf 7969930279830390702118) (lf 3277151) (lf 3277151)))) (node (node (node (lf 4630618117) (lf 94567328710700) (lf 4630618117) (lf 4630618117)) (node (lf 3288653861) (lf 8633886968994110799916) (lf 3288653861) (lf 3288653861)) (node (lf 99740291233317385788735498) (lf 116561923440716) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 129207851638955) (lf 747672308155727880) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1433739) (lf 131950455947336) (lf 1433739) (lf 1433739)) (node (lf 12819226795) (lf 7896026217641687826484) (lf 12819226795) (lf 12819226795)) (node (lf 14295916691) (lf 137997837049864) (lf 14295916691) (lf 14295916691)) (node (lf 7986798679) (lf 7674593209172499939340) (lf 7986798679) (lf 7986798679))) (node (node (lf 84023517546408279781031942) (lf 6641602569237720039448) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 8120606745) (lf 864791188845625398) (lf 8120606745) (lf 8120606745)) (node (lf 66526426865689) (lf 1130512368456482842) (lf 66526426865689) (lf 66526426865689)) (node (lf 3309863) (lf 7453232287984164061210) (lf 3309863) (lf 3309863))) (node (node (lf 4228112411) (lf 1116976278525394968) (lf 4228112411) (lf 4228112411)) (node (lf 14161600707) (lf 954868679756546112) (lf 14161600707) (lf 14161600707)) (node (lf 1859747) (lf 1130525565549002822) (lf 1859747) (lf 1859747)) (node (lf 3375473) (lf 936853181466918960) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1237127) (lf 1008905281637974068) (lf 1237127) (lf 1237127)) (node (lf 860209) (lf 8633913990591875072044) (lf 860209) (lf 860209)) (node (lf 114912724082885) (lf 131955086458956) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507192090855) (lf 855758700152225800) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 14026940553) (lf 1008922873824018516) (lf 14026940553) (lf 14026940553)) (node (lf 12550840499) (lf 864790090541957172) (lf 12550840499) (lf 12550840499)) (node (lf 117112149942421) (lf 1130517864806744072) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905708339416) (lf 7674521155976508391444) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 48929945346057) (lf 8486313005409049673752) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015911211163) (lf 116560447045686) (lf 105015911211163) (lf 105015911211163)) (node (lf 1008925627905638552) (lf 1130511269750145062) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3178821) (lf 999889283538354212) (lf 3178821) (lf 3178821))) (node (node (lf 15100797085) (lf 774704902646890524) (lf 15100797085) (lf 15100797085)) (node (lf 117111747289221) (lf 9150548936441364922432) (lf 117111747289221) (lf 117111747289221)) (node (lf 61029942616135) (lf 1130531064717836382) (lf 61029942616135) (lf 61029942616135)) (node (lf 3187075) (lf 1071984262045827120) (lf 3187075) (lf 3187075)))) (node (node (node (lf 614411) (lf 1116992772206690358) (lf 614411) (lf 614411)) (node (lf 102816082649251) (lf 7822338316140471222316) (lf 102816082649251) (lf 102816082649251)) (node (lf 7449747535) (lf 136353669906516) (lf 7449747535) (lf 7449747535)) (node (lf 13577312605488510992432) (lf 7969876220142187741192) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 29139004497941) (lf 131950724382810) (lf 29139004497941) (lf 29139004497941)) (node (lf 12148048020) (lf 8633995059783214399540) (lf 12148048020) (lf 12148048020)) (node (lf 103367511432038939215151126) (lf 1130522263121756172) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3252619) (lf 8560262109091584475156) (lf 3252619) (lf 3252619))) (node (node (lf 1269787) (lf 7896071238244798824472) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 9150449853951027707962) (lf 1564735) (lf 1564735)) (node (lf 1008927826794610844) (lf 1130525563669954602) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3391829) (lf 936839987327270950) (lf 3391829) (lf 3391829))) (node (node (lf 1008911880251703440) (lf 8264979100320919928860) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 44535120453701) (lf 1053954470104891464) (lf 44535120453701) (lf 44535120453701)) (node (lf 127008828350631) (lf 666607514862911496) (lf 127008828350631) (lf 127008828350631)) (node (lf 83571943997464) (lf 8191327255104513048646) (lf 83571943997464) (lf 83571943997464))))) (node (node (node (node (lf 1204363) (lf 954848891969896476) (lf 1204363) (lf 1204363)) (node (lf 11611185285) (lf 9150638988642703196188) (lf 11611185285) (lf 11611185285)) (node (lf 99135754527527676485877828) (lf 15033172040) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 8121032777) (lf 6125057697579801018376) (lf 8121032777) (lf 8121032777))) (node (node (lf 7527046280383705464964) (lf 1116998270033264704) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11611177100) (lf 9150593961442522431532) (lf 11611177100) (lf 11611177100)) (node (lf 132506252353681) (lf 126458870415456) (lf 132506252353681) (lf 132506252353681)) (node (lf 2056371) (lf 5682272791614206427148) (lf 2056371) (lf 2056371))) (node (node (lf 6641530511650192507012) (lf 15704580202) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3691421721) (lf 8855473082258443518004) (lf 3691421721) (lf 3691421721)) (node (lf 48934106603545) (lf 936831193717538838) (lf 48934106603545) (lf 48934106603545)) (node (lf 3227925) (lf 7674728322658879438870) (lf 3227925) (lf 3227925))) (node (node (lf 10537361557) (lf 112160387203096) (lf 10537361557) (lf 10537361557)) (node (lf 1581246) (lf 1053944574500356154) (lf 1581246) (lf 1581246)) (node (lf 123710025179345) (lf 1130522266477199422) (lf 123710025179345) (lf 123710025179345)) (node (lf 3440993) (lf 8560262118987189125158) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13221568645) (lf 94567328858156) (lf 13221568645) (lf 13221568645)) (node (lf 401447) (lf 7527091331768779194412) (lf 401447) (lf 401447)) (node (lf 128656552321162) (lf 1080976068271882316) (lf 128656552321162) (lf 128656552321162)) (node (lf 1126029114627145898) (lf 7453232278088559411208) (lf 1126029114627145898) (lf 1126029114627145898))) (node (node (lf 783713206245867654) (lf 1105992) (lf 783713206245867654) (lf 783713206245867654)) (node (lf 16040583343) (lf 100067638165556) (lf 16040583343) (lf 16040583343)) (node (lf 1744981) (lf 1130480481410842632) (lf 1744981) (lf 1744981)) (node (lf 16712130775) (lf 7969759128750899150860) (lf 16712130775) (lf 16712130775))) (node (node (lf 118209782161559) (lf 7527046284777389129752) (lf 118209782161559) (lf 118209782161559)) (node (lf 991257) (lf 918834384642572342) (lf 991257) (lf 991257)) (node (lf 66526426767385) (lf 1130525562596212762) (lf 66526426767385) (lf 66526426767385)) (node (lf 3457325) (lf 6272640672762163413028) (lf 3457325) (lf 3457325))) (node (node (lf 6375858207) (lf 9150593950447406153752) (lf 6375858207) (lf 6375858207)) (node (lf 8338874188302428700867) (lf 1116998268757803072) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15772442819) (lf 1130522267282505802) (lf 15772442819) (lf 15772442819)) (node (lf 3482023) (lf 936856480001851440) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4899086345) (lf 1116991672695062580) (lf 4899086345) (lf 4899086345)) (node (lf 58827831877675) (lf 8265006130714777223212) (lf 58827831877675) (lf 58827831877675)) (node (lf 112713566560397) (lf 9150548947436481200212) (lf 112713566560397) (lf 112713566560397)) (node (lf 131957436268774) (lf 936823494652854280) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 1812127763) (lf 14228217940) (lf 1812127763) (lf 1812127763)) (node (lf 12282388643) (lf 9150449850652492824628) (lf 12282388643) (lf 12282388643)) (node (lf 121510330671253) (lf 1130534357481406472) (lf 121510330671253) (lf 121510330671253)) (node (lf 1007707) (lf 7305658332095684329492) (lf 1007707) (lf 1007707))) (node (node (lf 5972893717) (lf 98966247473176) (lf 5972893717) (lf 5972893717)) (node (lf 1126002723126591642) (lf 1008906378532306998) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1117015867454554264) (lf 1130517866820010022) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3408201) (lf 7969885242734605287460) (lf 3408201) (lf 3408201))) (node (node (lf 12953297049) (lf 8633850931400998748188) (lf 12953297049) (lf 12953297049)) (node (lf 1630279) (lf 9150593972437638709312) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118798918) (lf 6124949611188743929864) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3416479) (lf 8560262132181328658494) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1663115) (lf 864793392365174842) (lf 1663115) (lf 1663115)) (node (lf 8633913991695816810634) (lf 8633995055385167888428) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 6375989319) (lf 9150593984532266614870) (lf 6375989319) (lf 6375989319)) (node (lf 132507124957392) (lf 7969885227341442498568) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 83417800140907063963435012) (lf 1035951068658057312) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3691307031) (lf 7896161325630509187124) (lf 3691307031) (lf 3691307031)) (node (lf 122610110881991) (lf 1130488178797658132) (lf 122610110881991) (lf 122610110881991)) (node (lf 3449251) (lf 747680004737122326) (lf 3449251) (lf 3449251))) (node (node (lf 85232590831888008332066826) (lf 9150449835259330035736) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11732412989545260630046) (lf 102260621770810) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 52232909938719) (lf 138001863180336) (lf 52232909938719) (lf 52232909938719)) (node (lf 3539285) (lf 1071947978161651750) (lf 3539285) (lf 3539285))) (node (node (lf 11208532131) (lf 9150449837458353291292) (lf 11208532131) (lf 11208532131)) (node (lf 48933703852103) (lf 1008922871206674504) (lf 48933703852103) (lf 48933703852103)) (node (lf 135805189808295) (lf 7969660047360073564168) (lf 135805189808295) (lf 135805189808295)) (node (lf 963853892201398296) (lf 8560289160376162697290) (lf 963853892201398296) (lf 963853892201398296)))))))
set_option maxRecDepth 524288 in
private def p29392 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b8c83f845f08b636ec6d88dcd00a611cc1d183f7030637642c5858f0b2213ac824418388e6014c0dc80ab0e261c5c37886f70ee21d6c249857b07c5000e6cb828919f606ac68680dd054601d437180031b8a41fc22f845b1b7636c46e6805308e60fdc0c18dd9037205fc05587270df31f6438a41838b1607844c440039b2e0a2467d81ab1a1a037422282a300f201d437190d91b9a1a0c238800314d637644b687670df21ca40c1825f136a32540ef82c717b525b603a86e5086a10cc12f83a712da36ec0f0907a800705fc39387290dea1be438a87670156000c21950d9888a40e42318dd91b6224fc0dc90d8a1bb01ac8648d7b1b2e0a1c14480c91a9e33ec66f80432095436e0e286e505f20bfc1cb82bb1acd43661d2817f08661ca43d98766a1af337c86ac03900d1434e372818f80f6063a3e5c69f0d26015c02c83150f9543460e590cca19f03840a250c98dca1b8c212c07d084942a60b48066a0bb116c21f5043a0723732548c07f08852a1e15d83148f5f1f7c3d74a4f8dca293a212c2b704fd01ae03587cb084929ae37281bd0372349c6a18a4f81d2064a4a6c041013524fe371847f08f621266dd907f1b891f2e37280b901760e5a37fcd67047e365a212c06b0f961bfc2128cde8dff1bfc03447cb8dca1ef605887bb81660e5a212c251048a353c6b3839180b20aec0ff822c80d70e442128cdf00aa01aa212c4250d261b4c2128623048a09446b38d4f0ec7016415d81ff045d1c0633b85498e021ef2212c93f155e0e4442484250d621acc5518a950c42152466f806b8dfe05cc0354549955a29d434e869300c225342a4813f1542123c6e690430a2a17d4382c2451acd1bfe34d803d007e1742212c3910a2e183453a86e31552212436687cb0fa61c1438087a70ec61bfc5568621154616bc2f087bb084a1214341442599be1a6c6e6842501ae0f04034803d0ba11eee1208d968dff18341c885170d9a1f3c37f87bb0f961c1453a86e31552212432086770cea12242478a851542293c5518a6b19be100c1208dbb0bea359a535c4850dc629ac83f8dbb07ee36c41ec905c94d71bb4233846b07b22512527c4850f5a1e9c53a86e31552212437686db0b5e177c31883e108060fdc2138a9519be36c42358549007e033c033493f927e29d430f8dda927f1a6c2e685cb0096376c49f903b04b6337a49fcddb1b9a19fc55586731b2d0e461c8893e949700540148222927f24fc55749db807e40ea4a2c0cf00d124fe86481cd127e375437686e50d3a0cfc4a28139219a350c4ed8a6914d6292c28e817914ce42a44eb49db8dda1b9434e85270a662a445278a8702f2138c08789da928b250c293893c927f3754371813f0282433c6dd893f1b8a01fc22183af1b620fe419f893c927f37544a286e3067e251c49e842d0a660fe449f894107aa36c2867d0cd1a863754371907f0a1237146ec8563128b29ac29f8944a19b1b94865c07b032543268648dd50d3a1a4c18482bb1a4e1b2c6ed90cb0a2236ec2778a94a19701642fa83ef005208ba864c69f0d260c521c8c6930da90e3e1c880bd071d431e37182bf0cd1186629c848f0c324252862c57109c1430e2a186d4a183082410586a68e071c0c3ea50bf827e0c5285ec6b10c261b320cdc179033542ee08690aaa1731adc1f084f4a1570b5417945978dd6165c85587dca16f1b0436a4205840a00aa85ac5950d5612b43cf8779098942ce35f854b0da942c608690af85ae0bca856c5930eee42ae3ef879ca153043c27150a785ae429608a82f28ef31f443bc50a38c4a428635e86d2a13f1dd43c5c7e90f1542763ba87818fd21e0227bc6bb0a4a04bc27b509b856e09ea84cc2b504f9425e2b883d508cd4256366859321271f3c3e8879ea1231aac28d84ad0985423e008802707b9080e101820106bd42361ad835f211701f410082b704f942162b59084a113015403550878ada42160f981f1210707141cf5081876a10f283fc07f076a110a83ed07d1d16100473f507da0f23a3c2028e7c86bf1b941af507b839e14242c45079882e0ffc741507780aa03540b680668ebb1d743d98724a0eb0b5c1785073838e162a102c203040a1a9a838c05b07dd41be02d83eca0db01fc3718442a0d71afc2c3505b80aa036482d506981aa070c0b481eea0cf039c25e50658ada11aa831c6bd0dad125e2388496a0c3009c1d883b3024e0bbc353505f81aa070c0b481f0a0bb035402a905b82e6019a82cd039207d415e0b7855ea0ab058c829c0e1024107e62b6846e83e707e405881f2a0a3168c254504f817a07d2826c6e30dca2eba825c05500d141261f18493208f1d64289c7d70ee110f603f843c8a1b144c34b850ca08b16a4377504389524106058858aa07f33542b18cdaa06b01fc1d79034a07b016c1d683eea077015406b8068a073071c2d1858aa06f015406b8066a06b115c21e5033897212ec35282f12063088410c802aa05f15d4377502d8dbe10b4321902b8aca1bac3c590298fd21f6a813c2b904fd4096103827a851f0a3c811c6eb0e7e1efc3f150218ada1bba80fc6a50d2e07240e58312a03b1b7c216856881e303c40c6501b896a12dc01550198c920b1c33d50178dbe15ec2588564a02b40545a0853916b1405629185271685404e5eb8bdf0a422efa366c6a90d994046244848f188d) (q (ReplayFast.packedGroup 6 0x1a4c01281ff21a20c620aec15d02ae33f28a2c07b0dca00440e08192a1d31b8c372914499ff188c369485b9a6243a48a3885b0e4233fa8a3cd3110b633fc0b690e897cf1a7c349831090b7216c8a3832d066a2f9c0b9914297cf03d437686930dc61a7427186d518e22f9c07e81df143d451e07a869f05e61b8c5935145840e0ad4141485b81ea450442d82eb1a5244748a1ccc512b30954698485b8dc6216c4ac815b198a035403651418d3e0bca37dc7990df544fe37587cd0fbe1f7289ec51502d6142a87cc0b1017243e2381c7030ef944d689e9134a24f449c698478d8fbe1e3289ec6e3227a0ca4659513d8dc6248464c869f0d261b94193831d0daa272c593854b0aa60bcc64385871942040c086857b032234fa3e7c7d10f9d44ee38d80aaa27334cc5278d188eef1f7c3bb5137821a0bca826c399226e41325d5c671175544de371913506f22fa289ac6e316d944ce0e68314a263366c23e8da4a25f01ec37186e5050209fc01280bd219944b617981c101c6064a527c1c9149d435e03d86e501c606940c8494d81a225323edc7db0dd5351637182bf0cfa1992688cd2f0c5e34e23e5cd110dea1f2c11f824b04aa351486b8cc8a25703548544d118d3e1a4c37282bf038a0e5c6888315047e092c12a8d45199200f4894c1692111449e11f8d2aa07f40fc6624d118dca0afc0e283970dc60c2433486930d3a17f42f791250a2a34448918a9509e6095c6dc51258dc640e43438664a247095c6eb512182d200f4033511f849a351239cc7d70e71447601e9088928b00e44a2511b8dc635c483f8d6ea23307f42ee8226a22f054409851158192031465f5113846e090466347098f921c22888c6e319aa41fc669510f8dc611f42408d5b20fe3562886c04f015643cc09b510b89d613cc2c78d62a2130334055474b8fd21d2a679c0c9018a438482e8cbe88b71b8c03f907f087e33cc22d8db4a20f1b9434f8693038a0c541cb51059ab617746d950298fb21c3a3e1c6910dd640a43e151039b6a41dc6e4510199e641dc67c47e18fc21baa87fc7d90e752e9e0bd8ba6a1fb1c4c3eb870ca1f701e401c809aa1ef1b945d4403b8dda00e401d81b2a1df11f42408db28def1bdc38b80aaa1d7162c28550e780a2014c6ac505d80f21b8c82e50db874e13cc1f450778a12163a824c6e308fa1204673cd8320fe3602527c07b149d1d0601d90768dfb41fc6db46f5a1de29ac86482bb00b2000c37286f51ad233ac1538071018a07141c9839705f20c2468a874119ce1bf482490da8dfb013c12a80ab19961c5c06a86f70dfa1c8c0984ce788ee120c6b990391aed1d0606d80df21a234ba37ec14f02a6019401d8d028deb1bd400190ef14d60aec02c86e5038a0e4c1cb83090e82338c37e828719ce435c12a8cbea1af03540344ce1807a40ea37ec04f07320ab403a8ce10dfa33d406c8255197e092c6738ce5807a412a37ec0cd08ee1bf2165c2cb015533860da81bd19ca33e4869819f2072077c670868319ea054c33889488e831d04688c05921ce092c06a8d1100d300f4034474185120e6403a8059009e435c0da825521d6036406a874108ee335a875c2890dca1b8c05f800f00fe20fc418884302f218bc4098cd503be019286bc0592092095486b8cc51a52035401e90eaa0931a7c86690d3033e004401281df03c60bcc0328223136a412237ac00321de29ac15d80590dca33b40e28393072e0be418486f51a2e013c156807520723624063847721ee34c486e80df01561c5c37b8723026e04c427581590b0e16846c750f78d3e43da37acd17055a01d434f8d9309061bd469890f7a19a434c0cf8011004a077c0f182f300ca088c66682511a8d1bd60de804f01be43dc39186f50dee065c38b8d05015603040618ccd02da43e601d8064a1ef06f40278131029e054c0aa8d05199a1c8601d90888deb1c8439186f50dee1c9c38b817f0156158c0608d8300fe02fa877c1c521dd43d63e48722a1e71c8c3e48716a1e3095412b8cdca1df0aec068807900b202fa876c06919991d0615390e119ae1bf6055867105971c6c16586fd0e8143ae698825500d23312874c2551989439e12a8cc2a1cb06d40dc8d24a1c701cc03a8d2ea1c303340648cd6a1bf0bcc11150dd9a6206d468b50db9a5e06d468a494d80f206ac4a650d7849634c2394c7b30e51412612a8cc6936b092c1288ccc800741245ed80591a9e000c4da825121ad2f6e5ed90499b2e412412a8cdea1b306d4098507b8342434a824c003008601544da80689b630154032400394d6000a5edcd670472353a535c6e50dc60a6c14f807d056e01aa4dac0030dca1b8c05680b301a20a6c4b6c29f00d708041414003a19235ec0358d97051233ec06890c91af6365c035828919f601e41438d4f00861f2c04d81ab1a1a06846a1896d032a000a4b6c043029e056c0338cde800701ac8648d7b1b2e0a2467d8079050e353c021809b0356343404f82a3038a01d406e90dd0006349c02781b521b604c439087230dea1bdc393871702fe02ac3b3893f1b8a1bc66ec84712085000e86e806b219235ec6cb828919f601e41438d4f0086026c04f84450546071403a80030ece37142b18dd9207237344b684eb0a02375437885091b751bc623883a707fe014c1f187590de21dc4162849492db07142c74767888a) (ReplayFast.packedGroup 6 0x1bd46ad4d4b8ac6352a6d7c1830ac646f48ef8d711b5e478e6cd82bb235136be2b18daea3bf02dc87491a8a37b158c0c18d4b1ae246a46d786f51b3536be6de8dc50dca0d243418d830ce22eca6a5c6e30dca352a6a6c2fb1ab5060e09586e30306353403f907f087e110c6db844507420ebc6d683fd237a37246d791d180fe1b8c221801d236f46dc33251bd9b5e11cc06586e30cca19a433585d5092a411c8e04d4d830636bc6a681830dc6199433e8d9304b2375a6a6c1831a9a36be15e91ba9a9b060c6e4812b0dca35346bb8daf036e43948de8da09b5f1b8c33485d5030637046d791d11b7311c402683a71b7147466db91670bda358c1248dd6a38301346dcc40307c9353637181830dca01f46a64daf9b8211c40658073009a1d6c3e4871701560a8c6c94d4da1d235320c1d1d123820af415080b70ac606e40c180730dc6476483f843f20ba115c22183a123c2477c33e91cb1b5e369c20a8db89b5f10241fe8daea3bf1b8c32f85d5239e1bde026847f0dee477a8f0c0c9018633b28efc04d0eb60f941fe8d57048235fa8eecd6923b709046a851d9857a46a28ebc43f088611141d091aaa3a3470415e82a1016e158c37191a920fe10fc2218445074247428eac771092947468e891d39abe09046c451d1a356473e6ac91cd848236028e3c6e3238d472e3728b88a39309046ad51c18ac604ac37191c10cca45848e3c07f088600748db51618dc6199433e9160a3671b8c372807d0506006c8d951c580fe007422151b78dc601fc8db843ea3671b8c372807d04fe0a0c05f82012365469623a80cb009a100c24c857b07cd45ee1f1806322eb13ac0a781469a9701f487491a48307060c12a8d92830705e40bd8073009a352c0c1848522f60a8415f82b919de35ac8ba8d7d018600b414490fd010d45ee0c1812b0dc619948bd807f087e110c24e91c3803a02fa8bdc1830dc6199433e856322c345ec6c141839a9601cc37686e322c201fc21f8443088a0e841d7846f0102470415082bf19de060c8c851c18dc6199433486210d0d46fe14387caa2c3158c12a8d829a97158c37186e50692352c00d8017003a02ec1419160a37b0e5c18491bb848a358a6a6c2831a9a358a8dcc69b0d261b8c37282bf1a8a0e5c33483090c0d46de24e80bea36b034405f51a9848a356a6a5c5630dc61b941a491a9231e01f487482b9050608048d88d4aa367034c14f51b18dca01f437182b9235f0a0c01484429a97352c6ad51a98692158c0bc817b00e604ac02686e307be11fc8d4848501b246b46b8919b00fe10fc061802d017e111404482a121f946a62b1812b0dda1b8c8d3807f087e110c222802907420ebc23791a901a246ac05f82b91ae546b634d86930dc601f487482b90cca19a433e8606a35701cc0c1c0cb0806060a8d4c6e30dca0a8415282831ad1469e37186e51ae201f487482b9234b0a0c6ad82011a9708ec6a551a3a2ce36028d0c3491745467e6ec84f31a4d46762b18d92a2fb33ec82e8dcc99df36846ce8cef0ac645f28cdcd7719d635cc2b1905d1ae110de2188436a3331c74055518386921b8c3729182a32f34942b18d1ca32b446c23e8d7aa31b45948c65193a2be451a424c6e3109146463718d991b4241fc2b18d9aa31f446c2b18d76a31b35ac1568da4a317111421f5189888a124a8c3c151026513c627887c2a30b4344688cd111a8510de3178436a2cb0aac8b2493f8e2e1f243ad83a1005201341fe893f07c945862218d708257095409581c51af904ae095914b04aa35a40e08d31069202f437186e522c2360483f8d8322ce365c8c1c62f175d459e371916688630aac1a48007001206142188268a2c3070412a8d310256452c6b4834907be1a4c372869d0386071c68b851522c2364a8c0c2591b7143be8778dbb08f237128bfc713015545f682e8d9aa2f709646e14da384b2368a8bcd169054a35aa095c1c3025545de6ca85ed1b0145d6371847b08fe366c83f8d98a2e745cc15882b31aa945ce6b382af1b491bf637e8dc09a9b080411d8d4c80d708ec035516f9a560904698412b82560914689515da2ba02aa095c2450256070405e80b50d3e1a4c37186e50d3a34ac88381c7063235546b1916f22e2158c6ad907f0886356428a802909e60a0c6a88349173945c63728b6506f22e8a8b7c1c71ac602f409591071aaa1a7c3498319038234ac37186e50d3a45bc6a88349166a2de45d181d90ac625cc6ad812f20fe14545ce516f838e358c05e812b220e355434f86930632070469580b50dc61b9414180290886356c2b182fd16c945b61a4837aa2d713ac2c88586a2d30aac1518d7ca2cf17f433450d7805a00bc67490d71a0145961598d7aa2c70bf46cd516189e62e728afc2fd1ad524fe2ea822e8907120c49f515d8e321ecc3a8515b9afa0c0468b5159a09a2dd237cc00b01561be437951578e36099439ec7990e7901ae37186e51a8e35a403e806aa2a7454c6a151558eb60f8a8a9c3491af543f687e80aaa2a3010c14a82010445453e38a80aaa29b35a41a48d7ca29701f48745149808e07fc1114709809a030c04380630e121c428a3c0df02614516258857b0acd44b603a8264a1a344d442d90d1149e1a7c34981c120f629ac18950d1a1a2094412a8d46a1a3216c03d91350d3e1b948a290d1225a088a868ca4f0d3e))) (q (q (ReplayFast.packedGroup 6 0xeac03f907f06861bdc87491b1239e120438246f7884e446c23990391ae50d0e095858f09d601fc3718443075e0e8483f8377009a0d0c87491b122e602ac38b87c90eb61c148e7804d07c60fa41fe85dd1aad0d0e095858b0b2201fc3718443075e0e8421f8445084e013488d8d6d06860ff43ac875b0fae1f243b88717092602ac6b982a123a245921d5c031068a0eac37b848108fa465403e90e9221e09046c146f787560acc0db803100e604ac02680ab0e2e1f243ad87230dee452c6b887511ade41dc68a858f01be13ac27f813302ae35d23a8d14b074e0d0e095804d0b1e162c27583e3080e100c1a146f7875600c437b8031036e0acc039804d01561c5c3e487230ea21d9e095804d1ab241dc689858f01be13ac27f813302ae35823a8c2b3009a02ac38b87c90e460ddc095858f09d6473483b84ff048204d6026915b1b1e345c0ab81348def0acc0db91a900e6013405587170f921d6c09583a70dee163c2c584eb07c6101c20187339ac2167c6af46f7874e013405587170f921d6c09585dd07d21956275858e875700c41a28d7b00fa43a43824345836e01cc02683ab22960af48b38d6f0ca20d143ad87c90e2e02ac1528d68875704ac15783ab0ca20d1c8ee46518ac236cc6b78471235a36d22b0c3df08f211cc6b891ad1b790abe15282af1aa50eae09581b700e6013405587170f921d6c1a291cf06fb163c27581b700e641dc1a38d51030634521a3c6e30572199433485ed23661a1a1a2c12b0b1e13ac2c5804d0dc6469c1d383e907c6175420384030cd20ae41a1cd730b3e35d20c1c0df06024432018c18300620d0c1be834506920d1a1bfc6e5090a19c43418bb2868f0d1c8e5437d80620d0c6bb807f21d246ea1a3c6e320fe36dc1fe84031b5a40d46e44343830600c46e08343068b368412286f51ac50d0e0c180311bb20d0c8a591831aed0d0e8dd803183062234018834506860d1c06180cb0dea33ba1a3c031030622341a2834301120ab403f8483037201cc02686e301561c4c38b871b0fae1f243cc870d0ee21d6c3da86f51afa46441be834719dd0df6338865100fe0134371840306fe193c1be437f880601fc02686e307550df624c84950af611141f183a108810d2e3278c2a868706e40398349068601fc3718443075e0e8401482ab04ba41fc241804d0dca02ac1a587130e2e1c6438d87d70f921ecc3cc87710eb61d443da856106fe0df432a905d0536297439986530dee0b1c6c0473385f201642ea82308def013432983e5058e0ff46bf4655873a36222b0c6e30dca2ebc83f807f0906013424286831766193c3388d8108060eae8e083e7074215ec8c484408697120c155804d01561c643d98751237a365a1a3c28923160d1a1a2c88d0686060c4468031068a0d2c044807f0dc6110c1d783a1054241fc0dc8073239e1bdc2ee8a1c869709741bb82c0868b22341a1803103061d9c04482ad0d261b8c446907f0d36182c03f8483037201cc095804d01561c5c3e48733239e0d1449f8443003a47921a2c48300e606e404482ad009a02ac38d87990f6a1c5c3e4875b0e261f5c3b885610db61b9450e85dd234a2ea432a82410c820d2c1a28cbb0755287612a8d52927f0ab4095804d0dca357c6ce81fd0bba0e5c17c82268ecf060c4468031037201cc1a487670dca1b8c5d7869320fe1a6c3058ba90c9e2ecc09591c70d051d9e3b380c3019645f23b3cd670556120c02680ab0e321ecc3a88dae879b470c2214031830600c41e6914b0dea35aa1e6c03123ba0f3415b87579aaa13c61208d7c879b477444686e300fe1b948d7408980063692018c88d00fe060c24181b900e601343718031054210fc221844507420ebc044914b231e35b46b4803307fa0324055871301831f5c3ab83cc8113223403f86e30062110c01482a101761b94044828101820d0e06480cb23c241746c440c1850a060c34986e3111a41fc34d860b00fe110c1d78027087e120c0dc807302560134372869d01561c643d987510e0a030482e8343175e0dfc5d482f90c9e2ecc24d8ba50af62e7428a850b02d605121a1c073009a02ac38987d70e1a1b8c03f843f088a05e40468ce9048233b2060c6ed0dc61b942378683013203040bc8baf1752193c5d940c18dc60d0a044c88d00fe1b8c0188443074210fc22282a10306463c6bd91ab0112030c8cd4031911a01fc0c18483037201cc02686e3018200c402c914b231e459405584f1206a35b449f844289e3452c8b2807f0dc6475c6b940c180fe04ac37186e50182030c065919b0506006c05f403183060ddc8b986e3111a01fc24181b900e6013437280ab0e261f5c3868031235e02221a3c02d01150d0e5128a210c9e2872044c183090601cc0dc837722e60134055871b0f321ed438b87c90eb61c4c3eb870d0d261b8c446907f0d36182c03f85610db61b948c78cb91aa217746548ba90ca605e41a383430c820eac8cd802d231602221d5c04d080647041f383ab09e100c603f807302561b8c3728d7b04fe0a0c1428029040211046a784450ece00c40458cfa911b158c44691e30ac6352c6b8888d0542060c24181b900e601341a48d83019202ac38c87b30ea246f61ce837c9b5f0bec1bf4d4b911a158c8ef488d9b5e060c2b1812b1a9646f46b886e50692223c44691e581b202fa8decd9b048a) (ReplayFast.packedGroup 6 0x1a0c018800900e601343718d7d1b02365c39981b7056601f487480ab1aa61c5c3e48723026a364c3b88884826b04ac2c7850909d613fc09a4885836e01cc02682b301561c6c3cc87b50e321ecc3cb80090b02194c2478c188ee332643278c9a8e3b00c4242871d04aa36043a883a88e3b121400380310e3a1dc43b9c2411aa91dc600486e5234200c438e91db02560d1c8e7471d801204ac37284939b020d1c38e44298b3e124a065c3df0d261a6c3058d530196365a003c6e308510006039804d22d202ac38b87c90eb61c543ec87270e261f5c383825d001204ac372914d110a061406d80070002037c1f1806322ea345a3b3cd9b0c5e32523abc00900e61b940c28ba1000a0b1413247338dca1c768a68ba28b3f19c464d44999b2613cc68b449784d235f2158d17305622f6a249c2411acd11d61228d52887706dc0dc8da084d31b948d0417b80fe10fa0abc6e308ea11c437e40cb8bba324a018c4031832002601880cb00621b8c0ab800905761bd433485ef2249055e0ab83ab0061002601880090862055e0bd800904d2125c04484770dea35f4153815684d305ec018812b0b1e13ac0048269011211dc15891cf20ee10ec24981b50482344a249c47700e6013405587170f921c8c1208766887701cc0bb8d5321ba345c06f82ff2219055e0bd80310256163c275800900e601346cc907709fe34646cf80df036a055c1f3c0ab21e604ca134c48502f609a41d4c6e3057e199433482c18d0e18342f6888d22ed09a6004875682f700c400482c102f609a437a843084d30f7c018812b0b16163c00486930dc61a7415e86650cd217bc343859f0a2246e46d18d7c82f70b04004803100e60134134808909020ea4158875b0f921c5c055817b20721a4c1ef869b0c16357c2ee90f684d30b041ef8009006209a41f382bf086340e46ce43e78d361a4c37186650cd2181c33e845a858300c4095858b0b22163c275800900e6013423984030582452c1f380890dea35ac6be82ad0ce212643b987530e3a02ac0bd837e87cf0af41f342c1880611cc018812b0b1616442c784eb001201cc026849301120ac4160817b015610c421d42c18d260f7c34d860b0581124e201804d07ce0afc3ab43e986120e5a1f3c4730dc61994334866b0baa124a1d4c48107be04ac2c784eb0b1601341f483a1074e41b488283a907cd0fa6240812b0b1e13ac2c5804d07c60fa420385dd0e65124e1f39047093110ee24083df0dc61c4c38b87d70f921dc43ad849307c60f9c22283a108764412446c2411ab1116e1208d5e88631c5c3e4875b0e261f5c3b88403009a0e9c6dc83e30bba13ac6a985870ce210c2160d0f70bba0dfc6a942b1854e0ac46a9400980620024065c0c9019609a681c8d88801300c43718009084e41fc13482c108b61b4432ac6e3090a11dc4248429857a10a222dc6e320fe473a160c269006204ac00486e3090211cc16083ab057a4744214c6550cc90eae81c91d28687101c1fe8daa8583410c0184269806204ac004858b0b22163c275807f0dc6110c1d783a1087e111483f8343055606dc039804d01561c4c38b87d70f921c343b8875b04d2369c0198d810582116c144808a8583103c2494269809a0eac1f1840707fa36ac2cf8da880130d0c1a480310256002413482c11b6641dc21487511b8a11dc81c8dbc8ea30af48b344299a3a0ddc34f86930dca356c18c830116690b060188343001209a4095858b06921b8c372847d08e210a42178b8f0ea2410c15e82c08ea304ac2c5858f06ee15e4095869f0d261b8c37286d120ee13fc18c904d16ea07ac81c896f0e0a055c6e346d1a07236d2160c6e30cca19a424d8db50bda1a1a134c3df08f211cc8778dbd23b24582004c343055606dc01880730256013405587170f921c8c0048269230636cc83b8d1d0b1e037c27584ff0266055c6df426980120d0c1558073036e013405587170f921c8c018812b0b1e13ac16084970ece09a40c18db320ee347224bc6e3057a459c3348d810bde4602160c12b0b1e13ac0268dbb058213fc06f813302ae3752134c0310256162c2c8858f09d60d0c1558073036e013405587170f921c8c38a87d90e761c4c3eb8771069215e434986e30dca1d9c0fe8269085a060c160862d0cbe19ac24b87050b3e19f424d86d1171a2dec5c9861304823652382d1031a4118b6120824922ed0b066dd90771a4d060e0db8073030500261a182ab00e606dc02680ab0e2e1f243ad87150fb20d24018857902561b6c1609183197a163c2c584eb075200241f143a9880e100c6df859f1b79002639d872700e6001c00483a902fa09a413283750c5a40aa218c59109310b0637182c10862371415e866522c2195633485ef0d0d10c61a182ab00e606dc02680ab0e2e1f243ad87150fb21cec3938031025610c432a82bd0b1e162c27583e3080e100c38242c1a3520d0c1558073036e013405587170f921d6c38a87d90e761c9c12e8377006204ac3718431111a1d442c7858b058213ac1f183e90812101c2ea865f23a6167c33e8dd28cab0d0c1558073036e013405587170f921d6c38a87d90e761c9c018812b086219543a8488d8256013432ac4030caa0f8a3a8c12b009a1b8c2c7858b09d60f8c1f484070baa19a4382cdcd0b3e37521d5c04d08060f8c8b58492868706dc01880730dc6)) (q (ReplayFast.packedGroup 6 0x7843418d2108d6338c6918671089205744cd405f8062017c8e4806a80bf00bc8b9803108b6029c02f81bf88f611f4378405fa25e0a1403b86e500f604ac0c980e301b6434c0ca8561149e013405587130e2e1f5c3e4870d0e46017c12090d7010e33a414a911e80bf013468b8d0500be354a053c6e500f604ac0c980e301b6009c00c8a4f0862089a018c02f00024344053914b0852293c2b082b108524594018812b149e0f7c349869d0b0100c621486e500f604ac0c980e301b6293c1ef90ef0002434402681bf00ee02ac38b87c90e460604018862f233e461c6864031809a340c0188d768303060469341bf809a35c468e8d091b8201d40a884f307cd04d66c18d690c5e365a053c3df08b6293c2c1845b02561a4c52783df0d3a1604017917308b601ec52785610dca04ac0c980db01c60f7c877804d026a02ac38b87c90e461424017917308b6293c372807b0256064c06d856107be43bc12080a6826b1a7434983df0a2a1a6c30580771b8a34746e0910509e623a2053cd8322b6345c24c8077221900be000812b08ea00bc02c8007057a1d4469b807b23c900be23a800102561b9422d807b149e434c0c981950032038c16082b9026a029c0dd81bf0012160c68b8cfd1a2a163c27f802f20f640e46918ce30e0a057414484190e1104d623a845b00f6293c09585610dca064c00c80e305820ae406d82af009a04d42c784eb075635446898d011ab601d40a881330e4a1ecc38c82b301550eae095847508b601ec37281930032009c1d5824107de36021d5c4750c590ace23883aa826b11d422d807b02561b940c98019004e0acc6a98d5907de17b409a42b388ea116c03d8a4f0256158437281930032036c01382af0482360c6c0915b1a2e0acc03b910d0c5a13ac1fa42c182561b8c3348665017e0364160447582561b9423a807b032600642498007057a4792249c3df08ea293c2c1856109260ae424b91a88b07000409586930d3a00242c0c58f0856162a2b0c12b20f6478224bc3a708f201dc15786e500f604ac0c980e301b6293c02680ab0e2a1c5c3ec87c90de61c8c8ee84970a13344c680910b230d125e372807b0256064c07180db009a07f4005802f04823412249c3df0d361a4c37186690cca1884303447580021b8c698845b057a19a42f782591a81116e000916e88770be41164437a2d245e46b444358886366a1a3c4431a6e009c0c94227809a349c6bd8d671b7606ec18081fd068e1c943d98735044e17541f744318dca01ec095819301c6036c527800121a2013403b847d0c5e35446818d1502a20c0409887250f661c6405580c320f633aa060c0c10eb110ae2d08510885300048c24347809a349c686805f1acd0ac60dd8d271a3a06063178d1480bf0c0488b403189e6461a004c1bb037e34945278d3e80030004004805f1831000600081810062000c37a82b10482443a018c181000204ac02e82bf006235148e8903921e20ace6c1847b1b2500c60188d89000e116a0c0c0090dca06048d080010566120c01886e3226202246d0907f09021b42159c181000204ac1a382b300b21d4415e91d10852366423c8d9a88531b8c332812b23a20024372834922c22e7c443842b017e12745c542b385661dcc00483a997ce0e7c1a2434783020004018800902561a7c34986e30dca367400383491abe0d1c6da907f1b7a11ec382910306020c6459843478002001c018847f07563722159c001006204ac6c482b3057a468c8e884791b050ace0188d8900020acc035847b2072364a1a2d17117b90ace000803108fe0eac6c941818002060424182b3068a120423e90390dc61bf21a2d0391bb10ace000848300621b8c6e68dc9090211f4368907f1b790ac68248d968303000409581811ad60ac488d842708f60d146bb42b188fe158437b8d76830346c41a38650826b09646b2400184aa0002065c1b7086210ea000c00101961bd423a40cb800200c46c48d4504b63652000c0311b120024039804d1afa06dc0008d97056602ac38a87170e321c6c3ec87c90f661e64393873b0eca1c8c3cb87b5019636040358135229610dc6b4413580b635f46cb82b3036e00240958d53026a364c24b85831ad213ac2c091b30b2202cc254866b0ca617541f940cb80020024065914b0e6500066be81b700623624371818122960af48d18d690cca000433e84091b2906066be81b7001201cc095804d0dca0abc05587150fb21c9c2498d7d036e00c46c4800900e60f7c8d68d69229a00040c28181080e0ff406d80dd01be06546c78d7f1a0a345c0b3804909ba0482018c00902561a7c34986e30dca1214018847308ee11c40ab88490caa0ea4214907f20ee366c6ad82b1068910a623b847308e221240ab80090dc61b946cc8db300fe110c8d886f7075e0d246d3840f16fd0ac618c8d1d03730d241808b3080d71b8c673403184aa00c438e84290dea2f6c8e782b1090a1a0c0398177025601346a9806b015606e486e90771b2501ae38a87d90eca10d46b482b700d510d6371907f1b060024039862f086a32542448c128853121438e8683001214242cf871d0852452c8c68073009a002401884850d0614243b381b701561c543ec873b0e4e05dc3ab47678dc602246cc8d6b0ce241fc3b347579af6454c3ab44298a12002438e84850d0610a2284c4850e3a) (ReplayFast.packedGroup 6 0x11245e3403b800a01648a5839f0002332c21b81b721c61a7c34982bd0ea235bc328805301561c5c3e487230372004c01d822d20d20c4a0dcc0012296332c06a80592256019468a814f2325060e09c80f28303158c5ee417d80fa409a002c005224d04d601f9036800b00146aa8067847e35f202fc2b90cd100160398001036e0abc0028183038e40e402f8cd51ab6360c6e28dbd00a211dc06680ab0e2e1f24391839f00ce053c0b48d1d1a9a451a033c0d500aa07bc01d806680bf00140c190390d061a7c349839f0dfe017c09a8311073a2fb4338817d1abd04d612e839f20721bb434f86930db6354c65d831107520bec59e904d073618ac21686eb0fc61efc39f8b5108d6020414886e5166a04d4523405f800a0e7c37f869f0d26017c188813303023542099c6e30dca0d24099418580021b8c3728ccb19ae0d243178baa83071a7c349839f0306360c1888d4d073a2cf20c1c39f0d3e1a4c0c181851ac60c440c0c39d02fb0bec59e415d8002332c81f8268826b0d140bc89f301322d42095c6e30dca04d48a69158819301f437186e512da09fa054c0cf044d017e37186e5026a45345d740058dc6001403e82b90dca09fc1418201053e034400d80a921aa017a054c01b00260004876405f8002444c66440058d3e1a4c002805f1ab635c40e183190256347202fc005016202e40e181c70152032486a805e815306040dc82b10151001634f86930dca00146c18d7106920c441cf8d4d014b0e74597400582ba40e413282b103720b041d4803905620d2406c9039055e06dc2b180050fb21d3c1ce805501b240e40db916d21520292002c0730e4e1cec0be8004858340e4000903f075106e61a482af036e01cc37186e5053606e414480c514a220bc52b8563085e358c05581fd22ad0ac681c818284cb40e40c042278072412a0dfc7190155060e0c28d9282bb1a7c34986e502ba35446a983490306162c2d08311073e1b541ce8b2f06522dda0c1c1851ac505760ae8051037e162c2d08183044e099415842b388e24422158c03901aa015487d81e100cd09960fe8349055e06dc039869f0d261b9414282650e760c4436a87d905f61d3c8b6833b1665089e2c784eb055e06dc0398d691ae635d406682b08307163c275858b0b4215e402882af0dda1b8c372829b08d60acc1a481831b1233d41448a5714a210b4526418380a206dc0398471058233b467b80cd0156060c38b8ce30f92089c88042c188e20d2406a80550dca031c2248183149a0a241458d172242351a159c58f09d60abc0db80731ad233ac6b98d75018a0ac623880ab06fa1c5c6b787c9044f0e9c1ff9154837f014415781b7015206041a481fd030a372423880d500e6364c06680ab0e2a1f64393873b04ca05f614290fb129a065468580dd02f906060c28d7681531bb4372829b08d602a41a481b9030236246e482890ac629420dcccf9030b158c1d441818dca11245268b8b05124672054cceb1aee35cc2b180a882bb0abc0db80730002332466b8ccb199a01440668471069207f405587150fb21c9c39d8265050a0a241438cbf198e01e4021894d01a2330404d80dd032a05f2099c62f22b104ae18086e506922cd2064c0b10172000486a8cca81531124621408ba1fa022a035c2fb00d502962b191970602358a035c2fd1a25017e34f8693063200043728cc91986333c81f81b88067344442d4031807644aa017c145002244aa002c265000a07f40c28d5b0ac6358a000c02f0256000401880a70de900c60188001805e00cc09586e505760e4c02c800100f6434c0f180be800300044ac403380024344017845b00660adc15f81350006477431791c88067293c883802f800204ac37186e5005e34cc03d8193004e10d4000802f227234cc372807b0256064c0718d0702a2036c00c80250ac2434403b80331aaa452c6b584370c5e022415e806b00be06f46d09039000d017e026805f015501ae23c87511b31017e02687170f921c8c21d8130806713c4017c00102560134371802f00fe41fc0358059229610dc0538033014a02a4004858f0b1641b421f858309d60e841d78445149e14046988d371a860d0c2d183e31a761d64289813280671b8c83f807f000204ac37283470dc601fc09586e50066017c0644133880619c424a40c9800204ac0268d311a1e438c6a180c9090202ac38b87c90eb641b41d083af1a6a0ff41f184eb09e6163c69f4033800204ac0268a4f1a62438c6a180c9090202ac38987170fae1f24383875b20da009c1d083af1a6a00cc1fe917a814f016437182bd236e001a035c031005d017e0c98027088500c6000812b20da009c866916e805f0004868802f00be452c2148a4f056200bc02f914b08521b9403d812b0326038c06d80270ac2293c8b28031009a01ac6d98d1d1a1235c40a88075014e02ac32a84831b7a40e46e040a780b2013438b87c90e46029a035c02f00be452c21486e500f604ac0c980e301b6009c2b08a4f0002434409a91650062013403b806b037e02aa035c00121a2452c0c08059009a1c5c3e4872300d618bc6b78d0302a2029e09984eb07d901ae38b87c90e4601640268d0d1b760544099825909d6376c2fa83f080bf00c4017800102561bb4372845b00f6293c869819301c6017c0dd80091a2e349c68d8d1d0b1e162c81c907b09fe)))) (q (q (q (ReplayFast.packedGroup 6 0x9f2393c79d0b291c961e085ca8e4712bc289471f80f246d22f0c01104450dee2f0843b06f51c76022809c8c5705ec54883af03f104de02784f30c561d7409b471b8b720d0a38cc7191f8a104c7de471987fa101c7e040398072027238bc03f20951c562da802a8e270bfc79340898b820222388c5730ddd1c3e2ba809e876f0ee41db86a68e1b06b4377470987660f72383c4b309c11c160e283928dff0b5417846fd80ae073405f41cf839e051237dc00f20951bde2d985ca836306c437746f38ae21bba378c385017d1bae090812901ca0bc236dc5b9068d125e0d786ee807b00f47ba849700651b4602583dc892f00f47ba80d5047233947a9434d8ca60d3207fc30b060a1a9a043c08701fe125c388403d847e00f2348c2d1069919562b884e2807b3cdc01e8f6c8ca71d2c3ed44ff875a13fc8374651875a0f7224ac49523a918f615f866687db16cc1a343e5804a004407590de83f70e8c1f2405181a6118c04f403d854618f475a8289018a014406a87411dc2065c06e8035010e1c44386849721ea1ce413381fb1e8600f48948db11e06053c1f6831d01fd18fe06c81f087670ecc1d886a68c7b02a4028463b87ea11d42c9463981b2128a319c4af078e130a18bc03d1b610c3e0a386c70621022e1878699062d01c6038808a8c630124830462d80a64462315c47b21b5168e306907c8b0715d484345818ae642122b4c6e521190006000903e80c7106483c404d809a018a2b3c6dd0c65159636e86308ac31b7c2b2426780ea099a0bfc07302fd0f9602983e4810f01c404343e380a60f8a09bc04f026d10ce03b8432811b01c404642ed8d5a0bb2263c6ab098d132e35584ca89931aac26444c58d5613121a6c6e10699144e36f85688a131b7c2b343518dc20d421a7c6e1069d130e35584c28a031f443d444f18fa21e12276c7d10ec10fce3ef83f289331f7c39644978f921c7a24ac7d722fd124e3aa874c89071d543a3447d8eaa1cc223ac7a50f4511c63d2879288b71e943c444438f4a1df2220c7a50e5d10fe3df87b088771efc3d544378f7e1dba21ac7e90f5910c63f487a6885f1ecc3a4400b8fb2002a214c7e70dd50fd63f286ea87e71f7437543f18fc61baa1f7c7c70d210dee3e2869080171bcc00542ab869206dc155837a87db037c02790d887bf1b7c8a243ab8d7e430a1d4c07d21310e6e03e909a86fb036482840a380f2028a04fc079013d08b602c822c86c301fc220435d8dc618ea11ac059046908c602c8230845f0164117423380b208ca141c07d050509ee03e827a84fb01f413e427f80fa09fa1adc07d20490a0603e828086b31b941ad43478dc618fa0a2c0570289052e02b814a829b015c0a6406d80aa01b204ec0790139026e03c809a814301e4050414980ae05220a3c057028d0d16371863c86871b8c31c43018dca0d82160c6e506b90ace372835881e301ec078418d80f606320c5c07b0315064603d81908563016c1f9415788e6055a004c1b700110abe0009110854b0ed483742918002337a134c00119b509960008cd8844f000466b41bb800233520dcc00119a5067e0008cd0832b000466641938002332a0c2c001199106060008cc682bb0004661413580023302099c001197d04c60008cce8257000466e40ab800232da052c1c300ae058c86740898b7e00aa017c057038605a4017406b8032009c1f7406980b60fd2033c1c70b1d019606c84a480a3095471f4033847e091472e40318ea61daa002c0010d3e1a4c372800502ee293c1cf8313226a00c466a8d9b1b0634748b18055073a2cbc019914b1ae2097c5238945053500ce0188d83047e356a018c00502ee1a7c3498a4f062644d403d80010dca07040c980190062333c06a8033229635ac3178089057a02fa019c0311aaa019c018c005149e0e7c0e0907b02ee1a7c3498313226a019403480330dca01ec0c9801100a20bf40184069a2960a6c68b8ce31a2a0e741448a6480cb00140bb869f0d26293c1899135073e0d1421780330dca01ec0e0819301b60044869907b00ee1bb434e800700d60abc018846b08da40e482d813500121b54287814f03c201a409887250f661c6405580a5018a019467b40a59b26363c276901516b501a634986d51a2e348c032c39d202a404a028c6ed207611aa01dc00b0df61cda019c0770382434c0cf819520f6293c0008ccd1986445465f8cc1054a013c0dd80350066021c38787d90e2a0acc0558cd708f640e466d403380020a14144912f199500c61a2842d16a1001e02780511a250016002914b000e00cc15e8d310002331402c869f0d260e7c0188313045a07fc1258d28800f001c0028d7d0076000466780d500b201a201dc24b1a91001e01d8349000a452c02c869f0d261b94003839f00620c4c032812b02ba04cc0528d1c82bb1b94693839d05fa2cba018c03120d1019615e80590d3e1a4c3728313068a08cc2f79125232e01946c180a5a2c60292032c5632246364a003c03b069200148a580010dca3334032839f000e0e745b940078002416400340658002333466a8cdf02ba40e4341818480770004002914b199603546b480590d3e1a4c1cf839d007600e489580651a2a0c4c0b9816d22be1b541798b3b066a2ac201dc005229635a41ce839f1ae21bb467580c5007635ec0c08d7720721a0c6b9846b0ce2) (ReplayFast.packedGroup 6 0x138241fc03f211120f600a801d004600a480d84e487d30aec1f4483b816619a241cc45f10530ebc21e481fa18208b20b1c163028d1ff61ed80470ba11fb63f687fd01fa1fba40ac829102a03ec40f482981f203dc429482780ae051c00f80be904b01641178021017d208e49c80851255208635886cc8ff712cc3e1c6c70d4d1e260e283e68cc31b8c00182bf0cc111561ba84548eeb17342e5804b0f111156325808507e210dc22a47358d8e142a389c2db02160bd236dc64f0b5e159235cc0990535158602280a28a1301fc03e86da894f2d6c01e4493807a0a7603c807d043a0a721a8c5510da90d3e3178f7e807b223c43e803d069e212c0f3882d0a12151c32980b7016a23f40bc84930daa0d441cb84a704be2482253c07d00f63cd417d8f3c892701ec03c8b8d010a01f42a985ab16ea124c46588c50ff6097c0978ef8892701fc03c906486a301fc03e8695068d0d3e249892485a71ae42d787c2807b124c492887d0ca602b403c8023001e14241a7803d06a2129c41086bf0ee21b4c28b8b9f09460f7438988d9116223cc46484af078e130c16987750f1615842248ab105fe3e22389c8210ca621f4284834f06a2129c011800f0d7e1b4c5cf83dd015a128c3898367107620dc41288388e272084329887d0a120d3c01e8351094e008c00787710d7e1b4c5cf83dd015a128c28b86e11662208c39a8825107229443894735906e1cd43894825890e0f1c7c482ff1e3d208e41d88a711861cd424385930f3a0fcc68f82ff1ab9208643e834f007a0d4425386e1166220f447288d506ce1cd4389853103be200239ad02f16fd1c4e3558b9c894f01e403d8573075606cc0ef811b10020c7c42a4351807a0d3c284887d0ca6129c1d583511045129e01e834f0dc2129c409882510460d9c35f87710da6145c41086ab1026209c31d881d091e189c41444a7807a0d3c284887d0ca602d40568b8f06a302d403d88e10b122eca169cea105fe3aca01ec34f10fa194c01e82d3016a02b45c7807f00fa0fb447542d385a602d40568351171e20f21a8c50900fa01ec12f8b772166208c0bc8f3505fe3be2169c0b5015a2e3c470403d8a1221f432980ad00fa2eac2ba8b750e6a129c421803d05a620fc47988f7118e097c2468f0d05fe3dba169c0ad094e01fc1698841108a20e4246842d0e263e52169c2d300fe01f412f83511e160bfc7b6435184be0d9c2b18350807b02b4253807f00fa01ec48088f5007a24644658563091a3bec17f8f388e6b0d3c5d4873486f71ae4112837a97572cc43774ba98d7e23c21a7cbab069d2ac65588ea5088e3a82558c44908963c7a1a7c34f156221f25cfc575173d2ac627585090ca602dc05a83970b1a077c03e807b17522f1c1a48811025e3c3a1a7c4eb10fa194c05b80b5004201ec2c4834f0d7a08d45d58ab117512f1e78b82ff1f050d3e05a80ad0daa0d3c2a881f0976705e45d4cefd05fe3cea1a7c65310fa0d3c28484eb016a16245d48bab921615ec47e4ba98ca602dc05a80790f2a2ea417f82fd072e3e0a5d4c07d1e1e0a2478847959d4e0bfc75d4509816e0084116434f89d602d42c482d300f62104409883b107e0da40bc84af0af6142477e82fd069e1e525cfc0ad00fe01e43138a4e973b1f742ca4b8fa16607c22a3c5470ee12cce2b68b32971b3a7c17f8ea8904f01fc03e8645104d2e2e2ba846a96ff192c5284b77816a02b40f84b7580fe01f41f64b738d460bc25adc07900fa0a6a59ac56b0a821d4a599c07f00f2126c2354b31816e02d403f83970009294603f807d0c8a2942597c42d0ac11dfe25784c48907120c3bf45e78bce1a9a329c493003e02d40a2814d0ca6152c4924653816a007c0a68493165d0d46370807d00f60d4469686528e031c041f84b2f8ee22492558c82d02f223f2413c3ed104d0d363708367069929461f688ca9087294448c86491085294632086451089124e194887c869f124c1a74a4f895211aa512c31b10c1287638184c492db02b425447398e721f824acc7730985251615a8207045d24fe022809e869b191412f834c91d3083410786a6911b01d4151913a910b07fc117404f81be013a42dc1c5017d21260e380be905f080413d47e9804e1f5c80d81208fcf1f9c73282451ef91f9e12b823f04aa391a3f2c3e7017e01ec1af47e38ac610ca3efc04702491f7623a83f487cf01f415b80be809f013c1f347d9809600aa3ebc5bb0fa31b1435347c9816619923e3c09105351f161c082dd05651efe566837114b91ed62b786ee8f670bf478247b1895a146426247ad8d320bca3d5c56b0ddd1ea62b584e08f4f1b0439a412981c6062a091c1290022048a3d2c0e303191e8e35085ca876b0ed4838479987e2152433d479781a6027a3c9c04508be1e261d783dc8f0b189c36c477d8d4617423b9c44307e91dc635f86d48edf0b5c1af476b8eee130a3b3c6e30ddd1d9610e82f68ec30f54273475d827e1d6e36385148eb30b543a747578d8e0c4a3aac6a10b9a172c02583b107b91d4e25984e28ea30f542e8474f8d8e04fc189474d8dca1bba3a4c5b306851d1e3ce85928e7f1b1c09f85450a1d1cee2db802a8e4f1e3439347398ef2131239bc2b707251c562db871483af07940eb80be8e6b189c369472b8e961caa399c5b30b991cc689f86cc8e5f0b5c159472d8402)) (q (ReplayFast.packedGroup 6 0x3a52067c857102900e6067803891e701844e748ed8b7a00aa475c3ad20dd238e1af839691b717b483843a9840e0ea246cc0d500d9235e2df843906850c3603f8057061a0c1c86086a7077a00aa465cdff02aa3b62463c51f0a4a14ac634470f815e0034387809a917f15c427348b7895e130a3b5c7cd095e1daa3eec7dd0b3522ce2d286ee915f088c2e8400b8016453a446d12d0e7a223244ec4bd0d4d21b602b805b10da143244cc899081e10547fa48999fc2106c7f2400b80ea07f400548918d8e0c62421c01d001a15ac42148818d42139a43ac3f71c19201e200880690e30a2472a486b8b62172a312c01d001a0f740b7862490d31a9434c85148e070f1c38184c2880b10142088e7090cf219c7f1841d1fc9219e20984151ff121761fe8409080e3fb242bc4070806102480148438ada0f7241ace8307f239ea312c4dd0c49206e8df819288973a1c2258dea902b205420c841b1ff120567f8841d1fe9201e1fd8e74900716c42e647b18d421a542884761902a391a312c019001a40bc09046098c5216c42e846058c121a543024589896615c43b044ef813211ba027c1b5009d131e2c484c7100e1894277889910ce123c3d3889c89df18942c484ef100e0cb43d88871091e189c43a47b18b12201c43e8857091e1e9c42e46258b1213bc263880706462264247862711391626263858910d20c8c448458990fa131c42144ef8b1222fa263c62509de201c26385510fee200c3138589900e1b4c47b88f2898f201c26388c90da61af447b88f310d2232c2c48059048a096c7d0458980b2015446c8e44898f16242778625098e05bc3fb44c78c4e188c2c480f50c4a13bc40388030a96206c26388d7091e236a263c4ef0a2e201c3d8848f098d206e27788070c4e1894401854b081e21aa263c8e311fe12b485c909d098d16262c4862509de145c403881b0c46189c401854b106a123c3d888da906b016c02c805511c623fc1f08edf048a37ea3d8c903121e23b425690b9213a1ec240dc5890c4a13bc28b87f7115e22942a590b51151162627785171166231c2a581df048a162445788a5103623ac3558851215e0bdc44086e106d2189c10e88b7106a19245ce4589900e02e402d8059080616247c848eb914a03f440d48c78c4a201c47587f69167189427788b30fee22942a581df103603f4428887d118e02e402c80550b123912463c8c7100d22ce3128807116623ae3138802916713bc2a5886b0172016402a858d1c8a39e42e482391c5d21ae40380b900b601541fb858d1d01189627780b900b6016402b88b30d9e189418a86a510d6239e2c5851491c3016c4708403081e3ba2470c05b00aa21ce6fd83f71bf121ae0a7886b0aae13ba435c4ef100e02e42a1858d117e238402b805508060fdc7088e7902a61374700462589de201c02d805714a218944958403081e056c0aa8ed509ba3c6a312c4ef14a2053c40380b9015e016c02c805700aa189471e8e0302a637d426e81f11c76046c1fb88ea8c4b13bc52885430c4a21a45bf88a88c4b13bc52885431166201c02d80551662121c24788e716fe21d443586250ae221cc1f081b90ddd2dfe0978b7e91cf23b431288e696ff13bc2a180b900ae01542c68e1096630c9c4384a519166201c463814f100e016402b8055003a0064006818514a22cc40ad81551da63c04090902f07b92cc6207892a94a3016402a8185029e015c00c800d1c06054c6fa870d024124ae19388689167232445948d980ae01547088e9905fe2362459c92b116523ce02d805511e63fec20d8e809257201c02a86d311ee2384479c40308023a62470c05b00ae015474081551e4922ce02d805900ae21a447086d30d7a23dc4598f071e4a176c79948eb90d20c7c42848e1825e22a4405c6bf0da5200e401848f101513be277880700b6016402b805511c23a4c7968f9d1fee0bfc20190b710d121f6360887c89df201c02d805900ae238428684ef12563e444798f0689df015c02d850d00aa091474084ef07fe22a2463c6230c4e231c475848f10ea089448749398d7e2402495c05b00b201541ff84191c79231e31188c6922708dc11d8e6091ab02bc46a490180b6015c259851091cf21bc11288e691ef02e435f858c91d721c411288fe89df016c02b80551d2638442778e80900f201c02d805900ae0154470850d11d63a4c7088e451d020bfc27790b710dd23ce27788a891d7201c4708059048a09547bd48e181721dc42c64807900e21b605c858a900f01541348807029e015c43680af0946160c37748d98bb621ca436cf2b02aa3a32403c8070a96203a403c86d100e02e42c686270baa02ec057805b00b212a43338f991fe61774804480790da2364311880691b321b405c80af00b201542a5858d0c4e12a474682451f31235631384a890db203c2a585510a2e232485088d510da21ca46ad0a10172152c2c688cb122622fc1f088ee9197016c02c80571e4a0bfc7c848c98d821b4a40ac2371cc91fb640a87ec918f21a411288b2918b0874461c77d05e1229e4538327063a1fba453c7f30666213243ec05900ae0b5418a486d90d221c4437878110d9215602d805910a716c4303484580b2211412a82511e81211602c80551c6e092c70f4781895a42e42c987810f35210e448832d10a118de31a86370c012106092811f0ae6) (ReplayFast.packedGroup 6 0x1f462d887d0988b1b746c94a9d983e324470885331b1d2a5e54b86430c8a29e253dca9d0c86191453d4a9d988a192c54e4e1198920f1c60f4daf8b6e16d46d74e019a76172c2e683d1040636ba6fdc3d10ba137e66b58adf06da28ea298c5311ba537d629785330a6e262a04ac575002a02541ec8da28a6314c429a8c1c9be3123c1b88d9e9bab31ac29c8c069b770c842978dd49a771a8c2db8d6485c737c45e7401786b20b0400b82e31b75219e4338aef163614b458348679bea219c69d4df595d614cc5804df18a722eda6eacb550a662d0a6d2c31d1b49374e4df89930a5a269a666ccb30c8a2aba527c07900fe02b452742e5895a256200bc07b002e0b925e3cdd5178e33346e948c79baa2f1c6d989a7118e317a6eacdf51be237526ddcdbb1b5d37d662d8c690a4e2ffa6f8c51d0a663022302d06f0c09376e02b805502e9376603d80211ac9375660e851b18fd371e0578dc69ba7317c2908c049b9b1ad43588b6a9b93051c0454dc7a38a12a42334ae3891a123c5714dc58a462b9a6e0c4870e8d2b5e516836d15a128c6518836d15ad36fe58b857b161d36f6570836d147936ee05d827c9b7312343a34db78c36187c5764af78c962bda172c359058201f41724db580f601f41604db38a7a148c29c89869b5f0b9401581891ac936b66d6852b0a7e30226d6c98b0a4e26aa172c2e305ca00aa6d5c07b00f206ca6d4c5b70421325e36f86dd192d369e21687469b4b0cb459d4da3952211b252fc36b14bd313e62786430c8a2a12627caa90c96314a556cc4f0c8a19045564da18c1a42826cfc2c50f311d1e2bd8747202d367619b899e9b370dac1b88a64954b2a9432186450c822a0260ac48d090e30526c4c53b0fb935fe2468d88987b35fc322864115552a9e55386430c8a2a0a553caa70c9631425e2c62320c51b5e31186d6952f2a5c3258c3c94c329843258bc49b3316c48384d398b9634e42e94d97a0de181a6b6c2dd1ad934c61c087c50d8e34c26c9c6df1931363e36f876c9b13121c6134679858e19e26bfccaf0c922a9a627ccb10c922aa2552cd7f189e192c5524d8387aa36061d783609aff191c3248a7e89eb13d46bec4f10f1d35ee35a8b6c9aef1ac43984d758082026a6b0c6e51ac135ce5b4857b16b9297e1b88a5e9ae315cc3a64d6f86e2278a6b6cd31056535ae1b5837114c535a636285bd0d4d359e1de83609abf1a8434b8d5e9acb0d7c1ac82b704f92ea65d48ae09ac7121c2c94d6185ba1fea6afc2290c151cc635487309abb16c431085ca9ab71ac46264d598d861a9a6abc6e505ba1b043534cc3998609f26aac4af1aa712b463c4d5196a2331c6264d4f81f61312661c5b719851c0e64c8cb318a632a461584af19be1c0c4104d4d95c20cf44af476d895e2562174c2e90eda1142521c3211485352e1908a409a93034404d4d478d7e1a9a6a1c0f912bd1e5604287949a4f1de469384ca9a7f0b743e283810d820ea4188473b8ba617341ec873a9a7714e45724d398d4615a269bc6c5062934d62a586bf0dad34ce313880a92b31aac4ac4d3187522e3a697c043014534b634c86d29a570c8451f43bd805200541de4d298c8a190c5164d278a2e1b62457c2dd07020d6223ec47d03390ef61de83af115d34961ee85d09a47010c04e4d21866a2f7a68fc75b0e6a04fc2af4d1d8b6218842e64d1b87020e7a68cc377073d345e28e8533181534563b984ca9a271b9416e87d69a230b741c682b299cf02cc6734d0f8b2a424c3664d0d81c6047a685c0271521342605e8ce68e8f1e343a34d07865a2faa682c33f12bd340e19d8ae09a031f7c86581b299fb0cc45ee4cfb97de0cbc4e74cf9891e187433a4cf7897200aa67ac1d3017d33be19d8adc99db15d43a64ceb8d86142a674c6930ddd117622e86ee841f083c10085cc99cf0a0c0148a9099c714bc2998c1e99bf14bc2998c1a99bb0c4c0c6c1c901d2063266dc0d90951336623a859a85d31de417484c499af188c4354cd58c464282669c32d063a2ce2668c23f1c91333e07e80fb12692ece2988bb2999b148c29c8bfc999700ac17280cf89761a9a031c0cf00c533262578723213e130a24ac0e10629033606684948f371e2c3cd401b803602ec1414cc7859e0b4a662c64f18dd177e1f085de998708042e84cc18d662c3a65fccb1091e30aa65ec51b185132ee2968519181532e61ec8cb7843e1742611c6a90d562c1a4fbc36506e627da609c5170dad2f9e2908c5c97b7081c15a8282978f14b42978519181d2ece2968519130d2eae15c866497530c9455f48678a5a14bc57741bd8dba2c9a09bc1bd026d2056242881483370da40cd48078812201a42ec85d10cd0dfe326837e8c5b0ab431648d982e62362436cb3510d913be2ba84ee82c7070c0b143e9839a0fa236dc6410db5245603986e300ee34e483f8d3700ea34bc8a58d2b2362350c34d869312292e7e3728191004e1b8c0c78a91039600125cec6e30176015c00e8a9100b2441c00249398a8624e21adc2b506b524562ee860b12292e3e16e8310971b07fc1184b7f8d4a0c52598c2d706b1294606980a0921f07442c54903808e049a47fc37306ea28ea47bc56b09c5215e35b86b31959057e0af8df0902b100c44c434b86963092308c6c50b6218022d1c61b0c22308a067c0cf0b45018e0678e8f00c6))) (q (q (ReplayFast.packedGroup 6 0x1b9e290853b13411b6e5e0836d14e90b1e16387db0f1639e233cc4af0d5611141e3852d098633242218c4f085a0fd45f4836d1551114608b822105e90dee00b8d7119da0dec58e8afd146e2c5c5788b0906af14b41ab437ba16209de36986d90d7e155a00bc01706e209dc55442cf878e121c29690ad116d09de00b82771ae20b9c2288371151e0dc437482cf06e22a6a00bc2771ae20b9c228801719da31cc64c8c4f058f290c61540179ae20b9c0c38ced002e0b1c6228d7105ce061c13b8017119205dc1bd831d16ad0dee35686430fb61e2c3f08e790ef230641e38d27212203ec63d90b3137109de6b882e7030e005c6768c53214233b413b42c79a5a19da13bcc451192313c13b8371150909de61b8c430d5a12bc6a84017830e005c228862719da188c3068d3f1ae209dc373837106f60b1a21ac4750f810dee5528aa9151e0b3c18e8a40859f10b4257863314e90b1e3568a7714fe28fc5408a7914fa12bc16785af0c9e0dea13bcd7119da189c311860d154a34fc3568c4507e61ee413b82c7086a123433d86750c9e0b14551443598ea30bc2968c75078e363c18e8b60858f1ab462283f30f7231cc6bf82c70cea0d2c29687dc858f309c5218c9484ef314c62b8bfb091e19d43278c4c812b12342438c02802f366c13b877b0f6e1db4622827708a21ab46b88017154a0fcc3ed87b9086a025458882c7154a12bc33c8be506362daa33cc6ad0fb610d436d82cf0cf11b6e3ed843505a619e65b786db16a119de69d8ab8812b35c455d817701290b1e6218c9b19262a6c5ee848d0c9e19e204acc45154a0fcc3dc80951832326c6498a9b0cee2f7204acc45154a0fd423883f30f7229145798af71cf23134542867717f5005e3db876d04ee11445188d71012a005c556807b188a1ab453083c114be306464d8c9315362f7424782c70c1e1e6252fc6ad07e61ee452f84af1b1e14b45a58cc71849297e6378bd3151e31d433b8c0694631edc3b68277030e2ab416e8dd914c20f0404a8c450d5a35c452f8c6511f636bc5184a5f948a297c6c74a61812a15d46e38daf0b95297e3608c12948b31bc63a8c070c1e2a2a518c6c10b96355c1e084ab182625623dbc277030e428437281870dde15d43b68d710f4e313c52281770f6e2f7418d8b648f6f1ab462283f508e21edc2578e791aa11ede5ab831b17a51db613b8451030e1db43bdd0a1030d005e69c877b07a2005a3b6c76d0d5a2ab462283f30f7232c46158ca90c1e1eda33bc60f0ced1db66b886e50dde15d43d3876d14c20c6c518476d988a31cc6298c2b19320f1c296876c84ef366c0c3862719da2a9452f86dd0c46183422886ad07e61ee413b8cd315d219dc56b4b11986e31946378c750db710b436d42779ae233b452f81870c46189c30684510d5a2c440bb827696231b7455283f508e20fcc3dc8a8b15e62bdc33b8e8095ef2f2c73c8bdc95e7315c73c8c9a95172a2c5474ad794ea2b5c5514ae997822f9456bc64f19f119de16390190cee123c1a54a8b8dba0fcc3dc8c6f17a631d43278a8a94bf061c3138ced154a183422886ad14bd09de6b882dd04ed297e62283f30f721ede5548cbf17d240646584451830e114469f831d16d110c621887b688a3114435681871ae2297c6768a7b17c231246508aa10dba0fcc52287b9194a2b5c18d8abb16d12b5e30690190912307a55dcd3b05ba2ae62b48d651cba173a545c2c30ced29163138d2d1b25005e05c80bb072a005a4dbc32d17c11dee2ba8d3907b2293c70044519ae2323c6768a7b194231ac2288371154111460bb86ad07ea11c46248e79192109de13b835e85d316c42e7418799da0ba451b8d7110ce061c3bd89b715f62bbc5838b15164a12bc22849b785d233b46b881870ef6219c4db8a4506522ae2522ca37148a2bc41abc4af171e0d5a522c329156526de17489b68ef72aec1948b1a85d3061c67682e88e4712bc21686338a5a0d5e1e3848706ad11461e38487085a0d5e2618451086e1dea174cd7106ae18cc3918371155e0dc46a5852f06e21ba42578a4514ea2aa41e38487085a0ba2522c3711a551c8e3918aa7148a0c745b14a4598b230c4521c52d078e363a391c723064228c6518864b0c862912518cb4f0c8a28fa391c32116ca14bc1908d8f16a20f1c5a546339ae20d5c53d863306e2290c54f4633994e31146dd86ad07ea110c1908b4d168618cc5af435798ee0c845ab41bd837a192c3218a8a837b30cc3228a76830f35c41ab886719da26dc61181bd0e46061c5184723984606f456b878f0e4605dc4578dbc95af308c0de8779116e061c56b83c715e106f651b81bd05ba1b941fa83f308e21f345798ae916292bce51b87231b1e05dc1e08d3b0ad21742574caf315d20f1c85e89591caa2c4251bcd2915ee28da391c72315fa2e3e2168b26936f35c4584435799da0cd40c38d7118ee2a9c35682dd1ad6329c74683a906ae09de6b28013005209dc1ee8cc29123034404f4357992e0fd4238844305ba05dc1ab8b8f1882305c24383c71b1242444db8c79027e2242746caa70d5a325c1fa847105ba0d7c0bb8c9d171f1c8c62c842d1965061e3e283a9115e06240c38381171e022c36381df028d3a065428a9b1cf312bc80e4e5d802600a41ee4c8f8dbe1b746474e5589561f42708c68d12b1364e69d85690b99) (ReplayFast.packedGroup 6 0x8742e4876b10ce0cb41714a9d9766338c6ea476b953a3b1c7f48fe70ed611246014af78dc60074377856f161609bc1398657034215542af8af7053e087411782c10e0a2f825afcb5f17a12a765e58c03153a30c41e38c7697972f045e583c717a5300e57e833118b12fd604c8b8a97c304fc0454bc3821a0bda5ddc6a50621297e5e18bbb14bd2f0e4c08bef066e2b825ddc3311a992ede2af875d0aa90b8e1718bbf17a214b45ef42e385c614cc2978bba976730c463b852d194d2ea66e686cc8ed72fbc5f28bc117a62f743b590bc92e70de44b946af97661aba59dc9b90af626ca4b4cb3b06460ce44b44b3b96760c9c4bf4b6396c20ca459e833d12d52d865f7832316e12d7e1968b06803b00743718af3892e0a7a54ec335059d17ee17b82c0803b2c2c13781a1043a00742fd8cd516bd1f9e3f3825b04ae091c71b476d8d821db22fdc2c10bf6199a42ac0e501ce1a9a2fdc6e30d8a17ea3b6c2e10621077682581dd211117ee17087d101da1c14189401d9616068410f821d0c6a09cc137807d0b662d7c54e801d00562d8442a401d8b660684585807d04de09cc31a8b5f153a172c10e8ba90bf61b4c00e40678366019c3ef401d803a1db4196833515e629ee30e8bbe8edb08743b68a7a803b16cc0d08b0b00fa09bc31a821d16be09cc54e85cb175217ec369801c86d70cb4199898080cf05bc0d9401d961618d40d082950b6601f4137827316be2a742e583ad003a0f441d88b630dc6193410e8ba90bf6207c1d9830706060f4c03342cf9a062cb2033c21d00ce1d6c2bc81d706d6340c1678ae880cf019c0eb8555178e3f7c7e78ff92016400c7fe8ecd1e5e0e7422484f317852ea61d6860716c31af436282c0953b087c10e85c90c4617bc2f585ed16c22a740154b8f8aea11b25b1c1d709412d861df86a505820c44899839296bf2c2c1378666969b168c610861518592c961948abe953b2ae416042cf86621dec54e8bc1059e2f2a58dc08105352c4637781af05352c2e14d8af78dc6125a579c33517d52ba61968d2094f7087453d8b2895af2c6c19d8ad88e03121c3804abb9b0a1e6255cc05701720e4c0454a7f8b0a050c28a436b993a1b7c1b54a7b843a33ba3f2c6b119051db66db83218c3a2bba160c3210ed9068667681a10b6609d41a3843d14f60ebc2e885cb043a1f9416086270ed929f62478c1517e91c061e3852d1fd10b062d9827506ba0d1c676843d075e1f942e8821d14f606843b382c119ae1db2160c63d14fa0b021b5ccb518ee2cb462c8bef0d56191c1b582c90e0129ee0d085b304ea0d1c21e83af0ba208743f283208ef71dec5e947e5803a09d416e8d1105660e2c53d87e494fb06a414d41a199da09d42d9834714f601fc21e801d0de20b040d0829a8de30e0c3784a7b811e0a6a53cca7f14f914d653d8a790a6a147c6074a9d99fa2c5a54bca970a6614dc49e4a9794ce14fc4a04a6994d214cc29b898e94d3300429f89a4934314cc29f89a092872a5c534853f12852a5e293852b12792a3e68b8c010a4e3172545cbb70a4e2f3253fca7f135a146c4c74a818d86180a53fc5350a3e302a53ecc5d134a14a46004a7b98be269c2948c0494f3264c28d89b094ef3c7c70484031e35073e28881cf0a1529863598c8a872b02cc058839494bf33ec5964a458d321b52521cf4f1ec218bc7b44a41875a01a251fc6c50c05177e32785de9463154c36a49ab895e12c462f48ed8ae6138a45bc6c30d4e16ec476488d9ad200aa3f0cb0b0a4e2baa3e0c3cf09cd1ee619a8a3c86432ea4190833116791ede6cd8dbc8ef70cc4584476d9b4a2cb2393c6c7217d1c96151888c879b01fc1e647038a4a1c9c80b46e9805212f2373c58b0a1d1b6e15e881e8d5f1b9c5fe8525130919e63748c090a3e262a319c53b18090b1e25c9030837b10d42c941879afa405a00bc1bd193218cc0de8017030e0b5c2288dd91ae21b946508c73123e30ac6768daf0c3e314c38182cf0af60b1c6434633837a005c65941bd802e061c16b81bd0c660cfc89b89b88c6706f400b8c9c837b33b40de432589721a9a0dec017037a0c946b886331892307c635842d078e14cc6648177115e19de1948b688c67313c6b88017030e0c9416b86330cee1c8c19f9137135119de19f9137133d18ce16b833f226e2652192cd71194e30c463b8ccd0e4633b462c42c78d8640cc35341bd99da35c40de8c6b037a29ec00b8ca715422f841b68a9c837b35c400b8187188a06f462282c7193212bc6278c53185619e43198563059d0b1e192860d002e31141638a97188632745ee8c1915360f1c29c836d1c221cc21bdccd90fa90b1e192860d002e061c16b84511bb231143728c4f058e14b43918bcb18b22a14467836d1b5e1cc435786b30d4e40cc61d42c7989e0b5c62282c702ee1db2192cd71002e061c622837b037b06f461b8c77151e301c5e984870d520db46c48325135242ec5ab437b8d56005c0c38c4506f62a5c6218c9d17ba306454d848706da0c946c48b65217626e21bdcd71002e061c16b84510cee05dc6ec8c45189e0b1c296867917962a14467836d1b5e1c946c742c78d561b6c1638bfa802f005c6b8837b0c4e33b40d38b09163a2a941abcb1715e20d5c57e41a78dca0b5c17882f30ad2069c377477981ea42aa3b6c56920e91ba628d85351355)) (q (ReplayFast.packedGroup 6 0x15bc10181d503c615d400b822307c6003c0068279017d232e465815b02a6383a147c25f051d1cd62c58734936b072407481448bc300942f0456f80360a7c2b786ef03be078c2af806d04ca04cc0c08a97051a0652391c3af005515be0d682f703be15d400d8723053e06bc2b7881b86ae1e4e19a8d048e47006c14f857503be078c0d181d5002e22bc1f1807d04f2229c05f470f8e1e2e042998b968e1f14bc63246fd86c216d41d785d08d970cd458e456f8ade1d22348c37106ca294a2c8c36706ca28f21abcc7706ae329a2b7c5b3182e0fee00980291a490f8e2d98347035f0ef421e401b803606ac0d791410ddd0d5e6598c3118b21c8c64e401b86ae15cc377801b015226d40c0401b8036079c1ab85730dde1a7406881ab09ce17241ea8c9486af06bc1f1408f989e023c19a835716110f8e1fd801b01521bbc0c081e701520f8c132886705d606ac09a43fb835e006c0f386ef0dc602a41fd817b000a03440f28c95032a1884442823f03090fee00d86ef008602a404c822300520f8c1328bc703be075429883fb0d96188409543fb973a1a4c34e83fb0e3d1246548800487c7077c2af438b86ca1a42171c2b7050509b637184251035079615f8ae8836341b4002408f983e2f2c4e080611d11006e00d81b10ae6023c08d81a989ce069635282f2811f06c400d8d5d00f20b8c0f2808f05820b740d285d103521a544a2826d0df9069616e80930ae601e48a8821706be0acc0d2838b09ce221434b901b00ae0c52171c1b10ae6006c03c82e3058202ec1f184e70d42174402184e7166a13a434b86a5096e406c2a781ff08a30c5418881cd028d0b8e0d8857300360b8c2e886a109ce0f8e0878a5e85c706c42b9801b14be043c27386a500860b0405d81b10ae6006c03c84e709d21a5c259901b0aba07fc0f0c16b062906c60f086e5059e0b5c0d882f2858f1f0c47782c683530d7c0d4874c83cb1b943da80170b6617440218223040606a437741e1803602a4335879305c6308c3da86e30d361a7c2e8845104321c3c14081930356089c0cf86e3026a0784132840b09822df4600825f14cd0786113819f0ade16440f081e50b42156c04f815709d611142338427055e0e8c1fb83e3208e1242611c2e303c2297a590c32d16411e5e3568c228e1f126c3cb42e385c61e4c00d8079059e230c0218c21173a1c3c3774cbf827e1c9c3ab8c8f857608ba631c55f04c913ce74a8fcf04823e7a027c4f3009d2fa65da837916e12de628b850d178d22462d98749068e080460b47c385aa1f0a171c0290f26005400d85b50ba2088c2e58d5d11222de463182e3191e0cec5f48968991f42ec19d853096f300a400a822301522de46314be9a26e1a7c8174b79988a18346478be914ca2fbc5bc8be50c8a0d9c6bb4c8f8aea323c85d855f0d09318e3cb8af7013d0c3e187808a91231e4c00a8c631121323e19d8b6098c716d4014843918dd26ae72f8fbf07fa3f0a3c9c01b118a0b3a1fdc0bd20e243aa0ebc3fb1cfd017e4d58d5318c5006e00d86e50e22006c37287b50f26017c68e81d7052a005c2fdc6570e91075e31087930dca1ed41f68cbf002d017e00d86e50f6a075c00b87930e9206bc02f41d780361b943da8099011e32542e485fa803701e400d8621191e15bc3778681173a196c0eb4c21a0622ae461046fd86221bf418a4cc38d8a24fc3534c8f80361884647801b0c4232fe04c808f192b128c3434c8f80a21a1a612c615184920e61d68ab88bf720e42fd4c7996f2097c5f44c6f982e1d22635cdb31b592c36586832d17ad31a619d833515a9319629c8b7c98bb0c5461bc0ed0d4d30ce05980b10725308608382f291df1b1c067401b80360144477868696e72dcc2e64c17868e196413d4b0b94da14bc53348ef91de1e4c1d7906d0e212ae616c82db005523be00d88ef0aea017c0288682927f0b7c60b40bb80b202ec55c405f80be1bba477c8ef0036014449f8af790761a0a028c04500a114165398a9f0a5a2a3227ec50509fa1a9a477c5c300361b8c3a483470cb240bc4774a97952e14c2477c27b005201144774a9595422a6c2bd8a948037006c14a8af70f262c2c6c14af78036172410b808f013202a457b863318121f9a60bc2e10055302615e822e95ef1ed4340805fa18e001200ec01d130a14f45ff401d8a6e14bc4c5401b8132017c6c0804500f2006c57b83d3003a1ed45ce8c0914bd304e19a8d029813046c601468584ca1bba319c4a30d09007604c801d0c65301e243859a95ef017c0228099003a0f7401482990c660a0c3da82b7000918ce04c808f15d117ee16786ff16c514c62988dd30c6631a200dc29915ee043c2b98079008a023c02f801b180e138c4a2808f0bf61e260b587890115301e80d826b19e9300e38982f505b200aa5e5cca1178731242168c9095ef017c0228099003a023c1ee802905060adc00287b515d3128c3414ad795d22b5a41ccbc3059d1c8e321872280bf026400e88390e91007600e805f053123be38883dc8ed7241c47d857b11dd0b3e1678335065a2fba137c6c709760b84353401d803a195c585827304de16cc3b5862715ed1dae37187110ed52ece2b9901b00560424271476b803a195c585827304de16cc3b58af78b9608bc34389db0fcd1dae00e8657161618d4371867d0dde15bc57b81af053e) (ReplayFast.packedGroup 6 0xe4c0d887b484c309648558261053a02b403f8079001e36c437781af0009098605a80ad003e003c0d681f10ad6048212cc76f092509260a383128063249401880231b4241c211ac6990d4618020dfc60d081222620dac24904b2094c7a0403184b600c20bfc88704be23d2018c0310c1a2324492408384461a8c2e64031816e02d403e807b0c1a00c447186990da62492037cde100de37741438de280df0a241458e2280632dd403f807900de01f403d86fb0bae08d43f58879123a227c18086531116176c1bc8e171c9a37947368e571c0e098412f8263018a11e41d381b501be00c40df86f9085a1ca4041817e86031bec44f88790ede289211ac5d70c1a428448b80b716ea19a40108235060217622edc07d00f6393c7638e188603176c18046fb80f201f46da829b0079175e05686fa860302dc0108235016a01f403d8e351c2a175c3348ed90d46238c71c83010692223a2ebc0b7004208d403f8e3f00fa3b5472485d7068a243276cc07f00fa0d1a76ace350c5e3922769c4b30a8214423b7c07d00f61dba6f0cde11c420a347254ec7869239aa2ecce850bb238f209dc105027615140ba48818ae20f544408750996f0f6c65b4ebf8b6e085c3a84ebb86ea0fca75ac60b054a0d0a759c55b1d5b07ac2aa4ea982d60c4a753c5330a6e253a13ac2750f893a96231871c9d43283c07d89ee9d3f196c3404b3b96762702746c6c506313a062b887669cf335fc340422d8c16207c18186a684130aec1c8822d04120bc240fc2bb103d39561888315039a31743fd81469c6338ac2038f5c9c230b641784e0f881e3f023f8c57107aa13823b0c7f10055177e30785de847708ec3b08e308477383c120823b1eb1383e7a5824d1ef938262598e018d8e04fc2884dd98d6615ec84a4dd583620ebc002473f89661cfa6e9cb350ad615046e6c04909c12cbe2588b2e9b8f04fc0ba43e38b720f8a6dec57309cd36ee03e82b923c92eee34b8bba9b6f0aec1164db385720a0a6d7c0d90b5936b635583f29b4b0afc3324d9b91d209ea6c9c8e9073501365cf9142805b00b40264d8f8d6a1acc5a04d8987a600aa15ac0d700d9081e10382b5045903a607090f90289006e074801a9b0b0b5402382f29b0703840a44d7f857a08ca6bbc1cd029535ae2bd85949aa7352c49f87269aa308a41114d4d957200ac08182f29a9716ec1f5860695030b545408cbe9a7f046c8554433870e0e7a046c39b073d01de2dc860280630e9c23c805300ee06d48cc914f006243fc8148433225a05e40464d3ba18208c269cc07d056a02fa5d5c635175534b62d9835c8bcb08942f2475f8eee1d7a3b5c76b066a218a3b5c76b098e248a695c2451f390f7e0bc83de909b218c19a8923109a34a63b584c69a4f0ff47f5484d8d8e1afc426885f063a21da265c0fd09952136363833506522132692c05900ae348635186950629287650e86cc9a2f22042e84b8f81322e3a0b1c0e102c534463608a308fd300a43f442d38dba0b4a312c4dd0c493426024908f024134161f080611cfd340e10e829e9a0301241ee4cfd829a33ee16d82f28a9f153c47b4cf986d20fca66fccdf180214e46334cf599ea32bc3238c5099eb19043218c5492a30cfc19a895099df02f43324ce386ba0d6c3054cd980f201fc23641d790ba39dc0eb8e9490c305048388510901b050418a47f1927e23ba19ec13906290cbe406889f065e2182198c33d06621fc2669c5b507a6172a574cc8d1862146c63b48b195d22f42402c5d30b9a16d41ee453d900a14e429e87f8900b201429f88b0999b1a8c34a8312915714ac29f88aa999307441c94cc78d8a181a632c3610009308e2db82170b99083e10782829843195c32d8282982f07048654be997d22fba319c28301660ae431943fb8b6e0fea5eac0af0945215e25c83be864b1b1c19247e590ae1f925cbcf671d2a08ec7cf4a8ba1120992004c00915162e5c5ea8b6121760ce44e74bd5972e00245f74bcb844230825cbc33b00122a2c19f8329130242ec59e4b7d8d3e1bba574cbbf0a362f5a568c32d15f52a5e19a8ad0951700241674a8183fe1c9a533c33b17a91f5e16a87d694a71964341481b951614742998bb8835f06540d781328e471b8436e8bae8c0b1b7c3708ba28adf0f4c25a84e687c7195c1ae40cf8d86033a1dec1c5186607da165c07b00fa0d7a136c07f0e45080e1018fa71d860a2c7aa420384060a1c1468ebe84073ab41448f4e83cb0654002826d03010776540860483931dd43a4408f8162128a00dc1c9028d00260f38399003619ac04785730e9a1bbc37181e5050a0a7c535829b043e085c002914b050646c468581dd084e41fc68490e705420a44865819502620abc2c58481122a445400482ca83cb15cc37786e30d3a077c0f1806d026606540d7800502f60f5454884e702360ef20d7d0c90f960a240c9408f803615bc047874d0dde1b8c0d7821d14d60a6c0028d091a16077c68041af8dc6077c2af911d04ca06540998a970512064c0d0c2010501023e2b7801b0aea077c0f181d5035a44742af808f16b60a6c0d0858b017e015c02d8b791196203a0d0c2b915d1023e0d0856f03be44740d681d503c615d4047839f215607941cb408f83462a740bd855f011e0d5a0d1c1af112106860ef81ad0aea42bc0d181a11035068e0d681a3215e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x121c3218c4509b610dc09687dd0d5a42ac58b412d8a2e15ac3a3819b065606640c3800b09b62d94156812d17462d9464988fb11fa15c444c83f10432088454d828101462e34042825f044a3ac2156cb6509b60c7c8578b1682ef0ccc58b412d863e2c5a005c14f0c86311421684b106f615ec2bf857d193e16bc1f086b70016144c0bb8179174a04b45b4812f09f21e0c22d87af0ace09741af82cd05ae0fbc3568b1c825b22bc0f94061876e01a2005c6b707c216bc48489050c861e3c3c884ed09e2140421f84f90aca159c09682ad00c2185c21084230bc60f0c1e4848b00150dee2588b2f0f1e1e34278879d2172358c64f41878a2e0dec2298551193a32b4216857b0962061c85c445389d626e459d89c509622cbc6be90b88657066c0cc84d90ad6145c195837b19ae121c6d38c9c86f7329c2a889c0865713ac0a78cd70ab9066e0cc84d90ae215ac28b8ca118a6326465985431856321c243857b096216643cf84f12172335c65441998e8e311426684db0ae215ac37685170d520664650891f18a63264490847113960dec3ce879f09321f3c615832b217a2db46548453175e33e40cd8c4f01ee0fc45934471993215c4629856b1942136428b85451856321c24386b30af6376430c861319623574654445385ba1f421bdc517180e30aa0ccc747033215c462284530ad6136c26c8bc306f6267c195833708e22d421bdcc430a2e15145fd8c3b0d660dec36687d508ea35aa229c5170c8610b422989b90a8a306463d86b30cee187c398467786e60da458b90a71745114e21684db08a506662b587470332307c2b8874703322fec3548677183226542a28c110af612c4816837306d22bc48538b888cef0cdc26d8af1065642ac5a54453866e2c5c19590ab16c9066662284d909b615c42b585170332310c62488cf11a2114c3208c4f18ae0fc46ae837b15fa356c36687cd0f1a405c61d85451b39114e26c84db0a2e114a238d0ab15f9114e2b88c430d520dec22983f50e6211c434686b50d66356c2898b51187616c40bc8d611729114e2b888d1119e0dcc1ba8afd07e22a121bdc60d0c26172c2d88c4c83331aa462284d909b6145c321837b090e06643ee843791f623f41b98375162e0fc454d437b8ad60dec2448ca51216241c3218d5d193e1ac4309843715420fc458e83730e6110de35883750e610dee321856b1216241c1bd8453010a2a8436583f1843a22621bdc6a9086e0fc41b98b1d215619da0cccc450a2e121c30f86430d521e8422981990d1a0dec36641998c861f740cc859b0f3640723d0c4370f42166a3a3ca21141230fc513856b0ae2283450c842d1436145c2438747142a151419f8934987f15c45068a19085a15ac50d85170a8628246e08a14913322643be82f4982b2ae40d886a694fb29f460a8c3e986f00a413d82810572235a601c52f0e612b7e38a85ce945f123433a46378bf60f8c84086368cb3196405f4a2595720bd24f8c5cf0d460bd245fc3d7117d27666c286fe91df0b5416388ef04da1742300c68d0d161ce22ddc5bb07d618024b9c2d50e4d250616a85b1058e347248bc3a91d19243607c87389093009c00a811e851701fc424428785163b1475782871d8123d647a8ed702b6383247ac15302aa37f2471c57b1915236e34b86a50625232e05e822e9173143c2078e7e838307040f845e780b2179a44dc4b30fe122661e983db09be300a44bc25f1f6122561b38ac4912707442c6421b8436047417a488b81a6026a42dc6a30d2a0c420afc8cb02b205840af445f857e216a146c45f1b010a2e1468fa905163d62146c28d05123d422f3c1ff0bcd22260b58146910f016c05f802320e121fe860822e83f711cc1fb81fa90f316cc2e84859875a236a427c4a50ada12a2419c5f70bfe1a9a418c2df1abe35a240cc8e90505205e05884a8902707340a647d980b20c1c35383b301da406c25e46fb857e236c01180be819b19c406645eb81d630da2f3c3b30fb1115e22b8d80885710ac28a45318bd6179a287c50f1cee100c7f4450f87ee0ff4745401d8a6200746fa853f0a72268a1d3c2f12156011c090437992d625cc4c0433197a227fc07e8ade8597062c4d4428f927e1d5a129c1430d8e143a127c24f04a6276407d89d084a703dc07c8a2e849f250449380fd126d090e024812680ef195c03b423d86be072c159423b8b5218e20c5cccf1a8627c2077c0ef031506d611d823d036a090c11d823d036a388a11ec23b049e094c11e8e368487090c70f41ef88060fdc73d40838aa6152c2c340318062187c041833b1125020e0188b5b0106187c41b408396b6183404180310c3e1bec441803116b61834041803d03de0b2c85d83a70dfe084c1bc86df0d52191412b828e85970cc45ad88130062003c01082231a3a0cd442c4083801e00843b780830595204e30a80308fd712cc6ac472982361ca2198c0310662186c45c45d78bae20ca394c5731b551bee5ba88b4874f1dbc1d3881706ce204a1bcc3790061176e246859a8bb312b428e84c48baf206444d8897112a21fc23cc25f00fe01e403e807b010a3af4755842d02f222221d3c76f06ea0da414e883086f3187c45643318c3e00c2180c57107aa33620f7c1ef10ca00c419b881084c74114343426186621fd419b884e83df02dc05a80ad00461dbc13081f703de) (ReplayFast.packedGroup 6 0x211650a8245108928be02c80551433095450c4a27a1661d6c4534a2184aa3dda4fbc1eb0175248e2bb86ee91a7046c4fb48a581320a7a169c64505a5120e08a84828eb7016c02c80570ace1d6a450c11b034a36f2299c6c71da502ee45080bb0676248a28ec51d0a66149c469451d9152147445240bb80b2015c51085671a4a355c05d4a2190f60c8c4504a1b8a9a24e43b54a19847e390250ac055108a08e4506c23f1c45278617e82fb1e1124364868f848ceb19043278674849b0934721465393c20dcc51c449386ce0da44f1400b8926429416d86a5141a045417b800b09ce012c2b7802a83df07bc7478d271fe9002e85381150ca60e7c85590a5141a1b6c1cd86a303b20e5c15f835d00151b6e08a87648c0f1a8c34c869f0d4a181c36d82348927045485590a70925194e08a90ab05ee376c50a80ad0ca633940ba4a15822a0bdc85286a509ca012c16d8a0d1b11205615b87ce83df20540f78e82942328445bd848d17092846243848f1721283616c90a489970dcc26549f78ae613a24fac5b703fe1732175c2eb13d519b633686731fa127ae6df8b1c93ab1bd400249d3807e035606a904a8997132c07e82ec87470e8c5678335177d0e8e196833b15dd07ee09f87d88183113401b83f7074603040fd49c1a03e1e924d9c0b50ede0e4a3d8c6c70a221ec434e86a500e51ebe16182c915551d8635987ae864b406c2734073864a1d82027c073009d26be36280c489ef1a7c58840c585aa0c4a043c07f0fae13da01ac0c5006a021a3ebc3bb0fad0f0e55883c31d46113479349a795a22f220b2c16501c243e40a344d789ae419a121c903048617424d0c6c106a11c76232871c933f0da41b289ee930b14fc29389ae92bb127c341495b8dc22ed2133c1fd0552099a1aac35b084a0c42077c1cb06aa03ba49ac39f03d2117a48fc57b182114be299852f14d9243617f8f1888ef42bc855838e819b11dc066490b9f5a3b2c1448fca8cdf40143378fc8832f00d40628289010f03740cb80868a4b13ac6358c1d0a4a264a3afcc6b1362303c29d8c7e8b8302646d1441f8a3642443af841e84e70dec305421184e6170410849098dbe1b84561490581aa33922c2c5b30d4d094e2c2825285970afc1c9418b83160b2c50880f7161124060138015024d03ce0a080f291fb41c43d848fb86522cf2468c65d0e35233e46d82bb0acd223605b893f111922e656689fd01fa2e6a44cd08f048522363638a87051d222625987a881f3222475080f901ee2c1a444c9a7126603f44ae484d9b5a1e74243852d0b3520e635586ad15a5204e6838b2880e3031403847e98fd22b74199897c8fd30cb419c895a8fcb0cec54b47e389361a1a241c84d12010bb624182ec8f9f1a6434f86a510311f2e07588128f8327dc4f589f706d22b123d7c6b516b91e8608281130055036606c845e801715cc00541ef880207ba312cb9d0c49184e2b586128b771b0c2dd479b838622220d7c5710f81030e53581ae805b030c01640e982ca03a23c8c5451c111e3e3618d4a8ac7016469c43cd8d921f92096c1ab025905fe2598dd280f71b8c0e280d9057e0f346a28b9d08be00c46e1807b1a8240e46eb85630dca365403c8dbb05361f2c0bf8d788f07034c752463380461fa223fc2010c65013e23f804e865f0b8462e41e58dca0792130c261065d14d63638a7e89db13b429a47478b6a366239cc2df1ad11cb6068871c8c6b1aa43568b14840b011c10242b9857218d439645678d2e2dfa287c5670a1e101c1ff83f91ce9159e2b387390826102c73e47399fc2106473845678ace3f8a030c6950d461a6c0304703857608ca2f2c6170bc91abe0978f288cf3191c5174677845208422f2c6bb07c21792321c6ab0e71184e2a684e28b5b16c43a845998d5624322bfc0f9143915f630b82251f25159e45c8ff08acb188c46445139b5e12942d64501995a32d43278cb289f31b0c28844f79a9a0444855429386ea0214811829286870d1c1a182b90ccd13b62768527134113b6276852b0a6e2ff2276c9850a3a261a25bc6af0cf22ffc4d1852918b512662f089028917144407081ce88f70b441b282ec88e30c4c18a82bb10fd116e52282f088a71a9425a84b7206221e426b82f4858f0b54163443f87020b743a7443795021bfa216c5210af618ea211c5ef1afd0d8e21189d506c6274a211c36d06ce27d2210c37506d2296a1f8c05b10710fbe3558d14879339d42248e7287872ac478e437b876e41ba1afc013004a0482195c0d101410c7e5488468855b11ec3f1423b815a02d40fa419b81ce33da0ccc2d50fae22320c3c715043a1742096c0d100820272005c5710332066c0058187025a10b464e854318f504b62b881990016061c3a384db0ad604b464689251246329c2a289cf1862121c0bd823b1de203dc5968899223a23cc743412d833615c40cc800b030e190c3a38c4509b615ac28b85510a8632046088487055a42ac0968b0e855b3204608848713662d74156831f161d0ab617982f705b6052488e823b11e9061e62c85431875002e0cc84db0ae215ac28b800b1886316462484b10aa215ec4cf818716a213dc278879f1ad5061e4cf90ab06662bf2005c56b033606640058c19085a30c42a88c1f132a15ec381412d8d5a0dcc3ee400b8ad606640cd832b030e1d1c28b800b1922)) (q (ReplayFast.packedGroup 6 0x15545e383ad10a6241413287d106060e7a46ecd5d1a3a18341ea8555178e241413286870ffb1184377413b9aba347402585b10062183446e813b0a16334c25987ed1baa0e2449f868701ae034c061450b8d8a0f743aa855f0f1e16ec1f588f90a1504ee6ae8d1d00961b14018860d0ffa08a4482897519a604ec01549759a3a3574025860d07ba1d541f5875d0d0e023c2c548dd9aba347402583d507a225d42af801d11ba447413248dd8062357468e804b07a21ba42d8860d0d8a179e3e8826f0bce237418a497580621ba409f874f108e0e244ba49c58dca4082483c37301fa190a1b1c363120e0da41ba8a488037006c045433796460cdc4e24515896614524bac031128307a405f493f8062183474f80be92732cec19b89ea922f0b741c088af0f8a063448b44e38d4e1bb427149358b321fb2495c6a5060e1452319c0150c65246e18a82d5028e038417948bb823a22ea488c5711222138c27083cf0f4124462b884b50b321e841eb84e88b030b742c08358920f0dbc1b148f98bfa13e4477c1430b1523a66e684e291c3127c34348dd8d42141c66344e7840a139a262c311098a0c5246ac2dd0702337445748cd874e0d7c0a087b08527192c14948bb821600aa19ec2e1067913161c48146865f0cbc22842ed895a03f417684c4916f1ba435348a986760ca459b48a7895a0dd4321488d89721ffa2bfc0e30241025604a8bf08a6f14dc2bf47bb838a1eec0f848898a82222232ec65d017d21f647482808633063418c487b90f62b3c199897490f70cb419c894e90ef0ca419f8960889b0c9c5a4444b89661ffa223c11521550f0e059904e80330f0c0aa80190896111c2268de890df305c0d9486d9d2a055479748698a562fca431c11b034909ce35086a504e5217e1af82f4864b0dcc1ba8a2a801b003419247b1801a1ec2039c00d00e5021e006808690a3003449a400b801a002a102c00d04091e8600687a0908f00344464453801a114a06cc00d01b121160068ade908700344a0480f801a28920c3c00d030d0a2e006828a833700340cd47ff801a22da3fec00d1aa51fde0068c148fe700344774199801a066232cc00d0cb11bee00686fa88bf003422f428f801a0a3a3f6c00d19851c5600687148f130034665476b801a3532136c00d04d91d7e0068bca858f003416346f1801a1bc23adc00d17651cee0068ab88e3f00343c446e9801a24fa33ec00d0e7518ce006863287cf00341f34625801a1c7a2f5c00d206116960069032817f003405f402b801a00aa2ccc00d2035160600d83128af32944341452585aa0dea28ec4af01f60bb46a744eb8b72338a263c5370b31120e19f8974812b02545ff4435804a1ba21e4c6df18310b4e1ed87fd09cd0b360518561008621e20d6c337132902ee3538089801a022205cc5250ebd02be21a867880b70f3c8624059845228fa02bc0e1028d01562f5814680330f246f3400d80b2003400c805505ee116c2a682d280ab015402c86c1003227dc453405580b21b543f6801980b2006400682f1098e15e4434845b05ee02e4057816f0c4a155c45081f0803301642638579144e1daa006c0590fe6003402b80550a8e006202ac057001a1fcc02c805504ee24e400c40558176016416684c70af21fcc5ce80b9015e016c02a88d50b921bbc28781f10b0206b453f8556859b015c3f9892b0fed02ee3f988a700af003402c90b710fa1b0450d80570a8e147416688a880af016443e84c709061daa00cc86f064e1ffa006c00d00b2169405787f30172015c00c80550176057c08d81f10db21b5434b867c8177169402c854d0fe62e7438880b9015e07c200cc7f3101d00362d284eb0fe602ec02c8019001a1dac50d86d50d2e079c08f88f68b4b1694275875a8b4b169402c86d50fdb2e743e1c5a70ddd16962d287f30176006400686990f860bca2d2c4eb0fe601643b588430a3a0b3436088a6859b016436985c90daa00343f98019024a1fb416685a51429210e3fb833310a120ae1fe8f888fe701644fb90b30eb734a402c467d8b921ea22efc5af0bbd160e25686428a6708745b942d38176006400681e705a5120e2bc875a85a707ac09042cd80b601544708eed1dd60ff46fe4059817602bc02d805900aa120c45d8533120e28543f38845073e0b343f98487119a15c42ba8583121e23742e4882b0a1e15540b7886911c20bcc07e885e859b120c50a805500b21f9c2998907117602bc02b848509522f5422c867d0ae215d42c1846111f2237441584af0d5614b42cd879d0eee1dfc07a80fd02ea217c31087490aaa23144b990af05e6244448d884710ee108416682d28fe728bc02c80551eee1fbe1228e5e8a67120c45d805b00aa285442185a70b52143a28ec1e70175120e19f80bb00320034241851d0a661fcc19a87ef21561f0e0f381208a6702ec0f5851d8906016429985550a3a2a1c12a82451ef114ce407832910f60cd402c897310c5120e54d853309061ffc3f983351a4a1f0c3f7448389061dac1948115215621ba241c545090621b2299c9f71536016c02b87ff0a661fca54dca9b13ee203a54dc80f09d61dac1948115215621ea54bc251048a3d22543c05500b2390c11f8e6094ff0bcc434c05b00ae21a23e1cb9d00b2015c2b387c294db34ac74947f386521fca50acb9d0ddd1fce43b833f0fe5) (ReplayFast.packedGroup 6 0x1fea021c8ab1002149c3fc400d91020c041ea85710ade368c021800d1d7e026c0698a91212d180630087308a471acc2918730820b0c044408751020a044c38a4a299452345a345c301022a1a2a51bc6a109c928a610f800c830f0a7410e880f0222040c0c383d11451203e10e82f5101e1a8c6fd480f843a0a7417a880f0d4632e251ac38f000928be054829e94571e242f5867c932f265c2938982926324c4293892e8d171a2c1794a298e760bc2513c6090ba5286e1f589f98abe073a450caeb09122bd2394c8a10e520f4c08b49e790be0b5c83a90af1aca08842bf492b87a61cea40ac1c302891fce1c882070e5d1f3e277826d17e91c4e3e782988ceb123c33a46798c9e19e210dc713030e1744351821a83a316c40e847cb8d3224aa33ec7890cf9135e1b38a2689371b8c81041f9893607e21d8c3b109ad1e262da8a1a86a70d4c40a4305860a1f2a0d7c4b5035d1d7e03f87f2885b1b7c21646898dca1e22300c6890c010e9e16a83a6854f357430440cd854e0332297d0c91b251416297850488a72dd42294187853a061a2efc6b70bbd045e3af81168a5f2c2c29785391511277e02486ea9367360c67d814892df25bc1ba836713f125be52b836913bd218e2d887ea8237046c43188ec917f3fbc7fd83fd1d311a3e36186a30d1e1cea35ac0b713650b2e165860a8d1f0fac305454f822a06942a7468b8d4a06bc16c88bb117e1cea263c7310d1a1ad44b58b57098e27ca29bc3030dc21a2c34786dd13f22e6429b896e8cdf12d445d466d8cda19ba301c0170c062b241b38a3890bf086442f49d1945227441b389e681f703ec4b547bf85e62dcc09085c710a9072e4ed80c282530dd452e40ef81de072c09482f28b2316443df496398f2299208bc2f105ee045c39d48fb867623ea411c82312c5217e16c885e94530dd41b48a2891bb237414c4805914a0a7c04988049413034414d43c98792282475d8a7493d316c43fb480787a60b6445d41bf837e201c738840d1cf9187e39d861b91760bca181c61b00b20c0c30f8329168d275e6778396915322a4613864514e122a6320864914dd0c9619289d706e227a2181c30300b2187c45442ed86e60bb2513c37506e2279a265c2d109951bc60f486f0944b16c4018860d19a6172c6cb82290331286e1e885ca93ef251414c49ed90aa04824eec5b110a60eb46cb49498d4611c247ec4bb10c106661e981988fef0f542e547c98b3213823c1c5b50b951b464e386451291194e51a836706ea2b1c00b89ec8c630dc41b2837314aa005c4ee460386e20d94329801714b1016602c861b0c3e30ba2f3c6671a59073634a86a30d361a8423880e1028e02f40e688fc893f1ac4551425382c626ba0ccc5b107b624d206dc7c909510166306868700b2066406d849b0ad6094c3648009093e0274301860d19a600c461185990bce1e842a746038ad6094c018860d1846166466986e90fa2139e53581b081b7183406d868684a700441ed84e70c61036e02c849b0d920024528819904a6036a273c60d19a600c42e586a10d361a542734253893e183466980310d8a357468e85b10096276c30180bf04a6365c1148599044624d406187f684a712cc2a0825283331b2400480590c1a06643f180db0c1a1d546118d5d0b621b441d68d130c223084343878305350666364800900b2036c0188d5d1a3a012c4fb802707a20ec41d78a4b0ac206644828a15818600124fbc5b10c1a1f8c368498d8dc616cc1374975928a30241ae493f828211c2340cc090d0123f62db822f10b50e3609e838d0115196e19a8b228c071b1432d822b0c0523e6132885502e9218636388608da3172c36885cc91bb348c14d489b8dfe42ac08585ea8fb3099449147a3866a28da318c0310c1a174c2e683db0e29179e19f85e68c2b447441f85d28bcf185430f898c8a170f543d187f088ff17ac2da82c680b3016406d4317920a05d2181c0310c1a0366340868701b20e7a0fdc545113507462da88fc827727d43934137893a02fa06dc61f184901663648009006218343628d5d1a3a16c40258059026e04ec2ae8c6b01b6334c6cb8229120a099449a40db80b21b240048d5d1a3a04dc09d8c6b0aba036c02580310c1a1d54847908904ca066452f413b809616c436280310c1a04ec6698d970dd208a449a802b0b321e845cf81828277012c2d886c50062183472e83dd0aaa2f1c1d68853120a099431881fb02e904de36480db001207cc6ae8d1d00960f4401886c50c1a16c402c8d97045200ac36483d5178e1554482826510aa1f640ba40598d92036c6ae8d1d009616c4018860d00b204dc2858cd3096635843f68dd51866325209bc60d0d8a357468e804b006204fc09b8cd30966151439f86e90dce07443a74137827e1b2402c860d0b62036c6ae8d1d009639743ba83dd0eaa17ec3c783eb1a2611fc11584f9176e33243ac8223038e189414d405981b6357468e804b00620f541e886e900b2157c00e81370dca37541328c33062d04de2d886c5006218342f340598c1a1a1c0188d5d1a3a16c4306804b07a21ba43a789db08c6030c03980d900b1036e6ae8d1d009616c436285d505f200c4306813b11ba0c0c6698d970452241449a802b0c6e161c6c08dd50376036c134906f061206e409b815c860723746ae8d1d00961b1430683dd0eaa))) (q (q (ReplayFast.packedGroup 6 0x1c4a12dc30304b50e667c583fd1f1d012601686c9010e0e6417b86eb009218221ccc087005a217c44089e705021b2431485b10ab613b41328a7f0682172411083c920420e7c1958391123e05ec54483990d9218a42ad84ed04ca27b42f8871910ed0f261e4839e86fb02cc1be43c9810e00b444089e70d9218a42d8855b09da099453f87ba8733057c122832910463ae21bec0bd03e10d4e1b4893a825b24141a94087810e04b41a9c16d05ed04b64828087825a021c17b802d06061b240f5816f178e3a541288f66825b0e7c04382f106a600b436481eb178e0bdc0b781e90d461a6434f86a520ea1bfc40f8629030e04b4681803d08be275c116418785ee044417882d920ea1bfc4534087805a0c0c3648187010e07ac5e38e9504aa3f3a150c4a112da28aa043c18703d207ac0438a6f005a1b245e382650442087404d85c90dde0df415282a086fb0c0c2878d8f04b722a435486cd07921f32043c187005a1b240f58bc704ca088410e81e9013618a42e4821921560b543628a55010e058c18a852521161bbc2f78a8904b60a86234857684b707ac1be82550e3205547e64187805a1b24756402d805a061c5b9402d830e0a84016855b09da0d04299822113ce2a6c0d082650732057c43682ef0242009c073825b2042423c217806903ae168c616442f8b621f441cf8391123e077212dc4ed0ab6336c837825b00c6394c539825f170d0e664c989cd129625c430e8896868326cc16a8a70805b07ac48282a10aaa2f1c11082190732061c299814f05ce07a404d87e714862e3460482f90682140466d82b1085e3b3c74b80630e1600b2521ca43073d295612990aa948715545e3826504121b142928c310c22036c031491b99b62136837850e8dbb0b54362831107120b54362891a830f061c36e87c38e820bda36ec905030f1f0c17b81870dd60124461418785421f0c17882d90d321a7c35282f720ea1bfc36e8a5502222c2c0f58bc7144e061c01e887d0ed60f442b0820314e6278c5468a9f1506296c1b4884c830f0bdc0889075030e340c14c809d016620624ebc2a5148609444eb4b0b8f862c1e0b782f693af2b2411c89d695630bdc55886eb0092289a558c2f105b20bdc83a86ff022207ac25088a7944e061c1e8803d0ed51f0e150821d187a229c4f386290ab613b413285b114fe26cc55882210b921f0a558d04519b5229e150821d187a18a436e81eb178e1554537821d0b922ac44538afd85e605d416d81d90299229e13280f505de2bd42878c0f140e30144538a7295eb17c41bd4ab184ca42ac16a86c50fa203d425589c1115e14942878a07180a1b845c34a6f83d6336a38cc2550e311f0e2ad86290b621f0c0af89ce8f87156c276826501ea048442a85f10a1e303c5038c0514de2e1a150cab105422bd436c86d30d261f0c13b4af595620a84369869905e605bc36c4aef848a3e92558ca9b120a2ac2150c04f0c46197c1504acd84aa09441228f4085430e7c17882d90dfe08c422d82f706a62b7c2ab86eb002a012402080690b562a441508acd04722b2256fc2f702de116a566ce271c66377470f8e2b1c4a177406049d79c5238cc3178e2081df03bc720491f857e275a150c251048a3d3479f862f1e85055660c891f183d013e311804e81df38ec1fb8e3c806700cc733862f1c95013e2e4821d04422b344f3839f150e07140778d7715a61b54349865f0f760e5c81086ef208a0a8415880a30b3a143c1a5804f132a05840aa8f30809f3a5c7098159009d2b4e2ab81ed0b4e026c568c0c30ddd013e6f78e131c3a3a447428e9b018e013a567c245105720ac20784031f0d20ae4158f8c959b08641cf8c8f159a2b3c32f834b04aa09147bf4acf8cbe0d2c6688e66959b08641cf8c8f15a2087411081e90136030c37781eb0b8a17245678acd14910d3e7b5834f1ee9292656881eb215e0bcc25386a50e7629241588255048a26ac2078f7295a342dc16a86c103c12b3e1cf821d044207a404d80c30dde422c10c8c8f03d617142e48197159b05bc1824a899ca63a5c3178e88860b336c544419783b20e7c0f5814f05ce42bc17984a701de1a9439d830514920e5c44982a105622b340cb80c7159e08fc72c83f71cb52b3e7018e151c7a013c7224acd9bbe08fc6f1434b869630ba564ced51c7d07be74581591c1906fe0df81ee958f055453b8ac5881e0ff47904ac381860e7a55cc04900960bda0cbce5f1c3639440cb8dfc9563116c0b882f695471eec1cf483590ba20d2550d00f1f6618bc7ff49bf844e067c1fb81b88a7726fc29d8521136126fe4df852918fd23ce250901111e63a2a54dc721223a0bda336c66d201a3f3c33890028fe3002c17987210b921fc42508a898562143a471c8e319492a1e37f82d50d820e1c1c488851235052e0ed814a94ff42ac1d386c510a929d62438c5491c7238c64d467b860a0bca0dec1bd0cf529c617882f3008e414a2fbc5f7062929be25686e094bb002c6388c970c851b8637083690c85296652c8c0b1802146460d4a5994b232ec28d8c7c94b32f9c6334a55987a061c67a4a5182de42aa524c4a1056211641df4a3f8b92201c1784a39856205ec287801917ed277e614861d195d22ae37282d720ea42bc2e284d10d4d2206462821d1003277c17b441f89120f1c20f47f98bd2323a069c7150dd2) (ReplayFast.packedGroup 6 0x235c2bb416183d207641cf8b750b8a19641f3835c811b02340b0802d100221e20b0c08d005a1ccc0b0808d05ee044417882d905b600b43148b7510f209b4468841a82c3023456f40e384723912046c08d01c607bc01681610ab615fc3f990af0dee342424d84f283df038c046876f005a07a40ec83ed04f202fa0b0d0af04ee126c68486f681c7023407181610ab613b42bf87f30731058607186290442086404682d70ede00b43b5844904f2106a071c08d215e17142e48221043a086401686e30c4625d41c1842f068215fc09089ed004e038c367806916620e144a685370a1e11745d5899502b3143c1cc816102b20c9c0f78e051c2619c45a344f3896e0e6222ec469132a00645f88bf30a3e0e62217c02d011a188c1c182790ede106e0f481d9017d0e0e3978d2d0706199a046c41b005a14cc10c808d07db1bdc2d986e307da11743ba434586ba0d1403f80888837106c759821d043200b42d98629085e13b4279808d06b913ce2f78398885f106c7598221043a08640168b750c5207640f5876b085e2f1c177844906b60e62224c6e307da34b41dd8530883700b41cf81c5083642dc36a86950d7a0e5c31e82b706b9106e1cf802d16ea086410e82210b8a0e6c569885106b909367f68fe9083639da016c449005a13ca120c24d122638b41208f54849b3de41268f46880738b47b184031ebd13ce40088c2805b112488e802c895b007c1d3402d89e612b4343802c89e7112425684f30db213b413290830a6d13ce224855b0aae1b4c2d38ce8895b00b422484f30c4e0e7c27684ac8a6f411431f44f3889213cc01645239c1e3f22279c6270ab51126096844916e61124279847985e61a64369847889e70e7c016844903d205bc36c81eb09e61d8c3f344f3978e09946ae86870dde118464a44c796b60362251c06308ad116622c84a2889304b422484c70dfe0bc4352869f0d3207ac1cf8bc70aaa207c1cc442fa15610ba263c44903d615545e3802d073e12b61cc81ff0c42323a23cd0ab03d6155457e445b8d4e16d41024457916a228c4418837103a11e445644498c4e00b2019c23f048a00ca1a7cac904aa0d3a1e4c3c91c820ffc71e43c9880e10647c64399873208fc1228e608733390c12a8f7884b70e6472141dd83ba0bfc17d8f1483bb1ecc7c0414b9c863e3c2018f9681df0ac41df4065920a1f0a016c02d0f862414016404f951e321465e8c70808320ac077402d8082013c22d86ff005a019440082f715621bac00a884d0891013e016806514f2010402786d904b61b640ee89c9135a269425686b3065228743bc8964809f052c020802d00ca29e4306804f0c5208742e2826520422a9453f819793ce065c659414b805a019453c804102961b6410e825b1ba21b644f3896f03ba27244d689bb030e148a12dc30313bd07761a0886c832f25bc39184c6830f271c3248946829700b40a5821d00ca010453c82650c52171453f84490c1a0d044f3896f030e057c4e489c7135a26944dd8965128e14dc35d86491805061e2e482210242009c48d414b80ca010401686d506821a6435e82f3008e048444085c9004e336c48d894d063e28e44c74065805a065c12d81eb14b2019437f82f105ee41d435182d9022200f40a583c907e2173a0a5c02d20ea25bc37f82f701ea18340c38aa50e46052c6428c71095a29720a5cd7b0e61019612d8041005a052c03281d9085e0bbc08182a10892018c0ee806180c229042e54449968a0ca461441dd8b622964132806306f617fc2fc85cb075a0772032c14b005a296402090ab0206112415080651482018c6154449a156040c07a802d05aa052c0208a5904ca065c36282a10fa20dec25589c100c615a45028c0111521b845c1442f99fa05d20a5c39f0082096c31485c9005a29bc0a5867b02e9052e52c82650296143c615425b808200b436c845b178a17240f583051855065e10e825a80cb01946154041805a065c2ab834108921bfc40082f105ee1a7c3758015008240842d58361085e0c9c4e54449889208841cf819715a511260cb8880885f259400c8b4e8793181c11881b4832f065c583425b85e21a8c34c869f20ea0f220cbcead04b61724756819704b71b4c34c816f05e5065e0168c2b1d5a1714110821d19ae29441cf8b8d211607a40b7809b01861bbc524819682a311bc0bd414b85de2bd2043c391073d00b60438a9b0059019615881d680930f7425083ad00c500b6043885f005a1b2427683030ab6012403286ff10020ba41188b9680cb021c42f802d0d9213b4181855b00923a541328221043a01942e3842f04b6052c8108f2f0eea34241ee80a31ffa3bdc1d68ecd02a2411480180630892260a12dc7610d9213b42ad830309e63ec422b825a89e7081c279445788ae23ac031445788ae036c7fe85a38c5e4032217c049005a1b24043855b09da0994181857f14fe0a0432f8a411f6240341a5862f00c6115c7fe4065844200b4364808709da0c0c2ad804904ca10bc2d1902110ee3fb474a840f00ca400a2d1c02d044210bc364808709da0c0c2ad804910ee3fb474a81d7081e400c250878920dd10be024802d0d92021c2ad84ed04ca0c0c85582d50242009c07387d1085d15fe85589d90afe22ba292c027002a0482217c65f00d240340eb834a87931744377829f008a119438e87090166)) (q (ReplayFast.packedGroup 6 0xaa144ce5f1bd60a2472842cd90e637f2154c24d0552104c2058e8e855339ec20c8fea84ef1a8435186950b6a0bd4838848a82371bbc230868710b21a0a051c69907d6243c28a404983a21742003c0a30092001c17b81df2239028e0248007021a1c82024c00703ce001c0ef80490e52155a024c00700921b5434986990e1a0bca024c277000e028c024857503ce0f4452781168093001c0ef811b09da099402482a92155012600380a3023609dc18283410096077c27682650f6a0124847814905990d0605180070236423c0ef84ed060a09dc37f814903ce2ae402482cd90ee12841664305800e028c2e482f703be079c05c82650e190b3616689928147001c46981df09da028c855826505531c3400340a3800e234c0f38bc704ca40bc0608007118a055c08b82a911a6079c5e38015136609dc28782a503ce078c04f80a300320cfc4798c54859b303c5a482790d5d0aa600381e7000e234c5e3826504ee40bc250424d849a0aa4206840f1d290aa67458415200509e66168bf9091a307213bc00703be09e431387290da609dc34987b484f3002400342358c4e00220f7c65709d507362db85d0834b26444c1848d131500b64f8811d1089001e016800b1536001a0accab900fe0ebc30f40a38b0e023c59d9000811f08d44de84891331001e04780070e660bdc0168b75147e21e2047c007005a1d9c047804b09be42ac85782f3094e24aa047c0070dee028c01680070dc61eac379800b011e056400586e30f56157405c8d5d018e07ba0acc627014700b40518159009608740d2415982b21bdc00341598b9200b400580a3000e1b8c0ac81a90f56157405c83988353081c2118d2c82b3028c10e802d001626cc00386e31d02021c31182cd0dde15ac25082b103521b54182906b02aa07341be866702b1073649e896113061e5449741a9800e00b4051821d0c4616cc0ab82190442187c229800b0dc61bbc2b582b1077e109c74080871366145c26d84a1008206a447a81cd04f212341938b4684f30c9c5a141cd864e2cfa0d4c9911306262c4c38db91311028e003802d01462dd41e9889a814700b400380a30dee0b54371862908a61f42051c2d521561b8c85b86c109a21612003c02d0146001c178856b16f903be40f839e800f0d040038157005a0e140518341005a15ac07781a8818321dc060899281df25342b58ad1073d036e53b8ac501b5001e01680a30ad642ac08580ef005a42ac08582d5000e028c2b5800b0dde357434980c7098905764e4801918a1001e1a0802d000e012c0ae81a582ae0e0a0aec007005a028c2b590ab021603be2e483d30bd61bbc018812a800f00b4051856b068206a408580070f5212d407785eb02af1dbc01e40ef8f521a742b5839f0712163c8108512818321dc2264007800e00b4051854d018221ac06382b101bf197c0df834b169a2bbc74e40c78ec60e7a060c5ab0145001e01680a30a9a0d042b581a9129a042c08e800b0b5603044d98219010e1d3437781a1007a064448a9143033e089c099815d000e06140c9861f0b42439401b80c702ae037c15481fd07421be2060c6290dde175436e819f044e04cc06085f50371028e01680a305e20bdc1a086ff20ea00f440380a31185036e43a8e0a814700b400580db0aba02e413283410146012c377821907a6137c30f90ab215e00f2051c0ef014600b400580db0aba35740e640ef814600b400580db0aba02e413286f30682023c31085c9034a042c07780690bd6143c1a240ef805a002c06d855d0172099405186ef0b92069426a85c50c4209e407741ef8562161c287815514d9036e05180db0f09023e047853681b700b406d86d30d321a5417984dd0b95036e31380a381b600b40f780a3068218a40e6804b1482086428583d30942187c03183458ede115a0e6c00b034a047410c81cd0f060d120e6c1cd0b9507be06d80a3005a1b5434c8697216e1b643f8800b03dd036e01683410432088406d84d909ba0f4c3a690ab007a187a06dc0a3005a002c2ae82b119b6036c46481bf03dd0d1612c861e83df26541938b4a81b7002c36788ab073e07141be8a87072d028e01683450682028c02582190b920f4c1ea80db0c3e1dbc83784a2817307bc05c40a38b62172c1a28341043200b40d2811d07da028c1778bc50016336c1e783f70a1e02e41cc43f7854a285457a43eda18a0c042cc43cf8b6217d42f9850f0172099435385990ede0c0422b438580960e0e10c835d87a6187a1a2c02d001633542ae4041808208fc5678e5b13560fdc72c4341805a0874178869f0f5600b410e82f10d321a7c352907500160a641be881884f343140bd4235890e123c4cd4035806a08fc3f740359dc63adc7bb80351e71036e25088eb08c2036c1e78a4f046a186a0f7cc6b0a7506960d284e4839315c423641619c7a0fe471d412d825a39042098f88825b10642058e3a805b00b454d812d005902361238f9c805b0584016808d03921bfc371907503dd07260b0808d005a1b8c0e490ab215e07be1cf81c50a6e294c1cb41c982c2023401686e306be011c090801f073e071429b86830cae302432c81ed0aae13ca0b0c08d02c211e40818111005a07a40ec81c916ea19620e4c34500fa022451581c882c300b4046876702c21bfc17882f720ea0b6408884a70ed607a40f581d90cb2) (ReplayFast.packedGroup 6 0x1a9c35f80c0807b055c01681170b6a005401480070b4a029485986bf1016188c81786a71a7612841cf81d503c60e141cd809f01b20bdc2e4803d0c7a0ed46968033010d0366386802c814b055c0168117002a009c00385a50e52077c05280c18abe030431482a114560932052c0270d86286a043cc530032272a01ec6990d4a239a016c02d0d3e0bc410e80d9005b00b41cf81eb000e00f436382d513b242ac37f8087062a07fc64785b10fd627b2043c00703d61bfc16a8a711112171c3fd403d805a001c01e81eb073e07b40ed83850dde098c2d485a70b3a1a0c37d850c807b029410e80a5005a001c2a38157073e07b401e82f3010e117c110868f01bf18a43f3403d805a07ac0f68157014a001c1778047010e408410c830501be342425285470c521bdc023803c81bf0d74444403d8a8e18a4444803d01bd029605282f7005a07ac377888109be086a052c2f105b21a8c34c86a505ee41d401680070a8e055c0f5839f01de0e6c052894d03da10ac0f88889204221e42e790810c1a18a42f684a5023600cc090411b805a001c44481eb0066046a090ca6902b9046e2348aa5000e00b42a38196805b00b434f82f1043a036634f82f3129a2b0a035c6ed0dc600146ea8150805b001c01690b30d7e0eac369806b2156276416a835f13da29c466687f9062901ae003802d0d7e1b4c1d590b300d61724400406b805a001c85982590b4a1afc36988c30b8a1a9c16b8aa2805b01ac37f821d005900c62848340805b001c03589d921561bfc01680310d8e0b5454083a10966042c180845a806301ac85580f5000e1b1c16a89d90dfe00b406c86ef0de60e7c1c08389070e181441783e31086357431084610f7e19fc2c58973027e17f45bc8921124a00c446f884b105a223c32283690c01036603582d513b242ac37f802d000e218c2d882190ebe0c14527850900fa01e405680b70062213c332846920ae172446080d90a0a242c20c8e6510e237b206cc03100fa19b4174891880d700b40c882590242046c0cd83b5039e0e7c0e280d90df61a0c83888d7026e0aec1f384850c1a01ac54e803319662ea43ea84750b360ca45b341cf893a034423441bf892610844fd419b805a0644090811b1ab900ce019834e8323048401682590322336c0cd82f30d4607c431485ca8337066c1da903d08d208744a6419b8c52096417886a303e2172a0c8c2590242001c1f582bf024201ac003819b0d8606420cdc2f103e2289a090c06b000e04841cf419185de169422d86a7020603842af81d0824307140c882f30d4a1a6416d812113f1064683982048243162c104406b8de600b6003802d0dfe42ac4ec82d50d8e01ac85983ab119227b453883150bd2031a035c007005a1b1c16a806b076e41c4003819b094200b437f90ab13b201ac09082d50d8e0edc0c88973020607fc419802b09f623042fa824c83230b544f68a710bed048616a87470ff501ae01689d921561bfc0038191150204840cd84a1005a1bfc0038191150242ac314806b021611fc10e8b7506890646016800713b242ac0c8800b1245064609082d510c50486090801f072d00d601a8251048a3d12016c02d000e0eac49140a38aee1d9a035c1bf0552018a01ec06b024100d671582391c8100b60cd803d05ee0ee401e82f7010e001c01e82f30d460bdc0cd802d215e0b6c16c86a50d32028c110821d02ae1cec1f583cf0b92215c697814f09421a3c15c8041032200d46178bfb091a307a01ac2e7006a0a241228a208147001c2af81cf07d622041108157005500f60cd802d007a028c08883b90c52001c83a82f1094e1a9434c86a30e76173c1d68276814718a41af82310fcd00f601680070146040c088829705de0fb43b7821d00790fb62d287fe852f044483a82f105b20fb43b5807d00f20a5c01e43ed85e21a9400386c307d609de82b80a50a21028e00386c3005a157c00e8d09118a16c40ab885513da169402381cf04ee17d41cc402d833600b417b821d01450f3e1f5860681470bcc16d82f702ae028c3148cd30bd5028e17982db05ee001c00585eb073e2054051402d80162ddc1e782ef05b21a64085800b0336001c45d83ed0c520fc41d6802c87e318a408584b3039e137401643ed8d461a6425983eb039e137442b887902f50f3e178821d05e2042c08e80070336055c22583b98c522e343f3419b833634cc00343a18abe29c40e889ec872f0b542af88cc857f0bdc17982db0bd5082610282f30d4a1a6489e4205814a415c28641f195720fc20cdc0070336002c0f889d905aa1b1c3848d5d086d07c60cd839f038a07c41cb82bf0c721a0a0f8c39f0ede1bc20cdc39f038a001c0f880ad0336157c10290ab13b20b543fd810b0e2908161be839f038a0e5c0cd855f215e136c377419b873e07140f880ad000e082437f90ab13b20b54363819b20aa050418484b31caa08141dc873483371b1c18a81ff0f62066c1db883320e108261cf81c506fa08241cb4385814a33ec0a24209873e18e483a8687041217241cc80c1025b0e1411f812c870b0e141d0841308323efa1d0ce5f081639621c2c5231cc10e0e32f834b169a4032174cffd0b463ec2154c4dd1a1109de2e782e904ed093603186510552093420e8411082e39d20ebc1d710ba101441a43418dc616e40674305843216c4067c0cf111a)))) (q (q (q (ReplayFast.packedGroup 6 0x161c6c08aa9152a2a82131c26308ad01260ec8d6704fe0e7c0f48c9500921c5c0f282db0ddd012668e81cd0ba2323c3508d2102c6139201cc0170d920a0c140829f0532005c1808325057e1b2401c801d1a3601243968a2680931bf41fd8db305c61a0c002904480730a7c01c851703d62f1c1cd813f00910a0600b86c905020a0e0f383a085031b241928301002e0a0415f86a90506337c43385050e1e0b4468c834c85070db400b428185ba0e043e288af07520a0400e874f178d0a060f584ed0d8e0c62008c573002204644374273866a2c9a120ce8b04a23d8a0e0c6e505ba0e046b681c10d2a1fea0e0c2dd07021f141d4801a8333070c0454183907e02862d88d8103ca066405080d0802f005c15f8396802f005c2d88183053e1cb42e84183802e34743648a27002e0d740e0824107b60f4c68e8325060216c448b8723057e0d0455286c50606076413986e906aa063c06887a1005616640c1427384fe1cc435988f084830afc3c9420d8dde1bf40f241c1864a005c15f8301122e0d0468e8aa506061b24391817d0782289a0bec6a907ea1cc4221868d02e7130c19a8b0881a30b7c33b40a18d8a10941d4828102fa21f410688311d1a141c139401786020c9436480a101a2002400b82991ae218a45ed85cd18460b8c42d40178d9203440048301002d0346180832501a205b668d8299073e0d640e682e281a30afc3c9816d064a076405081eb04fe0c045528325057e0c0c68d80d082db0afc1808d67064a02840f5839f03d232541418173048207040b68a370ba109060f286ef05b60734647824085b7134c2e184df01fe05d20b9c16b02e6079437784cd09b21df423842838d261a5418586ef0ba2137c38b84d902e909fe25985450d8e04fc37341f186fa18e40f8424f86fa09fa101cb3502fe12cc2a0884910c2047a050c6c90142080c1db880484070c0436480a10012005e552835d002e0afc18186a903be1c8c19b87cd0fa615241f98017069e180a050c301064a028414c83fb02d30e7c094c38105c5034639183cd0252135c39840a18d920c9468d83850d920c9468d835d01a2155405086c9064a346c1ae80d10aaa080c2e886a10d361a8c34a8471073e0fa40b4824084070c0436483251a360d740688555057e22640e08175073e0fa412040d186ba0c0419280d104060a6416d83fb06fa0a0a094c129049d080e364832506020d740688203070b18a41808aa5057e0c0c1cf842506561c8c1a08287049f127c39842038d920c94180835d01a20b6c2af80a1857e048c18083fb05020284101824f1dba092c77342db87f615dc5be8cbe8383276c16d40d185ba0e044578d31053e1d3c06881c086830d044e8436997b60b8c1884301864a16cc1c286e310f20f4c5ba83db0dd21fec1ae8369057e0cd418043b7801218a21b4c3690dc60c9443c83850b660f4c5ba83db0fda134c37743698b6621e439986c9070a18a44148347128a0c9437183d316ea0f6c37487fb06ba0da441f855d04810da60ec8368866f208419b43a183be00721cdc517003a2f1c44c8dc6831b1f144578945031a022a1c2c2bf070a0e5e0ef8792870b1b8c1c286ee86d318e40f48368870b0d742bb4375926214fc2958a0086df265c29f886886db0afc0f58951066a3a9a1b4c6590d050d7615f81eb0f250d66396829e868b0ca41a2434f869e0d941b886910c62295c33c8a4c869f2c9c1a783590cf2194a1acca2d06ce2b021a7c89514650d1619a8abe864b0cd415f8b24860b0c14192434186e60dc44f243058a7e0c141b98371124d0c1649b837512510c063f085391b890bc64c28c0d0a5626420dac5c3036a1c52174c2290cee34dc5dd813d0e6d0b6e57b87168143028441d8578857f1bfc15f42d986760cfc4c0412985b204a44fe42d986ce0da44f242d7986a021454640bb8dc602ea0c3c6d10c82061a0dac0b5015a02dc4128db10369082e1058715016e08ba166c01f004612f2162c5b91d690ae63d78beb0f5e0ae2088c103022200aa15fc00711f50aee2478d9e85730b1453142a984622e3470841a9846206a44fa42a187c215f214bc61d169906960d28a830c8e2aaa057c0af0bb50a262ba85c084fb153485b426d84da174213dcd55099109e662f8c6d07c230120d2c64b0c923152047c08f034909de1e988ba84db0ecc44e42638a4e14e4472425983f2026e10d809a8037006c1ac408982d6022a043c089010e00aa11ec88b08cd086e41d895c82af1b7c64e41218242055c53142099aca08243d241578242055a104c0bd04fa08f2102cfb509823b920f8c6690d0506461da9071005206420e8c5170e0e02e20e7c11d0f9102960e881cf014907467ec8e69080e3f6a0e7c41307f239aa0cdc4b91a8d021e61b8086832f02cc33341918b7e31ba0aecc75198a31ca032c065193d055e1b789e282a71b7c5b24151a02209e2090c37506da27fa08dc153059903be47d8be881b3291417940c184da31ba052ce6f07fa3f7204fc27b0bcd021e21c834680cb324c2bd8c82807b329c64e857b191900b61ba83671259001e0328007005a021c01e90aa810f00b4003870d2155001e01681e7005a001c34f82f3007b06ac5614007805a001c10e870d05ed001e0168007007a34cc004403d82ae00b408b85b5002a009c00385a50e5200f485882d7111a) (ReplayFast.packedGroup 6 0x157401e858706ce40041ea805b056a41bc38c8e928113183c11e4019811200645e0832d15e1022600c80890f4e0f9a044c01907da0224859809f0032037405f864914ca0cb451e40dd8a5a14841f440bf817e123c30e832d059227ac0de40bf9072123c3db8bd9085a2f72057c25f1f55027e4d0808980320daa01dc1ff12e900662b287a7003200ec85b86c1069a077c46488d902d607a48598a4b00d217241a8860d018e02240f08567070e1a7c16f852f0dde027c33384110682145c04180af0082121422c8033155a328439187dc815f0d2c0aa8fd5047e3e8a01dc8c9003217242f08a4b223a346c17c80c7017e1f7c0578c17073e0e1c41785e70cce00ec1b08033164e0ccc4e5403ba05e41c4330819f0326439c0c29143122a06e409a815d069618b41e583c503fa037401d40af9192006485b80bf0aae031c2e48a4b223a346c28b860d073e0df4417863d19b60e5c8388d2d063e02ba05fc0c7119217242f08a4b216e447468d85170c1a1b042a1819900d21e6c22883870712441c16f882f0e221bcc0ce86670a6e02be21e804100660d2c6138c1b015e2fda00cc7a7003207541cf838703c602fa00cc019216e05ac1cf83870d820d341a890b306de197c1ba86f507150dd685b88d904b90dbe36086e30bce0e2c2b38d9a849f048c0c58134803342dc46c80190246062c1ba4019a16e23641cf8387071218940618cdb1a361bcc2a1840d0562224c43c824f02f60dbc00c839b04a2092c731436fa16e23641d04089811242da071c36f152e038a1c5c22f086a21fa1bac3750715104635586ad15fe2c9c5808b05160608f4572440f87a20f64374440da16e23242e1840b8d820f6c26783d3116d101632f85011f4a08fc1c043fd847e3f4a1fcc99d06722f221fbca630672252a1f1cbeb067227321c0c65f07010c2e362830a870314047eb404f809e2eb450f8c8503a231c21adc32d14c506361c0818d0d8a2352141c8ff1add01de36283e306b601da0f7c6c503dd006e16e82830f8a0e04362894500350fd6594833313990fc619989cd1be2252a168c2d10a390b6e5848333135105de0bb89b8818b1b540b382d505b603121f6c9b716390fa657f832d17990f9e595832d17d90f5e0a3833912ad0f3e4a9833915a90dae1b5895f06722b821dcc9bd06662c621d4c58704d1051e4bd833315b502f62288763110a0c4c05e8146874f0e9c19c832d12a90e9e56c833312f10d7e1af805780ae323c24a845080af0c4c18888cb00ad0e861cf830904b90e6e7ab82551c5d0e5e6a48625002608bc1c2438b9db609546f943858712050c0454375849609446fb436f952e38ba1a9c6c106a608bc0ccc19906b90d4e01282df06a5097612e8acd141a387a12ec24b0472094471b419d9a36067404f80bd06dd06761be822e81030dd423d8213053e0a64040825d033a1cac1c543758e861d143a584410716067412e8b1a86df0e1c1ae436d8b0e01ba08dc2e1101901be01e8ef48033055459d8ac7003201bc54240db82aa2cec06d8ac7023506be42481ae84030a6c14f820102510d9e2c3803d0942054405c855d20010d763b68dc886a71e6c189434f8b0e00f4805432f8d821a84352832e8233016c3ad83d7023213a21a6c2dd07023aa21a3c99f15960dcc4fd4337866e28ec1b38aca866f0dc41b28a5a847b19d421885de82a305446518a75185907262b8823d03910cae61c8c471726282c1ef8c40864b30e41f08c4a805b00b41a9892686330cd419f8936857b02fc3418387057a2f82185cd3701c21142182c2df054b08a439341ef8bf60a940f7420b8dc6082a079c4bb01e50c0e0548ce501ae11ba180c9d302e905b619d816c838f1cfc0e3827e85e30cf4015401181260042124c2d5003e02d435a824881cf1b1416a83a714e2039c69b83130bde17d42f486f504590bb621980be85b71d8c18a42c58d660cec5ec42a78efe1764533428783aa05fa141c3810b010a0642888d684eb142432e82c484cf0e4c46d4263988a09d4302421b9a16432a106c73d04cd082e2dc87ec84070cd44a741f187120a3a0f2c33510c9074616882ec8383009c47e41b58c460a9a068c5bd01a1016e25a805a83571f944d341838dc61eaa0bfc6c7028212ec373416d866a2b6a078c5b310520d1a069c33515b9028634a86a30622012409c820a802f005c15f8c1280931a8434d8948808717444fb885a80730f6c1e980d2802f005c28b8039008615cc024829f03be079c63581ab0ea501262b980170a2e0c0419286c903be079c29e8c6b03a21d4c1ed83d30212034c37e883f03c9010e180832502da00e400b851706020c943648049008614f463581c101e207c405040f18b62060c2e840a1896618a42e985cd19a60f6c43081b48087012400b82bf064a0c0401c8517014203c44a1837506de021432580430e4615ac18286a902fe060c27480f508fa10a20bfc049002e0afc19283010072145c05080f112860dd41b780850e460cac18186c90d5205fc178865f0c52174c7628ed1078219c422a417f80920c0401c856b043601b410640f1966a05fc4448203023e007c0c140a18ad622bc0ed80f111ee23a46864049864a0c0400b8517007207640f586c91a3609fc15f8049073e10941408263144e274c05042818d920c9413f83030cbe18a42e98561050e)) (q (ReplayFast.packedGroup 6 0x2372051c0290532028c09440c7818e27da027c173009d011610f8045144d04d6611802b043e19f207cc21f008b011414f4097843e025c14f4081805604e419e8c8f0625018e09a826905d60602027c05b0aae12dc03190b7002a18a48448061009e012a037c8c70ab2161c3c9806e80c7048c2ab84b700d242dc3148615009e03e477b8eef1bfe10245a6404f84ca42dc314804f00c6205c29b405b803202041d5817f02ee016c3c8827f027e0fac0f8405b875605fc0bb85b109661b1c0c6820b0fda1ba40a08a9109c6001402d811e831b05fc2d884b3035e0f4c42483eb10ae15bc37686c7073e05745d5822c828305fc1d58177211216c425987ed0dd22e7c0c684dd023e172c0a0811b0eae063e2f786f4831b162407884a10056089c10b801702a105fe1d5817882fb1b1c374893f005505e63148c2319a605dc01581410236211c1174177843e0f6c513408182e602020bac5b7042e17420b9c1d903d20bb20aac33513d5020604080190b0e03dc0aa86c50aba02e46e78a25201605cc2d6801706cd05ce2d88cb70b92085c49a88491079055604080f702aa161c31480b90a16402c02c836682bb282446e41558102157207bc9390079036e59d833313d5020600c86c106a2006c06d87c1216e159446c837d06a6336c158837707121894535829f081a22140208b8114062bac4c580f70101019632f858704d20a44471857b00ca193c64c40db80321b041a890b70a2e159446c837d06a6336c158863d071218941008a6b053e1d9c2d98749081a221426d8055084e036c0208155130e0ccc57341558b2a1e743c6901702ed051e467826682371b1c08d40f382ea071408081f481c70f1c1724019803203cc3c980e282770f3c199832d12ed038e071801980320dac68882ce826f347409f8a2710060f642078727045217d43d84113828e0cb41eb41059556288c1498c5481e707ac00c40e3803207ac07140f185c203ca071c04b0032079c00c8d11216e09f446c80d58b4e02be12786ee81570ccc57c4077985a2aac6448cab176232bc1f080ae809705e459640198096006419a8af08033012c00c8c3080b70e240bf404f835a2bc2025c04f0d96013c29c80590032012c02d82cf0f2610fc2c881c700ee1c8c055873102fa1ac41e08d5d0cb501de027804b00b61e4c0e38019059e10fc09f853900b216cc03b819120e6347c25586a50ace32fc01d81cd0782196c41087cd0eee05ca03bc62100ed034e19d80d280b7013c02d809f866a2caa025c019059e006404f80090096013c29c8059031a035435483cd0d9a1f341a0860507e602ae05587b881ab013c04f80d50a720cd400c8009031a161c2aa89eb01e1035602780590a72027c02583cd003200240c683410c0a1cc406a87a3009e005c00c8009031a068a06ac04f013e0064004818d0c0a012c1e6853900b20d0439883d51d02003406a81050226292c54881c881ab0c64055c64504e5027e02d804f0a72238c02c8a611a1d013e02780aa80971b146ae86211a3a27740258d50809f00645968019059e057400c8009031a035402783570b66068c1fd8879105231ba027c01902ba03540278333139e04fc04f907301c604fc363809f009217441ec83d1108e0a3c1c4813703d20af204fcd5d013e3472071ca4b01c6159c8388d1e81c71d8c3a790710f95027e1ec840f0b9204ec111404f865a0064004803d0b0e15545e3804f013e0cc410a8ef509323d92027c0190012161c2aa8bc7031a00f4078818d178e15542c3803d01c605547b2804f093206841b68faf04be22e2071c587007a038a078c1ef0b6603c401d8f9d047e3f32078cf6501c7092c7e6406f81f2048c03740d5803203540e3817881ab0064167801902ba00f42c3817900120a0c3568157031e03542908a931872192c243859681ab057400c8009031a00f42c38179031e0a0c356815701aa2a9c3ed863b0f16121c19540d582ba0064004818d007a161c0bc818f01aa1b14310863681ab057400c803d0b0e05e40c781a310f20f6c078894501aa038a0c7c3d50ae2041418182690de505e619989ce82bb006402d8cb482ab2a3454989e303a2296a02dc05b066a2c7402d8019066a1aa43c98155147a057421f82ce82bb192430e89090b220aea0aac9eb1982186205fc99d06662bea02dc019194e006402d80bf02aa1924557415582ae123c3cb861d0cd6055415c8df90f3105560ab87970c3a055415d8371165905560ab8a3b151a141454c84af120e077c4f140bf8c3a19ac0aa864902ae02fa0aaca3b0666252a02dc05b01570064653405b8c3a19ac00c848f00b6297c15c8df9013e192406e84a103f6192405540dd9b0e2aea055c157007a161c6c88798813f0d6c51d405b80b6076413f80190c3a123c335805b03b2055c01e8587013e1b140ef88d5031e0cdc05586ad0c6a34f4565817913dd02ae247861d015614845498649057502ae2c9863b0f3a19243c689e315262a641ef8a5a813f18a480384a1056215c41ea8105060622fa02dc48f0cd6006402d8019091e18743358157013e02ac0d280bf965a1ab41f840ab8b62358419b84b30cd615c41ea85890ea20b4c18191491496082c3f68c3d030a02ac11f8798813f123c30e866b0c52027c0d284a11b960fc4596409f8c520f542c48a270dee4524202405b8172) (ReplayFast.packedGroup 6 0xc4008803514be00240218609043e01bc88e81750c5216c42b98a29021200ac1f58857011e033c3638093070a182c0f1865d02f5024e11587cb20820a2a047c4a1044e01ce047833f02a101be27781e30951010e01a8031001218a42d880110b9220fc021801709420544113826f0072397405140438aea16b42af801d0d0900d600886c70da60044859836b003200d40ba8623006200441d587a7216e346c063806f023601cc10f85c5005612e402180930156262a049c11b0fbe447425080a1044e0e7c07f88f51332268c1e380928087004400c8175018e046c0188d1b00e6087c01584b907561f7c88e82130f4e42dc03784a10a2e010c04a8227073e03fc47a8994812b023c5088a7d012a02e41b282d081732b8c5764043802200640ba80c7023600c468d8073043e00ac25c911d03aa1e9c85b806f09421b1c0218227073e0e1c07f80b903c6221a05cc4b911cd024e73a82451f1101ce0ba85d1053e024c0574035806200642e488a50c4627dc41f87a700e6028401a40ab86662baa050c08f066622841dc407393ee00d4047804306662bc201ac4a10069010e047848f090e02aa008c01100860b3a027c1750ae6043c51440438aca02e400880190062034461180a101b6010c069804f00c20e8c1f0800915ae0e8c0d5848700e612843078ff4808715d467480428143308c07885d30b96323c10f80a081b72324068c031076e1b0436a8019006202e406d80d1002205d464786c103c21a7c24b829b05ba074c39b40db803200c405c86c10b9227dc0f0869f15e5034601883b70172006401886c10daa1b040b5808b0626251427b40b980220daa032c175053221e409440118062077c008406382be00fe1018992802300c4008803f0032018c004879306cd018e5e38555012e4224132902e807f00c40ef80310022006400480b90aba03dc2c3803f09420d9c800833f011d00fe2b98ebf0231004600c803103be42dc00d85570022422406d83a90e2100c6018803f0f4e0b3a027cc69161900fe01f82df0032308c018804f00c6297c152862880c71b1c16f8c23042e188c4fb8da9062a0c44138826b02860e4a027c019007e0b7c10b80250062013c362822901a2114418a831104e209ac09e8392809f00fc00c8c230c521b0436a8019007e308c31486c102ea0b7c2db8025002600c40278e5d099e268420580bb074e4224032813a809f006401f8c2305be085c2db802500263afc09386290d82155c517808300c609b201fc04f0d8a00fc018801901f204fc0a086d715ae03cc25081c703560e8c09c8899060103ce36286d7027e16c409b891119720c5c48082430d1205a414789d3186603ca0a0c03101f200fc2a582ce82731c043bd8b5e81f300c402786c501f21b5c16740f981f2013c2b2855481f300fc01889a1059d03c62e585b502fd034e0b68b2117c5013e018804f059d020638b89db032e19b2039c0d31025016e4a28c8f0565013e85b803f0d8200c41e1816b045e0c5404582dd0e09010e1e8840f07b2020201fc36b006300c43d38173009500c600c805b0062013c0218031007e016c00c80730aca03e4513813f01e212e41f58e0103b207a446e85630e3d03c610f802b051e263407840f981f20f741ac85c910a216ea039c05b0246010c2d88565006200fc3638019003a157c0518a27043e44740398265004e12e41f58511077e0c343058bab02b9028e2af801d0d8e006441f908f0272099410f85c90e1200ac3aa83eb0f1e0c1c28840438062016c00c804f006200fc363805b0032050402190b3027e2f8431480490eea0d0c0784043803200c402d80a30086422412789228087087c43c804301e304a40ae40a3894220fc07880150b6a0ebc0518629003a157c12683430705028e46485c901460e7a078c0f907b901ce374802b00e62e7c07840af8d421a6c2da817c806300fc02d8019015e15940aa8305027e10fc0578031015e15940b484b907d6347c0ec858a82d316c42e5813f19721ba41478727031e033a018c5b119721b1c1e8840f051e00c41b483890f8e0bb20aac0190b6232e4363801d0abe42241328155042e0b7c11487391a6e084418885071b4a357a0aac5b104de033c01586a507d613e44778cea815f02bc85980970c52308c3c486e9197d02be05786290abe1e240e08134815f42dc68d8097211201bc10b8175053e1194057406f812e031c1c2811b00561c541e8806f10ae140c04582ed068604a43e3406f88720bb467387c6807f016c00c806f007e013e72e8174807f01bc00c804f0aca16c4362805b178e1554025803f12020554513831720be013c02d85650aaa01bc5e387d882ab1b141d683af060204e42e4885306120c1c00283b28273128400b8a2f02a900fe01f8d0104862154513890504c900fe25080190272087c5138017007e05560a88240827300ac1ee8139062e289a025c793009501be02785b10d8a159402d8019178e1554037818d02aa085c16f8a2f04ca09b20aac019009e16c402d8565178e1554037818d197200ac140819d02d2161c2aa8bc70f8e412c0d0815514d906862c3803d14d9067602d804f00de15942aa80190b622f1c0c68243197200ac1e88789036a0c5c09e822b128106362d886c5027223e44828a2e80df1594037417f8b96174c34a821f05e105064a2822f0166))) (q (q (ReplayFast.packedGroup 6 0x6c16a86c70dca1b8c1aa80070dfe011c8448024805b08fc0ca402583260654012839d0262253406140258dc61b944b1401b801a005c37f89d9043202bc16340198e6e0a6a00bc00d0036005c0188d5d0c4200646ea868700a2072a00cc01b001a0b5400b8d5d0fa20ec417940178032005c006803100361b1401290bb005a33fc37f8039120a065415c8059006a04aa01cc6e50d8a0b5469b831102ca30cc6ba80c2806b1bfc08a85ef120a1bd40ca89af0572059c0248264805b006c362800d05aa009400c80170fa200d408883b321762704018837b005a184437f86f719de15a40b18146806b16c416a821920ea0ba2016c017001a006c00c802505aa1f4485d811113821f5c01681631a6d00b637f82d5006208ac2f787490ad21c1412940258036003400c801700621c842b2802d004a04ac0ca80590571009600d86c5001a0b5400c802d004a159439080170fa20dec1d881d7006a0cec618402d804a003400d82d500320c2c11485650e4217bc016869d0dda09944ea84ed02b21382016c00d05aa006c00c830b0bde08a41158031002e1b143e8866f01ce045c3eb871b034e1c1416a81630625009600b800d00360b5400c830b0452159439080310d8a145c2ad8d3f023a042c45d827709a218cc68980bb10d618140ca860d05720b14016401b804a003400d801721760b62012c00d003642ec37f82d52156041c05e86c10012003400d90bb0dfe0b548558107017a1b0469f84ed001a006c85d86ff05aa42ac08380bd0d82005c0188d3f0572156c88e862900ca39847e78a41169a10247e2401b801a006407a800700ae006c02c83cd009201ba00dc057001a001c018801b00be34bc10980250562055c01c88b1008a2a34161805a807300340188025000e017c02b801b0032086416a8039154e08240218c76807300340188025000e017c02b803d003600fc00c822100aa040c38a803b0072018e3a0839880730884081871500761b8c0ab8031000e0ac41098171116600e202dcc35141e2a3413c82d719e20a4a01ccc770d5601045df803917f100fe01e800d0036088400c8031004a017c003805700aa040c38a821901ea0b542e48775007e1a0402d812102ae0f0463b80c10d5609ec553877280b70e34104874911c2196201fca41000e015410982d5057200fc3f3817115d202046c68d8b020900fe4a2805b12ea00fa01ec00d0036088400c8031004a017c003805700aa040c38a8d2f01ea00f403186e51245018e2aa8bc700c62abc090895b18ee2fbc1618c3100d22a9c2c18c8c80d306447618fc51f82010c227832480c70ae4031403d81ea001c0188aaf178e155402a821905aa0f042e4877517de0b0c031806900b60e342aa8bc70b1a0d3c01e808c80d304844ad8c7711222a9c1f74063894205447e440559a5e1494276855b223a0fdc034805507f1015e006801b0032086416a811500ae1a4c3d5806280cb18a415c83e30dee0a5c1c04063800e04540f9402d867e061c016873080bf0064006801b04420864012803100c60194081811114560f44314805f0ada07e43b3809a80bf003400d821900320094031805f000e0b1402c80f5178e01be36687cd0eee0a9c19d8bd280bf00340128019003608641108063000e03d401880650206044451583d10c52017c4e28aaf0aaa2f1c5f782c30b0e00f47e6405f810e017c12c895b02422abc5e38cb318ee19143214065800e0b541af8693204207ca031c2d5022a15c4674805680ab015419c89931362270c49983e1010a3b2202ac03512fe2f8c6828bd680930cec40d40458d560114024851b0073281c01c8a728093284c01c8a92808b30e428d8bf88087256c1b18c8d1862038c62c403f8cbe18a415c850107020a5c03b403985860a4a01ac483177d00c610e86fe804b003400c86c1004a0b541af80c50dfd009636082d5088e42ac02b82190dfd006e37f800c803342ac0064017800e0032008c69500910036008800d1a220b3c00881eb001b004401a8011001a232452f81e70022003446480310d8a00642d885cb13ba200c10f8a5f0036185400b84ed0ab6048c01282650e120c1c0af81db0a6e093401f40178456060c4f4820f02b9003601880110c46297c0f380310c46297c00c801104c6006c31085b10d8a0034276855b0246009400b8609043e4474132804300720e2436281ed013a09d410040438c42182488e82650b621b142fa8a5f03b614dc02a850f00c5005e1e085c9002e0fd405f805f068e191c4ac82da804b15b404b8a8b0ddd003652f801b0c421b140c187ab02ee00340ae869f22960da40128450801b1a7c362800d023e0c2c07085ef0dea0c4a018c011006200d62a380348073022c0ed805480630044018803594be07b40ed82ec8063004401881e706d500c61b5801104fa1b0436a80190062031c0cc8065223a0352018c27d0d821b5441f80d4802300c4008803503be0b3a008c0190086308c01a8a5f098e00440188615008a16c42e5806f094201cc113826f0072028a037c9e90f12157c1438134808b010c00c8615184600d452f84c7002201140bc855f003a07040158789094201cc1268b4d2005010e00c803514be004401880090c5216c402181750c12087c88e806f094201cc04782270abe00741378e8b024a00ac77983eb02b6143c01f408f8032) (ReplayFast.packedGroup 6 0x23b40ef80fb16ad014e2bd8b6480a3010412e82ef06f5013e027832706722ce2027c967064625f2026c04d047e0914702404d9c06095477f40498a4200aa022c5b30dc60ac40cd90708087001c4af403f801a0d12001c0e5000500f60068968806f027c594402d8a2e04b2014c64901b9008e6729074802f005c003804a804300345b8401b801a00661998abe802b2d442468b6e80270044006896a8023003419c8b3c8013018c10380110582002439780130032092c00a890501de39ba00ac2c1002a3d6a00cc207058200243978e611f72241400ac2bf17d1004e103801105820024397825501de3ee2008c01304aa09440088f54802700545e282310466004c059904a802b39841258e2d00232f145c64009871e0e4483a4005801a00140048b54800b00145e74009800e0c74580400586462d52001c2ef1205000634d8cb900122e7c37186e500061e242e687f70b96084c10e83c1000a0a3423180a90d0e0654113812b0ce6008420084170372099427f800118c22e8450b84cb16250016002904b0166032414d40058dc62a4450a40038dda1b8c3728009088a0a140018bdb000a085c2e4829505c636cc236846f22e6109c83f848519c20abc873819f009a06540998291090200dc0658070800b000c51781810dca1b8c5ed8185046e0652001c299053617240048445050a004482e8ce1207200140cf804d032606ec134807b0dea0e941568003030a1da4317820c8023024400480110dda172466c828508ce005400c80a90dc641fc8738427009a064c0ca8227055e43840c2829108e607f422f8131069206dc39240158012193434180150dea24140268193032a04c4113834906fd005637186ed0b92119c83f842700121114054864d0d261a6c30590e7173e2454372804d032a089c1578185002a19c42cf85dd174d00660538905052100564df80cd044d00460088027038a06c2008c6ed0b92336400d81c503861a4c34f8313005900262ba8767013215d400481d3003200542778b8b00220f4401181b3114a006c0c4821a8047002400c801509de0f442ba8011020200fa00cc10d101d005600a80190046229200cc01516b604d4004801503a600f404c8575020206cc0c48019051240d4002902e804717241444015801200f404c85750046009c1e885b5009e174437781d30d26433403386d5059d002604c8575001201140218029004e00541e887cf171e41142d583bb0dca210443740438012026402184e72089011610e88a4808702645c5862b0013002401e809919da40bc1de8cdb00d500fe00d88a4801302642ba80090dde189c5358789092100f601e88a50b9213bc0f3823519b500f635c80990f1215d401e82b703621bba01ec0c90ddd00ee18e832712a500e64f0890c806b0f240a5402d802a00d43728029005a08c46db8131073e23ec66a8be8805b005401a802d030900d637280a92096035c3de806a80671d245934031801a2d2a015c02b000e2bc4006831d169500ae0068b4b06462f02012cf71048a395a010c00d168e00845de8007063a2bb2010c02106362bb2010c007177a00341918b46803f007c573800d063a2d0200fc00d000e2ee41918b40803b100c718841907fe389a00dc21f042e00aa00bc00d16c5004603c807f08d5003e47d800d801a004403f8005015a01e4007904b018500460068011002e006c00e86b50eb10076006801705aa007c00e82cd0fa1007600b800d001e02b4825801b0ede004485d801d1a220a745ba80b7016a209433480211666175c19d807f00fa00cc48e4021816a02b405b8825001e412c06f401f8036005c0068011003a344414e8b7521761dbc34585d70676249200ec00d002e006c00890bb0475006e0038017802e159400681e51249005e00680ad001e412c5ad8016802300340088025001e02b405a801b003a007c16a86c5049216c43e8876f028e13f401081f70dfe141c6d88b75016e002433286110b924114287833b11790096006801b0022007416a86c50492218c25640218fea0cfc44f401f8aca007616a800d016e02d4056801f104a1ad418740118036003413086c119fe006c00682610f4e2dd405b80b5015a003c33188251b62044c3f480110a8e0e9c254887b091e0074327880906662c9a00ecf9b048a3a42008c01b001a098405680b5016e2094413835d065e00446ab83928037001c00688110666219200bc0ad016e02d4412800f0042088c12e400d801a0b5400b86c70036009434e86e50dda0bcc37f803519fe086400e80390062357431080090fc63422018c00d002e0094376869d0d8e0b5434d82f300361b9401a86ff0432007401c8047000e33fc0189089032a0ae402c812b01ce045c1f5853500760b2c188403b801a0b5400b86c7004a1bfc34e869b05e6011c00d86e5006a42243768219003a00e40038cff0062065415c80590256039c083811707d614d486691430b92215c67981b900a61b8c1aa8193054601d417c822b0bde0e4c148813109020e740db915d055500e613b8541039d007600680170036009434e86c705aa0bcc37f80470dca00d467f9089007200746314039801a005c00d80250d3a0b5417986e5006a001c69f81f2806b001c3ac8973045608a4664811107d61d72012c01b002e00342d882c70dfd006e00b800d086e003401880172156)) (q (ReplayFast.packedGroup 6 0x1c000c0010032188c0134001802a0004006838f0032004c00890b10c52005400283270646000c02489808007000c00a8001001a0e3c83a90af008e0e5437280190026002436785c50b9200ac4f686ef0a96213c0284009802a0004006838f215e00240058003002a00340008395071e41d4372801900261724810802b094a00b2005c015000200341c790af0012000c1ca90750032004c2e4802b095200b2001c015000200340114001801e0014191803f15c2000400580d90e82000a005c8d9000500060028329001e0c8c00c801317d6002c5e88001001a005c0ee80030e82274c85788c517d20ae41024017800a0ca400f800f02de236485787650049000e0008005009a0bfc17e8016800300840038029004200040098005064e0c8c0068003009e26d40a281491662151c1bc89790162004c015806d102e123c50c8fb6802f38e412a8f708007008400182f70042000c01482f30d3228c401480010032188c2e490b3002600ac006814d0162205c67282b10081000e01480190056188c0108049000a00340748167021a097400185c90b8a005c1da90710562006c0cd40298042001c013c00506520c8c5f7400b800a0ca400f854f000a0ca400f800b214e1834009832317be00ac24786db0d161ca40df8a63057212840144021800a0c9c01f895f003a00560028323007e2b82000c005064600fc07580e100020bd457080e1000203ac17a80208003038407680eb004e006401782f3002a171435386e30002319200ac005064e00fc4af8323002a007416740158d9e0054570402f81c20f92012c013000a0ca40068be90572009200cc005064600fc0078ae1001e001400c82ff047e091c006802f08ee1f9c0748f12805f001400c82fb047e091c7dd4019803201743f34019800a0c8c01f800f15c20064723800d005e003c00c8e47000a003401c8023871e0e540114021800a0c9c01f801d12bd00660098005065200fc00c80210032001c002832900260c8c53d8bea803300640098005064600ac30e8bec80430c8401b4019802600fc850802b000e185c30e8b1e802f00d417d80a480270014194800f06462fbc009800f000a0c8c00690a30c4e34d473c82b117822f941508bd88027003c008c005064e0c8c4c0400f800a0c9c01f8043000e0072002c031000a00340098007002225ac0078b610a8e28c42a9804916ba1a645ab851b00120bca009c00d007e2afa002c00d007e2afc0098005001a001c0088b6f167a25ac8518b6b0c2e189c69a853300c22d7452383e105863f1a009c021002e003a002c0050026005e0038033002d004e002800f00410016006803f000a004c0248abe802700640094005801a00144b5801900210016006803b0a2e0014296851b0ee22d62002c03b0a2e003400285210ee22d4a00cc03f0c3a003466a8007002a2af400c851712be42cc01e8ab7156a0f84022841f156501261a881150f590116006803b0d162afa01dd0b319aa00345ae800d16ae00ec0068b6a807700345b4848f0f0215ec01d403f865a003401f831d167900fe18e833305ce003400e896a807b154400a401d803a00540248033807e007400a8020803b01142a9803d2166183428b803b0056012c18e8b1d161e0c7466a8b230d7615ec258822507c2007485c84270f0e10ec2f285e30c9a16bc019404b807a011431385530a2e00ac859803b001a2da40068b5d19aa15ec258800d0096123c2c9879f09e242e45b5404b801a2dba01ec00d007a152c01f804b063a2dc2025c03d0a9600fc596403d807a0116024800d008a2afa024c31d06522cb2022c33516e100f601d800d0aa6020c022803d13d60c746b9403d8092091c01e40499f42095c7bd4045a142003402c403d87fa3e8201dc00d16ca00ec18e8b168077001c1918bdc803f012c003803c803b15ec80b84b10d6e0f8429084f480330034193801880371b9451a40158db2189c003801b216e2afc00d801512be007c00e86d50d322f143b890b7161e2bc4112805307c214840448b27008a06a47c74015803a00545e28771216e053c015803b029e04bc1f0852905623c8c6c18eee803f001c595801b863a006c85b878516dd006e18e801f216e0b9c00d81eb12d5007e00e8771216e2d7401583e1178a0124520866b0daa1a4c5b4848f0a42007c7f84049863a1dc485b8b5d05ce007436a86990d2e2f1401583e10092006c4b581eb16d2123c0448b6d008a06a443c8f8f1fe209146708e7e8093148428d8b690f522d5a01ac25b02c2104c2038f86803f1ff4250401d803a2f1485b831d16d500760038bc51645005636a8699178a03d4179801500aa2c8a00ac7850ee22f1407a86d50d2e42dc36c869905e6005402b804900b6139452086130caa128400f85c900b2274c00e82390069016e18e8afe80931b5434c80f505e6005402b805b216e2f1436a869701ea016430987710b0e005434c82f3044a0c7458e89eb00923e7202dc31d16110166381839e80af015436c86270daa1a6407a82f30ee22c3c02b8b1d0a322cac578848f1b7e1e0202bc6d50d3203d417984bf03ce07ac0c54055863a0052029c1eb1639005636c86270daa1a6407a82f3216e2afc356877116ba1a5c5b7805513e603f41b98b570c2619545b48b51002a054c02986470b2d015636a869901ea0bcc85b8abf0d2e) (ReplayFast.packedGroup 1 0x84003800506520c8c5f78001001a008466a82a880030014193803f0006257c00e80008007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29392 : (runProg 6 (evenMask 217) (s29392,get4 s29392 0) p29392).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 39] [57] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h46 h63 h64 h80 h84 h88 h94 h100 h103 h109 h114 h118 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u92 := (R u28 Z1394 28)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have good : Claims4 f s29392 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4016,Z7843,(R u1 Z5 1)⟩,⟨(R u65 Z843 65),(R Z4993 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1824,(R Z5668 u100 100),Z1824,Z1824⟩,⟨Z2660,Z6745,Z2660,Z2660⟩⟩,⟨⟨Z247,(R Z4374 u100 100),Z247,Z247⟩,⟨Z1074,Z5265,Z1074,Z1074⟩,⟨(R u7 Z1996 7),(R (R Z5801 u63 63) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z2926 u88 88) u118 118) u128 128),Z6866,(R (R (R Z2926 u88 88) u118 118) u128 128),(R (R (R Z2926 u88 88) u118 118) u128 128)⟩⟩,⟨⟨Z467,Z4660,Z467,Z467⟩,⟨Z1358,Z5375,Z1358,Z1358⟩,⟨Z2222,Z6120,Z2222,Z2222⟩,⟨Z3335,Z7219,Z3335,Z3335⟩⟩,⟨⟨Z623,(R (R Z4837 u63 63) u127 127),Z623,Z623⟩,⟨Z1580,(R Z5525 u100 100),Z1580,Z1580⟩,⟨(R Z2425 u63 63),(R Z6508 u88 88),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3716,Z7601,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4084,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u114 Z910 114),(R (R Z5053 u63 63) u127 127),(R u114 Z910 114),(R u114 Z910 114)⟩,⟨Z1842,(R Z5699 u100 100),Z1842,Z1842⟩,⟨(R u114 Z2693 114),Z6794,(R u114 Z2693 114),(R u114 Z2693 114)⟩⟩,⟨⟨Z297,(R (R Z4466 u63 63) u127 127),Z297,Z297⟩,⟨Z1129,(R (R Z5297 u63 63) u127 127),Z1129,Z1129⟩,⟨(R (R Z2077 u100 100) u103 103),(R (R Z5849 u63 63) u127 127),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨(R u121 Z2961 121),Z6909,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z488,(R (R Z4720 u63 63) u127 127),Z488,Z488⟩,⟨(R u28 Z1398 28),Z5410,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2247,Z6216,Z2247,Z2247⟩,⟨Z3424,Z7273,Z3424,Z3424⟩⟩,⟨⟨(R u80 Z680 80),Z4859,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1659,(R Z5563 u109 109),Z1659,Z1659⟩,⟨(R u80 Z2487 80),Z6592,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3761,Z7630,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4228,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z976 20),(R Z5214 u109 109),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R Z1922 u109 109),(R Z5730 u109 109),(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨(R u62 Z2774 62),Z6813,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨Z334,(R (R (R Z4512 u63 63) u100 100) u127 127),Z334,Z334⟩,⟨(R Z1177 u88 88),Z5329,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2151,Z5960,Z2151,Z2151⟩,⟨(R u121 Z3048 121),Z6980,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z535,Z4774,Z535,Z535⟩,⟨(R u28 Z1417 28),(R Z5445 u100 100),(R u28 Z1417 28),(R u28 Z1417 28)⟩,⟨Z2269,Z6288,Z2269,Z2269⟩,⟨Z3550,(R Z7490 u88 88),Z3550,Z3550⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z4888 u63 63) u127 127),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1712,(R (R (R Z5597 u63 63) u100 100) u127 127),Z1712,Z1712⟩,⟨(R u121 Z2551 121),Z6664,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3831,(R Z7708 u88 88),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4308,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1038,Z5243,Z1038,Z1038⟩,⟨Z1961,(R Z5765 u109 109),Z1961,Z1961⟩,⟨(R Z2873 u127 127),(R Z6835 u88 88),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4592 u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1277 121),(R (R Z5351 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2183 u122 122),Z6032,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7101,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u28 Z566 28),(R Z4801 u100 100),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1499,(R Z5485 u109 109),Z1499,Z1499⟩,⟨Z2308,Z6436,Z2308,Z2308⟩,⟨Z3654,Z7553,Z3654,Z3654⟩⟩,⟨⟨(R u80 Z797 80),Z4934,(R u80 Z797 80),(R u80 Z797 80)⟩,⟨Z1773,(R (R Z5637 u63 63) u127 127),Z1773,Z1773⟩,⟨Z2635,Z6719,Z2635,Z2635⟩,⟨Z3876,Z7798,Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4036,Z7847,(R u1 Z17 1)⟩,⟨(R u65 Z851 65),(R (R (R Z5001 u63 63) u100 100) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1828,(R Z5673 u100 100),Z1828,Z1828⟩,⟨Z2664,Z6756,Z2664,Z2664⟩⟩,⟨⟨Z269,Z4408,Z269,Z269⟩,⟨Z1079,Z5270,Z1079,Z1079⟩,⟨Z2042,Z5814,Z2042,Z2042⟩,⟨(R u57 Z2933 57),Z6870,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z473,(R (R Z4671 u63 63) u127 127),Z473,Z473⟩,⟨Z1384,(R (R Z5381 u63 63) u127 127),Z1384,Z1384⟩,⟨Z2233,Z6148,Z2233,Z2233⟩,⟨Z3353,Z7225,Z3353,Z3353⟩⟩,⟨⟨Z631,(R (R Z4841 u100 100) u109 109),Z631,Z631⟩,⟨Z1585,(R (R (R Z5531 u63 63) u100 100) u127 127),Z1585,Z1585⟩,⟨(R (R Z2449 u103 103) u109 109),(R Z6516 u88 88),(R (R Z2449 u103 103) u109 109),(R (R Z2449 u103 103) u109 109)⟩,⟨Z3722,Z7607,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4112,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z958,Z5194,Z958,Z958⟩,⟨Z1873,(R Z5703 u100 100),Z1873,Z1873⟩,⟨(R (R Z2717 u84 84) u100 100),Z6800,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4478 u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1141 7),(R (R Z5309 u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2081 u100 100) u103 103),(R (R Z5865 u63 63) u127 127),(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6919,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z492,Z4735,Z492,Z492⟩,⟨(R u28 (R u20 Z1403 20) 28),Z5415,(R u28 (R u20 Z1403 20) 28),(R u28 (R u20 Z1403 20) 28)⟩,⟨Z2251,Z6240,Z2251,Z2251⟩,⟨Z3446,Z7283,Z3446,Z3446⟩⟩,⟨⟨Z687,(R (R Z4867 u63 63) u127 127),Z687,Z687⟩,⟨(R u1 Z1674 1),(R (R Z5580 u63 63) u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u80 Z2495 80),Z6612,(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3787,(R Z7641 u88 88),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4250 u63 63) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z980 20),Z5222,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1928,(R (R Z5737 u63 63) u127 127),Z1928,Z1928⟩,⟨(R u62 Z2787 62),Z6817,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u7 Z340 7),Z4528,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u20 Z1200 20),Z5337,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R Z2161 u46 46),Z5980,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3071,Z7018,Z3071,Z3071⟩⟩,⟨⟨Z543,Z4781,Z543,Z543⟩,⟨Z1461,(R Z5452 u100 100),Z1461,Z1461⟩,⟨Z2275,Z6368,Z2275,Z2275⟩,⟨Z3585,Z7498,Z3585,Z3585⟩⟩,⟨⟨(R u71 Z742 71),Z4899,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1725,Z5606,Z1725,Z1725⟩,⟨(R u114 Z2602 114),Z6680,(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3854,(R Z7723 u88 88),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4322 u100 100),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1049,(R Z5249 u100 100),Z1049,Z1049⟩,⟨(R Z1973 u118 118),Z5772,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R Z2877 u103 103) u127 127),Z6848,(R (R Z2877 u103 103) u127 127),(R (R Z2877 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z424 65),Z4603,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 Z1300 28),(R (R Z5355 u100 100) u109 109),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R Z2188 u122 122),Z6052,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u62 Z3192 62),Z7145,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u80 Z577 80),Z4811,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨(R u62 Z1510 62),(R (R Z5493 u63 63) u127 127),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2320 u46 46),(R Z6452 u88 88),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3668,Z7563,Z3668,Z3668⟩⟩,⟨⟨(R u80 Z801 80),(R Z4940 u100 100),(R u80 Z801 80),(R u80 Z801 80)⟩,⟨Z1791,(R (R Z5649 u63 63) u127 127),Z1791,Z1791⟩,⟨Z2643,Z6725,Z2643,Z2643⟩,⟨Z3881,Z7808,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4048 u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z859,(R (R Z5020 u63 63) u127 127),Z859,Z859⟩,⟨Z1832,(R (R (R Z5679 u63 63) u100 100) u127 127),Z1832,Z1832⟩,⟨(R u20 Z2673 20),Z6761,(R u20 Z2673 20),(R u20 Z2673 20)⟩⟩,⟨⟨Z289,(R Z4422 u100 100),Z289,Z289⟩,⟨Z1100,(R Z5277 u109 109),Z1100,Z1100⟩,⟨Z2051,(R (R (R Z5822 u63 63) u109 109) u127 127),Z2051,Z2051⟩,⟨(R u57 Z2948 57),Z6877,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z480,Z4702,Z480,Z480⟩,⟨(R Z1389 u92 92),(R Z5392 u109 109),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2239,Z6180,Z2239,Z2239⟩,⟨Z3375,(R Z7245 u88 88),Z3375,Z3375⟩⟩,⟨⟨(R Z650 u109 109),(R Z4846 u100 100),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R Z1602 u127 127),Z5539,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2454,(R Z6521 u88 88),Z2454,Z2454⟩,⟨Z3738,Z7615,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4200,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z967 u84 84),(R Z5200 u109 109),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1888,(R (R (R Z5707 u63 63) u100 100) u127 127),Z1888,Z1888⟩,⟨Z2740,Z6804,Z2740,Z2740⟩⟩,⟨⟨(R u71 Z320 71),(R Z4488 u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1148 7),Z5314,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2095 57),(R (R Z5870 u63 63) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3020 57),Z6959,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z514,Z4742,Z514,Z514⟩,⟨(R u28 Z1407 28),(R Z5423 u109 109),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2255,(R Z6252 u88 88),Z2255,Z2255⟩,⟨Z3458,Z7289,Z3458,Z3458⟩⟩,⟨⟨Z696,Z4874,Z696,Z696⟩,⟨(R u65 Z1694 65),Z5584,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u114 Z2535 114) 121),Z6628,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,⟨Z3806,Z7683,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4266 u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u28 (R u20 Z984 20) 28),(R Z5227 u109 109),(R u28 (R u20 Z984 20) 28),(R u28 (R u20 Z984 20) 28)⟩,⟨(R Z1945 u46 46),Z5748,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R Z2849 u63 63),Z6824,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z4552 u63 63) u127 127),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u57 Z1242 57),Z5341,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2166,Z6000,Z2166,Z2166⟩,⟨(R (R Z3118 u122 122) u128 128),Z7036,(R (R Z3118 u122 122) u128 128),(R (R Z3118 u122 122) u128 128)⟩⟩,⟨⟨Z548,Z4789,Z548,Z548⟩,⟨Z1472,(R (R Z5463 u63 63) u127 127),Z1472,Z1472⟩,⟨Z2284,Z6404,Z2284,Z2284⟩,⟨Z3610,Z7510,Z3610,Z3610⟩⟩,⟨⟨(R u71 Z751 71),Z4921,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u114 Z1744 114),Z5615,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R (R (R u114 Z2611 114) u118 118) u122 122),Z6695,(R (R (R u114 Z2611 114) u118 118) u122 122),(R (R (R u114 Z2611 114) u118 118) u122 122)⟩,⟨Z3861,(R Z7729 u88 88),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4342,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1054,(R Z5255 u100 100),Z1054,Z1054⟩,⟨(R u7 Z1981 7),Z5784,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2888,Z6856,Z2888,Z2888⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4620 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z5362 u63 63) u100 100) u127 127),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2206,Z6073,Z2206,Z2206⟩,⟨Z3318,Z7158,Z3318,Z3318⟩⟩,⟨⟨Z587,Z4824,Z587,Z587⟩,⟨(R u62 Z1518 62),(R (R Z5508 u63 63) u127 127),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u126 Z2391 126),Z6472,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3689,(R Z7579 u88 88),Z3689,Z3689⟩⟩,⟨⟨(R u80 Z806 80),(R (R Z4951 u63 63) u127 127),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R Z1815 u100 100),(R Z5653 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2647,Z6731,Z2647,Z2647⟩,⟨Z3988,Z7823,Z3988,Z3988⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4072,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u114 Z899 114),(R (R (R Z5035 u63 63) u109 109) u127 127),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1836,(R (R (R (R Z5686 u63 63) u100 100) u109 109) u127 127),Z1836,Z1836⟩,⟨Z2683,Z6772,Z2683,Z2683⟩⟩,⟨⟨Z293,Z4442,Z293,Z293⟩,⟨(R (R (R Z1124 u88 88) u94 94) u118 118),(R Z5290 u109 109),(R (R (R Z1124 u88 88) u94 94) u118 118),(R (R (R Z1124 u88 88) u94 94) u118 118)⟩,⟨Z2055,(R (R (R Z5834 u63 63) u109 109) u127 127),Z2055,Z2055⟩,⟨(R u121 Z2957 121),Z6881,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z484,Z4712,Z484,Z484⟩,⟨Z1393,Z5400,Z1393,Z1393⟩,⟨Z2243,Z6200,Z2243,Z2243⟩,⟨Z3386,Z7263,Z3386,Z3386⟩⟩,⟨⟨Z660,Z4852,Z660,Z660⟩,⟨Z1606,Z5547,Z1606,Z1606⟩,⟨(R (R Z2479 u16 16) u64 64),Z6576,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3756,Z7624,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4212,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u28 (R u20 Z972 20) 28),Z5205,(R u28 (R u20 Z972 20) 28),(R u28 (R u20 Z972 20) 28)⟩,⟨Z1903,Z5723,Z1903,Z1903⟩,⟨(R Z2766 u118 118),Z6809,(R Z2766 u118 118),(R Z2766 u118 118)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4504 u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1171 71),(R Z5319 u109 109),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2123 121),Z5906,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3033 57),Z6967,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z522,Z4769,Z522,Z522⟩,⟨(R u28 (R u20 Z1411 20) 28),Z5440,(R u28 (R u20 Z1411 20) 28),(R u28 (R u20 Z1411 20) 28)⟩,⟨Z2259,Z6272,Z2259,Z2259⟩,⟨Z3517,Z7327,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4882 u63 63) u109 109) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1701 65),(R Z5589 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2544 121),Z6648,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3827,(R Z7701 u88 88),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4296,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u20 Z989 20),Z5232,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1952,(R (R Z5752 u63 63) u127 127),Z1952,Z1952⟩,⟨Z2855,(R Z6831 u88 88),Z2855,Z2855⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4564,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u121 Z1270 121),Z5345,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2173,Z6016,Z2173,Z2173⟩,⟨(R (R (R Z3123 u92 92) u122 122) u128 128),Z7049,(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R (R Z3123 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u28 Z556 28),Z4795,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R Z1495 u94 94),Z5474,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2291,Z6424,Z2291,Z2291⟩,⟨Z3642,(R Z7520 u88 88),Z3642,Z3642⟩⟩,⟨⟨(R u80 Z790 80),Z4927,(R u80 Z790 80),(R u80 Z790 80)⟩,⟨(R u114 Z1757 114),(R (R Z5624 u63 63) u127 127),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨Z2620,Z6708,Z2620,Z2620⟩,⟨Z3868,Z7769,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4364,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1064,(R Z5260 u109 109),Z1064,Z1064⟩,⟨(R u7 Z1990 7),(R Z5794 u109 109),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2902 u64 64),Z6860,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨Z453,(R Z4642 u109 109),Z453,Z453⟩,⟨Z1341,Z5370,Z1341,Z1341⟩,⟨Z2213,Z6092,Z2213,Z2213⟩,⟨Z3324,Z7176,Z3324,Z3324⟩⟩,⟨⟨Z609,Z4831,Z609,Z609⟩,⟨Z1554,(R (R Z5520 u63 63) u127 127),Z1554,Z1554⟩,⟨Z2401,Z6488,Z2401,Z2401⟩,⟨Z3710,(R Z7584 u88 88),Z3710,Z3710⟩⟩,⟨⟨(R u80 Z810 80),Z4975,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1820,(R Z5661 u100 100),Z1820,Z1820⟩,⟨Z2656,Z6740,Z2656,Z2656⟩,⟨(R Z4004 u100 100),Z7828,(R Z4004 u100 100),(R Z4004 u100 100)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4022,Z7844,(R u1 Z11 1)⟩,⟨(R u65 Z845 65),(R Z4995 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1825,(R Z5669 u100 100),Z1825,Z1825⟩,⟨Z2661,Z6751,Z2661,Z2661⟩⟩,⟨⟨Z265,(R Z4376 u100 100),Z265,Z265⟩,⟨Z1075,Z5266,Z1075,Z1075⟩,⟨(R u7 Z1997 7),(R (R Z5810 u63 63) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z2928 u88 88) u118 118) u128 128),Z6867,(R (R (R Z2928 u88 88) u118 118) u128 128),(R (R (R Z2928 u88 88) u118 118) u128 128)⟩⟩,⟨⟨Z469,Z4662,Z469,Z469⟩,⟨Z1378,Z5377,Z1378,Z1378⟩,⟨Z2224,Z6124,Z2224,Z2224⟩,⟨Z3337,Z7221,Z3337,Z3337⟩⟩,⟨⟨Z624,(R Z4838 u100 100),Z624,Z624⟩,⟨Z1581,(R Z5528 u100 100),Z1581,Z1581⟩,⟨(R Z2427 u63 63),(R Z6512 u88 88),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3718,Z7602,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4088,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z911 u84 84),Z5054,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1843,(R Z5700 u100 100),Z1843,Z1843⟩,⟨(R u114 Z2694 114),(R Z6795 u88 88),(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨Z298,(R Z4472 u100 100),Z298,Z298⟩,⟨(R u7 Z1132 7),(R (R Z5306 u63 63) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2078 u100 100) u103 103),Z5850,(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨(R u121 Z2962 121),Z6911,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z489,(R (R Z4730 u63 63) u127 127),Z489,Z489⟩,⟨(R u28 (R u20 Z1399 20) 28),(R (R Z5411 u63 63) u127 127),(R u28 (R u20 Z1399 20) 28),(R u28 (R u20 Z1399 20) 28)⟩,⟨Z2248,Z6220,Z2248,Z2248⟩,⟨Z3425,Z7274,Z3425,Z3425⟩⟩,⟨⟨(R u80 Z682 80),Z4861,(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R u1 Z1663 1),(R (R (R Z5565 u63 63) u109 109) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u80 Z2489 80),Z6596,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3762,Z7631,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4240,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z977 20),Z5215,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R (R Z1923 u103 103) u109 109),(R (R (R Z5731 u63 63) u109 109) u127 127),(R (R Z1923 u103 103) u109 109),(R (R Z1923 u103 103) u109 109)⟩,⟨(R u62 Z2780 62),Z6814,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z335 7),Z4516,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u20 Z1193 20),(R Z5332 u109 109),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R Z2157 u46 46),Z5964,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z3058 121),(R Z6988 u88 88),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z538,Z4775,Z538,Z538⟩,⟨Z1450,(R Z5447 u100 100),Z1450,Z1450⟩,⟨Z2271,Z6292,Z2271,Z2271⟩,⟨Z3563,Z7495,Z3563,Z3563⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4896,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1713,Z5599,Z1713,Z1713⟩,⟨(R u114 Z2589 114),Z6668,(R u114 Z2589 114),(R u114 Z2589 114)⟩,⟨Z3833,(R Z7713 u88 88),Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4310 u63 63) u127 127),Z163,Z163⟩,⟨Z1041,Z5245,Z1041,Z1041⟩,⟨Z1963,(R Z5766 u109 109),Z1963,Z1963⟩,⟨(R Z2874 u103 103),(R Z6836 u88 88),(R Z2874 u103 103),(R Z2874 u103 103)⟩⟩,⟨⟨(R u65 Z418 65),Z4594,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1279 121),(R Z5352 u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2185 u122 122),Z6036,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7102,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u80 Z573 80),Z4802,(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R u62 Z1504 62),(R Z5486 u109 109),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2310,Z6440,Z2310,Z2310⟩,⟨Z3656,Z7557,Z3656,Z3656⟩⟩,⟨⟨(R u80 Z798 80),Z4935,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1787,Z5645,Z1787,Z1787⟩,⟨Z2637,(R Z6720 u88 88),Z2637,Z2637⟩,⟨Z3877,Z7799,Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4038,Z7849,(R u1 Z18 1)⟩,⟨(R u65 Z853 65),Z5010,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1829,(R Z5676 u100 100),Z1829,Z1829⟩,⟨Z2665,Z6757,Z2665,Z2665⟩⟩,⟨⟨Z270,Z4416,Z270,Z270⟩,⟨Z1082,Z5273,Z1082,Z1082⟩,⟨Z2043,(R (R Z5815 u63 63) u127 127),Z2043,Z2043⟩,⟨(R u57 Z2938 57),Z6874,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z476,(R (R Z4672 u63 63) u127 127),Z476,Z476⟩,⟨Z1386,Z5383,Z1386,Z1386⟩,⟨Z2236,Z6160,Z2236,Z2236⟩,⟨Z3355,Z7232,Z3355,Z3355⟩⟩,⟨⟨Z646,(R Z4842 u100 100),Z646,Z646⟩,⟨Z1590,(R Z5534 u109 109),Z1590,Z1590⟩,⟨(R (R (R Z2451 u103 103) u109 109) u127 127),(R Z6517 u88 88),(R (R (R Z2451 u103 103) u109 109) u127 127),(R (R (R Z2451 u103 103) u109 109) u127 127)⟩,⟨Z3733,Z7608,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4114,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z961,(R Z5196 u100 100),Z961,Z961⟩,⟨Z1874,(R (R (R Z5704 u63 63) u100 100) u127 127),Z1874,Z1874⟩,⟨Z2722,Z6801,Z2722,Z2722⟩⟩,⟨⟨(R u7 Z317 7),(R Z4480 u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1143 7),Z5310,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2083,Z5866,Z2083,Z2083⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6920,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z493,Z4736,Z493,Z493⟩,⟨(R u28 Z1404 28),(R (R Z5416 u63 63) u127 127),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2252,Z6244,Z2252,Z2252⟩,⟨Z3451,Z7284,Z3451,Z3451⟩⟩,⟨⟨(R u80 Z689 80),Z4869,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u1 Z1675 1),Z5581,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u80 Z2498 80),Z6616,(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3789,Z7672,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4252 u63 63) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u28 (R u20 Z981 20) 28),(R Z5223 u100 100),(R u28 (R u20 Z981 20) 28),(R u28 (R u20 Z981 20) 28)⟩,⟨Z1931,Z5745,Z1931,Z1931⟩,⟨(R u62 Z2792 62),(R Z6818 u88 88),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z341 7),Z4540,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1206,Z5338,Z1206,Z1206⟩,⟨(R Z2162 u46 46),Z5984,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u28 Z3091 28),Z7029,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z544,Z4782,Z544,Z544⟩,⟨Z1464,(R (R (R Z5453 u63 63) u100 100) u127 127),Z1464,Z1464⟩,⟨Z2278,Z6380,Z2278,Z2278⟩,⟨Z3589,Z7499,Z3589,Z3589⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4900 u63 63) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1727,(R (R Z5607 u63 63) u127 127),Z1727,Z1727⟩,⟨(R (R (R u114 Z2607 114) u118 118) u122 122),Z6681,(R (R (R u114 Z2607 114) u118 118) u122 122),(R (R (R u114 Z2607 114) u118 118) u122 122)⟩,⟨Z3858,(R Z7725 u88 88),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z4326,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z1050,(R (R Z5250 u100 100) u109 109),Z1050,Z1050⟩,⟨(R Z1974 u118 118),(R (R Z5773 u63 63) u127 127),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2878,Z6849,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z427 65),Z4608,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 Z1302 28),(R Z5356 u100 100),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2189,Z6056,Z2189,Z2189⟩,⟨(R (R u62 (R Z3194 u46 46) 62) u64 64),Z7147,(R (R u62 (R Z3194 u46 46) 62) u64 64),(R (R u62 (R Z3194 u46 46) 62) u64 64)⟩⟩,⟨⟨(R u80 Z579 80),(R (R Z4812 u63 63) u127 127),(R u80 Z579 80),(R u80 Z579 80)⟩,⟨(R u62 Z1513 62),(R (R Z5502 u63 63) u127 127),(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R u126 Z2386 126),Z6460,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3670,(R Z7567 u88 88),Z3670,Z3670⟩⟩,⟨⟨(R u80 Z803 80),Z4945,(R u80 Z803 80),(R u80 Z803 80)⟩,⟨Z1805,Z5650,Z1805,Z1805⟩,⟨Z2644,Z6726,Z2644,Z2644⟩,⟨Z3966,Z7810,Z3966,Z3966⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4056,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z864,Z5027,Z864,Z864⟩,⟨Z1833,(R (R Z5683 u100 100) u109 109),Z1833,Z1833⟩,⟨Z2674,Z6763,Z2674,Z2674⟩⟩,⟨⟨Z290,(R Z4424 u100 100),Z290,Z290⟩,⟨Z1102,Z5283,Z1102,Z1102⟩,⟨Z2052,(R (R (R Z5831 u63 63) u109 109) u127 127),Z2052,Z2052⟩,⟨(R u121 Z2954 121),Z6878,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z481,(R (R Z4706 u63 63) u127 127),Z481,Z481⟩,⟨(R Z1390 u92 92),(R Z5394 u109 109),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2240,Z6184,Z2240,Z2240⟩,⟨Z3382,(R Z7246 u88 88),Z3382,Z3382⟩⟩,⟨⟨(R Z651 u109 109),(R Z4847 u100 100),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R Z1603 u127 127),Z5540,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6524 u88 88),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3739,Z7616,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4204,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z968 u84 84),Z5201,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1893,Z5713,Z1893,Z1893⟩,⟨Z2744,Z6805,Z2744,Z2744⟩⟩,⟨⟨(R u71 Z321 71),(R Z4494 u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1149 7),Z5316,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2112 121),(R (R Z5871 u63 63) u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3021 57),Z6963,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z515,Z4749,Z515,Z515⟩,⟨(R u28 (R u20 Z1408 20) 28),Z5429,(R u28 (R u20 Z1408 20) 28),(R u28 (R u20 Z1408 20) 28)⟩,⟨Z2256,Z6260,Z2256,Z2256⟩,⟨Z3501,Z7290,Z3501,Z3501⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4875 u63 63) u127 127),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1695 65),(R (R Z5585 u63 63) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 (R u114 Z2538 114) 121),Z6632,(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩,⟨Z3823,Z7685,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4274,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u20 Z986 20),Z5228,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R Z1948 u46 46),(R (R Z5749 u63 63) u127 127),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R Z2850 u63 63),Z6825,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u71 Z364 71),Z4554,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1248 57),Z5342,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2167,Z6004,Z2167,Z2167⟩,⟨(R (R (R Z3119 u92 92) u122 122) u128 128),Z7040,(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R (R Z3119 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u28 Z549 28),Z4790,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1484,Z5464,Z1484,Z1484⟩,⟨Z2287,(R Z6408 u88 88),Z2287,Z2287⟩,⟨Z3613,(R Z7516 u88 88),Z3613,Z3613⟩⟩,⟨⟨(R u80 Z785 80),Z4923,(R u80 Z785 80),(R u80 Z785 80)⟩,⟨(R u114 Z1746 114),(R (R Z5616 u63 63) u127 127),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R (R (R u114 Z2612 114) u118 118) u122 122),Z6696,(R (R (R u114 Z2612 114) u118 118) u122 122),(R (R (R u114 Z2612 114) u118 118) u122 122)⟩,⟨Z3862,(R Z7730 u88 88),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4350,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1056,(R Z5256 u100 100),Z1056,Z1056⟩,⟨(R u7 Z1984 7),(R (R Z5785 u63 63) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2897,Z6857,Z2897,Z2897⟩⟩,⟨⟨Z436,(R Z4624 u109 109),Z436,Z436⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z5365 u109 109),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2207,Z6076,Z2207,Z2207⟩,⟨Z3319,Z7163,Z3319,Z3319⟩⟩,⟨⟨(R u80 Z590 80),(R (R Z4825 u63 63) u127 127),(R u80 Z590 80),(R u80 Z590 80)⟩,⟨(R u62 Z1519 62),(R Z5513 u109 109),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u126 Z2393 126),Z6476,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3696,(R Z7580 u88 88),Z3696,Z3696⟩⟩,⟨⟨(R u80 Z807 80),(R (R Z4965 u63 63) u127 127),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R (R Z1816 u100 100) u103 103),(R Z5654 u100 100),(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨Z2648,Z6734,Z2648,Z2648⟩,⟨Z3990,Z7824,Z3990,Z3990⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4074 u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z907,(R (R Z5041 u63 63) u127 127),Z907,Z907⟩,⟨Z1837,(R Z5689 u100 100),Z1837,Z1837⟩,⟨(R u20 Z2684 20),Z6774,(R u20 Z2684 20),(R u20 Z2684 20)⟩⟩,⟨⟨Z294,Z4456,Z294,Z294⟩,⟨(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R (R Z5291 u63 63) u109 109) u127 127),(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R (R Z1126 u88 88) u94 94) u118 118)⟩,⟨Z2070,(R (R (R Z5836 u63 63) u109 109) u127 127),Z2070,Z2070⟩,⟨(R u121 Z2958 121),Z6882,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z485,Z4714,Z485,Z485⟩,⟨(R u28 Z1395 28),Z5401,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2244,Z6208,Z2244,Z2244⟩,⟨Z3388,Z7265,Z3388,Z3388⟩⟩,⟨⟨(R (R Z675 u16 16) u46 46),Z4856,(R (R Z675 u16 16) u46 46),(R (R Z675 u16 16) u46 46)⟩,⟨(R u28 Z1607 28),(R (R Z5550 u63 63) u127 127),(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z6580,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3758,Z7626,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4216,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z973 20),Z5206,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R (R Z1918 u103 103) u109 109),(R (R Z5724 u63 63) u127 127),(R (R Z1918 u103 103) u109 109),(R (R Z1918 u103 103) u109 109)⟩,⟨(R Z2767 u118 118),Z6810,(R Z2767 u118 118),(R Z2767 u118 118)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4506 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1172 71),Z5320,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2125 121),(R Z5910 u88 88),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3034 57),Z6968,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z523,Z4770,Z523,Z523⟩,⟨(R u28 (R u20 Z1412 20) 28),Z5441,(R u28 (R u20 Z1412 20) 28),(R u28 (R u20 Z1412 20) 28)⟩,⟨Z2260,Z6276,Z2260,Z2260⟩,⟨Z3519,Z7329,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z722 7),Z4885,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1703 65),(R Z5591 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2547 121),Z6652,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3828,(R Z7703 u88 88),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4298,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u28 (R u20 Z990 20) 28),Z5233,(R u28 (R u20 Z990 20) 28),(R u28 (R u20 Z990 20) 28)⟩,⟨Z1954,Z5754,Z1954,Z1954⟩,⟨Z2858,(R Z6832 u88 88),Z2858,Z2858⟩⟩,⟨⟨Z387,Z4578,Z387,Z387⟩,⟨(R u121 Z1271 121),Z5347,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2175,Z6020,Z2175,Z2175⟩,⟨Z3124,(R Z7084 u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u28 Z560 28),Z4796,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R Z1496 u94 94),Z5479,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2292 u100 100),Z6428,(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨Z3645,Z7535,Z3645,Z3645⟩⟩,⟨⟨(R u80 Z794 80),Z4928,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u114 Z1758 114),(R Z5628 u109 109),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2623,Z6712,Z2623,Z2623⟩,⟨Z3873,Z7772,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4366 u63 63) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1070,Z5261,Z1070,Z1070⟩,⟨(R u7 Z1992 7),(R (R (R Z5795 u63 63) u109 109) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2904 u64 64),Z6861,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨Z456,(R (R (R Z4646 u63 63) u109 109) u127 127),Z456,Z456⟩,⟨(R u28 Z1346 28),Z5371,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2217,Z6100,Z2217,Z2217⟩,⟨Z3325,Z7183,Z3325,Z3325⟩⟩,⟨⟨Z615,Z4833,Z615,Z615⟩,⟨Z1574,(R Z5521 u100 100),Z1574,Z1574⟩,⟨Z2402,Z6492,Z2402,Z2402⟩,⟨Z3712,(R Z7585 u88 88),Z3712,Z3712⟩⟩,⟨⟨(R u1 Z817 1),Z4977,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1821,(R (R (R Z5662 u63 63) u100 100) u127 127),Z1821,Z1821⟩,⟨Z2657,Z6741,Z2657,Z2657⟩,⟨Z4008,Z7830,Z4008,Z4008⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4024,Z7845,(R u1 Z15 1)⟩,⟨(R u65 Z847 65),(R Z4998 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1826,(R Z5670 u100 100),Z1826,Z1826⟩,⟨Z2662,(R Z6753 u88 88),Z2662,Z2662⟩⟩,⟨⟨Z267,(R Z4390 u109 109),Z267,Z267⟩,⟨Z1076,(R (R Z5267 u63 63) u127 127),Z1076,Z1076⟩,⟨Z2030,Z5812,Z2030,Z2030⟩,⟨(R (R Z2929 u88 88) u128 128),Z6868,(R (R Z2929 u88 88) u128 128),(R (R Z2929 u88 88) u128 128)⟩⟩,⟨⟨Z470,(R (R Z4669 u63 63) u127 127),Z470,Z470⟩,⟨Z1379,Z5379,Z1379,Z1379⟩,⟨Z2225,(R Z6128 u88 88),Z2225,Z2225⟩,⟨Z3341,Z7223,Z3341,Z3341⟩⟩,⟨⟨Z625,(R Z4839 u100 100),Z625,Z625⟩,⟨Z1582,(R Z5529 u100 100),Z1582,Z1582⟩,⟨Z2434,(R Z6513 u88 88),Z2434,Z2434⟩,⟨Z3719,Z7603,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4096,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z926 20),(R (R Z5055 u63 63) u127 127),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1844,(R (R (R Z5701 u63 63) u100 100) u127 127),Z1844,Z1844⟩,⟨Z2697,Z6798,Z2697,Z2697⟩⟩,⟨⟨(R u7 Z304 7),(R Z4474 u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1137 7),Z5307,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2079 u100 100) u103 103),(R (R Z5851 u63 63) u127 127),(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,⟨(R u121 Z2963 121),Z6912,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z490,(R (R Z4732 u63 63) u127 127),Z490,Z490⟩,⟨(R u28 Z1401 28),Z5413,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2249,Z6224,Z2249,Z2249⟩,⟨Z3427,Z7275,Z3427,Z3427⟩⟩,⟨⟨Z683,Z4864,Z683,Z683⟩,⟨(R u1 Z1666 1),(R (R Z5571 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2491,Z6600,Z2491,Z2491⟩,⟨Z3763,Z7632,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4244,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u28 (R u20 Z978 20) 28),Z5218,(R u28 (R u20 Z978 20) 28),(R u28 (R u20 Z978 20) 28)⟩,⟨Z1924,Z5734,Z1924,Z1924⟩,⟨(R u62 Z2781 62),Z6815,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z337 7),Z4520,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u20 Z1195 20),Z5333,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R Z2159 u46 46),Z5968,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z3059 121),(R Z6990 u88 88),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z540,(R Z4776 u109 109),Z540,Z540⟩,⟨Z1455,(R Z5450 u100 100),Z1455,Z1455⟩,⟨Z2272,Z6352,Z2272,Z2272⟩,⟨Z3569,Z7496,Z3569,Z3569⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z4897 u63 63) u127 127),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1714,Z5604,Z1714,Z1714⟩,⟨(R u114 Z2590 114),Z6672,(R u114 Z2590 114),(R u114 Z2590 114)⟩,⟨Z3839,(R Z7714 u88 88),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z4312 u63 63) u127 127),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1044,(R (R Z5246 u63 63) u127 127),Z1044,Z1044⟩,⟨Z1968,(R (R (R Z5767 u63 63) u109 109) u127 127),Z1968,Z1968⟩,⟨(R (R Z2875 u103 103) u127 127),(R Z6837 u88 88),(R (R Z2875 u103 103) u127 127),(R (R Z2875 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z421 65),Z4596,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1280 121),(R Z5353 u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2186 u122 122),Z6040,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7119 u88 88),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z574,Z4809,Z574,Z574⟩,⟨(R u62 Z1507 62),(R (R (R Z5487 u63 63) u109 109) u127 127),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R Z2316 u46 46),Z6444,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3663,Z7561,Z3663,Z3663⟩⟩,⟨⟨(R u80 Z799 80),(R (R Z4936 u63 63) u127 127),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1788,(R (R Z5646 u63 63) u127 127),Z1788,Z1788⟩,⟨Z2638,Z6722,Z2638,Z2638⟩,⟨Z3878,Z7801,Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4044,Z7851,(R u65 Z19 65)⟩,⟨(R u65 Z854 65),(R (R Z5011 u63 63) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1830,(R Z5677 u100 100),Z1830,Z1830⟩,⟨Z2666,Z6759,Z2666,Z2666⟩⟩,⟨⟨Z271,(R (R Z4418 u63 63) u127 127),Z271,Z271⟩,⟨Z1088,Z5275,Z1088,Z1088⟩,⟨Z2044,(R (R Z5816 u63 63) u127 127),Z2044,Z2044⟩,⟨(R u57 Z2940 57),Z6875,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z478,Z4696,Z478,Z478⟩,⟨Z1387,Z5388,Z1387,Z1387⟩,⟨Z2237,Z6168,Z2237,Z2237⟩,⟨Z3372,Z7233,Z3372,Z3372⟩⟩,⟨⟨(R Z647 u109 109),(R Z4844 u100 100),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1591,Z5537,Z1591,Z1591⟩,⟨(R (R Z2452 u103 103) u127 127),(R Z6519 u88 88),(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,⟨Z3735,Z7613,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4120 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z964 u84 84),Z5197,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1879,(R Z5705 u100 100),Z1879,Z1879⟩,⟨Z2723,Z6802,Z2723,Z2723⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4484 u100 100) u109 109),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1145 7),(R (R Z5311 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2086 57),(R (R Z5868 u63 63) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6955,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z497,Z4737,Z497,Z497⟩,⟨(R u28 (R u20 Z1405 20) 28),(R (R Z5417 u63 63) u127 127),(R u28 (R u20 Z1405 20) 28),(R u28 (R u20 Z1405 20) 28)⟩,⟨Z2253,Z6245,Z2253,Z2253⟩,⟨Z3452,Z7287,Z3452,Z3452⟩⟩,⟨⟨(R u80 Z691 80),Z4872,(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R u65 Z1689 65),Z5582,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2501 u128 128),Z6620,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3801,Z7680,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4254,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u20 Z982 20),Z5224,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1937,(R (R Z5746 u63 63) u127 127),Z1937,Z1937⟩,⟨Z2825,Z6820,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z344 7),Z4546,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1235,(R (R Z5339 u63 63) u127 127),Z1235,Z1235⟩,⟨Z2163,(R Z5988 u88 88),Z2163,Z2163⟩,⟨(R Z3092 u64 64),Z7032,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z545,(R (R Z4783 u63 63) u127 127),Z545,Z545⟩,⟨Z1469,Z5457,Z1469,Z1469⟩,⟨Z2280,Z6392,Z2280,Z2280⟩,⟨Z3596,Z7500,Z3596,Z3596⟩⟩,⟨⟨(R u71 Z748 71),Z4901,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1735 u50 50),Z5608,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R (R (R u114 Z2608 114) u118 118) u122 122),Z6688,(R (R (R u114 Z2608 114) u118 118) u122 122),(R (R (R u114 Z2608 114) u118 118) u122 122)⟩,⟨Z3859,(R Z7727 u88 88),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),Z4330,(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨Z1051,(R Z5251 u100 100),Z1051,Z1051⟩,⟨(R Z1975 u118 118),Z5781,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2884,Z6850,Z2884,Z2884⟩⟩,⟨⟨(R u65 Z428 65),Z4610,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1313,(R Z5360 u100 100),Z1313,Z1313⟩,⟨Z2196,(R Z6060 u88 88),Z2196,Z2196⟩,⟨(R u126 Z3198 126),Z7153,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u80 Z583 80),(R Z4818 u109 109),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R u62 Z1515 62),(R (R Z5505 u63 63) u127 127),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u126 Z2388 126),Z6464,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3674,Z7572,Z3674,Z3674⟩⟩,⟨⟨(R u80 Z804 80),Z4947,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R Z5651 u63 63) u127 127),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2645,Z6729,Z2645,Z2645⟩,⟨Z3974,Z7813,Z3974,Z3974⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4058,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z875 20),(R (R Z5028 u63 63) u127 127),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1834,(R (R Z5684 u100 100) u109 109),Z1834,Z1834⟩,⟨(R u20 Z2675 20),Z6766,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨Z291,Z4428,Z291,Z291⟩,⟨Z1108,(R (R Z5284 u63 63) u127 127),Z1108,Z1108⟩,⟨Z2053,(R Z5832 u109 109),Z2053,Z2053⟩,⟨(R u121 Z2955 121),Z6879,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z482,(R (R Z4707 u63 63) u127 127),Z482,Z482⟩,⟨(R Z1391 u92 92),(R Z5395 u109 109),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2241,Z6188,Z2241,Z2241⟩,⟨Z3384,Z7261,Z3384,Z3384⟩⟩,⟨⟨Z652,(R (R (R Z4848 u63 63) u100 100) u127 127),Z652,Z652⟩,⟨(R Z1604 u127 127),(R (R Z5541 u63 63) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R Z6528 u88 88),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3741,Z7618,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4206 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z969,Z5203,Z969,Z969⟩,⟨Z1895,Z5715,Z1895,Z1895⟩,⟨Z2761,Z6806,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z324 71),(R Z4500 u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1167 71),Z5317,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2117 121),(R (R Z5872 u63 63) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3022 57),Z6965,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z518,(R (R Z4750 u63 63) u127 127),Z518,Z518⟩,⟨(R u28 (R u20 Z1409 20) 28),(R (R Z5430 u63 63) u127 127),(R u28 (R u20 Z1409 20) 28),(R u28 (R u20 Z1409 20) 28)⟩,⟨Z2257,Z6264,Z2257,Z2257⟩,⟨Z3503,Z7320,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z716 7),(R Z4879 u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1698 65),(R (R Z5586 u63 63) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u114 Z2541 114) 121),Z6636,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,⟨Z3824,(R Z7697 u88 88),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4280,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u28 (R u20 Z987 20) 28),Z5230,(R u28 (R u20 Z987 20) 28),(R u28 (R u20 Z987 20) 28)⟩,⟨(R Z1950 u46 46),Z5750,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R Z2851 u63 63),Z6827,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4556,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u121 Z1265 121),Z5343,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2169,Z6008,Z2169,Z2169⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z7046,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u28 Z554 28),Z4792,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1485,Z5466,Z1485,Z1485⟩,⟨(R Z2289 u100 100),Z6416,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3620,(R Z7518 u88 88),Z3620,Z3620⟩⟩,⟨⟨(R u80 Z787 80),Z4924,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u114 Z1755 114),(R Z5617 u109 109),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2613,Z6700,Z2613,Z2613⟩,⟨Z3863,(R Z7731 u88 88),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4358,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1058,(R (R (R Z5257 u63 63) u100 100) u127 127),Z1058,Z1058⟩,⟨(R u7 Z1986 7),(R (R Z5787 u63 63) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2899 u64 64),Z6858,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨Z440,(R Z4636 u109 109),Z440,Z440⟩,⟨(R (R Z1339 u94 94) u122 122),Z5366,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2210,Z6084,Z2210,Z2210⟩,⟨Z3320,Z7167,Z3320,Z3320⟩⟩,⟨⟨(R Z596 u92 92),(R Z4826 u100 100),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u62 Z1520 62),Z5517,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u126 Z2394 126),Z6480,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3707,(R Z7582 u88 88),Z3707,Z3707⟩⟩,⟨⟨(R u80 Z808 80),Z4966,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R Z1817 u103 103),(R (R Z5655 u100 100) u109 109),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2649,Z6735,Z2649,Z2649⟩,⟨Z4000,Z7825,Z4000,Z4000⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4076 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u114 Z908 114),(R (R Z5050 u63 63) u127 127),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z1838,(R Z5691 u100 100),Z1838,Z1838⟩,⟨(R u20 Z2685 20),Z6778,(R u20 Z2685 20),(R u20 Z2685 20)⟩⟩,⟨⟨Z295,Z4458,Z295,Z295⟩,⟨(R (R Z1127 u94 94) u118 118),Z5294,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2072,(R (R (R Z5837 u63 63) u109 109) u127 127),Z2072,Z2072⟩,⟨(R u121 Z2959 121),Z6883,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z486,Z4716,Z486,Z486⟩,⟨(R u28 (R u20 Z1396 20) 28),(R (R Z5402 u63 63) u127 127),(R u28 (R u20 Z1396 20) 28),(R u28 (R u20 Z1396 20) 28)⟩,⟨Z2245,Z6212,Z2245,Z2245⟩,⟨Z3390,Z7266,Z3390,Z3390⟩⟩,⟨⟨(R (R Z678 u16 16) u46 46),Z4857,(R (R Z678 u16 16) u46 46),(R (R Z678 u16 16) u46 46)⟩,⟨(R u28 Z1611 28),(R (R Z5558 u63 63) u127 127),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R u80 Z2484 80),Z6584,(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3759,Z7627,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4220,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z974 20),(R (R Z5207 u63 63) u127 127),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R (R Z1919 u103 103) u109 109),(R Z5728 u109 109),(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,⟨(R Z2769 u118 118),Z6811,(R Z2769 u118 118),(R Z2769 u118 118)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4508 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1174 71),Z5322,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2131 u109 109),Z5930,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u121 Z3046 121),Z6976,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z525,(R Z4772 u100 100),Z525,Z525⟩,⟨(R u28 Z1413 28),(R (R Z5442 u63 63) u127 127),(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨Z2261,Z6281,Z2261,Z2261⟩,⟨Z3524,Z7334,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z723 7),Z4886,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1704 65),(R Z5595 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2548 121),Z6656,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3829,(R Z7705 u88 88),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z141,Z4302,Z141,Z141⟩,⟨Z1023,(R (R Z5234 u63 63) u127 127),Z1023,Z1023⟩,⟨Z1955,Z5757,Z1955,Z1955⟩,⟨Z2864,(R Z6833 u88 88),Z2864,Z2864⟩⟩,⟨⟨(R u1 Z392 1),Z4582,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1274 121),Z5349,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2177,Z6024,Z2177,Z2177⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7091,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z561,Z4797,Z561,Z561⟩,⟨(R Z1497 u94 94),(R (R Z5480 u63 63) u127 127),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2293 u100 100),Z6429,(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨Z3647,Z7547,Z3647,Z3647⟩⟩,⟨⟨(R u80 Z795 80),Z4932,(R u80 Z795 80),(R u80 Z795 80)⟩,⟨(R Z1760 u100 100),(R (R (R Z5631 u63 63) u109 109) u127 127),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2632,Z6717,Z2632,Z2632⟩,⟨Z3874,Z7778,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4368 u63 63) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1072,Z5263,Z1072,Z1072⟩,⟨(R u7 Z1993 7),Z5798,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2910,Z6864,Z2910,Z2910⟩⟩,⟨⟨Z459,(R (R (R Z4648 u63 63) u109 109) u127 127),Z459,Z459⟩,⟨(R u28 Z1347 28),(R (R Z5372 u63 63) u127 127),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2219,Z6104,Z2219,Z2219⟩,⟨Z3326,Z7185,Z3326,Z3326⟩⟩,⟨⟨Z620,Z4835,Z620,Z620⟩,⟨(R Z1577 u63 63),(R Z5522 u100 100),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2412,(R Z6500 u88 88),Z2412,Z2412⟩,⟨Z3713,(R Z7586 u88 88),Z3713,Z3713⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4978 u63 63) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1822,(R Z5663 u100 100),Z1822,Z1822⟩,⟨Z2658,Z6743,Z2658,Z2658⟩,⟨Z4010,Z7838,Z4010,Z4010⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4030,Z7846,(R u1 Z16 1)⟩,⟨(R u65 Z849 65),(R Z5000 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1827,(R (R (R Z5671 u63 63) u100 100) u127 127),Z1827,Z1827⟩,⟨Z2663,Z6755,Z2663,Z2663⟩⟩,⟨⟨Z268,(R Z4392 u109 109),Z268,Z268⟩,⟨Z1077,Z5268,Z1077,Z1077⟩,⟨Z2041,(R (R Z5813 u63 63) u127 127),Z2041,Z2041⟩,⟨(R (R (R Z2930 u88 88) u118 118) u128 128),Z6869,(R (R (R Z2930 u88 88) u118 118) u128 128),(R (R (R Z2930 u88 88) u118 118) u128 128)⟩⟩,⟨⟨Z472,(R (R Z4670 u63 63) u127 127),Z472,Z472⟩,⟨Z1381,Z5380,Z1381,Z1381⟩,⟨Z2230,Z6136,Z2230,Z2230⟩,⟨Z3351,Z7224,Z3351,Z3351⟩⟩,⟨⟨Z628,(R Z4840 u100 100),Z628,Z628⟩,⟨Z1584,(R Z5530 u100 100),Z1584,Z1584⟩,⟨(R (R (R Z2448 u103 103) u109 109) u127 127),(R Z6515 u88 88),(R (R (R Z2448 u103 103) u109 109) u127 127),(R (R (R Z2448 u103 103) u109 109) u127 127)⟩,⟨Z3721,Z7605,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4108,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z943,(R (R Z5056 u63 63) u127 127),Z943,Z943⟩,⟨Z1871,(R Z5702 u100 100),Z1871,Z1871⟩,⟨(R u114 Z2703 114),Z6799,(R u114 Z2703 114),(R u114 Z2703 114)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4476 u100 100),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1139 7),Z5308,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2080 u103 103),(R (R Z5852 u63 63) u127 127),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6914,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z491,Z4734,Z491,Z491⟩,⟨(R u28 (R u20 Z1402 20) 28),(R (R Z5414 u63 63) u127 127),(R u28 (R u20 Z1402 20) 28),(R u28 (R u20 Z1402 20) 28)⟩,⟨Z2250,Z6232,Z2250,Z2250⟩,⟨Z3443,Z7278,Z3443,Z3443⟩⟩,⟨⟨Z685,Z4866,Z685,Z685⟩,⟨(R u1 Z1672 1),Z5578,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u80 Z2493 80),Z6604,(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3784,(R Z7639 u88 88),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4246,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u28 (R u20 Z979 20) 28),(R (R Z5221 u63 63) u127 127),(R u28 (R u20 Z979 20) 28),(R u28 (R u20 Z979 20) 28)⟩,⟨Z1925,Z5736,Z1925,Z1925⟩,⟨(R u62 Z2786 62),Z6816,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4524 u109 109),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1197,Z5335,Z1197,Z1197⟩,⟨Z2160,Z5976,Z2160,Z2160⟩,⟨(R u121 Z3060 121),Z7012,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z541,Z4780,Z541,Z541⟩,⟨Z1459,(R Z5451 u100 100),Z1459,Z1459⟩,⟨Z2274,(R Z6360 u88 88),Z2274,Z2274⟩,⟨Z3570,Z7497,Z3570,Z3570⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4898,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1723,Z5605,Z1723,Z1723⟩,⟨(R u114 Z2596 114),Z6676,(R u114 Z2596 114),(R u114 Z2596 114)⟩,⟨Z3840,(R Z7716 u88 88),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4318,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1046,(R Z5248 u100 100),Z1046,Z1046⟩,⟨(R Z1971 u118 118),Z5770,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R Z2876 u103 103) u127 127),(R Z6838 u88 88),(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z422 65),Z4602,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1288,(R Z5354 u100 100),Z1288,Z1288⟩,⟨(R Z2187 u122 122),Z6048,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u62 Z3183 62),(R Z7124 u88 88),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨Z576,Z4810,Z576,Z576⟩,⟨(R u62 Z1509 62),Z5490,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2318 u46 46),Z6448,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3666,Z7562,Z3666,Z3666⟩⟩,⟨⟨(R u80 Z800 80),Z4938,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1790,Z5648,Z1790,Z1790⟩,⟨Z2640,Z6723,Z2640,Z2640⟩,⟨Z3879,Z7804,Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4046 u63 63) u127 127),Z7852,(R u65 Z20 65)⟩,⟨(R u65 Z856 65),Z5019,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1831,(R Z5678 u100 100),Z1831,Z1831⟩,⟨Z2672,Z6760,Z2672,Z2672⟩⟩,⟨⟨Z287,(R (R Z4420 u63 63) u127 127),Z287,Z287⟩,⟨Z1098,(R (R Z5276 u63 63) u127 127),Z1098,Z1098⟩,⟨Z2047,(R Z5819 u109 109),Z2047,Z2047⟩,⟨(R u57 Z2943 57),Z6876,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z479,Z4698,Z479,Z479⟩,⟨(R Z1388 u92 92),(R (R Z5389 u63 63) u127 127),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2238,Z6172,Z2238,Z2238⟩,⟨Z3373,Z7235,Z3373,Z3373⟩⟩,⟨⟨(R Z649 u109 109),(R Z4845 u100 100),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R Z1601 u127 127),Z5538,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R (R (R Z2453 u103 103) u109 109) u127 127),(R Z6520 u88 88),(R (R (R Z2453 u103 103) u109 109) u127 127),(R (R (R Z2453 u103 103) u109 109) u127 127)⟩,⟨Z3737,Z7614,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4197,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z966 u84 84),Z5198,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1885,(R (R (R Z5706 u63 63) u100 100) u127 127),Z1885,Z1885⟩,⟨Z2735,Z6803,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z319 71),(R Z4486 u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1146 7),(R (R Z5312 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2089 57),Z5869,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3018,Z6957,Z3018,Z3018⟩⟩,⟨⟨Z503,(R Z4739 u100 100),Z503,Z503⟩,⟨(R u28 Z1406 28),Z5418,(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨Z2254,Z6248,Z2254,Z2254⟩,⟨Z3456,Z7288,Z3456,Z3456⟩⟩,⟨⟨(R u80 Z693 80),Z4873,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u65 Z1692 65),(R (R Z5583 u63 63) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2518 57),Z6624,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3803,Z7682,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4264,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z983 20),Z5226,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1943,Z5747,Z1943,Z1943⟩,⟨Z2826,Z6822,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4550 u63 63) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1239 57),(R Z5340 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2164,Z5996,Z2164,Z2164⟩,⟨Z3105,Z7033,Z3105,Z3105⟩⟩,⟨⟨Z546,(R Z4787 u100 100),Z546,Z546⟩,⟨Z1470,Z5460,Z1470,Z1470⟩,⟨Z2281,Z6400,Z2281,Z2281⟩,⟨Z3608,Z7508,Z3608,Z3608⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4903 u63 63) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1743,Z5610,Z1743,Z1743⟩,⟨(R (R u114 Z2610 114) u122 122),Z6692,(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,⟨Z3860,(R Z7728 u88 88),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z194,Z4334,Z194,Z194⟩,⟨Z1053,(R Z5254 u100 100),Z1053,Z1053⟩,⟨(R Z1976 u118 118),(R (R Z5782 u63 63) u127 127),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2885,Z6852,Z2885,Z2885⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4618 u63 63) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1322,(R Z5361 u100 100),Z1322,Z1322⟩,⟨Z2198,Z6068,Z2198,Z2198⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128),Z7154,(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128)⟩⟩,⟨⟨(R u80 Z585 80),Z4822,(R u80 Z585 80),(R u80 Z585 80)⟩,⟨(R u62 Z1516 62),(R (R Z5507 u63 63) u127 127),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u126 Z2390 126),Z6468,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3675,Z7573,Z3675,Z3675⟩⟩,⟨⟨(R u80 Z805 80),Z4950,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z5652 u63 63) u127 127),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2646,Z6730,Z2646,Z2646⟩,⟨Z3986,Z7815,Z3986,Z3986⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4068,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u114 Z897 114),(R Z5033 u109 109),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1835,(R (R Z5685 u100 100) u109 109),Z1835,Z1835⟩,⟨(R u20 Z2676 20),Z6770,(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨Z292,(R Z4440 u109 109),Z292,Z292⟩,⟨(R (R Z1123 u88 88) u94 94),(R Z5288 u109 109),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2054,(R Z5833 u109 109),Z2054,Z2054⟩,⟨(R u121 Z2956 121),Z6880,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z483,(R (R Z4708 u63 63) u127 127),Z483,Z483⟩,⟨(R Z1392 u92 92),(R (R (R Z5396 u63 63) u109 109) u127 127),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2242,(R Z6192 u88 88),Z2242,Z2242⟩,⟨Z3385,Z7262,Z3385,Z3385⟩⟩,⟨⟨Z657,Z4850,Z657,Z657⟩,⟨(R Z1605 u127 127),Z5544,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),(R Z6532 u88 88),(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3754,Z7623,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4208 u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z971 20),Z5204,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1897,(R (R Z5716 u63 63) u127 127),Z1897,Z1897⟩,⟨Z2764,(R Z6807 u88 88),Z2764,Z2764⟩⟩,⟨⟨(R u71 Z325 71),(R Z4502 u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1169 71),Z5318,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2119 121),Z5874,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3032 57),Z6966,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z519,Z4768,Z519,Z519⟩,⟨(R u28 Z1410 28),(R Z5431 u100 100),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2258,Z6268,Z2258,Z2258⟩,⟨Z3505,Z7326,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z719 7),(R Z4881 u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1700 65),(R Z5588 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u114 Z2542 114) 121),Z6644,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,⟨Z3826,(R Z7700 u88 88),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4286,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u28 (R u20 Z988 20) 28),Z5231,(R u28 (R u20 Z988 20) 28),(R u28 (R u20 Z988 20) 28)⟩,⟨Z1951,(R (R Z5751 u63 63) u127 127),Z1951,Z1951⟩,⟨Z2852,(R Z6830 u88 88),Z2852,Z2852⟩⟩,⟨⟨(R u71 Z367 71),Z4562,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1268 121),(R Z5344 u109 109),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2171,Z6012,Z2171,Z2171⟩,⟨(R (R Z3121 u92 92) u122 122),Z7048,(R (R Z3121 u92 92) u122 122),(R (R Z3121 u92 92) u122 122)⟩⟩,⟨⟨Z555,Z4794,Z555,Z555⟩,⟨Z1487,(R (R Z5472 u63 63) u127 127),Z1487,Z1487⟩,⟨(R Z2290 u100 100),Z6420,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3632,(R Z7519 u88 88),Z3632,Z3632⟩⟩,⟨⟨(R u80 Z788 80),(R Z4925 u100 100),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1756,Z5623,Z1756,Z1756⟩,⟨Z2619,Z6704,Z2619,Z2619⟩,⟨Z3866,(R Z7732 u88 88),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4362,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1060,Z5258,Z1060,Z1060⟩,⟨(R u7 Z1987 7),(R (R Z5788 u63 63) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2900 u64 64),Z6859,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨Z452,(R Z4640 u109 109),Z452,Z452⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z5369,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2212,Z6088,Z2212,Z2212⟩,⟨Z3322,Z7168,Z3322,Z3322⟩⟩,⟨⟨Z599,Z4829,Z599,Z599⟩,⟨Z1553,Z5519,Z1553,Z1553⟩,⟨(R Z2396 u109 109),Z6484,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3708,(R Z7583 u88 88),Z3708,Z3708⟩⟩,⟨⟨(R u80 Z809 80),Z4972,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1819,(R Z5659 u100 100),Z1819,Z1819⟩,⟨Z2655,(R Z6737 u88 88),Z2655,Z2655⟩,⟨(R Z4002 u100 100),Z7827,(R Z4002 u100 100),(R Z4002 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4082,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u114 Z909 114),Z5052,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1839,(R (R (R Z5692 u63 63) u100 100) u127 127),Z1839,Z1839⟩,⟨(R u20 Z2686 20),Z6793,(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨Z296,Z4464,Z296,Z296⟩,⟨(R (R (R Z1128 u88 88) u94 94) u118 118),Z5296,(R (R (R Z1128 u88 88) u94 94) u118 118),(R (R (R Z1128 u88 88) u94 94) u118 118)⟩,⟨Z2076,(R (R Z5846 u63 63) u127 127),Z2076,Z2076⟩,⟨(R u121 Z2960 121),Z6901,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z487,(R (R Z4718 u63 63) u127 127),Z487,Z487⟩,⟨(R u28 Z1397 28),Z5409,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2246,Z6213,Z2246,Z2246⟩,⟨Z3415,Z7267,Z3415,Z3415⟩⟩,⟨⟨(R u80 Z679 80),(R (R Z4858 u63 63) u127 127),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128),(R Z5562 u109 109),(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128)⟩,⟨Z2485,Z6588,Z2485,Z2485⟩,⟨Z3760,Z7628,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4224 u109 109),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u28 (R u20 Z975 20) 28),Z5211,(R u28 (R u20 Z975 20) 28),(R u28 (R u20 Z975 20) 28)⟩,⟨(R (R Z1921 u103 103) u109 109),(R Z5729 u109 109),(R (R Z1921 u103 103) u109 109),(R (R Z1921 u103 103) u109 109)⟩,⟨(R Z2770 u118 118),Z6812,(R Z2770 u118 118),(R Z2770 u118 118)⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R (R (R Z4510 u63 63) u100 100) u127 127),(R (R u71 Z333 71) u103 103),(R (R u71 Z333 71) u103 103)⟩,⟨(R u71 Z1175 71),(R (R Z5326 u63 63) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2136,Z5956,Z2136,Z2136⟩,⟨(R u121 Z3047 121),Z6978,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z529,Z4773,Z529,Z529⟩,⟨(R u28 (R u20 Z1414 20) 28),(R Z5443 u100 100),(R u28 (R u20 Z1414 20) 28),(R u28 (R u20 Z1414 20) 28)⟩,⟨Z2262,Z6284,Z2262,Z2262⟩,⟨Z3531,Z7489,Z3531,Z3531⟩⟩,⟨⟨(R u7 Z725 7),Z4887,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1706,(R Z5596 u100 100),Z1706,Z1706⟩,⟨(R u121 Z2550 121),Z6660,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3830,(R Z7707 u88 88),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4306,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1032,Z5240,Z1032,Z1032⟩,⟨Z1957,Z5759,Z1957,Z1957⟩,⟨(R (R Z2872 u103 103) u127 127),(R Z6834 u88 88),(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4588 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1276 121),Z5350,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2180,Z6028,Z2180,Z2180⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7100,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u28 Z562 28),(R (R Z4798 u63 63) u127 127),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R Z1498 u94 94),(R Z5481 u109 109),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R Z2294 u100 100),Z6432,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3653,Z7548,Z3653,Z3653⟩⟩,⟨⟨(R u80 Z796 80),Z4933,(R u80 Z796 80),(R u80 Z796 80)⟩,⟨Z1765,Z5636,Z1765,Z1765⟩,⟨Z2634,Z6718,Z2634,Z2634⟩,⟨Z3875,Z7792,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4372,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1073,Z5264,Z1073,Z1073⟩,⟨(R u7 Z1995 7),Z5800,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2925 u118 118) u128 128),Z6865,(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩⟩,⟨⟨Z461,Z4654,Z461,Z461⟩,⟨(R u28 Z1349 28),Z5373,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2220,Z6108,Z2220,Z2220⟩,⟨Z3333,(R Z7216 u88 88),Z3333,Z3333⟩⟩,⟨⟨Z621,Z4836,Z621,Z621⟩,⟨(R Z1579 u63 63),(R (R Z5524 u100 100) u109 109),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2414,(R Z6504 u88 88),Z2414,Z2414⟩,⟨Z3715,(R Z7587 u88 88),Z3715,Z3715⟩⟩,⟨⟨(R u65 Z840 65),Z4989,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1823,(R Z5665 u100 100),Z1823,Z1823⟩,⟨Z2659,Z6744,Z2659,Z2659⟩,⟨Z4014,Z7840,Z4014,Z4014⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29392 ok29392)
