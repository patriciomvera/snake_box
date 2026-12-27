import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s15677 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1044931879700398088) (lf 155653) (lf 155653)) (lf 3959873587) (lf 7986798679) (lf 1026920781873332264)) (node (node (lf 46731190542357) (lf 1044931881713664038) (lf 46731190542357) (lf 46731190542357)) (lf 125908377247941) (lf 3440993) (lf 125358688272470)) (node (lf 1279039888305586188) (lf 119861130461395) (lf 1035944469373550603) (lf 128654941028404)) (node (lf 11745435815) (lf 15772459235) (lf 1026940572009185304) (lf 117661435363414))) (node (node (node (lf 92919001391241) (lf 999917873928060940) (lf 92919001391241) (lf 92919001391241)) (lf 4228309031) (lf 3227913) (lf 1026938374059638824)) (node (node (lf 84023517438318590189256710) (lf 972891880533131312) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1477224663142154308) (lf 3506553) (lf 819754093060210740)) (node (lf 12819112095) (lf 12618104419007622332438) (lf 756688305114120216) (lf 1053958873251741750)) (node (lf 97318121808009) (lf 131407277777095) (lf 819740898920677404) (lf 125358553628756))) (node (node (node (lf 112160656195725) (lf 972865490508840982) (lf 112160656195725) (lf 112160656195725)) (lf 8120623129) (lf 3195173) (lf 125356406571060)) (node (node (lf 18143619751945) (lf 1071984267951456326) (lf 18143619751945) (lf 18143619751945)) (lf 112713499443340) (lf 85769960259595) (lf 963869282075738164)) (node (lf 10805813393) (lf 119311374647448) (lf 7896017195049270280216) (lf 125356808405050)) (node (lf 97318390292645) (lf 130857656139946) (lf 1026940572277620764) (lf 125358956281946))) (node (node (node (lf 3288473609) (lf 8781587012478017601562) (lf 3288473609) (lf 3288473609)) (lf 102816283967642) (lf 3490121) (lf 15302230088)) (node (lf 972865490711117960) (lf 1712209) (lf 1035926877187244043) (lf 1026938374864945204)) (node (lf 11611218085) (lf 6510338135) (lf 963853888912949272) (lf 981902372551442504)) (node (lf 16040468655) (lf 1666396739890462770) (lf 6715425583125804515368) (lf 972859992011096072)))) (node (node (node (node (lf 1409359877) (lf 1044943974328483848) (lf 1409359877) (lf 1409359877)) (lf 12550856883) (lf 16577781943) (lf 837761897721184296)) (node (node (lf 99516339658901) (lf 972891879862042662) (lf 99516339658901) (lf 99516339658901)) (lf 125358554316997) (lf 3457383) (lf 1035947772606201946)) (node (lf 88521223348365) (lf 186922681532436) (lf 1035947767908483083) (lf 954863182198407222)) (node (lf 1035927981531660455) (lf 1925347) (lf 83570937561112) (lf 15705342156))) (node (node (node (lf 11275534473) (lf 972865490374623252) (lf 11275534473) (lf 11275534473)) (lf 100617327796375) (lf 3244303) (lf 125355600642088)) (node (node (lf 118209782161559) (lf 1071984266475061296) (lf 118209782161559) (lf 118209782161559)) (lf 129207314784459) (lf 3359103) (lf 8043600170231632674868)) (node (lf 14966579355) (lf 135804250415303) (lf 1026913084218081304) (lf 963870383869182006)) (node (lf 792726454291169416) (lf 128108608413863) (lf 85768350007324) (lf 1026940576169934934))) (node (node (node (lf 1302673) (lf 972868789043773462) (lf 1302673) (lf 1302673)) (lf 8120508441) (lf 3178801) (lf 100067101442102)) (node (node (lf 88520954929301) (lf 1071975472529522768) (lf 88520954929301) (lf 88520954929301)) (lf 6375989319) (lf 102266124582923) (lf 1035926877187407924)) (node (lf 1400997) (lf 1558297154224275530) (lf 1053941279052169240) (lf 112162669264954)) (node (lf 96768634470564) (lf 909415) (lf 85769960816668) (lf 15705342048))) (node (node (node (lf 10805715085) (lf 1044939577892519968) (lf 10805715085) (lf 10805715085)) (lf 12819325103) (lf 3490133) (lf 117661435789398)) (node (lf 120407194837147) (lf 5436416017) (lf 1035927976698888203) (lf 1026940573888233524)) (node (lf 15369347237) (lf 122610177982670) (lf 83570937364504) (lf 125358956036168)) (node (lf 16040583343) (lf 1859795) (lf 7896017203845363302440) (lf 7231862342004387381256)))) (node (node (node (node (lf 2483134469) (lf 127557845450760) (lf 2483134469) (lf 2483134469)) (lf 3557072917) (lf 7986864223) (lf 92365419773992)) (node (node (lf 98966516727957) (lf 1071984265803972646) (lf 98966516727957) (lf 98966516727957)) (lf 14362984647) (lf 3391859) (lf 126455380754528)) (node (lf 87971467526284) (lf 118761551708356) (lf 126459138850827) (lf 100063611781174)) (node (lf 2751782921) (lf 127558718603460) (lf 1026913084486516764) (lf 8043744303011894837332))) (node (node (node (lf 614411) (lf 1044931880505704468) (lf 614411) (lf 614411)) (lf 1107989974220161174) (lf 3227927) (lf 125355600838696)) (node (node (lf 117659959230615) (lf 1044949475913236548) (lf 117659959230615) (lf 117659959230615)) (lf 128657491853515) (lf 3506559) (lf 1053942380442861620)) (node (lf 1318945) (lf 9076798002144061571270) (lf 94568201125912) (lf 981884782378696758)) (node (lf 1400875) (lf 9076870068535266164902) (lf 125358017052700) (lf 117655798022230))) (node (node (node (lf 1695903) (lf 972881983183503382) (lf 1695903) (lf 1695903)) (lf 1414164371814629402) (lf 3424567) (lf 981884785868357686)) (node (node (lf 88520954912905) (lf 130857454731374) (lf 88520954912905) (lf 88520954912905)) (lf 16040730831) (lf 11543511051) (lf 128656552132660)) (node (lf 1466535) (lf 122610245001371) (lf 8043600154838469885976) (lf 125356808798266)) (node (lf 3288719399) (lf 131407344877742) (lf 819749701456150568) (lf 15704457312))) (node (node (node (lf 11879456905) (lf 7674593222366639472676) (lf 11879456905) (lf 11879456905)) (lf 105015911309471) (lf 3490135) (lf 126457528811622)) (node (lf 119857371906203) (lf 14027423888) (lf 954865381221548043) (lf 125356405948468)) (node (lf 125906229469349) (lf 122609909481630) (lf 1053958871238475800) (lf 126459138850888)) (node (lf 11879702697) (lf 2023543) (lf 1053941280125911080) (lf 7010510420318724866056)))) (node (node (node (node (lf 581639) (lf 1044925282898968588) (lf 581639) (lf 581639)) (lf 12148162708) (lf 210014640521278) (lf 125358017151016)) (node (node (lf 954862087519273109) (lf 7674728336952530599984) (lf 954862087519273109) (lf 954862087519273109)) (lf 44535120453701) (lf 3408249) (lf 15302230136)) (node (lf 6375612447) (lf 1761367) (lf 1026906487148216344) (lf 8043735279319965663286)) (node (lf 3288670217) (lf 1892455) (lf 6715425576528734748700) (lf 1053962173799940180))) (node (node (node (lf 112710479126669) (lf 8191291198819703324692) (lf 112710479126669) (lf 112710479126669)) (lf 3691421721) (lf 3178785) (lf 112162267037748)) (node (node (lf 1677910037) (lf 1044949476047454278) (lf 1677910037) (lf 1677910037)) (lf 114912724033677) (lf 837755296490422283) (lf 1053944579466149940)) (node (lf 10805829789) (lf 9076798002144061472918) (lf 94568201519128) (lf 128658162761782)) (node (lf 15772000427) (lf 128108541542568) (lf 954848890963263516) (lf 1035945570093285462))) (node (node (node (lf 1140957193) (lf 1044949472826228758) (lf 1140957193) (lf 1140957193)) (lf 105015911211163) (lf 3391803) (lf 100067101835318)) (node (lf 720660063086346376) (lf 14966972615) (lf 819754091852234763) (lf 1053958873117524020)) (node (lf 1017911383730471076) (lf 120410617757850) (lf 819738703118647320) (lf 13691191368)) (node (lf 7449600047) (lf 7449747505) (lf 94569275064360) (lf 972858892499451912))) (node (node (node (lf 14027202705) (lf 999917875538673700) (lf 14027202705) (lf 14027202705)) (lf 1450145) (lf 3490139) (lf 128657088938068)) (node (lf 15944730714125) (lf 6107619411) (lf 126450682888203) (lf 128658162745396)) (node (lf 56628540153895) (lf 1585320401457250336) (lf 1026938372985896984) (lf 126451891093576)) (node (lf 797232803100295312) (lf 8121147447) (lf 7822239234749645635624) (lf 7231916385199915925512))))) (node (node (node (node (node (lf 155659) (lf 972881982243979272) (lf 155659) (lf 155659)) (lf 12282405043) (lf 7986798647) (lf 1053942379637555240)) (node (node (lf 46732801155093) (lf 972881984257245222) (lf 46732801155093) (lf 46732801155093)) (lf 14228750533) (lf 3490145) (lf 1035945573582946390)) (node (lf 88521223397525) (lf 186922681647172) (lf 128657088217099) (lf 837769592691966006)) (node (lf 12282306727) (lf 1876195) (lf 981868289704280088) (lf 119860458618970))) (node (node (node (lf 92369178460297) (lf 127557845483532) (lf 92369178460297) (lf 92369178460297)) (lf 4228309015) (lf 3244301) (lf 963862687287787560)) (node (node (lf 84023517546408279848181766) (lf 999917876343980080) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (lf 1663051) (lf 3187075) (lf 918834391621746740)) (node (lf 14966595743) (lf 119311441748167) (lf 7822176175558769311768) (lf 954863184614424630)) (node (lf 128104984289445) (lf 131407277777063) (lf 8043600157037493141532) (lf 1053968770869805140))) (node (node (node (lf 112161729937549) (lf 1044923084546768918) (lf 112161729937549) (lf 112161729937549)) (lf 3557105689) (lf 3211559) (lf 1035926881885274164)) (node (node (lf 2214797333) (lf 8781587038866296668234) (lf 2214797333) (lf 2214797333)) (lf 114362968211596) (lf 819747494782369803) (lf 981883680853655604)) (node (lf 10805780625) (lf 14564376728) (lf 8043591147639215128600) (lf 102262635036730)) (node (lf 97318390292621) (lf 130857655943338) (lf 125354795335708) (lf 1035947769116541018))) (node (node (node (lf 3288604689) (lf 127557845598234) (lf 3288604689) (lf 3288604689)) (lf 1564735) (lf 3375445) (lf 126455380754504)) (node (lf 1269787) (lf 5436465225) (lf 98964099989515) (lf 1053959972629168180)) (node (lf 12148088997) (lf 6376087639) (lf 83569326751768) (lf 117654187327560)) (node (lf 12819226795) (lf 2023651) (lf 810740296735686696) (lf 1044917586049024008)))) (node (node (node (node (lf 2483101701) (lf 972891877848776712) (lf 2483101701) (lf 2483101701)) (lf 1499315) (lf 16577650871) (lf 112161460912168)) (node (node (lf 117108525703317) (lf 1044949473899970598) (lf 117108525703317) (lf 117108525703317)) (lf 56630687899719) (lf 3285391) (lf 128657491591258)) (node (lf 87971467575444) (lf 119311307530437) (lf 119854821228555) (lf 981884780365283382)) (node (lf 1384489) (lf 128108474425541) (lf 128658162515992) (lf 15302492280))) (node (node (node (lf 106507) (lf 1044925283435839508) (lf 106507) (lf 106507)) (lf 105015642742935) (lf 3195157) (lf 128654135525416)) (node (node (lf 118209782210711) (lf 972891881472655422) (lf 118209782210711) (lf 118209782210711)) (lf 129207314800843) (lf 3383707) (lf 819754094670823476)) (node (lf 12819095703) (lf 135804250415255) (lf 8486258962213521129496) (lf 981884780768084022)) (node (lf 1044931881915957412) (lf 9076870068535266394278) (lf 125354795139100) (lf 981902374564741206))) (node (node (node (lf 1433745) (lf 8191102048734865047574) (lf 1433745) (lf 1433745)) (lf 1405152774043533336) (lf 3244337) (lf 112162401255478)) (node (node (lf 84122774184073) (lf 1044957173300052048) (lf 84122774184073) (lf 84122774184073)) (lf 14027448523) (lf 13691617291) (lf 128654940635188)) (node (lf 1466533) (lf 1558297154224275482) (lf 810731503863889944) (lf 963872582892437562)) (node (lf 96768634470540) (lf 131407411994831) (lf 125354795532316) (lf 15301804128))) (node (node (node (lf 11879456909) (lf 972891879459389472) (lf 11879456909) (lf 11879456909)) (lf 12819325087) (lf 3539285) (lf 119860459044954)) (node (lf 120409073885339) (lf 14027440332) (lf 128655074705419) (lf 8486484157588052852788)) (node (lf 15369412773) (lf 1004422578034032798) (lf 112160387366936) (lf 119854821228616)) (node (lf 1450033) (lf 1859763) (lf 8043591156435308150824) (lf 7305649318299359805448)))) (node (node (node (node (lf 73735) (lf 1071975467697684488) (lf 73735) (lf 73735)) (lf 1387137825643986964) (lf 7449862207) (lf 125355600445480)) (node (node (lf 116558702772373) (lf 127557845729322) (lf 116558702772373) (lf 116558702772373)) (lf 15436726471) (lf 3424627) (lf 15704883296)) (node (lf 2214846491) (lf 118761551708308) (lf 15301804043) (lf 125358017265718)) (node (lf 3288670245) (lf 127558718603428) (lf 94568469757980) (lf 963886874932985940))) (node (node (node (lf 1155085) (lf 972881983049285652) (lf 1155085) (lf 1155085)) (lf 1107986125593821334) (lf 3375389) (lf 128654135722024)) (node (node (lf 963870386419859607) (lf 127557845942340) (lf 963870386419859607) (lf 963870386419859607)) (lf 128657491869899) (lf 3539327) (lf 819754096281436212)) (node (lf 53328528777241) (lf 8191327264458147414166) (lf 94568201322520) (lf 125356540166198)) (node (lf 11745468587) (lf 9076870067985174806694) (lf 112160655999004) (lf 1035953272982913110))) (node (node (node (lf 1695919) (lf 8191210135125922136086) (lf 1695919) (lf 1695919)) (lf 1414164371814563866) (lf 3211577) (lf 100067101638710)) (node (lf 119307817394325) (lf 13893198023) (lf 15302230027) (lf 112162266611764)) (node (lf 1859751) (lf 122060489244874) (lf 819738701508034584) (lf 1035930176930496570)) (node (lf 4228259887) (lf 131407344681134) (lf 112161730134056) (lf 126459138998374))) (node (node (node (lf 14026940553) (lf 1044926384021225508) (lf 14026940553) (lf 14026940553)) (lf 860289795624386718) (lf 3359067) (lf 15705145516)) (node (lf 119859250970779) (lf 1728595) (lf 1035930175722176523) (lf 1035926877187604532)) (node (lf 125906229502117) (lf 53332689952801) (lf 954846691940007960) (lf 15705342024)) (node (lf 11879686313) (lf 991351) (lf 810740299956912168) (lf 7674593206973476683784)))) (node (node (node (node (lf 1122313) (lf 1044931879968833548) (lf 1122313) (lf 1122313)) (lf 99517749035156) (lf 3482023) (lf 128656552034344)) (node (node (lf 1237015) (lf 972885283463266352) (lf 1237015) (lf 1237015)) (lf 40136939708425) (lf 3424633) (lf 128658296897638)) (node (lf 6375596055) (lf 52232641372183) (lf 702645112806801432) (lf 954863183003811894)) (node (lf 97318121824393) (lf 13208400242012121219110) (lf 1026919681556381724) (lf 1035944469373648980))) (node (node (node (lf 112711552868493) (lf 999917874464931860) (lf 112711552868493) (lf 112711552868493)) (lf 8120623157) (lf 3211553) (lf 963869287847215156)) (node (node (lf 18143619768329) (lf 127557845958726) (lf 18143619768329) (lf 18143619768329)) (lf 114362968260804) (lf 85768349646859) (lf 837768494790950964)) (node (lf 10805829785) (lf 9076798001593970114710) (lf 6715425574329711493144) (lf 125356540362806)) (node (lf 129205167038635) (lf 15638249640) (lf 963856088607408156) (lf 128657222729814))) (node (node (node (lf 2214731789) (lf 999917874599149590) (lf 2214731789) (lf 2214731789)) (lf 104466155454634) (lf 3522875) (lf 102266125090874)) (node (lf 972865490711134356) (lf 16040714439) (lf 837768490630152203) (lf 954862085102796852)) (node (lf 1351717) (lf 1826911) (lf 918836588765986840) (lf 1035944469373550664)) (node (lf 11879702699) (lf 663601) (lf 125355869667368) (lf 6124994647185017716744))) (node (node (node (lf 1812111379) (lf 1071975469576732708) (lf 1812111379) (lf 1812111379)) (lf 12752126112) (lf 3539291) (lf 116559776251988)) (node (lf 18143888187405) (lf 14430150867) (lf 126457528238091) (lf 125356406145076)) (node (lf 56628540203047) (lf 193520556703776) (lf 1053959970750119960) (lf 15704457288)) (node (lf 1466419) (lf 974951) (lf 7896026211044618059816) (lf 7305703361494888349704))))) (node (node (node (node (node (lf 548883) (lf 1044939576281907208) (lf 548883) (lf 548883)) (lf 12550840499) (lf 7986667575) (lf 819747499211669544)) (node (node (lf 46732801187861) (lf 8191210143922015158310) (lf 46732801187861) (lf 46732801187861)) (lf 15302492357) (lf 3514795) (lf 128657223155798)) (node (lf 88521223397517) (lf 186922681647124) (lf 116556286296075) (lf 837769594302578742)) (node (lf 127005875314855) (lf 15772475619) (lf 125354526900248) (lf 15302492256))) (node (node (node (lf 10201727113) (lf 5903633724897170210836) (lf 10201727113) (lf 10201727113)) (lf 3691307031) (lf 3260685) (lf 1026940573082927144)) (node (node (lf 100615985504407) (lf 127557845778480) (lf 100615985504407) (lf 100615985504407)) (lf 120410416455883) (lf 3219847) (lf 7822239241346715402292)) (node (lf 10671579287) (lf 119311441748119) (lf 7895963151853741735960) (lf 8043744286519220420662)) (node (lf 128104447385737) (lf 135805324288199) (lf 1026920781068025884) (lf 1035944470581657684))) (node (node (node (lf 112161730035853) (lf 1044925283570057238) (lf 112161730035853) (lf 112161730035853)) (lf 8120606761) (lf 3227943) (lf 128654941454388)) (node (node (lf 1677893641) (lf 999917878491463760) (lf 1677893641) (lf 1677893641)) (lf 1695823) (lf 128654135066635) (lf 98962489540660)) (node (lf 725166411895472272) (lf 14564360344) (lf 810731502253277208) (lf 125358017298490)) (node (lf 95119232770189) (lf 129207784521898) (lf 1035913683048071196) (lf 128657491165274))) (node (node (node (lf 5436219409) (lf 1044925284241145888) (lf 5436219409) (lf 5436219409)) (lf 4228341815) (lf 3391829) (lf 15704883272)) (node (lf 50031738724379) (lf 6510223433) (lf 837769590141796363) (lf 963869284357554228)) (node (lf 15369314469) (lf 122610245099727) (lf 125354526703640) (lf 117655797940296)) (node (lf 16040452267) (lf 2023635) (lf 918833291304796200) (lf 972865489569316872)))) (node (node (node (node (lf 4630585349) (lf 1044949471886704648) (lf 4630585349) (lf 4630585349)) (lf 1532083) (lf 135805122822326) (lf 954855485617012776)) (node (node (lf 117110136316053) (lf 999917875672891430) (lf 117110136316053) (lf 117110136316053)) (lf 98531217821735768159698950) (lf 3457393) (lf 119858311135322)) (node (lf 87971467575436) (lf 117112149942421) (lf 126450683084811) (lf 125356539969590)) (node (lf 2751782949) (lf 128108474425509) (lf 125354527096856) (lf 126457528385638))) (node (node (node (lf 221195) (lf 972868788909555732) (lf 221195) (lf 221195)) (lf 855784546461073558) (lf 3227925) (lf 92367030583336)) (node (node (lf 100066162573463) (lf 999917877283504190) (lf 100066162573463) (lf 100066162573463)) (lf 119860593524939) (lf 3408255) (lf 1026920782678638644)) (node (lf 14966579351) (lf 122609976631447) (lf 756688308335345688) (lf 1026940574022451254)) (node (lf 1044931881915957384) (lf 8781695141208057757862) (lf 85769960620060) (lf 125358687649878))) (node (node (node (lf 1695889) (lf 1044926383081701398) (lf 1695889) (lf 1695889)) (lf 1405189058061467672) (lf 3391797) (lf 954863188104085558)) (node (node (lf 88520954929289) (lf 8781650092559614853200) (lf 88520954929289) (lf 88520954929289)) (lf 14027448519) (lf 116559775957003) (lf 98964100153396)) (node (lf 1859749) (lf 1558297154224209946) (lf 819738699897421848) (lf 981886981401952314)) (node (lf 95119165653132) (lf 131407411994799) (lf 128653330415644) (lf 128658296324192))) (node (node (node (lf 14026940557) (lf 999917875270238240) (lf 14026940557) (lf 14026940557)) (lf 12819292335) (lf 3359063) (lf 13691617376)) (node (lf 120409073901723) (lf 114912791199888) (lf 100063611633675) (lf 1053962171652456500)) (node (lf 99517413531813) (lf 122610177982622) (lf 125358017019928) (lf 15301607496)) (node (lf 1369121227842846736) (lf 1728691) (lf 810740298346299432) (lf 7674584199774221926408)))) (node (node (node (node (lf 188423) (lf 1044957168468213768) (lf 188423) (lf 188423)) (lf 99517816152213) (lf 210014640652382) (lf 92367030386728)) (node (node (lf 116560313385109) (lf 1044939578966261808) (lf 116560313385109) (lf 116560313385109)) (lf 15436792007) (lf 3252619) (lf 11543707744)) (node (lf 2214846487) (lf 117112082825364) (lf 126451891093515) (lf 128656552149046)) (node (lf 26940786647049) (lf 125909249589412) (lf 128654404452380) (lf 1053959974776651860))) (node (node (node (lf 9887580933094851559428) (lf 1044939577087213588) (lf 9887580933094851559428) (lf 9887580933094851559428)) (lf 1107989974220062870) (lf 3391773) (lf 819754099771097140)) (node (node (lf 117659959279767) (lf 1044957172494745668) (lf 117659959279767) (lf 117659959279767)) (lf 114912724082885) (lf 1035911484024225803) (lf 837768493180338228)) (node (lf 10625473221738958618640) (lf 9076798002144061571222) (lf 125355869536280) (lf 128655075049526)) (node (lf 129204361732267) (lf 128108608659625) (lf 954848889352650780) (lf 125358687846486))) (node (node (node (lf 113261375897744) (lf 1044939577221431318) (lf 113261375897744) (lf 113261375897744)) (lf 1414162721943142426) (lf 3277113) (lf 125356540788790)) (node (lf 119307280490633) (lf 14966972619) (lf 126455380754443) (lf 7896161325630509187124)) (node (lf 1466539) (lf 122060489244826) (lf 1026920780799590424) (lf 128655343681594)) (node (lf 3154468903) (lf 131407076245678) (lf 963864889532268584) (lf 15705342072))) (node (node (node (lf 11879587985) (lf 1044931881579446308) (lf 11879587985) (lf 11879587985)) (lf 1564849) (lf 3391835) (lf 13691617400)) (node (lf 1286173) (lf 5839167571) (lf 128655343173643) (lf 128654940831796)) (node (lf 1026919682631073957) (lf 193520556818512) (lf 8043744270026546003992) (lf 15301804104)) (node (lf 11879686289) (lf 8121147495) (lf 819747495990444072) (lf 972868788104249352)))) (node (node (node (node (lf 79790579942186610048679940) (lf 1044939576550342668) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 12148048020) (lf 3514795) (lf 112161461305384)) (node (node (lf 47832447000599) (lf 7674737344151785357360) (lf 47832447000599) (lf 47832447000599)) (lf 44535120453641) (lf 3449251) (lf 126455380901990)) (node (lf 6375858207) (lf 12618104422856248672326) (lf 6641584554839210524696) (lf 1026937275487518774)) (node (lf 128104984289447) (lf 13208400242012120989734) (lf 1053941279320604700) (lf 128657088315476))) (node (node (node (lf 112711552966797) (lf 127557845549076) (lf 112711552966797) (lf 112711552966797)) (lf 3691323417) (lf 3244321) (lf 981883686356729908)) (node (node (lf 2214797335) (lf 1044957172628963398) (lf 2214797335) (lf 2214797335)) (lf 936861435992506508) (lf 1035913683047514123) (lf 112162266218548)) (node (lf 88521223381137) (lf 119311441764505) (lf 810731500642664472) (lf 1035927977907241014)) (node (lf 12550791339) (lf 15638233256) (lf 963856090218020892) (lf 125358956085338))) (node (node (node (lf 3288473613) (lf 127557845565462) (lf 3288473613) (lf 3288473613)) (lf 104466155454618) (lf 3547567) (lf 117659287601224)) (node (lf 972861642219094152) (lf 16040845519) (lf 112162266054667) (lf 8043744285419708792884)) (node (lf 160532187643941) (lf 53332690034775) (lf 112160387170328) (lf 128657088217160)) (node (lf 11879702695) (lf 202317522141232) (lf 128654404550696) (lf 6493929528659879837704))) (node (node (node (lf 1220629) (lf 7010555472807673069606) (lf 1220629) (lf 1220629)) (lf 1613893) (lf 3375457) (lf 981902378054402134)) (node (lf 10477894764999764770828) (lf 14698586323) (lf 15705145355) (lf 1053968768722321460)) (node (lf 10846928735012546469894) (lf 1859683) (lf 963853891194765336) (lf 116561923735636)) (node (lf 3691421747) (lf 974935) (lf 8043600163634562908200) (lf 7674638242969750470664))))) (node (node (node (node (node (lf 872488965) (lf 1044942874816839688) (lf 872488965) (lf 872488965)) (lf 1482931) (lf 16577781975) (lf 1026922980896620584)) (node (node (lf 83417800140907063963435012) (lf 1044939578295173158) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 15302557893) (lf 3539297) (lf 117659287879766)) (node (lf 86322065875085) (lf 1531270608053633044) (lf 1035945568885194763) (lf 112162400436278)) (node (lf 15503646887) (lf 1892579) (lf 128653061783576) (lf 13691191392))) (node (node (node (lf 11275468937) (lf 972859992816402452) (lf 11275468937) (lf 11275468937)) (lf 93696104730988573316399126) (lf 3162383) (lf 981877085797302312)) (node (node (lf 118208171548823) (lf 1071975470382039088) (lf 118208171548823) (lf 118208171548823)) (lf 129206509478091) (lf 3416479) (lf 7896026217641687826484)) (node (lf 12819095707) (lf 135804653084887) (lf 756688306724732952) (lf 1053959972763385910)) (node (lf 128104984289417) (lf 135805324288167) (lf 819740902141902876) (lf 128657088512084))) (node (node (node (lf 81605370723245044590002182) (lf 6494001593950499291158) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 8120606745) (lf 3260711) (lf 98967590207540)) (node (node (lf 2214797321) (lf 127557846040656) (lf 2214797321) (lf 2214797321)) (lf 6376005711) (lf 98967589650443) (lf 125356405751860)) (node (lf 1368229) (lf 52232909840411) (lf 1026919681287946264) (lf 128656552181818)) (node (lf 97318390243469) (lf 1957999) (lf 128653330219036) (lf 126459138850912))) (node (node (node (lf 9731940489) (lf 1044931881311010848) (lf 9731940489) (lf 9731940489)) (lf 12819325111) (lf 3424597) (lf 11543707720)) (node (lf 102815008792731) (lf 53331750363153) (lf 125356539822091) (lf 981883681256456244)) (node (lf 12148121765) (lf 122610245099679) (lf 128653061586968) (lf 119853210615880)) (node (lf 12819226791) (lf 2023603) (lf 7822230227550390878248) (lf 1044923083607244808)))) (node (node (node (node (lf 1409392645) (lf 999917873659625480) (lf 1409392645) (lf 1409392645)) (lf 1482805) (lf 25233924214) (lf 963862685005971496)) (node (node (lf 117110136348821) (lf 127557845696550) (lf 117110136348821) (lf 117110136348821)) (lf 127008023109831) (lf 3482023) (lf 15302230112)) (node (lf 86321998758028) (lf 119311307415701) (lf 8053850123) (lf 128655074852918)) (node (lf 3288670247) (lf 128108474179749) (lf 756690505747988508) (lf 15705145464))) (node (node (node (lf 352267) (lf 972874286467776532) (lf 352267) (lf 352267)) (lf 1107989974220161190) (lf 3162391) (lf 128658162647080)) (node (node (lf 117658348617879) (lf 1044943978355015748) (lf 117658348617879) (lf 117658348617879)) (lf 128656686547147) (lf 3441023) (lf 8486322028001467220020)) (node (lf 14966841503) (lf 118211661586583) (lf 819749700382408728) (lf 8486484158687564480566)) (node (lf 1044931881915941000) (lf 9076843046387410583718) (lf 112160655802396) (lf 1035945568885276758))) (node (node (node (lf 1433759) (lf 1044931880639922198) (lf 1433759) (lf 1433759)) (lf 1414164371814629418) (lf 3522869) (lf 963870387358842934)) (node (node (lf 119307280507017) (lf 127558248759390) (lf 119307280507017) (lf 119307280507017)) (lf 14966989007) (lf 119858310889483) (lf 125358017249332)) (node (lf 1400999) (lf 1558295504352788506) (lf 918834389742698520) (lf 102262635233338)) (node (lf 96768634421388) (lf 131407344877774) (lf 810742502201393192) (lf 126451891093600))) (node (node (node (lf 10805715081) (lf 127557845647392) (lf 10805715081) (lf 10805715081)) (lf 12819292319) (lf 3424599) (lf 15302492332)) (node (lf 102265185861787) (lf 14027440272) (lf 112162668757003) (lf 981883682867068980)) (node (lf 125905692598437) (lf 122610177917086) (lf 1026937273474252824) (lf 8053850184)) (node (lf 11879702701) (lf 135255098540210) (lf 1026919682361688104) (lf 1044925282630533128)))) (node (node (node (node (lf 319495) (lf 1071984263790706696) (lf 319495) (lf 319495)) (lf 12148162724) (lf 210014640652350) (lf 112161461108776)) (node (node (lf 116560313417877) (lf 7305793455477668479024) (lf 116560313417877) (lf 116560313417877)) (lf 126458200178887) (lf 3375481) (lf 15705342124)) (node (lf 4228128799) (lf 118761551593620) (lf 15704457227) (lf 112162400829494)) (node (lf 2751766537) (lf 127558718357668) (lf 94568469954588) (lf 981901273442500692))) (node (node (node (lf 95118293082253) (lf 972891878654083092) (lf 95118293082253) (lf 95118293082253)) (lf 3691421737) (lf 3522845) (lf 98967589814324)) (node (node (lf 1253401) (lf 972891882009526342) (lf 1253401) (lf 1253401)) (lf 112713566560397) (lf 94568469200907) (lf 1026922981701926964)) (node (lf 10625756950164884619280) (lf 9076770979996205891734) (lf 128654404419608) (lf 100063611977782)) (node (lf 12550774955) (lf 15638249700) (lf 1026937273742688284) (lf 1053968771004022870))) (node (node (node (lf 1187857) (lf 972891878788300822) (lf 1187857) (lf 1187857)) (lf 11584834533905444192282) (lf 3359035) (lf 128655075672118)) (node (lf 119307817394313) (lf 16040714443) (lf 11543707659) (lf 1026937275353301044)) (node (lf 1859755) (lf 122060489179290) (lf 1053942378563813400) (lf 15302492232)) (node (lf 4228243495) (lf 909393) (lf 981879288041783336) (lf 128658296471654))) (node (node (node (lf 14027071633) (lf 1044939578160955428) (lf 14027071633) (lf 14027071633)) (lf 1564833) (lf 3440987) (lf 116559776055380)) (node (lf 18143888236565) (lf 6107603027) (lf 102262634921995) (lf 98964100350004)) (node (lf 1368103) (lf 193520556818464) (lf 963853889584152600) (lf 128658296324168)) (node (lf 11879653521) (lf 8121147479) (lf 918834390816440360) (lf 1044926382142177288)))) (node (node (node (node (lf 79791760533807327459983364) (lf 1044949472155140108) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1499191) (lf 3178761) (lf 1026937274547994664)) (node (node (lf 84022336846697872777953286) (lf 972886382974910512) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 44535120437257) (lf 3473785) (lf 15704883320)) (node (lf 10805829783) (lf 12618104422856248672278) (lf 6715371531134182948888) (lf 8486457137089800208438)) (node (lf 128104447402121) (lf 135805726957799) (lf 810733702887145500) (lf 128658163007572))) (node (node (node (lf 94568470151309) (lf 1071975468502990868) (lf 94568470151309) (lf 94568470151309)) (lf 8120623145) (lf 3277089) (lf 98967590010932)) (node (node (lf 1677910025) (lf 8781650087062056714310) (lf 1677910025) (lf 1677910025)) (lf 114362968260748) (lf 128653329661963) (lf 954862082686779444)) (node (lf 10805813401) (lf 14564376788) (lf 918833290231054360) (lf 128655075246134)) (node (lf 15772115115) (lf 130857656139978) (lf 981870487116922908) (lf 119854821277786))) (node (node (node (lf 2214731785) (lf 1044931880908357658) (lf 2214731785) (lf 2214731785)) (lf 104466155389082) (lf 3162439) (lf 11543511112)) (node (lf 972865490711134344) (lf 8781650092566125297862) (lf 125356405587979) (lf 963869282746941492)) (node (lf 1315079681179164676) (lf 6510338139) (lf 954846689523990552) (lf 116556286296136)) (node (lf 12819243183) (lf 679987) (lf 94569275260968) (lf 7305586267904576503816))) (node (node (node (lf 29139004497941) (lf 972874287675736102) (lf 29139004497941) (lf 29139004497941)) (lf 46734143692805) (lf 3408225) (lf 117659287683158)) (node (lf 1279038238836817932) (lf 14698602707) (lf 13691191307) (lf 1035926878395613236)) (node (lf 88859811120685952419553286) (lf 15504023779) (lf 981868288093667352) (lf 125358688534614)) (node (lf 3959857203) (lf 974903) (lf 819747497601056808) (lf 972874285662470152))))))
set_option maxRecDepth 524288 in
private def p15677 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x26de1428314936b0fac10b49b3860a26c623489af8942103a235c2f70609113e227846a935b039417b830508c611cc4d5c35f069526a605482fb134f0cd419b89a585b20a4a214c15502ae0fba08ec1d7023a10a24d1c06b0386010a4d0c3fb082d267e16d82969003267c40081911101267e0c781990fed2676254849692fb0bfc4be499b92820d2a0f1c1e300a9266620483ee932f013402583d2932b07d401d81ca9327049405a499185a60a4a4c7c2670412096a4c6c03d0221212611188488a2b0bd4182450985ea1422288c3770a1b120c2584509927a0c14280c467095d13ee044821889e70bfc1aa44e185fa0c4226ac03d039d12f615b8282811b023428a434f85fa0c4a046c08d0a21095646b898c81ff0bf418a408d8a1a13ec26a803109d2126423a802d011a0d3c28089670a1212842418465086210d401780ff097a00f44c7897509e60f7c12a40ff805a00ac07f808509c205cc10e498f807a03ac087498987e60e04154835313120efa4c6c3c708290d3e1a78315050213ea4c5c281062926261e3835b0829261e1f482830721261617d8312930703ac4c0c2a906b125ee140839492f3102c05482308a0f06ec130408d811a143227cc381077d02361f9808d096b120424d840e811b01f427c808d0a0212d44bc850906ea0d6c2748499086a10c4232830507be141a4b9c2a906a5141e016802b005e03fc12a8973097913a61f9840e896b25e428482f305fe0c14283848788ca0d8407e408d89f2023417e834f0a1211d421bc35f01fb11fc1ba408d89f201f4016802b01fa25ec25e8133096a023427080ff086e121c1ba823b06b60d84274850712ff102c054833d066925f6075835481fb13e403e802d005603f421b848706f503f607e84bd12f7023c04584e1048e12d21a6c35f06990d3e016803105e60bf41a7850892f300b4018896712370bdc48d847692e725cc1aa44f985ca13e24bbc2e106e925d6182830300fa09f408882c302620b841bd497381d613ca4b8c08501fd25be0dd83c092db0e041c9496b8376096a4b4c1ff04a9095e100826504ad259e17b834e9277078c12c893a92cb241c02a489f870a0efa44dc89f0536226a4b1c36505fe0d4a252c071094905d60ba8961840e08624afc2d107a9257617d8310894f11bc23b8348894b069c013449d888a05f224ac203042d124e0958054891f04b4056442d87020e42212c26b00a900d6212803488470b742424087806a021c216842284970b3c1b841d584960752245c1ff049d12160f483d488ab0b6c1494447825602b2125c44708aa092a21fc067004d1096212843f0269002608980f70012252a11ac0af081608ba116c22d07ce08d200ec0130039007e009801e82fb005c0be428d80320a320bfc01702fd028600a80a0814700540514035805600d2237c49d0925117624e846e88a312742284435894e10d2216c4950859116e22e845a889f1174227443788ba10da241c485090511e6242847888e312142384469890a11a2230c48508c11226247848888ab122c22a443f891610fa220c4a50881252e02f80131295075600b81d492b701dc19c495980e606924abc0670049252e4a5801c8193047c06480ac8843108424a844b03d925561c083c480c7018c0f6495386de0dc44a8c2ff06b119f61b0867c929f04a421c494d80de0092248c079059a015221cc079059e01520eac1d502f9027e05d809e87c3129c24883e0826f05240e74047808e10e409b494b926604d222cc2f906ba0d2a21ec4ad0863129c22c409f8026017c08a8135013e10c421e494980e2009a4a3c35f1255251603581c7007d250e0248022883b10742344941895a11d625384748937127424d493f88e212142584465894e119249ec3fd06c2106249dc12704e512ae100826504a112a625584a9124124e60668028926f0b4402a493585ba0dba222c495088924ce21e84950841115e25584568947014413944298852011a218c495086110be251842e884f00740238427083d117e251845e887704d40238439884e10e2215c135010e10ec252842a889307b40238449084f128c213448d809609ca20dc41b091924c61f9841711b32364207492f80e207e2496c171042d24ae172890082a705440a983ee883b107425049298042037a493c13306ed2496054823292470fd4207492187e61062226c4a70899247e044891c88031004145831c923b080c10c491b88ce0c1248cc3ff0831245e1028218922b0dd423284a708fd244e09e89118116042a487c2fb067a022c189490d811a0862249c49307c1119e24e846688e712ac239490b88e612ac24b446d895611b2484c20d04b9241e0a0803902190276202809d063d241614082ba92070aa415d4901881e0bc61ba849b093a1202175c2eb009a0bc247fc2f5060523f60a588fb8292098247cc2d3056523de0268051028923d61498407052123ce03780d1004923c6102821691df052c0a683ee91db0b4c14848eb85aa0aca474c3e307d20cd2473c06f01ae0092069c0d306890ce616782ee834301c40d08026834b0694013433386720f9419948e5866a0ccc203836d859a0a4a1b4c36d00a20da2471c073004d238615a82cb0559237e166829091bb0fb40b5821691b70fb41f281850465236624b88d7895612a246ac35d05f20d22469c2e50f0d) (ReplayFast.packedGroup 6 0x2e4112853a85670da40d1833f0ace12d450382b30f46263c1068957034a09844078107020a264c41285488ae3264c4844567896a281c106826101c6096c13b81a3060229741f882b3131e02c404a89570f460cfc3ec82b105760b842b3858313d215f22b3c40f0942159c2bd89f30ae10ac61b482b09387292c13380e7015e08b23d1c2b303460cfc25a89570602281c4c7820d0162270c12d82770b0f1f642c342b383460cfc25a80390f460c0415982bb05de01441068a070706098405a8391072a041c4ac80dc856712d43d182b3041a01441c18a5d140e02d41c8840d04c20ed4083843f01b9068e53b81a293d311641ae8a2c8347068c17e89e901d60c441ac867905aa29ec1b8490b8e021b761f9892a834b0d841af86dc834719cc0d283830722242c10682fb062a023c4bd83ef11f6101c08183bb034609ec1318a34834b069433941eb83d609ea230c1db00d607e20d2c1a508c229f41a1831094fb0fa41f6897b11f6041c25a41a5811604fc18a811102160fa401c897b072206943d1899301b1244e045810f1226010a230c461062d12d625a82c094f70c9c52e45958476165252ec20d07060fba46ac35d145a2352485ca771215295e0458a5c94a310240c2837f076a0eaa509c49b09d127be13389e693470b441774839934609ea3ccc3af07560b6c1484679825e24222cac2470aa50ad6133898f08162942158c6970ce61e6448582b105460ad4349867913de025c2ca8665010a0b94106838310720d8434282ff07de102c52b49ef8cf2199434582e506be28b4509490b8d3e293c3d1ca07131d1e661588799024227ba3ccc90b0d3d180e3cc86030f45242e15886930cf2242c3454a7985ca1dea53bc2810ce50ac6158869e8c570d8449342b18d2e0ac44f486730c560bf41408311062a0fcc0488665067a24ac1b086848c570e0c4bd81650c550ac6158869e8c070d7c50b42b18d2e180c1584a7584761c52301c281047609141238603062a0acc140804d0596281c161898f007e022c2ab460385020fa41ca8a07131e059430147a986be1ea2539c02701bd29c6204844294df01ac01f4a6d86c60d7c3d84a6987d20f945344a6b848e1552300c23b048a1802534c18707651eb61b187ac94cf0fac12d4a65870605941c94a63880e0fba530c58d067a1ed2178c2f109d128fe51f840e94bf09042a34a5d827e0442503c383140d242e151890a9493099c0c28a4894b717bc11f86ac94b30d8420a4a57949e1a7a508c38307251c6e11d871a93e7120c238846907fa0bd41b08a1082430a9407589f306aa0fa41f688fb04ba0e5415b810d027a048252ac409046504f601c810d027a043a529c23b0e7129460a789e6949f08ec32b49ef93de03ac086810f149b04fc04a4a4b8412099c12e4a498812279a523c16f039129161f983fb0fa5290e12d812701e1290613c81ce937326e41994a3f893211d446a4a3d85960bba51dc04d056528e620383b2946f07cc0d545ab81ca16aa45fc7c50f761dec45f87d6946b1c0451186fc946709143014a318a1a0dd225ac2b305960b0a1bbc4b506ed1ea61b087a8945f01441594a2d88ea03f245fc3c9117d28ae0ad8a2983e6073a513c391072a05bc1dd413d827a02524bac49909421194241897482af055c512c1490725288e1e48930944308c450fc12501e128761af8a0280ef01dc1774a1b85ae0f4a48dc91b142528660f9816f039d22fe1b188be942f0fec1e48414942b0b9436548bf851622fa3c8c35f06c21e42509c2f70691242e17b8349121613a2508c303063a0a641ba4a0f847e1aaa506c47308f9282e05a80de941307d40e74a0782920e52502c469094213a2501c92b0d95280621e89a187922682315c2450c551cce11d87328f2b1e9c3d189f90f2927fe11f853a93fb08ec12382450a3d27ee098827a905320a441b8373107527e61e489d586c20f422f8c7010be208fc358411d802e04724d4c33d13510c861fb8320915f0b84457412393aa22ea060c12306e10026060800893af04a44eb49ef93de010a4fbc285062127d6075835693e703ac1aa83ed04c127c6016802f12d127be02682ae93db0b740f2805493d70f9c12d49e981d627724f3c209045d26e64dc80c883bb07740c449e587da08ca4f1c20504b90c8617a83208fb320943f080b90fb127862058409052922be14e88ae8eef0f243bb49d39022274c45d49df80ce01024eec2fd06a9236609480ee88870e1c1f743d187e6236420a43cf879e014c1e8417d837607220afc17d02be110422149db8fb202fc41349d985ee0c0a4ebc35101e100d602d80348143046c18d80a0915f22bc14f88b888c30d141a182fb06290a8623082a093ab0a6c45949d3853a231a4d4c40b1351274624c84650611273e1f483e3066d118623084a087630ef41dd837f07290eb61d883e3075927361a980f093170bec4c549cb87e610524e4c2a9077d271e01e82c288030bd42004145828a20a2412c0c7018a02fc412409d813a2716236847c93870c4404a45b7856e0ab221dc117087515be15289628a33270c2b78519010616da2b7c07f010a15ba4e1c5470b36020436b49c185f626fe20583ee867702a420582ff06a6264419d41218242078a4dec043021926ee15482c09373102c198434986be0d22442c03d0395214e42982251109)) (q (ReplayFast.packedGroup 6 0x22fe0c1815887f70fcc1fd48ad86a60d644b1812900a9227620483ae91330bf4079486d870605a41c947bf812a0442345ca6d0d161efa42dc1470b052096079810c904304bc12e43ad84160eb2125c95104960d5a1d6c2ff137d0eae1d583ac8ffb076c0f083c08fb3049405740c5847a090c35940b993b6031405c87e08f57049405647a3846608bc09580ae87f70ff41fd40b381660d623cec0f3021508d611a822c8f2f1ff444c829b11391e5615783588f2701543c8c36701d20d523aec40904160fba38fc20707dd1c6e4da839286570e0451283c4864b0cac19283ee8db3041408380e08d170d843d545778f2215da33ec03d057d19e6044821c8c230fb4117457f804a06a22bbc79306c61e5a25ac4b50afe0d8c2bb460386be0c02212c0370219039e0dd8381078a0f0416b8603041a039a15ac2690849039e130825b01ce0ad2301c03703ea072a1d5c4070755123e11b8337847214b2198c337091e0cc21fdc3fb0f7117fe325823b0c7117e61fe836305f2266c20a401180221a5a2f8c5f114d61ab22f8c23b14bd1656396823b0dd1161e203844287bf24fc18f434b87be0d2a2c1c40b124915f61af813d128224622bac08b0221159e1fe82f906c6266c20c45118a22106229dc35f0cf912d61af83610ae90e6e0bc839a86d70b541b54467866a0cdc16c836e85bf025408541a3809a0dc2008c011034603ac29d409d813a0dd20d1c68b05be004410281a308ce1e7417b84b488cf0fcc1af846712561d7216fc1a30f4e1f143e882df0f1d12d6274849908ca159a16fc011040a24b416f84b5054615f41c788f08afb0d7c1d882bb11f60b842bdc0e306ea283409e44b5896a246a233c35f05ee08142338477095e04f449080e304c6278a233c4670acd0b7e10282df01c604f423b846713b209f42b8c3830721159e25a83048a77081447d88f0890f121c47f44b580fa0862254c91513b1126e09f80da88d30d8450b441d84fa2762206c90b0d950abe16a82ae874f0fdc4d888fe874b0b841ad8374802300443224301945a0d22008c301002229d434f430785ee0d2a180c0110346263c1418a0685bf0e0c47d8392859f0dfc4cc413d85ee26aa090c38302ca0e52008c121120e004409e897d0ade0d9c48482b584d2015209ec13d0242292c0d182cf056a0b7c13e890904ee042c03e869f07e6274420742df870623f41ca42b5856a1a7a167c38311fa0e4a15ac3b5074a1b6209ec13d0d3d055e1ff8416827b04841c188fd072a0e4c1dd8011080e2974179890904ee042c03e827d027a13a420e8306827b04840d186d9149604f2090c38302420e4c0b2812102ae263c2f8869f0242055c4c782de827b068c167412181d600440d18383024204f413e8301076a0ad420686d9074e1a7a206c69f074a0e9e1f9840f093211944ec868a874b0fcc207849711ae180c38d4301824200441c1813d04fa068c1dd840714ba0bcc18086d9060611a425084e90d3d0c06180869e87170914308430180220e9420389e705bd04f61ca8149073d04860d18263024209f418083b5146a099c13180eb07161a7c1f9840f0932119411d89d902790e2e33d823b14461c7a180c12104fa00440d183bb080e297417983010db20c0c23484a109d21c02180c2670d3e0b7e122823b0ba10b3e12282b3847617e2090c383072a059413480e701d600441ca8147096a00e402a812107760a3c51c42b1847617fa09eca230e5d04864d18a1b0575004600880eb0346048433c835b06e20a9416c82dd056224241ac827d04c60bcc1f283e907da09840a783b3149604f403e82cf056628d2167c7a70fa20c1c23188d7127a246439442b384761cd43ca83070952118a158c2cf054a0aea090c12113e904f60d1801101d6042c087813d097a0d641f6826b84ee09720afc99d09d104f600880eb021609dc061ca0704bd02ce16a83708023068c19f8011016604f413380c2827b055c1cf40c3949a055c10682611326025450880df02ca159c51d8026816700440d182b3067e0ac40ab898f016500461b481a305660cfc13586f5034a030c1808a4d071e21e409e821f1496099c08383a5115a2084446801103ae06340af40c385be02ce37a81a506d21e8c061813904ee02cc1d2853a818720ec088886d0572030c46282e50a790b7e13383a50b0509ae0d182b3067e15ec1588301149a04f61c7838b041a297404a840d074e0ed40ac813d04f615c425280de827b02541358259016a04f453942b18562055c24d827713d60b7a24dc2b3056215ec085899306d2068c19f87a302220ae44ab858706e7231c4378373119d0b7e0d1849a85630acc2bd81a305be04c413b849b07ce0fc412e81050561126e1808a5c874b053c1cfc20d04b50b7e0d1838f07160da408583010222039c01c84bd0572126c52e83e7073e0e941d382df02b206f402a449b881a2972158c1a3067e15ec3d1859505620afc170837b0902126c2be45958b2a1a523d1c13f0216264c06d457b83460acc19f827d131e053c4f789e102ae160c03e857a8b07099c4e1813f04f61294070457b931e053c4f7840907e215ec3ca830908d212842bec40f0d3d15ee4c7814f13de10241e783f106d215ec20788be8af7126423283090f390eb614883ac8acf23ec08382bf02ca238a29dc3690dea069441d888d10b6) (ReplayFast.packedGroup 6 0xd5a2f7c631048e17ba421c7e3018e210a3f3c247014502f605f80bd0fcd22be0b9871a90ab09cc13d484d87e60dda404c08f06290c5e0478316900f088c110884c8d631ac4443442593920fa44b94141828210923efc1bf04c11d9e17e80f08deb1bd440688b111711d861f583e707da054c1d74701877a0eba37ec42907891bd6457880710111bb6103890c8dcf0c3447746e38706051c1c946b98d8e08ec38641a5834a1ae437346df8f820d7c3e546d1916622ec14c88c68427266c04282128acf03942b34087879225fa007c00f010d032e0658943015d0b5e52682d712dd1b2e0b785bb0702289a08dc14f0351019608d80648d730d8c36f43a592060e944b94481890223a2358c22510a903e632c8647047214e2027c04f009207e2043c07b01f2021a322c1bb133900fe01f82be8b7f06e41c488be8b3b0aa444f457385220eca2a4c7df07d225ea28dc1b907120562247c3bb12d901be0378026890326944e74471879a227a041c46508d502062388083010201fc36d44718ae6146c042854a889f038c1ad84ab087a2462109c44f04250b4e199833505a623d2230c3e707da10a222fc23b014510e61328918863b0be41fb835d063a11c44d7442f87fa2962213c1c308c1107e06585be882f049407944138476123a208c20b14e110363b083610ecd0f9647688df057d0dae17d890f13990d461a8836a875b04ec13d431b87ca27920f3c1e703110b261b0841881471b2c38086f501461b8c146c36103f70ff449540a38c8a1c0405181fb0b3a1b4414686ed05fe10e41aa428d87e6287437a425184ca288a0fdc28d07921bf420383ad0dda0bfc164831b09e61c04208841301c6103c24c84310df20dfc1f781fb041a094435c43ad8dea0d7c18dc40d0de90b260518700851b0a3438083f301461bd4207849711ae25fc20b86450dda098c37c89e70d720994358833b06fe0eb2146c28d0e02284c240428d8dea15240998a1506f505ee1af841881470d6c1f986f514061c02050c18702b101661bf897a803b07cc523401387921f5a002c059000e007420f842f08be00ac009811b0592028418d8427000a028c0bd828c915b046408b815e8f2722b4155879283cb0f141df81e507a9298e1bf8a62950307fc1094a7f82a608ca53ec3ed02d62894186821a924f0d7c493497984ce08244bc4a7b84ca196a53bc2ff12e5252e51d83e9130102ee05d8115129529d617e89b5855226d2539c38114760524512434b895a10c423a834b04a129b6508828694d703341164929828624a2034c069008116de1e281cd05ae16da3f7c853032206343f74813871228ea401c2030b050dae094836a84630f941f682308fcb203c4098413100501e603c83388fc31f843f24a5f85f61f7a52ec12f06e129360dd83c494770aa41e2406d85760b04036803e947305bc2dd4a35879e0f5416b83c4854f0a9c44f4a2d927609ea512c3810729283e03c82ee926f01e449b4a0d841629a4538493783c224da504c05100920bba503c12b0169066e038819a940b01c402a419b8336009a4fdc093123927d6194832307dd21064fa81888fcb1f9405f884093eb051c0d7411f823e02ba439c0a9067d214e43981970fed212e425885293df0984093825a8a0314044ec4807853a0a6440349eb85f6298a33cc16d0cf127a609f808b131910e601e80e9087204dc44249e7836e0e7a21cc1ef12820a941a98439057d278e0dd817d00d70734035804093c30e0c0b4897a93b70ecc47683be890b0b5c24249d786b625ca4e8c2a7077d272e1228a0e9387091429445b98376263a041c5b90106167a37fc0850dfd100e1c283c08737100c1cd49bf845e08cc09589c1015d26d61ac88d906a520860db82608fbf0a041884421855227d20cac12910410066009801500321f7a005c00b032a10824bfc35f139524061fb835d12010f7e17a83fd127a0d841ef488185f625fa127c2650402093a12fc1bb04be096c1f589d7078918461f28610852f0b3414b487590ea06340c9888090eb21d40c78872935706140d5400b801626aa0f4c1e907a51f8605e80c70fc126c6093825901dd007e08a80bb003d26ae0ca801c90b7098c4fd45c7840209422e2c22b04f5008e03980228b8715141b0854085970b2c16045bf928602b22ddc37f135516d64ab81a88b5f02a406f45a985ea2814182458f8406216a25dc08f12390e760c2822c823b04741ce858e893b082c2c1439d8b8605bc2c9411d823a170a174c2f713650b8e09d82a184de09ea08ec58f14ca172408e83810b8d04762c789b1072a09f42c783b50b8a16a41f985c7081e126424f849708ca235c24485af023a16ec4bd85b513b216fc0ebc2ff131104762c783b50b8a16a41f9839d023a0a84207411d8b1e0ed42e285a909760b8c1748a2307a2075c110849d023916ee14585ba93630f242e385c5070226ae1da8392889304fc13d406580ca0b1c224499d87020f024b4c38512dd24ce1e081b112d1116615183be826b039422c401f80be04d4499801e91630a6c458484b84460884425499b810a0c224ccc3eb07c608ca4bec46511fd25464b781bb14cd10661ba850d083125060fa81ef00a924fe0b68216924b0d7c48c4037806e2822490c04f00a20f4a48dc7fd03f1048e091881092170a041c8490780ce010a47dc283072d))) (q (q (ReplayFast.packedGroup 6 0x2a0c01441e18b8e199a00bca7f02c6005a068c2e50ad5005e00b8a7e816323b44cf84f8802f0784003879f0162059c0b583ab050a05244098389078a005c1d0811881631e7c00386ed058e02c4376812709c202fc25a80d0858f078400386ed123a0dcc163830f142a051c14281490ed2204c1c4829502320f141d0c8e113a50b1e00381e106e61bb40a387690dda0d0c163437384060ef41dd8a7d059d08ae4d88615136215a44d889ae83c329fc541822b000e1bb40f0820f052a0eec1b98149028e204444789d30322282405783a083c320540f081710d2d078600386ed045607840b5820f077a051c0a48769100202c41d041e1902a0e1c0b583bd028e078454943ab861e05d21d0c0bf15290dce1e783098eee2342163c4e115320462115c007024f1bb41a14119881a03461b488ce808f171c2b440079506001a00bc8ed0789001e0038029000e049c06880b7087e01bc0d08147004e01cc0d1833f119e0dcc41188a5118e223c4378119058e00ac0e88017008d049e00383bd02d6034624a821d11e2034205cc1490c19001e53f8007024e1e7c1d580b9000e049e049891680eb23b41d084f8800f05ac003400980ea246a003c79f000e0cfc4088a9d0a5206440a3888e800f0c2419f80b913f61f843cf881110de001c13d88a504c6049c0cc88630a4e149429180090a11001e42e8115128a208c003803501f6024c41e40b9867e1e7c06f80b9045617144008a9681730cfc3cf80b90292059c3fd8147071214dc3fe87a9946a18361c483c08a6f10243cc43d98c1e18342d48614808f016c023421b8436063c0c887fe84371fd40cc887e83ab0754112822110a107564248882817307541ec871b03aa02e419f821b02da1a5a1ecc0b903aa1ea210dc3d9151d075654180b903aa2a3a068c0d11515075605c83bd087e25640b9838f058619ca05ec0bd108502e654180b903aa086a05cc1d5067e02e454f8173153a14da54fc33f017207542c58a9d93f602fa05cc3bd02e6075419f89fb012602e429b448d891a09ea0eaca7f067e20540ea87fb06131e7c1d541d58f3e0cfc48e807d03aa22d418441d58f3e0cfc05b84090406083c0a389c304660754408479f82d60ef2184c3cf077a234400983f3081e12642328777153209f4184879e95370a5437a4a9991662044091829f052e231a246c4a31412123417747a9867e2a0c1ec422b84f60cfc3d441d5843e0524115888f032207523fdc7a90ff609ea1d5c33f102204ec05b820f04f222940cc8a97016a21740a3814907552a5e05b820f043e051c0a481d4952b21741d5c88f044a07520f0c05303c20eaa4fdc9fb01610f66037802703420134039827b03d20f62549c1f9029a01344cb83aa95230b34507476984061024117826f040610243b44a8f892a2a36478821d11e62a2e01388558096012403888549137066444d47fb809e282a3f5c19111211fa63f587ed05321fa23fcc7f905321fea544c30f12c10f6646888a507b2231a251c05309452a1e47b8076950b0e0c10589c0942310a447449e586fe0ed41c8497584ca26824aec2f512e924fe0b98a7e917b0cf44ae44a5887e12940e74261811608340db8a4304c122d60b58a108f2b0bf43ca89dc87630dfc4f5439787620e5a40ac16714fd1e4e0b785b48b6f0b943c245b58392073c0a785b489030e0c4bd427186fe120212ec27104b911862db83c080c30bfc3c9400b80c2002a176c16b14fd05b649f816d03e611840e4429b916a22f414d881485a30b441764893840a2672420c2ff0b0d075644981d5111d1eb602489e48f53282c09580de87a7021428a435785a20f4a0cac7a90f5903b6076884106ae0fb40ca484181da0d620d6c8410359049e09380ee9507058c53fc207042d04be097812b066529c604982188437081c10d451f89aa23ea28ec51f0476090428e451f8bc2091c28f45f5847617d2533c2450d8d29661bf8798948f0fac53f4a2791ae10ba510c03d14311dce1378772943b01040e54a1582d61252371c3eb07c61b8a06ec0dd00de036a371c6e3046515c6140857094270cf452f4a038dc6160a3dec42903911eb63d687bc8c531bc412286288c43188412286e093cb04e407489bc8f230bfc3c849cf91c6037a4e1c203092a051c11745ef896a091c0d241a38092068a2a3c547049217bc29445479386151a4bec2fd07dd252e4be84ac8ee702941164769815e08ca3b1c37102520d623a0c2870575082610482671442292a35cc1f704f515e62bc82470dc10e9613e83a48cf30ad41cf45c78e1a12ac11d823f0d8e184c102893f0cc10d2e132892506be03941a5440d881a0d7c1b187628b5700f4086456583e616d451444ab8eea1ae43ba85650e8213a424c84310e1a12ac12780e303621d5c4a587728acb1dd42b2870d0e8213a41328499086216ac2e345658eea1c3411f82410c26159433c86608b5716ac3b443cd87960f3402a425d841204a412e434f86860d3a4e6c1f703e201524d8c9b1048208fc29049b18a9a09242fa49af847a1c424cec2fb0b0d02fe40880bf10b92436486856492870a8c44f457387d215ca10dc0930435243612386c68d8b03bc1ab438b87161b12474c03d0399108e0dd8a67149909662118259130122fe16e895288470aa451d83c3070a108a458c97308420fa41548a3b1362) (ReplayFast.packedGroup 6 0x241c06981b114ae08d413186390916091c2ad419d85fa2704119819d035e1dcc0d64233830606a40d7804905c60092115c215037a082c17e82cf091d086e4c78a4b029e287c11641f1837e263a0f2c139054106f600281f1037a079410c821b04561a8a0f2c1e504361c520f2c21b037a07c40028a250702039c351822b147207cc51485b5097a04fc13d84a303c908ae12285f6843300740f982190f25086e002823b014608ec11f81bd03e2001410a85e5003a07cc2da8219827e28b4488421585062892030c283024100de0db81c904ea0e7a003c791006e001c0308941036a07220f8c00503e2085410c82450d4508660f885f7042b001411d823f0bc9081e4e582b10bd90816122823b0bed080e11f86a283e306f40f0ca29003a07cc03c41bd800a17fa043c4e9092e235c338866b010e19b20d7c0ef001106b6048834e82eb0aa44e48a4d03ca0b7402886c482e706ec230417185460f1c27c416d837a19e20b5c5bd0e960d2c3944167837211820b1c1870f4505361c289da80eb01d41de40bf8f2e02fc3fc41278f6a14543d04119837201aa068c0d10ab903c6131893081ab0b740f240d38702056205cc56f05520792059c35b078e109204ec99108aa0efa047ca3d05810226025804d07a901ae03581c880f3277c08d406f85ca121a036c8d30eb100fe1db81ac80730e8c1e040178d0e1a5432c8405059100260598354800f0aac4b14005800a001c0048495028e200c0b18028801300140048a83005210fc09f808902210026004801702d62a340024017840e24b2004c005001205b40b3843f1292073a004c005000e29fc5418029004e0ef403781750dda03541038049009a01cc42a828700f2078414986d0800b002424a816b0012080c003840b000a12ec143891f092a270c4778147029209b41f48233065e0eac44e87a9079e0d141d581230611002640a82ed0012001410384fb0432023c00b83450072040c1354039800a0eac10b84fb04f6111c3f0820f028e052410d8a94802f00141038219011e13ec004800707560d142558017091a01dc4ad82cd062d005e1438372801b0b941bc400980120014003800d09f62a0c14380bd077a0ab4115400d94fe085454181748013005c002c007000a1254205809d0406051c4018a70800b01b401c800500120db453f899105760a1c1498173009a00fa004c961000e01b41478009007229fc10a816b050e003450482ef00ee012c13d827300f323f442080f0801b085403c83bd028e20040a6800d13ea0dca03cc163035e0ea40d4400992c2001401c806d152200244c8807914fe251415e8287052605cc0fc4079932207c40f98a6f14fe05c414382bd14121242004c06d00720014003828f141e2a0c53f8945001205cc14382c2801308544a2828f141e101c03c8a71050e0e1c2c382bd13ea0bfc19788f90012037a03cc8dd11dd01b64b0807915060eec45a8a7f007201e4541814707760014143816703c21bd409180d3017a200413d806d090a02e431740bd83f2283a049c56f056901e60038407150629fc0b5814d028e1c0201cc00500f229fc003803913220a4c1b6804d02ce00fa03cc6ed000a2a0c0498a7f028e08ac1dd800705f604645438a09015a02f454488e50fc201e409340bd950e0eec05e8127128a0b2c5074127900209ec13181268233274c54486f48127001c0498119077a1d844ce4119931608541d84093842e12041de8760800b001448e8495000e163c0498005092a001c205809d85f623ba022c119032e064443840059506001201cc387040e27aa002c005008a00e453f820502d60a2404e404592c20bb402241198fda06343f9404580720ef453f8147042a0a7c00382eb053a04643c4403985da081c0028039042e0114102c16703f20a4a022c3a1007325840038a7f042a2672002ca8312c200e41028093064608541dd8147100218641c1800711ba22bc02282eb0c160a744fa83ef0776200405b82eb000e0a7400f8325064e222c406881f10b222e400288ca86470eec10b83ed07ce054c400871b0c31081601c82eb000e29fc10a8407070e161c46e8147077a20041d7800d06460a7201cca830dda001c206805300a223dc13d84a30072081444982fb11de0f641f189f502d627da206c207042e001c4ce829307b305ac1d0c28501390c5e06480d306650b1e15c8a0910490ab6156834506e50ab617d8808853f171c3ba41f980a601340fc429d85060dca093c52d144614aa08cc407070a27d41d741099322115427c40db855a079205fc29f053a225a04ec3b905d61bd41d04047870a27aa00fc2e50c2d00362e38614800f007c023800d000e247410e81a1013a09ec0888a0701b6255a04ec13f1299011e006800701120b1a01cc49511e209ca006c00d003f049c19f400d85da001c0068287002f023c4b0400d85da2a0c0038317075600341b9801f002e125200fc4ab0b8e1d644e3801112060462006c0071412003448f813f141500360038317075600e40918a0905d60b84023891d015e03d440888b310ba003400f80bf10de15a42af85630ac204244ae84e8808f171c02387650ede1c443af82f506c2027201cc2eb11da0b34160803905dd0eae54183bc8743171c3ac43739166231c14f8810802f247403e81471022223c0c883d8800f001c3768017058f)) (q (ReplayFast.packedGroup 6 0x4c40f584110c85042e1728245021618f20ffc481006d042e1af82f080471a5401180b902160b9434c818b0cea1a7c33d82a907020cac4aa83bb0812052437e839705fe09f42438686821702e4011810b05ca062c33a869f0c8e19ec34682f706be0c040ff837503260a8c23f869d113e11c4232847507960c1409e83b101c62592085c647048614e2011c6950172008c17e869908220c5a011c0b90316008c0ff80f101720b9434c818b00461a2c1b482970812042c10482e506ea11fc23a85970d0e1a3409a865a852f0eec46582eb052e0a04161829a80470b9405c802301720b6c18b832186fe0bec3ae43178cea062c1dd8281072e10b40a3831685b71bec121858c80471a641a1818b0d160da418d88c5050202f401188df1136203a06dc3ab135102e605c80db0bb107ee4bd803681b702e406d863f03f6091c129853283f718fc34780ab03f6091c33685330cfe1a44207828b0932125c232846d05220cfc33b82f513660f4c190807d0b26026c24d4291850204820fdc3f707ea1eba06dc695017307ec06d80b905ca176c2e985dd09d20bc424b835f11ae075c2eb41fb81b602e42ea836103f5036e05c85de801b13a4250848302be216c00640b9864e02e4055c409076a0dfc5288185113a0b6c06d89cd0156296206dc16501b502e619382e505220f6427482f109420d7c241837b026207ac34d86710d120e0405c41eb89d2127c20d81eb14450f66148832705ca1a7c33a869d070202e4346835f03250a4617283d907e624ac207849f092e128420d88d709060dec09883610a760a443348683016607ae1e4826303d60f721ecc2e50d3a0ecc34343d582ca1522193c64107aa094c193869887ab0b9434082350d310f361c089c887670d840c9c3750a1a285a01cc385029e00e205fc0bf032606643f44317879e004c44887eb031e205c0d083cf002622a20ffc04f05c503960ff83fd01ca0be42fc8135078e11dc23d846f08b60df449942678b9a02143d341c3921e0c5c1de81c28437099c10d43b18cf602142cb437183f20dc21d7c6f70486162218fc9c5063d0eae17d8410811f023c17540ab84de02ac11643a580da0bac41b439d868a0e7209bc13703950e86116827b029e04140e542d78d160da41db82d68347082c0d1431b86d21a2c175806d0686231216cc1850636102416c83b286370fa44cc87d900110b6647682d906a602bc18d439d876e20f216cc2d906e10de61db834305d601b44634373871202e21b7c2fd071204a21b6c2e503ed0d564a5842e869f289c231406b885201aa0d1c1610b7d04a64b989c9147626040d1812913d903564b982a901a90c9e1238534864b151412485ec83f717640fd85d4851f0a3c0af432382861ae2148c69b0d2611a4342410b827e022c0858a57087e036420b826705220042129c20b04a503b6076801085af0d0c46741c394ae0b5c0e1806485af0b5c0e44317827e295c48881c7038a0b8c4c7889908210c2601385ae85df061c24e42ed8812082c0c3822e85af10241c3814f0f310b0e21f802700e60b0a0d5c18302c206aa166c62f048a1be208fc27b023e0e72164c409059105361e6814c80c3025c03042cb85fe0e92164c20b03061e8a04ac09513190aee1e682a681ab03541df40ed93060fa407642b5807a04340f982b505750b0604489a2857b248449b8a1b0cf90aee0f9827a856b24ec44242b186de24d44e840ed8552272421080eb01da22fa156c0e502790a86051823b1466028a059c9310166057a148c1bf073d0a3e42d837685130f1c44f408792fe021c1a442158552293421183e9042909ae0dd896b05ae265415a425985460d22129c1830b0501a601b806904a61254102425380d200dc002822a846b0d841784233848a14f2102c6cf048a1862101c205040505f6123856c80d300dc11981f3000a1b3c274878909320724514817d086206c43a2848b04c601a2119c0370cdd08ae3008a5a8407080c2f240a193fa147412489fe80cb0e1c0504015802a019210ac259116107de1fe82c883e315b42d8862b0efd06f617e8410833b01344cb8572810f0f1c22c404387d2291a01bc037010e07cc02180050146091430d406181c221cc06c4037837a01841bf819d010e07241ca8283006e053c105840912fa26fc171808b027e1e720cec1bd00c20dfc02180870392073c1ca80410506082c0a78409009a265c1d989eb0521036e1da89aa8143082c05040618086018406d8087039200dc0e781b1029e21b41dd81a912ae022c224813f0216098c07183f3081e126421882530e8d036e04381cf13be07240a780da81e30bec19e840b0152119a030c0f1010e147c03083ba8237091c2f140f1810e07240e789df023603c2034c06904f503c61dd88fa80a301440d440db8352034e1dd886c810f010c33940758dc60e4a028ca6b04f5010e02181bd12da08542dd83810416270403a8a0d078e1d740c380f10c21010e021848f00a207cc0434051837a123c0218381042a289406981670702036c02987a900a201340df80f30306244c2bf40d38702123c02180db009a01045148086808706f41c08215041625b400281f1045606740d787ad0306034c0fb827504f2010c2ba8234835f06e400e40d3800a06f44b68381042a082c0f8822b033a25f41f8840f093210c43d681830352) (ReplayFast.packedGroup 6 0x1b643ae830b00fd010601c80350046002c0218343037a01a41b489e105d60c6c46280d105ca046a01cc03500d6008a01ac0350066002c011806f007204fc177804105ca00e4487806100ca0d6c03a82050f1501d64c6807d00ae0cec3e086e9048a1892032ca4505ca24ac0c987d2806b00cc0058023006a00e4020833f00de04fc1de828700ca1e2c077877e80cb00f44c689c707ca273c0658122806b00d4019800b0046070c01c4035806603d40058039077202dc09f804100ca0cfc030886f050e2a64459843f04fe208c01a88ad022a045c3da83df0f9501960058023006601041dc803913d2295c175843f050a2a6a020c29b0ee900ce03a8041004600cc00580d305de008c019840b001602641a2804302d2082c0c380650822295428d822f03660cbc1968a6904c60f1c1ab81e911ee20a4498808081530a0c03f4075806601d420480410046002c19f80a9012e05a4436820b030e08bc252827701c102a6204820b02c5010601180330016010419080d280d7002c069404180d6008c019800b00ea02a4020807f08220c340b4886d094a0382020c033004601ac4f08143008205a452040a98066008c03a8409041601fc185844280ff0e0c0b4839480eb002c01180d3006501ae0d68023006601ac0b48059006e0c6a035c00b00d20d0c1b483bb119d010e085804280d317bc345405786be245423540338066002c037805700d200e4030897900160bfc035878b136a1f52034c00b01b600e202bc00b006601bc02b806880df18a43e540698436018403580690df501ae10280a9059901a63e087510172172a030c0750f41015e019800b007203c419e804902760c2201cc547007100ce00580330c5218841b086dd053500ce3da87cb0df6172c01980570f420184042878b024e02ac1a740578f961bec01987b50f961dd417283b3037a1f4a019c7b50b96086c3e0875101ca1f52010c8ef00d5002e011800b00ae002c1298033004205f43674021852e008c0f9802100d20fcc48682e51256103c1af84a109060dec098827b04c602cc2e081330b0100ce011800b0066015e129811e806700cc3c5405182660dea019c02300161bec3e582530eea07cc2c680330b96058426a403385ca04cc03f837b0faa11fc2dc8435089a1d440808a81006628aa006c4d5006d002e0378051029a0cfc011800d147205bc02b81a3079e1edc274849711ae002c511406f80a2008c0d187ba80a30534011800d00a20cfc0b7803700da0bac51c806f00260f3c464406f867e05bc01b806d05d628e405886cb116e09f403783b305161dba028c11d0046003451c83fb00ae0574207849711ae0514131816f03e6060c028400b8792285c468835b10f6098c05b81f300a2229c0cf81d300161f920aec023001a28e408e83cf0026053419f8023001a05bc43d8057016e062c10f8021049a114c220815d0422025c41f411d80460034365827d14720fec0a6811d00de103c24c846511fe1e6c146875a80df1de43d2806f0f9d0476011800d029a0cfc02b83c90d960e0451c83fb031607cc50c802105c60ae40ba82b102be103c4ea83d1093204742bb81a508ca0f4a0afc68b118a0f6c451414d804600340b78481006e068c3c74145927a26843e6400d801a1e2c3bf878501df08d42db875680c305fc3e5400d80460034010c03d02c228a2006c02300ae07cc1718145004200340af8a4908120614077800911b618440ce826d09260a941258740804307cc171800d081206140a6814300420182006c33f076e22940ca800d07920f6c46882c1118d06563e587b502ff1dd43d085cb0fa60d841248468828b008c0f981a3028a06f40afc7d507e606540af81eb0ed9057e1f9892b0f9105160f983b7035500363e387b30ee20d8400640578046015c08fc16f03061592034c6f10b0a091c3e5405780ae008c0f981e500d2051408f826302fe24c40af83c705b217ba0bfc7cb0f6a01b40fb414585d60d0c1db8379118e16dc4864069804607cc02b88850292135202bc02300ae01a41a08099028a05bc01b8081074905163c584e90942120c0f8878480d3015c011814502c201a20a2c1ad0635015e104802303e6015c031c16f003a053c2b2405781320d040c5821f0a320e744178399030a047c416826f03a205fc222844b03da018c02b81448413082401182c9052a07cc15683f3121a15e41a183b711760a2c14b87c706de07aa156c2c9035a0b5a14bc7e70b15092617a84ad095e119422e830508021bfa118c277046102ae1e3859d0fa9010e1d7862c80730b6c3184023804602ac14b811b04660ab414d866500720eec021411b8492046a119c2330a410ab601180ab052e0e2c14b802301560ab4161c9d506c20f5c17842ad8c1e0914360429b94ce184a055c0ab0046197a055c0230c6e02ac14b8023048e094c29840ab85360a5c01180ab0cba27e4331429b8046198214bc0230ccd042e1928245048e149a054c4e90942120c24c847508ca02a435b859b055a1ba417f89b48153091430385910172266c165862480eb187c12286d680730a5c01c849c808702a4205804300ea042c1c8429792da042c216428f87021ea2104c34307a907ae0ca828e8217082c1c78a02817302144d640238172008c122863f004602e4122810b05ca0bc42748361094218ec24182ff06f6)))) (q (q (q (ReplayFast.packedGroup 6 0xeea033c067011f011c09a4067921e019c1c38161011d019e000830f00fe12ac18780470282019c175890f05f6009408286f5065223bc0a98a3701c9023e17d840713d6052c3de4067807a023c4e3402591e60094033810c808f011c0818107121e00040b080c504f504161db81210775011e17d8315121e00040ba8047050a04140b780e4820b073c0e481051459011e4878160807f00040da8047007d05d601e898d04f204da0b9c2fb136d059e477838902cd05860f980e4826b0834410405185ca0142044c08905a104a635680850b49047e08f818f03221f7208fc7db0332211a011c1290046047c17281f704ca000439c412982c205cc01182c3063202a41c281350552167409483c705fa1d041708098826b0b0c1b08135095a10e40584135858611d409a87c082e7008c0a6811e80470584161836102e60994000800b05ca02641ba83c708fe11d409a80230e6105ce0fb816385ca002a0b0c2c300da07dc13280010e2d02be1c083c1051e0224057415f8ece0c4a043c001010e1ca20aec2e50325055e02e8063013d05561328156829b0b941d94069841e01a20a2c3cb054d04ce00082b2824f001403485e2824720140c88886823f001436380010e1a08ec3ba411b823e040408d86f30dee000412886aa823f1bdc00086f1014618fc0dd801d040d046e37b80010de2046c31f411d8002081a08dca39040d03fe17e80ff137629d40838980822f07cc0db81c8822b018c02e406b82d201aa085c381029228ea080c0010e06001435a823b0e9d03e600080f881e714fc079854b0a7a0fcc2a2892b06b60d7c0518a770a8503ce2a083fd0b86151429e892b0a9503be0c5805c81d3000431980e9014503b611b86ee80b3016430e40e9846e1cfa052c0a50d650396002805d81ca0172070c0a90c460a2c30a40198002006202fc0b701c2017a072c0b700bf001402f40e1816e001400080f9000a02dc03186fa818b24ec0e540a181420314002809e818b0284058c0010e75028600280a114ca017a050c0a10002155c2aa83811216153a050c0010aaa0d142ac854d0aa60b9446382f105d60d7c2ab852f0162154202fc0010142031400080a100bd017600080a10a96104c2ac405b80b6017443340db812a03b206ac2f70005034e1fb8901147e0b84151890481a30a8c52640cb85e625ca004c6f7001218b2063c76306d102ee21e824e81730bfc47740b3800208aa058c381037228ea04ac169127e21b40588a21007a23a426a848103b60af413c85ab012a0e0c1ca84a5036e05541dd80b301e60b1c51782be816703a442083e5067e283450540b182d206e447440af8ffa2872054c0af01521d4c34e87d7041a25aa057c0a90ea61a7413487d30fae06ec14740a980021cf41ff82650f9e1de417280af02f602a43e140af8f9e0b940fb87b88157140449240a98f1a0dcc3eb40a58b4e0214391409f800217c204cc361146210ba043c2450d4d020611b823f0dc901f6311823b0bd101c640386b080170004038800b00fa08ec3834079803a28640f9816f043201e203ec00b0eb101d609f82b48017000414f807d07e601d4000807100fa08ec38480810b42021400280690c921c3c00582e90e150206000807100fa08ec0028069001a192203ec00500e201a403e8a210ccd01f60008711000a01c403485ad0cce05bc3b7877b00d6002c3a1834b0ed501d60028071052201a2038c0050d7a001436680010d4208fc2f185c70522001436680010b8e1a8411f85e300e21b2435f89230932119431b80a300161b2c20e86c280e3001436680010d4208fc2f185c7000a28e431b406f85f20d8c253406b8702039c0dd8a2502e628ec4f1400d83e605bc006406980d20186000806080d3091400085f480cb000435040618e22185411b86cc80bf181419b85f280b31b4c11b8716808729ec32c404184ca07da01cc73b14e60a0413e82a9079a0f1c4aa83810e461cdc1aa80390e520354203842880730bf417f87230e520d842178355096209f42418977120500d61c080288067141c1f58a4c805308341354023879a1cfa00cc0050d65002e51c8381147627241548175036a257c33e4009846e1cda001c499092e11d446b808680030014011803510da0004011807f0069000601a8009000200cc0018023071e243c14184d504ea0bb2004c00b0775000e011803510da008c01a807f006a002c0198023077600041c78003150a0a0a001c059012a09e426a4001806a00cc011800b0072010419f8001015200f4001802700e204da001c03d07ca04fc06f80a5026e07bc0fa894105760af4506400180820cfc01a8039081200cc011800b00c20bac00480010052261c52c82cf053a08a43f080648003002c0148023006600d4020806100120bac19f80f5043e000c1378275015e1f84068886b1142215c4058199013e000405d40038016008c01a8033008200e4030804300120cfc07a800301d20b7a001c27b05d6087c05789410fc208b416280d107520e8c43588ab10ae202c464801900be027c0ec80030875010e175833f00d20da4021880f118a031c0684065846615a2004c035006604e4020800b015e04c40118061008609dc13c823107420022021c04300d2213418d4061807a1efc13c816909a9010601a803906fe00cc011800b008204fc52b8911087e) (ReplayFast.packedGroup 6 0x2062007c01900360894110818f047a00b40c5800100d207040e28801112a213c40d8939083e016c418800f1276217a034c005031601a4400843f039501a613a8019005a006c110818f047e062c00080710246225449c841f038e21a441a881d00cb0444032401b800a006411f80690036214c0398149024600b4132839f0d7501ce034801b04ea2002034c005001600b43fb806900e6222c172811a80d3062c01387f680cb03ec2cf40618316014400c823f005a046c1b086db05ea031201cc5cb0f960d2c3a84019800a0064016806480330064016c245005900660c58005011e03940308039000200641f9840f092e028c46b86dd06c2019e02882ff1312080a01cc18b0002001405986b3005b08dc00082430ab2083c0308001046e1c5c01c873e8007019c0c58061046e02dc001805105f2046c1ae82e50189000e0308237047e062c001859f0df6016404a86468007000c030823f046e01a40168a5f0df500b60308237047e1bec0018061046e046c07a8067031600b403d8237023608fc36d83ff06be0d2c35d80c304c624942be8511095a03dc041407b943e025c06e402d846e08fc36d806704fa00b42318473069602ac09e86bb04c6038c48440698316018411f805880c3000c0c5806100a2023c050800b00d20b9403d82fb14be07fc17588c7071e0c4203dc07b00d3002c033818b00c2014404780a100020b9432c871714260292030c067031600040478061048a02dc18e890101a60a641d386a480c3019c0c58003011e0d740308069013a238c4078197032221e40a3888c813b0d7417288c480d30c641b4400380ce062c0008003046e0914034808f0162027402882f905ca026430181710e7d027619e8237000209140c580af00d1000e04e818b00060ef2062c405023610641ba8223063d000e0c58067013a02dc08d800300a20cfc069801905f2036c240838d0189036e0c5805881a7000405980d3040502de0c580010d4208fc0304003813a046c19e80b700ce062c00080db047e1a9417b83bb01460dfc00184e881b7027408d833d016e019c0c580190db60bdc1dd837f018b0b941ff835f0c060dd405182a308fa09541df40b783160ef204ec09d0163062c05980a1046e1bea050c18b016602c204ec0670316000404e833d00f6018400480a1046e02be17286590e2e02960008723012a029402b40a1813a0cf403d818b00c2062c0008009014209f421680e881430b94033802d08ca10da03dc18b023a08fc00082450d421a94033835f016e0fcc207837709321284232847509062764235830706ea09fc07b807b02260b9c215409d83160274000833f0ae2080a04ec09d00020cfc2b88716813b062c11f833f0ae20162047c001023a1cda033c08f047e0014033408f80021cc412280050d5102360008245047617f2043c16f03fd0206033862680fb04cc2f34067800203b4398405f80021c1435d82370c110166000805880a30144040807c80a3000404385fa8063011c017c58d000a045429c402d8db62764377402b805600b42078050805b0fcc028402b800200ac2738051000a08ec26f402b8062125c46b800500560f1c01680a309b2055426d803509b900b60158031093210c44f8802d012a017c07384fc805b1264017802d1472014411d8245098500b601683ce805f10c44f8805104761392016c1bb006a02ba015c02d00621264218802b005d00b601880050932127c244843106fa0e041bf84eb00ce02341e4839b098a05bc08b402b893210c44f88435005a00ac04e808f12e202844b7850313c213f2050c4ef13c213c2017c005005a00bc05184d90c8a095c26d409d812a017c4b784fc811f12fc32284b88063014401884eb000a117a018c02d00a2126423a8431086a00c401584d30702023c002803703f6131c26689f112e2259c26484b701b6133a047c49908ea00b4018808f099e0d34268408f8216132a033c0a313e213d202fc09509dd014602f8031005a0144287850b069a0d7c23d847908b612c44f884f70a2e000427683ff124a105413183c712a2135a031c005008d014628980510982135c04a84fe80a3014402fc00509c5014626b805f00a2141202fc02d005625c4219845713e213dc27f82150a2d014627f8517042a03fc1408512808f011c11c824100bd011e0238247000202dc02e80a100a202a41da873a80a3011c12380b700ba014403180f880a302dc1cc83b70141011e05b80a1008e00042f080670d5e01443504067816e0ed404f805e80a3046c00080670b32017c1fa840f0942120c0284067808e00042f080b700be027c0068634808f02dc077403f82d20462012c33311ea0cd2003c047000e043c01e890f000200940238007021e00f40b9402580f20392003c02500ce0bec18880c5080e040c3738006804b0314000890f008e0bec0128067011e0e2404e833107ce041425583b713a603940b082eb007e2212082c00100ce031452f816900f2123a081c2fb080e059a062c06705f60c4448780c511de10a45088285003a0392062c40705f6011c00080670622040c06480c48207101c17d80470002019c1888103027203162d580c48207011c08187950ade00f44a081368207101c17d800100ce0c4408288e505a6040a082c2fb008e00040338141062223ac19c81038cfa0316142886d0432)) (q (ReplayFast.packedGroup 6 0x5400280e9002a00dc02d80530f1e1f4450c8a39001600ec054814d13ce024c3dd4037802a00143ea80150eaa016c00080e90e7e00dc00e8a39036202a4500824e80b7005434f4051802a016a027c2fd001900f653b800c802b000400a40398372204a019c353001900c63e580390f6a00cc3a880310046172a01cc03300021cec0188039001a0bfc3c580330ea2099401e8353089e0d6201ec2a90fa900ce34c805100b600143ea803312f21cec006803d0dbe1e8417b87cb0df607f41ff86990376011420a84ad08ea0f841a4837d01a100ce34c87d5000a1bec3da80010e7607f4027800d03760ff43e58033078e0f0c151896f06fa01ba019c2f9085e17e425680e308ea0964019404b809605b202dc063005d00c634c878b000a00c4000800300ea18c2029c69900a31f54027c2150f1500f636f80510e760ffc34c803d08fa235c027405181e20974440404f9232105413183c712a21f5201ec7cb001a0c6400380010b961cec01c89270b1a2984106803c806f1cfc13287548063027c0184015809e001400a800b006e014405183f30476103c390873509420b944f9892b09060dec393835b06be195c098800d03e6007451684f280a3001400a804f006e021c52780a2806f00540278005001601441fc823b0236103c24c849708ca235c01b829112560d7c1b0800d14e6262413e82f305fe0c0c36a4037800a014411d8015009e00dc0b7863880a3013c00a805300a200da029c015009e06bc029801500160e0427484970942235c326865301aa27cc00681d70c9d014e00a804f0522013c00a838103f601460b7864a809f0014027801500a20a8411d800300d61742028c015000a028c027800300d6173a027c0050542001400a804f00a6016c028805d050203fc00680d302390176002820280b70014027805300ba0054509820280a7000c03e404f800a0fcc20784a1092e235c00a83810016047406a89f300ce003200ac01500a608ec32a4015800a0054002805300b6013c0058a530e6608ec38e812907e60b94495805713660d6c065800c809f014c399800b07e6013c1f9800b00a60bf411d892b13ae1ce202dc053000a02cc0ab823b00ea1c4a029c00500161ab41fc80a3023624ac1ad836106be1b8400682ff12e61b3a027c9470019003e006886d001e299400185d2801f042c4b6400d809e003c000805300b61cb4006865080b7014c002800f04761ba4006863c80a7000c04680050bd5013e3c187c1001e02543464045878e0f24022403d84c206dc09a89ef02bd003e000800f0f82003c346804f007a05bc0f0403d801e00f2027c00f0f8a00140078731006a1d3402781b1003a0202027c2650dde122c22d8081096628e44ba80a8801f00141f9804f00a6016c001815700be08ec04685a30e3228e40b7801d03e60214397814f00161cac2d489b31446057451b81a90e4a0bcc131835b0032239c06688e511e6003a02fc00500a6055c001804f0d5217ac51c816f003a07cc375814f144628dc0d482630032239c06681d480b7014c02780050006021c04685ea80a7014c11d865080a7001431e404f800a165201ec0030c4d00b61c481bf041a00ac51d8a42805708343ef400f904e20bc41988371076074c007401f803e049a00dc165030206a200cc1a704f50056367823b0e25003e0158014800700140078177003208fc11e802d03160004079800302360ffc01e827903ba006c1c3815100be27ac100826500a224f401184af0b3e114404582270136066c06c4045880602a201ec02d003208fc007814f028e0724323401b801e062c0a88387005a046c001814f04b627ac131801a8007062c000800f0016000c0ee81e70312051c13d804b00a601dc1498027017e0eec5364003801600b408d82e5003208f40798003001e018420382ff02a5003e00c823d005a0014079800f04c608fc0c5803d0236002c00182e505fe0ffc20c80a306b625cc02c403d805a001408d8005001e098c0c5801b80160db4028400f8316003c1dd801b080e006411f823d005e00f409f802d000a046c13d818b0016000c17282ff0f222524477804500d202f201ec01b003208fc11e802f009e062c01e805b000a252406f80d9067a025a02dc279007b006411f823d005e013c13d803d01ae075201ec04f0032047c112822300b5006e002818b003208fc11e802f009e00b4028811b06c2212c032813f04f6006c0f780590b5600f41a8894f057d019600c823f005a062c028811b0c8e006411f802d0b3e008c35d825f0145006e00d8370809f0014027405b8fe2066443e404f809e062c00c823d005a03cc001805b014e01a400783bd0236002c172806480d30bac2b7894100ee09ea032c01900ca033c0b4804480cb22ac110888880b7006411e802d01e6000c005811b031600044c980b5025a28244ee8051067e0b941b088c4809f0064016823f0c8d006e02783ac801f006400d818f031a0884007805b00ca048c0d0889480cb019400d8801031e0064112884f0256000405680cf1149019600d818d00320884007805b044a05e40c8823f031600040ef804f03f228143f180ad016a02a420380050172000a02dc18b10ea1fbc43b81df125d003e00c801b044a063411f802d0316000400788750fde211449c841f043a016c21f81cc80b720ac432842700ca) (ReplayFast.packedGroup 5 0x26200ec0370376019c011807b1072043200cc01b001e005401b808300e600740dd81b500aa00641078001008e01641398323005d007600e80308037003c00a8013802600da007c01900ae01bc0028037002a0004015806503fa006c04b85bb076a27940ad827d07fe084c03a8011008605ec007401b800a024c01b802b0766064c02f835b06be00f2004c015012a01f2002c005007201ac1078037002a01f40008035020200240348a39003a025c0d880bb12e9004e1c0807f02d206e40094019800a00e2003c0070029004e0e682b70789001e003833d00a1001e4c28051000e284c0b28030800f1204031802f067a001400382fb00260f9c4d385bb00b1004e0038063005e0cf403682eb04e2008417d801901be04ec0a18a63004e004c02a804b11b2254c157848f0ffa006a009c2dd05aa13e400988c8804f0cf417d89b905a61154084803306d6004c4618861068e233200cc00700c600bc00088f300320134013802580f2024a00cc33d05f600940018061067a09c449485bb134a0e4c00c819f025e078c0ac4021921e0142003c02101520a0410b8007121e029c01f8052800f000406487ab015a0244024800680430bec054828100020f9c1c180a5015a243c01080a781520a0404940a587ce000406482fb0092049405380a5000f001c4de40a9917a0142008c011015200ae0b1806a802302a4035802b06be02bc037857b002102be05480570152024c055c2910029015e001805680e30a8c144402b80e20046054802b002102a600a80e7006d017602e8032814b1c7c04840a3809e00ca005c28b00150036154800c81430aac006408386ca0032039c367001901c6075800c80bb0bfc00640098002002201dc095002900e605180830236017400a803b0072003201dc07100760254041403b807602841a58072814300dc00a8035010501c600080708063000c0304015802a00c2022c0150089027e00a8754813b00540b54059802a0162017c015005d002600a8008813700540704043802a010a04bc015015101b600a806c802f005400b4013802a004a049c0150ce9023e00a87d4811b00543a5408b802a1ec2043c0150ef9021600a8716810700543694081802a1e0203ec0150f0d01ee00a85b280ef00542e44075802a165a039c0150d7501c600a86b280df005433d406b802a1a52034c0150e6d019e00a874880cb005432c4061802a187202fc0150d0d017600a864680af00542ef403b802a167a01bc015006e00343e8803b00ba1e9c53c805680bb005402d8053000a1f54240816f01d1014e00a878e807700543c78015000a028c02d87d5002a02544f08266806f))) (q (q (ReplayFast.packedGroup 3 0xb402d400b800e013c00680c7001d000e00180050156002a007c00d0145002e0008005000e000c14a800b004a0eda005c06d05d6025c00280071172002c0404003802a001400383bb052a003c00180970776001400383c90136007c46080891171003e2b88005801e001400d808700320d7c00e827d00da12a200ec015003a00da00cc01b001e005401b801d0036008c040800f0032005402e8031097a2862011c01b010e001417a8361004609f4181835508ca0f5c07e4023806e003c00a801d8d9600c200cc01b001e001400a80370032020400e84f9078e008200ec081006e02841a88a5d01820074022802180da) (ReplayFast.packedGroup 2 0x5a008c005000e002c0068003020202340b1809911aa0f1c4a1809e8017000c0028011001600da008c093001a00040018005001e004c005808e801f01b403e8067000a001c04080410109002e0a2800a801b000c006800f006e0e14014400f806e00340018969078e0014003807d00420202006c0930022)) (q (ReplayFast.packedGroup 1 0x3c01d805e8007004400580010006004c00a806904ca159c0048076802b058c00a8036802700340008012802b026403888d48027001400380430056) (ReplayFast.packedGroup 0 0x140038001001a002c001808b013a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15677 : (runProg 6 (evenMask 217) (s15677,get4 s15677 0) p15677).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h44 h46 h52 h54 h56 h63 h64 h66 h81 h94 h96 h100 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u69 := (R u81 (R u65 Z29 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u7 := Z300
  have u71 := Z301
  have u17 := (R u81 Z811 81)
  have u92 := (R u28 Z1394 28)
  have u118 := (R u54 Z2772 54)
  have u120 := (R u56 Z2878 56)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have u124 := (R u128 (R u126 (R u96 Z3303 96) 126) 128)
  have u112 := (R u128 (R u126 (R u96 Z3306 96) 126) 128)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have good : Claims4 f s15677 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6837 u52 52),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u57 Z1248 57),(R u57 Z3032 57),(R Z5096 u50 50)⟩,⟨⟨Z453,(R Z7586 u52 52),Z453,Z453⟩,Z1755,Z3760,(R (R Z5279 u22 22) u50 50)⟩,⟨(R (R Z678 u30 30) u46 46),(R (R Z2131 u73 73) u97 97),Z4571,(R (R Z5413 u53 53) u124 124)⟩,⟨(R u81 Z944 81),(R u121 Z2538 121),(R Z4877 u50 50),(R (R Z5723 u38 38) u124 124)⟩⟩,⟨⟨⟨Z184,(R Z7031 u44 44),Z184,Z184⟩,(R u28 Z1346 28),Z3353,(R Z5159 u50 50)⟩,⟨⟨Z515,(R Z7723 u44 44),Z515,Z515⟩,(R (R Z1839 u44 44) u52 52),Z3863,(R Z5315 u100 100)⟩,⟨(R u71 Z739 71),(R Z2213 u44 44),(R Z4756 u100 100),(R Z5469 u53 53)⟩,⟨Z1008,Z2645,(R Z4954 u100 100),(R (R Z5777 u50 50) u124 124)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R Z7198 u44 44),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R u28 Z1404 28),Z3489,(R (R Z5202 u22 22) u50 50)⟩,⟨⟨Z557,(R Z7832 u52 52),Z557,Z557⟩,(R (R Z1975 u110 110) u118 118),(R Z4115 u124 124),(R Z5354 u100 100)⟩,⟨(R u96 Z798 96),(R (R Z2291 u112 112) u124 124),Z4790,(R (R Z5526 u50 50) u100 100)⟩,⟨Z1103,(R (R Z2767 u118 118) u125 125),(R Z5030 u50 50),(R (R Z5826 u50 50) u124 124)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z7391,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R Z1498 u94 94) u125 125),Z3658,(R (R (R Z5252 u22 22) u50 50) u100 100)⟩,⟨(R Z598 u92 92),Z2030,Z4295,(R Z5384 u50 50)⟩,⟨(R u81 Z891 81),(R u63 Z2407 63),(R Z4840 u100 100),(R Z5672 u100 100)⟩,⟨(R u71 Z1165 71),(R (R (R u57 Z2948 57) u58 58) u61 61),Z5073,(R Z6760 u44 44)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z6867 u52 52),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u121 Z1274 121),(R u121 Z3059 121),(R Z5113 u124 124)⟩,⟨⟨Z478,(R Z7623 u44 44),Z478,Z478⟩,(R (R Z1764 u66 66) u100 100),Z3789,(R Z5287 u22 22)⟩,⟨Z689,(R (R (R Z2162 u44 44) u46 46) u58 58),Z4631,(R Z5444 u100 100)⟩,⟨(R Z968 u67 67),(R u121 (R u81 Z2551 81) 121),(R (R Z4887 u112 112) u124 124),(R (R (R Z5739 u38 38) u50 50) u53 53)⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),(R Z7078 u44 44),(R (R (R Z191 u66 66) u67 67) u100 100),(R (R (R Z191 u66 66) u67 67) u100 100)⟩,Z1381,Z3385,(R (R Z5172 u50 50) u112 112)⟩,⟨⟨Z529,(R Z7732 u52 52),Z529,Z529⟩,Z1905,Z3880,Z5319⟩,⟨(R u71 Z746 71),Z2223,(R Z4762 u50 50),(R Z5479 u124 124)⟩,⟨(R Z1017 u92 92),Z2649,(R (R Z4995 u100 100) u112 112),(R Z5790 u50 50)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z7223 u44 44),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u28 Z1414 28),Z3545,(R (R Z5210 u22 22) u100 100)⟩,⟨⟨Z573,(R Z7845 u44 44),Z573,Z573⟩,(R u7 Z1995 7),(R Z4199 u22 22),(R Z5358 u100 100)⟩,⟨(R u81 (R u65 Z843 65) 81),(R (R Z2316 u46 46) u61 61),(R Z4795 u53 53),(R (R Z5540 u38 38) u124 124)⟩,⟨(R (R Z1124 u94 94) u118 118),(R u63 (R u56 Z2830 56) 63),(R (R Z5040 u112 112) u124 124),(R (R (R Z5839 u50 50) u53 53) u112 112)⟩⟩,⟨⟨⟨(R u71 Z362 71),(R Z7459 u52 52),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u96 Z1581 96),Z3713,(R (R Z5259 u22 22) u38 38)⟩,⟨Z629,(R u56 Z2049 56),Z4351,(R Z5391 u50 50)⟩,⟨(R u81 Z897 81),(R (R Z2448 u112 112) u127 127),(R (R Z4847 u100 100) u124 124),(R (R Z5681 u50 50) u100 100)⟩,⟨(R u71 Z1175 71),(R u121 Z2961 121),Z5079,Z6798⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z6879 u44 44) u52 52),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u28 Z1302 28),(R u63 Z3228 63),(R (R Z5131 u100 100) u112 112)⟩,⟨⟨(R (R Z487 u66 66) u73 73),(R Z7632 u52 52),(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,(R (R (R Z1813 u67 67) u97 97) u100 100),Z3835,(R (R Z5293 u22 22) u112 112)⟩,⟨(R (R Z704 u94 94) u110 110),(R (R Z2183 u110 110) u122 122),(R Z4675 u50 50),(R (R Z5452 u100 100) u124 124)⟩,⟨(R u28 Z978 28),(R (R Z2607 u118 118) u122 122),(R Z4915 u50 50),Z5753⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z7126 u52 52),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R Z1390 u92 92),Z3425,(R (R Z5181 u50 50) u124 124)⟩,⟨⟨(R (R Z543 u67 67) u73 73),(R Z7810 u52 52),(R (R Z543 u67 67) u73 73),(R (R Z543 u67 67) u73 73)⟩,(R (R Z1922 u69 69) u97 97),Z3885,(R Z5323 u53 53)⟩,⟨Z758,Z2236,(R (R Z4772 u22 22) u100 100),(R Z5486 u124 124)⟩,⟨Z1023,Z2664,(R (R Z5006 u38 38) u50 50),(R (R Z5800 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z7261 u44 44),(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R Z1470 u30 30) u61 61),Z3575,(R Z5214 u22 22)⟩,⟨⟨Z583,(R (R Z7851 u44 44) u52 52),Z583,Z583⟩,(R u71 Z2013 71),(R (R Z4227 u22 22) u112 112),(R (R Z5369 u38 38) u53 53)⟩,⟨(R u81 (R u65 Z851 65) 81),Z2336,Z4805,(R (R Z5575 u50 50) u124 124)⟩,⟨(R u7 Z1135 7),(R (R Z2873 u120 120) u127 127),(R Z5058 u22 22),(R (R (R Z5848 u53 53) u112 112) u124 124)⟩⟩,⟨⟨⟨(R u71 Z366 71),Z7496,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1591,Z3722,(R (R Z5263 u22 22) u38 38)⟩,⟨(R (R Z647 u69 69) u73 73),(R (R (R Z2082 u100 100) u112 112) u120 120),Z4383,(R (R Z5397 u50 50) u112 112)⟩,⟨Z905,(R (R Z2452 u112 112) u127 127),(R Z4864 u53 53),(R (R Z5693 u50 50) u100 100)⟩,⟨(R u96 Z1213 96),Z3018,(R Z5084 u53 53),Z6809⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z6957 u52 52),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z5142 u38 38) u50 50)⟩,⟨⟨(R Z492 u66 66),Z7707,(R Z492 u66 66),(R Z492 u66 66)⟩,Z1819,Z3859,(R (R (R Z5301 u22 22) u50 50) u124 124)⟩,⟨(R u7 Z714 7),Z2189,(R Z4745 u50 50),Z5465⟩,⟨(R u28 Z987 28),Z2613,Z4937,(R Z5764 u53 53)⟩⟩,⟨⟨⟨Z288,Z7164,Z288,Z288⟩,(R u28 Z1397 28),Z3469,(R (R Z5197 u22 22) u38 38)⟩,⟨⟨(R u28 Z549 28),(R Z7825 u52 52),(R u28 Z549 28),(R u28 Z549 28)⟩,Z1963,Z4067,(R Z5336 u53 53)⟩,⟨(R u96 Z787 96),Z2240,(R (R Z4782 u22 22) u124 124),(R (R Z5495 u50 50) u53 53)⟩,⟨(R u81 Z1056 81),(R (R Z2716 u100 100) u124 124),(R Z5019 u124 124),(R Z5809 u124 124)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z7285 u52 52),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1487,Z3591,(R (R Z5220 u22 22) u124 124)⟩,⟨(R Z593 u92 92),(R u71 Z2021 71),Z4255,(R Z5378 u53 53)⟩,⟨(R u81 Z859 81),(R (R Z2346 u110 110) u125 125),(R Z4811 u124 124),(R (R (R Z5661 u38 38) u100 100) u124 124)⟩,⟨(R u7 Z1149 7),(R u56 Z2888 56),(R (R Z5066 u22 22) u112 112),(R Z6744 u44 44)⟩⟩,⟨⟨⟨(R u71 Z370 71),(R Z7561 u44 44),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u128 (R u96 Z1652 96) 128),Z3739,(R (R Z5273 u22 22) u53 53)⟩,⟨Z657,(R u57 Z2095 57),(R Z4495 u100 100),(R (R Z5404 u50 50) u53 53)⟩,⟨Z926,(R (R Z2479 u44 44) u64 64),(R Z4870 u50 50),(R (R Z5700 u100 100) u124 124)⟩,⟨(R Z1231 u120 120),(R u57 Z3022 57),Z5092,Z6831⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z6852 u44 44),(R u1 Z12 1),(R u1 Z12 1)⟩,(R u121 Z1265 121),(R u57 Z3033 57),(R Z5098 u53 53)⟩,⟨⟨Z456,(R Z7601 u44 44),Z456,Z456⟩,(R (R (R Z1760 u66 66) u97 97) u100 100),Z3762,(R Z5280 u22 22)⟩,⟨Z679,(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z4575 u53 53),(R Z5424 u112 112)⟩,⟨(R u81 Z945 81),(R u121 (R u81 Z2542 81) 121),(R Z4881 u124 124),(R (R Z5730 u38 38) u124 124)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R (R Z7032 u44 44) u52 52),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,(R u28 Z1347 28),Z3375,(R Z5163 u124 124)⟩,⟨⟨Z518,(R Z7727 u44 44),Z518,Z518⟩,Z1871,Z3866,(R Z5316 u38 38)⟩,⟨(R u71 Z740 71),Z2217,Z4758,(R Z5471 u124 124)⟩,⟨Z1009,Z2646,Z4958,(R Z5779 u53 53)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z7200 u52 52),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u28 Z1408 28),Z3500,(R Z5203 u22 22)⟩,⟨⟨(R u28 Z558 28),Z7836,(R u28 Z558 28),(R u28 Z558 28)⟩,(R (R Z1976 u110 110) u118 118),Z4131,(R Z5355 u100 100)⟩,⟨(R u96 Z801 96),(R (R (R Z2293 u100 100) u112 112) u124 124),Z4791,(R (R Z5530 u100 100) u124 124)⟩,⟨Z1105,(R (R Z2769 u118 118) u125 125),(R (R Z5036 u50 50) u112 112),(R Z5830 u124 124)⟩⟩,⟨⟨⟨(R u7 Z342 7),(R (R Z7393 u44 44) u52 52),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1553,Z3707,(R (R Z5253 u22 22) u100 100)⟩,⟨Z599,(R u56 Z2036 56),(R Z4307 u124 124),(R Z5386 u53 53)⟩,⟨(R u81 Z892 81),(R u63 Z2413 63),(R (R Z4842 u100 100) u112 112),(R (R Z5673 u100 100) u112 112)⟩,⟨(R u71 Z1169 71),(R u121 Z2955 121),(R Z5076 u100 100),(R Z6762 u52 52)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z6874 u44 44),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u121 (R u81 Z1276 81) 121),(R u121 Z3060 121),(R (R Z5127 u38 38) u100 100)⟩,⟨⟨Z479,(R Z7625 u52 52),Z479,Z479⟩,Z1773,Z3823,(R (R Z5288 u22 22) u53 53)⟩,⟨(R (R Z701 u94 94) u110 110),Z2164,(R Z4643 u124 124),(R Z5446 u100 100)⟩,⟨Z970,Z2589,(R (R Z4890 u50 50) u53 53),(R (R (R Z5741 u38 38) u50 50) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z7093 u52 52),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1384,Z3413,(R (R Z5174 u53 53) u112 112)⟩,⟨⟨Z538,(R Z7787 u44 44),Z538,Z538⟩,Z1911,Z3881,(R Z5320 u112 112)⟩,⟨(R u71 Z748 71),Z2225,Z4763,(R Z5481 u112 112)⟩,⟨(R Z1018 u92 92),Z2661,(R (R Z4996 u50 50) u100 100),(R Z5794 u124 124)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z7224,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R u28 Z1415 28) u32 32),Z3547,(R (R Z5211 u22 22) u38 38)⟩,⟨⟨Z574,(R Z7846 u52 52),Z574,Z574⟩,(R u71 Z2007 71),(R (R Z4211 u22 22) u38 38),(R (R Z5359 u53 53) u100 100)⟩,⟨(R u81 (R u65 Z845 65) 81),(R (R Z2318 u46 46) u61 61),(R Z4797 u124 124),(R Z5557 u124 124)⟩,⟨(R (R Z1126 u94 94) u118 118),Z2863,(R (R Z5045 u50 50) u124 124),(R (R (R Z5841 u50 50) u112 112) u124 124)⟩⟩,⟨⟨⟨(R u71 Z363 71),(R Z7479 u44 44),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u96 Z1582 96),Z3715,(R (R Z5260 u22 22) u38 38)⟩,⟨Z635,(R (R (R Z2077 u100 100) u112 112) u120 120),(R Z4355 u53 53),Z5392⟩,⟨(R u81 Z899 81),(R Z2449 u112 112),(R (R Z4852 u38 38) u112 112),(R (R Z5685 u100 100) u124 124)⟩,⟨Z1182,(R u121 Z2962 121),Z5080,Z6799⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z6880 u44 44),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z1313 u30 30) u58 58),(R u63 Z3231 63),(R (R Z5132 u50 50) u100 100)⟩,⟨⟨(R (R Z488 u66 66) u73 73),(R (R Z7683 u44 44) u52 52),(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,(R (R (R Z1814 u67 67) u97 97) u100 100),Z3837,(R (R (R Z5294 u22 22) u53 53) u112 112)⟩,⟨(R u7 Z707 7),(R (R Z2185 u110 110) u122 122),(R (R Z4687 u50 50) u124 124),(R (R Z5458 u38 38) u50 50)⟩,⟨(R u28 Z981 28),(R (R Z2608 u118 118) u122 122),(R (R Z4930 u22 22) u112 112),(R Z5754 u112 112)⟩⟩,⟨⟨⟨Z247,(R Z7141 u44 44),Z247,Z247⟩,(R Z1391 u92 92),Z3451,(R (R Z5188 u53 53) u124 124)⟩,⟨⟨(R Z544 u67 67),(R (R Z7813 u44 44) u52 52),(R Z544 u67 67),(R Z544 u67 67)⟩,(R (R Z1923 u69 69) u97 97),Z3886,(R Z5325 u124 124)⟩,⟨Z771,Z2237,(R (R Z4777 u22 22) u112 112),(R (R Z5488 u50 50) u112 112)⟩,⟨(R u81 Z1050 81),Z2665,(R (R Z5010 u38 38) u124 124),(R Z5802 u50 50)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z7262,(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R Z1471 u30 30) u61 61),Z3582,(R (R Z5215 u22 22) u112 112)⟩,⟨Z585,(R u71 Z2016 71),(R (R Z4231 u22 22) u50 50),(R (R Z5371 u38 38) u124 124)⟩,⟨(R u81 (R u65 Z853 65) 81),(R (R Z2342 u110 110) u125 125),(R Z4806 u112 112),(R Z5579 u124 124)⟩,⟨(R u7 Z1137 7),(R (R Z2875 u120 120) u127 127),(R (R Z5062 u22 22) u38 38),(R (R Z5855 u50 50) u124 124)⟩⟩,⟨⟨⟨(R u71 Z367 71),(R Z7499 u52 52),(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1605 u127 127),Z3733,(R (R (R Z5264 u22 22) u38 38) u53 53)⟩,⟨(R (R Z651 u69 69) u73 73),Z2083,Z4403,(R Z5398 u112 112)⟩,⟨Z908,Z2463,(R Z4866 u124 124),(R (R (R Z5694 u50 50) u53 53) u100 100)⟩,⟨(R u96 Z1219 96),(R u63 (R u57 Z3019 57) 63),(R Z5086 u124 124),Z6813⟩⟩⟩,⟨⟨⟨⟨Z141,(R Z6990 u52 52),Z141,Z141⟩,(R (R Z1339 u94 94) u122 122),Z3335,(R (R Z5144 u38 38) u53 53)⟩,⟨⟨Z493,(R Z7708 u44 44),Z493,Z493⟩,Z1822,Z3860,(R (R Z5303 u22 22) u53 53)⟩,⟨(R u7 Z723 7),Z2207,(R Z4749 u124 124),(R Z5466 u112 112)⟩,⟨Z1002,(R Z2635 u52 52),(R Z4946 u50 50),(R Z5769 u112 112)⟩⟩,⟨⟨⟨Z289,(R Z7167 u44 44),Z289,Z289⟩,(R u28 Z1398 28),Z3470,(R Z5199 u22 22)⟩,⟨⟨Z551,(R (R Z7828 u44 44) u52 52),Z551,Z551⟩,(R (R Z1971 u110 110) u118 118),(R Z4095 u112 112),(R Z5338 u124 124)⟩,⟨(R u96 Z790 96),Z2241,Z4784,(R (R Z5497 u50 50) u124 124)⟩,⟨Z1058,(R (R (R Z2717 u100 100) u120 120) u124 124),(R Z5022 u112 112),(R (R Z5812 u53 53) u124 124)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z7287 u44 44),(R u7 Z336 7),(R u7 Z336 7)⟩,(R (R Z1495 u94 94) u125 125),Z3596,(R (R Z5233 u22 22) u124 124)⟩,⟨(R Z595 u92 92),(R u71 Z2022 71),Z4259,(R Z5380 u124 124)⟩,⟨Z864,Z2401,(R Z4815 u38 38),(R Z5667 u100 100)⟩,⟨(R u71 Z1158 71),(R u56 (R u54 Z2894 54) 56),(R (R Z5067 u22 22) u50 50),Z6751⟩⟩,⟨⟨⟨(R u1 Z392 1),(R Z7563 u44 44),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u96 (R (R Z1653 u92 92) u94 94) 96),Z3741,(R (R Z5275 u22 22) u124 124)⟩,⟨Z663,(R u121 Z2112 121),(R Z4535 u38 38),(R (R Z5406 u50 50) u124 124)⟩,⟨Z935,(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z4872 u53 53),(R (R (R Z5703 u53 53) u100 100) u124 124)⟩,⟨Z1235,(R u63 (R u57 Z3029 57) 63),Z5093,Z6832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z6854 u52 52),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u121 Z1268 121),(R u57 Z3034 57),(R Z5100 u124 124)⟩,⟨⟨Z459,Z7602,Z459,Z459⟩,(R (R (R Z1761 u66 66) u97 97) u100 100),Z3763,(R (R Z5281 u22 22) u53 53)⟩,⟨Z680,(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z4583 u124 124),(R Z5429 u124 124)⟩,⟨Z952,(R u121 Z2544 121),(R (R Z4883 u50 50) u112 112),(R (R (R Z5732 u38 38) u50 50) u112 112)⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u100 100),Z7038,(R (R (R Z189 u66 66) u67 67) u100 100),(R (R (R Z189 u66 66) u67 67) u100 100)⟩,(R u28 Z1349 28),Z3376,(R Z5166 u50 50)⟩,⟨⟨Z525,(R (R Z7728 u44 44) u52 52),Z525,Z525⟩,Z1899,Z3868,Z5317⟩,⟨(R u71 Z742 71),Z2219,Z4759,Z5473⟩,⟨Z1012,Z2647,(R Z4960 u50 50),(R Z5781 u124 124)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R Z7213 u52 52),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u28 Z1409 28),Z3501,(R (R Z5204 u22 22) u53 53)⟩,⟨⟨(R u28 Z560 28),(R Z7843 u44 44),(R u28 Z560 28),(R u28 Z560 28)⟩,Z1977,(R Z4175 u53 53),(R (R Z5356 u100 100) u112 112)⟩,⟨(R Z806 u112 112),(R (R (R Z2294 u100 100) u112 112) u124 124),(R Z4792 u112 112),(R (R Z5536 u38 38) u50 50)⟩,⟨Z1108,(R (R Z2770 u118 118) u125 125),(R Z5037 u112 112),(R (R Z5833 u53 53) u124 124)⟩⟩,⟨⟨⟨(R u7 Z344 7),(R Z7409 u52 52),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u63 Z1566 63),Z3708,(R (R (R Z5254 u22 22) u53 53) u100 100)⟩,⟨Z609,(R u56 Z2047 56),Z4315,(R Z5388 u124 124)⟩,⟨(R u81 Z894 81),Z2438,(R (R Z4843 u50 50) u100 100),(R (R Z5678 u100 100) u124 124)⟩,⟨(R u71 Z1171 71),(R u121 Z2956 121),(R Z5077 u38 38),(R Z6789 u44 44)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z6876 u52 52),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u121 (R u81 Z1279 81) 121),(R (R Z3069 u124 124) u127 127),(R Z5128 u100 100)⟩,⟨⟨Z482,(R Z7627 u44 44),Z482,Z482⟩,Z1791,Z3829,(R (R Z5290 u22 22) u124 124)⟩,⟨(R (R Z702 u94 94) u110 110),Z2171,(R Z4655 u112 112),(R (R Z5448 u50 50) u100 100)⟩,⟨(R u28 Z972 28),Z2590,(R (R Z4892 u50 50) u124 124),(R (R Z5745 u38 38) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z7103 u44 44),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R Z1388 u92 92),Z3415,(R (R Z5176 u112 112) u124 124)⟩,⟨⟨(R (R Z540 u67 67) u73 73),(R Z7791 u44 44),(R (R Z540 u67 67) u73 73),(R (R Z540 u67 67) u73 73)⟩,(R (R Z1919 u69 69) u97 97),Z3882,(R Z5321 u50 50)⟩,⟨(R u71 Z749 71),Z2228,(R Z4766 u124 124),(R Z5482 u50 50)⟩,⟨(R Z1021 u92 92),Z2662,(R (R Z5000 u100 100) u124 124),(R (R Z5796 u50 50) u112 112)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z7225 u52 52),(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R u28 Z1419 28) u32 32),Z3564,(R Z5212 u22 22)⟩,⟨⟨Z577,Z7847,Z577,Z577⟩,(R u71 Z2010 71),(R Z4215 u22 22),(R (R Z5361 u100 100) u124 124)⟩,⟨(R u81 (R u65 Z847 65) 81),(R (R Z2319 u46 46) u61 61),(R Z4801 u100 100),(R Z5564 u124 124)⟩,⟨(R (R Z1127 u94 94) u118 118),Z2864,(R (R Z5052 u53 53) u124 124),(R (R Z5843 u53 53) u112 112)⟩⟩,⟨⟨⟨(R u71 Z364 71),(R Z7483 u44 44),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u96 Z1584 96),Z3716,(R (R (R Z5261 u22 22) u38 38) u112 112)⟩,⟨Z641,(R (R Z2079 u100 100) u120 120),(R Z4363 u124 124),(R Z5393 u53 53)⟩,⟨Z901,(R (R Z2450 u112 112) u127 127),(R (R Z4853 u38 38) u50 50),(R (R (R Z5687 u50 50) u100 100) u112 112)⟩,⟨(R (R Z1203 u22 22) u32 32),(R u121 Z2963 121),(R Z5081 u112 112),Z6801⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z6881 u52 52),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1322,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z5136 u100 100) u124 124)⟩,⟨⟨(R (R Z490 u66 66) u73 73),(R Z7703 u52 52),(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,(R (R (R Z1815 u67 67) u97 97) u100 100),Z3854,(R (R (R Z5296 u22 22) u112 112) u124 124)⟩,⟨(R u7 Z710 7),(R (R Z2187 u110 110) u122 122),(R Z4703 u124 124),(R (R Z5460 u38 38) u53 53)⟩,⟨Z982,(R (R Z2611 u118 118) u122 122),(R (R Z4933 u22 22) u53 53),(R Z5757 u53 53)⟩⟩,⟨⟨⟨(R Z269 u38 38),(R Z7143 u52 52),(R Z269 u38 38),(R Z269 u38 38)⟩,(R Z1392 u92 92),Z3452,(R Z5193 u22 22)⟩,⟨⟨(R (R Z545 u67 67) u73 73),(R Z7815 u52 52),(R (R Z545 u67 67) u73 73),(R (R Z545 u67 67) u73 73)⟩,Z1951,Z4031,(R Z5333 u112 112)⟩,⟨(R Z779 u32 32),Z2238,(R (R Z4778 u22 22) u50 50),(R (R Z5490 u53 53) u112 112)⟩,⟨Z1053,Z2696,(R Z5014 u112 112),(R (R Z5805 u50 50) u124 124)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z7263 u52 52),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,(R (R Z1472 u30 30) u61 61),Z3585,(R (R Z5216 u22 22) u50 50)⟩,⟨Z587,(R u71 Z2018 71),(R Z4235 u22 22),Z5373⟩,⟨(R u81 (R u65 Z854 65) 81),(R (R Z2344 u110 110) u125 125),(R Z4807 u50 50),(R (R Z5582 u53 53) u124 124)⟩,⟨(R u7 Z1141 7),(R (R Z2876 u120 120) u127 127),(R Z5064 u22 22),(R (R (R Z5858 u50 50) u53 53) u124 124)⟩⟩,⟨⟨⟨(R u71 Z368 71),(R Z7520 u52 52),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u128 (R u96 Z1641 96) 128),Z3735,(R (R (R Z5266 u22 22) u38 38) u124 124)⟩,⟨Z652,(R u57 Z2086 57),(R Z4407 u53 53),(R (R Z5399 u53 53) u112 112)⟩,⟨(R Z916 u66 66),(R (R (R Z2475 u44 44) u46 46) u64 64),Z4868,(R (R (R Z5696 u50 50) u100 100) u124 124)⟩,⟨(R u96 Z1222 96),(R u57 Z3020 57),(R Z5090 u100 100),(R Z6814 u44 44)⟩⟩⟩,⟨⟨⟨⟨Z162,(R Z7007 u52 52),Z162,Z162⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),Z3337,(R (R Z5146 u38 38) u124 124)⟩,⟨⟨Z503,Z7713,Z503,Z503⟩,Z1825,Z3861,(R (R Z5305 u22 22) u124 124)⟩,⟨(R u7 Z725 7),(R Z2210 u44 44),Z4752,(R Z5467 u50 50)⟩,⟨Z1003,(R Z2638 u52 52),(R Z4948 u53 53),(R (R Z5770 u53 53) u112 112)⟩⟩,⟨⟨⟨Z293,(R (R Z7168 u44 44) u52 52),Z293,Z293⟩,(R u28 Z1402 28),Z3471,(R Z5200 u22 22)⟩,⟨⟨(R u28 Z552 28),(R Z7830 u52 52),(R u28 Z552 28),(R u28 Z552 28)⟩,(R Z1973 u118 118),Z4103,(R (R Z5352 u38 38) u100 100)⟩,⟨Z795,Z2272,(R Z4787 u100 100),(R Z5501 u124 124)⟩,⟨(R u81 Z1060 81),(R (R (R Z2718 u100 100) u120 120) u124 124),(R Z5027 u124 124),(R (R Z5817 u50 50) u112 112)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R (R Z7288 u44 44) u52 52),(R u7 Z337 7),(R u7 Z337 7)⟩,(R (R Z1496 u94 94) u125 125),Z3620,(R (R Z5249 u22 22) u100 100)⟩,⟨(R Z596 u92 92),(R u71 Z2023 71),(R Z4271 u38 38),Z5382⟩,⟨(R (R (R Z886 u17 17) u22 22) u50 50),Z2402,(R (R Z4838 u38 38) u100 100),(R (R Z5668 u53 53) u100 100)⟩,⟨(R u71 Z1161 71),(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R Z5069 u22 22) u53 53),Z6753⟩⟩,⟨⟨⟨Z440,Z7579,Z440,Z440⟩,Z1712,Z3758,(R Z5277 u22 22)⟩,⟨(R Z674 u46 46),(R u121 Z2115 121),(R (R Z4539 u38 38) u53 53),(R Z5408 u53 53)⟩,⟨(R Z938 u17 17),Z2507,(R Z4874 u124 124),(R (R Z5715 u38 38) u124 124)⟩,⟨(R u57 Z1239 57),(R u63 (R u57 Z3030 57) 63),Z5094,Z6834⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),(R Z6861 u52 52),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u121 (R u81 Z1270 81) 121),(R u121 Z3058 121),(R Z5109 u50 50)⟩,⟨⟨Z461,(R Z7603 u52 52),Z461,Z461⟩,(R (R (R Z1762 u66 66) u97 97) u100 100),Z3764,(R (R Z5283 u22 22) u124 124)⟩,⟨Z683,(R (R Z2161 u46 46) u58 58),Z4603,(R (R Z5443 u38 38) u100 100)⟩,⟨(R u81 Z958 81),(R u121 (R u81 Z2548 81) 121),(R (R Z4885 u53 53) u112 112),(R (R (R Z5736 u38 38) u112 112) u124 124)⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),(R Z7049 u44 44),(R (R (R Z190 u66 66) u67 67) u100 100),(R (R (R Z190 u66 66) u67 67) u100 100)⟩,Z1367,Z3382,(R Z5170 u124 124)⟩,⟨⟨Z526,(R Z7729 u44 44),Z526,Z526⟩,Z1900,Z3875,Z5318⟩,⟨(R u71 Z745 71),Z2221,(R Z4761 u112 112),(R Z5477 u53 53)⟩,⟨Z1015,Z2648,(R Z4964 u124 124),(R (R Z5784 u53 53) u124 124)⟩⟩,⟨⟨⟨(R u7 Z317 7),Z7216,(R u7 Z317 7),(R u7 Z317 7)⟩,(R u28 Z1410 28),Z3503,(R (R Z5206 u22 22) u124 124)⟩,⟨⟨(R u28 Z563 28),(R (R Z7844 u44 44) u52 52),(R u28 Z563 28),(R u28 Z563 28)⟩,(R u7 Z1986 7),(R Z4191 u22 22),(R (R Z5357 u50 50) u100 100)⟩,⟨(R u81 (R u65 Z840 65) 81),Z2310,(R Z4793 u50 50),(R (R Z5538 u38 38) u53 53)⟩,⟨Z1114,Z2825,(R (R Z5038 u53 53) u112 112),(R (R Z5838 u50 50) u112 112)⟩⟩,⟨⟨⟨(R u71 Z361 71),(R Z7442 u52 52),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u96 Z1580 96),Z3710,(R (R (R Z5256 u22 22) u100 100) u124 124)⟩,⟨Z628,Z2048,(R Z4347 u50 50),(R Z5390 u112 112)⟩,⟨(R u81 Z895 81),Z2440,(R (R Z4845 u53 53) u100 100),(R (R Z5680 u100 100) u112 112)⟩,⟨(R u71 Z1172 71),(R u121 Z2957 121),Z5078,(R Z6791 u52 52)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z6878 u44 44),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1288,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z5129 u100 100)⟩,⟨⟨Z485,(R (R Z7628 u44 44) u52 52),Z485,Z485⟩,Z1808,Z3830,(R (R (R Z5292 u22 22) u50 50) u112 112)⟩,⟨(R (R Z703 u94 94) u110 110),Z2177,(R (R Z4667 u112 112) u124 124),(R (R Z5450 u53 53) u100 100)⟩,⟨(R u28 Z975 28),Z2602,(R Z4914 u112 112),(R (R (R Z5748 u38 38) u53 53) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z7124 u44 44),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R Z1389 u92 92),Z3422,(R (R Z5179 u50 50) u53 53)⟩,⟨⟨(R (R Z541 u67 67) u73 73),(R Z7801 u52 52),(R (R Z541 u67 67) u73 73),(R (R Z541 u67 67) u73 73)⟩,(R (R Z1920 u69 69) u97 97),Z3883,Z5322⟩,⟨(R u71 Z751 71),Z2230,(R Z4769 u22 22),Z5483⟩,⟨(R Z1022 u92 92),Z2663,(R (R Z5005 u38 38) u112 112),(R Z5797 u112 112)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z7246 u52 52),(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R Z1469 u30 30) u61 61),Z3570,(R Z5213 u22 22)⟩,⟨⟨Z581,(R (R Z7849 u44 44) u52 52),Z581,Z581⟩,(R u71 Z2012 71),(R Z4223 u22 22),(R (R Z5367 u38 38) u50 50)⟩,⟨(R u81 (R u65 Z849 65) 81),(R (R Z2320 u46 46) u61 61),(R Z4802 u38 38),(R (R Z5570 u112 112) u124 124)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z2872 u120 120) u127 127),(R Z5057 u22 22),(R (R Z5845 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u71 Z365 71),(R (R Z7484 u44 44) u52 52),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u96 Z1585 96),Z3719,(R (R (R Z5262 u22 22) u38 38) u50 50)⟩,⟨(R (R Z646 u69 69) u73 73),(R (R (R Z2081 u100 100) u112 112) u120 120),(R Z4379 u38 38),(R Z5395 u124 124)⟩,⟨Z903,(R (R Z2451 u112 112) u127 127),(R Z4862 u50 50),(R (R (R Z5691 u100 100) u112 112) u124 124)⟩,⟨(R u96 Z1210 96),(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z5082 u50 50),(R Z6804 u52 52)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z6883 u52 52),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z5141 u38 38) u112 112)⟩,⟨⟨(R (R Z491 u66 66) u73 73),Z7705,(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,(R (R Z1816 u67 67) u100 100),Z3858,(R (R (R Z5299 u22 22) u50 50) u53 53)⟩,⟨(R u7 Z713 7),(R (R Z2188 u110 110) u122 122),(R (R Z4715 u53 53) u124 124),(R (R Z5462 u38 38) u124 124)⟩,⟨(R u28 Z984 28),(R (R Z2612 u118 118) u122 122),(R (R Z4935 u22 22) u124 124),(R Z5761 u112 112)⟩⟩,⟨⟨⟨Z287,(R Z7163 u44 44),Z287,Z287⟩,(R u28 Z1396 28),Z3458,(R (R Z5196 u22 22) u100 100)⟩,⟨⟨Z546,(R Z7823 u44 44),Z546,Z546⟩,Z1957,(R Z4055 u22 22),(R Z5334 u50 50)⟩,⟨(R Z783 u32 32),Z2239,(R (R Z4780 u22 22) u53 53),(R (R Z5492 u112 112) u124 124)⟩,⟨(R u81 Z1054 81),(R (R (R Z2713 u100 100) u120 120) u124 124),(R Z5015 u50 50),(R Z5807 u53 53)⟩⟩,⟨⟨⟨Z334,(R Z7283 u44 44),Z334,Z334⟩,(R Z1473 u61 61),Z3589,(R (R Z5218 u22 22) u53 53)⟩,⟨Z590,(R u71 Z2019 71),(R (R Z4247 u22 22) u124 124),(R Z5376 u50 50)⟩,⟨(R u81 (R u65 Z856 65) 81),(R (R Z2345 u110 110) u125 125),(R Z4809 u53 53),(R (R (R Z5657 u38 38) u50 50) u100 100)⟩,⟨(R u7 Z1146 7),(R u56 (R u54 Z2881 54) 56),(R Z5065 u22 22),(R (R Z5864 u53 53) u124 124)⟩⟩,⟨⟨⟨(R u71 Z369 71),(R Z7537 u52 52),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u128 (R u96 Z1642 96) 128),Z3737,(R (R Z5270 u22 22) u112 112)⟩,⟨Z653,(R u57 Z2089 57),(R Z4415 u124 124),(R (R Z5401 u112 112) u124 124)⟩,⟨Z917,(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z4869 u112 112),(R (R Z5698 u53 53) u100 100)⟩,⟨(R u96 Z1225 96),(R u57 Z3021 57),(R Z5091 u38 38),(R Z6816 u52 52)⟩⟩⟩,⟨⟨⟨⟨Z163,(R Z7029 u52 52),Z163,Z163⟩,Z1341,Z3351,(R Z5151 u50 50)⟩,⟨⟨Z514,(R Z7714 u44 44),Z514,Z514⟩,Z1831,Z3862,(R (R (R Z5308 u22 22) u53 53) u124 124)⟩,⟨(R u71 Z736 71),(R Z2212 u44 44),Z4753,Z5468⟩,⟨Z1006,Z2644,(R Z4950 u124 124),(R (R Z5775 u50 50) u53 53)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R Z7169 u44 44),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,(R u28 Z1403 28),Z3472,(R (R Z5201 u22 22) u112 112)⟩,⟨⟨(R u28 Z554 28),Z7831,(R u28 Z554 28),(R u28 Z554 28)⟩,(R (R Z1974 u110 110) u118 118),(R Z4107 u53 53),(R Z5353 u100 100)⟩,⟨(R u96 Z796 96),(R (R (R Z2289 u100 100) u112 112) u124 124),(R Z4788 u38 38),(R (R Z5504 u53 53) u124 124)⟩,⟨(R u81 Z1067 81),(R (R Z2766 u118 118) u125 125),(R Z5029 u112 112),(R (R Z5821 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z7351 u52 52),(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R Z1497 u94 94) u125 125),Z3642,(R (R (R Z5251 u22 22) u100 100) u112 112)⟩,⟨(R Z597 u92 92),Z2024,(R Z4291 u50 50),(R Z5383 u112 112)⟩,⟨(R (R Z888 u17 17) u50 50),(R u63 Z2404 63),(R Z4839 u100 100),(R (R Z5670 u100 100) u124 124)⟩,⟨(R u71 Z1163 71),(R u57 Z2947 57),(R (R Z5071 u22 22) u124 124),Z6757⟩⟩,⟨⟨⟨Z452,(R Z7584 u44 44),Z452,Z452⟩,Z1727,Z3759,(R (R Z5278 u22 22) u112 112)⟩,⟨(R (R Z677 u30 30) u46 46),(R u121 Z2121 121),(R (R Z4547 u38 38) u124 124),(R Z5410 u124 124)⟩,⟨Z942,(R u121 Z2535 121),(R Z4876 u112 112),(R (R Z5719 u38 38) u50 50)⟩,⟨(R u57 Z1242 57),(R u63 (R u57 Z3031 57) 63),(R Z5095 u112 112),(R Z6835 u44 44)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15677 ok15677)
