import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s32217 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 10201653348) (lf 90117) (lf 90117)) (node (lf 999903581552459926) (lf 102264782913594) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1777801) (lf 954863182601158710) (lf 1777801) (lf 1777801)) (node (lf 2056371) (lf 1071938084570038284) (lf 2056371) (lf 2056371))) (node (node (lf 1253513) (lf 837768495797583924) (lf 1253513) (lf 1253513)) (node (lf 129205167022243) (lf 810733702350274588) (lf 129205167022243) (lf 129205167022243)) (node (lf 14027448525) (lf 1008918474770874444) (lf 14027448525) (lf 14027448525)) (node (lf 3195149) (lf 7453223278585886048278) (lf 3195149) (lf 3195149))) (node (node (lf 9731940489) (lf 112157031759883) (lf 9731940489) (lf 9731940489)) (node (lf 12282388643) (lf 819749696221659180) (lf 12282388643) (lf 12282388643)) (node (lf 123709622509781) (lf 123152819339360) (lf 123709622509781) (lf 123709622509781)) (node (lf 3391803) (lf 7969786163542802956324) (lf 3391803) (lf 3391803))) (node (node (lf 7895918115861830975622) (lf 128649974824971) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4228341791) (lf 7527109350565335220276) (lf 4228341791) (lf 4228341791)) (node (lf 7181492323) (lf 1103503968455868496) (lf 7181492323) (lf 7181492323)) (lf 3441003))) (node (node (node (lf 1204359) (lf 819740903416971292) (lf 1204359) (lf 1204359)) (node (lf 12013887651) (lf 1008923974476496982) (lf 12013887651) (lf 12013887651)) (node (lf 1053955576127045770) (lf 100063075057718) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8121147447) (lf 855760899175350284) (lf 8121147447) (lf 8121147447))) (node (node (lf 112710479126669) (lf 98962757812231) (lf 112710479126669) (lf 112710479126669)) (node (lf 11068316686594672508964) (lf 8633913981795782049820) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 14430134467) (lf 116556286345300) (lf 14430134467) (lf 14430134467)) (node (lf 3162395) (lf 1071971070590451734) (lf 3162395) (lf 3162395))) (node (node (lf 10403111059) (lf 116557293076564) (lf 10403111059) (lf 10403111059)) (node (lf 1098977826827436180) (lf 7822338316140471222316) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1558295504352788506) (lf 1103503963624030216) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3293511) (lf 7674755353052736733222) (lf 3293511) (lf 3293511))) (node (node (lf 50031738724379) (lf 918820096091717660) (lf 50031738724379) (lf 50031738724379)) (node (lf 4765294659) (lf 918833288083767348) (lf 4765294659) (lf 4765294659)) (node (lf 1925227) (lf 7453160220494521352200) (lf 1925227) (lf 1925227)) (lf 3375481))) (node (node (node (lf 2483134469) (lf 85770967646236) (lf 2483134469) (lf 2483134469)) (node (lf 10846928735012479320070) (lf 10201383012) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 121510062301325) (lf 918836585410691130) (lf 121510062301325) (lf 121510062301325)) (node (lf 2056413) (lf 7674728317161321299980) (lf 2056413) (lf 2056413))) (node (node (lf 385035) (lf 918834388870463542) (lf 385035) (lf 385035)) (node (lf 4228259887) (lf 963856089010061340) (lf 4228259887) (lf 4228259887)) (node (lf 9003002017000365523092) (lf 117654590013526) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3227941) (lf 1071961175254089754) (lf 3227941) (lf 3227941))) (node (node (lf 117108257235091) (lf 117654589980683) (lf 117108257235091) (lf 117108257235091)) (node (lf 1107986125593821334) (lf 963864884968865836) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6376087631) (lf 1130514567479771162) (lf 6376087631) (lf 6376087631)) (node (lf 3424597) (lf 1071975469979205674) (lf 3424597) (lf 3424597))) (node (node (lf 15944730714125) (lf 94568201371692) (lf 15944730714125) (lf 15944730714125)) (node (lf 55531042021381) (lf 1008905279020679220) (lf 55531042021381) (lf 55531042021381)) (node (lf 15906726093) (lf 7010501413119470108680) (lf 15906726093) (lf 15906726093)) (lf 3383707))) (node (node (node (lf 581639) (lf 1008900883591462956) (lf 581639) (lf 581639)) (node (lf 1400875) (lf 8264916049926136627228) (lf 1400875) (lf 1400875)) (node (lf 14027448523) (lf 1053944574500454458) (lf 14027448523) (lf 14027448523)) (node (lf 3219847) (lf 7674755343157132083220) (lf 3219847) (lf 3219847))) (node (node (lf 1695879) (lf 100064618807350) (lf 1695879) (lf 1695879)) (node (lf 1369121227842879504) (lf 1053928082765594652) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 122609976631447) (lf 123152013983834) (lf 122609976631447) (lf 122609976631447)) (node (lf 3522861) (lf 909823886718533664) (lf 3522861) (lf 3522861))) (node (node (lf 7822230220957885309074) (lf 123152148201483) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 105015911276699) (lf 1053936877919043628) (lf 105015911276699) (lf 105015911276699)) (node (lf 1585320401457315872) (lf 138004682539044) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3440993) (lf 1071971073274806334) (lf 3440993) (lf 3440993))) (node (node (lf 2214846491) (lf 837769596450062390) (lf 2214846491) (lf 2214846491)) (node (lf 963883583311200390) (lf 98964100399156) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 974899) (lf 8191327221019652587528) (lf 974899) (lf 974899)) (lf 102264783036474)))) (node (node (node (node (lf 155659) (lf 10201382923) (lf 155659) (lf 155659)) (node (lf 1297089471455674396) (lf 112160387416140) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 58829979623499) (lf 8634031089679745056822) (lf 58829979623499) (lf 58829979623499)) (node (lf 9224480056518695862450) (lf 7010438364923710062604) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 352267) (lf 918833289358835764) (lf 352267) (lf 352267)) (node (lf 8633913991695816810634) (lf 7822239228152575868956) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14027432081) (lf 1053954470507790412) (lf 14027432081) (lf 14027432081)) (node (lf 3211535) (lf 7453250300183650320406) (lf 3211535) (lf 3211535))) (node (node (lf 14026940553) (lf 112158239719435) (lf 14026940553) (lf 14026940553)) (node (lf 1482805) (lf 8633895976193365557292) (lf 1482805) (lf 1482805)) (node (lf 123709622509721) (lf 123153356292192) (lf 123709622509721) (lf 123709622509721)) (node (lf 3522875) (lf 7674755351953225105444) (lf 3522875) (lf 3522875))) (node (node (lf 84122774184073) (lf 9060679782) (lf 84122774184073) (lf 84122774184073)) (node (lf 12819325103) (lf 8264979113515059462196) (lf 12819325103) (lf 12819325103)) (node (lf 128658095751330) (lf 130856782831710) (lf 128658095751330) (lf 128658095751330)) (lf 3285391))) (node (node (node (lf 1335435) (lf 954848891969896476) (lf 1335435) (lf 1335435)) (node (lf 55528894275619) (lf 117657945636950) (lf 55528894275619) (lf 55528894275619)) (node (lf 42336231399437) (lf 8634085132875273601078) (lf 42336231399437) (lf 42336231399437)) (node (lf 7986798679) (lf 7453223273088327909388) (lf 7986798679) (lf 7986798679))) (node (node (lf 112711552835717) (lf 98962892029963) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390292621) (lf 918820092602056732) (lf 97318390292621) (lf 97318390292621)) (node (lf 46734814781461) (lf 1008922872280514644) (lf 46734814781461) (lf 46734814781461)) (node (lf 3326235) (lf 909811792090497050) (lf 3326235) (lf 3326235))) (node (node (lf 14161240211) (lf 116555749425163) (lf 14161240211) (lf 14161240211)) (node (lf 4228309031) (lf 8633995055385167888428) (lf 4228309031) (lf 4228309031)) (node (lf 15101304989) (lf 1103463281961631756) (lf 15101304989) (lf 15101304989)) (node (lf 3260747) (lf 1071978768245702694) (lf 3260747) (lf 3260747))) (node (node (lf 85232590957989897477251082) (lf 1053928084913078300) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 13624713411) (lf 954862083760619572) (lf 13624713411) (lf 13624713411)) (node (lf 199018785882154) (lf 6051225685288554807304) (lf 199018785882154) (lf 199018785882154)) (lf 3473785))) (node (node (node (lf 9463472261) (lf 819749699241558060) (lf 9463472261) (lf 9463472261)) (node (lf 819750800901554310) (lf 128653061865574) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8117504253868195217548) (lf 954865383100809274) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2007277) (lf 1071978766500872204) (lf 2007277) (lf 2007277))) (node (node (lf 647215) (lf 963870385144250422) (lf 647215) (lf 647215)) (node (lf 11142112670088899674150) (lf 85769423896604) (lf 11142112670088899674150) (lf 11142112670088899674150)) (node (lf 52232775721031) (lf 1008923971121053782) (lf 52232775721031) (lf 52232775721031)) (node (lf 3227943) (lf 7674755346455666966554) (lf 3227943) (lf 3227943))) (node (node (lf 86321931657349) (lf 123154631229530) (lf 86321931657349) (lf 86321931657349)) (node (lf 171531867439156) (lf 963864886311043116) (lf 171531867439156) (lf 171531867439156)) (node (lf 123160269340878) (lf 134703328296992) (lf 123160269340878) (lf 123160269340878)) (node (lf 3424599) (lf 7453376415266868084784) (lf 3424599) (lf 3424599))) (node (node (lf 10478020867438799962132) (lf 819754098428919860) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 117111747289283) (lf 98963563429940) (lf 117111747289283) (lf 117111747289283)) (node (lf 16040935630) (lf 7674593206973476683784) (lf 16040935630) (lf 16040935630)) (lf 3506559))) (node (node (node (lf 1630343) (lf 94564711235595) (lf 1630343) (lf 1630343)) (node (lf 58827831877675) (lf 774704905331245084) (lf 58827831877675) (lf 58827831877675)) (node (lf 13893198023) (lf 954875277900152908) (lf 13893198023) (lf 13893198023)) (node (lf 3285391) (lf 693636808134836246) (lf 3285391) (lf 3285391))) (node (node (lf 7600842271574581133446) (lf 102263910252602) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1450157) (lf 7527082324569524437036) (lf 1450157) (lf 1450157)) (node (lf 9076798002144061571270) (lf 6845923418) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3244337) (lf 130854634897440) (lf 3244337) (lf 3244337))) (node (node (lf 1237015) (lf 123154362990688) (lf 1237015) (lf 1237015)) (node (lf 1126004372998078618) (lf 1053936878321745964) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 141302345490641) (lf 1103492970789290026) (lf 141302345490641) (lf 141302345490641)) (node (lf 3375461) (lf 1071971074080112714) (lf 3375461) (lf 3375461))) (node (node (lf 2080595991) (lf 100065759412278) (lf 2080595991) (lf 2080595991)) (node (lf 13356277897) (lf 7822257256844736544822) (lf 13356277897) (lf 13356277897)) (node (lf 13651122103079349665842) (lf 666609712812425228) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 116558434197588)))) (node (node (node (node (lf 548883) (lf 10201653360) (lf 548883) (lf 548883)) (node (lf 2617548835) (lf 116558433828948) (lf 2617548835) (lf 2617548835)) (node (lf 99740291233317385788735498) (lf 8265105215404137693238) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 958549) (lf 7674521151578461880332) (lf 958549) (lf 958549))) (node (node (lf 1400971) (lf 963869285632622644) (lf 1400971) (lf 1400971)) (node (lf 26941055131685) (lf 819740900933943324) (lf 26941055131685) (lf 26941055131685)) (node (lf 1728595) (lf 8265105231896812109908) (lf 1728595) (lf 1728595)) (node (lf 3326223) (lf 7674701301061115166742) (lf 3326223) (lf 3326223))) (node (node (lf 1543675923) (lf 116557561413716) (lf 1543675923) (lf 1543675923)) (node (lf 4094074917) (lf 7896044227642150830124) (lf 4094074917) (lf 4094074917)) (node (lf 14564368537) (lf 128650914381926) (lf 14564368537) (lf 14564368537)) (node (lf 3350935) (lf 7453250308979743342630) (lf 3350935) (lf 3350935))) (node (node (lf 84122707067016) (lf 128650914381835) (lf 84122707067016) (lf 84122707067016)) (node (lf 860289795624386718) (lf 837768494790950964) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 13134604253569890156580) (lf 7453115184498247565320) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3457393))) (node (node (node (lf 1597603) (lf 1008892084880637959) (lf 1597603) (lf 1597603)) (node (lf 10773348927598900822020) (lf 128653061865562) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1495237412451287052) (lf 1053942375477182518) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16577642678) (lf 8191102043237306908684) (lf 16577642678) (lf 16577642678))) (node (node (lf 7527046280383705464964) (lf 1053941275965161483) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 792728653582860428) (lf 918820093944234012) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12544308434414017740820) (lf 116556286427220) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3522845) (lf 7453232287984164061210) (lf 3522845) (lf 3522845))) (node (node (lf 46731190509587) (lf 116557561659476) (lf 46731190509587) (lf 46731190509587)) (node (lf 105015642841239) (lf 8265096202707324796972) (lf 105015642841239) (lf 105015642841239)) (node (lf 1826911) (lf 138004682342412) (lf 1826911) (lf 1826911)) (node (lf 3440973) (lf 1071961176327831594) (lf 3440973) (lf 3440973))) (node (node (lf 711654513434574986) (lf 819749700382408748) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 14161600707) (lf 954862085102796852) (lf 14161600707) (lf 14161600707)) (node (lf 131407411962027) (lf 7674539163777948139528) (lf 131407411962027) (lf 131407411962027)) (lf 3375485))) (node (node (node (lf 11074117765) (lf 954857684640038923) (lf 11074117765) (lf 11074117765)) (node (lf 11879637129) (lf 10201530480) (lf 11879637129) (lf 11879637129)) (node (lf 8707854109071898083468) (lf 963872582892437562) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 25636552798) (lf 855765297221861396) (lf 25636552798) (lf 25636552798))) (node (node (lf 1302673) (lf 100064618643510) (lf 1302673) (lf 1302673)) (node (lf 16040468655) (lf 1008892085954936860) (lf 16040468655) (lf 16040468655)) (node (lf 47834326425623) (lf 117654590095446) (lf 47834326425623) (lf 47834326425623)) (node (lf 3195179) (lf 8191327230915257237530) (lf 3195179) (lf 3195179))) (node (node (lf 117108257235077) (lf 7516930059) (lf 117108257235077) (lf 117108257235077)) (node (lf 33539064422427) (lf 94565516918828) (lf 33539064422427) (lf 33539064422427)) (node (lf 1008928926440472734) (lf 134705073340448) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3391835) (lf 1071967773800349744) (lf 3391835) (lf 3391835))) (node (node (lf 86322065875085) (lf 963869286505037876) (lf 86322065875085) (lf 86322065875085)) (node (lf 117111747289221) (lf 8634085131775761973300) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040706222) (lf 7674701293364533772296) (lf 16040706222) (lf 16040706222)) (lf 94568201642028))) (node (node (node (lf 1188959098322862084) (lf 1053936877918584843) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 90068884478223274941366282) (lf 7527082315773431414812) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040714439) (lf 8265105227498765598796) (lf 16040714439) (lf 16040714439)) (node (lf 3383707) (lf 7969687076654419230742) (lf 3383707) (lf 3383707))) (node (node (lf 3288473613) (lf 102263641915450) (lf 3288473613) (lf 3288473613)) (node (lf 3691421747) (lf 8264952087519248678956) (lf 3691421747) (lf 3691421747)) (node (lf 9076798002144061472918) (lf 8053899354) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3424565) (lf 972888576092618784) (lf 3424565) (lf 3424565))) (node (node (lf 100615582834835) (lf 9328967780) (lf 100615582834835) (lf 100615582834835)) (node (lf 4094124077) (lf 7527091336166825705524) (lf 4094124077) (lf 4094124077)) (node (lf 1153045214564942032) (lf 1103503967650562116) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3506533) (lf 8191327260602071187536) (lf 3506533) (lf 3506533))) (node (node (lf 6375596055) (lf 1053942378564239414) (lf 6375596055) (lf 6375596055)) (node (lf 1777863) (lf 837769594302578742) (lf 1777863) (lf 1777863)) (node (lf 2007251) (lf 6493920523659648335884) (lf 2007251) (lf 2007251)) (lf 117657945858134)))) (node (node (node (node (lf 1204357) (lf 10201686136) (lf 1204357) (lf 1204357)) (node (lf 11476967587) (lf 1053958871238656084) (lf 11476967587) (lf 11476967587)) (node (lf 129206509461699) (lf 963870383332311094) (lf 129206509461699) (lf 129206509461699)) (node (lf 2023543) (lf 6272586616372495335436) (lf 2023543) (lf 2023543))) (node (node (lf 80999653353768227677749252) (lf 1008905279020367879) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 24741897609229) (lf 7822257242551085383708) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107586627) (lf 963886876006727764) (lf 6107586627) (lf 6107586627)) (node (lf 3211543) (lf 7674728322658879438870) (lf 3211543) (lf 3211543))) (node (node (lf 10134659219) (lf 116557293060180) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025196665124454420) (lf 837764095536480300) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 50033349713947) (lf 1103472077786349576) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162439) (lf 1071961176059396134) (lf 3162439) (lf 3162439))) (node (node (lf 118757524684936) (lf 774704908015599644) (lf 118757524684936) (lf 118757524684936)) (node (lf 2097342) (lf 918833286741590068) (lf 2097342) (lf 2097342)) (node (lf 1612353544697692230) (lf 6051207670890045292552) (lf 1612353544697692230) (lf 1612353544697692230)) (lf 3391859))) (node (node (node (lf 1409359877) (lf 85770967482396) (lf 1409359877) (lf 1409359877)) (node (lf 11611185285) (lf 123155503693920) (lf 11611185285) (lf 11611185285)) (node (lf 112713566560397) (lf 100063612026934) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056379) (lf 7674638245168773726220) (lf 2056379) (lf 2056379))) (node (node (lf 139271) (lf 98965107179572) (lf 139271) (lf 139271)) (node (lf 1062946280693858444) (lf 954848890426392604) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 121510330671253) (lf 1053958868554301524) (lf 121510330671253) (lf 121510330671253)) (node (lf 3277089) (lf 7453277323980437848090) (lf 3277089) (lf 3277089))) (node (node (lf 10182836931262867980292) (lf 117654455762951) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 135801968320663) (lf 954857686519414828) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510338135) (lf 138004682424342) (lf 6510338135) (lf 6510338135)) (node (lf 3244369) (lf 7969903260431649685546) (lf 3244369) (lf 3244369))) (node (node (lf 1286173) (lf 963864888458526764) (lf 1286173) (lf 1286173)) (node (lf 8338874188302428700867) (lf 963869283149594676) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9224444023324234498218) (lf 855758700152094728) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3473789))) (node (node (node (lf 7231862348606289805445) (lf 94564040146951) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1450149) (lf 7527046286976412385308) (lf 1450149) (lf 1450149)) (node (lf 6376005711) (lf 1008908577958264890) (lf 6376005711) (lf 6376005711)) (node (lf 2105569) (lf 7453250299084138692628) (lf 2105569) (lf 2105569))) (node (node (lf 1433739) (lf 100062403674123) (lf 1433739) (lf 1433739)) (node (lf 12819226791) (lf 1053928081826037788) (lf 12819226791) (lf 12819226791)) (node (lf 119311441748119) (lf 1053959967663243350) (lf 119311441748119) (lf 119311441748119)) (node (lf 3375405) (lf 909818389160312864) (lf 3375405) (lf 3375405))) (node (node (lf 117110136348821) (lf 123154362826848) (lf 117110136348821) (lf 117110136348821)) (node (lf 11584834534455804051482) (lf 8634085127377715462188) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 53332690018337) (lf 1103489671851704356) (lf 53332690018337) (lf 53332690018337)) (node (lf 3539291) (lf 7674737351848366751806) (lf 3539291) (lf 3539291))) (node (node (lf 120956816408716) (lf 98966247882804) (lf 120956816408716) (lf 120956816408716)) (node (lf 12027736546106338197510) (lf 1053941275965554740) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 202317723467824) (lf 7674755336560062316552) (lf 202317723467824) (lf 202317723467824)) (lf 98966247473163))) (node (node (node (lf 1122437) (lf 94566053412875) (lf 1122437) (lf 1122437)) (node (lf 102815948431523) (lf 8264952078723155656732) (lf 102815948431523) (lf 102815948431523)) (node (lf 53331750412365) (lf 112158239834188) (lf 53331750412365) (lf 53331750412365)) (node (lf 3260681) (lf 891795194289324054) (lf 3260681) (lf 3260681))) (node (node (lf 5435957257) (lf 102262634921995) (lf 5435957257) (lf 5435957257)) (node (lf 12550840499) (lf 810742498443296812) (lf 12550840499) (lf 12550840499)) (node (lf 66526426882133) (lf 1053965465221365856) (lf 66526426882133) (lf 66526426882133)) (node (lf 3211577) (lf 7453232293481722200100) (lf 3211577) (lf 3211577))) (node (node (lf 118209782161559) (lf 8053882887) (lf 118209782161559) (lf 118209782161559)) (node (lf 4094009373) (lf 8264961099116549947444) (lf 4094009373) (lf 4094009373)) (node (lf 6913040483) (lf 138004682817606) (lf 6913040483) (lf 6913040483)) (lf 3424615)) (node (node (lf 14966579355) (lf 963872585039921210) (lf 14966579355) (lf 14966579355)) (node (lf 14564237449) (lf 918834386387435574) (lf 14564237449) (lf 14564237449)) (node (lf 2023635) (lf 7453151215494289850380) (lf 2023635) (lf 2023635)) (lf 123155503964256))))) (node (node (node (node (node (lf 155653) (lf 10201366539) (lf 155653) (lf 155653)) (node (lf 53328528793629) (lf 954875281389813836) (lf 53328528793629) (lf 53328528793629)) (node (lf 972891882010476680) (lf 8265096208204882935862) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 1859795) (lf 5682272791614206427148) (lf 1859795) (lf 1859795))) (node (node (lf 1138699) (lf 837768496066019380) (lf 1138699) (lf 1138699)) (node (lf 6862972516324592599178) (lf 810733702887145500) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 123709085573325) (lf 112158239916108) (lf 123709085573325) (lf 123709085573325)) (node (lf 3244301) (lf 7969741119849947774998) (lf 3244301) (lf 3244301))) (node (node (lf 11879456909) (lf 112159515000908) (lf 11879456909) (lf 11879456909)) (node (lf 12282388627) (lf 8264961094718503436332) (lf 12282388627) (lf 12282388627)) (node (lf 14564384981) (lf 123153356210272) (lf 14564384981) (lf 14564384981)) (node (lf 3440955) (lf 7453340379872779288612) (lf 3440955) (lf 3440955))) (node (node (lf 7896026202252887867526) (lf 128652189450342) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4228309039) (lf 7822257255745224917044) (lf 4228309039) (lf 4228309039)) (node (lf 6913024067) (lf 134706148016208) (lf 6913024067) (lf 6913024067)) (lf 3457387))) (node (node (node (lf 1335431) (lf 837755301926486044) (lf 1335431) (lf 1335431)) (node (lf 15235113123) (lf 117657945538646) (lf 15235113123) (lf 15235113123)) (node (lf 1679437) (lf 100063611928630) (lf 1679437) (lf 1679437)) (node (lf 974951) (lf 909804095509102604) (lf 974951) (lf 974951))) (node (node (lf 112711552868493) (lf 98962757812235) (lf 112711552868493) (lf 112711552868493)) (node (lf 11068316684945203691532) (lf 837755300114546716) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 14430134419) (lf 1008922871475208276) (lf 14430134419) (lf 14430134419)) (node (lf 3195163) (lf 8191327228716233981974) (lf 3195163) (lf 3195163))) (node (node (lf 12013723795) (lf 116555078336523) (lf 12013723795) (lf 12013723795)) (node (lf 134152566636692) (lf 7896125292435443646508) (lf 134152566636692) (lf 134152566636692)) (node (lf 12765570287405265141786) (lf 134706147426312) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3342663) (lf 1071971071664193574) (lf 3342663) (lf 3342663))) (node (node (lf 50031738740763) (lf 954848893110747164) (lf 50031738740763) (lf 50031738740763)) (node (lf 5033730115) (lf 7896161325630509187124) (lf 5033730115) (lf 5033730115)) (node (lf 58830516477995) (lf 7674521149379438624776) (lf 58830516477995) (lf 58830516477995)) (lf 3408249))) (node (node (node (lf 2483200005) (lf 85769960259595) (lf 2483200005) (lf 2483200005)) (node (lf 10847144907794593103878) (lf 128653061865572) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 130306155323533) (lf 918836586618650682) (lf 130306155323533) (lf 130306155323533)) (node (lf 2105589) (lf 7969885229540465754124) (lf 2105589) (lf 2105589))) (node (node (lf 385031) (lf 954863185621057590) (lf 385031) (lf 385031)) (node (lf 3154468903) (lf 963856089681149980) (lf 3154468903) (lf 3154468903)) (node (lf 9003002018649834291348) (lf 1053959967663145046) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3260709) (lf 7453367395972985421850) (lf 3260709) (lf 3260709))) (node (node (lf 99516339626131) (lf 117656804851798) (lf 99516339626131) (lf 99516339626131)) (node (lf 1107989974220062870) (lf 963864885103083564) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6376087583) (lf 1103503964831989786) (lf 6376087583) (lf 6376087583)) (node (lf 3473749) (lf 1071978768514138154) (lf 3473749) (lf 3473749))) (node (node (lf 18143888187405) (lf 1053936881006100524) (lf 18143888187405) (lf 18143888187405)) (node (lf 11953868503918561476612) (lf 98962758123572) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15906726061) (lf 7453223270889304653832) (lf 15906726061) (lf 15906726061)) (lf 3408255))) (node (node (node (lf 1122439) (lf 1008900880973791243) (lf 1122439) (lf 1122439)) (node (lf 32438747504683) (lf 774704904525938716) (lf 32438747504683) (lf 32438747504683)) (node (lf 14027448519) (lf 102262635282490) (lf 14027448519) (lf 14027448519)) (node (lf 3227907) (lf 8191264177221939052564) (lf 3227907) (lf 3227907))) (node (node (lf 1433759) (lf 100063611633675) (lf 1433759) (lf 1433759)) (node (lf 1369155862660497424) (lf 85769960947740) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 122609976533143) (lf 123152148201562) (lf 122609976533143) (lf 122609976533143)) (node (lf 3408175) (lf 909831583300042784) (lf 3408175) (lf 3408175))) (node (node (lf 7822230218758660702340) (lf 123154631278688) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 105015911211163) (lf 94566053871660) (lf 105015911211163) (lf 105015911211163)) (node (lf 1585320401457250336) (lf 1103492970520854566) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3490145) (lf 1071978769856315454) (lf 3490145) (lf 3490145))) (node (node (lf 2214846487) (lf 918834389742878774) (lf 2214846487) (lf 2214846487)) (node (lf 14027382981) (lf 1053941276368257076) (lf 14027382981) (lf 14027382981)) (node (lf 811091) (lf 1071978766232436744) (lf 811091) (lf 811091)) (lf 102264783069242)))) (node (node (node (node (lf 286731) (lf 128653062103146) (lf 286731) (lf 286731)) (node (lf 10625756950164884652048) (lf 112160387498060) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 58829979607107) (lf 954863184077553718) (lf 58829979607107) (lf 58829979607107)) (node (lf 2007157) (lf 7231799293808627335180) (lf 2007157) (lf 2007157))) (node (node (lf 614411) (lf 954862082686615563) (lf 614411) (lf 614411)) (node (lf 8633913990596238000266) (lf 7896026204447548293148) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 123709085556881) (lf 1053954471044661324) (lf 123709085556881) (lf 123709085556881)) (node (lf 3244303) (lf 7674611229068567592982) (lf 3244303) (lf 3244303))) (node (node (lf 14027202705) (lf 112159515148364) (lf 14027202705) (lf 14027202705)) (node (lf 4094074931) (lf 819749697698054188) (lf 4094074931) (lf 4094074931)) (node (lf 14564384921) (lf 8053899364) (lf 14564384921) (lf 14564384921)) (node (lf 3244351) (lf 8191327236412815376420) (lf 3244351) (lf 3244351))) (node (node (lf 119307280507029) (lf 8053899275) (lf 119307280507029) (lf 119307280507029)) (node (lf 12819325087) (lf 837768493448773684) (lf 12819325087) (lf 12819325087)) (node (lf 55531981545509) (lf 134706148130910) (lf 55531981545509) (lf 55531981545509)) (lf 3375473))) (node (node (node (lf 1597579) (lf 954848892238331932) (lf 1597579) (lf 1597579)) (node (lf 55528894341157) (lf 117657945702486) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535388872717) (lf 1008906379606097974) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986798647) (lf 7969732107153134878732) (lf 7986798647) (lf 7986798647))) (node (node (lf 112711552966797) (lf 98965375467572) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318390243469) (lf 918820092736274460) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933972254741) (lf 1008922872817385556) (lf 48933972254741) (lf 48933972254741)) (node (lf 3375389) (lf 936833390257373210) (lf 3375389) (lf 3375389))) (node (node (lf 7748434236364146507923) (lf 116556286296071) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228309015) (lf 918828890037256236) (lf 4228309015) (lf 4228309015)) (node (lf 14832804045) (lf 1130484879725854732) (lf 14832804045) (lf 14832804045)) (node (lf 3342667) (lf 7453277332776530870314) (lf 3342667) (lf 3342667))) (node (node (lf 85232590957989897410068490) (lf 85772108431388) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14161584323) (lf 954862083894837300) (lf 14161584323) (lf 14161584323)) (node (lf 1630361895557480490) (lf 6125012661583527231496) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3506553))) (node (node (node (lf 10000343173) (lf 819749699509993516) (lf 10000343173) (lf 10000343173)) (node (lf 11879637157) (lf 10201464934) (lf 11879637157) (lf 11879637157)) (node (lf 8707800064226900869260) (lf 954865383637680186) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2007261) (lf 7453160227091591118868) (lf 2007261) (lf 2007261))) (node (node (lf 81605370723245044590002182) (lf 100064886997046) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702699) (lf 1008892085149630492) (lf 11879702699) (lf 11879702699)) (node (lf 52232775720983) (lf 8634085150467459645526) (lf 52232775720983) (lf 52232775720983)) (node (lf 3260711) (lf 7969903251635556663322) (lf 3260711) (lf 3260711))) (node (node (lf 99516339658901) (lf 6845841419) (lf 99516339658901) (lf 99516339658901)) (node (lf 20938948662) (lf 1008900880974168108) (lf 20938948662) (lf 20938948662)) (node (lf 1008928926440472734) (lf 134703462531104) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3490135) (lf 7674755358550294872112) (lf 3490135) (lf 3490135))) (node (node (lf 10478020867438799962124) (lf 837768496938434612) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 14295867589) (lf 98964100300852) (lf 14295867589) (lf 14295867589)) (node (lf 16040935598) (lf 7453250292487068925960) (lf 16040935598) (lf 16040935598)) (lf 100064886702087))) (node (node (node (lf 1122313) (lf 94567328940076) (lf 1122313) (lf 1122313)) (node (lf 58827831894059) (lf 774704905868115996) (lf 58827831894059) (lf 58827831894059)) (node (lf 14966972619) (lf 954875278034370636) (lf 14966972619) (lf 14966972619)) (node (lf 3318163) (lf 6272586621870053474326) (lf 3318163) (lf 3318163))) (node (node (lf 1187857) (lf 1008908580441292858) (lf 1187857) (lf 1187857)) (node (lf 11879686289) (lf 7822230229749414133804) (lf 11879686289) (lf 11879686289)) (node (lf 8191327264458147414166) (lf 128649974808666) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3260721) (lf 909835981346619424) (lf 3260721) (lf 3260721))) (node (node (lf 10256632915856606773254) (lf 123153356161035) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1126004372998013082) (lf 1053936878858616876) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 9445746397716005191888) (lf 1130514568553513002) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3391845) (lf 8191327257303536304202) (lf 3391845) (lf 3391845))) (node (node (lf 4228112411) (lf 1008906382290452534) (lf 4228112411) (lf 4228112411)) (node (lf 14564335815) (lf 7896044233139708969014) (lf 14564335815) (lf 14564335815)) (node (lf 2023669) (lf 6051198665889813790732) (lf 2023669) (lf 2023669)) (lf 116558433779723)))) (node (node (node (node (lf 77978150488493595035746308) (lf 10201530375) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2885984291) (lf 1008922874964869204) (lf 2885984291) (lf 2885984291)) (node (lf 113813212455107) (lf 963870382527004726) (lf 113813212455107) (lf 113813212455107)) (node (lf 958517) (lf 7969669056758351577100) (lf 958517) (lf 958517))) (node (node (lf 1663115) (lf 98965106933812) (lf 1663115) (lf 1663115)) (node (lf 33538393350187) (lf 8633895967397272535068) (lf 33538393350187) (lf 33538393350187)) (node (lf 5839167571) (lf 963886875201421396) (lf 5839167571) (lf 5839167571)) (node (lf 3178773) (lf 7969849206241004863510) (lf 3178773) (lf 3178773))) (node (node (lf 1812111379) (lf 1008922873824018516) (lf 1812111379) (lf 1812111379)) (node (lf 4094074901) (lf 837764094731173932) (lf 4094074901) (lf 4094074901)) (node (lf 15101272217) (lf 8053981286) (lf 15101272217) (lf 15101272217)) (node (lf 3547567) (lf 7453277330577507614758) (lf 3547567) (lf 3547567))) (node (node (lf 972861642219094152) (lf 128652189565034) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 17248542897) (lf 7822338320538517733428) (lf 17248542897) (lf 17248542897)) (node (lf 1603345245796859940) (lf 8190984947447971807240) (lf 1603345245796859940) (lf 1603345245796859940)) (lf 3482023))) (node (node (node (lf 7158066364012550996100) (lf 1008892087498440732) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611185315) (lf 10201464922) (lf 11611185315) (lf 11611185315)) (node (lf 1495239061920055308) (lf 100063075139638) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 8121147481) (lf 7453250294686092181516) (lf 8121147481) (lf 8121147481))) (node (node (lf 7527046286980976582794) (lf 1053941278180196404) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1062946280693907620) (lf 7896161312436369653788) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12544308436063486509076) (lf 1053958868151615572) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3178785) (lf 7010528444612839030810) (lf 3178785) (lf 3178785))) (node (node (lf 46732801122323) (lf 117656804606038) (lf 46732801122323) (lf 46732801122323)) (node (lf 105015642742935) (lf 954857685714108460) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332690034775) (lf 138004682407956) (lf 53332690034775) (lf 53332690034775)) (node (lf 3457357) (lf 7453367404769078444074) (lf 3457357) (lf 3457357))) (node (node (lf 837756402579759242) (lf 837764098891923500) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 15235342531) (lf 963869282344288308) (lf 15235342531) (lf 15235342531)) (node (lf 131407411765419) (lf 7969687068957837836296) (lf 131407411765419) (lf 131407411765419)) (lf 3391869))) (node (node (node (lf 13221601413) (lf 954857688331354156) (lf 13221601413) (lf 13221601413)) (node (lf 1450151) (lf 6641602571436743295004) (lf 1450151) (lf 1450151)) (node (lf 1695823) (lf 1053944574500356154) (lf 1695823) (lf 1695823)) (node (lf 25636552766) (lf 909808493555613716) (lf 25636552766) (lf 25636552766))) (node (node (lf 1433745) (lf 100062269456395) (lf 1433745) (lf 1433745)) (node (lf 11745452199) (lf 1008892086491807772) (lf 11745452199) (lf 11745452199)) (node (lf 52232641372183) (lf 1053959967663226966) (lf 52232641372183) (lf 52232641372183)) (node (lf 3244331) (lf 1071978767440396314) (lf 3244331) (lf 3244331))) (node (node (lf 117110136316053) (lf 9060679770) (lf 117110136316053) (lf 117110136316053)) (node (lf 34638576050203) (lf 94566053789740) (lf 34638576050203) (lf 34638576050203)) (node (lf 122609909481630) (lf 15972868128) (lf 122609909481630) (lf 122609909481630)) (node (lf 3440987) (lf 8191327243009885143088) (lf 3440987) (lf 3440987))) (node (node (lf 121506572181645) (lf 98966247784500) (lf 121506572181645) (lf 121506572181645)) (node (lf 954875284410613892) (lf 1008905280094470196) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 24696987728) (lf 7969849198544423469064) (lf 24696987728) (lf 24696987728)) (lf 94568201674796))) (node (node (node (lf 145136138895364) (lf 1053936880133685292) (lf 145136138895364) (lf 145136138895364)) (node (lf 90068884532267569981440010) (lf 7822230220953321111580) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040845519) (lf 963882477154910284) (lf 16040845519) (lf 16040845519)) (node (lf 3178761) (lf 8191048005539336503318) (lf 3178761) (lf 3178761))) (node (node (lf 5435957261) (lf 102261426962443) (lf 5435957261) (lf 5435957261)) (node (lf 3959857203) (lf 810742497637990444) (lf 3959857203) (lf 3959857203)) (node (lf 9076798001593970114710) (lf 128650914381914) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3473717) (lf 999910174259494944) (lf 3473717) (lf 3473717))) (node (node (lf 118207768879251) (lf 128649974808587) (lf 118207768879251) (lf 118207768879251)) (node (lf 4094124061) (lf 7822239241346715402292) (lf 4094124061) (lf 4094124061)) (node (lf 1153045214564909264) (lf 138004682801220) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3539301) (lf 1071978771064275024) (lf 3539301) (lf 3539301))) (node (node (lf 6375858207) (lf 100065759592502) (lf 6375858207) (lf 6375858207)) (node (lf 1630345) (lf 7822338321638029361206) (lf 1630345) (lf 1630345)) (node (lf 2007219) (lf 7010429357724455305228) (lf 2007219) (lf 2007219)) (lf 10201653338)))) (node (node (node (node (lf 1335429) (lf 774704907143184412) (lf 1335429) (lf 1335429)) (node (lf 12013838499) (lf 116558434009172) (lf 12013838499) (lf 12013838499)) (node (lf 927853687049044106) (lf 963870383869182006) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 991351) (lf 7010456379322219577356) (lf 991351) (lf 991351))) (node (node (lf 81000833945388945089052676) (lf 1008905281637974068) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 33538124898317) (lf 8264979100320919928860) (lf 33538124898317) (lf 33538124898317)) (node (lf 14430150867) (lf 963886876543598676) (lf 14430150867) (lf 14430150867)) (node (lf 3227927) (lf 8191246163922941165590) (lf 3227927) (lf 3227927))) (node (node (lf 10403094675) (lf 116554944118795) (lf 10403094675) (lf 10403094675)) (node (lf 99517816152213) (lf 8633913990591875072044) (lf 99517816152213) (lf 99517816152213)) (node (lf 1558297154224275530) (lf 909801899371872264) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3211591) (lf 7453367402570055188518) (lf 3211591) (lf 3211591))) (node (node (lf 118757524668552) (lf 810733705034629148) (lf 118757524668552) (lf 118757524668552)) (node (lf 17181425840) (lf 918833286875807796) (lf 17181425840) (lf 17181425840)) (node (lf 1612353544697692198) (lf 6124994647185017716744) (lf 1612353544697692198) (lf 1612353544697692198)) (lf 3424627))) (node (node (node (lf 2483101701) (lf 85768618082315) (lf 2483101701) (lf 2483101701)) (node (lf 12148056197) (lf 1053965468308422752) (lf 12148056197) (lf 12148056197)) (node (lf 130305886871693) (lf 1053942376416755766) (lf 130305886871693) (lf 130305886871693)) (node (lf 25502318652) (lf 7969786150348663422988) (lf 25502318652) (lf 25502318652))) (node (node (lf 253969) (lf 98964099989515) (lf 253969) (lf 253969)) (node (lf 1433647) (lf 954848890963263516) (lf 1433647) (lf 1433647)) (node (lf 9003002018649834406084) (lf 1053958869091172436) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3293473) (lf 7453340374375221149722) (lf 3293473) (lf 3293473))) (node (node (lf 10182981059645083369476) (lf 117656804687958) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 855784546461073558) (lf 954857687056285740) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6510338127) (lf 765696606900404250) (lf 6510338127) (lf 6510338127)) (node (lf 3342673) (lf 8191264189316566958122) (lf 3342673) (lf 3342673))) (node (node (lf 18143888236565) (lf 94568201273388) (lf 18143888236565) (lf 18143888236565)) (node (lf 1613893) (lf 8634040095779488186420) (lf 1613893) (lf 1613893)) (node (lf 9224444023324234301610) (lf 909801896485847048) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3506557))) (node (node (node (lf 73735) (lf 94567060422700) (lf 73735) (lf 73735)) (node (lf 1351817) (lf 7822194192156302082076) (lf 1351817) (lf 1351817)) (node (lf 5302214727) (lf 1008908578629353530) (lf 5302214727) (lf 5302214727)) (node (lf 3162371) (lf 7453277320681902964756) (lf 3162371) (lf 3162371))) (node (node (lf 1695883) (lf 100064887095350) (lf 1695883) (lf 1695883)) (node (lf 16040452263) (lf 85769423994908) (lf 16040452263) (lf 16040452263)) (node (lf 122610110881943) (lf 117655798071382) (lf 122610110881943) (lf 122610110881943)) (node (lf 3440941) (lf 936839987327189024) (lf 3440941) (lf 3440941))) (node (node (lf 117110136283269) (lf 123152013983755) (lf 117110136283269) (lf 117110136283269)) (node (lf 11584834534455803985946) (lf 1008900882047959084) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 53332689952801) (lf 1103496268921569316) (lf 53332689952801) (lf 53332689952801)) (node (lf 3318163) (lf 7674755366246876266558) (lf 3318163) (lf 3318163))) (node (node (lf 990878240020267148) (lf 1053941279052611636) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 13893165251) (lf 98963563511860) (lf 13893165251) (lf 13893165251)) (node (lf 974965) (lf 8191264170624869285896) (lf 974965) (lf 974965)) (lf 98966248185908))) (node (node (node (lf 10268844169) (lf 94567329103916) (lf 10268844169) (lf 10268844169)) (node (lf 129204227498147) (lf 810733701544968220) (lf 129204227498147) (lf 129204227498147)) (node (lf 62128917192783) (lf 1008918473428697164) (lf 62128917192783) (lf 62128917192783)) (node (lf 3293449) (lf 909809593067241494) (lf 3293449) (lf 3293449))) (node (node (lf 3288604689) (lf 102263910498362) (lf 3288604689) (lf 3288604689)) (node (lf 12148170915) (lf 810742498980167724) (lf 12148170915) (lf 12148170915)) (node (lf 66526963769431) (lf 123152819322976) (lf 66526963769431) (lf 66526963769431)) (node (lf 3227961) (lf 7453250307880231714852) (lf 3227961) (lf 3227961))) (node (node (lf 118209782145171) (lf 9060679780) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564735) (lf 819754094939258932) (lf 1564735) (lf 1564735)) (node (lf 7181475939) (lf 1103500669518282826) (lf 7181475939) (lf 7181475939)) (lf 3457383)) (node (node (lf 12819095703) (lf 1008908581313708090) (lf 12819095703) (lf 12819095703)) (node (lf 1613961) (lf 918834387058524214) (lf 1613961) (lf 1613961)) (node (lf 2023603) (lf 7674512144379207122956) (lf 2023603) (lf 2023603)) (lf 123155503644683))))) (node (node (node (node (node (lf 286725) (lf 10201686116) (lf 286725) (lf 286725)) (node (lf 1297054836638056464) (lf 1008918476918358092) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 1663051) (lf 954863183272247350) (lf 1663051) (lf 1663051)) (node (lf 1859763) (lf 675616912067182604) (lf 1859763) (lf 1859763))) (node (node (lf 106507) (lf 918833285130780679) (lf 106507) (lf 106507)) (node (lf 8633913991695816810658) (lf 6863008536317934354460) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 15101206735) (lf 1053954470105104460) (lf 15101206735) (lf 15101206735)) (node (lf 3293453) (lf 8191102048734865047574) (lf 3293453) (lf 3293453))) (node (node (lf 14026940557) (lf 1053954470104891403) (lf 14026940557) (lf 14026940557)) (node (lf 12550824099) (lf 819749696892747820) (lf 12550824099) (lf 12550824099)) (node (lf 119311441764505) (lf 1053965465624068192) (lf 119311441764505) (lf 119311441764505)) (node (lf 3473723) (lf 7674728330355460833316) (lf 3473723) (lf 3473723))) (node (node (lf 7896026205551489900678) (lf 7517028363) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 11732412989545260630046) (lf 7896044232040197341236) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15772442819) (lf 138004682899536) (lf 15772442819) (lf 15772442819)) (lf 3506539))) (node (node (node (lf 1597575) (lf 918820090991050759) (lf 1597575) (lf 1597575)) (node (lf 8338730055520019054755) (lf 117657945555030) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535388921925) (lf 1008906378800791606) (lf 44535388921925) (lf 44535388921925)) (node (lf 974935) (lf 936825693675978764) (lf 974935) (lf 974935))) (node (node (lf 95118293049477) (lf 98965375451188) (lf 95118293049477) (lf 95118293049477)) (node (lf 11068316686594672459788) (lf 837755300651417628) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1744981) (lf 1008922871609426004) (lf 1744981) (lf 1744981)) (node (lf 3244315) (lf 855768595756744730) (lf 3244315) (lf 3244315))) (node (node (lf 14161207443) (lf 1053958868151468043) (lf 14161207443) (lf 14161207443)) (node (lf 1499191) (lf 8265060173910305767468) (lf 1499191) (lf 1499191)) (node (lf 15101305045) (lf 138004682309640) (lf 15101305045) (lf 15101305045)) (node (lf 3162443) (lf 8191327237512327004198) (lf 3162443) (lf 3162443))) (node (node (lf 85231410240267290920763402) (lf 1008892088639291420) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5033746499) (lf 954862083089530932) (lf 5033746499) (lf 5033746499)) (node (lf 199018786078794) (lf 1071939183813246984) (lf 199018786078794) (lf 199018786078794)) (lf 3424633))) (node (node (node (lf 4630683653) (lf 85771236081692) (lf 4630683653) (lf 4630683653)) (node (lf 12282290339) (lf 10201464932) (lf 12282290339) (lf 12282290339)) (node (lf 130305886822541) (lf 7896161328929044070458) (lf 130305886822541) (lf 130305886822541)) (node (lf 2105581) (lf 1071967771384430604) (lf 2105581) (lf 2105581))) (node (node (lf 385055) (lf 954863185889493046) (lf 385055) (lf 385055)) (node (lf 4228243499) (lf 963856090218020892) (lf 4228243499) (lf 4228243499)) (node (lf 1761367) (lf 117655797973078) (lf 1761367) (lf 1761367)) (node (lf 3162407) (lf 7674737332057157451802) (lf 3162407) (lf 3162407))) (node (node (lf 117108525670547) (lf 117657073287254) (lf 117108525670547) (lf 117108525670547)) (node (lf 8120623157) (lf 8634040091381441675308) (lf 8120623157) (lf 8120623157)) (node (lf 123710025162959) (lf 138004682457114) (lf 123710025162959) (lf 123710025162959)) (node (lf 3490133) (lf 7453367408067613327408) (lf 3490133) (lf 3490133))) (node (node (lf 33537319477269) (lf 94568201453612) (lf 33537319477269) (lf 33537319477269)) (node (lf 13758931139) (lf 98962892341300) (lf 13758931139) (lf 13758931139)) (node (lf 15906480301) (lf 7674584199774221926408) (lf 15906480301) (lf 15906480301)) (lf 3441023))) (node (node (node (lf 1237127) (lf 1008900883859898412) (lf 1237127) (lf 1237127)) (node (lf 58827026571307) (lf 774704904660156444) (lf 58827026571307) (lf 58827026571307)) (node (lf 14966989007) (lf 1053944575440011322) (lf 14966989007) (lf 14966989007)) (node (lf 3252619) (lf 1071967771921301524) (lf 3252619) (lf 3252619))) (node (node (lf 1695903) (lf 100064887242806) (lf 1695903) (lf 1695903)) (node (lf 11879702701) (lf 6715425585324827770924) (lf 11879702701) (lf 11879702701)) (node (lf 135804653068439) (lf 1053965465221333082) (lf 135804653068439) (lf 135804653068439)) (node (lf 3178801) (lf 936853181466918944) (lf 3178801) (lf 3178801))) (node (node (lf 7822230220957683957892) (lf 1053965465221333003) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 102816351084699) (lf 1053936877919060012) (lf 102816351084699) (lf 102816351084699)) (node (lf 123710025212113) (lf 1130514568285077542) (lf 123710025212113) (lf 123710025212113)) (node (lf 3514795) (lf 1071978770258968644) (lf 3514795) (lf 3514795))) (node (node (lf 4228128799) (lf 954863186761908278) (lf 4228128799) (lf 4228128799)) (node (lf 14564253893) (lf 1053941276905127988) (lf 14564253893) (lf 14564253893)) (node (lf 811059) (lf 5534689831825006821388) (lf 811059) (lf 811059)) (lf 112160387686476)))) (node (node (node (node (lf 548875) (lf 128653061865483) (lf 548875) (lf 548875)) (node (lf 1297089471455674384) (lf 112160387563596) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 99739700883462732043010058) (lf 954863184614424630) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 991349) (lf 7305586270103599759372) (lf 991349) (lf 991349))) (node (node (lf 1155211) (lf 954862086377865268) (lf 1155211) (lf 1155211)) (node (lf 8633913991695749628042) (lf 8264961085922410414108) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 15101206673) (lf 112158240014412) (lf 15101206673) (lf 15101206673)) (node (lf 3260687) (lf 7453277321781414592534) (lf 3260687) (lf 3260687))) (node (node (lf 936845489248239752) (lf 963886877550231636) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 3557187621) (lf 819749698234925100) (lf 3557187621) (lf 3557187621)) (node (lf 15101272277) (lf 128650914381924) (lf 15101272277) (lf 15101272277)) (node (lf 3277119) (lf 1071975469576552484) (lf 3277119) (lf 3277119))) (node (node (lf 119307280507017) (lf 9329115238) (lf 119307280507017) (lf 119307280507017)) (node (lf 12819292335) (lf 837768493582991412) (lf 12819292335) (lf 12819292335)) (node (lf 1603345245797105732) (lf 138004683014238) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3408241))) (node (node (node (lf 1335443) (lf 963856091224653852) (lf 1335443) (lf 1335443)) (node (lf 55528894275589) (lf 123155503644762) (lf 55528894275589) (lf 55528894275589)) (node (lf 1495239061920104516) (lf 1008906380142968886) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 7986667575) (lf 7453232280287582666764) (lf 7986667575) (lf 7986667575))) (node (node (lf 6346382602072256233604) (lf 1053941275965161479) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130304007577741) (lf 8633995046589074866204) (lf 130304007577741) (lf 130304007577741)) (node (lf 12544308436063486623812) (lf 116555078467668) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3391773) (lf 130852218732570) (lf 3391773) (lf 3391773))) (node (node (lf 1220629) (lf 116557293224020) (lf 1220629) (lf 1220629)) (node (lf 3691307031) (lf 7896161321232462676012) (lf 3691307031) (lf 3691307031)) (node (lf 14832803997) (lf 909804098395127820) (lf 14832803997) (lf 14832803997)) (node (lf 3375437) (lf 7969786166841337839658) (lf 3375437) (lf 3375437))) (node (node (lf 102815008792731) (lf 85772108496924) (lf 102815008792731) (lf 102815008792731)) (node (lf 15235326147) (lf 8634031088580233429044) (lf 15235326147) (lf 15235326147)) (node (lf 131407546245347) (lf 7010456377123196321800) (lf 131407546245347) (lf 131407546245347)) (lf 3187075))) (node (node (node (lf 11074084997) (lf 837764098019508268) (lf 11074084997) (lf 11074084997)) (node (lf 11208532105) (lf 10201530470) (lf 11208532105) (lf 11208532105)) (node (lf 8707854109071898132620) (lf 8265105217603160948794) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1941725) (lf 7010456383720266088468) (lf 1941725) (lf 1941725))) (node (node (lf 1187979) (lf 1008906381149601846) (lf 1187979) (lf 1187979)) (node (lf 11879702695) (lf 1008892085283848220) (lf 11879702695) (lf 11879702695)) (node (lf 48934106488855) (lf 1008923971792142422) (lf 48934106488855) (lf 48934106488855)) (node (lf 3309863) (lf 8191264180520473935898) (lf 3309863) (lf 3309863))) (node (node (lf 117108525703317) (lf 9328967770) (lf 117108525703317) (lf 117108525703317)) (node (lf 20938948660) (lf 94564711612460) (lf 20938948660) (lf 20938948660)) (node (lf 123160269340830) (lf 134703730999328) (lf 123160269340830) (lf 123160269340830)) (node (lf 3227993) (lf 7969903263730184568880) (lf 3227993) (lf 3227993))) (node (node (lf 10478020865789331144716) (lf 918833290231250996) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 13758931077) (lf 1008905279289163828) (lf 13758931077) (lf 13758931077)) (node (lf 131407344681134) (lf 7453277314084833198088) (lf 131407344681134) (lf 131407344681134)) (lf 85772108619804))) (node (node (node (lf 1188959098322862084) (lf 94564845453323) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 58827831861283) (lf 6715425576528734748700) (lf 58827831861283) (lf 58827831861283)) (node (lf 16040714443) (lf 954875278705459276) (lf 16040714443) (lf 16040714443)) (node (lf 3449251) (lf 7010456384819777716246) (lf 3449251) (lf 3449251))) (node (node (lf 1140957193) (lf 102263641899066) (lf 1140957193) (lf 1140957193)) (node (lf 1450129) (lf 7896017206044386557996) (lf 1450129) (lf 1450129)) (node (lf 9076798002144061571222) (lf 8053882970) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3309873) (lf 130855171833888) (lf 3309873) (lf 3309873))) (node (node (lf 10256777031044682629126) (lf 123154631426144) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1126002723126591642) (lf 94566053969964) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1013431976714764496) (lf 138004682588202) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3424613) (lf 1071975472126689354) (lf 3424613) (lf 3424613))) (node (node (lf 6375596059) (lf 100065759494198) (lf 6375596059) (lf 6375596059)) (node (lf 1712327) (lf 8264979114614571089974) (lf 1712327) (lf 1712327)) (node (lf 2056437) (lf 6124985642184786214924) (lf 2056437) (lf 2056437)) (lf 116558434230356)))) (node (node (node (node (lf 1106053) (lf 10201653368) (lf 1106053) (lf 1106053)) (node (lf 3422855203) (lf 116558433910868) (lf 3422855203) (lf 3422855203)) (node (lf 129206509478091) (lf 963870382661222454) (lf 129206509478091) (lf 129206509478091)) (node (lf 2007253) (lf 8191029985643268849676) (lf 2007253) (lf 2007253))) (node (node (lf 1155085) (lf 98962086723595) (lf 1155085) (lf 1155085)) (node (lf 26941055131661) (lf 819740901605031964) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107603027) (lf 963886875335639124) (lf 6107603027) (lf 6107603027)) (node (lf 3195157) (lf 1071961174985654294) (lf 3195157) (lf 3195157))) (node (node (lf 1812127763) (lf 1008922871206674443) (lf 1812127763) (lf 1812127763)) (node (lf 3557072917) (lf 8264979109117012951084) (lf 3557072917) (lf 3557072917)) (node (lf 1008925627905638552) (lf 128650914431082) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3178821) (lf 7453340380972290916390) (lf 3178821) (lf 3178821))) (node (node (lf 118757524684948) (lf 9060679792) (lf 118757524684948) (lf 118757524684948)) (node (lf 1556656) (lf 7896125296833490157620) (lf 1556656) (lf 1556656)) (node (lf 56631493189671) (lf 7453151213295266594824) (lf 56631493189671) (lf 56631493189671)) (lf 3506545))) (node (node (node (lf 1089541) (lf 1008892084880637963) (lf 1089541) (lf 1089541)) (node (lf 12148056227) (lf 10201530458) (lf 12148056227) (lf 12148056227)) (node (lf 130306155323595) (lf 100063612010550) (lf 130306155323595) (lf 130306155323595)) (node (lf 1693419988264583256) (lf 7969759128750899150860) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 7527046286980775231620) (lf 98963563118603) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1062946280693907596) (lf 8265096193911231774748) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 121510330785989) (lf 116555749572692) (lf 121510330785989) (lf 121510330785989)) (node (lf 3211553) (lf 7453250302382673575962) (lf 3211553) (lf 3211553))) (node (node (lf 46731190509573) (lf 1008923973335646294) (lf 46731190509573) (lf 46731190509573)) (node (lf 135802505322663) (lf 954857685848326188) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332690034767) (lf 1103492969447112726) (lf 53332690034767) (lf 53332690034767)) (node (lf 3490125) (lf 7674728333653995716650) (lf 3490125) (lf 3490125))) (node (node (lf 837755303000948874) (lf 918828892184739884) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 14161633475) (lf 8265105214304626065460) (lf 14161633475) (lf 14161633475)) (node (lf 129207851638955) (lf 738665108095631368) (lf 129207851638955) (lf 129207851638955)) (lf 3416479))) (node (node (node (lf 11074183301) (lf 963864887317676076) (lf 11074183301) (lf 11074183301)) (node (lf 1368201) (lf 6715389547731715719196) (lf 1368201) (lf 1368201)) (node (lf 5436465227) (lf 102262098313274) (lf 5436465227) (lf 5436465227)) (node (lf 210014640521278) (lf 7453223277486374420500) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1695889) (lf 100064887078966) (lf 1695889) (lf 1695889)) (node (lf 12819226795) (lf 85769423978524) (lf 12819226795) (lf 12819226795)) (node (lf 65426780905495) (lf 117655261184086) (lf 65426780905495) (lf 65426780905495)) (node (lf 3260715) (lf 909817289648668704) (lf 3260715) (lf 3260715))) (node (node (lf 99516339626117) (lf 8053800971) (lf 99516339626117) (lf 99516339626117)) (node (lf 32439015923739) (lf 1008900881242652716) (lf 32439015923739) (lf 32439015923739)) (node (lf 1843297) (lf 16443621408) (lf 1843297) (lf 1843297)) (node (lf 3473755) (lf 1071975470381858864) (lf 3473755) (lf 3473755))) (node (node (lf 86321998758028) (lf 1008905282778824756) (lf 86321998758028) (lf 86321998758028)) (node (lf 1630279) (lf 1008905280631341108) (lf 1630279) (lf 1630279)) (node (lf 24696987696) (lf 7674737322161552801800) (lf 24696987696) (lf 24696987696)) (lf 98966247473159))) (node (node (node (lf 145136608681990) (lf 94565516541963) (lf 145136608681990) (lf 145136608681990)) (node (lf 102816082665643) (lf 7896017197248293535772) (lf 102816082665643) (lf 102816082665643)) (node (lf 8781650092566125297862) (lf 963882477289128012) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3211529) (lf 1071941383776059414) (lf 3211529) (lf 3211529))) (node (node (lf 2214731785) (lf 1053944576715079738) (lf 2214731785) (lf 2214731785)) (node (lf 3959873587) (lf 810742497772208172) (lf 3959873587) (lf 3959873587)) (node (lf 1777753) (lf 8053981274) (lf 1777753) (lf 1777753)) (node (lf 3522869) (lf 130855440302112) (lf 3522869) (lf 3522869))) (node (node (lf 100615985504407) (lf 7517011979) (lf 100615985504407) (lf 100615985504407)) (node (lf 4094074925) (lf 7896026217641687826484) (lf 4094074925) (lf 4094074925)) (node (lf 1153045214430691536) (lf 1103496271203270726) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3359079) (lf 1071978771601145944) (lf 3359079) (lf 3359079))) (node (node (lf 10671579287) (lf 100065759658038) (lf 10671579287) (lf 10671579287)) (node (lf 1712325) (lf 8265060179407863906358) (lf 1712325) (lf 1712325)) (node (lf 2056439) (lf 7231790286609372577804) (lf 2056439) (lf 2056439)) (lf 10201686106)))) (node (node (node (node (lf 1597573) (lf 810733703893778460) (lf 1597573) (lf 1597573)) (node (lf 15235063971) (lf 116558434074708) (lf 15235063971) (lf 15235063971)) (node (lf 1053955576194228362) (lf 100062269751350) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 8121147495) (lf 7453178237092054122508) (lf 8121147495) (lf 8121147495))) (node (node (lf 81000834017446539126980612) (lf 1008905279020367883) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 33538393350181) (lf 837755299309240348) (lf 33538393350181) (lf 33538393350181)) (node (lf 14295916739) (lf 1008922871206723668) (lf 14295916739) (lf 14295916739)) (node (lf 3277079) (lf 7674755344256643710998) (lf 3277079) (lf 3277079))) (node (node (lf 12013707411) (lf 116557561495636) (lf 12013707411) (lf 12013707411)) (node (lf 134152566751396) (lf 837764096207568940) (lf 134152566751396) (lf 134152566751396)) (node (lf 1558297154224275482) (lf 1103492968507588616) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3227975) (lf 7674728331454972461094) (lf 3227975) (lf 3227975))) (node (node (lf 1269787) (lf 819740904289386524) (lf 1269787) (lf 1269787)) (node (lf 2097328) (lf 8633995059783214399540) (lf 2097328) (lf 2097328)) (node (lf 13208400238163494748198) (lf 7010438362724686807048) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3506547))) (node (node (node (lf 4630585349) (lf 85770967498780) (lf 4630585349) (lf 4630585349)) (node (lf 810742502000967812) (lf 123155503775840) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 130306155323589) (lf 100063612108854) (lf 130306155323589) (lf 130306155323589)) (node (lf 2105595) (lf 7453340366678639755276) (lf 2105595) (lf 2105595))) (node (node (lf 385041) (lf 98965375615028) (lf 385041) (lf 385041)) (node (lf 3288719403) (lf 8265105201110486532124) (lf 3288719403) (lf 3288719403)) (node (lf 9003002018649834406036) (lf 116556286525524) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3178789) (lf 7969849208440028119066) (lf 3178789) (lf 3178789))) (node (node (lf 86321931657363) (lf 117654455762955) (lf 86321931657363) (lf 86321931657363)) (node (lf 1107989974220161190) (lf 963864884297777196) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6510338079) (lf 909811794976522266) (lf 6510338079) (lf 6510338079)) (node (lf 3375445) (lf 1071967773397696554) (lf 3375445) (lf 3375445))) (node (node (lf 18143888236557) (lf 1008900884732313644) (lf 18143888236557) (lf 18143888236557)) (node (lf 55531042021443) (lf 963869283820683316) (lf 55531042021443) (lf 55531042021443)) (node (lf 9224435015574619766954) (lf 130851010773000) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3539325))) (node (node (node (lf 188423) (lf 94564040146955) (lf 188423) (lf 188423)) (node (lf 1450121) (lf 7895981168451274506268) (lf 1450121) (lf 1450121)) (node (lf 6375989323) (lf 1008908579166224442) (lf 6375989323) (lf 6375989323)) (node (lf 3187075) (lf 7453340371076686266388) (lf 3187075) (lf 3187075))) (node (node (lf 1302663) (lf 1053942377691824182) (lf 1302663) (lf 1302663)) (node (lf 16040583343) (lf 85769960865820) (lf 16040583343) (lf 16040583343)) (node (lf 119311441649815) (lf 1053959968602800214) (lf 119311441649815) (lf 119311441649815)) (node (lf 3457325) (lf 130853024088096) (lf 3457325) (lf 3457325))) (node (node (lf 6641530511650192507012) (lf 123154631262304) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11584825526706189451290) (lf 1008900882584829996) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 53332287299617) (lf 1103503965503078436) (lf 53332287299617) (lf 53332287299617)) (node (lf 3375457) (lf 7969903271426765963326) (lf 3375457) (lf 3375457))) (node (node (lf 120956816359564) (lf 98966247964724) (lf 120956816359564) (lf 120956816359564)) (node (lf 14430036163) (lf 98964100382772) (lf 14430036163) (lf 14430036163)) (node (lf 974947) (lf 1071967771115995144) (lf 974947) (lf 974947)) (lf 100065759780918))) (node (node (node (lf 10268844169) (lf 819754097288069172) (lf 10268844169) (lf 10268844169)) (node (lf 129205167038635) (lf 810733701679185948) (lf 129205167038635) (lf 129205167038635)) (node (lf 62128917192781) (lf 1008918473562914892) (lf 62128917192781) (lf 62128917192781)) (node (lf 3326217) (lf 936831191234117654) (lf 3326217) (lf 3326217))) (node (node (lf 5436088337) (lf 112156897542155) (lf 5436088337) (lf 5436088337)) (node (lf 12148170899) (lf 7527091331768779194412) (lf 12148170899) (lf 12148170899)) (node (lf 66526963769429) (lf 123153356193888) (lf 66526963769429) (lf 66526963769429)) (node (lf 3277113) (lf 7969759141945038684196) (lf 3277113) (lf 3277113))) (node (node (lf 118209782210711) (lf 8053882891) (lf 118209782210711) (lf 118209782210711)) (node (lf 4228341815) (lf 819754095744565300) (lf 4228341815) (lf 4228341815)) (node (lf 6778806339) (lf 1103503968053215306) (lf 6778806339) (lf 6778806339)) (lf 3359083)) (node (node (lf 14966579351) (lf 102264782749754) (lf 14966579351) (lf 14966579351)) (node (lf 1777873) (lf 918834387595395126) (lf 1777873) (lf 1777873)) (node (lf 2056419) (lf 7969660049559096819724) (lf 2056419) (lf 2056419)) (lf 123155503997024))))) (node (node (node (node (node (lf 548869) (lf 10201653350) (lf 548869) (lf 548869)) (node (lf 10625756950164884652048) (lf 112160387399756) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 50032947060803) (lf 954863183406465078) (lf 50032947060803) (lf 50032947060803)) (node (lf 1728691) (lf 6124994649384040972300) (lf 1728691) (lf 1728691))) (node (node (lf 221195) (lf 918833285130780683) (lf 221195) (lf 221195)) (node (lf 8633859947400709554314) (lf 7527091322972686172188) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15101206733) (lf 112158239932492) (lf 15101206733) (lf 15101206733)) (node (lf 3162383) (lf 1071947980845924374) (lf 3162383) (lf 3162383))) (node (node (lf 11879456905) (lf 112158239719431) (lf 11879456905) (lf 11879456905)) (node (lf 12550824083) (lf 819749697026965548) (lf 12550824083) (lf 12550824083)) (node (lf 15101272279) (lf 1053965466160939104) (lf 15101272279) (lf 15101272279)) (node (lf 3506491) (lf 7453376408669798318116) (lf 3506491) (lf 3506491))) (node (node (lf 7896026205551422750854) (lf 8053899271) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12819325111) (lf 837768492777685044) (lf 12819325111) (lf 12819325111)) (node (lf 15772442787) (lf 138004682965080) (lf 15772442787) (lf 15772442787)) (lf 3539307))) (node (node (node (lf 1204363) (lf 918820090991050763) (lf 1204363) (lf 1204363)) (node (lf 1351717) (lf 1053959970750283862) (lf 1351717) (lf 1351717)) (node (lf 44535388921869) (lf 1008906378935009334) (lf 44535388921869) (lf 44535388921869)) (node (lf 974903) (lf 130851279208460) (lf 974903) (lf 974903))) (node (node (lf 112710479093893) (lf 98962892029959) (lf 112710479093893) (lf 112710479093893)) (node (lf 97318390292645) (lf 7822338307344378200092) (lf 97318390292645) (lf 97318390292645)) (node (lf 48933972369477) (lf 8634085149367948017748) (lf 48933972369477) (lf 48933972369477)) (node (lf 3277083) (lf 891797393312579610) (lf 3277083) (lf 3277083))) (node (node (lf 12013756563) (lf 1053958870366240852) (lf 12013756563) (lf 12013756563)) (node (lf 4228309043) (lf 918828888829296684) (lf 4228309043) (lf 4228309043)) (node (lf 15101305037) (lf 666609718516678668) (lf 15101305037) (lf 15101305037)) (node (lf 3195211) (lf 1071975469710770214) (lf 3195211) (lf 3195211))) (node (node (lf 85232590831888008332066826) (lf 85772108333084) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13356277955) (lf 8265096207105371308084) (lf 13356277955) (lf 13356277955)) (node (lf 199018786078762) (lf 693629111553441800) (lf 199018786078762) (lf 199018786078762)) (lf 3449251))) (node (node (node (lf 4630814725) (lf 810742500255236140) (lf 4630814725) (lf 4630814725)) (node (lf 12282355879) (lf 10201530468) (lf 12282355879) (lf 12282355879)) (node (lf 8707854109071898132676) (lf 8265096210403906191418) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2105565) (lf 8191327223218675843084) (lf 2105565) (lf 2105565))) (node (node (lf 647199) (lf 963870384875814966) (lf 647199) (lf 647199)) (node (lf 4228243495) (lf 85768752807964) (lf 4228243495) (lf 4228243495)) (node (lf 48934106587207) (lf 1008923970986836054) (lf 48934106587207) (lf 48934106587207)) (node (lf 3211559) (lf 7969885237237047148570) (lf 3211559) (lf 3211559))) (node (node (lf 117110136283283) (lf 123151745499147) (lf 117110136283283) (lf 117110136283283)) (node (lf 20938407988) (lf 963864885774172204) (lf 20938407988) (lf 20938407988)) (node (lf 123710025162911) (lf 134701180551200) (lf 123710025162911) (lf 123710025162911)) (node (lf 3359063) (lf 7674728336952530599984) (lf 3359063) (lf 3359063))) (node (node (lf 10477894764999764770828) (lf 94568201519148) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 14295802051) (lf 1053941275965472820) (lf 14295802051) (lf 14295802051)) (node (lf 130307833036972) (lf 7453232278088559411208) (lf 130307833036972) (lf 130307833036972)) (lf 3473791))) (node (node (node (lf 1368199) (lf 94567060504620) (lf 1368199) (lf 1368199)) (node (lf 32438613270563) (lf 8633850931400998748188) (lf 32438613270563) (lf 32438613270563)) (node (lf 16040730831) (lf 102262635364410) (lf 16040730831) (lf 16040730831)) (node (lf 3260675) (lf 8191327227616722354196) (lf 3260675) (lf 3260675))) (node (node (lf 1695919) (lf 954865384644313146) (lf 1695919) (lf 1695919)) (node (lf 1450159) (lf 6862999537914772619308) (lf 1450159) (lf 1450159)) (node (lf 135804116066455) (lf 123153356161114) (lf 135804116066455) (lf 135804116066455)) (node (lf 3211569) (lf 972881979022753824) (lf 3211569) (lf 3211569))) (node (node (lf 7822230220957885309060) (lf 123152819290123) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1126004372998078634) (lf 94566053888044) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 123710025179345) (lf 138004682555430) (lf 123710025179345) (lf 123710025179345)) (node (lf 3539297) (lf 8191291228506517274698) (lf 3539297) (lf 3539297))) (node (node (lf 6375612447) (lf 963870386016665654) (lf 6375612447) (lf 6375612447)) (node (lf 1630405) (lf 98964100481076) (lf 1630405) (lf 1630405)) (node (lf 679987) (lf 5682263784414951669772) (lf 679987) (lf 679987)) (lf 112160387719244)))) (node (node (node (node (lf 286739) (lf 128653062135914) (lf 286739) (lf 286739)) (node (lf 1297089471455658000) (lf 963886878691082324) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 99740291179273090748661770) (lf 963870381855916086) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 958565) (lf 7453160222693544607756) (lf 958565) (lf 958565))) (node (node (lf 1269899) (lf 963869285364187188) (lf 1269899) (lf 1269899)) (node (lf 1417261) (lf 819740900799725596) (lf 1417261) (lf 1417261)) (node (lf 1008921229322190992) (lf 963886874530332756) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3293455) (lf 7453340372176197894166) (lf 3293455) (lf 3293455))) (node (node (lf 1204243) (lf 963886877818667092) (lf 1204243) (lf 1204243)) (node (lf 3557187605) (lf 7822257251347178405932) (lf 3557187605) (lf 3557187605)) (node (lf 123709622493337) (lf 8053981284) (lf 123709622493337) (lf 123709622493337)) (node (lf 3309887) (lf 1071978768111484964) (lf 3309887) (lf 3309887))) (node (node (lf 119307280490633) (lf 128650377510923) (lf 119307280490633) (lf 119307280490633)) (node (lf 12819292319) (lf 837768494254080052) (lf 12819292319) (lf 12819292319)) (node (lf 1603345245797105700) (lf 5460866824533992112136) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3441009))) (node (node (node (lf 1597587) (lf 85771235835932) (lf 1597587) (lf 1597587)) (node (lf 10773132750418740527108) (lf 10201366618) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1495239061920104460) (lf 100062404050998) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16577650871) (lf 7969741114352389636108) (lf 16577650871) (lf 16577650871))) (node (node (lf 7526974222789667537028) (lf 1053941277911760948) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 130303739076749) (lf 918820093407363100) (lf 130303739076749) (lf 130303739076749)) (node (lf 12544308436063486623764) (lf 1053958868151599188) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3490077) (lf 7453223280784909303834) (lf 3490077) (lf 3490077))) (node (node (lf 29139004465171) (lf 116556286296075) (lf 29139004465171) (lf 29139004465171)) (node (lf 34638307581975) (lf 954857685043019820) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832738461) (lf 1103503963892465676) (lf 14832738461) (lf 14832738461)) (node (lf 3391821) (lf 7453340383171314171946) (lf 3391821) (lf 3391821))) (node (node (lf 102814874558611) (lf 810742501127651372) (lf 102814874558611) (lf 102814874558611)) (node (lf 13624729795) (lf 954862084565925940) (lf 13624729795) (lf 13624729795)) (node (lf 131407411962059) (lf 7453178234893030866952) (lf 131407411962059) (lf 131407411962059)) (lf 3219847))) (node (node (node (lf 10000375941) (lf 918828887084204043) (lf 10000375941) (lf 10000375941)) (node (lf 1368229) (lf 128653061980266) (lf 1368229) (lf 1368229)) (node (lf 8707854107422429315212) (lf 963872581684478010) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1153058959936815324) (lf 7453178241490100633620) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 1187975) (lf 1008906381418037302) (lf 1187975) (lf 1187975)) (node (lf 12819243183) (lf 8634085118581622439964) (lf 12819243183) (lf 12819243183)) (node (lf 52232641470535) (lf 1008923972329013334) (lf 52232641470535) (lf 52232641470535)) (node (lf 3162411) (lf 1071967772323954714) (lf 3162411) (lf 3162411))) (node (node (lf 99516071190661) (lf 128649974726667) (lf 99516071190661) (lf 99516071190661)) (node (lf 1531963) (lf 1053936877918961708) (lf 1531963) (lf 1531963)) (node (lf 123160269275294) (lf 134704133701664) (lf 123160269275294) (lf 123160269275294)) (node (lf 3359067) (lf 8191264192615101841456) (lf 3359067) (lf 3359067))) (node (node (lf 10478020867438799912972) (lf 954862087250280500) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 14295801989) (lf 1008905279423381556) (lf 14295801989) (lf 14295801989)) (node (lf 131407344681134) (lf 7453340364479616499720) (lf 131407344681134) (lf 131407344681134)) (lf 85772108652572))) (node (node (node (lf 1188959098322862084) (lf 94567328956460) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 90067113590792198824411146) (lf 6862999529118679597084) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966972615) (lf 954875279242330188) (lf 14966972615) (lf 14966972615)) (node (lf 3482023) (lf 7453178242589612261398) (lf 3482023) (lf 3482023))) (node (node (lf 2214731789) (lf 102263910334522) (lf 2214731789) (lf 2214731789)) (node (lf 1466419) (lf 810742496966901804) (lf 1466419) (lf 1466419)) (node (lf 9076770979996205891734) (lf 128649974825050) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3391797) (lf 936859778536783904) (lf 3391797) (lf 3391797))) (node (node (lf 84023517546408279781031942) (lf 6845923339) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4094124085) (lf 6863008549512073887796) (lf 4094124085) (lf 4094124085)) (node (lf 1153045214564942040) (lf 138004682637360) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3457381) (lf 1071978770661621834) (lf 3457381) (lf 3457381))) (node (node (lf 4228112407) (lf 100065759510582) (lf 4228112407) (lf 4228112407)) (node (lf 14027382921) (lf 8633913996089433210934) (lf 14027382921) (lf 14027382921)) (node (lf 2007267) (lf 6272559594774731063308) (lf 2007267) (lf 2007267)) (lf 117657945825366)))) (node (node (node (node (lf 1138821) (lf 10201530379) (lf 1138821) (lf 1138821)) (node (lf 2886000675) (lf 116558433927252) (lf 2886000675) (lf 2886000675)) (node (lf 129206375243971) (lf 8634040096878999814198) (lf 129206375243971) (lf 129206375243971)) (node (lf 2007221) (lf 1071939184081682444) (lf 2007221) (lf 2007221))) (node (node (lf 42334217805837) (lf 98965375369268) (lf 42334217805837) (lf 42334217805837)) (node (lf 33538124898341) (lf 819740902141902876) (lf 33538124898341) (lf 33538124898341)) (node (lf 6107619411) (lf 8634040113371674230868) (lf 6107619411) (lf 6107619411)) (node (lf 3162391) (lf 7453367393773962166294) (lf 3162391) (lf 3162391))) (node (node (lf 5570256915) (lf 1008922874092453972) (lf 5570256915) (lf 5570256915)) (node (lf 33538661720085) (lf 837764095402262572) (lf 33538661720085) (lf 33538661720085)) (node (lf 52232909840411) (lf 16846274677) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195205) (lf 7969849215037097885734) (lf 3195205) (lf 3195205))) (node (node (lf 972861642219094152) (lf 9329115248) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 17181425840) (lf 8265060178308352278580) (lf 17181425840) (lf 17181425840)) (node (lf 65427854647335) (lf 675614713043927048) (lf 65427854647335) (lf 65427854647335)) (lf 3359091))) (node (node (node (lf 872488965) (lf 1008892087766876188) (lf 872488965) (lf 872488965)) (node (lf 12148121765) (lf 123155503677536) (lf 12148121765) (lf 12148121765)) (node (lf 114912724082829) (lf 1053942375477198902) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056427) (lf 7453277316283856453644) (lf 2056427) (lf 2056427))) (node (node (lf 139275) (lf 98964099989511) (lf 139275) (lf 139275)) (node (lf 1062944631225090188) (lf 954848889755303964) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 117112149942421) (lf 116556286443604) (lf 117112149942421) (lf 117112149942421)) (node (lf 3244321) (lf 8191120065332397817882) (lf 3244321) (lf 3244321))) (node (node (lf 46732801187861) (lf 1008923973604081750) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802505322647) (lf 8634031084182186917932) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510338139) (lf 1130514567211335702) (lf 6510338139) (lf 6510338139)) (node (lf 3178833) (lf 7674755355251759988778) (lf 3178833) (lf 3178833))) (node (node (lf 837756402512576650) (lf 954857689203769388) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 15235375299) (lf 963869283015376948) (lf 15235375299) (lf 15235375299)) (node (lf 9224444023324234498250) (lf 747672307484590088) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3441021))) (node (node (node (lf 13221666949) (lf 963864887586111532) (lf 13221666949) (lf 13221666949)) (node (lf 11879620745) (lf 6862963500321660567580) (lf 11879620745) (lf 11879620745)) (node (lf 5436465223) (lf 102262635184186) (lf 5436465223) (lf 5436465223)) (node (lf 25636356158) (lf 7453232284685629177876) (lf 25636356158) (lf 25636356158))) (node (node (lf 1302667) (lf 100064618659894) (lf 1302667) (lf 1302667)) (node (lf 16040452267) (lf 85769960849436) (lf 16040452267) (lf 16040452267)) (node (lf 103367511432038939215151126) (lf 117655798054998) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3309867) (lf 891803990382395424) (lf 3309867) (lf 3309867))) (node (node (lf 117108525670533) (lf 9329115226) (lf 117108525670533) (lf 117108525670533)) (node (lf 11584834534455804051498) (lf 1008900881376870444) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 53332690018385) (lf 16846274592) (lf 53332690018385) (lf 53332690018385)) (node (lf 3490139) (lf 1071978768916791344) (lf 3490139) (lf 3490139))) (node (node (lf 120956816408724) (lf 98966247866420) (lf 120956816408724) (lf 120956816408724)) (node (lf 12027664488512300269574) (lf 98962892423220) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 202317723467824) (lf 7969885227341442498568) (lf 202317723467824) (lf 202317723467824)) (lf 98966248153140))) (node (node (node (lf 10268778629) (lf 94567329038380) (lf 10268778629) (lf 10268778629)) (node (lf 129204361732267) (lf 810733700873879580) (lf 129204361732267) (lf 129204361732267)) (node (lf 1712209) (lf 963882478497087564) (lf 1712209) (lf 1712209)) (node (lf 3227913) (lf 855766396733489174) (lf 3227913) (lf 3227913))) (node (node (lf 3288473609) (lf 102263642062906) (lf 3288473609) (lf 3288473609)) (node (lf 12282405043) (lf 8633886968994110799916) (lf 12282405043) (lf 12282405043)) (node (lf 53332287348821) (lf 123152148234336) (lf 53332287348821) (lf 53332287348821)) (node (lf 3178809) (lf 130855843004448) (lf 3178809) (lf 3178809))) (node (node (lf 118208171548823) (lf 9329049700) (lf 118208171548823) (lf 118208171548823)) (node (lf 4094074909) (lf 819754094268170292) (lf 4094074909) (lf 4094074909)) (node (lf 1859683) (lf 1103503967784779846) (lf 1859683) (lf 1859683)) (lf 3408231)) (node (node (lf 12819095707) (lf 954865385785163834) (lf 12819095707) (lf 12819095707)) (node (lf 1777861) (lf 918834386253217846) (lf 1777861) (lf 1777861)) (node (lf 2023651) (lf 7305577262904345001996) (lf 2023651) (lf 2023651)) (lf 123155503644679)))) (node (node (node (node (lf 1138823) (lf 810733704162213916) (lf 1138823) (lf 1138823)) (node (lf 11476983971) (lf 117657945456726) (lf 11476983971) (lf 11476983971)) (node (lf 1053954476615417994) (lf 1053942375477100598) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 8121147479) (lf 7969687071156861091852) (lf 8121147479) (lf 8121147479))) (node (node (lf 95118293082253) (lf 1008905281906409524) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941055082509) (lf 837755299443458076) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916691) (lf 116554944168020) (lf 14295916691) (lf 14295916691)) (node (lf 3293463) (lf 1071967772055519254) (lf 3293463) (lf 3293463))) (node (node (lf 14161191059) (lf 116555078336519) (lf 14161191059) (lf 14161191059)) (node (lf 134152566751380) (lf 837764096744439852) (lf 134152566751380) (lf 134152566751380)) (node (lf 1558297154224209946) (lf 1103500665089097736) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3260743) (lf 8191246172719034187814) (lf 3260743) (lf 3260743))) (node (node (lf 32437539397651) (lf 837755302798901276) (lf 32437539397651) (lf 32437539397651)) (node (lf 1597507) (lf 918833287546896436) (lf 1597507) (lf 1597507)) (node (lf 1612353544697462822) (lf 7305586267904576503816) (lf 1612353544697462822) (lf 1612353544697462822)) (lf 3252619))) (node (node (node (lf 1409392645) (lf 85768752300043) (lf 1409392645) (lf 1409392645)) (node (lf 1368103) (lf 123155503841376) (lf 1368103) (lf 1368103)) (node (lf 114912724033677) (lf 7896125300132025040954) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056429) (lf 7969849200743446724620) (lf 2056429) (lf 2056429))) (node (node (lf 647185) (lf 837769595577647158) (lf 647185) (lf 647185)) (node (lf 3288719399) (lf 963856088875843612) (lf 3288719399) (lf 3288719399)) (node (lf 9002984002601856041108) (lf 117654455795798) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3195173) (lf 8191210137324945391642) (lf 3195173) (lf 3195173))) (node (node (lf 99516071190675) (lf 117657073123414) (lf 99516071190675) (lf 99516071190675)) (node (lf 1107989974220161174) (lf 8265105209906579554348) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6376087639) (lf 1103492969715548186) (lf 6376087639) (lf 6376087639)) (node (lf 3391829) (lf 8191327239711350259754) (lf 3391829) (lf 3391829))) (node (node (lf 33537319477275) (lf 94568201355308) (lf 33537319477275) (lf 33537319477275)) (node (lf 55531042086981) (lf 963869284357554228) (lf 55531042086981) (lf 55531042086981)) (node (lf 9224444022773874507946) (lf 6125057697579801018376) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 3359103))) (node (node (node (lf 319495) (lf 94567328858156) (lf 319495) (lf 319495)) (node (lf 96768164659336) (lf 774704903854850076) (lf 96768164659336) (lf 96768164659336)) (node (lf 6375989319) (lf 102262635266106) (lf 6375989319) (lf 6375989319)) (node (lf 3195139) (lf 7453367392674450538516) (lf 3195139) (lf 3195139))) (node (node (lf 1433735) (lf 100064618741814) (lf 1433735) (lf 1433735)) (node (lf 1450033) (lf 1053928082228723740) (lf 1450033) (lf 1450033)) (node (lf 135804250415255) (lf 117655798153302) (lf 135804250415255) (lf 135804250415255)) (node (lf 3506477) (lf 909820588183601184) (lf 3506477) (lf 3506477))) (node (node (lf 7822122132367603810436) (lf 123154362843232) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 105015911276715) (lf 94564845912108) (lf 105015911276715) (lf 105015911276715)) (node (lf 1585320401457315920) (lf 134706147655716) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3408225) (lf 8191264200311683235902) (lf 3408225) (lf 3408225))) (node (node (lf 1302559) (lf 98966248030260) (lf 1302559) (lf 1302559)) (node (lf 14430101703) (lf 98963563528244) (lf 14430101703) (lf 14430101703)) (node (lf 974931) (lf 1071971069650927624) (lf 974931) (lf 974931)) (lf 100065759813686))) (node (node (node (lf 1187977) (lf 819754097556504628) (lf 1187977) (lf 1187977)) (node (lf 129205167055019) (lf 8633886960198017777692) (lf 129205167055019) (lf 129205167055019)) (node (lf 12396644407632502292496) (lf 1008918474234003532) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3178765) (lf 130851950297110) (lf 3178765) (lf 3178765))) (node (node (lf 5436219409) (lf 112159514984524) (lf 5436219409) (lf 5436219409)) (node (lf 12550856883) (lf 7822239236948668891180) (lf 12550856883) (lf 12550856883)) (node (lf 1549304248956297302) (lf 1053965465221382240) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 3359035) (lf 7453277329477995986980) (lf 3359035) (lf 3359035))) (node (node (lf 6715326495144419672198) (lf 9329115236) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4228341807) (lf 819754096281436212) (lf 4228341807) (lf 4228341807)) (node (lf 6778806307) (lf 138004682850378) (lf 6778806307) (lf 6778806307)) (lf 3391851)) (node (node (lf 14966841503) (lf 102264782766138) (lf 14966841503) (lf 14966841503)) (node (lf 1712265) (lf 7896161326730020814902) (lf 1712265) (lf 1712265)) (node (lf 2056403) (lf 8191020978444014092300) (lf 2056403) (lf 2056403)) (lf 10201366535))))))
set_option maxRecDepth 524288 in
private def p32217 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ff46a2820b1ada18e45898637169e09ac136885b10b24014044839108160c941998d8d1ace3fcc12086c70d92198433286a30e4e1a2c06580eb01d2355c07780f501fa3fdc6988d251b0a069c0248461002202c46bf842308190a2631e86390c0217d469c828907220d04129839c8b3f35e427984d316790a260db82d9071a359c1968b00836f082c0db8d6c850b1f043cb420b8c7218dc0488288836f06dc808900501120a146c6840b01a6036407382bb05b20b3c6b38d6f00be082a205c08900ca401431c8391064a0ccc6b3805f042e0b0c12086c50d92197433286e50d16167c6b7840b05c1167e80282ed1aae167c074845308ca032c07e8d848b3f355c320808d011e34c40ec8d45037a206a142c089036e019480890050c723fcc1428391064a0ccc6b3805f042e0b0c12086c90cca1a2c06580eb1aae03bc07e8d311b0a02347fe80e91a8a118428b8d7e881703ac0328d6f0cd203c407b8d851a6234940468049073f03a424080b0850b3fcc31b80d901ce0aec16c82cf1ffa359c6b78d4500be3fec28b866901e235fc20e8d85086e34c2114c10f022a2d7a0dbcd3900ba404480281b701a6036407382bb059e0b546b78d6d0112082a0dbc6711b1a34e480890050b3e18e431b86010bea0e44192834100ce09141428d6d036e351408a822d04520e7c2058d7f0bdb024c7cf440b8c6e102c43985ec84531a64330865f0d2e197433f81150112017411480350026084c6b0805500a209346998d311a4a03b40e08098845b01740b5422980ba1a5c34c865d0cc21bdc32f86bd047a0d1c1168d610452004a35ec309068d08b611e8347045a35822f6cd450c7218dc20583a5080e2c6c6bc8b29034211bc5338fbf01d106de02e86390c0217b404781b70032043c08d8d33063e08f40b58d610d2e0c5432e86f7068d19c669c805d2022401431c86010bda14fc338808b0a2e351404781b7200e0064016810f023635b4699901307220c940b7831f0d2e08f432e8d610d7a084c18a8043045d404e047900501a6039c15d8d17859e35bc105c20b1aad2c4633586cc8ce314dc29f85312022167c68b86410c7a18e431b85ff0bea35fc0498faf200e13cc6b68b3f16222d142bd85a50efa19c43d890131a8a06dc017842108c215c2809c3510c754046320863d0c6e17fc2fa80d101ae03940ff81fb03ee36346a28d570a7e14dc28b8ff71afe3ebc20e84f314ba2cfc0ec84370ae1403e16c8340a01b1f0c3bfc7b50efd402e07e8204a0131b34065866b0d1d3ff631c8ffca00f18e431b828985aa0a22802cd572007077c31c81e103c6351469c9001811e3ff27ffc21704813ff609081b69ff70b8406586e51fe31eb434346698c6e03fc17086e50cba1a1c065845508ae3fc2105c63901f60b8437286eb0cba19a434386b901963fcc6c6854f0aaa082c0dc8ff7036635127fccd451aae3fdc7f980870c8218e431b8517169e2c4c1358a5f034e07640eb86a30d4e013c05886610cd2108c3448729081a032c1d180fd1ae610fc6c24ff7837206ec0de8d331a623fd602780ac9fe718dc22f845d1fe335e47d78d7e9fdf18e406e80df07213fb60688feb81a60e427f4c7c70f231754337c66f0f213e4e30d86531b0f3df431a4b5f9a8a21ae31c866d811e06da2cfcf930cda167c435466d8cda26fa435c6010bea0d02336cf9316c60dec30d86530f7e19c43d08fe91b0e18e458b8b4d10d619042ff85ed03f605e40b88b41036e13e46a28b33034212f40a68a628b3f3e4c5b1837b0c36194c3df86710f423fa43e2866d0ef208fc1998feb07aa167c5af4feb9a72361c2ff85f509de35e42668b409fd3186c27a86349f273e4c5b14fe78f86194a7c9c86b0c722c5c582837b0c4e194c3df86710f623f9431c863705120e446b681f71a8a0d447c94fe5859e3f8e31e839c9fc318541e5852b09753efe2978fbe9fbf0bb41ce4fdd80fa06627edc17906813f660508450839306840e44fd78c361952377c7b50ddd3f560a58fd38c2e0bdc18f4fd18a1613ba7e7c6270ca93f362af873f0f6a1d7a7e5c14d03ad3e8630a849b0a0a14b40a684bc8de318ec7d086f08f371e6c2f447418f4e1d023a7c74f0f821aaa7e4c7570eca1c1a7e3c73d1f8b1f043a747478f821d1a7e1c63906d20dac18282869f831e9c3784fbf814207622fec5fd0bde3e3a7dec2d505053eee16982868e2b0f0c00987150f5a196a7dcc6510ba61efc3e0878a9f6f18d47dac55f0f4a1e9c3b04fb3843608641b64fb186d20db4048821905aa0a1a278c3af09e13ebe0498469075e108218ec61706390db631c836c9f5b034406a854e9f571e2434e4fa985f20c727d3c0db01c200ca7d2c60f0b263e8e31d876d1f431e9c3db421d843608743044f9f88d610827cec47301d13e6e293844c9f3317dc30184ec8ac714dc2b14f978232057a2b4c52708a1159616885d089e3024c234841a89d713c42fc84ea8a9b15a42b2864e8a93153407285489f2b11942a74f938c1a18ea7c8c5ff0be23e3e297864e9f1b146c7c5c63b0e9e3e263e087b09f0f1e8c3b5c7b50ed53e1631d86dd0f261ee27c1c5410ca13e0620485209eff121424680e89efb1e84654c7c10f7d326664c8ca909f2333264cc4fb09fa32627bdc49d093e00ca7bcc21f05a609227bbc533092e146a31ac60d0c69) (ReplayFast.packedGroup 6 0x18e41b341b1811e06c20dac08f03693ea630b8fa89ef3019c7bc505f84b63be27cfc2dd1f3d406615e80890cb9359e0f08d6680db406403650398aba40e282ec5850065359e07b81bb2032359a36ec7930db919a602d8668a0b71a8c102502f81ee359a808c5c505651d6e08781190d6a1b5e36b81bd037637e236bce230382394a342c08906a609cc36b875b0d0a1ad400180988dcf0ca436446b5811207ac1a9901103491a8e04486b90d6a1e243d786d50d4640ba368c6e70da1404e0f590172026081282cc2112047096c77d4d178112040435b86d3040a09c40dc828f1a2d405e0f5805f065e405a03ac0f700e90f8603483e08e171a6c385501184e61a9e80886a68e1f1d6c387440b81ee102a364c2c700be07ac3649022a0af191c1cb505583d2414e196840a8e5714e459e46a18e221caa0b5c7ad0d410446088816aa0a300bc1e9468d823213ba105c20b04e5032e34680caa03f017c80f504f8a2615d2826c10b08c603a2825c10b2093119407446c98d921c2a34cc05b0d31411e0448d6c8b97039c2e55045a0260832661cce50a72330a821c05b00da00141204fff85863ffa820c10b207d1c6e38d87278f5e1c9a81fc091059603a220ec09308391bb606586ed02d940f61998390a077141c2ba44218126108281cc0751ade0832818c1eb010e40c281bc55508fd40d62328552a0670cbc2055031822a0cbc6b6502f84e6003c0d2502d891203a2815c3250721027601b809ca05319dc36946918d22032a334c6690da5409e33b87388d0f1a1c065500980b601d2267c4cf1ac1090e8048242a04b0b7c1cd47998f6a1e642f44b5f80b62d7a811c353070918fe31f807496bf00ec03646cd81ea0afc205406f80b601ba038c05b00e1102e02d8b5f0eb61b34120800f000a102a5afc05b0cf61a7c5af470d8f121c32810c55b0ccb032c332820ca03f04540f4808906a60cbc0d290170d361a9280ec06503fa136c0c0501b84320ad2391c7110e451a2634480caa03335bc10246838cee1a0a80bc11502d5405624b85330a3909be044826e8e031ed438050138d361ada808c7890da9401e36b875b0d0934c60468103055634c2802c63b0f461ed43d950038f861d463da87508f4b1e9c3d2468f8d1e032a7fec37b07311d2e3a587650f911cfe3da873e804718dc0118ff28d931e7c3648ffe9ff3189429c86549fcb18e47f28ff783ee0e42038c03d00e13fd612c83969fe718f41cc40239fc60b9c2e580229fe30bd41be83588f7f1f043df8fd69fdf2d4c29f8b489f3f119c0744f8988e6153a6c6c1011a2d19c608d86709b0b034406b8ff49aff09c4105c0cb04161b42367c7ad0d9d35e62b384ee9ae71e7c3644d6f8d6e19de3cf86769acf017c6b34d6d80ba032c376816e8dff1f0437f46e581ca0e4232ec2710d9e19743724d67807201b2340c7af0d0135862f4863b1f121e5a6abcd390ca935163068fd71a7318ec7c487be9a6732a43b442858bd20a143b44d3180a202b2692c7af0da1314e02f8c529a2f023402480ac8d171a2c065471d8f3e1c72390c6cd0eb61c82629c21704852d7e036800302d521ce04c82e10d021b9e3d786e690b3024c23080e88d8b1b14065469b8f3e1a6a376c69b0f3e1a2a362c68d1f5605aa335c66b0dd91af637b86978f5a1a5a34cc06d0c7f032c7f88672836f1e2435340238c7e18e431b81b70d32023435e802305b21b14159821f05191b1617481b68cc306e41024023a00a06dc01182e91add008e35e8d670d3202340db828f0c7e18e431b82df05660b54146802d0ce2351404380230d8a03ec6ab40238c720b5431b8699011a0a34011866108a63fcc07481ff1b191b1615f805f1ff50a2614486c48e5307a40b546e58dca0b8238cc7ad0d891af634c81b705563f8a34ec7af0d451a660db82e90c7e18e431b82b50572024416a8219051919860db82eb1fc509963d687188453032c351820b8f5e1a220dbc1b7041635b40448d57200608a406880d703fe07ec0fb8d8d1a7235147f9869d022a099407780f501fa34c46928d85009202c42118437087e35fc6b985170746069c20686a70f121ca2132c11500ba022431c86370cc2032c1318265034a314c35085370cba1acc1034661822a0174330439f81120af407d88588453355c31e82290d7a0e72114c20b1ada1a6411483331ace0b0c10b805f064a355c801839f01d621ca1cfc20b1ada1a6411483331ace0b0c10b83251aae400c1cf8b1380be21ce120820510d71b143d686b290b703a42298859840a032c332cff10d650e7e6ab866501de03d407e80fb1a6234946c28d6f011a0124167839e84531a641928d57200618f430085f51a7201741a0839d045205ac34b865d0d661af410280f504a2349235ec1b90d7a351434e81bd020634c235ec6390367023c0d9469d9fee06f40468d308d3318f431c869587220b3c1ce46658c0217d4032806706823fba330c6870d121a2c32e86610cca1acc351869b040e069c299816c8ce307dc43546698cca19dc03a459f8d3a1e24365440b82d601b434b82898f5a19ca136c7af0d2906de0db826d10be2164802820b1ada18dc2ff85f501a207fc0fd81f71b1a34e46a281151ff235fc7d7859e84db082c6b68639036e2c4c31b8b4f04d6217c42c9005011209b406980e71a2d09b60db885f0512)) (q (ReplayFast.packedGroup 6 0x114c1968e6f03f603a416e8ece9b873aa4026c79f072a41dc6e180fb0112078415f805f009a364480486731c8a1a1a026d07b03f6085c07d907903c2013472a81b90dae06248494e5580be0e7c722c45320be39126e1d0770f3e0e547408dc303c203ec10b80891caa19741478e9f01a603447834e5f9cbe4022783c0fb2012085c15f90909d3f013c07d8e65815a06e48354d6f8aba40246b782069cbf03ec04482bf00be41ba72ad08703c203ec10b8089057e017c8368d670cba392c72a828f00ca014472f81051cc241bc84e4e5f811a02b405881b9073e4194732803d087e397a6e1c0fb10e6370c02882170112197414781e11e0e06e405680d51d3d424e08c817f02ba0c94184907da0fa3ffa790c6fd0d953c1e02f839f08a63a7e82f8ddc9d0341dc3cf8395214e425485480490202078402f8f071e42062414782911d023634058839f0296114c74f82dd21261732854d06d0f3d1536221854ca14f41dc3cf81b91b1a0a3c79050a5865a1ca204cc2990131428e17983568f3f3ac43cf8f10a1433eac009509ba136115c0348f48888304140e98441015d427e37f879ca13b03ac80450938b82424a84dc4591ea207fc7a7509989a605ba7a8c45301d20b747a8509788a603a416e8f3c9e0f078410b805f07fe3c1a82fc2dd0ba13c1e024806320be0a3c14880ad03723c24783839e9e1302b40e980b1011a3c24223908b8c8a0e72784c3c507963c2484581629e13050c11a80329e0f3c2422b83f31e0d425683b80fb0f3e085c81c4f2181f63c8282fc0fb203115362a6854e9edb15747b64e6588a6398422c8e631cca07fc82f50938b7a161c11e43a7874e0f82847c28f016141de83b879f211e0e52848c6730e321b3c1208273064a0d3c1c8508f81ee423c8368e7b03f6085c07b82bd201219cc3678273069e3bd416e8390a11f0c948448ffea11b13141f046a7834a1a9c1394fb19f6202b2845c02d04794226588867b2011421e07b82bd052240a283bcdbb20ee03fc1ff8eeea10b110c0585083a0da3a72840c5c3056541fe0fd811902fd41f636586fd068d41ee8368e0ea0f30224439865d052a38a283bc87304b63b5283ad06d1cf540e60248101011240e432e50738b82193a838cfa30b2141b61968fff0b3e1ca282fc2dd01d13c8610b901896273f1429a851a8f3f3b6407d8b131b8e1e7c02d80fb03c20af404488731df2014482f828f20da06e405681051e424024837c6730cf219ec34386b90cd6083423d82e2a0db03ec835c20520d31adc833c6772011417e15e808905c2197437480050f5d41660f081bb00724192826c105087e02c2814c213007609c4814806e8f3f38b40de8295057a02243cf80050cb9401e2e182b4813301041098099200e09c2589cb131db140e614790319b1a3ec6058852f03ad2c4e07d905f10e7022414882130cb90eb61d683ab0c110abe02882af088a02c23e0c213062a09c411786c10da51ef63d987630abd1eee15f80f100820a7c3cf47b98e6a1eca1a1c34304e11ede6b98ffe8f6b0604317833c8e1b1c3413947b181f607843d8828f1b1a06e412d82bf1df608443d647b1857e0b843748d7320b209021a1c6d31ae6090219dc33b0bf60d0a386c6d50e1a0e123d7c67700dd01d602d80748f5b03ec58947a780b640e232ec2bd0cb91a1616286848f3f0214439424380be090a35ac2c50d691e6e07c847e8f270b1c81847898c723ec2088c1e302211e0e034904c8d9b078c366409d810a0272039c05b00e516463078590834b021c0d2424180be0902138c08904e1069e04381a68357021c0d543d980c20f6204cc0850131103e045840e87af01841eb41a9810e06a20b7c05d02dd05b602e816c881b022c206409b810a026a216c47d08590c6630983188967184425944b18c2212c2257c611095d09ce04482728823022c20844ad8c2212b22c9c60f0b251636307858c8b1f183c2c747798f4e1e6a3b6c7a70ef11d263d387488ecb1e9c3b6474d8f6a1ec2397c7b50e5d1ab63da86ac8cc71e7c33147258f3e1d3237dc79f0df51b063cf86c08d0f1eb4343465b8f5a196a389c7ad0e491c2638987088deb1c4c37a46e18e261b82358c7130d611d8e3b287628eaf1d943ab47458eca1d1239ac7650e691abe3b286ae8efb1e4c3c1477b8f261dea399c7930e651dbe3c9876e8ccf1f0433347758f821df239dc7c10ee91c46388873a8dfb1e2437e46b98f121ae232fc7af0cbd1c5e3d787168d7f1ebc35f463b8f7a18ea3d9c7bb0c751ec63d9863a8f3b1ec431d47978f7218ea371c7b70c7517a63ce85e88ccf1e5c2f442c98dc60b22009c6670025198e33180128cbf197c009465b8cb6004a832c0f500db016c036506386a607ac16283849fff017c7ff4729822a017439450618a5a3f2a7ddc0911f753ef60488fbc8837024c20d40b5811a02d2058c08d01610c8630b8320883f024c20f45b98c6e16e2124c06704910a36048828c85070244141428781220a1a145c09105150da631c8368897b185425e45bd8c6e16f20bfc06502fd06160328184830f01940c340af811a02ba056c08d015902ce04680b2830701940c1418180ca0602261c615098512fe30a84be8977185425d44c18c2a13022ddc6370b7516fe31b85be8b6f18dc2db431f8c2e0c7a191c61706450dae31c836a86cf) (ReplayFast.packedGroup 6 0x41ec21f847a83530b3c04681030586017c04490090ce61a1c2298041042e1b3c138828f0cf21ae434b847b0a6a41640d445358206013c33080ac88f7415473d404180ca07ec074403580060104026806d006a3aec70e803700de19cc155c7191b2900d675d803503ca3aa201acebb1d52040c161821706523ffc36386cb1622349435c867b04e20814037828f037200d40564041800601b4161808900be013402081030216359c1558e3d1dc63d6c01b81bd20da41646b7806f1d1e39747ae86730232062c80e868708b23d7a23cc037085601bc341809a868707f40bf40419ace0134036804100050abe2e085bc808301043738e3d087e3b8a020c2c305563b8c82c8e5d009e010473242ab8586085c1a9866904e5010614782ab20523c0a001c06d009a000c020829b84ba36ba020c2cf0082034408381031b2236ec0de81e10535010612e8dbb20da36840fd8065059e01046c881bd03c207ec14dc2c308f608141a786b71ae6045e8158ffe8083078416182170112017c046811701d201046b241a9a14a392a08bc2c30112017c42d409983c207a473d4041851e114c6bf400380da0b0c10b808900be013402081070206042c6d78dcf1b7636446b38dd906a606f435186a704e621cc10380031a4a19fc344847901350106036804d01323aec6d78ea903ca06a470e81171cde010419482050f6e1ada020c2170372070c727804b0232062412b815d1d5e0c241948041053208bc1a386fd0d85045e19781a91c3a045c161821705320d0a0d4cea903ca0b0c10b83290f6e345a08bc2571d5d026603682c3042e022402f804d055e359c29a80991a36373c6dd83530d6a1a143518273022e0a6c10386d51a4a06dc344879d162606a204cc2c301323504161809904ae1eec76a4535812a0b0c10b81b9037a1b5c6dd8ee300960d4c13986d30d361b0480b8e7b0eb6062412b815d1daa0c240208299045d0abe03682c3042e022402f804d055e359c0cf8dcf1b2236ec1a9901f011a1a8c1398da1040e1b546928065036e1a240d484530a6a376c0fe80e905a237726a0c2571e050abe026806d0586085c044805f055e359c6a08dcf06a609cc692868908a617446ee4d418586085c6c68d409b2b0ca47ff4d8d83720ba46c642af83720abc0364d6783d607847714d65837236340568dbb009e06ec6ca42af809a0b0c10b82e5055e350671e870d86a607ac194870c855f36343738dce80db3ac40cf8dc7055e38b476c81e11a8203b401b806c9ac703b401b806e9a8306f476c42af809a040c0cf8dc71d6235947888d631db203d46a08d671e2a373401d803d00723be478d8e571a62074e15781d30f3d37360f090649b8714ac3274d6790e619cc0378003000a1ad2439c353058a05ac3678873001e09ca6a0c103037206ec72b804f05d202b2439c35303d606923e0c6d30cee01ca3ddc2c506a611ea3d8c38b01d11ebe16781ff20951e9e0ff813a8f3f0e4c32746e982be059c08e831c8d77140c24d8fe08cd7157423f447b83c2416a1cfc3a107ad00fe01f847a833f0974026c04d1d723cac7898395033e37348368e8d1dc207841cf843f1c6d19763399008873f023407a81e103f6019404382c300be402433987190d0e3ffc1928f51020a3d2c82c839f1cb6153608c818684db07ec0328f9e833f01347708f2b072a067c07e854c833f3c4c75c8ee1033e38dc0de82c304d9067e046810104b607847898217010e0b0c02f8eff07f60ffc20083f31e8a3d2c7a68f49008e157484d83a10d121a1c692865f0d6609cc0cf82068a9b0ffc7a5447b85321f021cfc45708b23d242718f4e84db026412d8efe8273010c18a8138809b1e7c0268eb5072a3b7c0f0826d1b960e7c719843f806e06f4832439f80be0afc04380fb03c241547448d671cb210fc79b80f1073d10fe08c87a71e72062c80e8f3b08b240821cfc0fb020a0e7c0dc820520ca1aec01e866b1e660b8421f908e873f041405680af051e10fc1708f330dd200f43d7426d9dbe3ad413681bd0f76408a171d09f06ad09b613687b11c6509b67198101011a0afc13690a51d1207ec03181e101f6021c02f8325073e0624171439f820202340fd806303c2021c0bf811905c739640dd82050d66425c343426d83c203ec34f86970cd61acc1708205051e06e40de8d8d1c6508c6239905e84070cdc198860882770b747ce40f1810e017c01a804f00a2014c0378e591df63ccc33a811304220c5413686bf0cbe04ec1de8230809b1e7c10b804d052a03c480c404d8f3e013470e821701120e546e180fb10e61974757828f00a20b8c0ef80c703c6079c7378ecd073e36bc23d854d020a3b2472281b9040602d42119009204e11fa2a6cd3f1a8202b405881b91c8a3b24232854c9c8b0464722818b1d961574834820e9c8b05fc80e83251d963ffc2ae86cb0d72083a23dc2e303be085c07d80890cba0a3c4398eaf057e393c81786730e321b3c7ff8273064a0d3c7f580511f610e7e03288731d5e0144044865d051e0404058903903123c2424084870a9d0b8e07d88731d5e014410b80890cba0a3c1cf8daf05c6393c74f81051cbe3b22171c0fb057e017c01c902f20ca19cc33c867b03721a1c35c866b015a0834171810508f63b221cfc21701f6022432e828f011a0afc02f8063020236340dc839f0f5a))) (q (q (ReplayFast.packedGroup 6 0x130c25e83bb07961b2c4808d358eaa1ccc218442d885a34b63d1875a9a3b14dc2b0496f885a1e8c30d863512de240427a84fd12c2149c24389858cb215d24b7c96f010e022c04283bf08621cb47e28d2c907f022c04284bf077610c2349c2f906d910b63a88087011610b43498d1d12c110b64c287510e5e071c0458d3712c234d449186cb09820eec216883e9a7b1cfc3b5858d0bc612b269bc96f0ea21dac0e38087011634d449186cb098212f41dd85010b1a25042f1894b0a7e148a69ac751010e022c696c2ad1295345e17c832093030be418f48f38c5e0cfa454c49b097d21ce040819a90db126c25e485b8a1a12ea41fc3cb120120263178179067d071e4a581c712c204b44368873101220fc1bb8373115223cc30b86590c72193c29385250d2624044918753092a1d0425883bf12dd2026439886d1296071c4b0812d010e022c294880911520dbc47986390cb2193c30a892312de0ab424a885b0ea613d43a085750962121c1df890090e7252c096860d010e022c0428d1690db252c0e38961025a1834043808b010a2614439886d1302345e3ce87b31f8a1abc15681cd1a6a248a4c0c37906ea20fc40488a890e71934322861b010e022c04485c3130216a43c087850efe1e943ab878d10e6147a404c14b1011314e30b864e91b309f41b648738a62174c31a847709ea15aa3b3c873095d1ab632c8398838f04b40e38c531245158e28584ec838f071c2b1849b0d96252c4a087510a6e13ec355c75f0abd158e0e3812d010e022c04285631a5a20fc404815311520ddc0e686ab0d623f143b386ad0ab2147c4a546ad8abe0d14298853911b22504353c62f02f214142764563838e04b404380851a6e1ac43b385631295071e096860d010e021468b89230d4e13ec2ae894110123e840a9883f1152071c1bb870c8d4f345c491861b0c6a1e8c35686a71a6934de0e38d35907e34b60a688088d4f04b40438085039a0ddc3534d1d9296346e29b851e8d97021c04584910d95345e0968c5389fa216c4a54b138c3621ce3a287ab0c69216e043808b055a1f0624a87bb8ea61ede3a084ae8eb7186c31a470d8d6218ea373c2371f511b5e11b81168dab1dd43ce46d388ee157a367c5eb0c9d1b2e290894a8d87053425e46c1826e073235ac6e105451a9e404815311511a8e286856a8d27021c045852512960ab4491468584fa16e233fc79d05e61bfc1ae467ba00a18d2334c27d06cd198639987548cbb0be41b3465b85e60d722cfc219050d160e0458085088115ce0458089076515b631a87a50f0112661748396888311f421743b38af616aa1d8c6590c9d0ab624a852085370b541b18ff6851314bc7df80e9011a0762138c053015d082e0d98ebe81ef03e407680f71c71081e160838483a700f40d4c0f700dd067e29481dc8273012405740b78b8a113a04cc51300db15cc323856c809b07bc197822c8087161c82e403f87660ec4304403581120b141a9820a8007000c01a819f1b9603d476f4039865e405c2cf8240806b000c01a80f51d52000c01a80ed01ea388c001803501f203d401180eb009a00e4027803f1a9a010c777403f800600d407a806d042e02f43868ee28073000c01a806d0072023407c80f501d63bbc83a826d1de900e6001803501ea01b410b80bd1dc6394c1a980390f8209ca01ac04d0536000c036804d013200d405b803f009606a40fd8119031205fc12b8331063a05740b180f18a5a076205bc035016e3474011804f01d636ec07e8dd900871104021879e816f013c10b80bd01d602dc0fd81190312060412b817f064a0cc47ff831d0d8e058c692849b0a0609c47f0908e816f03ac027907501fa420c2208043072641b469b8d350c9d010e1569084806b04e401a803f9b2203bc6dd4035842e02dc05d80bd00be1b5c07881130d4e0d541a88257007e03bc6968e29008600d4349816b0e32196c0d38fff18a6126431585831ac100fe711803f1da906a683d80ef20e904e6075808d027236ec07e8dd920da36841368ddc827303ac174804920610266026806d042e000c05e825d013103c672980ef1bf102663868dce8007000c026806d013204e475a80f11c663b7c09dc1e1087d03c60788eb5011a040c76f900903c219cc33c86970d7242941038e8900ca07ec79e826d02763cdc2ad8f3a81e33ad40dc80f11c6606f476f40f18352396475a8d6b1ad2040c0788d31015a02bc77d828f055a084401d8b5f0ce619d434b86bf214a08bc744830902320594295879e83533ad482c8ede82730264001806d009a3cbc16383290272096477d413984222d7c1448240822f0bdc18e40998006067c6e54035822604e2001c06d009a000c01a8099022e387401b8d3d06f60b0c10b806f0ce61c643678fff04e609c41b882f5213e0d6208bc103013234fc0118117035219cc5af806f1d5e00f401c8d311d86074c72741a98206023416787191ffe0cb47548e6f03ce010476684731d9d045e081808d059e1974161808900be1c643438fff08a60cb40208e6e813306a40f081df059e0b0c10b80991c4600dc08b447b88de0f8204cc1a9020602340f681e103be0264779806502763bd20d4c1a908f5045e3348273069e01bc3398719022d11ee10b82c30cd209cc1a782cf201219cc38c8fff064a11ec0fd83908a6b1bc418c447b8586) (ReplayFast.packedGroup 6 0x1d142564189895e1d142f440f190960234047885f0fce03c4425885f003e06243f3882b068a207c0a98e1f09ea02040cb482b8f9e0234047852d03b605641a287da8fcf062441585550a321fb427e88530e8a1f9a77cc52f08991f9e046808f0fce076c0968ef88fcf14bc3f387f5092a20141df84ac9df312bc24a87f49057062441584fd1c3f18841054519811a023c0ea812d02960d1428c41898aaa0dc4306808d011e20844648ef9118a1ecc3a281d5025a0622464c08d011e03c242fc84b06e2183400f885f1daa231431d879d0d623f1446581a1202a232424d8f030fbe126c046808f0a0a387c04b8fe111813c0e27a87df1fc2230404b81cd025a065276ac84b0c1a0dc43ce8ca90c420df43294e718ba216fa44bc5110979217e425889709fa082a429c3710c1a1eca425c84b0c42217c4298e7110363b5443283731dff13f433d4edf8f4618d276ac0d901ae196476f4e71811a023c1a287d3108e052c0ea485f9096007c3e98ed5011a023c42f881b029a076a42fc3730c1a18ec42f81a106e60bd406d80d7011e1c241ac8ef11ce2143c282886510ae152c299832b1ce539c6047832b1ce13bc627a8ee78102066276ac85f0c1a14b440d8ecd86e63b060d0863b0e123fc275ec48708991bce3b786f29d671494280886c913f18ec35881cc912f188430e88da911b15ec2c7451986e2183444f888d1daa225a0e0c4090a35068e24a84ae831312bc24a88ca803f036406b8519003e068c75e8391004e035c0bf808d0122023c42288e506e60bd47608eb31c360d643818fc1038204b40c483951d4a36b4077803700de0ba433c887b0dfa0a6418c834c9d9714c428e4ec18342255a75ec519034623a2728c7971c7f19bc2e94d3b8122023c1ae8d3b213d3886174905692231e443cb48e986fa2392444c7970ede1632417c77d0b4d1a0e2e885ba887f34e4329422386e2088a0d1c1a301ae03641c882898c8e0e620e1c2590645068e01380d702fe068c2858186838302340e18ecd1ca2070471041c3811a023c0e18ea484170dc433d41a38346035c013887302fd068e06b80d907220e6432281a3041619644a4420b803e146410582890cb220da144c0db01b2023c0d085d106fa3b02105c659119d068e01380d702fe0624096801f0a320a240a981a31042231446581a1092a13f4257873d1f8a06f629b851c83471554046808f034624441be882f1d7a3b9c0de8e3e83470df4046820b0346068441584fd1dce38fc21f8dd28417155406d80d7011e3af475285590a9e082a144c55501ae007c28c80db051221fc44b881f0342153c1be853704150a2606b8027030e007c00b8165093612ec096851905120d1446542898c1a0d14144409d806e01bc341809c85130bcc1b7808d012220840d083cb11821ecc37186af1f82073418c8097044e0adc425401f9dfe3bc4306802701ae05fc47481871f42146406d80d9003e023404782891de60754096814b1112231443f88cf119612541b784fd0f6d2226306809301220bd43108345111a222444f8897092a13f4257873d0e8a199c76585770b7a22ca765c0930122023c2048f391d960d443d94911922213f44a44eff811a023c77dc64d03b13be646284fd119d3bce046808f0a520762778c519004e035c0bf81871f42023404781d503b2052c323852f0a52242c4b68931117a18441b7839d05be265c770c47d120123d6046808f03a923a6046808f0316075228cc8fb0c1a22fc3108ee1117e036c06c80d70126024404786450cb20e442a785d111d616ec47488f50a6e3d0c7b18ed31ede19442d183270a323b8e3bc87c49dc3035c06c8edf87220e6276cc2e907393b5627e84950f6f1edc3714ecf885a12b233dc60d0cf539361dd8fa4838739340e18e1a9d9b06ec0de8df29d93014c05842e38e9a1f0c758422384d20b8a110c22104461822761c60904460db275fc0d1091d053e0a783229d77013c75a4eb99d723dac2ad8ef09d73155c2ae8ef29d6b040c15480b09d63188c3294eaf85960a9c74fc21905051efe3df87a09d1b0f740194e5b80ca396a744c57b0b213a0e21384251be93a062ea8e6f8cde1ea2732c7410f01397e801851c9cbb16fc2e0841a9cb701a42754e59806e395e213809a9cab01540b14e5383d204540d24e4f8ec61eca725c09105aa03a2722c5c10b711bb6093866c8da3017437642bd85d6171405182b484df0af417086d104dd38f60fa8121030d38e62d3837b04c20d9a71bc7570f921d543be85a51c6717743284e2d84d23cc2714c38705fe0d9a711cf7d0ca9387629780ab03b93766289856e9b9f0b3c1c84daf9b5e0e726e6c4730ac9372e6c685390e7a371e65486509b773ff46b3494b8a4a252a6d7c7af0ae936861958e829b2315e42c74d8d892613dc2574d7f8b3635be39d87689acf124c6b34d6b8ed6163a6b4c7630f91359e27b8ff9095e1d043e24d65846e0c726a0c14b063d34fe1e380329a6f054c18f498b8a4a0ec20b3c525097505860b3801902c1071e0e3898a92df121c2ba4961820a123a4a5c5750ade0e743d7839892831634491c7650f0124063cb883f8cde1762365c105016110b63a287b2838f1b2c0e3896f124610b427a894b010e022c29585251202258427d8d1b12821d5424d8733107d1b2e0e3896f124610b427a808b010a)) (q (ReplayFast.packedGroup 6 0x22c042884f085e11dc2b585830daa19343228894901b15ac4064869877e21a2431c5230ad6218c36a856b109e160c399872d1f8a021c04589050b86346c4a749058c2624141ba8796920b021c0458d1b10b9218e291864d0c8a218c2b748fd86ea08ac15148638ad6143443188fd10d12036289880c90d3144c401483b907621a247ec4f5109e184c0458085077e10c439887330eca1d0425984ad11b60c5c3cb4863909e1934322808b010a022449285c310a2246c1ba822b05461b7c39a842f08ee15c241dc5c312e51b56427864d0116021404489650b86218c4ad837504560a8c36c86df1f8a1cd421883bb077e245436a84bb0a221fea36ac0870116251a2b5c84f0c9a1914043808b010a1b541bb856b0f021e143d287350eae160c218842f077611dc47e883b077e241448a8ff70976251e2488521128d3fde27a875b12d5241632686450ae123f62b58531010e022c3c2877d0eae1f1c28f85311e36255244ac50d0ae920ee41d88e912b51b5604580890b52184c36a484f909e184c47e85c50b8221a44b983750daa15aa35ac57304560dd435a8786909f184c7fb884f0b86171444a89049fef184c042808904560dd4438cf850545213e309884f0b8221c444ac5730af61e043be876511293fc617f833c916b0b7c1ce48958f2e0c442c7488b8eca163a2b5c08b011216a2291c8b5113a22547f8888b0a1a19143268523110e022c042856b0eaa1ccc21784770ae915ae44a88b5113a3fc4445850d0c9a1914043808b0a3e14c42b74523916a227444a8ff1111614343268645010e022c2e08fe1090e228c45884910ad615cc29887850eae148a7f8c08701160ab43aa877d1fe2021c04582ad0eaa1ccc0428431077e228a45ac895010e022c45a87551a3522d645a87330efa160c7f8c8870b82228c2b988b09fd7140c25d4fbb8c1e1e727d8c50b09d5397672e85b89f3f181c1a04f9d85f20da20c2c1850a9a066a7bec46d05ae16cc2e64f6f88e63d7e0ff854e9ebb01540b24f5b877e3a227a8c37706f22bea7a7c52509793d361b682a70f113d2e65b83bf190d3d2610882c7048104e608081389b0f186c6c38650881b0e8c212840c9e8f087c7dd4f4581ea01ba79ec46b0a9d172e2e08585082e16da2e4c5cb0b913cee13e82b29aff15e46bf8d909e73014c056490d9e72244c27d890c9e7313f427c89349e6f14bc0ee4f35892a12b22b3c5670a953cce03280691e0e13aa78ec1ef1e393cc619786cc8e3f084412040098e3e1c747d5868b001205b2797c6030bee13ba795c5790b193c7616390329e37186c3284f158b8a02ac2284f13874a1032788c22b0b253c2624984ac9e0f038406e854e9e0b01a4032849b09dd3c0e034806700ca3a6c1968f1e9de3019c03282f70681081e0f282069dab0bfc1b44ebd957e13ec5654e9982c6057429684ba9d2b0b6481e41ab8a2e06aa745c4a11d0f0edc3044e4f83b2067c720c11b0cd938c63cb877d0b49386e3be87549c2b275c4d381371429384631c864e9c17187431a4e03893634ee317860891eb15ec2c648e98a5215c2472c53711ca178c2ef85a5201a1942472c5371c6e22fa46ec58f0bc612ba46dc5e309521642464c3791191235632688cf83b2075c02780b091971cd43b848c9812e1e5c3998432918b18bc27448c18af625042d248bf8a6e146a43fc57b0ed21dd42d2485f8b021692429c5c501560ad2422c01920a1208e3b2878e8447023404882e9046e0ac2001c01f000622fc42688fb0c1a18841a288830fc63bc431a87a3044623d441183790cf5088e0a58823026b0de43a640f19d2a0ca4743400380063bcc09a80f101b6036406b809110f62114111852711920e442e7885f1325212e29388c88447007c06c80d7011a023c48580971096255a001c0f1026a0bd4001822312ae21ec046808f10a6211429681db029a2062429c90b003e036406b808d011e025c425c1a11c060cac1c88e1a8447024c046852b0446264c2e083cb089d088e295895710f60dc4046808f04d234ec11181a10c26211445e815903b5088e4748222800703c443d8371026a0bd449886110006212c42987cb1325214e04980910b8216f42bb8d610c562632425c49512ad1f2e30882f510a5000e06d80cd091e007c078813510f625b44258997121624c43088093011a00ac00b8091011e11f443f800312fe0f4c1df87ca90ff0bd443f484b921624c40158017132e11f41e9884a90ff09a4111832b1d15212e42583bf12fd212e04680911c823cd414a82991e8e092c78247cb880e0cb478e45198af2183c6b04407880e38442128e0a880f109c2148e9884cf0fec25d41cb9c2a0cb4718413581e22392098ce4f0ac104462168d8c81e3007c42580f10a323b5441088cf10fe232c46287cb06e2183404680830122023c0d0863b0f3a1ac47e28775055a23544608097080e386470181cd0396099c09a81312142044246ac1a106e2149c46488dd04d234ec2f285a690ff232c1b8860d0c761ac475e887f1e060dc430686e30eca23546c888da9e0706841b88227063a0c8c177812d1a760a640e64ebd8c1a0dc431d86f505e61f7c2878195025a235411583189c5b196427a896e9c3f32a432948c9812602342e08ebc90bf0df4716485386fa088a415c3bf0b19146677988cf1192146477987fc8fcf) (q (ReplayFast.packedGroup 6 0x451e06b9146a32b45ac1b35193868a1f728c8c1d71c7a06528c7c06500c6065a8c6c3451199462e1a289b0a31342dc1c381ad03020cea8c3c537178d2ece5e584fb17651aae80a85330d55461629684f5098605348bc89dea30716042d3518185f245fe0ac831ea2fb14e429b8bb2a2f70dec1ca51438812450a886c409221945e64ea917789f62742818cbe517962e842049030a2eb38f40c8517386d20dac048916aa2e3023c048836aa2df06bc88b516d96a640545a4516b860a0c1c0195079811e02340ed4faf9f5e107483c84f2a123424422751698c3e18846085167868a27c28b2c34513d53fae24d852d1fd5458e20488e4a2c3126c7f5515f8a661aac7bb515d946a3e84662515b8b0238e475851598c4a34e669c8650a2af177c1bd85a70a3a438613090e0a2ab14e427d8fb4a2a714b40a685110985454630d8fb8a29f05340ee4ff1870e3fc28a6cd392041452e24884baa29314fc78d514781c607fc7e14c01868a3002886c79d1f8a1e5c3be85371a3622fc0ce85e30bbe16ac6ab82612219451627d8d86a287125c29f8e370a3545060ce8520a2430bfc890513f870e432e714862f219544f61158fa4a2772d6467c822b068a30a451d83871c523d1c19d8179199633fc89cc5791b221da43b78ca90e761ea481088630992382a89bc387073144d63ce91338c4614e46e351318a6e4082897c04f015944b629b8d56a21f18e4887512b86ea08ac8824cbf8a6e32fa894c5811a15449e7e091258bca0c62891c37514d544868658366a23f013c88ec1030159446e29f8537199d25062bd894110bd446629580a707a2114288bc36d06d20b54143511586ee0dd453151139f0e18d2888c5e721fd443e17f8478a21b0dec1b5510b8a7e331a884c19d06d9441e3028366a20b1b8c87fcfc10eca0c6487f8590a2070eec260510187763a2287fc3bb025a130287ec7810eda166a817d02f1fad43ee1c58366a1f3125c5964fb59f6a1d6a3f3c85f201a40823b8c7e70ee143de1158b2a9fb314bc7ec50f586ea1eca879c3751f1543c61df8ecea1df04b418c4f8f8c723e3a876c26106d943ae3e49020861f1ecc6b08745061e12ba874c3451605439e1a28b00a1cb0efc69e50dd86ea4372871c30f1ac143860ce836aa1bf13f461250dd8456427286dc7651b21436613083b2a16342c43b850d78a72194286ac3d50b31434e27e8bce9d9f184476750d19c520e1c8655051a0a20c62867c62f02f213b2866c3451861432e7a38ff0a193098471448cb8862232c2c850c78862232c47a50c580a202d2861c345180943061a28afe96130d145844e87876a3a1a85fc7970efa217a85ec4f909fa331a85dc7651eb542e61788318a16f0bfc1c3836890e3025c43850b580a202ba859c6f3063142c63a284b2a15f0edc2c450ad885a12ca855c3bf1e1104c629c8130a15313e455e50a78c36188c68550a189f2332a84fc36703ee06c284ec57b21373e8c2c7509781520ad2718c57b1c61425606a84208adb15b442f50938c4a14fc6ab5091884211842284cbf8a7232fa847c3451865421e3c090858eca23d2841c60d0c1e2f7283dc60d0c2622e283cc0e502fd41de24388e88d571d443555075894200ca837c4b3095a0c5446d5031a0622f52836c1ad03b141a65c3837314ed41961a28c1ea0bb12c482dc7450ee140e681c8752a0b30cfc82ac1f5024206c2828c5e7095d40f607f82c11ff540e63a09033862612ba818c8e51795399673284aea05f0dec815c19d06d122262bc88888f831f0480c50298efe408e3c685d2a043188c328501f8a6e14e4647501d8ea222fa80cc495117d405e0198307200b128c3044ff7892a0ab47e384ac9e7b14fc6644f3b9a0e14dc679475d9f8a1d720c2c1850331196e1b7865a9e2b364462c4e9585d60ae2727c16909ad380e6548eb08b5316a46e5c77d0f8e194a507cae3026e32f24c7c60d0c222ec24bac36f06ee2a6a4b9c3451849259e68383451851246e27d891a8adb186c2b649658e9a34b24adca8106e62e3a491c9230b1d254617482b8843f087c169828c929f0d14604494789f6283a1e6c3cd08a124a61b78377153124961bd839a8cff0dbc33f489f8c220ddc09b889e923714e46c3491597160dcc53d490589fa13dc5df487589fa277a434c5291c9d00d60f5803490c7188c2cc485d8c4a372a01cc2c70071102e15f840a83930dcc0e448518b863cea0d5c1ed035511e630a8e0281e703cc23c484f8a4a216a206c455081920360fc8f3c8fd707e40d847358a5e3c52396c1fb1d29160e16d82488ad70dbc40645238b0615ac4ba85230b8621d41158085011221d41ba82a30dc2184c31d45838a4615ac396898f109e022c04289750ae61e1439a8431085e0efc23b89290fd6259c2c1853712a1203604380890cb51fae32686450d451ee623982d701d11cb62b585310b07263c043808b12ea15cc3c287570a3e25422b5c523010e022c2b588630a621cb42c1851f129d1b5623e855e8b0715ac427864d0c8a022c04287550e66160c21786d508ee20342ba472d90c6148c3dc85c30a62021c04583750fd61cb47e2851f10b920ee1bd8fce8fd715ac41d85c3109e022c0428431120a0efc42847b98a46184c3dc86450c9a148c4278085011610c42b585830daa10bc23b8905209e15d443487ea920b) (ReplayFast.packedGroup 6 0x2cb2445c5e511150d9e41d8297142243ac89f8615093614b4307853721fe44140ce836704560dd437187b30eae444428e43678a6e2dac586857b0c4e465c130836706f619543e187511a36102435d8b2aa32f14dc80651058c1e0da41b68ec306f6098430c86551aae1f0c1ba877f23be2daa87fc53717ca2dfc3139105033a465c130836706f619543e187511a36102487f51978a6e481a882cbe506d20db41bd826123d943fe35d8ba0a1d7284414b852d1076183c87f8e29216e3d1c0ce8ff10bf214dc87591970eae45b428e822b06ea178c2f39104a32f1f243d9837520422d9a875c537177e2f848759014a1ff284414b852d1076183c8cb819d243247d466e8c1b169215ec178862704560dd437190ff1ac1486629b8bbf23f60dec1b38261240d465e29b860f06d20db41bd8261232e1f0c3e2874d240e0dd45b58b0d169215ec24b9216a40f2f945bf857b201947d624b9206a223178c888515d8776130a508c297142213148ae4a11852e20ec5a98cf3198a15ec5e5822b06ea14e45088c231c52098467885d7204128462bd852d0c1e47d4371483ba2fe0a5c41d91bb1a8228445184a1f89f6287a909ce8908121da47e2851ea333140c43651579f42337284ec235047600ca508c4fd0c36427241dcd41143246dc6a08a1113ca14dc18e8227111a1da465491a8905f47949024297852e33f45b18cb11a1a20bc17c8bdd06ea478c676482f852e32c46868b6319fa33b44178bdd06ea478a417cd41148d0a5e90982971a0e2d745ea882f06ea0bfc616862705de15ec30791991ac120be14b8b5d24262f541ba8d070c1e1d343ce87c30eea456c6814297a4260a5c307882f15f62dac2bd915705fe2c345a98495242e20ea8abcb6b16a6125429b9157033a06f43aa87570efa1f248ad8b66a42f0bc43138778a2af42dc1b48b0d06f60bc43138ee31f9d20be14b9213105e0bfc177860f22ae0dd4115874d0c761e743e186f51f8a0c6409691d119e630ec29b81bd1f9e0dec1cc86471eed455e3078be516fe15ec3138bcb092a1de441dc7530f021f148ab482f852e484c307882f17ca33cc1ba85370e9a1e743e18fc5037a067485b8369107630ea417c57b242e474485b819d1c5209845e581bd105e1d5290bd1d116fe2f2c90b819d037a1d543ab877d0f92456c5f052178a6e15ec8e3836ca42b142c4394fdb8c5e3f6a909d2131a12341c14e8b5ca4270be46a091b72426271a8dbc2f91a8245bc8db521385f23504527829705f2350490885371f521e240ce81bd0eae1f248d489f4a4230a7467a50038a6e06f48018fce852f2cec14b8bb123a232ea14bccab05f245bc6a08ca1052e30348dbce29070e3d1c890862f23110a5e29b8cbb0af62cec8db829706f619748e3c261201b46a42ebd00d0b4d0a5e0ce86270a6e0be43078fcf1aae1f0c3a88d1b081231bc2978cbd23da0a5c14991c70bad483e1a28bb6a41b30ac1a28bd2a1b312548d84e65a1ca1e8a190c2f90f120db41908261025a399284ed0d924090a76307829d0e9a1e7484e878d0eea1754905c29123bd482657f834515d50a7614e878d0ed61dfc446829723bd421e84391dea40f183c903857b16d633cc1ba8f8aa40f48241ba916d240e2c32904c6e30f6644043ab90151845481e8808752a177183c85d52058c6a3e1c446520389f228828f5c6350f461dac39f888d23d612ba82dd05b1d1148063b88f5aa3ff387c3c551fd97820dd45a551fb8c4a125c29f8e5f0ca945be016916ea3f31d4428e51f7814e3cda8fac2f10c1e440487fc49121fd4406178862d0ef13dde0ce81d69c732edc5ec90151eee06742048b990a5e075c096814d1b1a2ea25a6cbc306ea2d322ebc53711ca101432b8e390bae1f0c23b876b220211228f9cbc706ea2d3a8f8c72b06ea45f28f7c405089147b68ef900d0cad38ce71985a6a3d704b41138320a3d314dc1b3836d06f606746ab91e78bbe14728f1c5370c221d348f187c31c65455e29b857b0cae455c32851e5844e0c728f1c5370e9a1e743e18fc50eea195c0de85a721c30dec870429d8af61754149829d1247248c8ef4e659cca477a7c5cf8b20291cae29b872aa3c314dc29c8a1e9b97372c8efc57b0b4d0a8e11582a323b22232761c6391d86445a8eecfa311e9476e1ba822b1e220a8c8ecc6e10ee5475e14e85d4a3ab1e5c2bd882ea3a70f2c8a9502d890240b270dc2ad1c36169285dd0bb0dc543661138fa89fef10241df8f351fee1d0c0ce877d21b20db28e8c60f21b9473e01f83e0a39b183c84e51cb89da13bc237854ea393075c0ec804f02c5471e0e8831e8f2b1e542af51c58942470e1ee83b8a3830be46a04fe99fd240828dfc46b083946f62508608a37714dc24a82f909fa46c43a987c5037a3f5c0ce837b1f3946c63a091b0a37310141dd8446a36346c425751b785f21e247d451b59f16468a8d9cfc50a3946c6096831ea35f43ac0de4fcd9f9a3cd28d6c7530e823cd28d5c53920411e563b18794a1d71d5c8754e398f1a1e2c3bf8ca90ca2195c2ee8e38a353189c32851a78e9a1f0c32b51a5825a075a399c5d31cde382a0d2c7330e85004e0d281b70025468e24a851ca073125427e90390379468624a8f80837b12540de519f8c421874603519d8c4e194a8cdc30506cd466667384951955465e7fc8fcf1835))))) (q (q (q (ReplayFast.packedGroup 6 0x4c296860d10ca259c299830f13da20ec0a68511232127b6582837516f5259e9078c12929f45fc26b474989f6288a26bc4d7227e06240098749129e13f4407494f90ca14dc7c3880e928327b441dc34513ad203e8618ba889af062400984d7101e46dc65f90b7033a183441d8941129e1d3418787a31c1633424a7c37520722cca4a0cba9235e2f5a41dcb4d229a33a2407c01303121d2465f860d107621944078b7b115b46a43e1873f0ea238e2432cc1d068a2f0a41dc60d145e275c407c345160a304c405c375061d1d2600981891a8228bc8dd8a1489af42f414bc4fb192506260098b6303122f741ba8613052e0bfc61a8ced0a6e0d9e3a687c323510a5e0098b6303122f741ba861319da14dc3a687970f3a1f0c3be8fc523d20984719418985f220ea009c18905f20bfc009829712ce2f4214bc01303120c1c18282ef0c0e0a5c29684d709ea12f425d812d02ae0eec1b38e8910c2219469f44d78e92135c14b852d0026062417f82ef0c0e332c874474989ae0a5c009818905f243aa26bc01303120be45ea8607052e14b45ae82ef19950d9e009818905f2437214bc2970026062417f836723a243a21b3c2970026062417f82f915e20a7490640138312181c1b380130a5a135c27a84bd097605340ab83c71016203c8b544d783120d9c4a084d705fe22b226bc941002614b41b3818905fe0bbc303860f18762dac1ba862719e614dc6ab8a3b0dc60cac2f18749149e135c8ab494180260d9c0c482f90a5a181c4ed8897829a225a009c36703120bfc17c8297002613f4458c94f175922b675c8b08802706241b3829700260bfc584861b02270dd433d401383120a5c1b3861b05f20bbc30781b9069e22c44568bad178e461c24a875b0f461e8439f87510f3234f465484af037a15f42bf83c11fae044c0f580128d9739943ad436783120bfc177860706ce1b2c4a08e6317653a26115837521663a22731cfcb1f42462a5d9c94106ce062417f8bb309fa43041a28d2d853a302a5d9c94106ce062417f91d1176525063658d2d03120be47d089d31f42129428189409a5b0d9c0c482f91a5a13f45ca8aea9a5b0d9c0c482f905de34b46008aee9a5b15ec307861b053a2f245d784950f3234b2672d1bf1f5d1b2e1b3818905fe0bbc30386cb19ca3f2c8158e63180140ae59e84fb22093396365818906ce0bfc8e88a111767300487346cb83120be48be836717661b2c6c3436799ca0d9c14b818905de181c7e58b530d76458c5954fcb8a5a332a672c18905f20d9c14b86bb2061332e2bd8a3b8c1e44aa2ebc0b103b10d9e14b852d0af6062417f82ef0c1e175c5868b4916a618b424b87790ea645b41b389c68baf183c0c482ef05f20bfc2bd82970c0e175c296912a8baf14b45bf8bbf0c5a2f2c24b87790ea640544ef8367833a3f2a0c4c3670312175c6658fa11475332e81783670bae183c6658b5906ea3394491c53f061d175e2eb913f0312175c7d0902b06ce459481745d7a05615ec1b38189205e43fc71482611e8e3fc430c8923167e2d2c29f85d70ca1248e0c4902b205e0d9c87f8e2904c208ac2bd8922a1ff43a411591690a5a48148b284f5029a4642815c367031240ac7d08a3ea0570d9c673902f16ba08ac88d8d031b2234cc810430f892e1ecc849875706f640ac28e4189a05e0d9c14b913b03120a5c817836721fe474418750ff993243fc27c829d167d43fe2bd8b3119223274115853f0b1e34cc78d4189852e40bc1b38188861f44fc87441898c3615ec30790ff0312443424a830ea21b44445a5418986120c2c18991fd092a062287fc61b22222cc2875d0eb1f422752875cbc1176a14fc6c3502f86ce40bc5e88d41147540be817836721bb2bc414e8bd2a05f0d9c6a089bd053a28f2607c53f191d2d161dd914a943f0f24260474b8e96135a41dd17f052d0d9e1b38a1f1076303c27d84fd205e14dc86e8b4513863e8459b50dd8c36183c11583751aae1b8c3d9837b0eca1d5c1b4819d0a3a178c2c7502f86ce303c27e883b143e4744731902f1f4244fc860502fa27e462a731c53709f6183c50885491372454c0a691d3077641841e38b23083e0674204910d24260c5c73145e78bce14727b3c12d22b93ae6307837512c92bb61ba8d3890770d9c41d8c0f09f613f45768bbb13b63e845d64aed943e14dc1b3883b181e13ec27e8aed09ea1b2c4a08fa1172b0a745d74941939e14b424d86bb097627341dd840912822762365c4fb09ea43ac8bb91850a9214b40a691d3078e0f3c0ee8b95083e1b2c2048eb91ecd3e1e3ad8cef892a323e3d187a10ea232a4817851c981f287c1b38c018a6e361a5a7c2610efe477a576caed15d63e844d74a1f8c1e287c5a78fa1180226ec86e8a30980320ec50f8b4f1f42274a5a7ca1f06ce20ec5a78c0f09fa44fc6004c0f90760d9c50f8b4f181e0d1489f8c1e981f287c89f83670c3620ec87f8b4f974a13f45e3875b0f461e843bf8ca922b62f1250fc3671076323c2968bb3169e13d427d8a1f029a0d1425e8c0f0bf243425a7d1f5169e33bc11585791c163e1c2c75105a0ca186c87fd11121cd2ece5d990fe991f0d9c41d860f191e441490391f312c9481e64791f58c3644443958d86a32f186c888c22b2409441664790ffa2fa361a875c4fb120a2e8a647c4fb09fa323a508c4fb09fa) (ReplayFast.packedGroup 6 0x12f232bc6571d6233c429b8d0299a702ac77c4ccb82f20cea657c14b06453276303833c8cff184c33f4be989fa2fa2648c9d30a7e2742516cc910a7e3272510d1e1145a14fc510411d823a047c3044b618c362d82618c3030679308629780b68f630e243d84c1d8aca300682f839497b3170c31b8bc38a520ec2594c09f05d60ad2513c0130a5238b41904a1986ea44f2491ca1909f2289a3aac0270ea9167e4db84f9137110f62cf865c864318e400985290642185432c864f0b8e004c2868639002614a430a86590c9e15d42b7843d124612ec24d8b28868713bc1a184e8972b38f40eb45ed8a520f2c2438fe1093a2d3432284470bda01b25a6c5290ae92ca62948645169a20ba518c62319b5237e5b3822b17c122c622380b0905f14a42b7473d8af616921d9c48708050c865ca83b30026196419085290c721cf4458861b0c6a1e8c39f8751105e17cc32785c7195e1254257812d11bd20be30d86350f4622c4657882f0cf634f41df8b2906ea2e72417c4950c36004c32c8c1d0c691cf61d980130cb20c8429486390c2e0be462985c70c361cf4417849523621d4c46f812d0ecd237e32c852903ae07740ce8ecb17b120be6a08a308e7b0be46a08a18876718e400985290cb20ecc2f9864f05fe0be4177857b0642183c2e38423105e300446f861b092a199c6b08bc30e7a40ca600c57b0cb2183c600849518420dd430d8d6098431964294829d18410ece1d980130cb20c842948b95105e30c446f8ff717860d1457e88ad13612f0e32c8ae91786361a618cb95105e004c32c852918023fdc618829d17f622b44f94c319fee19642948345053a2e7c610c8ad13b930765e18c8e980330841a28c01179120be4179208972b004c584c659226d20be417919716e520be1a28b94876746dc00985290c72196462983210b8e20bc1d988df183a125431091ea91bf30045a843b3905e46dc0098ef30cb214a45848c21092a0a7446f8c310ea60eca610cc2118033e4c2f48b4f86f64092584c82f0c4230045a743b3863a089c3c48399063e0ecc0ce81ad071207441dd8b090a412d3e3108ccb0c6a48142f48b4f0f45332e6a08a32905f35044db91b71a5a18844174cafa0ca2f1a64fd09d063930c686c8c20983b2c0430d8c01892a47aa2f4ce810eb50c8619085f3002614a431c85e90b8e0ec22f4c0130a5217a432c896f8a0e25ba5ecc5290c9e110c47445e985fe17cc17780130a5218e432c864f180217a44568a4e8bd3004c32c860f0a5215ec5b08bd91016199c2f4873d0eae12bc0968f3703ae110c0ce8ecb11d1300617c8c9b19763284405853f18011d5600b816320f10c8630780130a5218e43aa8c310642322c67983bf1e6a1d0432c8b6b0b8e314c371837517c90c8600983210eaa30c432c860f0a5218e4283856f0b8e14c46298c1d033a327c24a8ff70a3a2cac8798ba0993f2d4c63c8bcb06ea08ac85d4c3186421d5400985290c7232ec6378ca108121d0c32c8507090a171c20e8d7b0c9d1d563aa832098272db41158be68eab1d540094a3b8ed6408a3aac4870e871964294903a8767416c79a432186420ecc3a18cdd191633cc24983bf0a7e12b439e8fc50a3a067460e47438026196430785290af61d0c3aa8ff7077e2d4c6628a3b17951d5663c8c771742202c29f8625182644dc5fe47439a8228347fb83bf198a124c25687430ede47947ad43b38642183c64d8cbb18de15ec60e819d1942202c2048f810ea61d543be83b304c238a46069101143a35045d84c1d80261964294911706da076400d8eb5073928ee249822b2401248e0d691468643183c1908b6b19ba33cc491837517ca35045274321802619648b7860f0a522f644058a3b1692326c24388e90aea14c42898321177e47241ba819d12e746cc3ce4321a36e0c845b0819d12e5304e88082f10ea617a428e8745033a46942574c018c4a15ec3078bb10ca21f0c3e2877f2202477c8648c0c9477189451d4bd9a4222d4a5e1c53120ed2ece8ec82a496c318943138c1a916b22d42ea4b4f8efe482a5a6c553090615d2584c48b23dd28ee29f89ed0ca206743e18b4f06d927b6312853f092e25ce72f8650929f03542a94285850a3642456c487209d203e24a90f89017125424b8c9a8917122c24180e8861f0d145e641898a5a12f2009c013031233f44058013031233e45aa8cfd0c1a0c3c5e683750e9a1e5c3e1877d22b633da405c2f905fe135e4b98bcc861f004c0c48d41146d062600981891a1a202c5ec830f05fe4332187c0130312135c1878cd31f42290a187c01303122d844058bd906ea33ac686860d0a660c3a405d18109af004c0c4880b09ae44fc61844d78026062468684d7195d202e00981891a1a32bc3068b6119a614e440782ff19d646ec4058bd8901f004c0c48d0d195e30c426bcceb23760d145ec4189901e22b47d084d705fe0be40c48013128122b626b82ff05f206243068013115a13f464f8b33175214dc1ba883b90761e72456cc0110c920ee6548f1a901f135c17f82f90312004c407852d0c1a21944b38cbf1282053441d81d713da06747c5480f8026135c0c482ff05f232fc432880f128220ec4f691e290770d1445644d790760e1c865883b1c523d1c26b916f1fe217e42968897231120ee4a784d70312004c41d8fa1128120ee4a784d70312)) (q (ReplayFast.packedGroup 6 0x18341a28a791f522a6e54d8371122120d63c685d490632b2c5688e851ce62b4c30d8835106208fc7e18acd0af235fc2cd877b0eda1f1c3c790211d62174c2ea81f30582254c115811714f13f0e5698a8d068a29e418e82fb04913a1673982d9072939ce12f80811349359622c81f3207935061c783949a7f1dec3e3496985d221421c1c1f30706254a4b0c4a309dd257e7588d331b21254e07f84591ff524d62bd876f0efa43cc2c748b58c360e641bd86530f8e19bc45a4933a052169221bc43712c123de7e4851c919b183c8ea48c38ed61cfc3a68593062e12c245cc3690be60dac0488f8f0b8217147e1489b84fe09d40094893865a3ffa447c10900c607fc824488181220b4c074487d88b60e941eb486182421faa424c1f12131207633c806e822321f4430881d09ea038406e85510ff20444440806700ca223c19d837b10921fe2447c06500c606448c948818a723502088c87d10c2207407080dd0aa21fe408885391102212627a88489103019c0328968909314e43df41118ff20d14096860d1102464c447837b072a0ba442483750a220444461488f9ace144446148818a7213d469f487d90c2207427a888f068a231c80f8fd090c3250c40e80e101ba154436187f900ce019440a887d025a220445c886111c20cec1a0837b05fe3fe46b388f70f8624b4380814d1d3621040d0895290c304b44308511125921864308d66910323343fc487d902a01940318190903b1fe40328063103a065c40a806500c6065c3f7806500c6065c27d89591b0d20760108015103a43fc0b1481d903a019403181990fdd2076499907b01c203742a886c30ff2019c010881d10fa254c40a814d108206c41bb889b110213347928ed1065a06844708ff111ed22060328e73034223dc85b88e110c2424a43ed1450ff1207631287f900ce22e444984fb092e3c944af887d110220740a687d69103224c06e8021037206c476881a1216e2202419c22704bd1b0e36188331d0a24d43188d3f9a7e3f42361ce851aca1fe449a860d106618642fc806700ca13d427d890d0fde1b0c4168377068a231c19d837b1aad1b0e29686c29fa3019c032833a9e3f08ac6c84f038342405244bc52d112d3a6e179836f06b13a1641989329acb1fe4419888f0a72038406e8551126a13ec6a0c06700ca1efc4b4c37b10c20cec43e495f90c23f5c196874a926b24d445c49338ff214e429b893292b314e43f749359066184c3fc806700ca233449a88e106760dec1c388f706de18646ab4935864a18c2466c5391285226e29c806900ce01947818e9b1e3e238419d834b06f60e1c37b8ff911ee1a5c38c87c30e523ffc380865a90c3019c032832b06523a12419c06500c620cc430889b10292186419862f10c2019403183450fba226e282819890c3038406e87d70a0a153c72d48339066218487f87d690c320cc430862f00ca018c0cc919290c320cc430918f102921860328063004200540cc8162906720cc2858814906720cc28587d6906718bc1a2850b0fb91fe64b488cd126a1fe444d88330c5e4632419c96910661fe444d860700ce01941a0918c906725a4466893500d2019427784f309ea14c46c347f9919a24d403480650ff2218441986071fa120ce4b487f912be1834419486192d21fe44af860d0bf620ce6b2831d1a8225644308227106636441bc8fa29227140c78248cd8ff225a403380651226226c1a288cd06760dec88284f51f2625a2489d10509ea25a430f806500c6064409681531226124c25787450f5618d44b451058ff243fe0328063033143e63b5877f1b2243ce8ef822704c20aca875c68504fa441a342c5c30d0943a6262890d125a13dc4b44d7f8c4635fa205c32d081530860558c20a1071964474494b8c26420a362c05d0d891eb632c894a88970afc3d6400980ba0022224c44b0c9a11227a4c3291e9135a62af8d690ca9439e307874ca1bb0bac17280e8a1b30bf418f50cf86e61d32866c50f0add432e04081790a16065a3dfc7bf0eb5432629b8fce813f027c74a50c3811a024c22750c199f238b285dc1710681428e0bc90cf0c0e23ca83bc5f90bf604aa832d16b006604f40d784a32061416e08080b083ab45d40ea504f848a0892518c61b1461413624a84b0a07705dc0cc4e5583ba076408d8e5499cf015c0b14cc5a23633146735039806606bc8b9503389420ee2818c173025540be047866d01ba00ca815c62f23793e1e29c87bc9e5b46b480c4f0184d20a8277ec08f01220db271dc0931f0d38d62a7880d1c5707fc1b4429f853e3cb471d82991e010a7e7158291053e38d2715ce2b052a3bf2812c2cb05a216e2811c2cb0505407e1bd8f92a00b07d40c04ff784320a2a7e5c1f5024205fa7d7c1f70cd93e2e33681f7073119c60ec81dd0ce23fca7c3c3a900653be61ba836f162927de27e89f69d970dbc8514e8985aa0a321dac3b508353a06303831e9ccb0d0419e81fb0301253e068894e931f184c4c74a318c4a28c2731cfd505ee1ed269dc2f71a751ed63da833a9cbf317429c8c509c730d0409286089c5b18bc8024e23828600ca6bdc2fb05fa00ca69fc61b0eb60dec7114cf9860233e2029c0532099137e0fe819889b3137c26c86089a5b2d7429b8b5299f30c0c0194ceb83a2066a662c539198928b680f8a2c99d314b47bd8033028a) (ReplayFast.packedGroup 6 0x363c22b923900c248dc700847305a2173411885a11be648fc81f80e91bde023c10b80351bcd48fe1638065247b37940f79052831b48dc6f4818d0cd637e4235810724770b44700400980120f5a91cc0fd1bd148de07280e3246b1744700523387da37da918c221051948be07d8de884ab09546c7522d9f5619e4804522b84a60e521f1c3e31be948a623883e0a44f07ec0c351d581f2475207bc47704aa094c1278d8f01ee37ac01d921b0cf21ae491384731bd247546ff522785b617421d1c4550746103a912c2531be1488e7be8deea11309441ca5041865637927b7c2311c01218626284d324451fae2008d8e8e3f138c6ff46c983fe154a1d3c5a1051906360498df907fe37ec1f9866b1bed041e031810701d1031e0cf886080fb05d4032832508a6031c6c7818d00fa0e9c6fb845b0d9237e47008ded01260b6c07443a780ca05e4063818d00fa363c05f845302ea0c941d383e11bea00ac03880e91c0219cc16d82d70e3237b47ff8dee831b05e40c6871f1bf50636229817902ea0fac6fb845f0ace37fa063c18d018d0fbe15f82c31be241046f740c78fd637ec0638df307de37dc90982dd1c011fae0bc871e80fb01f40cd471f88ae11546fb90491bf1031e06381090335031e063819a8d9302fc064845308b637e4700809301d20b5c6f782170897422412040c79bd205c40ba8065064a031c22983ef1bee116c22f8df91bfe380404980e905b60b5c1688ded1bde37c410b844b0d9206e43f58de68cd703f40308455011609746f892210cd61a2c0f281e703c607846f98dff1bca379c7009055033e3dba335d2210e3a21f42628d730cd607940f181e11be637946f38e3d064a0ccc6f6871f04b637aa335d22100c2022c22a80fd0d0e1cdc20080fd08aa37f4912866aa4430afc910522587f63a0a911c1871bc9484e22f92131bfd003e0078240a44309546f6521f84ba37c290ec4011bf9486e07c806ea4330ffc6fd521388b6115c6fc8dfb0126223a908c1e303c237946f38f3710c126964d189a509fa26b232bc6530c36195a907c50b1dcd483627e8afea41715e42ce520981ea08125a7cb4f138d139e273860891e733e447952078c5e13b2900c9b7133204dc4d751fd8a5e111a8fac24b072939868fa8e61085237ea8fac42b084a37e204ec0ed01393566027816496bf015c0b24039842200e249bc5eb0be60d02441c0f916be01c46ac40118da2002400883d6836707e40d9484796f22c0c1158c248f7712543dd851a903f056440f470d8e1a220c1b88846922f04dc258481f8a5a41e240dc81f06ee206a40fc81f06f2211a487c90f09f213f449b490f921e13ec48b484d892613e4257481b86ea206a386c36f06ea213207fc0ff0425072638681c8a3e7036406b8391093147be0468091200d38c63078e3084471a4c1118002a3d704d43e1498381b60364049808d0122023c7798efb03b2191c1ce82e900061a0c00949638d26000a4a6c2e90005240e4b18983129a458c48151e9812238a2738c0db01b2024c0488e7089330234048917100060ba424c864505691a4e048808f0d25479e11b8caea3cb05040b98505032d444e88988f4a3c7114422683bb080a23028f0c27d10a2040e15b8103015d47661df88f4a3ab156c0f3820ca393190c1ce51bf947e11f450651b1a3622ec28decd910b36089c11f825ea37714dc4e951b7868a279a8d9c3f109e546c61df8ba0a35f11ac23985b6a35b14c481051918626464286dd0db0dc5469613e8e28a32f0c546c851918af20c5484d4ad381f201c24a1cad3026e32aa486c90d128546364ef822b148d462e27e8a38a31313f451e5185805a09228c0c4fd157145fe313837d06e610fa8bbc6531a66223249ac2df126945d608e8032a2df0dec1ab4f0186e23c028b6cd3d1dbd45a613c836ca18343040194e2b83f238aa8aec49b22af18bc0bc84eea0b714dc78d4fb78c3e14cc7db474b8c4a1d2c32a48318a5a20c2024c04920b51a9e24d86a6a29b3acc29285012297015c25d41c1892e07028a3c52d098145163118fb8993b17e464e513f85ae0a3289ec53719523f148f38650a27714ac261512b8c221d32375c6b90dd5444608a816ca21b0fd42ba510584420a0a736c1e51cd943ce167804087b30e9422d83d8a13314347a7509385ea0d6283dc34513b909be19983948427084c148826ea08b078c822822c9c0f0ca47034f9583fa3e52154cd3105520892802c121200932b667b8cad09fa342a824c469075e0f8281ec2f700aa0c7a814c2e9072e1914159453b8a7619427fdc11903053f5e0bc81989fa3054c1914fc98a6615827e1cd7b006604fc18f4b13892613e458984ae9e43183c33d85dd21353b8e0a98511097d3a167718654969f26f427e89b68b3f167c4e34acd947622321a4c3291e923c841a44abd8f1a1f0c2ea8b4f0ca529864af8b4f1d090a861508a6114f2089c5658ad3159a35fc4af9139047e0dec1948abd151a18bc17b833c9d0b364441185d49ce735fc194895e95a30dc48734a9b8a561142530c2a115a60d1454689a5159a089c53087c30ed636445654a61849e089c758837b19962af489c8aca90633dec25d42a195a618345658ad110620b7c1748a611ce62a3408b8a7904562a6c1ba8e2904c20a8436d87651b222b3254dca6115362b42739ca6115a6))) (q (q (ReplayFast.packedGroup 6 0x32a000c0c51bfe00bc91b808b000237e4037846b083619f42a584230e2240da065c1070d8902fe0628dff019200146fb805f1bca008401392371bf611946f480e903c604246c780bf098a13342b38dfc81930084013923701d648e407484651bf5031601680c51bda032416c80cb020f0c9412440cb818a37b406482d900be37940f880051bee134c02e8de70252049c003810f005a34ac69480cb1ada02240458def1bf20d8c10f82490b6a0cd430440c9818a37b40658df3000a37dc087805f1bca042c0f884d3000e35b405e8e00818b380406280bd805e02240458def017a37e2062c0c51be20b44064805f1bca07c40028df709a6001c08786d0818b017c6f281f1000a37dc2698007021e48bc6f48e010da200b4044808b1bde37e406285b3227d031602e8de7000a37dc02f8de5021e0d3c1b18df3065e21243858206817b11b42d9842080bb02f470080c51bda017c6f281e9000e009c91b82d10192017408390531b1d0176700805f1bca07a404380051bee0174003845308da11cc3488df91bfe1c8c1d284d307ad02f602f8de5018a37b41968df1024203146f680051bee017c6f280bd1be604949098d8f0d9a37a2092cdf1017a37cc9178e0100be37940f48087000a37dc003810f1ada134c061c2311bfd02f6090922f1c0203146f6805f1bca07a404380051bee01740038021004e48dc09286890f26030c34e8727098a134c6f78dff017a253c0744125800a37dc02f8de50042009c91b845308ae03a46fd81091b1e3cc46f44121a45e38040628ded00be067483b8de5000a37dc91b80e705ba0b5c6f98def065e030c22f84571bfe37ec2a98f89094635e2062c0c5019748bc91240c59c02021c02f8de503d2001c02e819d018a032c7d5810f005a0b6c1248325045903160028df700be0084013802d246e114c22f8e011bfe0b6c12480e9060604ac251894e8187017c6f2808703d2001c02e80c4800b05bc02f8de5035600bc00283e100be0fcc6c79239098a3794087922d02d902fe02f8de5000e043c0b681210da10016002832500be379401680e704920cb46f6400580be3794003810f000a114c237846908c637fc6fc8dfb03e2022c91c8d6d09960fc46fe4005824a3eac33c83f31b1e00146f680bf1be203069179008817f009c91b8d2b1a52030c1668783018237ea002c3f31b1e04947d586790d3e2c440038005035237c405f80c28353001c821400583520014120412580be379409281ab83c637a2092c05f1bca043c11640c380be379402e8007021e00bc09282cf059637cc6f781ef0112030c345923902df0fb46fd412580be3794003810f0042009c91b80e9020e03ac6c78de903c608b436281219f56000440e40c188aa38046fc80c10b99042e02f904081871a6c846816e80bf001c087802f1a5634a40908123024a379c04380c30486380416882dd05ae0b6c6f88df31bde37b4917835300be09cc6fb810b1bfe0a346fc81ab08ba08a2139c0c31c020b6c6f682dd1be60b5c6f78d950186380416d8ded00be04846f382dd1be60b5c6f78353042e0b446f8922f0486039c0438007005e1b1c6b98d250d1609cc22d85a1084237e2175c3f31bed090e09081ed8666379a061ce010ba2030c6fb81b788e23802061c0c31bda0ce41758def042e114c02f81211bce021c003810f1a4e3804239846d1bfe37e40f680cb0d16090c0db871d0b2a165c0d5887d06a20d54267433981923802175c1211bce0bac199c1e11bd10bae22980c31bda017c0908de7010e001c0658691036e1a8405e8e00857740246c740bd88a6043c016847108e611b46fb8dff1bf2145c0d583a501790a36914923f09cd042e271922881930084013923701d648e407484671bf50316347870f20c5030e0108027246e030c075923901d237ec2338e008187030c6fb80610242379c8c283331be607ac09181251a5634a419c8609064a021c0038e01018a37ec22b868f0e1e07ac003802d20c60e146f7834f0b6244fa062d1851c020084013923708ce03a4085826e818746140bd802f2452380205ec411069e0e9a003c02d0576001c1248325000e031405e810f04a637c41608df3066637947308254818300bc01685830b5e0c0c7169228800f0aec70080c10b9e37b41618def058e37cc0618363005e009c010801922d60304700802d1a5634a42d880071bfe1b24251901709ca04aa003cded058637bc70085b31bf216841638df301860d8c6f3834f057e37c491b8027057603040838d8f1bd20324087851703561a9435486770d4210440038f44818737b415f8df1246e009c15d80c1058e37cc01080e9058637bc01682eb1f7903060108ded07de37ec1618def058e37cc70080bd0576043c01692371a5634a42398dff01820e441468325060637a42d8855b1c720cdc8228de4818338042368df908e237dc1d284731bfe00841f78dfb058637bc15f8df1058e37cc06480c30182043c0178019004e0d3c8b583631bce145c0d586a50d521a84208840d0b4237d47a68deb0422198c01d83fb1b1d0fbe700923708ce0fba91fc46d0b5e1082038cd8f0aae116491c83e71bea01c433e8711247e1e6a39bc1e71bd1063602d855708b248e434387370f36063491fc42309e13986916822c831b48e423b8df91cc2115423f4035806a094c6f64035831a) (ReplayFast.packedGroup 6 0xb2c535433986fa2c7a0dbc117049e06da17bc4f5067213f42aa8b4f09ee2d2417b8b0d06ab05e477342f78672155427e8b4f16ce18ac17b4353894e35821a8c2f50f310cce2bc833285ef13f45b38b6301020b7c2aa82f71a5a408217bc57905ed0cfe2ab902086730b7c2aa8b3b169e2ccc59a80810c3a15e419a855720420bde3e182f70f890cd62bc861d0ba60cce3c6878f05ef1dac3b691bc85d708ac3b586ef224a163a16dc2690cb50b4e23985d085a3481c462817b1d190b363e187010ea2179c1ac42cb86f20dcc58f41ab88d606aa161c61121590afe2038e96857746a469988f485571964708428d89e2100c230841a84e7039475f426d83b2013c0eb425584d2460a08fc11f20e9090e844833a8483091c1c68cca83930dcc0e4422d823606c2114c04f015d085e2b0875d0a3508465d9858e840f170c13e82b683e311f42e941ed8c8e11420f3d03d022d074e2ef87b6836f0bdc7ed41ab875210820d4c5250ae906365b68b5d08fa2caa0b7d18b142d05b632283968257121c2b44129998214e4671412786f23c82092c125147e287427b8a2a824b04949018a12824b13f44a341219406281427e8a0c821f48ac19d410b8bf2181c19f410990be160487e410783e6254a07bc4091c6e147a075c5790ba6208c2c640cb86f221c2064c3cb2275031e24b8c0e818b0eec2028c20818709a417a837d06e20d5a060c4f9215502fe306896506262c4a05ec371171101f65ca819080e307fc2a8406f8b8609f42de405f8b821714009405d8c8e1914223844f00b7041405640358c2246d2008c5c519a50036662865080173ccc08840098b92174423685bc800f02340539038800b10e476440018002035406992348003001c6fb800b000211bc39b8dfe8003001c6fb80351bda002c0008de503de37cc91b80691c9637bc00486730e32224a000c005000e37dc03480351bda000491b8187064a002433987191ffe37bc04880e905ae3802004c0091b1e03040084005801a37cc00580051bca07c47b78dfe800b017c6fd8005000e37dc008922f0012363c26e84e31bfa37fc2ab807100ba37e439c847f07ce3a0a006c00b000e37dc0f781f30019002e02f8dfb000a001c6fb8069002200d46f682bf0012363c917923700b637bc0378df5007a2b4c34c86730116002c38c8df9048211a472583291be501be00383e71bed016e0028011006a37b415f80091b1e48bc02d80890d1600246c7805d0021017e0039232800b001c6fb816f00be37fc00880351bda0afc91780091b1e001491e8df3000e37dc03484551c0237e404987a680bf004401a8ded057e48bc0048d8f000a48f46f980071bee01a491b845908ba37ec7008df905ba2162002c0071bee01a40048d8f002200d46f68001246e00140bf8181064a138c6ff845908ba37ec7008df910b20b5c6f78fff0e3219cc0e983e2800b001c6fb80690012363c00880351bda48bc000923700fa061c2718dff08b211746fd8e011bf2001442c900904da0b5c3398df3055637ba003c00707aa004401a8ded057e00246c7922f246e017c22b8e0100de37bc04882d701d201946f280bf017a022c7be8df8817f07bc0618df280df00d40088e0107aa017c0378df305ba02fc0618de50082023c0f640c383e2030a05fc0351bda022422b80091b1e004415f922f017b016c31f406f806a37b410b80091b1e004401a8ded057e48bc2258035065237b201ac035000f001c6fd403581ee3802008cdf1002200d46fb401182de06dc03480091b1e09646f5803b04a637b41088001246e40fc6f780890586486c33987190482224c1928de5030e138c0088dfe806b001c6fd80091b1e09646f5803b006a486c6ff86790d7247546f4401187ce37d41f88dfd0012363c39b818c800f001c700400d8e3e3792004c2eb04ba37c4910806f1bca0ffc6fd8de92472487422b81e3099a0024006801080df486405e8de9000248dc6958d2900de079c0f281e11bfe37cc6f384e309ca37dc3358df908d6484420d866d06c23a2a05ecde907e60ffc6fb8dfb0cd637e405e806f80de487a05ecde9246e079c0f08dff1bce11ac063854a80df0bac2008de90cd637e422b8061244248e46fe855d041a1acc3438e010112488a004c1e3099a002202fcdf71bda0afc030923908a6000491b8e0108da11cc6fc8dff01160e9439b868f0d0e1a2c58886730e3a0f5c43084c9064a01bc6fe405da45e419a003c0071be2017423385d080bb48bc16e82d705b637cc6f78ded06523ffc38c867307fe0aea003c4670ac900160498df908b648ca000c02f000a37dc02e8de70002114c22f845b08ae37fc6fc8dfb0836121c4064001800203146ff8e01017a032405f805f1bca001c0878de903c61b42000c0cb00023802065d22f247637c2000c0bf000237b402f8de5000e043c16e82d71be637bc0f7832f208d02fe0628dff000a37dc02f8de5246e13142668dfd017e48e40648dfb01ce159a05fc05f1bca06ac02f8de5000237b4196805f1bca001c0878e01017a1b12037d0430fd500060628dff00020b4c6f78089000e0b346f8922f00be379416c8df303de039c08792370da213142a94001818a37fc02f8de5000e043c01680c90002380405e8249064a06ac6b6400184aa017c6f284c5017e03146ff80c9000e043c01680010356)) (q (ReplayFast.packedGroup 6 0x13d41ca837b1af1235e310861d11ad25ee1c883948017002c47087d68017037c033806304be089c005919311c335b469b400b80ce019419d837b001635b4400895f100d002e0058d3709ea35e206fc06700ca018c12f822712f6262406f88e1067636be1bd895e81bf2624031806704be089c07080df00ca36bc1bd85d11afe0cbc0784daf80ce018c12f822712bd36561a287d69b1f19641ce4d799f2620523f9c06900c6100c40a87ef0fe611dc27d8fb69ae718b431a490da1d2243249bc373099d083e29b84cc8413019c03289368177083c05d82089adb144c87f4d2580ca018c6924d2980ce018c1748d289a7f1fbc27c87e88d871b0c0884d3b8156171415c4d3780d201940888f071f6134b62888153231d34ae113892112be2462694c23704bd349e03280630a160662692c14b0321334e281850d0221303e0ac8e81228d1a8e29286a297cb0a041b648d18c1e2222463d11515e60de453d486794d20ddc57c462d8c3e1884463420b91a2219c49d862d04152f8e1b8837314d52f467de85b89777144457bc1531fa6463c1118d370c0e2eec57b4bc78b6e16f416b91048da30b5436843579c7a0d5a57bc5511f860f1c57b4bbb85f634da598c52d0985232646485d29423284459f84f91661251e8be894717812ece3708f00961f2bac1b78b0e975b33b429b8cfc973b02240438eb6972b183c3088cb0966b1434599c525098513067bd84c0962740ac8604b1199fa34344728cec897f158425f455986e6156257bcf7b1dc5295e27e8a88857f101c15f8a571c1d29fe323839c94af10ac74e412b8b8a04aa23dc47b08051a16037846d0d0928ee5ea83e118b9287e1b9836f1505280e2e1895093b732646848cdf09ee32f24bac5c30b0e09ec2dc497392e607a40f181ef1d4925ce4b981e103d639da4b9ce6d1cd125be4b78e7f03c239d24b7c1e903c63ab24b2c2370645256e27c8a1a8f7302443dc49478a7e2ed2480c8f722c2193424d86150c6e16f411091c50ac123de2c285870ac1232621285a4916718546e1404b80c6012c8ba48af86de295a456c345139d224e5b1895f16cd22061bc8b0e8e372cc417b8b388d431a8438d887c90e30efc858882a889b113479c844690c302ac2e29090909309ec2c3904e80f701ec12f482f84f6089240ec49f02b9203628880c88fd7188c29b86548f6f183c86747ad8c1e47722acc495034200d43db855903911c2e38587a28f2711f42ec478389fa068a3aec179241d1ce65e084fd17491cde67c80330b0e11e2393c46d08351c8e04682b08e3f04b48654719805e00740b246eb8342125447b9092876b13c41da84ee85c3036467c8718841b08cc11c803281f703ec17086eb04191c66317900f11e51c3e24d81668e171cfc0d146f3943a26b409b89de8ddf097c7bc82b08d871b0c78246d18bf617cc300860724611b368478bda8d8f256c1b7837715451b161bb83731709048e0919226884f25d43628a78813b3dac7b88e471bc2109c04e46c592ea0dcc5c446c18c36444a2b0c14102a200ca231c62308c50cce19985608d67189486b46a98c3a482a352c1e3241117b628685ec8d43116c78943a3884a0e8a2a8c5110aa111c632c84708d3f1964417448d891a026222bc457073d1a762958a1e88c314148ae443788c210da348c06711011a3e24d914c83eb07d4800468988d638d2343c3031c7119ae30689648cc7143c3d6465b8c26485a31fc613220118ae1bb86c08bcf185c69d45cf8a4e22b22e6c52712dd01360f49110801f1a6c6b9800f009916d62fc8f9e8b670efc27e916c8a37157c28d8477080a47f22cbc4770bb1160e33781f08ac3004c2e28f8e8997132c5e88597177615842c145af877623222cbc597175a132c5e88be517c61aec5ce847d230e45422cbc58309962f4427e8be48b2b0df47c943658b8a0d9484b916a8b072f9430d84cb17a218d43d08ca920b62f1a2b3c5371ad106fe80a81bf1f91042e2488e4f0215158627d8be48ab70ba41ca455182a20f3c25f454b85be45ea265c4cb17c9134e30887b68997276c28984cb09a62eec2a385450c36183429888af1166196428b8a7f115e22cc1cc839d06f643746ab837915ed145e32c85291b5e1ab2269c4d3175a145c0b48ee68a2f196427c8493099614c47fe874a89cf0f1c25d44d38a1e22bc45987ac899f06844b944cd892a068c28e812d1eed132e32c89db1bb2132c5f185250a522eb453f8611073a0b7c1748af706f22402265c9db08ee0262253c3790dc511c629290cc88d3163c37983e088c716042cd445f86f2025c7c282a488bb15e48108d3f10c5116651d88f4889716f42db82d70ba110468ff85d287ff14ac25d43ef89de04641a143e3850208921f0c2f306de0c621ebc25f070b0b641244357809206420e2c1c50ac10cce2e08f8e85ef0ccc27e838515fe15545a782f706ae155c7f48b34870b0ccc27e8a110aaa2d3c0db8aeb070a0dbc58783a7870e0bfc40443858666183417b891086af183448085d90f1a1dac1a28aeb16662cd46c882271f5232bc587837314b50cce1998afb16760bdc1ab8b3b09ee2d242aa8b4f09ea0d521abcb670c46184458682f116c615e42ea878d0ed61e64253858c86672cec27b8b490c2215545a782f7036e2c345b3862b01022d8c2ea878d06661d3412c8fa9195e) (q (ReplayFast.packedGroup 6 0xdd45374ded86de0dd458b411d823a057a028c05100aa07726f5c30906ea219a6f4c50d0a2d286e8c48a1a9bcf2e7c2658409179137961ba836f10ce004c58e4dd99b1e15d61cc856f0ee615d26e1c0d301ce123a6cac64d098535ee28184ed03fe472a674c38f19d135e61c78398988f311427d8c46956b42a455a4d73a16a0ad2496c92d144535b64d38a07012e26fa6acca1709f2289269fc409217d34de1bb813709a51d2e27d8a2482d3124c29c874b1ace04b40b481909a5b28dc27e8a149a570f1c3f24d29a00a0cea693c019016133868858ce09a4b2c4c0ae41a98a1e06a267cc51103290a5e14b8ca299d305d419d493b82b624ea669c52b193f314c25e84bb07921582629c52b093a1b0c2b083d109852ece0a481909627452c25e49d1939e13e44e84af78ec215d24cac11b0369262617f838720b242da4acca3d09f628a239bc6370e6d0d562838354900320041cd493b828e00ca49ac4970a7e24da267c4970a7e133a496c4f91429248618190ba9233144c28b491381020534288819a921b18e403480129203051426048f7844e34ea343c6871cc923ce3e881168b2f1efc3d485310cde165c84148f18236057a476c3bb025a451a473c0ff0ba523861bd9056859b0dcc1be90c90a6e068416648d78a4a235a387c5010e1d235e280856e91830de4873483d82b220f47a74705815614bc0ec470384d2477a36ec2e91b1d18b6293862c8a2f3bcc28b869e878714bc1e145918af61c0c38287650dba1df42c888fd085216aa42cc22b07c1215617682e701d121360d68800908307ec279483d82b23a0241cc1f703ad20d62e282089063089c6c8400b80162402260c00b09811ee600587b8905b002c58944bf801612fa414c00b11ed1cde0058736841b002c106456180161582170c00b05c1145e005851686cb002c1b2411f8016047a168c00b05a1001e00580069047002c42c4815801623ca408c00b1061201e00591949003002c86e47f980163f0a3f9c00b20711fbe00590648fd3002c71d47b180161ec23f2c00b19d11f860058d7a8917002c24547dd801633e23ebc00b20591f46005909c8f9b002c8b547b7801645ca3d7c00b1c95198e00586628f4f002c3d3477380161eba3b8c00b209503a600580e88ec3002c7bf4033801600ca361c00b1ef518b62e28c52850b15e4314828488d308ac23445b5904607c22d9c5e31055157e1df85b30bba177c3b8858c895b439476f43c3815630840ed84052281049e093888c8417171405582b6841319bc49a85d4824f2ecc3b941118812230206ec5312105033e13e910700dd01a630480438016010a033c13f00cb002c64f4063801602346ac80331ef600961e483fe8043002c0aa8e22802b196c3e2400b8016096400a80dd024e0084012806902c50096104811100c60374067800b024e008c0338065004a005440a87d707a614bc79b844523261e7c19d42098386002a088c617024e0824256881480c7018c005825900d1038612c8fa880d30c742fd86071f52037400582e9024e01a403288150fa21f8410583710cf613d42778d3e80c7018c27a812707862052031c12700160ba416f806900c6100c23b88110fa220043eb88070bb208ac4118d9081bb033c07080dd0a5a157c8b08c0f19a604442a9869e8abf033c296855f19a60fd44c286c28abf002c067815903850f0e6ca855f0fb9033e00582590786033c0938021002a0c8c18e815f0bf6244a1e1c3c3019e049c034806700ca1f5c8c985b50c5e157c27a84ee819f0f0c00a8021024e033c0ae811100ce019425685b50abe13d47a78d3e8abf019c032833b06f6049c6bc44ada3261f5a067c00b0386033c00581cb84b2045a067c127004200540af80cf00160ba405683c30f9a1f740e5832b024e002c408862d05be0ece8ff85d48397049c3ee87ef00160ba43e8806900c612b427a84fb0ff2072c04b83b30fc9072e034806700ca385c7038e0d1c12132411881ca895b35cc3d2812700160ba43e8860d094d0ece1e583b28787049c40a43a187420f0a093cd6d1a4e049c0058259095a1d843f487b70abd1fa66b68d2709ea243457b81108f6f1d6c3d1860d0f6e054c08847b78042005441481651f52433c47347619ada349c3b044ad801609641748d6d1a4e049c25687619a4a0442256c7f909fa1d6c3d1873f0f4a12b4096855f86460442256c60d1b1a2154253882c824f2384005899505d2096416f8d251fa23ea4420892d059644ac41a40df8926134a005c00b1b1e049c07080cf0ff2037c1fe83f51a5a123c35d87f281bf049c06f87f900c6019c12f822708ee01941fe820b095a1d842af85311cb606644ac47618ff2019403184fd03321fa2256c75f0ec21dac3d2863509fa24646c88920824f363c00580df00d2019c03187f9024e100c1dd825f044e082c25683cb15ee204440088070fca11f407544ad8ff243fc3f484fd0c6a1e8c3b5873f095a178c2c888008417186477888d6824f13d400580df00ce018c4c48d250a1634a412f8227041620b449d812710a9082e113850b0a22349427a806700ca187c31a87a30ed61cfc3db883904163f4c19d812d06f62134695483989ea187c31a87a30e7e14444c0812d109a0e541bd8d2a8f6f20e46c8883c841718d43d1876b044e082c4788d9111d9082e3db820a9313) (ReplayFast.packedGroup 6 0x3dee67282cb14a23dec8df85d89ef71e348738a4699cb1d6c7c287a90f2229a23cac2e905ce0b7c32286471e3212ec27a83fd07e211441dc84051ef60b2c5278e3119ae343c67e8ce50a721e52807d00f138d3dee306875b0f463dec3d4500fa02e3e145288e6b053a2c42276cfa9063a0bec14186050bf6181c191812d022e403c0ad902b073241fc6b381ff236613b2815c6451e3240aa6fbc5fb07fa0fb46fb502ba0560d7c5a790170f2e19bc2ea8a1b14a140ae1af8cf514d217a41654cf58cd61e5c3ce87b30cde1bfc3a285d5181e068c67a501794d2298c14e83d2a01f0c7419181170da2140c37450018b823c627ffc5fb0c0e153c2794f7b8cde3dea5f1d1cd05c70b8c68542cb97c60b2c5524ffd95ae33b462f8ecd18693fee30d8e479c8e19ea7f4c47501d13f463108efe9cd739ac61d4fc9a3ea0cf27bfc60d1efe1d6a7dbcfb709e530be617861b1c8d3f0e23e87329f6f062c2744f9f81ce0e52761c38507293396531866b1905107e672802f083d37ce7c989c69acf045c7d48390850f052c0cd422d825a0e641bd8a1d147e359c5154221850e18e430b82211d8637cc1164e4787a64814531428785f2445c143822c9c5f3a7c84585bc9c2742dc1c38d2893d3391c7178e13065a27a2078c449057e27d419680f09cd734345708c651f3e33ca15fc2bf1562310c5958c7904d20684735453f945614fc51a4fab9a620e723cac47d0f293e7e3078ecc9f2f29fc25d4f8f8a56113a7b8c093082e1fe24f4c9e70a7e27a278cc0090b713c5e7498565001216147d34e938b7216ec04980428ccb27d44ce89b106f219aa1ebcf7107310cae18e82fb07ad03be077866481e33c6419580f09b43368419683291d2536866d08f169f0b2c6433d4dbb99ba32ec6dd8d0691e329bc1cc41e79fa6079c47890b69eff1e8c39f87a5096622043714f7b85be0ba43a685d514d11566308855890ff21fc4464f778ed61cfc44684af12393dc618f812303213dbe196907c87af0f5c1cb4f6b8b8e44742244f4f99ae3d3629f8cec9e8b19647ef4f3d96c2104279ccfdf01591b9630283b881cf039c37247958f2a176279ac31d063e01547cb4f3392be32ca438c57910e1253e4a7806c9e631dac3bf88f523721cf20e9c1d30cf53c4e30f84fb0cf50d4e30683530cf530be617867a9e0f48345814f05a1be3012461c53100d916ce2d988c29e0313e425643c383463cd409683c2856f024404682b69de3141424d83fe9c6b0bbc8764ba39c6a2e8c27d8ba69dcf053477e8ee39dbe15825a2d0490805199e2bd858d168a199a76fc30504f23afe1b690fb04593a561dd812d166137be4e784fd13a931a6634847d19451fa639a87e90021356657f81a316012e560a2820c956b17a47c98f1b1aca174a368c5fb1bee0f743f0406785f2019a2afc4fd0abd0bae1ba82ea8ce30dc46f741a98cb206a2320c6410ce10d7e3068b9486630d7c36841238662048a34ec49d0d39230e30988c28bb7184c8c841d38bb6074a559c5c323c12a866ac8a4c85470dd41514807a2e2201a54ccab509fa13ec5594a6782960752440ca6706e62202533ca9906e2296a0c1cffb21b2060a1e9c3d306f20dc455043d396360dcc53340a38b8a028c74a4057875a015c1e94c5b9d6e213a624c08100f9303e6248c0a81872d6c6828c2b0186316a3e8c93b0fa20c8a473c6210c6a1ea433787a30efe48142bd8f930bd2169c1be88e68ff31f843fc481f903e303a032c607093e12740324eb7879e0f1c49d86c321313a361b88375171d3a2e1ba89b386de26ca0eac07d0a5e07526f2c0131bc90f0e1dd83c29d071b0c44b4b1795960de45aa4a6394c62a741bc8b1694c70dc41b98a629d0314b4281919922c22c4c0a283c70f9a0834019827906da07441584de59bca2c765c7837115f12a8e373801294d32c74551837114d12c761b9837916391d263a48a3683ab07540c880b11c7a3f7c32381d69ceb13f45ad47f98ff200b40324c4999722ce40618c489cdb144c356808114dd20f6286883c95cf07fc6e7406780ce2602537c18503f606620a7c23b029d28a628989848b9f19642e7495b92b628a2529cae714a60dc45374e6993d613f44f24c119cd230446014e6989fa13ec5ff4e61868a396e61584fd1815393e27e8cfe96e72de427e8b729c970d144f74e3b94fa0de457a4e398a2621ca71ac4fd09f22ed2716cab709fa0a82715c3771529388e5e984fd175d38460cd8119033138361e584509c0f0f3c02a84c299c31b0c273815d00660f1c26044e78a2212f428884e70ac132fe65f8ce09c032f3427e8ba89bff3de41594c9789fa13ec64b4c1189f230426f8c1771c563ec21f5c3eb077130be2ef86210c3a467c6178bf8852f42f414b4c2fa1e230ba58cc61d1be104a609485371e7929966ff8a6506e62c626ffc37906e22a7a6fed0d3175537ee61384fd180d2fae5f684fb17d5303e0ac8c0f063e37e61e783c70fc137de30382fd068537d618e832302aa1f826f6c1ff03f613aa5c5cded17160dc4579428781c60a1c6f9c38b0cb92b9e1bc837315cd37c630f8621182906960d284309ae735cc1594deba0f627ca1abc52d1f4205340ee835703ad2d362a388d680a72d34029819e90cf219c6f58379150110f6071838b08790b365788aef15ce0b345294def86f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18f432385e70cca00ac06d85d11d261622010c04b046e258c11a80f10042043414f831b00fe13b411d8617072a0e2400985850c7218c41d68e870442017c3eb91fc8443004c1ce86450c8e16f4225836301aa175a086c04b046a03c4276823702b201fc0c1810d024a0c241ca83850441057e2c282d6821b01fc07881590a2901fe078815f009608dc4b184ed063608d401080130b0a050c14f817f07ba05640968227072a01fc2758fad1f121a242e585bf0b6e0d8c46a407f802616141ee84f507ee40cc20284170832407c3d8807f07fa1f2c086841f012a112422087310eca1d041db4295852a0a7415f82e2852b10d4645415f809608dc4b1823501e200841ee84ed02be0a541ca42bf86e2317a14ad07f01ce3d7c275415f809608ec11b8963046a047c078802107ba13b411382bf072a41fc7de80e720be057c2108f5f09e617dc14a442186f610142108b1082bf16140af42d78b6e16f416b8e2e889331e43e08c6e883f32ac6408cfd10e2340a1dbc41f1b22291a15fc4f509da0a6680f8394852b0fdc819415fa11616e2078c0f1009613b40af8237044e0e541bd8701072a0dec092829880bb01743eb8fab089108867de843a82bf13b4111804b046a01940a387d1078e3e5c0a38223009608d43e883c700ca03c427682370476057c318831b0c2e088466285490c620e744e3863d0c120edc2c2805d0b923fdc8628f571e860a54724415f81e218c427a81470446012c11a87d100ca13b418d82370476089c30b815f044318e4034822082bf0e7431e86090b0a3fea078c4ed009608dc11d80f1057e057c08d8f9d06f6089c38082271f261e7e696895f02dd1c06449835f0e0116ee449879f1d62257c2dd47cb991a343c689887119791e7e64380cb15b91c0652684211d6216ee8f58ad68843257c52643ed877e32f215fc04b044608d453f866481e3012c11d8235044613b41ce86470cca08dc18d8f350e0203c20d5d14502dd03c61ce8f9f1d86057c08d802f0c8e19140d5854f09d63e641f383ed01e201741ca842120be2f42078c02f06be089c862841b08963fdc2e482bf0b762d3c069901707221b8c3b2832d01e239aa0d5c11b005e089c07180d11b0a3a7c2e885bb0f3e0f9c1fa8f2f09d6113478c81aa8f3f42442288f1907da3cba2ddc02f06be2114247841b0b760afc5a790170dc61d941968e6b111a3ff2196cd2d1b2205ba15fcc2f1cd627d415f832d1e4d1c06276839d009608d411186470cca0c6c79a823b046e047c7cf839d0c8a191c0af87010a9e13d4017835f044e0fdc1fe83f109e617dc4bd80d3015a0e54228837b20be3ef472e8c2f05962f8c7354701805e089c0718d851d3e13d41af83f707fa1744228841b0b7630bc374c2cb1cd647347fe4665828e1f441e3916089db0964025429f835a0a7a21dc54914423a8c79f8f6f1e49107e67881a3196d104e32381d887e748146c88a48853f0e2c7ce42918f521e5c3ad82ca81870efc50e409d8c361d6c33d87a9107e29a2025c0c3083e185c191831d0c0217ec30282fb022e088c04e804b00f2181c20083fb07e61b441dc8291103e422c1598f7d024a15245108f7485230e7437486470975030e21d881f063a17ec27681170446107c30b83230c02181417d809d009601e403f86071f520fec1f983b9018605567de83948187152420281250a2a04b414f83950826417c06181551eaa3d041488f0c81873e1406182939eaa0a4c7a0429f824a1454058829f01861992276c31d022e088c04e807908021b4221dc31d083e0c8c08b8223013a01e4303839d0dd2191c6fc8401097510d665d8d1110e2343220fc25d013909ce6628f74849339ac7188b10813b0c7408b82fb013a08b6761825e82ab3fbc7ba40c3963226dc3b38493101e2cf204ec31d022e0bec1918fa905ce0bb4174828309da207c0aa82490186060c28a812504e641241f383ed013a47f4322822d073210761bd829994421efa04ec0b1013909ce276881f063a030c08b818304463ea417d8df50c2e049428a82e705d20a0c12482ed0c0a181c13983b9078a0fd4764809d8a92288404e89e91e7e0a6478542738c020ea4201827308ee14bc21a879f1b4228844fa915113e509ce302860708060ee413988228187045c1738323063a088c17e8fa905f60ba414184ed103e37d40aa82ed05be17ec3028607025a37dc1ee86d109ea0fdc1dc88b30186104c20f40c3880a03a420e852f087613cc0ff83990c8a030a21dc52f080a3f2c0ec843b01871f2c3ad87a90cde1e8c39f87010c3619ec2ea80c28f972c443ca85d50f1a1cfc7988cbb034633ca3cacb6d1a2a319c61e87cb1979030e3ca80c3181e0dc43c18c5491673c6420b86450c9a02c47c581d88f2b2d6c59c87c116a119965ae8b530f822cea276c2e906463ea418e82fb05ce0a0c16f8117044604b412984ed03061e5400e815b024a145416f88b30cca36841bd8df306be405c67a48b38c0a3c64322839901ce159472e4795863a045c11183230dd237e43f082df05ce0ba488f84ed1f520bec14182fd0c0a180430387950732039c2b2902b1166193425d84f507fa3dac202900f0adb3e141e9856d14c922ce1cc837b05be22cc7bd8f3d116a256279eca51237e3cf2815c28305be3c5c2e5864d097613d47bd4e038eb63e143d08e0314c9) (ReplayFast.packedGroup 6 0x29bc17c83691c7a066209fc06500420be4349806707ba37c40178fa923821b9c0a781b106da0da416a813f00bb0f147b8805c827f019417c802123821a4c033802f07ba37c40d8836906f60db41308bbb06be3ea411386e70b76008403291c105f21a4c033802f07ba37c40d8901f06d103860328fa9044e1a4c01080670b0a470437382f90c6e2eec0a7861709ea142c1af80e1073a0e54322837b07160e243188f1907ee3a1c130805d1f2616ea070c0e100cb00840328fd3027e045c11a814f028600cc04880d904b20e7473886450219050e0328117046a1b5c2c28143073a0e543228fbd071a3c620a1c1cb00cb00840a7808100ca479c0a5921503a901960328143004202040aa864507ad05560c580650042088c1918965029e1fe4018815502be10642c28c010b71062e03281c282870c7c2fd8607064600840a782230ff20f7428584e904b2050c1cb80e71ebd050e322814280cb0194224806503160c6c11b8021029e088c3fc86370c2e191412c815f0c623a1a0c5c021029e088c3fc83dd0a16050c3228448828708dc010814f04461fe42c280310102062c0af8f710752050a0c5c02f00620b9c7578f1680cb0084040806505d2170c04ecdff04bd019618e8021029e088c3fc808100ca027403f818b11e104767bf811c831700840a782230ff20c740328081013a01fc27a839906f600845dd835f1c06060e1658cc5028d01fe2fd860707ba3edc573839880cb0c742fd86070042053c3fc8585005e00c431b80810c2e19145e38f71075e0ea420c81b500ca152403f806d0287100c6e180f185063c62036c18b00d901fe322858500623ef42dc82dd001101b61ca820110a901962fd86070a160ed47db8f9508050086036896500420c8c11d86171fa6260418f860101e208d4111806500fe050c0f3837b0305050e1138659028606aa0f3c6591fe906ae30d822706c506061cb824b0675051e5b08d5682872a844ad8a61125901b60108d8f04b201b208ec2cb0586326c55d8ca1099e312a032c5251d6e019442d406d8042196430b831d022e3ea430386010bf6181417d91f318b603c408e8079013a0ba4036409d822e0caa036c617063a1814010860705f63ea408b91f318b617ec30080f1023a007432c82df05ce408c0a181470d5a0dec0738dcf0aea07fc293806d083611dc2e885bf030602742cf892312b60a744964147822e00847d491f30c2e0c7430382fb18b6180407882e702860b7c1af812d0cb213d40c08dcf03fe0ff42b8852719ca051a0c1c2cb135a14fc51a89f5143a1bac50041818d5a00820bfc73d225216920acc35f028f1f2c3c8829082870c742fd8607022e3d1428383ef07be03a46fb854700d903c67a28d8f05d219643568d8f0a522f0c6e781f703fe076446a84430ae101fe28386d08097123c16b402180420c7c07889811fa6012c11b8963047608d47de838500fe060c303830909da0e7432381430a2a0fdc2604143897a049421d407f80420c7c17e804b046e3f4c4b1823b0fc226041ee80f101ce01fc2fd860703fe2102078c2bf009501fe0bf8ffe80570b9c1ca40218042012c03f814300560e1c14f83950496398a015c04b004201fc0a181590056145409282bf071e06041bd85491f5e3e4c6628ea31da20964127825b03d23d4c792840b1bc100ae078804b046a08ec010807f028e0e3411b8fbd071e0dec3178159063604b430b81e704420a54301858900560f741d682d10a620b5c23b87d70ee60a4c0d58a51228a29320d5c1ab14350a4e2e4823706be089c3df8893083e0a4c3de42d784b6100a14ac2210096051c11a823b004201fc0f3837b02b20c6c1138617105a0a543cf8a4d132625fc3119176852b08d411d81e7046e056418d812d044e0b5a110c04b028e08d411d802100fe050c1c681e7046e3ef418d861704420a521dbc62308210d0627e87ec852b39c441640f1809608d411d802100fe050c0a3838d046e0e3c3178159063604b411381e7052a03c2171cfa70a9d0b5e30b85e7105a124473882d7126221ec47d837109a50b5e3ad87a30e7e3ddc2578926852b13d47de837b0c2e136c26e84d9044242bc2c485c900563ebc14a8fbf0fae3fa214ac35f1f261f2c14a889284431614021810d205e023477d41e784b23f8a0a3c0210c5e012c18d8fc8821b16147498fa70ba101fe0258237004204340f3823506363cd403f81471f7a0e340928221068217dc30c82e28443093c025414785ae012a086c021021a1a4c1c38065086a00841c3804b0a0647d4709410d804201fc025831b0c2e0edc0868fe10bf217fc301824f0d0d04361db8147004201fc025823b046e08d4113810d0bf217dc110843506f61104323804b089309641ce444189760eec1e380331ce2240c22082cb11a225fa220c95f0e9110d60a3804b063610d447983c7051212ea21ac0d723ea1ed2210c417055d0436086804a876f13d4110c147004201fc0258237046a08842fb8619057e0e347de82e386f6089c12c82e286c718d43d1876b0cf6298c6c88a6485c715241ce86451e3200247238cc5059636246ab42d7849e0cea15fc25907290886025802100fe043618d8fc9071e0604078407f8042012c18d862f00fe3cd4078c24f068101fe010804b046e08ec0a3849b0c5e0c6c11a8fc9071a3ef412c839d0c8a)) (q (ReplayFast.packedGroup 6 0xd9604783648213188c08443b5876a0a823b9c99b06e6272a398c7a30f52160c38046898d122e7a380ca71219e2e02375caf115d2157c57546d18b862144103809f011a029436887b10d0a181402181af11b1007613e8ab3003200743748605213e2362374c06f0d0a106a2d9c76b0b651b9e1bb836f15391b961bb836f133d19c630a86708daf3414644855f19711b4613e80cf06d643ac236884c8d9315e42e9882b08fa2e9a34cc76b099623d42bd877f1192132c3bf8de70e791a4e8ec868903e22e9a344cbd30abe2eba343cacb03e22b52338c6370b86262a332c9dd03e2275231ecb9b077e2eaa2d9c3bf0b651806463874c8bcf12142a2809889471964284856e82f718bc0bd84a32395177e74482b281f707cc07d45d798ea13ec63e45d1848a20ba2dfc52d0cb23bcc2868af68b77132c1bb8adf159e07c455645b182ca066a2d6c4f30cd5094612881988b4b19641c3839a8b1314b48a745759a4e21a22b6c5e91bc915a629488ce88f318e417f8387224213e42fb847889f30bfc1c38e291e8e08d2279ca530ce20ddc45744ed88e240d40d4418f8936141431781792395053e0c7814e89d7186c306843e8407080c0cc44df87ee443226ec2e91fc5136659b8b5916360dbc77f44cf95d20dc45c043ef963a0fba05ec0bd15e111ee577837914ed11263628a74888329cc8678b82887b0ddc1b78a8488770ddc1ba8a54886b144425f441f8cb215bc364839488172ebc0d18bc887df2ebc5e98fd116f90fb61eb84fd07b70ed453c43d787ae0ddc1ba8a5a87af2bac1bc8a7283a704dc0e942c1858229c21e9c3d306ee0dd44cc43d3935e0de44cd43b586f20ddc57843ad868a2e22160c37906ee2ba207dc2c101f501a631b8068870b1f5c22841058452041420142bb8576271a1b1ca3508122832195c505115104e609c81928493092468b4323990633b42048d0c863f11ec04c431d95a22d9218dc60d0dc619ec3a085df0c3e18842578bfe85fb31143658c3e85a30b444fd42fb8c1a244214fcc0d053e306a16ec3bf11110b5e24b851885a313ec4fc42c5a142329a161ccdd1a0e13dc65d42bb937a13ec4dc42a583e2284a14fc4f718590a5665583bf19010a4e2978860852309f475f428b8c4a188c66842878c1e41c2078c245048e03c2141c3ed191909ce66d8cb709ee340a133c2a5163d092e2fc909884932acc02782068477142c8ab42378c6a1e8c39f876b240a364466c8c85215632ca11acd2906d101ee03d80e8844717e413342218c3e187466842018af2166a0f5c4730895016e02d844683cf2d1422341cb97d22fb20e1cc4709f213f462641b7a04243e43e141b5834612cc1df8c7883570f2c54d418b877e417441540678a56019a0aac58702a9061626f818482ab010c0aa80911d2500fe01f8fa7239d060e2bc85991ade163a0bfc3291afd057e30386e482b31e5c1618ecf0ede236a069c0d301aa17420aac5c9008616c42d680d90219053e02481dc82970ebc1ed844a8207040c1594143949a257c523413f890e17042b4411d8c0639c4361407f8af20172036cd030a72336a033c63720e50176307909a80430084040805d0a261ab46c7819905ce07ec12c8d6680cb2dac1bc8ae080bb0084032805d0dce1a4c55180671f5210f401782f903621e22006ca3100190196032806d00fe33142a4805d022e1b5c7fb8325061217247a1824f20fa3ca203fc06d0042019408b822700ba1b5c7ea8bbb023901b601081b700cb00840328bbb01020a1c02e806d044e08dc09f861b1c8e01fc1bd814314c6257c532414386be1e743cb8ca90ede050c7588cac828747347998d911c9d04fe1af86e8823b0d7c30d8e471422276c54c8297094e222c09f407f857e01b60328021029e088c3fc803101020c8c18e806d070a097c1c9807f11e101b62ad8021010201740a782230ff2019418e86050bf60bbc3038323025a2eec143806d0a9200c414585c9005e06d41af811d13b604fc1658cc5173a3c3c1248e511e863d8c7698de308aa0b140f5803b01f21a6209fca99052e186c508901711820a743e18f1b198604a451684950a3104762a485c906be0a4408e877b04e60eec30d856d1c8e3e142028a6314ca0ee42c590d480db04b41af808107ba3edc27785311f2a100c1ca83bb05be01b409f82cb12221e5209fc35f1076298c440901707a613f415d8b0281c333fc27e8cb280db0a447bf866f0baa1e52032c02117760d7c28584f500ba0194113823701c201b47fd837b030503860a7808114cd01b615f80658042142c2a484f5029e088c3fc803100ba2eec0408323063a32bc09686070c0a01941c2825f07260fc41fb83b9080a0ba41af82910efa15b40bf8dba80cb00846578323132a04b45dd82230a1613d40a787f900da0e641ca83db0c8a191c16f82e9223e17241fe83f708ea1014228856d02b101760328fa900ba0e1c15f405d8042038402e814300c90176032802105f21a4c03383dd1be2185c2c28637029e2604018811f0c1204fc7d48227005e47043738bbb03620db41b4826105aa01741bd835f0b760dec30c835f029605544af8eb108221f0c634874d09fa2c5a0aace2d02aa0bdc5ab415581960de463e8eff18d5052e0a58155019639d438d4155a3020a820a5cc7f09fa31b209fc13f01c2019401081438102) (ReplayFast.packedGroup 6 0x7c43e840cb8d2602641a2802b01962c945028bf50456073c638913918f9073e35384610a620f5422e8c7c819700ac1508693054a13d404c83450c1a1b8c3b2869901962d6c5ab80fb8c1a1d343c687b30d5e1e7465485d311a2176c758902105f610ac07d81ce8197020437187651f8208ac8e88f1108be032c02e8d9107760b7c13085770bca097c18c8cff184e091c0968d951e311a664de822b1b2228e2349c02b00421a4c1da8867058211f41e9869905be1e4c3c58ca920b611ea34cc08100420cd471d46938042186c306879d0e761a645cf89cd0d2602ce040802104be02cc5cd46998d3218343a6878d0d920084306874d0f1a1e7439d86e705be1e4c306879d1952416c5e446e78102097c11f861b03e200841008bde8d9300840f889dc8d330084015860d0f3a1cec30d8bd313aa16ac349c2df05f516ae040802104be02cc5e742a58cd60264015875b0f521e843378ca9054a0ddc1ba82a10d920ddc1ba869305d21d6c3d08ca90c361a6436b8adf0b56444c13083bb056619143269161158624947fc46d78eb6160e2c187a88b571d6c3d1877f15be15ec2d586a388122b2234cc75b0f5219bc0f884408d271d6c3d4866f0042219c0f88a58854b1d6c3d08ca90f5219bc3358021054a0b044428887173e0a3c55a42a58eb61ea433787a30cd60084015860d054a0ba434c844110a21cc421342a58042219c1da847d0e6638ea04cc099054a0084015869309ea0a5c7008081068a3f5c7824693813200ac349866b06ee2aa43ad8e6f0d0d1a4e04c802b00422f345ed8b9908fa08a63998bd681330264152802b0d261a8c174822906ee0a8427e8aa71572020423e8335156d08a601586930d460ba404c82a50c1a186c3cb87b3068a1dec3a282290dae020412f80b318d51b5e30d84fd0102097c0598c7c845319bc3bd876f00561a4c35182e901320a94373870103e20ba4040825f047e13d40158c0b193232d40bc90cb08c63f741148a030dad1c063bd861b0102097c0598ca48dcf13f41df882b0542178c48b46a38d26008401586a307ae13f41da46a381320d14349802b054a18343cb876f0d461b9c590822b1b2231aa373c4fd164a08ac6c88c7c8d47183401587970ede18ec37a86a30e3608ac6c8858f180e32942f284fb06321c7c64a46a38c1a13f41df82dd1e222d5a349c09900560084349866b06ee0a84147875b0f521e843378ca90d461b265578827104a2ad2351c7a90cde1e8c2d981f115711a4e335837706ea0f5c3658a588133008401582a50d12186c04c869305d20c7c6fe87770ef61db43b587c70f1e174c32886c90aae2e5a349c0210d1218341f6874d0eee1e3418f832785be175218fc0210102186c12f8dfd016708fc10040998c36008401586890eb619ac05987a30f521e8404c876b0efe19bc654828f05d2214426586930ae6221455a42a580560c7c152832709db0ddc4d343279a5a19aa152c31f00560a941bb89a513421b2c4d142a580561834335879714360484337816f05ba0a9218fc02113ae008401583270d120c7c6f7848d80420264174861b0eb602cc3d48387234a123218fc021063d12360b682090995110601086e6864f0c9c015802112820d1473487c10d96278a193c02100560c7c1e982e91bde250430d863501661e8c3d488510ed619bc265869313990c7e0158def0cd502ce30686350f4611048728700805702cc0158355064e045c0b2c0810a260664708819b02ea2d7c38c8165002e1ab41c68761063d0c9e2878081033205d427640b38cb23b64015811707a60c9c32c860d016629143ce8797195219bc2468a40899324d4517448d8ba6408423b85310d4502ce0158117091a0f4c19380b30c1a19ac3ce86e319521cec7e087650fc226e44e085792042132443147e184563c4402e83bb0bca43bc59a47d194963c7c4e2448d8056045c05989d7135e266c46087c309190c9e059802b022e0f4c19387cb925a19aa193c02b022e02cc193811707a61f2a193c9d1064e1f4204cc09907ad1f464e8866a816700ac08b811902c21f4470a8d6d00023d1405947d18056045c1e9802b022e046417087cb8c1a1b8c3b287d10f9626d478f8a088fa326dc78f8a168f970efc16e8f1113810b8630689cd139e0b744ec41198a1a149432c870f169a1a3c43683c702ba009c08c82e115ed1b9e43389690d8d137e36e80211036198a242c6e712290c9e1eb88c701331b2c160402b8dba196404c8525090a13d41938021128213d401583d30c1a1d3437187c30eca12341a289b11e3e27ba246cc9120422762015c02107a6149432c919911ae2d34347853102ba3514013837b00562bda242c0990a4a19642868485064f11c4040818509be1c3a04cc021091a02644a083d30f8218cc306874d0dc61f0c3b287cb1d6215e479582dd06a60c9c4f147cb9c9627623e0c8ad13c9123604c8485804208b204cc0210102144c04c422d87a619aa04cc19b1c2206640b28b5f0036005c04c818503fa138c201876105ce08b204cc0810332196404c848d0ade121414490f31b1d02f677c80bc87c7161c1f1400f865e003a033c61500cd10862c28420804b1274012479f89363a023cac49b1af5002e005832a8f230f9c2304063809e018a142c60f05091e266f2886680a71964029459184561642007c2c7001d))) (q (q (ReplayFast.packedGroup 6 0xd14005822717ea2a1c1bb8bfb1e42439c0658bf881f7059c02a834517f60d1400e86dd15fa10ec543800b044e186c460878d0f860f5407d85e500b90f560d4847108ee14c42ec854b0ca903ee1a2800b044e183407d853482cf01545b8800b044e39cc5cd40558882002c113805502ce0ddc1a291cd00ba15e461b41678016110402a84cb02ce089c446876b0f1a1da4654873b0eea0f545e781f117bd0f6e25f8dfc82cf002c113888d239a1dac30d8659157a059a1eac46310be3ac4204832916ed0156220800b044e183402a8377068a3c847d2805d0dc613d41dd83bf0bca15e47e08319025a0f5460388a9184e3c4c60a43d59666301a02ac44100aa117c1b9837907aa38ec02a845f06e60de41ea85ab001608cc11c82e923de1b0c2e18b8d04fa1a4c4ec43d58b56002c1138d910ede1dac3d4875b07b6170c00582271b221dbc3d4875b0ed232a43b5861b047208cc174811d23de180427d83d501962ef404084e723ca2e3c82b804304fa0e2478c460182fe2de21edc3db01962be22d5c00b044e12fc5e7855f175512fe6c887690ede32a43d4875b16e605fe0bf8eb088bf015400582271e423e9402e85791bfa117c00582271f4a0eec79084f500ba15e42f185770c1a1ecc3ab8bcf11562f147898239046622fc4ec8bb9023a12fc20291c288bf0eec00582270c3618345e78af5178a3c4c22f912d17720b7c1bd905722c1015602a85ab0dba38ea2d5c0550cb2002c1138a6102cf1b741bc8af880ab002c1138f211f4a017427a83bb077e15e45d585250e1e130c0b38055093e39b40ae44df88e2143c04081848883002c11385ab08820d1430f8a93133a22343b5878d239a137c15081f11529110600582270996266c2208601239916ae00585ab068a20844ce861f0d0e10ec21e85c3047208cc174827d0d861a4e6b98fdf0c8e139a343c5ab068a002c113805d0af22a4230fc3450016089c54483bf0abe3e9454686dd087516ae0058227133616ac220860189be29e453e8d910ede1dac3d4875b01962a02220c61b001629cc22084ad14ea13d404092150baf38447ae45ab94fa002c113807e89e3101445f43e3860a0f8a276c2451fb5131e3c8870e8883187c780433f861a017219ac70b0eb500f601e8072854b0efc258410989f62dd207dca87026e2fca065c7c30f1a0cfc2e940b396de0dcc53640af8dca1dca04cc34513c100ae8b289d4803b0d144f1400b80160084057801d01662e641bb8aa8803b00ac010800b0196231c04c84fb01f604241bb801d1d790426010801d176d03ee27689d681972b2c1bb8bcc8167002c01080af118e0a3c015875b0f521e843378ca90166228c5ed88a1156902ce1bb8686815f008400580af173223fc0158c7b01323c4c1a28c7317ee13c450340af8056002c04c860d02120a3c3ce874d19521e3405980af1e26007407d893d1272032c66841098c3600ac005809900421834300867b0f1a1f0c05780b309f607c407dc02112ee1b342788cd48167008430d867b015e13d467b8bcd1d6240841a2837b0a6230948518cbe815f28dc0f88a44803b020424d85510eba0ba412f86ef1ef202bc15986451fbd002e059800b05d20a94040825f047e0074263837715560c446bf401d80160ba4152808104be08fc07d80b3098e0dbc1bb810908fa0cd454f801d15b2458c563410988822b6c56f86a30211131e00582e922f613aa215c64d12a10a9615280fb0166186c306842b1342282c1bb8e510aae34e2215c00b054a03ec059802b013210ac1bb86e51356007423e89a906222b32215c2e90c1a1d343c681f10c1a1e746548959149622241dd8a3322c223843f540fb816600ac150837700160ba4147861b054a0264306832b0102097c11f80fb18fa15e42cd874d0eed03ee147832b05420ddc174861b0c1a0d143ce8ca9085603ec6138d4119c6063c8a48cc88857183437187650f3a1cec1a2823f185634046a086a91b220c340c78519098e3332195c2a106ee18343ce874d19521e3451c8a3d0ff61fdc06540b3854a002c21582e90c3600841958b9f139a2e6c04080b3066a1dec2ab87c71e350cae1528099001610ac01082e90c360cac1ea808104be08fc2d5847d066a29f41b98b8d003a132c8b18bc48b5700842208bdf0996379c08443d593ba11f48dd8fb8865710ac27d828f09ea18343ce874d19521e342d581f105d20084040825f047e18343ce873b177a2f7c44484630d520eec26583d5065604160828a028b5700844ee87d50fb2032c4ec442b804200ac1748b9717a610ac213801d0042132c2eb861b0b5627522ebc57b0eee1db43b5877f0f1e232447a442b8042227444c828f0c1a1e743a68ca90f1a2f3c065c5d31d6240846b282fa80170084015869300160ed41bb837510ce296423e91510a6e297a005c69300560a9404c80cb001610ac27d83450c1a1e7422e8ca904562c8c5938afd235a1a9a22ec60d0dc601747e085e50af20c645fc871f0bad10ae30689b50dc608ac3b28d911411002e215802b0c1a1b8c7e082a5019613ec34984f501320d14040845d00162c1c5a1886f09e3126c317846102f215441ee87951029002e3a6878d11120eec0f88b0b16a221dc5a38d3f0c5e11845b484f100151176115805d0bca0c64096819a8857032c349860d0dc61d943a6878d039f) (ReplayFast.packedGroup 6 0x105423391fc83f7015429782d100aa038429785c1218604b40fd839505be0a6427a8441010240ec16642998eb61e8c3d4873f07da19bc2ea840a81732f145d580b9179d07ee02a821301c2170409e80e71fda407c27a80810332417c0fd87af1d25051e2b1861b0c6a1e8c1f689470f7d038602a80130a5e038479b809505b237ac2d581470eb60a647c94147969e051c6f7826905450b6602a852f01c20b4690a8c4881c3015429780e11bd60cfc30d875b0f4232a42d5865305330dec16840e1825a0a64040850b20760154009831b072a0dec1c882d9089218cc040825f044e038470f876881c3364444680e087df39841f7431d8ed63644446831c88930154009808104be186c3ad82270f46481426582eb09b10c6e0098003059b142c04082e710aa1f5c166429988820a64220812d05be0c6a220cc11068a2e8a18dc0550ada0c6a21dc69507310fb639f834505d635621eac11b19cd0c7618e8c6086b303f4809433f9cd20d146f7431f87ee0ff439a42fb8536214a168c7a30ed623d41dd87a90cde1dfc39e85d30baa101423b82df02da111a166c3df08050a762fa86ce8523172c72282810065084e0a491f6839707dc0ec41bf96521ec20ddc0550c1e1dac09a89ff05a23cac1dd8fea828f27dc4fd413586de1d32084c4bf0fe503065da8ba701822e5a07fc5690aea19b205cc53709fa361a059c33f0a3101560108135037602e402a80b3068a132c2bd80ff09ea042435d8fe10192251c30391c71d7d042609a80b3068a132c0dd80b900aa183c35d894703960a748d482cd106a1f1a07fc13501660d1426581bb0172186c02a875b0cd6444c47387a30f560eec3a887631bd62f4c5408bc91de206fc5de40b3826a06ec05c805501660d3c0a382130d76042414884fb182e03fc5454291837604d45468c2901ff0ddc07f410982122de20a3c13507a902ce0dd813500aa02e4295861b0c1e02cc37187b30f3a19ec3b2875709ea0a440a38c1f152630a45f78f030d76305a0a3c60f239a0c343334135804206ec05c8055026a0d140a382fb09ea1aec18f917885f719ac35483d30a220c7a0a3c1bb026a0d1405c80550c1e0bec35d8947028e112427d8426828f051c1be8b891e262e1217dc6bb039b251c6c3413580aa02e430781cd026a13d417d831f8b8214ac40683cb1fc2430c303847b18a50bee3078055017206ec09a81cd016613d401285c123e60bec406809d0466158217dc2910c1e1b8c7e0874d0f86203435d812d17d60f84423822b20b62c02148cb791e261aec5ba4213985613ec35d8c18839b06ec05c80550c1e27ac09a84fb0d76279a09ac66b026a1aa405941cb97922a047668b8e8377196405c845f00a905fe31d87090d621d343e181a1126e07241ac8f83039a07cc1bf80ee8173015401081bb0172072c2ec8345099637bc711817f07da17141048212839700840dd861b00aa149c32c81cb068a132c300829d0522171455e84871e610a462e789ae83971b7402a802103761a1c30f843b069e173c6f580ff13e102e60dd81cb0bb20d142ca80b88397008436e84408377008402a81cb0d461abc27a81bb068a37bc711808102fe0fb4174827d10a247bc21082390f9a23641489055032d05fe307874d0f861ddc1a2802105f60b7c0bf831e8377015435186af09ea072c6088e69010206ec174827d10a247bc2108239041a1f340b98291032d06ee0108b730c1e10ec3a687970f661d7c3b787450eae06ec1158d911bf51abe35181cb00aa00843ad87a119521aa4335843d20b60ed2354c2e904fa21442108239203e201a351c1cb00aa0084293884b057a110427a86938cb23762343c5cf1391110602a866b0b9e0f4a0e5c0550b8200843438693039611041a28def0d3202741be822712be37f2220c1cb004202cc734809d044e01742bc8dfa8397008430784f303960d1422086991d821ce234ccb8909fa2e0a0e5c02109e6183c3d987570e8a1e5c3b7863b0dea439c3af81bb03962dcc788822b07c236442558c068d271a1c010875b0f4232a434983450cd6109c82d90688d27186c059867a8d0f008402a860f0dba13cc30f83450b9e272c4cd8ec113a5187e01084f300aa183c31d86f50b9e13cc4e489e513c226c44ce82f3045604dc18c45e58eb61e8c27990e6842702743e3817f844e05fc6fe40ff8c1e473417d88cd01fe394205cc0210996186c3ad867b240a1e8c3d487a1044e1dfc3378ca90ae6179414e85e923be2ad405c82128bcb008402a8deb0f12171404e45d980420f5472d8b730bca17641bb8a571519179630d843b0bca2bfc77f8b0287ab008430d80550c1e1d6c09a867b0f5217141ea820909960ddc54946018b9e37aa09ac0210c361d6c33d87a3087629b409a8ae48bb301542e2861b0c1e19ac3cb8e5b041217622f2c61b053a17666148eff181116ae8b384ca8a9714ac2888c9e897f0a04403447b85023afa22fc4870a4e225215ec6370b8a149c42583b10be617bc15e444189e629b45398fd114f1027604082e9013910f623d837708f60dd452f42bd84fa19a434282bd0f6102ce21e80b287ab38ac5be41bb94aa2c0c57f8b0109fa1e0c0de81bb1a3906c630d867b21ce032c4f741678a721b5202ac02100a903ee55590cf188100be17c827d11b21ba487d802f0361015607d816700aa)) (q (ReplayFast.packedGroup 6 0xee420c8d410f5e0e5203cc41d057d00fe36e804b05d20164296803f0c5e3fac24d919907f60f9c1e3814509d213bc0fe807904de097a03cc23305c500fe02582e9029a0164296803f00f2087c08ec0910e4501e612282470446097a01fc6dd0096186c174814d00b214b4119821f007e47bc1dd8a2112060afc795837b02390166052823900f20f3c0ab8058848f00b418082451cc9087e6958810829b14b404091530a22225c0a683cf078e180c303849f20f21f941068245044a097c75a858881f70acc10f825e8097012c15485c50a560f2c86186bb0dba0ba40108a2101f6254405182b30152096c20083fd04be111c12382450982338408d90b7043e10546a080e884b73f8440e80c881f7171429583cb218608cc11c86c3057e0ffc1bd84f50f7d012e005825b04720ba436e8021009603ec3178503093629fc25d919907ce1a340ae40fb8dba002c12d804b044e008430d8a21063613d431a92050f461ea43d587a50cde1d8c3b5860f1b221b8c2dd91a501f6109c36a86c68637002c30d82390466089c17d803f0776164c08e837b057d0bee1748a7e823b1da465486548097002c11c823305d214446a0818f019a048c08e817123d2240c00582e91a82063c06683bb0c36089c010804b0b261dbc3b587a90c6a109c06586c682e31b0c273411d823a47bc273412385d21854326864720ae12d425c8fdf070e065c6b98123066e05c404880691d110336288823904660ba453f803e80970ba46a0818f0a22002c11c8233044e0bec726803f8c2a12ec2fc85ff0c0e127c24e86c3007e3e9c066804a85f70ba482b837b09d50aa62e2852b0796430c0408511101a12ec01281410c06181c629820d048a174412f82a921210b462e0911905a2042216cc5c1082e0f148fe42d18b820f2420b91fc858b02ac2978e1d07aa0762157c52f014e0f3214cc5c11f3616dc15780a10f7107ae0f585b68417105c01941fb804a14bc1e58fe1019207ec0ab820b04f61b0a0fdc2330472240410641cb8042000a0ddcc970589062e05586590c8218b20a3c417078a16148e2405589123f62015c0ab0b82254400e83cb1842387420b8b94803b02ac2e089510a5e3952001c0030dba000c02a814700560ba40fd818b0a5a37ac00e81cb068a1f7c27d8055068a279c3cf81bb0196392a0a3c055053205347d0814720c10a6600182e91db20e54322837b05323e4c04e822707b50a6600181fb05d20e541bd8ed90c8a0d1414c809d044e257c6fd4299868a0a6430d8c0b095a2fea14cc34505321b5c3658c02853b160c31a4299868a2fcc0d883130cd507ee00180b900a906c630d875b0cf61d9c3d183110bc635aa05cc52f0156076417482fb0ab5000e02a81b10a2e143400180b9036207ec4e680550a2e13d430d84ad139d07ee02a851709ea0d1475c89b08363015400180b9031614b40158deb003a06c40e5d17913b227348b0847d077603aa0d8c34513620dd40d8401d9bd600ac3ad87a90cde007433289cc803b07c400e418b8056062c00e855f0f81062e01587c10abe273205cc055123201540018357000602e42209215025a072c34481fb172e2e9c5e08495031615e46fe41fb89fa2e4c5d2847d0a6e45146fe41cb8c1e0d1478383750456057e371912700b902e600180b9072a0b7c3ad866b0f461ea40af866f0baa1a2205cc37b0eb619ac3d187a11952057c75880b882bf0c4c1f6400380aa000c356851706f613d47c941479c7a33e2001c003028e00ac0af84fb0d7646dc8bc415f8006051c30d86350f5219bc6f5815f06f61efc35d8a20828f000c8e9805480070154001851709ea363c16f86ad06f6051c6f585970eb5051e2e7800281c31d6c3d4866f0ef61e8c3b5861b0af2364479585d31f26166c2cc8f490e42115a001c0e10776000c19f875b0f461dac79581fa800701542978003028e05de0d7813d03ad051e0018177072a0e2402a89830426051c07080430b820f1401982811e3105de02a89830a5e0b9c168800300aa084c0a380e1027a010c0bb8441078a1fbc140900082ef000c0a380550426038480f83c50211000e02a821301c2051c00185c1077614bc04082d1025a04f402181cb072a0b7c14c84f50c6611040cc817703ea21540ec8415012a16f4130829d16e6388c34c837d07650a761a291db1e0d072e10980030a5e0b4409e80430b82039c16684390895051e07083bb028e16ac19f86c0828f01542978147025a0b420a3c0550026051c1ca82e705be000c07083bb0a5e0a7427a863308820fbc040819902ee07d442a87d703b20f7c21c85c908ea17542988dc70f15051e02a80e10026072c1dd814705b21d6c14e861b0f46444c3b584cb062a164a16cc37b00aa004c27a86330102066416c872d10650b6618e8fe6853b1d6c30d87a322260fb4265414780aa004c0738f5f1fda0dec001852f07260b3c6e7829d1f22010441c812d028e158c22041cb8a5e191422281cb08750b362978f3703b20a4609e8fae82bf0c9c1ca40e181c20cfc0af83951bd60b7c2f441fb9c9602e20afc0e106f60cfc7c940e180aa038429785c12186084c0fd815f03ae06bc0218291054630720afc1fb00aa084c070852f0b82430c09e804305220a8c1668109082e113c0e883690296057a166c0550a5e430c1c4838b01d202841c242a38b82) (q (ReplayFast.packedGroup 6 0x2702085c4f5045628640af83bb025a176c454874b1471030603c8045007e08b203cc045007e14b403c84f501820aec24d886d09762c4c0a289af0776011401f82bb078e1cdc23c8128818301e4022803f018213d42969179093621b425d8b13028a0eec1e3873708f2132c3d683711395030627a83750456286474a815e80f3011401f80c102161d6c3d08ca9021e2bc457c807915e9043e4dd89bd0a6e19ac3df8fb513660dec23b82d10025042e060803f02160e1c71490b7002606b4168889b0fad042e02280c102161d6c3d18ad11395042e3ad87a10e8e1e8c3b5861b04561aec0ee8d9114421efc1bd810b1449030601f810f0eb61e8c3d487ab0ed619bc3b1817915e22bbc5748537018105e6022803f137a073c4da410f8a5a185401f817905fe0e1c85b8013035e1d6c3d1876b021e18bc24d910f00d215dc0ab91030b19043e0229005021d05e601f8eb90eb619ac3d580bd06e2133c3b18b870a6e1b54746412993661eb44e140c18daa2be2022c021008901de2e7800a808b01dc02286630cb204a427a80c10a4e0e7400582570385030632c856f130a1194060817904823f5c4478242839b002c0e1c5d7033504a6022803f00ee196489b85ac8183107c2a98ce902ea094204fd17b0f7d011603b803f018204a43ae84f5008a020411190b6808b13cc307832514222a645d181c304561e7431d87970dfe1bd43b7856b008a108c04f4129818201dc01f875b0cd613cc1eb83b5087a0bfc1d391f119dd030603b81cd09ea03041c390b720aa088c19d8245049a334c00540c1807e030403b81cd0c66183c27982370252251c69c42378e9a1f0c11b82a116962c5449a8b3e846f1cac78d41298c1e08ac0af805d0bb6178c09482a119c6316449a8cc8825313ec6278129198224dc5604223a0aa06620e6c03f018201dc0e6875b0f461d442f290b7033a3ae43358377076a10f480a8a5c82bf183c0af40779232244c01f822309ea08dc317817903623f5c0ca80770486047c1c791ca846f13d43078a11174602041ba822b033604b40af42238eba1d6c3d187510e7e1dac489803f0cd6088c11b824f128e1bac577852f0999093e188831311b908de5968a2d161e2cbc24b822f85fe323a111ceb90399085624385270b82111c20288c31f1905363478eb302ba00b411e814c83bb1dac17588ed1e2106c618084ec81831aec7d084c70182002a0b1c2690b220b6a0a6c6bb00150486048808d0569016602c821e820f09e48cd40c18d4e118423785051ebe332c1268fd6815f474c0a6404b878e083201fc021051e00fc02580af098a18bc1748d8f0eba030429780ab1a76214c3aa82330472093c0158ff11d1230c40b181dc81830084060875b0f46041c34482151a7a038431e41078ed606c2060c0210c6604846f7816f143615e406087f714261fec1df85b301d61ddc3c687c30b3617548108eb1058e041a060c16f0c1e11f40658e510ed60c4419640af809600fc01080af05d2363c30d81250eb61e8c3b580c10a5e34ec3aa822700560fca060c021024a1d6c3d08ca90f5219bc3d1873f0ed6088c34480c103e201e45cd4223824a06c63358311062636440d88a16815f012c01f82e91b1e0e541c380af01560b32057c37b004202bc5d18f92815f0e1c1bd80af0c3618d43d08ca90f461dac307867b026a0c4417e8ff91e2902be1c38081064a13d40e1819906de09bc12f8227013d012e01f804b0eba1b7426280af004237bc3ad866b0f461e843bf8ca904461b1c5ef82ff234a456c26542238eb61e8465487a90cde0384010828f038e229c55a4215975e03845d540af85d2088c6c7860f134a05bc50d83770e9a02bc0658a12838b0e34074404b807e012c10a86dd0389088e30d8292838b0ba42e280210c36049431a87ab0ec61e8465487a30efe1cfc3358223057e071411382b304c227748c184cb234a01e42134223862208da10ac04b0b9e0ba46a080810c361714211803f00420a3c3078325044618d43d187a90f561dac39f877b0ec60a4c1a386f90dee1c5c35f8265057e089c05182b304be1a4411f84530cf607142bc8f2b0b3a011c1d0839f045e124c10a8798838b2f3c5dc8bab14fa14e40e28d8c857f18d43d1876b1b22439c9028a7d06e6132c8d28b8c852718d43d18237062219ea11bc73f0ed636442c790e70bc60ddc18984af156d088e02585cf0b8a108c01f8a99193200845d1837705d2183c37187970f3a3f043b282090dfe06ec8d281c30ad6011411382b3025f09848bd8eca808b164c6c8858f07c215f42bf84ab008a04bc48f8714815f18742bc837711a20174186835280f346ac070404b807e0a3c0058259049e01e4317804b1fe2363c05741fb8c0e20b2057c1fb004202ba0fdc00b044e008479090e702de286c6f780cb065501e636e861b0016089c0fd8125046e3c848d2807883f7186c005822700420c9404f8079234a08dc54c8377174501e601086c700f2123449483130361027e0108f211746117402e8fa50af20efc6528f13192901e62138a9909f61b12025c62f0042432c4908f5c807f012c296803f0b8a0c7c1e58025218607ec149403f8096016436e814d05d200fc27a83f107ee1004281807904be047412282e90a5a1b0c26081450066027c1ce83950c8a0e1c2ef409f85d2170c021809f0566) (ReplayFast.packedGroup 6 0xa0413f83870a5e17040a380070709077618a8348839f003401e8125004e183c3a687c300421bcc317898903620ba40ee8394836301b430786e31f82076c3d9874500f205e40d1887504562d3a092c00d007a049401080270c1e06c466281cf0c1e1d343e1812500ea40847a541cf8a5e1ecc3a28757143a133451a41b18a2a049401081610de615246628e6682fb42cc6c8417b86961af4394400d807a009c0d8860f0e9a1f0c00681dd02f605f40e7833a82f7140c24d8021051205ec69291988363009c307874d0f860034317849b0a0606c410f8301048a0cf40eec37b0cad076e5ea8b5d045628ea0e7c2531a81071628181b1043d038618080e0838710548fe41b182ae0f3c8a3416f804205ba0bac5c10cb2363c6bc85fd05ce215424584150532420a033c6710cb244dc0338174829717040a58417077105e65e58cf118ae2d4c2bc846882eb19643568fdf071e03fa0b7c5010a2e04620b2c3e106fe0e0411589528263183c89a405d804a1f941e88157098500f6010803d00ba47a438682e92116048202ec03d011e42dc01388fb131a008445e875d128a0bcc4ab862905ad00f602e8355007a0174010891902c9017601e802100ba1d7409883870ab642dc0ce802702de05d45df89ed179505d61ba831316ba21745a441318102008401380b502620ba40ba813117aa03045df917b02d105d6188836f0616318c6288493050904ce50f8b9106ee2a92098cbb106de312a05ac0b515f60dc45c840b586ea0dbc58f406d996e2ec40ac8b3a80bb00f43ae8027004205d402e8bd5199e340c2498629016501760108027064a0d2c37c80b501020084013860f02660ba4013832506961bec35b860f00da183c3ce873b0af20174113825f047e28c42cd406d99b609cc036849302d204c469b87bd01fa07941024175804e183c65b8c9b226a32aa05ac02701690566115807e816b183c3718765016a2f545ae8f1f1a0502d630780b502672efc89a8be0816b183c371874102de02d40ac83bd0782183c371876500f2163c6c881330afe071c4c3865e82df32dc64d8bb119562cec2bc91ab045634cc2c741598c1e05641398579050d057e30782dd174102ce2bc80b2816b08ac18a80b4825310148af410f8926438c06f410b9a663caa082c05d062a134a078c5391a7103065ea8905176101d630787970dc61dbc3a08f2b00e902d66c68b4880eb32dc8378be0807b198c01e404782ea066201ec14d004e0c941a586fd0cf2244c01e82a905d205040a880470b9202040878cc50a923d5c03a8de2808f0ba46a088290216170c0c7851101020f1c0a580cd020900f6013832506961bf433c8047016a172435d8081079633142a48f65007a378a05ac913029a054405a80470282009c192834b0dfa19e42e48081021e33142a4815e808f053448980470b8214ac0a0815100421aec28880811fc20f2c67081e70bf2181c122848109120cf467481c4808f244c0a68151016a009c0a0832506961bf433c860f0a2202040878cc50446152485b82cb0f3a3f1406080470a22020411190b7105218dc30a81290c9a03c4101816e808f04b4010849d096e0a3403c803f008e01cc6c984291bb505be2888081044642dc64e828902530b2c28881290975057e6f18d631c910536288887282530084022410f836211841ee8032821705040a88561041a1f7442440e18466212206ec60f1f4a222418a8be080b714ac02d8f8e818331dc6408c4315623c0c63c40bd8f5a3e9444484cb04562d9203cc60f0f2e1dbc6c8815f17c101161dd803f8c1e00fc4448b66807f183c50c888917c1009e022802100f21f6c01f804500f200843e9808f216e1c3401380e10cd5009e0138045007e008403c8ef3011e42dc307814d0fe21fd43f189350f9d009e01f804500f2008404790b70e1a009c33583410ff9009e01f804500f2008404790b70e1a005c014823d004e02f40ae800b0cd613d406440bd808a0234047852d03b601140478079004242dc01f870d002e036c06b80270a9e02f424d866b09ea23141f38e98817b01140108079011e42dc01f870d1442361c27a917901820aea03cc079007e011400b8029004208f4779807680f3011405e80790eba243a03cc045007e01e205ec045007e008404790b70e1a005c014823d011a183c2c4800b0a561aec03c84f5017a22440608856817b13ec4758949126a20da03cc08f216e0084386866a808b008403c80bd09ea145c06e8045007e0f4c32c810b13a21734170410b80f202f427a851701ba011401f83d30c66183c3d986e30e8a03844dd9201136e12540af84b1061a162c3bc40e18c1e1e5c3b7822b1432057c6c884ab142d031e24580c681bb011403c803f017a13d428b865908be053427a85250016381c11e802d048e057412540c781ba1efa05ec07916121d6c3d18045007e183c3a68e8b021d01e60108079008a00fc05e8def169e0dd4115815f0bb605ba05ec03f021604a45e0875b0cd602f417f80c7179e03845e9412980f2042c01f8045139e274c087875b092a14dc117410f935e272c1b8866a821701e4022803f1d7226dc4dd866b06260cd2060c22b14323d9c0af4079808a00fc03c80c1021645e430783d30dc61aec3b2800b044e36444ec410b818201e4022803f0c1e0f4c08582bb0dc61d9435d800b1062))))) (q (q (q (ReplayFast.packedGroup 6 0x1b5c27a80591a5902be0658a40813f0004174801d000e28dc35d8d2d0eb61e8465480de805700743ae8007148d007600086dd000e007467d8cd51236343a00ec02b013e00740008007015e335c6638c7319a20a5c7e140af800e02bc5e68cfd19460a5c05f40af800e0a2c04080cd05d202ba066c29709ee32c2057c539000e0e541bd8d6902d231a2015c01d000202bc04f801d0002001c066800b0056343a066c511010208cc11c80cd024605c2015c02b19f9027e00086dd00020074077801d00020aa41748007013e335c6498bb7157e0a5c1bb81d2813f001c04f829701fd027e00380ff000e027a07fccfd17ba2b5c658813710b903be29780ab05d20e5470e81d9070e0a4200ec01d018f1b74000402ba14e320c66b847d0a723ee200ec00105d2001c52387490eb61e846548a2101be408467b4001820a000400e86631232173c2898081039900060828659005600046bc8fdf226e03fa000c01d0056041400590c50cb2001c063811902c238546b68000818f18340038a2302be27f426489a68057031c00e81050cb2001c30d802b0a2e44dc27a8b8b0cf500ae003861b094a18342aa88c71c2a00ac511862f13ae1ffc40189a7145e262424a89fd05e605fa063c01d020a19640038a1501de145c6c786ad1af213d4173837b018d03be003802b02de288a015c007118e1964262845f0f950076082812502da00ac2aa800712962f7456b81651962007462f8ced034204dc5b1897912fa00d433f889f039215042a1826301dd05b632c8d8f1fbe35e489b82e710aa151407f848b21050596331816e82bf42dc1c39005030104960038cd712960414015879d1952342c7a69020820b04940038a370eba04940038105179a2d541ba800719ee18743068cbf1a71032e306866b0e9a032a092c105024a1d7400389bf13ae186c3068375148a3bfc50a86bb140e04a623e8e50824b0414003812502be0dd4094415f92362eda094c2210c1a19ec3a68f1319aa032c668412592362d02082c00719fa04140038bdc820b001c5b183750c26001c8538d390a6e33b206fca2f148245ec3f5409f997e027a06ecae1026e32ea062ccb7026e2b72059cf51224501e659d813714d501d639a801107761014796406d880a3e32033c3cb0e6a308423b8128807b11640628932804f181c1808303162612f410f815c800f009c01e8819000d00fe2c281af008608340528206801b36444af8d7f0ed21dac1638ca90f1a40842e985d50a7a254a003c0070042009c00686dd00572c2405a400d8042009c00682e9005600fc5ea84cb00da0dec5f3806700ea171423e8ba080db008401382e902da019e5f38be121f2019c3bb87c308c60d24758403f800e0034013831106de156c1bd8387007d019e31181b7159a21fc0c185390a6e11f4350402b801a001c01e8021004e4694099806717aa2f9c036837b00562e8423e807597ce0edc5f0406d8ab60032033c027001a4694003836f18ce31741888021026600f40158c63188616d46c8400d800e00f401080271ea202d417f8387216e06740068bd517ce2a0c57d8be1035e06b43da8bcb047e44f46bf878b23ad003685b819d004e0dd41888b5d16ce36445a9913d0ed1001e00386590042009c307800d1b1e1ab42948fdf1af244dc76c82df06f61e7431d86ff0eea1b84033812d033e075c04a819d00da06d40ba80fe80db0c5474d826680cf196489b8ed90c1e00843ce87750dc63f043d987450a2e13d403681b500ce05d409280dc80db196489b8ed90c1e363c3718fc10f661d1428b84f505ce35e40368b1f045641442df8c4a80db196428b84f51db20f841158b531bd2068c59d404583423a6a006c0070dba003201fc95f18c5003601e80270c1e003401f879d0eea06c201fd0d10c5e13e2006c027007a001c00680210de604b40228b34801b001c32c800d070e0e5c00e803d05fe094c11a401d8c5e2622006c0270042001c00e803d0c1e1b8c7e080dd001a141c307803f00f205e41dd88df092a01b410a815e80db188c059400d93be01e4115859f0019007601e800702de0084013801d05fe0e1c11a82530b49007630786e30e9a1d943b687c3003a2f846c88eb114620d24100401d8c1e1b8c3b28fc10fc22d4c5358b1f126a2d22006c0df1691001e01381cf0c1e1d343e186e30eca001c174800d007a01d400e806d070e0e5200ec021003a2ec48cb8cb680eb293408288f71b2101b630786e31f821d343c687c302ca008403a83bf00f2089c69d82831e9646c4484890700da310a0b2c0210c1e2ec4495892f197a312c65b806d9ca240842ea81651d61001e0e78007001a00f40108027002601b20dac4cb17221c0c57d41b1949e280438189c6824b12cc8d883bf21ee4142036c60f0e9a1f0c371876d0eca01b452686231d6236440ee820080db01b430786e31f821ecc3a281db1b1a183c3a687c30dc61db403c803f11be162c31185991d6214ec100839f0e423d2206ecbb11896216459d4007801a00f401080270c1e001c371874d0eca1f0c082807501ba3d2c8cb91b0820b183c5288a4d1e56408414a85571ca10376307874d0f861ecc3a28075036a3d2c14a91311941001e0068027007a00840038a1d003b29342bc80dd095612a408289de800f003409281cf004e008401e801d0362011485b81ad1c52) (ReplayFast.packedGroup 6 0x3d841978ea103fa3dcc29b8cf081eb170c334827d0c0a3c62079cd0311ca33c202bc0571a150316035898d19e2458c64380118fae004202bc0ed18c60e24035898d01e6170c13e80571e32180c2bb86050b0e16141b6803f000230e40108be105e2184c4c68add06ee18ec14386f507760c645268435018903ce0008c390c4e0dec0108be10c2601ac68886531b961f0c130877f0e7a0ba40798c8710a62b741bb843e81e7102467840ed80422f841b78d0b19e2183c0358001187202ec36e8d028177189c1be912c80d702ec0358add16ce0de40008c3900422f841788a4d1a16237c0768319025a0532076cb6700d62b741bc802117c2184c37840bb8042342c46f8b67000230e45f082f10c2601ac56e8379018a14d204dc2e7001e122c474406b80d62464526406b804201aa046c7b1021101ae5b38be106ea184c6818001187201863138cf100b314dc69c4057844e0ba4840404d8c2604d201cca97026e303201bc0011281003e00782e70002260c040877103fa0ff40cc402381ea41aa007c037001e02046e68dbc801f0b9c169806b000200e400786b70e3a21f42628e6d0a91003e0268081000200dc0dc82e90176402c2aa855d03be008c0f281e303c2003c28580611b49003e4c18081001e244c0c281990336100c68f8db31ba613940fa805907260ccc02b404d810200dc02684731bbd0136040800113060132035c00113060204007803700d63752007c00f05d20bb4237885503fe07e40fe839903322ecc322864708260f94458406b81fa02040008983006e06e4174806b01ca11bc04682050176078c2ae8d9f1bae136c030408d88de039404089130002008435b8725011a018426d84c50e86375c2ae84ff00060c3c782408d8332144c0af406b8102013642a81ff03fa1ab40b04039806e003c0408dcd1bb900de00780ff009a402433c86b9037200e405d8555040a07840f286750d0219cc132803700d60ba417380011306018442a84c509ca142c90a84e109c605cc2398149011a21f404d8f591d8a35d41c880591219026e03581b91cb215747218ceb1d8d02367b68f688073003c07f80390002260c42a84731de900e607f804d201219d4340867304ca00dc03581b900723964046847310aa00044c1408d85d2389c046800110aa018423784c510fa3bb2030c1870a9a00640ea403981fe00044c18038806f03fc01b804d81ea03b407c8e25011a00e642a84731ded00de0358191001e06e417690090cea1a0401c8037009a023c0e887a70249013602681d90a520592026c0370072402433e87110ce605ac34b806b033213d40c8814901fe003c29881b905d20bb404680b110aa1e9c211845308de01847778ea91cf63bac23f81e9022a01340d384d1042d0186174806b0322052417680b108460dec80486730e2605ac34b82650cee06e416f8e7f01360e941ec887d081e1354268896f1d5a354c2c080610e524294729826b06a20b2204dcea7214a094c76b40378072402433c86b903720bb410280370002260c3d3896e806f402433c86b903721a9401c86750d0201ac0cc8191001e0bb404781d10f4e00dc74e8e0f01e60fdc74b40379c2e00dc04d83f7080d00e680486790d7219d4340806b032203fc00781b90d5a153c239803912e607440b486a503ca38247478e591d2105a677481ef1cf639f472c8e04807303fc356854f08e6402433c86b90cea1a040358191001e06e4102803903a2049677a8e27006e395c77b4039837203fc356854f08e611bc035819909ea003c298803904a6049207fc06b001e0ba417681ff03f207f41cc81991766191420980b107ee47f201cc16901ea03fc07c8039065e3aac6c3817a82d3402433986790cee1a5c35c820502d20b1c78e8e7b00c239e20b4ce77214a3a92007c09308d621540ff81fd0d5a003c0b2c06b02c306640afc50b0a91049609280f501f23b6a092d0090cf21ae41028edc807303d407c8e7c801f02040dc809308d621540ef81ff03f207f43568399082610dc129815f02c2003c6ce8d9b1b2e3d24435900a801f00e46d38dad1b56402c00786b6807304948058db9007236da0b0cdc91ba2368c01c8db082bf024c235885503fa07fc0fc86ad0732104c21b825302be09646e2415f837209646e08dbf1b3236a41ac8db4824b1adc34d804d098a152203dc85500f5048e8108c8680f301e457d411982ae1b0a059c0b31ea22a0a085c62719521cec75883290401041619c8b0c81ff03e407a8ee480c30184045845b0d1503be32281ec81c300040e540df998a072c65f40d78f620da2066c10b2041031e46c860500dd02fe30983770f2d02f6115802116fd02be28680c8813f121c706407788aa10943cd405986c21bb2015d18d138d005e01680190479001e30780bc8003008401580590dba000477980170052001c4bf823d00ed0166000808f216e001c45288ef12e225fc1b780590002001c4bf895d12e2187404f8eff1239027e06b818e80b30004003895d127e13ec70591330f4100ae00388050001009e1918b1080030084000401da37e2942000c0c7003a1d7401580070c1a00045228a3705d2186c04f8a0708fa016452181f1082239443c6878f0f160dec3bf87a51952415c31a84f51a5a275c013836f1482456c4fe4059800e28dc04f8a07000203848d280af090a)) (q (ReplayFast.packedGroup 6 0x29c294865901060214044897d0042000445d88e306ea23f411582f10db61b647e086ff063215ac40b812d11f237646c78f450a12003c03e87b12106120c0a740d98d5a029a066cbd90be619a2053c96b12aa021c0458d1b0eae1f2429b9021038d024e01085228123008445d404b8cfe23e201bc52f0b8247f422880a703c100a6048809301b2036c341401f85f64664010801f02060f3c014815d0236000401b81cb00ae188c1e383bb00961edc1bd8e1f0396015c3b48f2a8097015c795813312963e8a014c49b0a0606240a28103079e0f1c35d80cd009600a43f240cd800200dc0e586bb020637a402b86230936140c0c48145078e0eec00f83e71e560d0c3b485fb0bee044439d8161041a080411f822504c2421c79d80cc806f007c0108036821b406c15c401f803e040e17d9160809700c42e18587009500a62e180290122036408681dc803f0bec00f85c3078e126c2a886bb233205040aa8103006602440ee4103803e170c1e386bb009709ec0ee401f893615447d086bb0002012c0058bbb129604e4099801f0c9a14940b88102803f1aec00f804b1f42002c5dd8139026604740b984a30cb2151c2a2880082e71aec7d0804b0272000400f800b177604cc4a5902902e309840e688cd1cd50476356811c8273140c7d086bb0096007c1e3849b0aa245c43db88070f9a415413c8ee702e204e4215404b803e0f1c24d8551000212640258807043238840b8404b8002137400f8499078e126c2a885030c2a012c10e80330ac205cc0e9819680973e84281804b02e6050483b81b31f620fa40c9404b8002007c24c804a839b30d467e8ced0176317a088c90b12fe255c0888992823b252c08e890b132e25b416f8ee081cf00cc3e69168803f3e8428186bb00020f9c6f6801f039a039c0f141cd878e140c1f38ded003e07340f283c71f423b8a0e6c49b0aa23e8435d80012332193415b810305360cc416a839104f240c4019401f8a060f9c6f683c7093615447d0800107f6007c0f38eb30a9e036c07391e50399079e00f83f50a060f9c6f683c7093615447d0800103ce039c0d4854e83cf050476f8fa70dba153a00fc50307ce126c7d884e90bf605cc1e3849b0aa23e8400081e7003e08320f3cefd039b073401941e585d204720f1cfed1b9e09c43d782b083c3024c10541dd8b72076e39385bc83a70fa41fc8960820f041c00941cf86ea05620e6c21b0432427c7d941c99056178c152414b878a052a0e2ce73062206ee0858fba836f06ec0db815e83830b7c6c741bb804200040e084fb0375070600081cb0042259a0ddc0d1068a06d20dbc0011cd906d661681cb184906c658281cb161904c609883731e26015a0d3c001186904c61b98f13235604c43e187511e0633b204cca01004205e40008098834714dc8d341a186fa467202ec52d00b9063e30a898a824b04945f3418b809e3ce20bdc60f0c7503460bd8bcc818b0344062417f9c6e070207ac73f0ea203d20bdc0e117a9058624d81c481f3184c87a40ef87961aec243850d08be03bc4a7912e817b31740008bed00420eb2033c3830ba9013605e8b0c803b0614286851102c228fc2818a2b09ea063c5278a350342007403389c7148e183c3d9837502f500762888161009a280451a818f149e062c2868a3f14a2140c51584f5141a007436a915f0d561d7c202819d018e271c52390e706ea05fa026c1610a2201342028a3503160614286851102c228fc2818a2b09ea125c8af801d00ce271c1b880f9148d01360b08511031e293c0c5850d147e294427a81a3141a1b543af804d02fd068e0c2852d079617041fe84468343144428181611456125c0c581850a1a28fc52884f50eae1d8c36a8a0d0796170428d418f830a14342888161147e140c51584f50b42063c51a817500ce066600989c714020dc40cc87751f76291a0ccc25500ad063e0b0818b0fce015a0c5c1610a22143451f85030a7228aa0c3c02b030106160b08511135a06141bb817e830b0584288850d147e140c5158a470c1e060e3ce8ca90d65060618c800105e227d20bfc02102f105ee40f817882c31434288816101c213d430d86350f4232a42818511144646ac5204179829a277a0bac363149d05be289818482db00e45bf416b800230ea0b4c38b073502f605e8c3481fb09d407e403d8a5e171401e41659ce6015a0b0c001147e459401089d482bf00840a6c0010396250209ac6250a72184469c4037806e291a093c27507120daa092c00317b502b684880ad212a016a08ac37b1da903fe027811b03a2057207cc60f1f1903d624a83c281e706ec16140ed99560004601834500422e9a072cbe706de319a03bcad3204e01da060cba30181034e0c580ab0b8a149c2e7809f058a04aa01ec57b0156478c23b803c80d70bcc115888d04d2049c3b482df0dfe45bc1cb40038002000a030ca0f17cd015e0358add000230e40108be10c26015c681837700c10346334827d21d6033c210836b08da15941b2405780ae1ab2062c5c304fa43ac067846d01a615946b9406b80ae01ac06282e50729031602b8d1301da318c03580f50b92031406880e5035a1ab46818705190e123c23e80f8818b01ac0768c6300ae03d468886ad1a0603cc20280c481fb17143eb82af0fd103e60768c6300ae06b41b580011ef21ab46818c391e46) (q (ReplayFast.packedGroup 6 0x171403680e1036e19ac01088c680db007435d8cc500022d8402d85c500760f2c2958511101a05440a984bb004a252c05984910f661e743ab8ca90a3a06743db837b0ca9016e35d80d9198a00844a5805b0039003e0ad852b218624ec0078edf0159016e29583cb218600ec288880d02a2152c25d8edf092202cc036805a81b31aec30d80e10c1a14ac1e590c3036e18d43d2802102be20342a58edf118e1b8a04cccc522b2335a049c0070c0607ea045d227051101de23881fd0a1e065201dc0770002072c01d407799da183c03b800118460ba41ca837b0c4e10fc0008c2300422f2c676831102c901de0108bcb19da2d4c11583750c1e022a039c481038501c66628d38808f137c0d4870f08ee16ba01dc02110c9008e07780ae801f00b41408305213e029a001c0031825001e8e480d901c6036c003864301ea09641cc8047000223c401184f507ee0fc41fe800f1ab634646a388830cf2357c35c823123aa3572007c00716c201dc6918d831aaa00ec03986790dfa1ae430a82ed05d2001c325860b0c92185c8ea8d8b001e11ac038844d0016015c1a6818d012602641158cd7021e32c203bc453000e08c4236807701be348203bc03b00e619e435c80771a9635d48ea8d7680ef00ec03986730e2609940818d4f1a9235446a6839f00ee14cc20641038076001c08180df1b01040e03986790d7219cc38991d51ae235f41d185a10b9103d604080da81c7190c1678398808f192c32185130ade05bc0238af680e317bc32491ae808333140708cbe80470bb417482e7000e190c42a81df073201c402081f70322037c6a88d211a86008c09d81b9031634ba06cc0010be6036206dc61700f7053400e40078c2e001c0a6800705da0ba4173825d04a6096432585eb0be619242f88fdb0a1640ec06d807b07be13a4007877108d6113400540db8be63bf48f9400784a617cc00e8fdb000e036677e894c800f0964129825d05ce0ba4176801d0a1640ec32585ef0bd6192430b85f100f603641ef84e9001e1dc423580b3089a100c0f583bb000e009a06cc64b0a121a4a069c277204a401a066c2f90cba0db4064c37b033a400a03ac53700e9030e3088537092a3a1205bc6230dc610fc8738e511a721db43c681f3040217541638066814f0c145f240998af216046864093816a004c059409198be08ac5c840899c2216c2043c00f07390216242867a805f14dc8a2400d805e0032035c02f1569019e017895280a7064400e402b81c60e2c0d6816903ae076445c8ebb06d500760448a4f003a28340158a3f22c628d200ec089149e291c2bd8053005628fc01081790d7600747f08a2b09221acc00087c50c7e27d2029c067004205e402989ad06ee1bcc309863b0dea061a033c02102f2014c4d683770de6184c033806b0b8a00840bc8053135a0ddc0448a4f148e0ba41598261119901ae5238a0d004205e402989ad06ee184c37187410eca1bcc0e48a1c80cf089c049405380a60224527802b0331014e02984050042019c29780ab058a02da033c053011205d2029c089149e00ac51f88e5146900ae01589ad004205e41bb8067148d00ae03580890056014c1dd870f0109014e0448a4f148e14a40358a0d02ea014c0ec8095218d014e044802b148e293c0ce8053210a1d4a029c08900d605d451a8a0d0cb2293c7c0851f092e14c446b8a2a805700ac0968a470a5201ac5068089149e28741df8053012a07640ce8a35209a3f1c8d04053805601ac5238a0d143a0efc0968a0d011228d40ba81a5209900ae0448a4f148e14a40358a0d033e075c04a819d0056021c50e8a3502ea014a043c52903ae06740cf809500d6007c0488a2b0112293c5068a3502ea125c21886611f01014e1df8d35234100ae29481d7033a067c04a8089149e291c2bd806b141a00840bc89c70056058c04c832102ea13d446580531662030a035c6590112293c0108179010e034c4e38375148e289c0354087810e1b744e389ad148e00840bc83770c2608ac04940878042021a049c6f1030102461dd8b3480d701ac04c40898112291a043c12d010e1bca044c02f14a200840bc881300ce0dd41bb836f138e26b404c86d1044e015c0a1837b019a003451f4067811200bc528802102f2184c40990e70f1a1f0c02b90211d6239440e780668117436c02b4089800227d203ac0f500ea1d7c3694087803a0322042ca2b149e283451a81750a7e05fa041c5c1082a0a8c2db402f805e00040e588d3005e00841a288a280df0554037404b803e03b2017c97d012600bc4c880a70ae61e1c3c28709009621e406c808311f224bc31c818e8097040c048402f81220c24291802f10f2022431b804b1086029c32c808701160214327852512aa24bc156874f0c55022604280890c2e185445d892f12fa020c36f88fc805f012c0538671125e020c38380d911f20af44848843010e022c0428955055a1d64358862b117600bc1248577044e25f41df88ca81b3012c42180a70cb2021c0428089069e0dcc2b5835b06ba22ec1bd82f511c6045c7e98995072e34c41538e188107021c0458757055a2552025c0a70106021c04480d901b6008445d811113222f642f7804b02371a142e1827d037d044601088bb01b20dec045808912fa15cc3c387090ad623e41c388e30c4e16a2081c08501121ad206dc87901b2) (ReplayFast.packedGroup 6 0x2c0594113801604ca088c00b2361043e0058294821b002c379410980160632083c00b1015040e005911a81ff002c45b40fd8016326a07ac00b19bd03ce0058c1a81df002c66740e780162efa071c00b18dd03860058bfc81bf002c59540dd80162e8206dc00b18ed03660058c8c81a7002c64040cb8016241a063c00b1561030e0058ae2817f002c5c840bb80162dfa057c00b176102b60058c0c814b002c59d409f80162db204dc00b16b90266005887a812b002c684408d8016310a045c00b163d02260058c66810b002c5f840738016312a037c00b187901b60058aa480d7002c5a4405b80162a0a027c00b158900c60058a968057002c55d401d801632f200dc06f001600ec02786dd1a0e006c632861306de01b200dc00b003a013c76c800b00b6013c36e8f3b00d600ec4c9864702ee006c015819d006232ec2c480a51d0500c631391a30eae1f24328402b80560dec02d80730c8e075c0ec836b1d760e52015c00b00b6191c0bb801b009e1b7468380731916345423e803b1e760084265806b05e2189c4c98fcf0ace1f0c397802b033a0764830826d012a32ec0798033085e10cc0618405077615dc8e2402b801600ec02786dd1a0e00ac035401b801600ec027805b0dba341c0358993003600c408380e706f60674015c02b2006007c65d4073809e016c03583250171016e005802109962b841bb804f00d6189c309803b00b6341c896837b0ab5016e005802100b6132a035c00b02d5016e570837700d605aa027c00b000230ec010804f18ca132c02d8ae10c2645fa036c0bb02d5016e005806d02d60c9402d406d8042009c265405b801630ec313804f00b60084265861316d631941b88f3b1aad013e010800b009e341c0008c3b16d6132c1ba806b8c4e184c21f806586f61ab2027c00100de002c2aa801300ca013c06e800b18760bc43098b6b0dc63f04035404f8016013a035c31904560042027c5551876004c0328b6b0c260bc400e8011045618ec37a8319025a061443940198102066c0c8850b03aa01f400c808a8013170c2c3897504f6034c00440478b820abc16c8108802f149c027400b804202141a2801700161b74068400b80d602141a2812501c22e6423e800b22aa2eda005c073037201ac0058017047202141a281790102142c00f8088802f01cc0dc806b001602141a2812502f20004070860d17322bcc46380170e9a1e3402380d100da2f5a023c1b9008e3d7471c406d819607c4160406b80d602141a281790b9e0344007862100e606e4070806d118e3bfa035c085068a05e42e780d1001e038403684fd11420a3c09286210c6a1ea43d0866f195201aa042c07301c200045bd83770c36021426b808d001e3bfc602408d800201cc070808509ae30cc5bd8bf708fa38fc05f4085800203840af808100e606e430685cf0dba144c7368bf70016384490a81b1008e3d72039c00100e602140708a8e810b000403980e102be24644898f0509ae186c042808d022606c2046c00101c2057c619891912263c1430d829d01722fda042c00101c22dea039c0e1068a05e4039891901a20214489812508fa01b427e8228810b0d140bc891912260d14068862101c22e64036852f09fa18d43d1873f0ea2083c01d4073868a038453d4071835a06bc05585c510a6043407e406f8042132a036c0211751018e29b803a80a330ec8b18bfc805747ec66e4027861201b2008c0630612009c036803b15ae018c0088c5f0c263b340d340278002004462f806306de184c0e64011803a00840388bdd004e2b5c1bb8011074e30d44a58627175a34e2013c05100220e9c61a803b1f4232c424a802b00262eb401d802723521c143e1819d23f101460398919007600440398fa1196212541d38c350c4e33f45d6808d02ee02142e186d100a2194403787c3080a4072042cbad17ba252c3138084811b2eb40088bdd12960e9c61a86270c8e3b64042caed16c501ce00883a7186a2b5c0388bad17ba0ddc4a5836680e31964008897f1fbe1ab42f387b0802300445b1802117ba0dd40388cd71e9e4562038c35f12962eec00e401180e234340108bdd1296335c01d86dd19fa01cc0088ad706ee0262008c97f0a5e02ac83688e513da10140ce8127002101ce36e802680e3335c36e803b19fa125c35989ed0f8606743a884f1018d01b648c807a80571964294802b12fe01b4523809b1b1d01b636e85290b8e013a034c02100f5018e0108bdc80bb0c2403d40258b8a149c012405b98760df46324007800e01a202ac0071785013e00382aa804b001c1d84023800e1822007c023001e057a011c01d001f20340a980250046003c00086bb009e038430d81b70109013e4a58b61026601c2012c055009e009202ac64508bd013e243852b14510096057852b013e013c28680230042096a011c81f0796454c03d400f801e008c01283cb00be015429590c30d3a47dc79b80ab00b6004a012c52b0796003c011805f218605140ab802500ba046401980630156004c20b82d900860faa031c00f0a560f2c011805f2186009402e83fd035500960ab83cb00be015429590c300620094848805b80e60232012c0ab03a2029c0094023801e0f2c8a985ed015e121c41e813f028a00dc07f80a6801f0f2c02d850d015e008c42780250b8a04ac76f849f001e018a02dc6bb00b6)))) (q (q (ReplayFast.packedGroup 6 0xec05284950c261ecc3718d610e8a3f048268319006b162c0084033805a0c24059801706120464309879d00ae042c008402d8042005c4c7803f016600ec0688017131e1e746548144803f0134082837d0121005e0298021003e00a44a5801100ae005c096800f00021b8c0258fc1005a000c09290b900dd00b602b80110052252c3cb866f03e201c2014c0b5004700140594017803e140c24d88a9031200441dd80210166234402b4013869e02d4307874d0f8600040d080ba800f01b409b8072800b01dc017800700260dd400b852f00be00ec0028103033a00d40078036802f00a403b8011005e004c1ba8007001a0004307801701c203cc037847d1f0e008c0914017802200bc009822b06ea00340008016805301dc0068001036a0044017801304560dd400bc01705e20c64034812d0031005e008802f06ea1bd40bd4013802e004c006800100470d5c0344013802e001c03b8011002603040738111015e0374784873f0ebe03440b38124802f01dc0078028802747040344007804201ec0068001000e052400c400780ee3e840178007002e0dd401e4007805a12840068077002616147d08029004218e4322908b1fbe0e6416f88d506f60d840118619000d00b603b8fa100520034009800113061fbc01685870066422c12c825307c500a602f8028806700cc14081db1d2500be03b805508ee0034028803b005e029400980010362026c04c81090a5e011c064800480ab003404d803b00a214dc01780a500aa037c2978005033a025c8d140558022003404d803b0a6e00bc05283bf1f9a027c017800d05ee026a028c03b001a026c29b800d005e00ec02f80df0212004405283bf013e026c17b8fcc805f0034007803b0212027c02b800d005e026a021c5dd00b100de02b86390c460154076803b0a6e00340528021002e263c57640298a5e00140ce80170042263c0068013007600a40008037013606d407680f906ea189c17884950eae1b8c01a87790a42040c0348577080a084c2de8281028e1fba01bc03b0a6e003400080170042263c01b80ad014a189c5764037807614dc01b4017804200ec05780d1002e14dc2978005006f067404b81bc802f008409280d101ba11f40178056800f263c1d9809f024a0dd421f4005a16e003400980a70052001406a81d704da233c01b8007023e01a400b87ee800f003400980290c62024c0218033000e0eac0414037801a00a40284005a16e0034009803b005207640eb826d025a023c2028437000a0284080841b075e0ea420184f5006e040c3dd806906ae47044c78107014a02bc1ba8f8c806f142c0344005814e001405880d7060e00da047c00d002609b4014808f012705dc034408f8086112a028c607002e1f32014c63900aa00a4009404b81360564068403d8022056402b400d8dba00ec0068705001a004401e801b0096034c20491430e7a38c40778781003e1d943a0810f01da3d6c8268227025a0c5c68b80088097006c008857b0c1e14dc8b1804b01b6007c071849500a2098480691ed022a0382028c53706d60db41bd82ef05fe3a1431380508097458c24b8625022e1f0c3bf87991c6a169a01ec00d0b8609f446c802906d6181408d400d8022023c0ce809305d200f4069804b0036003408d8394809715ec07b84090206386c0254093833a000404980ab007b0ba401e40ab803614dc0289163235227b43e180db0ea2007c8d180e2812714dc0ce8093019e101468d80978eae1f240a14093811e003408d4087892612c2029c05300eb173c03440538002008402b807500a600440dd80ba80ef2464034407580d21b7401089190165014e36e80110af2000401381c5009a06c4018805303820842038c0df025603741ba800102fa0bc407040679cda01a2029c1b1012e0382024c0210092019c0968e3902190126096852900e21a7c0eb80530a0e0122029cff300023f92024c001025a067c32c852900e215c436e8055088601240eb8e3d00a501c632c808700d1019e033812d00d23acc0d48077206900fe032803e80cf11c4034403f801202cc3ce8ca9027500f60478070804b17fc04940178b0a052a006c08f007d0026092806700761b7406885370012037423e914500ad002601d85c50012003400d803d002e0342004c03b02261374055802501a200f400d800f015e01d403480c1028e084c70e8705027a0024817406792961d343e1878d00221b8c3b6828f01fe015c31185791ca2166c75890210baa0b1c0f98066828b14dc0a1d02100ad0506067813f86f604ee758805680b7016c29b803d126e006c00680be807b04ec0578495131e14dc008857b007a02ec31391a9201a1f0c13087510f320d440de82ef221202fa01ec13b015e14dc008849522c603744c7813f017e24dc01e805a827f0bfc1c390b700d220240ce89ed01cd04ee8b1800f01b90036092800d018b0ba442882270022015c6d780c4801b0a3c07f80110dba1b440688227001a015a09cc22b0021045e29c811682670c64042c2f305e20212095c0dd0456037a005c00b1285014600580508023002c00841278016308a048c00b0121048e005829e823b002c72f40538016014a08cc00b02d9039600580e4809b002c0264079801601e201cc00b00710416005810480c3002c03040578016015a08bc00b024502d600580b48167) (ReplayFast.packedGroup 5 0x1df43ce85370036068c89e90e11c6500ae113803c8033001c013800d0c260c24059809b005a10b400c40078272001c147802d06ea009c309802b01da060c07e402b801a0a3c003802d0056013c01382a106ea04d2015c007051e00b41ba80270c2604dc07c84a70e8a3f04000905106320bc4091400786ea00ac012800d000e184c3718fc1000204ca015c02506120242013c6dd000200940158027011500ae184800d0166184c3718fc100920094033802d010a024418c4027805a019a012c00d06de0004015802500ca0dbc309879d0dfe011401d4025801a184c0128001054245fc0da400b801a0124005402580d2184c1b7874d0f8600940008026804b0004006802506de00ae309803106fa0142012c001026e1564012800d0c260dbc1a7803f020a01440d840258c260dbc0068025005604d4027800122fe03ca015c02b026203f2012c36f0c26000c3cb82e9005e171409080110102142c81d805700fe0824113801b0146404415c809d04ee09ec07480a9004a0f7c11d402f80220a3c001836f0c2600bc06580b700ad00be001861306de04a200cc00d0612029403c8d8d00d5003600c800d005e01cc36e80030022010c046801f077e03ac02b40438032003417480b91c3a1c146a08e40805f184c00c836f0c761bd41748309005e089c1f0812d000201ec040921514fe01f2017c019001a0ba4017805d0102422c07d402f80320ba4309836f0f3a1bfc0979080804f0684056401f817a11f404640198612007c03d8309005200440bd86f5000a000404290ef0031007e0138005002208ac05283090052184c04d8069026a01ac3ae804d003e0142001c0030042007609280e506ee0dd401780c2800700743088003012a000403780338c4e016401d400380ea0004010801d024a000c36e80950c2201bc1788627006600ea001c01d0c2203643d987450c761bd401081250086011c03480890022000c1f0812d00c2000400c4047800a00b4061804701e90146313843e808f04dc0434043877e004201bc00100cd0056000800d0542006c0188037009e1acc3e1877f0022477c01d9163002a031c007802a806f003401b82a0802b0984308800d11ca14dc24a80cd0b46005201bc01b001a00dc13080170056184401880110af600ec29b8495019a00568d4801500b500de00680310c4e00dc3be87c700c6194201bd1df002100b6002802c806712540218d60805b0004019802d061202cc30980370dc63f040238139063217841788d39087e14dc1bd86ad0369011e01b8033005a00fe18480b3027200f630986e31f820c641788126806f00cc01683090166005c0d882f10c4e)) (q (ReplayFast.packedGroup 3 0x4512003c0210052001406240038002005c06d80ef025203d2000c0210006002c0118021000e00dc00080e70c4a263c07880d0801700040108003017e004c0084007804200040088003005a004c05f4003800200840044001800e0094000808b05d2003418481130c261d343e1813f0729000600083770032000c0138015001a0312000c001004e184c31d86e30dea1d0400d800b01da06d417883190076125482680350cb5006e00686130002006c01980388037006400d86130c761bd401582f10632089c4b4402b8036184c3ce8fc50e9a1f0c00c8001015a0504174840510a24064015401b8076184c3a687c30f2e) (q (ReplayFast.packedGroup 2 0x2c69c80210002001c029800500ae188c0068003001200741bb80148007252c00880570166000c078804a8003014c000801700ae188c010894b122600ec08981031a7100360078000800f014c010800700ae188c4a58d390017000400b8040800f000400780570042005c00e802900120dbc003801f023a) (ReplayFast.packedGroup 0 0x6900a6015c01086231296)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32217 : (runProg 6 (evenMask 217) (s32217,get4 s32217 0) p32217).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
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
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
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
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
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
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h12 h28 h46 h54 h55 h63 h64 h80 h84 h94 h96 h100 h109 h116 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u116 (R u100 (R u84 Z2702 84) 100) 116)
  have u114 := (R u116 (R u100 (R u84 Z2708 84) 100) 116)
  have u120 := (R u116 (R u100 (R u84 Z2711 84) 100) 116)
  have u124 := (R u116 (R u100 (R u84 Z2712 84) 100) 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s32217 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4026 u12 12) u114 114),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z754 u80 80),(R (R Z4824 u12 12) u124 124),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u116 (R u100 Z1864 100) 116),(R Z5465 u109 109),(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R u121 Z2960 121),(R Z6900 u55 55),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),Z4258,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨Z1067,(R Z4949 u120 120),Z1067,Z1067⟩,⟨(R u100 Z2057 100),(R Z5736 u124 124),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z3373,Z7209,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z361 71),(R Z4535 u115 115),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1276 121),(R Z5214 u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2269,(R (R Z5844 u115 115) u120 120),Z2269,Z2269⟩,⟨Z3591,Z7518,Z3591,Z3591⟩⟩,⟨⟨Z541,(R Z4695 u115 115),Z541,Z541⟩,⟨(R u63 Z1569 63),Z5329,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u57 Z2518 57),Z6678,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4064,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z854 65),(R Z4869 u12 12),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1923 u109 109),(R (R Z5485 u109 109) u120 120),(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R u57 Z3022 57),(R Z6937 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z288,(R Z4289 u114 114),Z288,Z288⟩,⟨(R Z1098 u54 54),Z4975,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u121 Z2123 121),(R (R Z5766 u109 109) u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3441,(R Z7286 u55 55),Z3441,Z3441⟩⟩,⟨⟨(R u65 Z424 65),(R Z4570 u115 115),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1339 u94 94),Z5258,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6018,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3649,Z7618,Z3649,Z3649⟩⟩,⟨⟨Z609,(R Z4740 u12 12),Z609,Z609⟩,⟨(R u1 Z1663 1),(R Z5371 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2719,Z6758,Z2719,Z2719⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4114 u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z938 u20 20),(R (R (R Z4889 u12 12) u114 114) u115 115),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1965,(R Z5537 u115 115),Z1965,Z1965⟩,⟨(R u126 Z3198 126),Z7011,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z309 7),Z4328,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1137 7),(R Z5024 u115 115),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2187,(R (R Z5791 u109 109) u115 115),Z2187,Z2187⟩,⟨Z3491,(R Z7369 u55 55),Z3491,Z3491⟩⟩,⟨⟨Z470,(R Z4603 u115 115),Z470,Z470⟩,⟨(R Z1391 u92 92),(R Z5279 u114 114),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u63 Z2415 63),Z6272,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3710,(R Z7684 u55 55),Z3710,Z3710⟩⟩,⟨⟨Z657,(R (R Z4779 u12 12) u115 115),Z657,Z657⟩,⟨Z1732,(R Z5390 u109 109),Z1732,Z1732⟩,⟨(R u126 Z2806 126),Z6797,(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4226,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1023,Z4930,Z1023,Z1023⟩,⟨(R u71 Z2007 71),(R Z5577 u115 115),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3320,Z7158,Z3320,Z3320⟩⟩,⟨⟨(R u71 Z329 71),(R Z4362 u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1203 u20 20) u32 32),(R Z5052 u124 124),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2228,(R (R Z5817 u109 109) u114 114),Z2228,Z2228⟩,⟨Z3534,(R Z7438 u80 80),Z3534,Z3534⟩⟩,⟨⟨Z489,(R Z4655 u115 115),Z489,Z489⟩,⟨Z1485,(R Z5299 u114 114),Z1485,Z1485⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6400 u55 55),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3760,(R Z7790 u55 55),Z3760,Z3760⟩⟩,⟨⟨(R u7 Z707 7),(R Z4799 u12 12),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1817 u115 115),(R (R Z5410 u115 115) u124 124),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u57 Z2941 57),Z6878,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z3994 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4031 u12 12) u115 115),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z781 u12 12) u32 32),(R (R Z4854 u12 12) u115 115),(R (R Z781 u12 12) u32 32),(R (R Z781 u12 12) u32 32)⟩,⟨Z1879,Z5469,Z1879,Z1879⟩,⟨(R u121 Z2964 121),Z6908,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4272,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1073,Z4956,Z1073,Z1073⟩,⟨(R u100 Z2069 100),(R Z5747 u120 120),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z3384,Z7232,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z367 71),(R Z4547 u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1288,Z5218,Z1288,Z1288⟩,⟨Z2275,(R (R Z5850 u120 120) u124 124),Z2275,Z2275⟩,⟨Z3596,Z7552,Z3596,Z3596⟩⟩,⟨⟨Z574,(R (R Z4702 u115 115) u124 124),Z574,Z574⟩,⟨(R u96 Z1581 96),Z5333,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R (R Z2556 u114 114) u115 115),(R Z6705 u55 55),(R (R Z2556 u114 114) u115 115),(R (R Z2556 u114 114) u115 115)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4082,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z873,(R (R Z4873 u12 12) u120 120),Z873,Z873⟩,⟨Z1931,Z5490,Z1931,Z1931⟩,⟨(R u57 Z3032 57),Z6953,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z292,(R Z4295 u115 115),Z292,Z292⟩,⟨Z1105,(R Z5006 u114 114),Z1105,Z1105⟩,⟨Z2145,(R Z5771 u120 120),Z2145,Z2145⟩,⟨Z3449,(R Z7301 u80 80),Z3449,Z3449⟩⟩,⟨⟨(R u65 Z431 65),(R Z4579 u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 Z1346 28),Z5264,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u126 Z2390 126),Z6030,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3666,(R Z7631 u55 55),Z3666,Z3666⟩⟩,⟨⟨Z623,(R Z4747 u12 12),Z623,Z623⟩,⟨(R u65 Z1692 65),(R Z5376 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2743 u54 54) u55 55) u61 61),Z6765,(R (R (R Z2743 u54 54) u55 55) u61 61),(R (R (R Z2743 u54 54) u55 55) u61 61)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4194,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z969 u115 115),(R (R Z4894 u12 12) u115 115),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1972,(R Z5548 u120 120),Z1972,Z1972⟩,⟨(R u126 Z3204 126),(R Z7035 u55 55),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z316 7),Z4336,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1151 u55 55),(R (R Z5033 u109 109) u120 120),(R Z1151 u55 55),(R Z1151 u55 55)⟩,⟨Z2194,(R Z5797 u115 115),Z2194,Z2194⟩,⟨Z3501,Z7383,Z3501,Z3501⟩⟩,⟨⟨Z477,(R Z4624 u109 109),Z477,Z477⟩,⟨(R (R u28 (R Z1416 u20 20) 28) u32 32),(R Z5283 u124 124),(R (R u28 (R Z1416 u20 20) 28) u32 32),(R (R u28 (R Z1416 u20 20) 28) u32 32)⟩,⟨(R (R Z2448 u109 109) u127 127),(R Z6318 u80 80),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3719,Z7712,Z3719,Z3719⟩⟩,⟨⟨(R Z675 u46 46),(R Z4784 u12 12),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1743,(R (R Z5394 u109 109) u120 120),Z1743,Z1743⟩,⟨(R (R (R Z2872 u115 115) u120 120) u127 127),Z6813,(R (R (R Z2872 u115 115) u120 120) u127 127),(R (R (R Z2872 u115 115) u120 120) u127 127)⟩,Z3885⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4231 u114 114),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1032,(R Z4934 u120 120),Z1032,Z1032⟩,⟨(R u71 Z2016 71),(R Z5711 u114 114),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3324,(R Z7173 u80 80),Z3324,Z3324⟩⟩,⟨⟨(R u71 Z333 71),(R Z4392 u109 109),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u96 (R u84 Z1219 84) 96),Z5197,(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,⟨Z2236,(R (R (R Z5823 u109 109) u114 114) u115 115),Z2236,Z2236⟩,⟨Z3547,(R (R Z7460 u55 55) u80 80),Z3547,Z3547⟩⟩,⟨⟨Z493,(R Z4666 u124 124),Z493,Z493⟩,⟨(R Z1496 u94 94),(R Z5307 u120 120),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2488,Z6470,Z2488,Z2488⟩,⟨Z3775,(R Z7836 u55 55),Z3775,Z3775⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4805 u12 12) u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1848 100),Z5421,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6886 u80 80),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,(R Z4010 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4038 u12 12) u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z814 1),(R (R Z4860 u12 12) u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1897,Z5474,Z1897,Z1897⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6912,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4280,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1077,(R Z4961 u115 115),Z1077,Z1077⟩,⟨Z2083,Z5754,Z2083,Z2083⟩,⟨Z3390,Z7260,Z3390,Z3390⟩⟩,⟨⟨(R u1 Z389 1),(R Z4560 u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u28 Z1299 28),Z5226,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R u100 Z2283 100),(R (R Z5864 u115 115) u124 124),(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3613,Z7572,Z3613,Z3613⟩⟩,⟨⟨(R (R Z593 u80 80) u92 92),(R Z4715 u124 124),(R (R Z593 u80 80) u92 92),(R (R Z593 u80 80) u92 92)⟩,⟨(R Z1605 u127 127),(R Z5338 u124 124),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2585 u54 54),Z6725,(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4093,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z888 u20 20),(R (R Z4879 u12 12) u109 109),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5495 u114 114),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R (R Z3069 u115 115) u124 124) u127 127),Z6968,(R (R (R Z3069 u115 115) u124 124) u127 127),(R (R (R Z3069 u115 115) u124 124) u127 127)⟩⟩,⟨⟨Z296,Z4299,Z296,Z296⟩,⟨(R Z1123 u94 94),(R Z5010 u124 124),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2161 u46 46),(R (R Z5777 u114 114) u124 124),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3458,Z7326,Z3458,Z3458⟩⟩,⟨⟨Z447,(R Z4584 u124 124),Z447,Z447⟩,⟨Z1379,Z5270,Z1379,Z1379⟩,⟨Z2401,(R Z6100 u55 55),Z2401,Z2401⟩,⟨Z3674,(R Z7659 u55 55),Z3674,Z3674⟩⟩,⟨⟨(R Z647 u109 109),(R Z4769 u12 12),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u65 Z1700 65),(R Z5380 u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2758,Z6774,Z2758,Z2758⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4215,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1002 84),(R (R (R Z4901 u12 12) u120 120) u124 124),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1976,(R Z5557 u124 124),Z1976,Z1976⟩,⟨(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),(R Z7073 u80 80),(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4346 u114 114),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1165 71),(R Z5039 u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2204,(R (R Z5802 u114 114) u115 115),Z2204,Z2204⟩,⟨Z3519,Z7392,Z3519,Z3519⟩⟩,⟨⟨Z481,(R (R Z4639 u109 109) u120 120),Z481,Z481⟩,⟨Z1455,(R (R Z5289 u109 109) u120 120),Z1455,Z1455⟩,⟨(R Z2452 u127 127),(R Z6338 u80 80),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3735,(R Z7722 u55 55),Z3735,Z3735⟩⟩,⟨⟨Z683,(R Z4790 u12 12),Z683,Z683⟩,⟨Z1756,Z5399,Z1756,Z1756⟩,⟨(R (R (R Z2876 u115 115) u120 120) u127 127),Z6851,(R (R (R Z2876 u115 115) u120 120) u127 127),(R (R (R Z2876 u115 115) u120 120) u127 127)⟩,(R Z3982 u12 12)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4239,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1046,Z4941,Z1046,Z1046⟩,⟨(R u71 Z2022 71),Z5718,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3341,Z7184,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z337 7),(R Z4402 u115 115),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1239 57),Z5201,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2240,(R (R (R Z5830 u109 109) u115 115) u124 124),Z2240,Z2240⟩,⟨Z3566,(R Z7475 u80 80),Z3566,Z3566⟩⟩,⟨⟨Z522,(R (R Z4676 u114 114) u115 115),Z522,Z522⟩,⟨(R u62 Z1509 62),Z5316,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2504 u80 80),Z6618,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3782,Z7843,Z3782,Z3782⟩⟩,⟨⟨(R u7 Z723 7),(R Z4809 u12 12),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u116 (R u100 Z1852 100) 116),(R Z5429 u124 124),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R u121 Z2952 121),Z6890,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4016 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4044 u12 12) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z843 65),(R Z4864 u12 12),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1909,(R Z5478 u120 120),Z1909,Z1909⟩,⟨Z3018,Z6920,Z3018,Z3018⟩⟩,⟨⟨Z268,Z4285,Z268,Z268⟩,⟨Z1082,Z4969,Z1082,Z1082⟩,⟨(R u57 Z2100 57),(R Z5758 u120 120),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3424,Z7267,Z3424,Z3424⟩⟩,⟨⟨(R u65 Z415 65),(R Z4566 u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1313,(R Z5230 u115 115),Z1313,Z1313⟩,⟨Z2313,Z5974,Z2313,Z2313⟩,⟨Z3642,(R Z7604 u55 55),Z3642,Z3642⟩⟩,⟨⟨(R (R Z597 u80 80) u92 92),(R Z4734 u12 12),(R (R Z597 u80 80) u92 92),(R (R Z597 u80 80) u92 92)⟩,⟨(R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96),(R Z5367 u114 114),(R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96),(R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96)⟩,⟨(R (R Z2634 u52 52) u55 55),Z6750,(R (R Z2634 u52 52) u55 55),(R (R Z2634 u52 52) u55 55)⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4098 u114 114),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z902 84),(R (R Z4884 u12 12) u115 115),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1957,(R (R Z5501 u115 115) u124 124),Z1957,Z1957⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6987,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4306 u124 124),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R Z1128 u94 94),(R Z5018 u120 120),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2180,(R Z5783 u120 120),Z2180,Z2180⟩,⟨Z3472,Z7347,Z3472,Z3472⟩⟩,⟨⟨(R Z461 u12 12),(R Z4597 u114 114),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1387,(R Z5274 u120 120),Z1387,Z1387⟩,⟨(R u63 Z2407 63),(R Z6232 u55 55),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3691,Z7674,Z3691,Z3691⟩⟩,⟨⟨Z652,(R Z4775 u12 12),Z652,Z652⟩,⟨Z1706,(R Z5385 u115 115),Z1706,Z1706⟩,⟨Z2767,(R Z6784 u80 80),Z2767,Z2767⟩,Z3877⟩⟩,⟨⟨⟨Z87,(R Z4221 u109 109),Z87,Z87⟩,⟨(R u116 (R u84 Z1009 84) 116),Z4926,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u7 Z1986 7),(R Z5567 u115 115),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u96 Z3306 96) 126),Z7112,(R u126 (R u96 Z3306 96) 126),(R u126 (R u96 Z3306 96) 126)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4351 u115 115),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1172 71),(R Z5047 u115 115),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2219,(R Z5807 u115 115),Z2219,Z2219⟩,⟨Z3527,(R Z7417 u80 80),Z3527,Z3527⟩⟩,⟨⟨Z485,(R Z4650 u114 114),Z485,Z485⟩,⟨(R Z1470 u61 61),Z5294,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2461,Z6370,Z2461,Z2461⟩,⟨Z3741,Z7777,Z3741,Z3741⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R Z4794 u12 12) u115 115),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R Z1788 u36 36),(R Z5404 u114 114),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6869,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,(R Z3987 u12 12)⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R Z4247 u124 124),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z1054,Z4945,Z1054,Z1054⟩,⟨Z2032,(R (R Z5730 u109 109) u124 124),Z2032,Z2032⟩,⟨Z3355,(R Z7195 u80 80),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z341 7),(R Z4415 u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1268 121),(R Z5205 u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2245,(R Z5839 u114 114),Z2245,Z2245⟩,⟨Z3582,Z7495,Z3582,Z3582⟩⟩,⟨⟨Z529,(R (R Z4685 u114 114) u124 124),Z529,Z529⟩,⟨(R u62 Z1520 62),Z5320,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u57 Z2509 57),(R Z6652 u55 55),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3787⟩,⟨⟨(R u71 Z746 71),(R Z4817 u12 12),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1859 100),(R Z5459 u115 115),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u121 Z2956 121),Z6895,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4022 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4027 u12 12) u114 114),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z762,(R Z4849 u12 12),Z762,Z762⟩,⟨(R u100 Z1866 100),Z5466,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u121 Z2961 121),Z6901,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z194,Z4260,Z194,Z194⟩,⟨Z1070,(R Z4950 u124 124),Z1070,Z1070⟩,⟨Z2058,(R (R Z5741 u114 114) u124 124),Z2058,Z2058⟩,⟨Z3375,Z7223,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z363 71),(R Z4536 u115 115),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1277 121),Z5215,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u100 Z2270 100),(R (R Z5845 u115 115) u124 124),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3593,Z7533,Z3593,Z3593⟩⟩,⟨⟨Z543,(R Z4696 u115 115),Z543,Z543⟩,⟨(R u63 Z1571 63),Z5330,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u57 Z2521 57),(R Z6686 u55 55),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4068,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z856 65),(R (R Z4870 u12 12) u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1924,(R (R Z5486 u109 109) u124 124),Z1924,Z1924⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6940 u80 80),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z289,(R Z4291 u114 114),Z289,Z289⟩,⟨(R Z1101 u54 54),(R Z4976 u120 120),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u121 Z2125 121),(R Z5768 u114 114),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3443,Z7287,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z427 65),(R Z4571 u115 115),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1340 u92 92) u94 94),Z5259,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R Z2321 u61 61),(R Z6026 u55 55),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3651,(R Z7626 u55 55),Z3651,Z3651⟩⟩,⟨⟨Z615,(R Z4741 u12 12),Z615,Z615⟩,⟨(R u1 Z1666 1),Z5373,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2738,Z6759,Z2738,Z2738⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4115 u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z940 u20 20),(R (R Z4890 u12 12) u114 114),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1966,(R Z5540 u124 124),Z1966,Z1966⟩,⟨(R u126 Z3200 126),Z7018,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z312 7),Z4330,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1141 7),(R Z5026 u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2188,(R Z5792 u109 109),Z2188,Z2188⟩,⟨Z3493,Z7371,Z3493,Z3493⟩⟩,⟨⟨Z472,(R Z4614 u124 124),Z472,Z472⟩,⟨(R Z1392 u92 92),(R Z5280 u115 115),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u63 Z2417 63),Z6282,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3712,(R Z7686 u55 55),Z3712,Z3712⟩⟩,⟨⟨Z663,(R Z4780 u12 12),Z663,Z663⟩,⟨(R Z1734 u36 36),(R (R Z5391 u109 109) u114 114),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u126 Z2807 126),Z6800,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3882⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4227,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1025,(R Z4931 u114 114),Z1025,Z1025⟩,⟨(R u71 Z2010 71),(R (R Z5579 u115 115) u124 124),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3321,Z7160,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z330 71),(R Z4363 u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1207 u20 20) u32 32),(R (R Z5054 u120 120) u124 124),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2233,(R (R Z5818 u109 109) u115 115),Z2233,Z2233⟩,⟨Z3538,(R Z7455 u80 80),Z3538,Z3538⟩⟩,⟨⟨Z490,(R Z4656 u115 115),Z490,Z490⟩,⟨Z1487,(R (R Z5301 u114 114) u124 124),Z1487,Z1487⟩,⟨(R (R Z2478 u46 46) u64 64),Z6426,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3762,(R Z7795 u55 55),Z3762,Z3762⟩⟩,⟨⟨(R u7 Z710 7),(R Z4802 u12 12),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1845 100),(R Z5412 u120 120),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u57 Z2945 57),(R Z6882 u55 55),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z3996 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4034 u12 12),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z782 u32 32),(R (R Z4856 u12 12) u120 120),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1888,(R Z5470 u120 120),Z1888,Z1888⟩,⟨Z2965,Z6909,Z2965,Z2965⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4275,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1074,Z4957,Z1074,Z1074⟩,⟨Z2071,(R Z5748 u124 124),Z2071,Z2071⟩,⟨Z3385,Z7233,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z370 71),(R Z4548 u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u28 Z1289 28),(R Z5219 u120 120),(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨(R u100 Z2277 100),(R (R (R Z5855 u114 114) u115 115) u124 124),(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3609,Z7561,Z3609,Z3609⟩⟩,⟨⟨Z576,(R (R Z4703 u115 115) u124 124),Z576,Z576⟩,⟨(R u96 Z1582 96),(R Z5334 u114 114),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2570,(R Z6706 u55 55),Z2570,Z2570⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4084,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z882,(R (R Z4874 u12 12) u124 124),Z882,Z882⟩,⟨Z1937,(R Z5491 u120 120),Z1937,Z1937⟩,⟨(R u57 Z3033 57),Z6955,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z293,(R Z4296 u115 115),Z293,Z293⟩,⟨Z1114,(R Z5007 u115 115),Z1114,Z1114⟩,⟨Z2151,(R Z5772 u124 124),Z2151,Z2151⟩,⟨Z3451,(R Z7302 u80 80),Z3451,Z3451⟩⟩,⟨⟨Z436,(R Z4581 u124 124),Z436,Z436⟩,⟨(R u28 Z1347 28),(R Z5266 u124 124),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u126 Z2391 126),Z6032,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3670,Z7637,Z3670,Z3670⟩⟩,⟨⟨Z625,(R (R Z4748 u12 12) u120 120),Z625,Z625⟩,⟨(R u65 Z1694 65),(R Z5377 u115 115),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6766,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4196,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z997 84),(R (R (R Z4895 u12 12) u115 115) u120 120),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1973,(R Z5549 u124 124),Z1973,Z1973⟩,⟨(R u126 Z3205 126),Z7047,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4340 u109 109),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1158 71),(R Z5036 u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2196,Z5798,Z2196,Z2196⟩,⟨Z3503,Z7384,Z3503,Z3503⟩⟩,⟨⟨Z478,(R (R Z4631 u109 109) u115 115),Z478,Z478⟩,⟨(R (R u28 (R (R Z1419 u12 12) u20 20) 28) u32 32),(R Z5285 u109 109),(R (R u28 (R (R Z1419 u12 12) u20 20) 28) u32 32),(R (R u28 (R (R Z1419 u12 12) u20 20) 28) u32 32)⟩,⟨(R Z2449 u109 109),(R Z6322 u80 80),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3722,Z7718,Z3722,Z3722⟩⟩,⟨⟨(R Z676 u46 46),(R Z4785 u12 12),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u100 Z1749 100),(R (R Z5395 u109 109) u124 124),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R (R (R Z2873 u115 115) u120 120) u127 127),Z6823,(R (R (R Z2873 u115 115) u120 120) u127 127),(R (R (R Z2873 u115 115) u120 120) u127 127)⟩,Z3914⟩⟩,⟨⟨⟨Z141,(R Z4232 u114 114),Z141,Z141⟩,⟨Z1038,(R Z4935 u124 124),Z1038,Z1038⟩,⟨(R u71 Z2018 71),(R Z5712 u115 115),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3326,Z7176,Z3326,Z3326⟩⟩,⟨⟨Z334,Z4396,Z334,Z334⟩,⟨(R u96 Z1222 96),Z5198,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2237,(R (R Z5824 u109 109) u114 114),Z2237,Z2237⟩,⟨Z3548,(R Z7468 u80 80),Z3548,Z3548⟩⟩,⟨⟨(R Z514 u12 12),(R Z4667 u124 124),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1497 u94 94),(R Z5308 u124 124),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2501,Z6472,Z2501,Z2501⟩,⟨Z3776,Z7837,Z3776,Z3776⟩⟩,⟨⟨(R u7 Z719 7),(R Z4806 u12 12),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1849 100),Z5422,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u121 Z2949 121),Z6887,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4011 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4041 u12 12) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z817 1),(R Z4861 u12 12),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1898,(R Z5475 u114 114),Z1898,Z1898⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6913,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4282 u109 109),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1078,Z4962,Z1078,Z1078⟩,⟨(R u57 Z2086 57),(R Z5755 u114 114),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3412,Z7261,Z3412,Z3412⟩⟩,⟨⟨(R u1 Z392 1),Z4562,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u28 Z1300 28),(R Z5227 u109 109),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u100 Z2286 100),(R (R (R Z5866 u115 115) u120 120) u124 124),(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3620,Z7582,Z3620,Z3620⟩⟩,⟨⟨(R Z594 u80 80),(R Z4716 u124 124),(R Z594 u80 80),(R Z594 u80 80)⟩,⟨(R u96 Z1641 96),Z5363,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R (R Z2586 u52 52) u54 54),Z6728,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4094,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z891 84),(R (R (R Z4880 u12 12) u109 109) u120 120),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5496 u114 114) u120 120),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u28 Z3081 28),Z6976,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨Z297,Z4300,Z297,Z297⟩,⟨(R Z1124 u94 94),Z5012,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2162 u46 46),(R Z5779 u115 115),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3469,Z7334,Z3469,Z3469⟩⟩,⟨⟨Z450,(R Z4590 u109 109),Z450,Z450⟩,⟨Z1384,(R Z5271 u114 114),Z1384,Z1384⟩,⟨Z2402,(R Z6168 u55 55),Z2402,Z2402⟩,⟨Z3675,Z7661,Z3675,Z3675⟩⟩,⟨⟨(R Z649 u109 109),(R Z4770 u12 12),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u65 Z1701 65),(R Z5382 u109 109),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2761,Z6775,Z2761,Z2761⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4216,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z4921,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1977,(R Z5562 u109 109),Z1977,Z1977⟩,⟨(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R Z7076 u80 80),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4347 u114 114),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1167 71),(R Z5040 u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2207,(R Z5803 u114 114),Z2207,Z2207⟩,⟨Z3521,(R Z7396 u55 55),Z3521,Z3521⟩⟩,⟨⟨Z482,(R (R Z4642 u109 109) u124 124),Z482,Z482⟩,⟨Z1461,(R (R Z5290 u109 109) u124 124),Z1461,Z1461⟩,⟨(R (R Z2453 u109 109) u127 127),(R (R Z6345 u55 55) u80 80),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3737,Z7727,Z3737,Z3737⟩⟩,⟨⟨Z696,(R (R Z4791 u12 12) u109 109),Z696,Z696⟩,⟨(R Z1763 u114 114),(R Z5400 u120 120),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64),Z6852,(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64),(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64)⟩,(R Z3984 u12 12)⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z4240,(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨Z1049,Z4942,Z1049,Z1049⟩,⟨(R u71 Z2023 71),(R Z5719 u114 114),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3351,Z7185,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z338 7),(R Z4403 u115 115),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1242 57),(R Z5202 u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2241,(R (R Z5833 u109 109) u124 124),Z2241,Z2241⟩,⟨Z3568,(R Z7476 u80 80),Z3568,Z3568⟩⟩,⟨⟨Z523,(R Z4679 u114 114),Z523,Z523⟩,⟨(R u62 Z1510 62),Z5317,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2505 u80 80),(R Z6628 u55 55),(R Z2505 u80 80),(R Z2505 u80 80)⟩,⟨Z3783,(R Z7847 u55 55),Z3783,Z3783⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4810 u12 12) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u116 (R u100 Z1854 100) 116),Z5454,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u121 Z2953 121),Z6892,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4018 u12 12) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4056,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z845 65),(R (R Z4865 u12 12) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1919 u109 109),(R Z5479 u124 124),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6923,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z269,Z4286,Z269,Z269⟩,⟨Z1084,Z4972,Z1084,Z1084⟩,⟨(R u121 Z2112 121),(R Z5759 u124 124),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3425,Z7275,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z418 65),(R Z4567 u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1322,Z5231,Z1322,Z1322⟩,⟨(R (R Z2316 u46 46) u61 61),Z6005,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3644,Z7606,Z3644,Z3644⟩⟩,⟨⟨(R (R Z598 u80 80) u92 92),(R Z4735 u12 12),(R (R Z598 u80 80) u92 92),(R (R Z598 u80 80) u92 92)⟩,⟨(R u96 (R (R Z1656 u80 80) u94 94) 96),(R Z5368 u115 115),(R u96 (R (R Z1656 u80 80) u94 94) 96),(R u96 (R (R Z1656 u80 80) u94 94) 96)⟩,⟨(R (R Z2635 u52 52) u55 55),Z6751,(R (R Z2635 u52 52) u55 55),(R (R Z2635 u52 52) u55 55)⟩,Z3837⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4099 u114 114),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z904 84),(R Z4885 u12 12),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1960,(R Z5504 u124 124),Z1960,Z1960⟩,⟨(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),Z6988,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4307 u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1129,(R Z5019 u124 124),Z1129,Z1129⟩,⟨Z2183,(R Z5784 u124 124),Z2183,Z2183⟩,⟨Z3473,Z7364,Z3473,Z3473⟩⟩,⟨⟨(R Z464 u12 12),(R Z4598 u114 114),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R Z1388 u92 92),(R Z5275 u124 124),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u63 Z2409 63),Z6245,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3696,Z7675,Z3696,Z3696⟩⟩,⟨⟨Z653,(R (R Z4776 u12 12) u109 109),Z653,Z653⟩,⟨Z1712,Z5386,Z1712,Z1712⟩,⟨Z2769,(R Z6787 u80 80),Z2769,Z2769⟩,Z3878⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4222 u109 109),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z4927,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u7 Z1990 7),(R Z5569 u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3317,Z7122,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z326 71),(R Z4352 u115 115),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1174 71),(R (R Z5048 u115 115) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2222,(R (R Z5809 u115 115) u124 124),Z2222,Z2222⟩,⟨Z3530,(R Z7418 u80 80),Z3530,Z3530⟩⟩,⟨⟨Z486,(R Z4651 u114 114),Z486,Z486⟩,⟨(R Z1471 u61 61),(R Z5295 u120 120),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2463,Z6382,Z2463,Z2463⟩,⟨Z3756,Z7782,Z3756,Z3756⟩⟩,⟨⟨(R Z703 u94 94),(R Z4795 u12 12),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u100 Z1792 100),(R (R Z5405 u114 114) u120 120),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u57 Z2933 57),Z6871,(R u57 Z2933 57),(R u57 Z2933 57)⟩,(R Z3988 u12 12)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4248 u124 124),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1056,(R Z4946 u114 114),Z1056,Z1056⟩,⟨Z2038,(R Z5732 u114 114),Z2038,Z2038⟩,⟨Z3357,(R Z7196 u80 80),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z342 7),(R Z4416 u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1270 121),(R Z5206 u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2248,(R (R Z5840 u114 114) u120 120),Z2248,Z2248⟩,⟨Z3583,Z7506,Z3583,Z3583⟩⟩,⟨⟨Z535,(R (R Z4686 u114 114) u124 124),Z535,Z535⟩,⟨Z1553,(R Z5321 u114 114),Z1553,Z1553⟩,⟨(R u57 Z2512 57),Z6658,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3789⟩,⟨⟨(R u71 Z748 71),(R Z4819 u12 12),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u116 (R u100 Z1860 100) 116),(R Z5461 u120 120),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u121 Z2957 121),Z6896,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4023 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4028 u12 12) u114 114),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z779 u12 12) u32 32),(R Z4852 u12 12),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨Z1871,(R Z5467 u114 114),Z1871,Z1871⟩,⟨(R u121 Z2962 121),(R Z6902 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4269,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1071,Z4952,Z1071,Z1071⟩,⟨(R u100 Z2061 100),(R Z5743 u115 115),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z3378,Z7224,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z364 71),Z4539,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1279 121),(R Z5216 u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2272,(R Z5847 u120 120),Z2272,Z2272⟩,⟨Z3594,Z7541,Z3594,Z3594⟩⟩,⟨⟨Z544,(R (R Z4699 u115 115) u120 120),Z544,Z544⟩,⟨(R Z1574 u32 32),Z5331,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u121 Z2550 121),(R Z6688 u55 55),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3808⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4077,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z859,(R (R Z4871 u12 12) u115 115),Z859,Z859⟩,⟨Z1925,(R Z5488 u114 114),Z1925,Z1925⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6941 u80 80),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z290,(R Z4292 u114 114),Z290,Z290⟩,⟨(R Z1102 u54 54),(R Z4977 u124 124),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z2136,(R Z5769 u115 115),Z2136,Z2136⟩,⟨Z3445,(R Z7298 u80 80),Z3445,Z3445⟩⟩,⟨⟨(R u65 Z428 65),Z4575,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1341,Z5261,Z1341,Z1341⟩,⟨(R u126 Z2386 126),(R Z6028 u55 55),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3661,Z7627,Z3661,Z3661⟩⟩,⟨⟨Z620,(R Z4744 u12 12),Z620,Z620⟩,⟨(R u1 Z1672 1),(R Z5374 u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2740 u54 54) u55 55) u61 61),(R Z6763 u55 55),(R (R (R Z2740 u54 54) u55 55) u61 61),(R (R (R Z2740 u54 54) u55 55) u61 61)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4116 u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z945 84),(R (R (R Z4891 u12 12) u114 114) u120 120),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1969,Z5542,Z1969,Z1969⟩,⟨(R u126 Z3201 126),(R Z7026 u55 55),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z314 7),Z4332,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1143 7),(R Z5027 u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2189,(R (R Z5794 u109 109) u124 124),Z2189,Z2189⟩,⟨Z3498,Z7378,Z3498,Z3498⟩⟩,⟨⟨Z473,(R Z4616 u124 124),Z473,Z473⟩,⟨(R u28 Z1398 28),Z5281,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2432,(R Z6292 u55 55),Z2432,Z2432⟩,⟨Z3713,Z7706,Z3713,Z3713⟩⟩,⟨⟨Z664,(R (R Z4781 u12 12) u120 120),Z664,Z664⟩,⟨(R u100 Z1739 100),(R (R Z5392 u109 109) u115 115),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u126 Z2818 126),Z6801,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3883⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4228,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1027,(R Z4932 u115 115),Z1027,Z1027⟩,⟨(R u71 Z2012 71),(R Z5582 u124 124),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3322,(R Z7162 u55 55),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z331 71),(R Z4364 u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u96 Z1210 96),Z5193,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2234,(R Z5819 u109 109),Z2234,Z2234⟩,⟨Z3545,(R Z7456 u80 80),Z3545,Z3545⟩⟩,⟨⟨Z491,Z4659,Z491,Z491⟩,⟨Z1490,(R Z5303 u115 115),Z1490,Z1490⟩,⟨Z2482,Z6428,Z2482,Z2482⟩,⟨Z3763,(R Z7816 u55 55),Z3763,Z3763⟩⟩,⟨⟨(R u7 Z713 7),(R Z4803 u12 12),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1846 100),(R Z5413 u124 124),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u57 Z2946 57),Z6884,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4006 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4035 u12 12),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z783 u12 12) u32 32),(R (R Z4857 u12 12) u124 124),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨Z1893,(R Z5471 u124 124),Z1893,Z1893⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6910,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4276,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1075,Z4959,Z1075,Z1075⟩,⟨(R u100 Z2074 100),(R (R Z5750 u120 120) u124 124),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z3386,Z7242,Z3386,Z3386⟩⟩,⟨⟨(R Z386 u80 80),Z4554,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u28 Z1290 28),(R Z5220 u124 124),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u100 Z2279 100),(R (R Z5858 u114 114) u124 124),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3610,(R Z7563 u55 55),Z3610,Z3610⟩⟩,⟨⟨Z581,(R (R Z4704 u115 115) u124 124),Z581,Z581⟩,⟨(R u96 Z1584 96),(R Z5335 u115 115),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R (R Z2581 u52 52) u54 54),(R Z6708 u55 55),(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4086,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z884,(R (R Z4876 u12 12) u109 109),Z884,Z884⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5492 u124 124),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z3034 57),Z6965,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z294,Z4297,Z294,Z294⟩,⟨Z1118,Z5008,Z1118,Z1118⟩,⟨(R Z2157 u46 46),(R (R Z5774 u114 114) u115 115),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3452,(R (R Z7306 u55 55) u80 80),Z3452,Z3452⟩⟩,⟨⟨Z440,(R Z4582 u124 124),Z440,Z440⟩,⟨(R u28 Z1349 28),Z5268,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u126 Z2393 126),Z6077,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3671,Z7639,Z3671,Z3671⟩⟩,⟨⟨Z628,(R (R Z4749 u12 12) u124 124),Z628,Z628⟩,⟨(R u65 Z1695 65),Z5378,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2746,Z6770,Z2746,Z2746⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4200,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z999 84),(R (R (R Z4896 u12 12) u115 115) u124 124),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1974,Z5552,Z1974,Z1974⟩,⟨(R u126 Z3207 126),Z7059,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z318 71),Z4342,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1161 71),(R Z5037 u115 115),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2198,(R Z5799 u120 120),Z2198,Z2198⟩,⟨Z3505,Z7385,Z3505,Z3505⟩⟩,⟨⟨Z479,(R (R Z4632 u109 109) u115 115),Z479,Z479⟩,⟨(R (R u28 (R (R Z1420 u12 12) u20 20) 28) u32 32),(R (R Z5286 u109 109) u114 114),(R (R u28 (R (R Z1420 u12 12) u20 20) 28) u32 32),(R (R u28 (R (R Z1420 u12 12) u20 20) 28) u32 32)⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z6326 u80 80),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3727,Z7719,Z3727,Z3727⟩⟩,⟨⟨(R Z677 u46 46),(R Z4788 u12 12),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u100 Z1751 100),(R Z5397 u114 114),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R (R Z2874 u115 115) u120 120),Z6833,(R (R Z2874 u115 115) u120 120),(R (R Z2874 u115 115) u120 120)⟩,(R Z3974 u12 12)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4235 u115 115),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1041,Z4937,Z1041,Z1041⟩,⟨(R u71 Z2019 71),(R Z5714 u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3333,Z7179,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z335 7),(R Z4398 u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u96 (R u84 Z1225 84) 96),Z5199,(R u96 (R u84 Z1225 84) 96),(R u96 (R u84 Z1225 84) 96)⟩,⟨Z2238,(R (R (R Z5826 u109 109) u114 114) u124 124),Z2238,Z2238⟩,⟨Z3550,(R (R Z7473 u55 55) u80 80),Z3550,Z3550⟩⟩,⟨⟨(R Z515 u12 12),(R Z4668 u124 124),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1498 u94 94),(R (R Z5310 u120 120) u124 124),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R Z2502 u80 80),(R Z6492 u55 55),(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨Z3778,(R Z7839 u55 55),Z3778,Z3778⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4807 u12 12) u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u116 (R u100 Z1850 100) 116),Z5424,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R u121 Z2950 121),Z6888,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4012 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4042 u12 12) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z819 1),(R (R Z4862 u12 12) u114 114),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1900,(R Z5476 u115 115),Z1900,Z1900⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6914,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z247,(R Z4283 u109 109),Z247,Z247⟩,⟨Z1079,(R Z4963 u120 120),Z1079,Z1079⟩,⟨(R u57 Z2089 57),(R Z5756 u115 115),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3413,(R Z7264 u55 55),Z3413,Z3413⟩⟩,⟨⟨(R u1 Z398 1),Z4563,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u28 Z1302 28),Z5228,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R Z2291 u124 124),(R (R Z5869 u120 120) u124 124),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3632,Z7599,Z3632,Z3632⟩⟩,⟨⟨(R (R Z595 u80 80) u92 92),(R (R Z4722 u120 120) u124 124),(R (R Z595 u80 80) u92 92),(R (R Z595 u80 80) u92 92)⟩,⟨(R u96 (R (R (R Z1653 u80 80) u92 92) u94 94) 96),Z5364,(R u96 (R (R (R Z1653 u80 80) u92 92) u94 94) 96),(R u96 (R (R (R Z1653 u80 80) u92 92) u94 94) 96)⟩,⟨Z2629,Z6742,Z2629,Z2629⟩,Z3831⟩⟩,⟨⟨⟨Z35,Z4095,Z35,Z35⟩,⟨(R u84 Z892 84),(R (R (R Z4881 u12 12) u109 109) u124 124),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1953,(R (R Z5497 u114 114) u124 124),Z1953,Z1953⟩,⟨(R (R Z3092 u52 52) u64 64),Z6978,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z298,(R Z4303 u120 120),Z298,Z298⟩,⟨(R Z1126 u94 94),Z5014,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2167,(R (R Z5780 u115 115) u120 120),Z2167,Z2167⟩,⟨Z3470,Z7337,Z3470,Z3470⟩⟩,⟨⟨Z458,Z4594,Z458,Z458⟩,⟨Z1385,(R Z5272 u115 115),Z1385,Z1385⟩,⟨Z2403,Z6210,Z2403,Z2403⟩,⟨Z3677,Z7662,Z3677,Z3677⟩⟩,⟨⟨(R Z650 u109 109),(R Z4773 u12 12),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u65 Z1703 65),Z5383,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2764,(R Z6779 u80 80),Z2764,Z2764⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4218,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z4922,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u7 Z1981 7),(R (R Z5563 u109 109) u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7089,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4348 u114 114),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1169 71),(R (R Z5044 u114 114) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2209,(R (R Z5804 u114 114) u120 120),Z2209,Z2209⟩,⟨Z3522,(R Z7405 u80 80),Z3522,Z3522⟩⟩,⟨⟨Z483,(R (R Z4643 u109 109) u124 124),Z483,Z483⟩,⟨Z1464,(R Z5292 u114 114),Z1464,Z1464⟩,⟨Z2454,(R (R Z6346 u55 55) u80 80),Z2454,Z2454⟩,⟨Z3738,(R Z7729 u55 55),Z3738,Z3738⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z4792 u12 12),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1765,(R Z5401 u124 124),Z1765,Z1765⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64),Z6864,(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64),(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64)⟩,(R Z3985 u12 12)⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),(R Z4243 u120 120),(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨Z1051,Z4943,Z1051,Z1051⟩,⟨Z2024,(R Z5720 u115 115),Z2024,Z2024⟩,⟨Z3352,(R Z7187 u55 55),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z339 7),Z4408,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1248 57),(R Z5203 u115 115),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2242,(R (R (R Z5835 u109 109) u120 120) u124 124),Z2242,Z2242⟩,⟨Z3570,(R (R Z7478 u55 55) u80 80),Z3570,Z3570⟩⟩,⟨⟨Z525,(R (R Z4683 u114 114) u120 120),Z525,Z525⟩,⟨(R u62 Z1518 62),Z5318,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R Z2506 u80 80),Z6634,(R Z2506 u80 80),(R Z2506 u80 80)⟩,⟨Z3784,(R Z7850 u55 55),Z3784,Z3784⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4811 u12 12) u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u116 (R u100 Z1856 100) 116),Z5457,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R u121 Z2954 121),Z6893,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4020 u12 12) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4058,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z847 65),(R (R Z4866 u12 12) u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1921 u109 109),(R (R Z5482 u109 109) u114 114),(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨(R u57 Z3020 57),Z6926,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z270,Z4287,Z270,Z270⟩,⟨Z1087,(R Z4973 u114 114),Z1087,Z1087⟩,⟨(R u121 Z2117 121),(R Z5761 u109 109),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3427,Z7278,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z421 65),(R Z4568 u114 114),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5232 u120 120),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6006,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3645,Z7607,Z3645,Z3645⟩⟩,⟨⟨Z599,(R Z4736 u12 12),Z599,Z599⟩,⟨(R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96),Z5369,(R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96),(R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96)⟩,⟨(R Z2637 u52 52),Z6755,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3840⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4102 u115 115),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z915 u114 114),(R (R Z4886 u12 12) u120 120),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1962,(R (R Z5506 u120 120) u124 124),Z1962,Z1962⟩,⟨(R u126 Z3195 126),Z7003,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4308 u124 124),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1132 7),Z5022,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2185,(R (R Z5786 u120 120) u124 124),Z2185,Z2185⟩,⟨Z3488,Z7366,Z3488,Z3488⟩⟩,⟨⟨Z467,(R Z4599 u114 114),Z467,Z467⟩,⟨(R Z1389 u92 92),(R Z5277 u109 109),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u63 Z2411 63),Z6269,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3707,(R Z7677 u55 55),Z3707,Z3707⟩⟩,⟨⟨Z654,(R Z4777 u12 12),Z654,Z654⟩,⟨Z1720,(R Z5387 u120 120),Z1720,Z1720⟩,⟨Z2770,(R (R Z6792 u55 55) u80 80),Z2770,Z2770⟩,Z3879⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4223 u109 109),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z4928,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u7 Z1992 7),(R Z5570 u124 124),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3318,Z7139,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z327 71),Z4356,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1175 71),(R (R Z5049 u115 115) u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2224,(R Z5812 u124 124),Z2224,Z2224⟩,⟨Z3531,(R (R Z7422 u55 55) u80 80),Z3531,Z3531⟩⟩,⟨⟨Z487,(R Z4652 u114 114),Z487,Z487⟩,⟨(R Z1472 u61 61),(R Z5296 u124 124),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2472,Z6390,Z2472,Z2472⟩,⟨Z3758,Z7783,Z3758,Z3758⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R Z4796 u12 12) u120 120),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u100 Z1793 100),(R (R Z5406 u114 114) u124 124),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u57 Z2939 57),(R Z6873 u55 55),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z3990 u12 12)⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4254,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1058,(R Z4947 u115 115),Z1058,Z1058⟩,⟨Z2044,(R Z5733 u115 115),Z2044,Z2044⟩,⟨Z3359,(R Z7197 u80 80),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z343 7),(R Z4531 u114 114),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1271 121),Z5211,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2254,(R (R Z5841 u114 114) u124 124),Z2254,Z2254⟩,⟨Z3585,Z7508,Z3585,Z3585⟩⟩,⟨⟨Z538,(R (R Z4687 u114 114) u124 124),Z538,Z538⟩,⟨(R u63 Z1566 63),(R Z5324 u120 120),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u57 Z2515 57),Z6662,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3801⟩,⟨⟨(R u71 Z749 71),(R (R Z4820 u12 12) u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u116 (R u100 Z1861 100) 116),(R Z5462 u124 124),(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨(R u121 Z2958 121),Z6897,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4024 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4030 u12 12) u115 115),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z780 u12 12),(R (R Z4853 u12 12) u114 114),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1876,(R Z5468 u115 115),Z1876,Z1876⟩,⟨(R u121 Z2963 121),Z6904,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4271,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1072,Z4955,Z1072,Z1072⟩,⟨(R u100 Z2067 100),(R (R Z5745 u115 115) u124 124),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z3382,(R Z7226 u55 55),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z366 71),(R Z4545 u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1280 121),(R Z5217 u115 115),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u100 Z2273 100),(R Z5848 u124 124),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3595,Z7546,Z3595,Z3595⟩⟩,⟨⟨Z545,(R (R Z4701 u115 115) u124 124),Z545,Z545⟩,⟨(R u96 Z1580 96),(R Z5332 u109 109),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u121 Z2551 121),(R Z6700 u55 55),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3809⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4079,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z864,(R Z4872 u12 12),Z864,Z864⟩,⟨Z1928,(R Z5489 u115 115),Z1928,Z1928⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R Z6945 u55 55) u80 80),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z291,(R Z4293 u115 115),Z291,Z291⟩,⟨Z1103,Z5002,Z1103,Z1103⟩,⟨Z2138,Z5770,Z2138,Z2138⟩,⟨Z3446,(R Z7300 u80 80),Z3446,Z3446⟩⟩,⟨⟨(R u65 Z430 65),Z4576,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 Z1342 28),(R Z5263 u115 115),(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨(R u126 Z2388 126),Z6029,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3663,(R Z7629 u55 55),Z3663,Z3663⟩⟩,⟨⟨Z621,(R (R Z4745 u12 12) u114 114),Z621,Z621⟩,⟨(R u65 Z1689 65),Z5375,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2741 u54 54) u55 55) u61 61),(R Z6764 u80 80),(R (R (R Z2741 u54 54) u55 55) u61 61),(R (R (R Z2741 u54 54) u55 55) u61 61)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4192,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z948 84),(R (R (R Z4892 u12 12) u114 114) u124 124),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1971,Z5544,Z1971,Z1971⟩,⟨(R u126 Z3202 126),Z7031,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z315 7),Z4334,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1146 7),(R (R Z5031 u109 109) u115 115),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2191,(R Z5796 u114 114),Z2191,Z2191⟩,⟨Z3500,Z7379,Z3500,Z3500⟩⟩,⟨⟨Z476,(R Z4623 u109 109),Z476,Z476⟩,⟨(R (R u28 (R (R Z1415 u12 12) u20 20) 28) u32 32),(R Z5282 u120 120),(R (R u28 (R (R Z1415 u12 12) u20 20) 28) u32 32),(R (R u28 (R (R Z1415 u12 12) u20 20) 28) u32 32)⟩,⟨Z2434,(R Z6294 u80 80),Z2434,Z2434⟩,⟨Z3716,Z7707,Z3716,Z3716⟩⟩,⟨⟨(R Z674 u46 46),(R (R Z4782 u12 12) u124 124),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u100 Z1740 100),(R Z5393 u109 109),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R (R Z2821 u114 114) u120 120),Z6812,(R (R Z2821 u114 114) u120 120),(R (R Z2821 u114 114) u120 120)⟩,Z3884⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4230 u114 114),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1028,Z4933,Z1028,Z1028⟩,⟨(R u71 Z2013 71),(R (R Z5584 u120 120) u124 124),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3323,Z7167,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z332 71),Z4382,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u96 (R u84 Z1213 84) 96),Z5194,(R u96 (R u84 Z1213 84) 96),(R u96 (R u84 Z1213 84) 96)⟩,⟨Z2235,(R (R Z5821 u109 109) u124 124),Z2235,Z2235⟩,⟨Z3546,(R Z7457 u80 80),Z3546,Z3546⟩⟩,⟨⟨Z492,(R Z4663 u120 120),Z492,Z492⟩,⟨(R Z1495 u94 94),(R (R Z5305 u115 115) u124 124),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2485,(R Z6448 u55 55),Z2485,Z2485⟩,⟨Z3764,Z7834,Z3764,Z3764⟩⟩,⟨⟨(R u7 Z714 7),(R Z4804 u12 12),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u116 (R u100 Z1847 100) 116),(R (R Z5415 u120 120) u124 124),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u57 Z2947 57),Z6885,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4008 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4036 u12 12),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z784 u12 12) u32 32),(R Z4859 u12 12),(R (R Z784 u12 12) u32 32),(R (R Z784 u12 12) u32 32)⟩,⟨Z1894,(R Z5473 u109 109),Z1894,Z1894⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6911,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4278,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1076,(R Z4960 u114 114),Z1076,Z1076⟩,⟨(R Z2080 u120 120),(R Z5753 u109 109),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3388,Z7259,Z3388,Z3388⟩⟩,⟨⟨Z387,Z4556,Z387,Z387⟩,⟨(R u28 Z1291 28),Z5225,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2281,(R (R (R Z5860 u114 114) u120 120) u124 124),Z2281,Z2281⟩,⟨Z3611,(R Z7565 u55 55),Z3611,Z3611⟩⟩,⟨⟨Z587,(R Z4711 u120 120),Z587,Z587⟩,⟨(R u96 Z1585 96),(R Z5337 u120 120),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R (R Z2582 u52 52) u54 54),Z6713,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4092 u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z885 u20 20),(R (R (R Z4877 u12 12) u109 109) u114 114),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5494 u114 114) u115 115),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z3060 121),Z6967,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z295,Z4298,Z295,Z295⟩,⟨Z1121,(R Z5009 u120 120),Z1121,Z1121⟩,⟨(R Z2159 u46 46),(R Z5775 u114 114),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3456,Z7314,Z3456,Z3456⟩⟩,⟨⟨Z446,(R Z4583 u124 124),Z446,Z446⟩,⟨Z1358,(R Z5269 u109 109),Z1358,Z1358⟩,⟨(R u126 Z2394 126),Z6090,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3672,Z7654,Z3672,Z3672⟩⟩,⟨⟨Z631,(R Z4768 u12 12),Z631,Z631⟩,⟨(R u65 Z1698 65),(R Z5379 u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2757,Z6773,Z2757,Z2757⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4211,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R Z4899 u12 12) u124 124),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1975,(R Z5554 u115 115),Z1975,Z1975⟩,⟨(R u126 (R Z3210 u94 94) 126),Z7062,(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4344,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1163 71),Z5038,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2200,(R Z5800 u124 124),Z2200,Z2200⟩,⟨Z3517,(R Z7387 u55 55),Z3517,Z3517⟩⟩,⟨⟨Z480,(R Z4635 u109 109),Z480,Z480⟩,⟨Z1447,(R Z5288 u109 109),Z1447,Z1447⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z6330 u80 80),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3733,Z7720,Z3733,Z3733⟩⟩,⟨⟨(R Z678 u46 46),(R Z4789 u12 12),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u100 Z1753 100),(R Z5398 u115 115),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R (R Z2875 u120 120) u127 127),Z6850,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩,(R Z3976 u12 12)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z4236 u115 115),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1044,Z4938,Z1044,Z1044⟩,⟨(R u71 Z2021 71),(R Z5715 u124 124),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3335,Z7182,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z336 7),(R Z4400 u114 114),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1235,(R Z5200 u109 109),Z1235,Z1235⟩,⟨Z2239,(R (R Z5828 u109 109) u115 115),Z2239,Z2239⟩,⟨Z3564,(R Z7474 u80 80),Z3564,Z3564⟩⟩,⟨⟨Z519,(R (R Z4675 u114 114) u115 115),Z519,Z519⟩,⟨(R u62 Z1507 62),Z5313,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R Z2503 u80 80),(R Z6532 u55 55),(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3780,(R Z7841 u55 55),Z3780,Z3780⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4808 u12 12) u115 115),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1851 100),Z5427,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u121 Z2951 121),Z6889,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4014 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4043 u12 12) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z823 1),(R (R Z4863 u12 12) u115 115),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1903,Z5477,Z1903,Z1903⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6916 u55 55),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z267,(R Z4284 u109 109),Z267,Z267⟩,⟨Z1081,(R Z4964 u124 124),Z1081,Z1081⟩,⟨(R u57 Z2095 57),Z5757,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3422,Z7266,Z3422,Z3422⟩⟩,⟨⟨(R u1 Z405 1),Z4564,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1305,(R Z5229 u114 114),Z1305,Z1305⟩,⟨Z2310,(R Z5950 u55 55),Z2310,Z2310⟩,⟨Z3633,Z7601,Z3633,Z3633⟩⟩,⟨⟨(R Z596 u92 92),(R (R Z4724 u120 120) u124 124),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),Z5366,(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩,⟨Z2633,(R Z6749 u80 80),Z2633,Z2633⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4096,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z901 84),(R (R Z4883 u12 12) u114 114),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1954,(R Z5499 u115 115),Z1954,Z1954⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6986,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4305 u124 124),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1127 u94 94),(R Z5016 u115 115),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2171,(R (R Z5781 u115 115) u124 124),Z2171,Z2171⟩,⟨Z3471,Z7340,Z3471,Z3471⟩⟩,⟨⟨Z459,Z4596,Z459,Z459⟩,⟨Z1386,Z5273,Z1386,Z1386⟩,⟨(R u63 Z2404 63),Z6212,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3689,Z7673,Z3689,Z3689⟩⟩,⟨⟨(R Z651 u109 109),(R Z4774 u12 12),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u65 Z1704 65),(R Z5384 u114 114),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2766,(R Z6780 u80 80),Z2766,Z2766⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4220,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1008 84),Z4923,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1984 7),(R (R Z5564 u109 109) u124 124),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),Z7101,(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4350 u115 115),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1171 71),(R (R Z5045 u114 114) u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2212,(R (R Z5805 u114 114) u124 124),Z2212,Z2212⟩,⟨Z3524,(R Z7416 u80 80),Z3524,Z3524⟩⟩,⟨⟨Z484,(R (R Z4644 u109 109) u124 124),Z484,Z484⟩,⟨(R Z1469 u61 61),(R Z5293 u115 115),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2459,(R (R Z6348 u55 55) u80 80),Z2459,Z2459⟩,⟨Z3739,(R Z7731 u55 55),Z3739,Z3739⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R Z4793 u12 12) u114 114),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R Z1787 u36 36),(R (R Z5403 u114 114) u115 115),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R (R Z2902 u54 54) u55 55) u64 64),Z6865,(R (R (R Z2902 u54 54) u55 55) u64 64),(R (R (R Z2902 u54 54) u55 55) u64 64)⟩,(R Z3986 u12 12)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4244 u120 120),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1053,(R Z4944 u109 109),Z1053,Z1053⟩,⟨Z2030,(R Z5723 u124 124),Z2030,Z2030⟩,⟨Z3353,(R Z7193 u80 80),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z340 7),(R Z4414 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1265 121),Z5204,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2243,(R (R Z5838 u114 114) u115 115),Z2243,Z2243⟩,⟨Z3581,(R (R Z7482 u55 55) u80 80),Z3581,Z3581⟩⟩,⟨⟨Z526,(R (R Z4684 u114 114) u120 120),Z526,Z526⟩,⟨(R u62 Z1519 62),(R Z5319 u109 109),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2507,Z6642,Z2507,Z2507⟩,Z3786⟩,⟨⟨(R u71 Z745 71),(R Z4816 u12 12),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u116 (R u100 Z1858 100) 116),(R Z5458 u114 114),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R u121 Z2955 121),Z6894,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4021 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4060,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z849 65),(R (R Z4868 u12 12) u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1922 u109 109),(R Z5484 u109 109),(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨(R u57 Z3021 57),Z6928,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z287,Z4288,Z287,Z287⟩,⟨Z1088,(R Z4974 u115 115),Z1088,Z1088⟩,⟨(R u121 Z2119 121),(R (R Z5762 u109 109) u114 114),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3428,(R Z7282 u55 55),Z3428,Z3428⟩⟩,⟨⟨(R u65 Z422 65),(R Z4569 u115 115),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5233 u124 124),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6014,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3647,Z7615,Z3647,Z3647⟩⟩,⟨⟨Z605,(R Z4737 u12 12),Z605,Z605⟩,⟨Z1659,(R Z5370 u120 120),Z1659,Z1659⟩,⟨(R (R Z2638 u52 52) u55 55),Z6757,(R (R Z2638 u52 52) u55 55),(R (R Z2638 u52 52) u55 55)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4103 u115 115),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z917,(R (R Z4887 u12 12) u124 124),Z917,Z917⟩,⟨Z1963,Z5533,Z1963,Z1963⟩,⟨(R u126 Z3197 126),Z7005,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z306 7),Z4316,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1135 7),(R Z5023 u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2186,(R (R Z5790 u109 109) u114 114),Z2186,Z2186⟩,⟨Z3489,Z7367,Z3489,Z3489⟩⟩,⟨⟨Z469,(R Z4600 u114 114),Z469,Z469⟩,⟨(R Z1390 u92 92),Z5278,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u63 Z2413 63),Z6270,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3708,Z7682,Z3708,Z3708⟩⟩,⟨⟨Z655,(R (R Z4778 u12 12) u114 114),Z655,Z655⟩,⟨Z1729,(R Z5388 u124 124),Z1729,Z1729⟩,⟨Z2771,Z6793,Z2771,Z2771⟩,Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4224 u109 109),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z4929 u109 109),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u7 Z1995 7),(R (R Z5575 u114 114) u124 124),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3319,Z7146,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z328 71),(R Z4358 u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1182,(R Z5051 u120 120),Z1182,Z1182⟩,⟨Z2225,(R (R Z5814 u120 120) u124 124),Z2225,Z2225⟩,⟨Z3533,(R Z7428 u80 80),Z3533,Z3533⟩⟩,⟨⟨Z488,(R Z4654 u115 115),Z488,Z488⟩,⟨Z1484,(R (R Z5298 u114 114) u115 115),Z1484,Z1484⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6398 u55 55),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3759,Z7784,Z3759,Z3759⟩⟩,⟨⟨Z705,(R (R Z4797 u12 12) u124 124),Z705,Z705⟩,⟨(R u100 Z1796 100),(R (R Z5409 u115 115) u120 120),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u57 Z2940 57),(R Z6877 u55 55),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z3992 u12 12)⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z4256,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨Z1064,Z4948,Z1064,Z1064⟩,⟨(R Z2052 u36 36),(R Z5735 u120 120),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z3372,(R (R Z7201 u55 55) u80 80),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z344 7),(R Z4532 u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1274 121),Z5212,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2267 u12 12) u36 36),(R Z5843 u115 115),(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨Z3589,Z7516,Z3589,Z3589⟩⟩,⟨⟨Z540,(R (R Z4688 u114 114) u124 124),Z540,Z540⟩,⟨(R u63 Z1568 63),(R Z5325 u124 124),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u57 Z2516 57),(R Z6672 u55 55),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3803⟩,⟨⟨(R u71 Z751 71),(R (R Z4821 u12 12) u115 115),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u116 (R u100 Z1863 100) 116),Z5464,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R u121 Z2959 121),Z6898,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4025 u12 12) u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32217 ok32217)
