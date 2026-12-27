import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s18237 : Store4 := (node (node (node (node (node (lf 286725) (lf 16040452263) (lf 6510321741) (lf 3285391)) (node (lf 5435957261) (lf 141300197744817) (lf 131407277777063) (lf 8412634117704157593628)) (node (lf 18143888236565) (lf 972891882010476680) (lf 893021) (lf 136354475212896)) (node (lf 126455515504802) (lf 14027448525) (lf 3326241) (lf 909828290939273254))) (node (node (lf 2483134469) (lf 102266595197074) (lf 1843297) (lf 3416479)) (node (lf 1812111379) (lf 13624729795) (lf 136355080093924) (lf 8412670155297269645356)) (node (lf 2080595991) (lf 119860459299010) (lf 140753998954686) (lf 666609712812425228)) (node (lf 3959791659) (lf 14698569875) (lf 3350935) (lf 3959791659))) (node (node (lf 1122313) (lf 105015911276715) (lf 6913040483) (lf 1409068)) (node (lf 5704491029) (lf 15369609413) (lf 1648378493358686254) (lf 123158187999296)) (node (lf 1335331) (lf 114912724033677) (lf 3383707) (lf 1044936278015803404)) (node (lf 97318390292621) (lf 6376071239) (lf 3244363) (lf 97318390292621))) (node (node (lf 918828891648401540) (lf 35738356244527) (lf 13134568226422340206628) (lf 125358956118106)) (node (lf 1269787) (lf 14564335815) (lf 2040053) (lf 8265123246295321624660)) (node (lf 6778363941) (lf 14027448523) (lf 3293455) (lf 828752501724708890)) (node (lf 4228259887) (lf 52232909840411) (lf 3490139) (lf 4228259887)))) (node (node (node (lf 1204357) (lf 4362477615) (lf 6241755165) (lf 3391859)) (node (lf 3288604689) (lf 9445602264933595545776) (lf 131407143297191) (lf 8265123215508996046876)) (node (lf 86322065875085) (lf 1044953874766004360) (lf 2105533) (lf 1103463281961631756)) (node (lf 3288653861) (lf 14027432081) (lf 3457325) (lf 1044936279760633894))) (node (node (lf 4630814725) (lf 20669825044) (lf 53332555735073) (lf 3383707)) (node (lf 10134659219) (lf 15235375299) (lf 1630362445313294378) (lf 8412724198492798189612)) (node (lf 6375596055) (lf 44535388921869) (lf 2105537) (lf 6493920523659648335884)) (node (lf 102816082649251) (lf 51133264076869) (lf 3522881) (lf 102816082649251))) (node (node (lf 9887652997286160605188) (lf 855787295844221098) (lf 6913024035) (lf 1523770)) (node (lf 85771907383428) (lf 125907840311429) (lf 24831082578) (lf 116561923440716)) (node (lf 11476967587) (lf 1062963875027648652) (lf 3260681) (lf 7969732111551181389844)) (node (lf 130304007577765) (lf 6375923735) (lf 3244369) (lf 130304007577765))) (node (node (lf 1216014783430770704) (lf 12953575599) (lf 9003074085041039229124) (lf 126459138850916)) (node (lf 10404369013426501148690) (lf 14564253833) (lf 16712130791) (lf 8412724220483030745172)) (node (lf 125905692565667) (lf 13893198023) (lf 3227925) (lf 127555697704992)) (node (lf 7449468971) (lf 122610245066955) (lf 3408225) (lf 7449468971)))) (node (node (node (lf 1597587) (lf 106114751766673) (lf 123710025195727) (lf 3408249)) (node (lf 11879456909) (lf 1153027620096901296) (lf 9076870067985174806694) (lf 123155772080156)) (node (lf 103364630364300) (lf 12175256455500821782594) (lf 17249001663) (lf 5460866824533992112136)) (node (lf 7046832167) (lf 1728595) (lf 3424565) (lf 1044943977549987910))) (node (node (lf 13221568645) (lf 16644571321) (lf 141302345490649) (lf 125354795368476)) (node (lf 10403111059) (lf 11953940561512599404548) (lf 892973) (lf 136350985551916)) (node (lf 14966579355) (lf 44535388872717) (lf 3162371) (lf 7305577262904345001996)) (node (lf 102266259726498) (lf 12544200349672429617172) (lf 3227973) (lf 102266259726498))) (node (node (lf 95118293082253) (lf 12953559227) (lf 15369789603) (lf 125358016593996)) (node (lf 954848892909928580) (lf 1468229558850871362) (lf 2007219) (lf 119860458373196)) (node (lf 12013854883) (lf 6376005711) (lf 3244301) (lf 882806691967041556)) (node (lf 8707709976289488486564) (lf 8120967257) (lf 3391829) (lf 8707709976289488486564))) (node (node (lf 1433759) (lf 864796144299262110) (lf 9003074085041038983332) (lf 7527046286976412385308)) (node (lf 120407060603027) (lf 14027366537) (lf 25233924200) (lf 136353669906516)) (node (lf 125355399856260) (lf 16040714439) (lf 3195163) (lf 891813892295540772)) (node (lf 11879702699) (lf 122060489244826) (lf 3424613) (lf 11879702699)))) (node (node (node (lf 1409359877) (lf 105564995960976) (lf 15101321375) (lf 3187075)) (node (lf 14027202705) (lf 5570601027) (lf 8121032805) (lf 8265060173910305767468)) (node (lf 2214846491) (lf 120410416439491) (lf 16577716415) (lf 828759097586614280)) (node (lf 7046733833) (lf 14698586323) (lf 3359031) (lf 1071984267011932264))) (node (node (lf 11074183301) (lf 172627486793770) (lf 140752589668568) (lf 116559775957036)) (node (lf 14161240211) (lf 117111747289283) (lf 15906480301) (lf 9150593969139103825978)) (node (lf 10625612834976808796176) (lf 114912724082885) (lf 3260675) (lf 8191020978444014092300)) (node (lf 26941055082509) (lf 1098997070630109332) (lf 3227975) (lf 26941055082509))) (node (node (lf 112711552835717) (lf 12953559197) (lf 57731139264581) (lf 125358553464916)) (node (lf 10604437650) (lf 14027382981) (lf 1859795) (lf 9150593979034708475980)) (node (lf 1351717) (lf 7449731147) (lf 3162383) (lf 7969732112650693017622)) (node (lf 8707709976289488437388) (lf 16711885013) (lf 3227993) (lf 8707709976289488437388))) (node (node (lf 1187857) (lf 106115691421881) (lf 57731273252903) (lf 94568469331996)) (node (lf 981871590655615122) (lf 15638143185) (lf 9445854497302812360920) (lf 125358956118106)) (node (lf 319523) (lf 12396644407632502292496) (lf 3178785) (lf 828759099599880230)) (node (lf 11745452199) (lf 6241869909) (lf 3359083) (lf 11745452199))))) (node (node (node (node (lf 548869) (lf 16040583343) (lf 6510321693) (lf 3309935)) (node (lf 2214731785) (lf 106115557171377) (lf 128108608413863) (lf 112160655638556)) (node (lf 18143888236557) (lf 1044949476048404616) (lf 25502253148) (lf 126459138850916)) (node (lf 15436406946) (lf 123709085573325) (lf 3162411) (lf 936849888703545382))) (node (node (lf 4630618117) (lf 2523172) (lf 53332690018385) (lf 3441021)) (node (lf 5570207763) (lf 14161600707) (lf 7449698347) (lf 116559775957036)) (node (lf 4228112411) (lf 119860593516738) (lf 140753462083774) (lf 6051198665889813790732)) (node (lf 10994520702001000833058) (lf 981901281160872082) (lf 3375425) (lf 10994520702001000833058))) (node (node (lf 145136608681988) (lf 105015911276699) (lf 827491) (lf 136350985551916)) (node (lf 10182981046450943836164) (lf 15369674949) (lf 16040911055) (lf 9150593972437638709312)) (node (lf 2885984291) (lf 130306155323533) (lf 3178761) (lf 6051207677487115059220)) (node (lf 130304007577771) (lf 6376071191) (lf 3490125) (lf 130304007577771))) (node (node (lf 385041) (lf 106115691405487) (lf 13134568224772871192612) (lf 1785946)) (node (lf 10404224882845128286226) (lf 15638077639) (lf 2007269) (lf 8412697198885266473044)) (node (lf 827429) (lf 14027448519) (lf 3326223) (lf 828753601236353050)) (node (lf 7449485359) (lf 12765570287955625001034) (lf 3162463) (lf 7449485359)))) (node (node (node (lf 1335429) (lf 4362477613) (lf 1826911) (lf 3424627)) (node (lf 5436088337) (lf 1153027620231151800) (lf 9076870068535266394310) (lf 8412697168098940895260)) (node (lf 103914386186381) (lf 1663051) (lf 1941693) (lf 134702523793446)) (node (lf 2617548809) (lf 123709085556881) (lf 3309873) (lf 1071957877524906022))) (node (node (lf 9463472261) (lf 4228177943) (lf 53332287299617) (lf 94568469331996)) (node (lf 10403094675) (lf 1613893) (lf 1941613) (lf 123156845821996)) (node (lf 6375858207) (lf 42336231399437) (lf 17249018081) (lf 828743704692031500)) (node (lf 837765199746654370) (lf 48933972254741) (lf 3547567) (lf 837765199746654370))) (node (node (lf 9887797112474236461060) (lf 855787295844221082) (lf 811075) (lf 1572928)) (node (lf 954848892909928580) (lf 125908377182341) (lf 2023669) (lf 9150539935839179931724)) (node (lf 12013838499) (lf 1695823) (lf 3326217) (lf 8191093040436098662420)) (node (lf 130304007577741) (lf 1777753) (lf 3260753) (lf 130304007577741))) (node (node (lf 1302673) (lf 12953575583) (lf 9003074085041039229092) (lf 1867876)) (node (lf 102815008792731) (lf 15637995657) (lf 2023655) (lf 123159530176596)) (node (lf 125905692565637) (lf 14966972619) (lf 3277077) (lf 828753601907441700)) (node (lf 4228243495) (lf 122610245066907) (lf 3514795) (lf 4228243495)))) (node (node (node (lf 1597603) (lf 864788446912544912) (lf 15101321435) (lf 3424633)) (node (lf 14026940557) (lf 1597507) (lf 1908841) (lf 125354795368476)) (node (lf 846763051944411276) (lf 113813212455107) (lf 17248936159) (lf 828743704423596040)) (node (lf 7046750217) (lf 696403) (lf 3473717) (lf 1071965575314260038))) (node (node (lf 10000375941) (lf 2031801) (lf 141302345490641) (lf 126454307012636)) (node (lf 12013723795) (lf 11953940565910645915652) (lf 7315693613) (lf 116560715481146)) (node (lf 12819095703) (lf 59928820162573) (lf 3187075) (lf 7453151215494289850380)) (node (lf 1417261) (lf 119311307530389) (lf 3342661) (lf 1417261))) (node (node (lf 112710479126669) (lf 12685107373) (lf 15504007363) (lf 1671244)) (node (lf 116558702747780) (lf 13893165251) (lf 2023651) (lf 9150566957436944203852)) (node (lf 12013887651) (lf 7449747535) (lf 3260685) (lf 7674755343157132083220)) (node (lf 8707655931444491223180) (lf 66526963769429) (lf 3490133) (lf 8707655931444491223180))) (node (node (lf 1695903) (lf 1581121) (lf 1892455) (lf 7822194192156302082076)) (node (lf 120409073885339) (lf 15638143173) (lf 25233924184) (lf 8412724223781565628506)) (node (lf 1026915284114751620) (lf 16040845519) (lf 3244315) (lf 1044936279626416164)) (node (lf 11879702695) (lf 122060489179290) (lf 3457381) (lf 11879702695)))) (node (node (node (lf 2483101701) (lf 105564995944592) (lf 14967070927) (lf 3219847)) (node (lf 936845489248239752) (lf 5033746499) (lf 15638257893) (lf 8412634126500250615852)) (node (lf 2214846487) (lf 981897982156300482) (lf 16040845503) (lf 1044936277747367944)) (node (lf 7046832137) (lf 14295916739) (lf 3359035) (lf 7046832137))) (node (node (lf 13221666949) (lf 172627486793754) (lf 140752589668560) (lf 119858310889516)) (node (lf 7748434236364146507923) (lf 125907840311491) (lf 130307430383788) (lf 8043699256020504772672)) (node (lf 10625756950164884652048) (lf 114912724082829) (lf 3318163) (lf 8559955859918876213260)) (node (lf 11068532859376786292772) (lf 9002984002601856041108) (lf 3342663) (lf 11068532859376786292772))) (node (node (lf 112711552966797) (lf 12684992669) (lf 59930430971973) (lf 126458065109076)) (node (lf 10604437650) (lf 14564253893) (lf 1859763) (lf 125358016593996)) (node (lf 3020202019) (lf 6375989319) (lf 3211535) (lf 828753600967917590)) (node (lf 1433647) (lf 16711950553) (lf 3359067) (lf 1433647))) (node (node (lf 1140957193) (lf 106115691421873) (lf 61029808136231) (lf 7822338307344378200092)) (node (lf 981886983952629915) (lf 14564335753) (lf 9445854497302812360888) (lf 136354072559706)) (node (lf 843815) (lf 1513254010252525584) (lf 3211553) (lf 855785095410728998)) (node (lf 12819226795) (lf 6241869901) (lf 3391851) (lf 12819226795))))) (node (node (node (node (lf 548883) (lf 1450033) (lf 6241820749) (lf 3482023)) (node (lf 3288473609) (lf 141300197695665) (lf 131407143526599) (lf 8043735265026314502172)) (node (lf 15944730714125) (lf 1044953874094915720) (lf 2105589) (lf 136354743648356)) (node (lf 15436464295) (lf 15101206735) (lf 3195179) (lf 972878685722574886))) (node (node (lf 2483200005) (lf 2523156) (lf 53332690018337) (lf 3506557)) (node (lf 1812127763) (lf 15235342531) (lf 1630363545496207434) (lf 119858310889516)) (node (lf 6375596059) (lf 1679437) (lf 2105593) (lf 6124985642184786214924)) (node (lf 102816082665643) (lf 1744981) (lf 3408193) (lf 102816082665643))) (node (node (lf 9664798852) (lf 105015911211163) (lf 6778806307) (lf 112162668904506)) (node (lf 117108525670547) (lf 125908377247941) (lf 16040911023) (lf 8043735291414593568844)) (node (lf 2886000675) (lf 1062963875027697860) (lf 3211529) (lf 828752501322055700)) (node (lf 95119232770189) (lf 5973270551) (lf 3178833) (lf 95119232770189))) (node (node (lf 385055) (lf 106115691405471) (lf 128108474179749) (lf 136354072559706)) (node (lf 10404368998033204142098) (lf 14027382921) (lf 2007253) (lf 119860995244116)) (node (lf 3020201989) (lf 14966989007) (lf 3178773) (lf 101166210138144)) (node (lf 3154468903) (lf 12765570287955625000986) (lf 3318163) (lf 3154468903)))) (node (node (node (lf 1597573) (lf 11215908654132681342992) (lf 6510338139) (lf 3252619)) (node (lf 5436219409) (lf 1153027620231151792) (lf 8781695141208057757862) (lf 119857237147676)) (node (lf 103914386137229) (lf 5302231115) (lf 140753864851644) (lf 134704671424600)) (node (lf 7046750245) (lf 15101206673) (lf 3375413) (lf 1044936280431722544))) (node (node (lf 10000343173) (lf 20804255782) (lf 12986944728738600517712) (lf 116558702215196)) (node (lf 12013707411) (lf 55531042086981) (lf 893029) (lf 9150593961442522431532)) (node (lf 10671579287) (lf 51132727140421) (lf 17249018049) (lf 7010429357724455305228)) (node (lf 95669055742114) (lf 12544200349672429731908) (lf 3178821) (lf 95669055742114))) (node (node (lf 9887797121270329483268) (lf 855787295844155546) (lf 15504023779) (lf 119860458373196)) (node (lf 116558702747794) (lf 8412670172895966150788) (lf 2007267) (lf 8265123241897275113548)) (node (lf 15235063971) (lf 5436465227) (lf 3178765) (lf 828753600833699860)) (node (lf 130303739076749) (lf 6510288981) (lf 3342673) (lf 130303739076749))) (node (node (lf 1433745) (lf 12819325103) (lf 9003056068993060733092) (lf 1884262)) (node (lf 120407194837147) (lf 14564335813) (lf 2039929) (lf 9150593983432754987092)) (node (lf 94569074278532) (lf 16040714443) (lf 3326229) (lf 7969741127546529169444)) (node (lf 7449468967) (lf 122610245001371) (lf 3375461) (lf 7449468967)))) (node (node (node (lf 106663500726404) (lf 105564995961004) (lf 123710025195679) (lf 3449251)) (node (lf 11879456905) (lf 4765294659) (lf 66527500755045) (lf 7822338316140471222316)) (node (lf 103364630315148) (lf 120410416455883) (lf 17248805055) (lf 828752500516749320)) (node (lf 3288637449) (lf 6107603027) (lf 3506485) (lf 1044949475108126800))) (node (node (lf 11074117765) (lf 1531963) (lf 1153045214564909264) (lf 1277980)) (node (lf 14161207443) (lf 11953940565911115702276) (lf 15906676941) (lf 9150539925943575281722)) (node (lf 14966579351) (lf 100344827939109294114947140) (lf 3195139) (lf 7674512144379207122956)) (node (lf 26941055131661) (lf 119311307415701) (lf 3162439) (lf 26941055131661))) (node (node (lf 112711552868493) (lf 12685107357) (lf 15504007331) (lf 136353133035596)) (node (lf 2080563219) (lf 15503843527) (lf 2023635) (lf 8412724216084984234060)) (node (lf 15235113123) (lf 5302214727) (lf 3293453) (lf 8560262109091584475156)) (node (lf 8707709976289488486540) (lf 1549304248956297300) (lf 3539285) (lf 8707709976289488486540))) (node (node (lf 1695919) (lf 35738356162593) (lf 61029942616135) (lf 8043555121041219354652)) (node (lf 102815008776339) (lf 14564237449) (lf 206716307046488) (lf 123159932829786)) (node (lf 125355869642884) (lf 8781650092566125297862) (lf 3277083) (lf 7969849213937586257956)) (node (lf 12819243183) (lf 120410617757850) (lf 3506533) (lf 12819243183)))) (node (node (node (lf 4630585349) (lf 12550824099) (lf 14967070879) (lf 3375485)) (node (lf 1204243) (lf 13356277955) (lf 16712016103) (lf 112161729380396)) (node (lf 4228128799) (lf 113263389532354) (lf 140753999085790) (lf 5534689831825006821388)) (node (lf 1400875) (lf 14295916691) (lf 3391803) (lf 1400875))) (node (node (lf 13221798021) (lf 172627285327898) (lf 140752589619408) (lf 123156845821996)) (node (lf 1220629) (lf 125908377182403) (lf 1957999) (lf 116561118134336)) (node (lf 87046201075363972919820304) (lf 112713566560397) (lf 3350935) (lf 8781316788803793485836)) (node (lf 11068532857727317475340) (lf 1098995421161226388) (lf 3162443) (lf 11068532857727317475340))) (node (node (lf 774704907479523460) (lf 1564735) (lf 57731139018789) (lf 1736788)) (node (lf 1237138) (lf 15637995717) (lf 1728691) (lf 126457528238156)) (node (lf 6778298403) (lf 7449731143) (lf 3244303) (lf 972878684648833046)) (node (lf 3288719403) (lf 136354476007636) (lf 3391835) (lf 3288719403))) (node (node (lf 2214731789) (lf 106115691389105) (lf 128108608643271) (lf 8043699236229295472668)) (node (lf 981886983952621714) (lf 15638077577) (lf 9445854497302812229816) (lf 125359358771296)) (node (lf 127005338427555) (lf 1513262256791076880) (lf 3244321) (lf 882806693175001126)) (node (lf 16040452267) (lf 6241869853) (lf 3441003) (lf 16040452267))))) (node (node (node (node (lf 1161964990027153412) (lf 35737416622125) (lf 6241820701) (lf 3359091)) (node (lf 5435957257) (lf 869299194305118384) (lf 135805726941383) (lf 116558702215196)) (node (lf 18143888187405) (lf 1044953874766020744) (lf 2105581) (lf 136354877866086)) (node (lf 126455515504802) (lf 15101206733) (lf 3309867) (lf 999900283486847014))) (node (node (lf 4630683653) (lf 20669825044) (lf 53332689952801) (lf 3539325)) (node (lf 5570256915) (lf 14161633475) (lf 1630363545496207402) (lf 9150566939844758159404)) (node (lf 4228112407) (lf 44535388921925) (lf 2105569) (lf 6272559594774731063308)) (node (lf 102815948431523) (lf 48933972369429) (lf 3440961) (lf 102815948431523))) (node (node (lf 1155085) (lf 102816351084699) (lf 843875) (lf 119859250413626)) (node (lf 117108525670533) (lf 117111747289221) (lf 131407076245678) (lf 8265096220299510841420)) (node (lf 11208532131) (lf 1062962225558880396) (lf 3227913) (lf 7305649324896429572116)) (node (lf 97318390243469) (lf 5570617367) (lf 3211601) (lf 97318390243469))) (node (node (lf 647215) (lf 12953575611) (lf 130307497435301) (lf 1835104)) (node (lf 10404369013426501156891) (lf 15638143175) (lf 2040055) (lf 9150566961834990714964)) (node (lf 6778363941) (lf 16040730831) (lf 3195157) (lf 936839987327189024)) (node (lf 4228243499) (lf 12765561280206010400794) (lf 3342687) (lf 4228243499)))) (node (node (node (lf 1335443) (lf 106114751783085) (lf 12913153249393756454942) (lf 3375481)) (node (lf 9731940489) (lf 1153027620231119024) (lf 9076870068535266164902) (lf 8412724189696705167388)) (node (lf 103364630364308) (lf 6107537483) (lf 17249001695) (lf 134705745166440)) (node (lf 3288653833) (lf 1008921229322190992) (lf 3391797) (lf 972881985465417790))) (node (node (lf 11074084997) (lf 1573049) (lf 123710025179345) (lf 123155772080156)) (node (lf 14161191059) (lf 11953868503918561476612) (lf 893005) (lf 125355869110316)) (node (lf 12819095707) (lf 59928820162629) (lf 17248821441) (lf 7231790286609372577804)) (node (lf 102266259734699) (lf 12544200349672429731860) (lf 3195205) (lf 102266259734699))) (node (node (lf 9887797121271134814221) (lf 846779546229620890) (lf 15369789635) (lf 123158993305676)) (node (lf 116558232961156) (lf 1630279) (lf 2007251) (lf 8412697194487219961932)) (node (lf 11476983971) (lf 5436465223) (lf 3195149) (lf 7969786154746709934100)) (node (lf 6936768500368374268044) (lf 8120901717) (lf 3375445) (lf 6936768500368374268044))) (node (node (lf 1695889) (lf 12819325087) (lf 9003074083391570215076) (lf 2031736)) (node (lf 102814874558611) (lf 15638077637) (lf 206716307046488) (lf 125358553464916)) (node (lf 125355869642914) (lf 14966972615) (lf 3162395) (lf 828759099465662500)) (node (lf 7449600047) (lf 122060489244874) (lf 3391845) (lf 7449600047)))) (node (node (node (lf 872488965) (lf 97318457409680) (lf 15101321423) (lf 3539321)) (node (lf 14026940553) (lf 5033730115) (lf 7047274597) (lf 8043699245025388494892)) (node (lf 1302559) (lf 120410282221763) (lf 16577847519) (lf 828753600028393480)) (node (lf 7046832165) (lf 745555) (lf 3522869) (lf 1044957171689521246))) (node (node (lf 13221601413) (lf 34638576050203) (lf 123709958062288) (lf 136349911810076)) (node (lf 12013756563) (lf 14295802051) (lf 15906676909) (lf 123157785346106)) (node (lf 14966841503) (lf 100344827939107644646129676) (lf 3227907) (lf 7969660049559096819724)) (node (lf 24741897609229) (lf 1098997070630109380) (lf 3211591) (lf 24741897609229))) (node (node (lf 112710479093893) (lf 12953559213) (lf 1876069) (lf 119860995244116)) (node (lf 188435) (lf 126457663250626) (lf 2023603) (lf 123158993305676)) (node (lf 8338730055520019054755) (lf 6375989323) (lf 3326221) (lf 828752501456273430)) (node (lf 8707709974640019669132) (lf 15101272277) (lf 3211609) (lf 8707709974640019669132))) (node (node (lf 113261375897744) (lf 175926223028272) (lf 61029942616103) (lf 8486276978811053899804)) (node (lf 837756402579759250) (lf 15637979273) (lf 136905775325369) (lf 9150593986731289870426)) (node (lf 1368103) (lf 1712209) (lf 3326235) (lf 828755801064947750)) (node (lf 16040468655) (lf 6510321755) (lf 3539301) (lf 16040468655)))) (node (node (node (lf 1409392645) (lf 12550824083) (lf 1008928926708908190) (lf 3391869)) (node (lf 1543675923) (lf 13624713411) (lf 16712016101) (lf 9150503889449974857772)) (node (lf 6375612447) (lf 119860593524939) (lf 140753999085758) (lf 5682263784414951669772)) (node (lf 3020251171) (lf 14698569923) (lf 3440955) (lf 3020251171))) (node (node (lf 7231862348606289805445) (lf 105016045559979) (lf 1859683) (lf 125355869110316)) (node (lf 1946329107) (lf 14295867589) (lf 7449927727) (lf 9150539929242110165056)) (node (lf 10625756967207516225552) (lf 130305886871693) (lf 3449251) (lf 828753600296828940)) (node (lf 97318390292645) (lf 1098997070629994644) (lf 3195211) (lf 97318390292645))) (node (node (lf 918820095555379332) (lf 4362592315) (lf 13134568226422340206660) (lf 123159932829786)) (node (lf 1294487) (lf 13356277897) (lf 1108019663920054450) (lf 9150621000632472748108)) (node (lf 368677) (lf 7449862223) (lf 3260687) (lf 1044936278686892054)) (node (lf 3288719399) (lf 1794139) (lf 3440987) (lf 3288719399))) (node (node (lf 3288473613) (lf 141300197744825) (lf 131407277777095) (lf 8265060165114212745244)) (node (lf 1286173) (lf 15638143113) (lf 9187586568371679461560) (lf 126458870415456)) (node (lf 11678310562) (lf 1513262256791060496) (lf 3277089) (lf 891813892429758502)) (node (lf 12819226791) (lf 6510321749) (lf 3457387) (lf 12819226791))))))
set_option maxRecDepth 524288 in
private def p18237 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x22de1ac85bc916b00240b648b3806e017a458c1070091216600e82d110b2010a457c02b00bd22b60fb8367098d22ae25c83468f4b0fac3d248a983ea085a43fc04910fe04ea453c0f701f602e41f748a58132085a451c3df083d228600880ad015e0b5c242c485090e137a151c2a50546137a402c1e71009227e0fa827d1131074e0e581d2913b203c0e3810f04b2086a44dc6290ae5226604c8218912f040c09c489586a216f2300c601001e0322141c2830a19224e00b83311123010c416c82d0095223e2e6837c911b005c021488b81b222260048044842707dc109488783ee085a442c01b008509961328076910707d409b885c8f8704dc3e1488188560de2434c13310d121fe2a7857a90fb0dbc16b47c384061f0a43dc84906f121e6409813a90ef088c3f4823890eb0cc40254873885604ea438c47f05ad09fe13f850c900716f4401486f8756030a436c56b000d215e2158666908f13242c6483f88f220be14a82d083a70d0c03041cf83a6142c0e744cd858212d42668468901b005c41747c582721efe2be86298a8e010a313c09306820182312c1250b79188e1a9837a8c4314943df461b80fa203230cc08d06f518561aa88568c1b021c1bc460b86a220fa303c4e10f8913fe27084fe8c0b0d3c1684601807205b22ffc6150c1517c630a85f08bd7188430345378c1a14da2ecc60d0bb115a630685688b7b186442345318c3214c22d5c6190b7916a62d585a88b2f16ac2cb45e18bd617822e9c5eb0ba5170e2f585c28bf318142ff45f38c0a17ca264c6290991179e31485f88b4316842f345cd8b4217322d9c5a10b6515fe300857e8a6b186c29a45af8c3616ba281c6270a05187e31285028c0f187c28145398c46140a264c6070991001e29c80068a6f14dc00345358a6a001a298c531000d219608c88648fd713a43f547d789c21f5a235c4e308d513e627084f8877313941dc446989c611a2238c4e308e111b6271846c88df138c23743bf89ca0efa1ddc4e507750ede27283b6877b13941de44fb89c213ea27ec4e109f921ae293850c90d3080c40a4867896a1432432c0a10202038a431c5930b1318142c4428f80660322106c1e104190a1e1478509050d15be30c856e90c301fc0dc802100911f4600982cc8abf00bc3e840698abe01a23ffc02b0ffd217e04c836300ed217604c836500ed15362a6804c90b707dc10c456b8c0215aa2acc275027114ce03485330ab121662da854290af14f442848558132214a2dfc61b0b7d214e0f880768c0707cc03b45e580de01d410b456180d21584260c5e50c061302428c34d05360b42427c54d0091158e2b18068909b01ac0388216909701c40bf48498a8e1722423c55900d118263108609099121162e28378908700e40644841803a010a41fc42706f920060348801027d161e2f28586907b02a441c483b884e0d443de4839826a036a2d8c60d0b6116ee2d085ba906f09f410c454d8a9a01a241ac14902d9156e2ad8068900b08dc034880501c51ef6034837d0f7a1562419c233051520c62768232905f01ec0248043105b151c2a8482b846e068a1f2c3f7072e10341f2482980e220a22cec6210b3920a60358218904f024441048258b9a16842ab482383e60862407c091038e203a410c1c7042d207e0f9817e903b13c440dc5030c22188430f48198152037240bc1f30fe5177631085dc8c27185430945d18ac201a22cdc6210ba1150613b85410b35159e2b3861b0a8920561b3807681b304cc06c45838c32160a409c57d0a8f18342a348118c52166a2a7c61b0a9d1ebe26485030f5e181a407c03500b9161630d8584901b0464081880b80d2012c2a6c5590c32153229ec5bb00d214f42b1455d8aba01a22dcc60d0b71202601680448b170d8403b453b8a76162a3fbc0690fee150a403c1ff02fd15d630085748ae3186c2b845b58c3216d2402c5710c36156a401c579027520063fb85788fff023c02247fd815203623fdc57b0bf7186c2b341758c4217ea0b7c16f001605d23fcc0b101f91fde30c85588feb07fc3f9c14702fd1fc600687ef802605b230ec61d0a051fb627282bf076d1fa63f4859a8fd713841ec849d09f1169e308858f8c42163a29fc6130a7e169c13b45338a6617141bd45a3829a00522a0c5410b45166631485988fd318a42c647c9844a164628187c90b21182e30584c88fcf139c28f45cf8b9e176e31485da8bbf13242ef86150c151f96125824d043a06b23f1c6150b21133626687b28fc307ec0d547df83f206b23eec4b5058a0d123edc2af000e16b430c85308fb3138c1db47d78a4a13ea3eac24b049e05243e9c1fb03591f4604a80448f770a843dd47cf86d20a8419147cd80d601bc20f44ff89ce13fa3e5c52904ae14323e4c6150c4505360a5814d09bd1f1e1b583228f8b13e427482d68f870dcc03b45e38c32178a3e0c0a901951efe27084e709f91ef630c85c48f770da418d4433886614323dcc29f06720d8418d47b78a0609dc30f86210b491ed612d850c8f67096428647b187f60c3c25783e387c6140c2ed87af8c5218720d7c1fd035d1eb627884610f5718442f7c6210bdd1ea626784b90a190f9e1fd830f07cd1e9e1c2838d00ed1e9605c80f88f470f441e786ea8f430e6c1ce80148f3f097c11c4187829e07e40c3479d87ee10343cdc39707c5) (ReplayFast.packedGroup 6 0x31408480150a0a14443f242a9858a0ef425a84db08a20aa436a8323015601cc1b087d301f108a611484f48da71b4c1fd83f70db11b4e37b84010da5115622a84de8fa70b1c00a829f069204241de46d5849e1f4c12546bb87ee100435d45f18fc617c41138463055602f41de468f8d1e100420186808d1f1b54204868e94070e6401e80390779271e4e381ac94030fdc4f4453f8a7e13c23d5c4ad0f5625220b0c5f302c1271e22889c693ff0e5446c48cb8c12232a4fec3f9080a0ffc36649fb87921ce24d4c26713512336238846b059223324fcc25501e60fc426c84dd0faa11bc19e811093ef136c3ea48eb8baa23aa4fac93509e524be029892e936b139c28e49af84aa26ba4abc2a712ad1a6e256869a936726cc4da89ad04aa03cc497469b896212bc34d49f389aa0fc24d9c00f002226ca19bc61f0b860cda4f8c0c11275074610281d0886b0d8421a45a78b4e13ba4f7c159044511060b1844093db0d8418e49eb85420da418e49a9935214824f4c3970f5d279e15380b900290ce619c8361076e0e6c1cc832293cb08a427949e38f420edc1dc829f018a0052463c32306c20d22163c2c7118d1fa612b87e891a30f2c46849c18a4a27024f0c1f1036110b62ee842c93bf004400680ce93bb02f411249db872617fa4ecc25d0459275e1c48076917312b445c49d585520c8a4e9c52712952746294851c9393111c30489c88beb174c2fa449189d612424a2c2c11289273e09680b101f127360ac82ab08dd173e3ce85cf11d5272e49a84f491d3099c47449c98c2213c2114c2290c21270e10881d891d314a44e147e989c223a211ec23d0fd2088a4e3c14908dd2716160846e9387148c29084eb134127062738520937f0f4445d487f80fa21fa402c12310092276048889c92ff02244bf49bd810604ea450c371114118661a986188c2b021c30a499f895a267a142c0210509256609289588687024c1a14875810221d2458c01f1161224e04088929057079c415460b8116182a4c6c34d131926ee0f9898a937304c44c24979803e25e2486c4ad121923ae1ff88ea923b024c48e41d38126074a445c095111525a629289688f4b04c43d247e78a4a1f9a4d6c9ad136a01824dbc31f063a0e6414f83bc936b002c00689b3835a01d418e49b181e60fca4d7c0f307e2137412749ad80da01bc0d68013063926ae1b981fd00ed26a626b8248837b059c0de49a781e6264224bc3b709aa13e20b0c49702c212cc22049a583e606124d1c147030526861b681fd098d266e1fc899a933f0ab4486499d895e12b436d499b880e101433e49998cd6194c156865c932f093c0df87d4932b10ac1be48af811e22ba4c9c02d0f8126461cc83f081a704c4069498f88aa00524c6c297064e0c423efc14f0fbd262e2408184931300a422e82b08f7b078404687bc92ff041c4bf498787f20e541d6498587da03e24c1c16d08dd26060d18587124125fe0dc804892fb09f41174979820e25e24bdc1450a6925e603e804a92ef13641de428583720132141c285050524ae495822492630fe44984461888612b4230448f889a11aa114c58f0451123624784d3091925d625c805b069125ce14d831092e3058c11147d789ce1f5a4b7c01d00860ac42d7854492db12dc3e5496b896e143242cc29510b1211e4238222926f24dc111496989ce13e24b3c5af055d13a6274849d09f123be12d88ee92cb063c0c5876e92c7136426e815692c30edc067495f853e0c6a4aec05d12b70954286495987c203a24abc2a909bd25561f687ba92a702d406d4951807211ba4a7c111022a02ac07e494d8c62030432c47478e8e1d241e28742929713ac28e49498886117a4a2c44d1289075612d84b900b607524a3c7770f02128c3c544fb89d214b427d4945893611a24a1c4470f5d250612e851e927f0e1c21e493d883e148a49dc2250b2e185c279493987ae0eda49bc5f30b2516462c88222926b18442c782229267110c2304931872a0eba497c0cf022524b620085388bab08942cb85d49257165c49548d991b20eb2495c61709e124a60f9891e924f00dc030492582a6055426f45058a12141410e892389be0554127492183ba174248fc1470301247646e825b00bd246e04c838e92330d5c2de491783361e2248ac09103820182489c12f048a03da488c1f1042d243e0a481aa8f571eac278490d8886118a485c329064e1cba27ec22f09f9242600b83290095241e1f08310920b15d42a9804a9207048405280e290df009c437490183f601da2b3c3ab0086159c061434386860e3a47fc03d11fb11940b848fb8a4e147247cc35d08ea0b4247bc12d0162036a47ac12f048a07ec13848f3848a1f82478c1cb043702440304215843601b410a48ef80b60452476c291110610f2220c44108c123ae1c983cd075d23a6296850c81a702ac07b40cd81a6002406648e7857e0efa472c4d908d1238e1cc87ec91c30e641db48df81260e3a46ec09300c1236e27c84d308d523662e9861e91af0e641dc48d587320ef2469c2c3077d17a6162846e8b3f167c3f18224885b17a421648d185560eda467c0f307e11f6616187d8919b114400a48cb8c2213ca464c4e310cd231e06383bc918b1144227801491870e641f748c189aa0fba45fc3cf1175206e40d84ee917b05240d648bb903613ca45cc4430951)) (q (ReplayFast.packedGroup 6 0x112e07786fa82ab05542258503800e1bf2225c44b02aa001c37783ff0db222fa225c155000e0dd60778704866b20941bc430389860dd2127c1dd130105560aa86eb049e110c1e783931195093e077870082ab001c36c815482af03844d4415582aa0ffc22189db0a71055607786f1000e1b640aa85030669055607786f1089603cc0aa821f0c99055607986df04aa0c0c3ea824f04961b543ef826f0016055449781568a2317d44cf43178a7e1aaa163c0f307321b841fa82c7062d03be07780070dfa03bc28886e28607095400783028dc71aac221853f8dea059c1cb88468a2303cc12a805701e612b429f80bd044a164c2f985110926058c499464d84aa193236cc4b1095a1aba31dc443094d187e1fb86f88bc3248c36a43e787fe1a8a18bc317055103be12a83e701dd140e1ff8502892f0ffc1fb86e287cb24dc49940ef8a4a13844ad84fd07b212ac00380ef0db2038424b83ff0c3e14e42f087e307ca198411181670c75125e281861f0bc2125a077c25501e603ba370c6df04aa1b54127824b0016003c0fd892504de01dc1cc892e8dbf106c18a83f28db30954077c0ef043e1932077c25501dd1b4e1b5841e8d970db44ab83228d5b0e044eb46998fc6257227ec4e709f91a5615182d68c9b043c0888033019d170e1b9841e81bb14a449e40b5816a0372126c4eb0a3d056e1b5831e800f093412a80070b8614b44d7864d01e6056c34a80ef81de1b5234ac0f304aa137410f83f506d60c7400680cf021d193600385c304aa19322e1c007093e144611787d68a070fdc37240ef8016003c07743a3801e004c1d143e780ae03cc326405784ce140a003c24d00ae001c12a80f30a220f9c50385c30de20ffc1e683930a72250c46c87e30e0e0aac34a45c387ce1c022bac36b06390f9e02b824d14160f9c22583ff0da5112e3d18a0b01c622ea1f3c057141609342ba86d7080a0cd63d188ba82cb101436b415b81e623a41f940e388021b22003c05701c61bec503824d087e187c2e1844b072a0f9c003815b061e1ec4211833507561f220adca070a721f8c4ae869e800f093421f844b072a281c29c87e30c3e178407f82350db21ab4111816502b6001c3e443e788960e54126843f140e187c2e989ff075e02f4503861f0bc20e5415585390fc6250c365869907cd1b2e36f844d0d2b126c4f7444b849a10fc503861f0bc21bb4365830f0f39038e02b80e3049a10fc502844b0d2a1b4e1e988ba8d7705245074695849a1b92225c24d117e1b82071c05708961a541e9824d087e038c45d469981c214fa34ac699049a10fc45f444b849a10fc34a857508960c3c30f85e10f39112e12686c8800f1ec42ff83e7024a112c05080068aeb0934375443f93fa1aea071c4ab072a13cc308858f0b3618241118987087e2732003c0e30aea001a34ac4af09621a52363c39507cd1aee35d840107ee1b1235dc6c707f61b8234cc4af09621a6228ac4b10d45144626d84510da914161ff83f90ded03be067853e80af26bc25a825501de03cc28885150496137426d821f07ea141402b82c912a2044a288c4b513f226c2077c2c101dd125e1f286e483530aa4124415782ae06a403b442d87ee1b9a077c4b5049a1aec4d784b504aa0d1c077805709ae1444369824881df12d41a380ef00ae125c21646d3938e06a421640ef84aa136426e83a308de03bc3ea46bb8026003422789828c9b139c13383130fce0dcc3f2841e8c3b0dac1b687d28bb70edc28388e48a7f0954087450f8552092a126c2c3049910b612a82a9002a0c0e07786d48553087410f8014849b0aa41cc89a701e6106c20e83b7077a0fd405e80c5018e14144f5824d0a2a10b41e5830289eb10043e4424d84aa09344d68110860709541368077044a165c30b811111ba023c181849309ea19ba281c24b09ae143a154c2a90cce282c29f80bd0a0514fe12a810f01c2176a154c53f04aa26bc28a89f7055114fe333853f077a02f430e8a0b0a0708942cb864d0a051ac6133828a8c3b14fc154c4b5077a031c1db8255055114fe29f85250859176e505864d0cc618742ed83e48c9b10041fb864c8a7f095435886670a7e1b4c505861d0bb614e43f18225017a043c07088c68a7f135418986b10cce14fc1e886ba8a7f0f4429f46bb94161aec45d48c787ca1bea29fc4f30c1e1664308858f09b21354111815908de11b428384930a42097429f818904591ac61cd84dd09b2199c12a84b5135e17a423485250faa0d1c08486b1077d0d1e46383468d63124c0ac83cb13961ac411185970a0628461fb86fa941f07c40d647e5826226ca27ec52509f9143e29482670fca09340fe851e8a0b03cc4d783170a1e141400a49f789ba1354124824b0262107c03a8373138e141c28f47ef81861fec09d43138a52099c29042a985521f741a382f9021227da154c4b505520c4c2f487ef0645283614f831c892f138c10e845109bd10b61ec849f092d1036206842d0f39282e25784b10d39282625886a48d6312c43584a07895e12c434f4a05895e1b424f7c9ef08d927de23489f708e126d61c883b6936701c409b87e4928b12d44a249af89c612d44ad49a9817a043a4aec15f044523a64d789b3096a27e2190c29f06411f4e29289b48a130944474852913510c4e1de84e500ea01bc1898361069200cc4ae805d0a12) (ReplayFast.packedGroup 6 0x278e044872093b70fb43e749d7864a27aa4e6c1170236046438e89cb8e3e02c41f6883301fa222e12a81148f7b036c38e433783c602341a785630a6617341be840105360a5425783368a7b078c046834f0322065c39287230fea1c84396811d0a7a23e4149829b0f7a14cc3998427064a222a29ec1970e461c840c887250fea1cb408e808d03c60d3c29e488b8aea1ce22ffc8f70e3d167e2cf873b031b06342af87228b3f0bac39882f70e5e07b423d835d052a1c84445872d05fa0b442ff87348477167c11d4637838e118a317c62d0c5e0f4c31b462b8c720304315475393961d4c195873493970cc41938732938f0a5447c4995869e26524e1c58510551c361ee870c81a300cc06848b9864e22e24d4c087135126fe1b882d68e3720941bd47158e2a1dcc3c4818b0e351c564df8193031a1c524dfc76b03321c5a225c2650895033e05b80f6807700ec05480ce91cb0b0c4728938936f0f5c46947b589721ed24dac4d709b6122a4d9c103027523362dc82d08bff16ec3c645fd896a2332110c01300220882234c4b508d112962578397061e17fc2fe84a492ef0b144bb85e88bd712bc20485ea88ab13ac22a4989893226224d3c25b134d26c618a841107dd26be22881690bd126b602d825301e6044205fc0bf044926a6021888f911e152a354c16302be1aa24d3c6fb0519267e1a088b28fcb021c420479f804e1f920e8c25f0f3e09dc0ce81d087d313943da42a7854e0fa419143f584ce0a22069c3f501a60fba4a0c4bd1281263e0b387d09313058c3e84987858a0eda4c1c4270279021604281dd00d12606285811092ff004c005825503511fbe04f811b0fdd190e015864292cb00d446e4957896a11c24a8c0ab015e0fc23c6c11d0116158a3b7c1fd036115063cf825f0a8106263b787730f1a06243c4476f8ede065c0c687788edf1dbc0c8876a929314a437085209287101c2f5493f802e012249ec0a501c924de12c8110926b24940d5493386d60fb44af492f86d6257a491c11b0f8920060f08800921b0a6c1aa82d091d304d406f48d98b66155a0b8c02f02e205b425b846890e7022c43948d1829e07e40bf4823812a208a467c36905420b5a465c29f0ae9231e20983f0917f08040c24435882210d41f747d1926a13c20b9c03d0fa205ca45cc34d06f522d61b5831a916300f42f048ab87c21d8a3c8c47b08ee1e4244dc01901420404041889b01c92246193898890eb0cac4484847884a047c4de4833816226e22b3c0190acd1f9614a87e387560aba3efc09306c20cec02f800d06351e3e3c2822b0f1d1f5629488328a13135428483ee877727741dd47c581061f121d8c40707611f2617983bc8f6312dc4bb846e8f3b007c4bf46a78a521a9a3b8c05b115518ee256863a8ec314bc21d4757895a25222f4c4b50bd10a1603f82848e3301f4458440d896e1032382c02f0b451bee108820f00ed14e61fd85388d63149c35846f789d6131428f46f5915a148a373c0c104491b8e18a83ee8dc309ac13480768d63104c21d46a784a21ac234fc0511385195e26a84d70175190e047806088d7096408a440d88a205a423541bb834206ea18bc3f708190af615e839b077903c607883168c4f068411c461f804621d22fac12f01f917c600788b48bc30a7c00a452b83fe0602281c3a101e2140c2ba83f48a070fc4078801489fb03b41f844f58032010a1c5c38b0e2a25943b54463806e189a1c5c463071513ce100818088c706540c4871688971c6c3c6818f0f110e2e3bc89650e310dd601d80ce84cb09943bc81930e310c5e1d083f084cb06440cd871684c7098c13242c7879e195a137c39f0639092e1e7865c843b238c15f83870fda0e6c21e8507068a1f1c21b419f833a0c2c25441558dca0fec36441138a560f6c49f40eb84aa09bc075824a81df0f6c27e40a78a3210ec02bc38b070601da003c0570a06001c36c80ef014e015c30f89be81df05542728057000e09541cc80f30bc2233c1fa84d70836044c05e80ef0f921004163865081df05542728007058e1a6a053c00706ea015e0538155088612b402b831709ba118c31e40a781de1c0402bc155014e015c25685f507ee26fa053c057062e087426e825501e6055446783f50836044c05e80c7044a165c30b89e3079613ca02bc0ef0c8603bc18b844302aa029c26e8057095a059c2f88a110a71015e12a80f300ad029e0778443095a0c5c053819f14021a9a0cfc0ef02aa135c26884dd04aa269c07983f508360b1c089869f017a13d2053c0ef02aa110c256831709ba059c2f8853907ee199418b84dd02aa12b4077844302ce17c42fe821f043a001c12a8235134e03cc1fa89b30616036c45c84a5033e029a089c3bd02260cf44db40a7895a110c07f82230b2616342f984c91266243414c82ab077a0edc063823102e61d843ab80a7120615cc2dc853711f200743b882e90e290c5e22181550bc2112c18b445388a6263a36ac2ab13690ae615c83bc8897112c1e886d5089612b41fb88ba8dbf022c299446382ce088c2c985970be6185c23188d109e51b560aa844b0bc217d635281670bea110c4238391077a0aac326c937121917d605e83d113c914fe15583be8897112c1fb84ad088627a2225c53f01e6112a29fc15501de14fc37d45e181e614fe12a824b09ca0e644d385190bc1))) (q (q (ReplayFast.packedGroup 6 0x8fe03480de80cb076c007817f00c9019e007817e80cb076c008800900d21c940f581df03ca1cb4394872700ca281438880670552091411f89970b43062c39140678e4a077c394806903b601940f5872d00ee0794393800f0fc2084413840658e4a07b439e836d0e660dcc39c85ff0e6a079439381eb0e5a019c03281db013a003c0d88235048a1c7c1f089590aee168420784270e4117fe0f6873d00d20d9c2ff497b86a2285c512492989461cca0a7c01305ae233c4df87330e7a24a4392814f09461c9a494c36f0e72285c0f687211077047c41d485f86a60d7439a885f0e61227e50b80428fe70d4c0f7855c8b07150c2de89e90e5905162a185b50a8a227c17182ef0e5a1cc439781eb052a1fcc393814512f602742c181f70e7a0d7423d82d08b071fcc393889f0e5a15242bf85430b0601a444c88a504e606cc39081a31056047411a871f138604e23f9c1f10fe500a639889a108e611d423d873b0e4a0bfc49487370e4600a430549a18e620a541a782d10b72172430544558e5e1cc414a834f142e01a41b589a10e7a1c8422a8095140a180c42981f50e4a1c9c396847b023a2334411445593421cf4398872f0e2228ac239845494570d3c50b885893431cc4397872100d20dac0fb8a050e220d3c50b89a108e621624d0c34f142e268428d87270e5a04740f38a2494530dc40348a2783ee281241bc095106d20560fb88149447064417e873a924b0a541ae847305a216ec2a5801d0ea71c842dbc0830085115623d8454831b11cc0c68455934a1c920c6c47308f61cf41b981f7098d054603481db03c628143944069831a1cd40a8872500d20d4439c8135026e04ce29a871c80d301a43968133026e1c7439c845507861cda22ac5b70e221154174873080d3063439a8a170e420544392811703d601a42bf89250e3a04d439c8427027e01ac038827304ea086439445b782a21c943a985b690f7173430547538e42063439a8a1708aa1cc40a8872514461cf423f82dd0e5e289c0f581e50e5a1c9c09b89a10e7221043a9842710f5289e22a873105ba1cbc0c68735142e045c512c55d0a8e2102511c18d0e6a285c22a873102a21c9408b81ed0aba151c42082dd0e5d285e04587208b6f064c39d4455831a1cd40a88725022e0d3c22a871d026604d439687390e4207ac045855d0b7216dc38883c10e6e05ec1688193052a1cec179872e907f010c00182d08b6f063439a834f08aa1c7408b81510e4a1c8404581330e5a07ac2ae85b9026a1ce42db83c10e6d16de17f82f50e7620fc397418d82a21c942db8711142e1cec511818d0e5111560a8872508aa14d2511ca170e76054450fc1910e49285e2db82fd0e2116de2db873b142e1cb409981370e3a1ce41718a1d87921cc250bc5b70e760544392811700e207ac492871d026a1ce43908083143a1ca450f8a230af2285a511c1170b7a0d6c510c2e30e61287e1398898943b054450dc18f0e49285e09f842505f21cda492c151109708ac39247f3837e229230ac925036116de0a881930e4914d6115872c88ab04cc09b89fb0e390546038817f001601ac022871100d601c40bf81470e46065439482190e221cac0ca872904fa1c840a8873b0e22020c396811700e21fcc46881850e461c9c24184810e621cf41ae88230a8e22120a8c1510e210a9e38887f3032a1c8a0f4c1bf042d05464258199028e1c8a06ac1470e461c740f481ff07921ce409b814108e61c2429a81510e66035439a8099032a1ca20a8c06f02a20a9c22a45358e461c741e487390282002c03b836506d61cd439980d5008a1c4206ac29b0036214430a85b701aa14d20f4c14f0e4e051c391801303d21cf450987c30e720f243988489137d284e0f4873d03ba1ca450b8a1294332864394881703321c8a50cc1dd124323443934891902e1c8a014c029052a0d3c2e485b9078a0b4438e83c108e61ce40c381350e4e050c29b809d01b5130614b889083f311cc0fc872703e61ca4100873d03b61304490456183e61ca4100873d03b602341a98560942f120439d806f00d601b450b8711140a27fa50bc48103321cea50ac3c90a361ce2509c0990e6a285404a871103161c940368a130e62285c0c04a138e420254388811b00f20f2444287390a86151c2de882303d2284c3964a17802601bc16b4a15869a0d3c39988cf0e61284e28d873c94230f243de4a0f812a1ca4175873b0322065c39287f50e45281e1728734940b025403b49c381fe03da42ac11d03c216f2411c1e70ab917fe0ef81e50e52215439341cf825204942ff417d829e051c12981d70972073c393817d0026208c39a809913da01dc39983671377128c39e4823829e003c39081b30e4e08d40a08377069e022c411873d03d22812411c14f028e073c39189bb0e76208c0cc87109047053c0a381cf0e6a0d3c0d987210116208c12b8115138609f43954a05834616142ad811b0f79270e0a7872702a20504007872d049227a40f380f70ab6270c38f4823829e051c41181ce94031c8c4ffc1970e5127f604a872905d6065c39d49f985fe1cda4fbc08d06f927be17f873a93d3047439049e58fe61c8a4e6c36b054d17fe2ff871c866f06440c7873b0e220cdc17e8734866f11ec1ae808d0a7a1cec0c7871105fe1cdc39089950b9216e4168829b066e0f0439989cd0e71) (ReplayFast.packedGroup 6 0x1c4450b803f03da062c391872b04fa1c84396811d03d21c9c2c188230b7220fa099c73100ea085c1a5807500521c440328069036604cc28582190386072439387230286062c392872b04fa1c8408a872d010604740f385d1134a207c2c3817d105607e2099c07504321c24141872a807f04cc392803f10b61cf423d873102661c94018873b007e216c39e81ed05c61cd40a8806910a61c9c23988cf125105461b7814f0e7100fe099872500621cec0148711007e221c10b873d03b607d423d873105ba1cbc00e80310e7600a438882e30e6a285c1a985830ea500fe099872508e600c439d8069041e054439a81870e6200fc39381e5029e1ce41b78076829f0b7439780290e22073c4bd403f80621cec16e802900ca01a40df8853007e0b4c0a78014830f063439c806500d228420a8c73b028a1cf423d8a20826711cc4d2403180521c440c9819911221c92014c03108e6085401481870e5100a610a80290e7a11f439d806902a21cd41b3813282a30854018847302a21cc4014873d00d20d3c0c8820100ee0db40d187330b920a6c466421588fa1cec03680950e520854392819713c9085623e82a50e7500c623e873b042a1c9401882a580da01bc2ff403182a21cc423e873b042a1c9423c80290e7a1c84034819100621ca20c8c72508fa064439d418782a21cc4014873d0e4201a4018c0b903ee0b5c39a80770e66285c1a7837305361ce416884270b7217241bc890b006201120a8c47d0e7600a439e8a290e520544152847d0e7600a439e8a290e52061c036891f143d0a9623e873b00521cf451487290912287a017c02f1069061e014873d14521ca41b8847d0e7601a4099c0770402287a014c47d0e760194014847308ee11d43928731030e1c9c0998723005e051c00a82a1125104ce23e873b005211d439889fd08fa1cec014847308ea1cc423b8725030e1c9c034892906d2180c4ff402982661cc40148725066e1ca42cf872b0e3a08ac39681f5106d07c6394872303d307c40f440298052085623e873b134a268c5004151832e1c8a014c1330e620d7423e80290e6a0bc4397829505a216e425e872100ca01a4246815101b61c7440b88d10fea046c39487270e5a278c4114151897a11f4099848d11a205420b8c1e30ab9054623e873b00521cd404b80690e4e28043018361125100a60a8873702661cc423e873b0a7a1ca450b872105ea1cbc0f980290b721ce42e4845502e105460998731142e0d7439089950b9217342dc82d105360f041e287330e721c7410a836b02a2158a0b8c8b90e6504ce09982d502660d8c39a872106de1ce421386ff05d210da099c47d0e76019409987290322065c3928723005e051c00a829d054a05c2099c069012a281430181f50e4a167c099447d88fa0bac398447d847e1c741e289f885af0db451342158e4201a408f811913961ce20fcc0f70e3d07ce1a7882e83471c841a783730e72109c4fb401386de004c16b4183942e07fc100872d0e7a049c3f9401380260a84399818709e626ec393417993460cdc392414582f2025c38881450e521cec50d806d131505e60a2872906ce01a40bc8725031e288c3884179840201da0a2c73b115a120439282fd0e220bbc397801d0e561c8404185b7028a1682074c11f123102ee03486ad13d502e604c881480cf01a403381f710b9019e39489c30e4a0a9c10082030a6a1c92032c01101721cc405d871f00ca0d2c1ad835503061ce2032c47d0e72019450b89e309161cd43948075137d019611f871d12b2019c39280b90e6207cc396806503ea080c39483370e79019611f871d00ce1c9439581f30e5a02e439883c50e6e02ec38f806500d2156c2c2817901d21ca413e88f504e21c9c11a81a303660852074c18f032203a20f9c23f0e3a019c42541838e660fb4191406780ce060c0f9872913c608fc38e81ff0e5a049c0fc448b80d201e450b807706ca1cd223ec23f0e3a02e450e40e993de1c4205dc0b90e6208fc38e80e90e7a02ec392822b142a1cb2074c0bb0e4a02e4398847d01d202ec392823f0e3a07d429a40e981721cc411f871d00d203a403c8a1700ee1cd41b289fa81d302e439880bb0e4a03a423ec3370e5103a611f871d01761c94395822b0e5a02e4398835d024201942b185bb0ab615c423d809d002201a413e8271046a03a41ef8219113201bc39a832310a21cca05dc0bb0307003c0c140bb801e201c39680bb0e76120405c87310e7a0d7411f871d0242019404e8011001e1f8439489e302fe23442ad80750e4e15c411b80e907be0c8c49440bb847e02e407084930176080403340bb8cae26d424584d9017502e611f871d13d21c94395822b0e5a158438889a1002200240348709140e2894394827d04e213ac154819303161cec391847d09be02e410a8253132d28962b08a0f831e1c42503c1f5031e1ca24f4c5610e2226840078483103e1cec0cd87288ac32684239823f0e3a003c390811b13d2158439649e9934201a416a82eb141e1cec03b81f503fe287c394456184561c940bf8561140d270e115851b0e5926fe11f871d00d226fa4d0c01113420b5a4dfc88301321cb4301884a93430d8c39a8a17047e1c741a5836f0e7204a403285bd0a860f0c39b82db05d21cbc420871092b3046c39047e183e6019a2ffc0690322064c3948a050e21)) (q (ReplayFast.packedGroup 6 0x102428e44b98a52099c0cc441987fa1b12203c3f70cfd0a3637a828c880b0e141c686e10c06106427d87a6873b12dc27187ca84a70f4437e41a983521a1c20186ea83530ffc203869080b30afc25c87ed11ce238c1cd839d00b20d1a0d2c4050d92102434340f584a6004400481a90a1e069407a80768d9f00e400a40d381a6235a346c6530a72198a341c6cf0d060fec34646cf88120ff4368468b880222ea340c68b07f61a0228ec3fd0d9d101620384050d0511a63e3851c842b096c10a42bb857611a2392c0350072045221dc52f0f65059632e840502c9070e25781658386194a071c16501c61baa0b2c3ff02c909fe20286d084f309e413f4415882a10ea030c00900c11c8e12c80ed0307060c030893681a70e64069472189b208dc1dc46858bd614e4342471f87a2199a208c3cf0cb10c6620883ef13621d8418c89ec8e3b0dcc4d345bb812216ea388c05b022118ee2978030824f049c17744e589ca1eca2f6c1a10c75179e2f685e70c751c26454828a8dff106426385228def08cc14846ed81fa24da36bc4190df51b4e11280bd11dd17fe12d85fe8d5b23dc08745098826142221ec527087909be20988c704de0fca34fc8c10bc1195e45383f28c2b1d8405c85ba84ef12e43e5419d84ee067410281d48c0713ac0e4894883f712e43f441b183621dbc0fd851e8bff12e402d81d68bc7095c148421f843e03222f0c41311f5142628483128873104c21c40fb848a03ea2edc295055d174605e892a8b7714bc12c82908b4708cc14345a187be03922cfc25b00b612e40ec424d8a4e09322c3c11f027516163c7875c8b07137c12389348acf1b840d143e583f60f922b1c2c108d1158624f82c307b2176c27c453d89aa0f643ec427193a209c2124c253049114d61a6832906f2209402645058f420ef2159c3ab004e0aca281c08b107513ee29386f689e712bc341449b86a60df221cc5270871123e37386ee89171e8c38083cd0de107ae0f5868308061b5a1b6c36d0639122604688b8848704bc12180ce89071e643c887888903030431a447d878a1dfa23dc1dd0ab911564c384d90bd1114e09880fa885b126c247440f895e1b221fac08106520d342a641eb88021024348405980b203220f3c1eb03ce1dda1f2c4d709a2137430a40d981660362151c11905450f4e08c889a832700740c942a7811626520ddc4b10375003e00782a68763096434f421d87ae08720c7c18f122d0cde1aa897285df14bc21c42138132084a16bc07b1119072629381c885ab04b43fc42d38126267a156c4ad07c90a9e0048502837b12cc0de413387da04ca152c0390b450a8e03e89b2850706d449f4281825e240213dc27b050214320fec1fd117908fe20785e30af108de06380c508a507fe25a838705820d120c2c1ff0309088600384b912b5086624e84fa824f14bc12c88ed024d0856271896a841f03041d841f984420a8a0f8c777046e1dea0f4c52904a20fd20f2c34f06f5077e01182af11b2012a034c3cd00d1073e08d813a839313ac20b84c30a39070e1608956834714a4145419b8c66030432d402f837e00ba0ccc4eb0a41064e42388130b6d064643987fb10dd06360508566830f0d5c4834183822200cc087417f815603e20bec03300bd05e620a84fc82e30f4c40d4151804601f4081890501c9053e12d810e828f004400680c8828b0d8419d831e82870e1c1a4413382621b4a093c52f04b20a2a06ac863044502ee25b846e80d30e4c15684050759019e282842d0dd90196049805c807f02240b8403184b20a32014c08b1129006e01b85e08027006c392823f0e3a004c0188029102e1c8c50989208053006c39280290e22004c01887290136078c39e8a190289006e395801303d61cb40ef897d0e51004e00d8029002600c404d803f0e660194398806d017500fe11f871d00520d641ab803e8027006c0328731006201bc03680690132217c39a873d069a004c3998725054217fc438873a80270194398835106a61ce439e84890025019611f871d00520d3c1ae835b0e6a00fe032873c8037006c01f8725047e00c403680290e2205fc0c287f50e46066439d848301aa1cc201fc23f0e3a00c403c806f00da00a4388818f0bfe1ca439d80990e6a1c8408d85bd0aba150c2dc8841007e1cbc001817b0c0a0b74398403f806201e401480430e21006e11f871d0e5a212c01f87290e5a00a438888170e46006c018823f0e3a026439a812700f2234439388230a8e227a01fc23f0e3a1cb4425803100da00fa032c0670e7100c601880650e4a00a4507406580521c44018813303b6051c39a819b0e76053c398814300c9053e241814f00261ce2032c72f00521c440188133032a1c8c0a38735052a268c032806908e6181406d85b903061c720a3c13304021cf401880290e220654391819b0e760b8c17787310e5e24940bc414380521c440ca8723028e23fa099c031007f00a415340318e5200c439d803f02661c9424189a482671ca4099806500d2054403b413382661c9c394803f06d20dc44dd8732826700a4388818b03e100fe01f80310e761cc409981450e7a0bbc397829500521c44177872f003a0d7416885bb0a961d4a099c7350266019403486030e4a050c10c815183ea1cb411587bc828704cc03486030e4a1cc40a1873d03ee01da0a1c34f0052) (ReplayFast.packedGroup 6 0x13c430785990459098e093816501a603740ab8267001e07b43708249049b072421f82628493055c09384ed09420614119818883db09641d880511302036e08a80ab0be9003e0ab826b01ba049c0b280d30a5213b400780db043608440f6894b08361b820f6c27d036603fc25081850ed21c3c3b987890f321d7c37d87b303da046c1a581cb0e82008403e884e8437059406984ed0a52096437b41a58f4e1ac20abc16504fe034a06ec12702ca034c06e815704fe09ac133851b034a05c415b876082af0374093816501a614a4276821b0976055c3d9827f0a360924126427f84b213b43ea4249846618520d2c4bb02ae05940d240dd84fe049c0b280d30976055c06e81a5887e13b434d840481bb13b4093816501a609fc25d81a504b214a4124851f109a1794265886b01b90696133826b02e20adc3b08417046616ec0d242b7812623740c180090be909fe093816501a614a427684bb02ae1ecc26585e1049b08cc245870c83d327cc4e840d381a62624093899d0d1e2072069c989024e0adc0f4852909e21844126899d103a034c27d424d8b1e09fa0f4c4ed03d2142412684bd0db61be425284470e06072436b84b8849b099c294824d0a460e5420b86fa856f2624093846d0d5d07a611981e882f30c640bc427f891e1a4a131c99d1039092612c8233051106960c1826303490806040853483d713c4124881c834b17d4030c06102e1060e12c818282e30adc37641578a521392093c165024e01640ab40c78ba2234a05dc0bb018e1ec20abc157004a0594271896d09de184c23a8a0b0d5624b434e4157834a00940f58127824e12dc27187cb0049049e0b8840902e20694012816509da055c23a83cb024d055e12c816502ae0f2c177840b14161a7435186a502aa0c3c100415782ae13ba0b8c16504fe05c43d1847482e309fc50581650d4605c4355427f834a009412c84130709055e308859b0bba1a7435181570d4907ae276827e82af1b1c0ab8930834b07ac0d281650596103c40e42cb82ca0b2c27886110b1e1b9c27942cb83d606941cc41eb858607ac1e588e102ca13c4308858f077613c4308858f12ba282c165881c877702ec26c83ba83d7117c0b2843503d6206a23ac5a712b911b627886110b1e257222fc16505860f5c49c88e10d06136405d81d8886b12bc329420f841e19e21f3c3e70d5510b625a89c4883b0d9c1b285228833179c23044058916206a1c2c5290ec210141c683850519070e01a81c28813282c15ec43f0731028e05182bc880724c428a440184d603da1cac52900e201cc13586fe84030e541f1400b801601720c0c1810a5608021a2c41d09f901961a3803300ca01741a2806f13a909264cd86110c2609220d3c1a706890ee635b83ff0d6505e60bc8076874f100c366437186e22742146c6e105190c8e191847708f21e4a191c77f08ea1e2a0dbc76b0e7e06dc3bb41bf837e1aea009c019002e004a0e3c083027d05560e38154857b0af44bb430188020fec2048688857b0b1425a82bd068e00d428289af00ba01bc04983230fb9092612484190cf50b2e165840907f619d2165c67107fa1a5a14cc3fd07f619fa100c2010a3d0926257868483b3282c40e41d1886a125c1fc86f2834f233c180415d8826274a05fc44308be1b5426440a3858a2352012c02504960762012c1d9004a059402cc4f10c22163c1e589dd11a5009602c81d902ca11b410e816509e218442c7861307961a6c0128651044a14e405e88d70cc101660d381d902ca074402c84f10c22163c3e8822502b200944a684b70cfa18b421683a7139218ca012c4f10c22163c11287d1004a12b422187ab02ba028c4a18609017e17ac14c87da80b3059427886110bde0f2c49580bd077e0aac3ab89b7079618c42f580590ca1074627681a703b2059427886110b1e11b433e862e834f076432581a70495028e01284f10c22110c3d5815d0c12028c14c886d10dd069e0b284f10c2e16a430785990c2216742c785ef0c260f2c12d8223044a1b4c0ac80bd07720efc46b82ab0eae19ac25b82cb03a2069c3228647095e14e20d3c7a109ba14fc0d3817713b20922236c4f10c22163c2f783cb044a02f41df846d0586094a0ecc5ff03b2059427786110b1e18d42f586530c5219f6373865c8c5327d41128159017a25da2ffc1d902ca13bc308858f0bfe257432045ff89c613bc308858f04b612dc43586670da6194c257868a83b319ac0b284ef0c2217bc0b1846083af075c4f081d88bfb262433540c7818e03144624481890219722b3c393139114fe3d081a712c5101e203867c893701ec29f408d811a126a141c07b0505130e04584c28933022c24c43e5857617f207dc12f01f5003e008800e8577113c15d439b84820f9215cc39b057105c61ff81708a7f008c43a451d803218a2287c08910a900a608f802889870d3c4404499823e260a0cfc5ff033e1dc2236c53f0ead11ae2618566886b125c374439982ca207215bc46b015624da13fc3d7024f08cc093421b80d61c8a0e3c3f904fd059624c81650586071c38f8493127627d405e8159077a136423641c78932059410e83d709260b0c47284ab096e238434686990c8105960b284988387071c10d41658496124c4fa815902ca070c45d40d387ae23844718399086a034c15b831c8933126433544fb8d02)))) (q (q (q (ReplayFast.packedGroup 6 0xa6c194818706220f243b183df0eb6091416a414980921e0c03c806d03060a143b58149117a1dbc0d9824502ae013a0c1c32506621df414f836c81f71e2c07d8779012a1c5c3b280490f06182c0bbc5c90253151c16b40fb80921e0c1a8807903c602342e285bd0c4a04a401840978f0e1d94048877900921e0c04b877701e7077428140978122023c036838b038a22f202ac787012e03cc3c082a101f61cfc04780910ef2078c0ee878b0eee0db402a81fd071503ee3c380490f060d440bb85510aae151c2e680bb0ef2025407d41778f0e025c0798781054205a438b80950ef21d940f181dd0f161ddc1b683250f9e0a144bc876b0e9a25440a486ce82d721e416b416980921e0c1a88079111e0b5a0abc1030ec503ce024878306a2038c2e485c70a8e16c42df854f01e61de404880950e7e03ee16b871681e701243c181e103c607743bd877701e61cfc07d877d05ba063c07ec2df0e2d03ee4c6861f07be0f8407f80fb0ec503ce102808f0e2e112c024878309260b743be801d064e0a5c15881950831038e024878300f20de4194873f012227dc3bc409780921e0c3c38351012e1cfc048877901761d94024878301ab00a42e240bb809227dc3c14097812e1d9204cc8f70ec5025e02487830f0e0d4401480490f0601e42a185c506f20cc43be82df111a1c5a049c74d009b04443c0404980f2024c04b873f0e2e005c0218765017615242bf85450a9e150c2b780970e2e1d94049873f01321de403c806d00921d34083879d0e3204e4141876b036609d43bb890f02921dec11a88f310ca1d8a024c0d50f0a15142a7804d0f16025c38b80930e7e005c3b280990ef201e403580e301fa1dfc1e087870222012443080f2822303fc08187630156261207ec2a1009a1e2c1c4836c81c7025c04c878101c61dfc171844a81c703543c28543009a1e2c3b280990ef20d5428783c101c503563b2804d0f1603ac04c877901261cfc04b871701fa1d3417080d481fb15142a781070f3a1c64079c2830ed606cc0fe877681d7047c08e80e38f0e146c3bd40d58efe15242bf804d0f161d94049873f01321de403c806b01aa0d541268781085e146c099877b0ec609d444b40d58a86143c3bd851b0f0e0f2402bc7fd0eb5013604c877903c6025c38b80930e7e005c3b280790b6e150c026878706be047c2de404d80f2026404b80930e7e1d9438b80170b6e0e2c2a2854f0ef201b4026876302060a0c0248777036622f2026c5450a9e150c06a877d01321de40f180970e2e024c39f80170eca01e402b850f0b7a1dec08d875b01620134195878107da20cc16a80ff050609143bb404d809a012c0da80ff12261dda02bc06b00da0d741ac877f0f0225541f680570f99035604c877903c6025c38b80930e7e005c3b2807905b21dfc1ae85b70a8616f405dc119023600c63b1801591ee1d6a003c015000e0684018820b0a81001e0d480150366001c1dc40318422038c06a8031131202ea06ac2ef035100c6018821b0352138c12c852d10ce038a018c0bb043600540b381b30352001c1dc81a10062097443b403183520354102803081ab00540b380d50375019e296849f0999005607581a901c60f9c00a80f300ce26240e840eb81c60f9c07e81a904ee14a426784d1099607541a280eb0df605da07ec0e301e60f9c08889890352055c07e8067135a06a2088c1a9002a02ea07ec0fd04be067207ec6b507fe1ae2079c3e7035208dc07140bb8dde0ffc37e401581760054232877102d205ac12d88ef0e2202ac4f380fd12c102ee05d88ef04b61c44055805b096e04440c1824901e6075a00ac2bb04b6005447780ab0e21067647780bd044a16342c788110b4a067411c43758106200a1adc4130a4e133c26583f10bc21484097820300ae1ac218cc02b03a610cc1c3891c86270fb445a43018e4a05b2177c25909c614a443342cb82c619aa009c0130085053626f814d016e22c215ec3550ab90ae62e681e4806314b401841cd806a24744b281cd08650ade1a683270c190a6600e80430fca020c3b342878746053213fc185117e1f9a131c977024d09363bf835b0f0d075e25b81d6802b103400a816b07c9092625b845102d211ba11bc4e1046d02ee16280ba846f14943da422d901e0a1a10dc70107fe1bc2108c6c107fe1af20a3c147057107b6283850b0521055e35f83ff0d850546180815702a20e9a0d8c0970691044602d825b11de06c408841d588361b8a075c52904ce03ac189871d0a3d05de0ea81770b3d06c605583748307277c1ba834681fb0bcc17c897480c3060c03080fc82ef05240d841718b562112007c00f02b21f42007c00f0049055e180840682a30fdc14c40dd8a5e105206dc53d0ac1034e08c8150801f14a4093816501a6096406e815704ce086c276800f02e2036c13e851b04d61854116417184fa084428d826b04b203fc13983df0dc202e4235834b09421e5c3b48795023e109c11f8498801f049c0b280d304b203740ab8267001e05dc29480db02e207b412686e082e314a4093816501a6096406e815704ce003c0bb80db04fa09ac27684a10e1e05c411640db87d2072c06d8110845b267415e417182e2072c21d417782ca034c06e815704ce003c0f6825d0a521b84124894b06de098c11b8177045908de248848d09b208dc3e48720845b) (ReplayFast.packedGroup 6 0x3dc123877704861dec0f380010f0e04ac10281b5012e1c5c3b2810700ae1d3204bc0490f0600043c38351009a136c26b84dd00f21c2c020801707ea15341c58781066205343be403d807a1d92029c331066a187a01ec0010f0e047c0248783084e01e409d80010f0e047c0248783084e0d4411f4001809a01243c180790eca02cc000877d00a61c5c14c801d0a8615142a4856f0a9e15fc05d8763007a187c3e2813b0e7e108404887cd0ef20f7c13a80e50ef6029404d403d812e1cfc3b280bb0ec604043a68033009a02b401e80c8817700043be804900a61c5c14c85430b5600f4026878300d602dc07c89b90175025e000877d0092014c38b82990a8616ac01e8765009a1e0c035810301ae1d8c3c080b701f20f7c4c64053807a1d94026806b011e1cfc0298103020e1d8c3a680cf00af00b410f405380021df40248783011e1cfc19880950ef2187c2ab85cd0c321e2c28d80490f06023c39f80010efa187c2a9857f012a1de40268765016601e42ac877a807b00043be804d0eca02cc024878300f203fc01e876300a6025404787790e7e008c198861f0aa6155c2bf85cd0c321e2c28d877b04ea078409e861b08560d3c3c2805585d21dfa029c03d0ec603fc000877d009a1d9405980490f0601e438b8299003a224c2a185490f8a1cfc2b7857f012204ec3bc842104ea1f343bd83df01b2014607280a50eb500f607f80010efa01343b280b309b6135c26e80490f0601e4036870b007a1c5c14c88930a8e1cfc04880d300a2014c3bc858312aa1ddc3c0834d08f500f607f80010efa1d94024878300f2025404787790e7e0cc430f80970aaa155c29d85cd0c321e2c28d877b04ea0832000c0550e2e000417a87848003015438b808f0e7e02543bc804d0eca02cc024878300f201ac215803d01fe040c06b87630f02025c067834d040208d41238001049e1dda01ec0550e2e023c39f804d0eca02cc024878310e616042e6803d00ae0a7414f877f0f020ca4261403d80921e0c3b2804d016621cc2bd854f0856015438b808f0e7e02543bc807910fe012c01e8329053e1e02059c11d02361dec04dc0d90eb5015e047873f009a135c26e870b0042007c3b5874d015a1c1202ac76500921e0c035804101661d6c08d809b0f0a10ac1e2877f05ba015c2a4854b0afe17344de80e30f02015406bc10701ad038e0248783069a038a07dc3d30ec5026e02680410eca0b6c3bf809b01221de4059875b023601243c1834f00f200dc088854708f61ddc07d839b0ef50446020804d0716015c0a588fc81f701043b282db0efe026c048877900921e0c1a7850f0a860bcc02b40b3809a02cc41c403d809a01b40d981b9036a1dac3bb814b007a0aa40d540bb87be02ea04bc04d09b6135c26e806d0e1606cc0da8096817726343c040978b061dda02bc71705ae015605d873e809b025c3c2806b009a1dfc1e280df0eb5013602a877d00ae013439f8091011b0b742254055812e1e1402b8717009a1cfc3b280490f0610ac048877900aa0aac06982990a96173404682b70f161e04150887d08fe0c22026c04d0ec9024e1a68780809b015c38b8017012e1e1402a80490f0610ac2db85450a92152c2a7857f0b9a0a8c3b180930efa0134192832902910136024878300f201ac4bc804b06f21d341a6804c8127015c38b80970f0a005c2db854b0b9a15142a780490f0610ac02a806b0662187c15b89790125035e088874c80af025c3c2805500921e0c03c806b011e1cfc3b2842b00ae1df419880d701fe041c081874d0ec604440bf878107be0d340b8898c81af023c39f80490f06015c3be8331012e1e143b2842b00f2187c2ab85cd06fd015e02b809d85be1dfa02bc08f0e7e1d9404b878500aa01243c180d70efa015c19283290f020a7c497831307be1d8c081811901f6039404e80a510721d6a07dc5770b9a0a9a02bc0490f061d94047873f012e1e1403584c30b8e153c4bc874d078a015a073c17f0ec5035e3b2808f0e7e01243c180790662008c26185c90b8e16c42a783c50bb61e7c025875b074a1d3407f8992812f0154024878300f2025c3bf834f01ae1cfc07380fb0efa0cc40b4877b05fe1e240f285c90b7207cc28d832282d31d9404a877900921e0c03c81e1023a14ca07dc2f501cf035c04b877f00aa1d9404dc73f0e2e005c0248783069e01e4094809b0aa215cc2be85c10b92081416b854301f61df4073837905460c9419481578ec60526499878081cf01243c1834f00f2108421487cd07be052419483330f020fb43b18103023204e407385bd04c21eda0a4c07900d625e40258337012503ee1a7833106f5035e02a8097011e034c3be809105e6112a069c08f0e2e1dfc03c801d0086150c2a585470b9a01243c1876501221de41a7807911720df43c0842102661d8c08c850f007e1dec28d878a812f0b9c04b873f011e02ee048844a812f1c2c037805505b61df4024878300f20cc404b8779012a1d9438b81770c461e2c05d85170d2902ee3be80490f060cc402a807900d61c2c24289cd0f020d341bc84210f9a0f7c1f5876312a6034c06b875a812f0124023820505d2026a02ac0490f061e1c02a84270ec901563c380550efe025c39f876500921e0c28180fb00921e0c1a881690e2e02543bc81e103ba1dec3bb80bb0b8e16fc2a781490f02)) (q (ReplayFast.packedGroup 6 0x161a04dc09b0ec61d94052871700461df401d80b305da1e12059c07b01fe108400082d70a8a15242a7857f0276211c08e87870ef60d9414088830eee0a0c3bc409b8eca029438b803b0842026c15140178242005c03d80b705ae0c9419485430a961e042b785cd127a0f7c4af834b06f902b6178877c80a70bc43c14023819603fc01d842100461e14056875b01660bec17487830efe0d3c02940b381fe108438b87650136073a056c03b01fe108400080a910721e1c40487170eca047c0b5409b825215f2011c001004602b43b1803b08420b5c2a4857f008b0a8c3b2402380461d6c09687fc80470f143bf802301fe00ec210809b064a011204dc03b004603fc210809b008b012c022855281370cac028c9eb0f0101162bf81cf0ec900ee000805100761df402280b301fe026c192833b0e7e008c05b80ac819701f43b240b785ae01ec416409b80a2026c022c051008a000405b80a9101203443c282f901aa032c01c871481ab00ec3be800110121c5c00e878101fe035439f82d700f60cac41640d5816e02a441c87870f0204243b183f307c2198a068c03b0efa00044048717003a0354071873f000202dc404871700761df43c082970a8615242d5857f01a204d409687870eca1d8c423818701fe0c940be40d18a86038c39f8045016e034406c800100a2202401d83cb060a0d8c03b81db01c61cfc1a187170f021df438580ff021a04243b2850d0ec6020c0c98119116e1e1c289878a81a302a406840e381b21e240008045016e202401d87170efa1e0414b849b00f60cac07f896f08ba1dac01c87c081b3000405b88090e2e00ec3be8781052e0144171877f06aa036439f82d70656150c1e085ab0f0e0c441b28135114503663c0805105c61dfc1aa803b0efa000405b88090e2e007406c80ff02121d943b180830b6e064c08c85430f0e16f41b2813503b601da06cc033008a1f0405bc0510eb602dc17c82e308fa1e1206ac5b70ec902de3ad878101aa02dc3c240d580a20b843bf835505f61c5c3c4803b0efa0f243c380d501fe1d9406bc365003a1dfc00080830236248c42088590a860c8c2b785bd0a36076c3bd807704c204c4481876281ab0144170877f06aa0bec3c480970a8616d448684730646146c3bd87650a1e22b43bc40b78796011427f848a812f1c5c16b844b0e2a203c39f403b80a20bb416c87850efe025c022803a80a31e0c05b80510f09034e045801705ae15142a4854f0afe012c48482a3064a055a067c7170c16031608f808b0b92172c06a85470afe0b5c44281c70e7e08243b5880f0ef1000e3c482cf0e2e16e42a382d700861cfc001844b0e2a181419181f7104d02de3c18001015a02dc05940bb80020c94198817d0e7d02de05b877d0fca152c2e685490afe150c2b787650116011405e80ff11261cfc0848763023204ec2138787107a1d6c49e865d1172173a05bc2f3008a1f5c1ee40b5904e1c52059c045019902be1a88423135101e61e083c50f0e20f43ad4045808a1e1403c878300a3215c3b2404580f21e0c1d28001076a0ecc3be8045064a0144056c8090e2d025624a866e80a31c2c043801d0fca15142a585af0b9a176c15782b50efe0a4c14b82e70f021e24467862308ba1e2c3b588a1090e0a92022c3b50efa01e43c183a500a21dfc14a8045014a1c5c00e80950fc902960008808808b0ed43be80510efe00041968331064e0cbc39f803302fa1d9407f81090ec602940228716814b046404587e50a8615242b7857f0276109c3c3883d0eb60f1c1f1893c80a30ed43be800105d21c5c3f285430ade194c19883270e7e1e040be87bb0eca03fc08480c507be1d8c4c888390232014204ac9670a8901e603c8095014a1e1400083b7071e02d41b1847d0eb5029604a877d014a01e417c83d90f121e040b2865506560c3c39f86651186106c46f40a580f2026e0008361071d025603c800105b21dfc1da878507821e1c1b2838e80f301e404d877f05b21df41728717012a1d9204dc0790f0a0afc47083c10f0e0e0420f8135012f0f143ad4079864a0e941da877d05f61c5c03c8764812b0c941d2801d0b6e15142d782af052e0ce43c040798106007417080430efe15142d785da80db0b643bf4057819a032405783b6809f0f5c066404d85ee1e22024c0810e36012a01ec001008900a619881de8043000444482f50efa1d8c3a6810110721e1c17d82e90f060934045842700a61ffc39f400180421cfc04780910ef200043c3876500921e0c0798777005207141c5402980421cfc048877900021e1c3b2811f00921e0c2138351009a01e40368153035609043bd82751001008600087870eca01243c1842706a201e402b83790b8e17142e5854f0afe00f424c804b0042005c014876b0e2e157c3bc8207009d00f604a874d0eca00f403580ff0206039a02bc0490f060cc402b877c812b01243c180010f0e1d94213835100f2007c08380530efa015c19a804a80af00f4024878300de0c94194895f0f0100f6000804d09ba0f7c1f8803d01fe01243c180010f0e0d44026806b016e090c07b877b048e04ac3bb80570e7e023c04887170ef21d94042842704ea15fc0e34057809a00f407f82430ef602dc03580f7048e1ddc0008787025601243c1835100f2015c3bc80950e2e04a44114057809a00f407f80b700d6) (ReplayFast.packedGroup 6 0x3fc3b280170e9a1e140278763014221bc2b4811903221e0c01f81350089013e3c2804f0f0e02143ad83c513b61dfa042c04f0f0e02c441c407b8b621724261404f809e1e0c3c2842300f61d9408f808b027621ec2c04081867a1df41df83ab0d0d01ee023873f0616013c3c180130f0a108c1a880170e9a03fc4578325067a1df401383ab00f60de42e485b10bb20ad44c483d480f7013c3c1808b0ec9013e023873f009e1e1c19d83610f0a0c74150807987821dfa027c3ed0289011e3c280170e9a011c00f876500fa041c03d80050f0e013c3b183ed0f721df41d580790eb61fbc210813280f30fb403c8832809f1d9403d8787002e1d3408380050f0a028408c8045026a00fc2b4886f009e1df42bd87b90ae2168201fc57d007d01ee1858013002e1d343c28107000a012e1e0803c80271e143c080170e9a1c5c00c8013015e1e0a024c0170e9a04b407d876480271c5c000836100260e3c00b874d00320c9419d873f016e00c6083876480270e1c3c283c113d61dfa002c0170e9a00a400280170e9a007c00980490e2e02dc16b880d064a15140d985fb01860e94018804b02e611941834031802e1d3400f803100921c5c4eb80b6809706cc0238001071624440db4049800a0b7c3c1877f000a004c3c28031053e01243b2403180261e0c04080170e9a007c3c08329009615442b480c3002e1d3400f87830f0a1e0419480810096155c2e6834d079a0de2009c783002e1d3400f80310e2e004c3c08329016d004e0188717000a1e0c04080170e9a007c0238013016e152c2e68325053e01ec2ba878680630bd4002c7830efa224c38b80170e9a007c0028785010a0152014c09f014200c2002c61f0aa215a404083ab10de00140144049869e005c3a6801f00920ca43c08325010210ac15385cb0afe04ec151811f0ec60c4c3c34085869e0cc4024407b8c161d9203cc88b05a9014602882fb0e2d0146028877f002e1d3404180790a9215fc03d80ff020e1cfc3ef83ed002a1e1a03dc36100020e3c210842f0276047c3c340798106005c27a874c80a3005c3a682fb0e2e006404187bf05f61c5c04180170e9a1d8c08c810107960ddc185813b062e0f4a027c0170e9a04040508785009e21bc0568716807f00042c58361002e1d342b98865007e1de442981f503e100fe00b874d014204642b980e507be00042c580510f16022409d80790f0a00fc170877e807f04641ae803e80f310841b08425083e1e1a028c1f704061de401d877a809f005c3a6811910e61e0c041818d0efa1ee41ef83d2808b046400b874d0142011438b80830a3a06342b9877d01ca0f7c3dc40458eb60f1401ec2e50efd00ee0448558802b0f2400a402380460b7c01187830e2e021c00b874d0032108400082dd05b6010c2a4854b0afe173401d837d06960d4c03b878b03ee112a01dc421086e00ce00b874d026a04c43ad87650ec604040e7402388421e0c00b874d0efa008c019811705d21c5c3f280870a9215fc01d83510f0e04c43b28763020204ea01dc7830e2e1f942a585cd084200b43c0860d13ee0c943bc807b0f7500ce011877d08421e0c00b874d0eca022c17487170fca00b42a4854b0f0215fc2e680df0eb6073c080876313b6182c3c3402d8fca212415b40238efa1e1400b874d0756197200bc03b007a10f4022877f0046005c17282e3012d005e000802300760e1c0be873f0a9215fc00b875b08421d941518098802f01143bf802300761084000802d01561d8c05280170f060b8c04b85490afe0e1c0be876505461cfa00bc0a50e2e00b4022877f002e1df4385803306a622843c5402d8046013c3b180510e2e00b406440518eca005c3be80230076108400e85490afe0a8c147873e809f013c3c3803d07861e12027c017007a008c3d283b70199007600e85b6802f005c3bf8045807a01e43c2401781fa005c16c8782802f013c39f8017008a0c94194805080f70374414404585ae152c2e685490afe01ec011803b08420de41a8834d0f0e1e044dc80450ec5013e01182d30f060b7c38b8087009e17242a388850ed6203c0464017804600ec2108001015202ac3ad87630242005c39f817d05a601043c1404f80460b4c3c1800102fa00ec21080870125010619e8781069a0b7c16e87170f12021c04985c50b7a076c05a8264802f02a43ad80ab0ec600ec21082df05b21c5c3c1801702061d9201ec03b0046013a019c0230076108405d87e510921832011c03b084203fc011873f006604243b28763023201043be80850f06022c09d857d0a8e1f9401e8716810b01043be80230e7e1d940848763023200ec07f8421010a1c5c00e80b381061efc09d408585ca00ec3bf838705f61e14011873f021a00cc01d870b010a074c21983c10f0d021638583c10f0e073417e81888083008c39f876502121d8c08c80ff0076010416c808501370bc438b40858842020c09d857d0afe151c04288850ed5021623183410e1618dc0e281cd0ef21ddc12680848083008c39f876502121d8c08c80ff007610843c1808b027616042e680410efe0d3c1be404181fa008c39f876502121d8c08c803b084203fc3c1808b027616042e6857d0a8e0104442876b0126070c0464093864a0cf40498378804700ec07f842100461df405287170eca026c3c1807b05ae034c2a487870afe))) (q (q (ReplayFast.packedGroup 6 0x1e7c3be401d823a156c2a785bd0af2007c39f855d0b6200ec43987790f060bf41788789003a1df200fc11d002e1d3408380050e3200ec09c81b30ef209cc109400d80261dec08e80170e9a07bc006877d00621cfc00f807d000a00dc04d403180261dec0f7811d002e1d3401887170032020c01bc7f70b6d00c6006877d00261dec0f7800b0f0a014c08e8001011610ac3c688030b9a00a607f80931165008e1728782801b002c3c280130ef604740f7801b0e2e0034045807d01121e0c39f877905fa1e2400e85ad0b6a271c01e401d80121e0414b80170e9a0eac01382b3055e117419281c30ed500360048781023a07bc00d8717052e005c3a683ab004e157445b85b10af20abc192832b0e7e00ac45780ff00761de448a800c8037020c3fb801c80271e1c009813700020d9448080090f86251a009c00b0f0a005c3a687830856004c38b80191351004e00587850f061e1c0048781002e1d34009877f00361df4193807b0045006e00587850f0600043c387c30f16004c3bf80090f020a6c00d804c80470c9c3cf401b91f216e42e482a6802700043e1878b026e00243c0836f1202003625187768017002c3c34005802e1d3408380048017004c00680170e9a004c3be802700121e04005877f05360d54210842f07b61e0c0458327005a0de438b85c905fe16e42d8878903e60254158401380121e04005877f05360d5400b874d00020bb417a82f30f061c5c3c4808b0032010c00185430ae616d416883230f861dec08e850f10461ddc4d58131026a1d8c3ad810110ca1504491400d80121e04005877f06aa005c3a680010efa00341b282fb05f21c5c3c4808310b22104191854301d616f40ed8077026204d43b1875b0202035a006c77d00121e04005877f0f06022c193800d05fe1c5c3f282b90a9500363be80090f021e0c193808b0efe1e240068763026207942e485c70b7216fc0f9898d06460f7c2e1400d80121e043c183270116005c3a6802705360d5400080a10202001439f80130912188c00687790f161dac0fb87c309821dec2d688050a621ddc0a081c10359004e080811901420c9c0458027053617242e385cb0b6214dc2b8857f05621114072839708b604ec21487ae801b00243c083270002122431187790f1607dc410400b80121e0416d877d05c21e0c04582e90e2e1f942a585cd1171002600b874d001a1d94004873f020e001417080090e7e1d9400b874d020e0014009877d004e0034028832505f602dc38b40098eca008c3c3811f00360cec3c18023001603fc00d833b0f061d940118787084e0d44004877f01160c94006837905d2031438b402380121dfc3b2800d002e1d344ed82e90ec61c5c1e983df0f9d002e3b2808b0f0e008c213813a80131d9400d833b0f060c940048763023200dc01f8031005200040ed8077026e1dec0f381e10ef2070400581ac807f005c3b280090ec60464018802900360cec3c18325002600044ba810f04aa00dc0ed8077026e1dec0f781e7035e1e2a01bc34f0dbd0026018801b067e00343858009021614342188132801300a40008031026201dc1f689b908a6002402e826d01e900c600d833b0f061d9404580170e9a1e1c011811f084e04ec08080150ec500a600d833b0f061d9404580170e9a0dac18a87870046047c213813b01fe04043b183c9139e1d6a00dc76500361e0c045803106d600a2018c0310eca003400b874d006e1dfc3dd895507be0ba43b183d30e2d00de0188017006e1c5c4578643029e0fb40ad403780361e0c1a780130efa0a54018840b0eca022c00b874d004e0c2c3f288590a8615bc01b8421085204cc3b180a10232040407285310f360e5c22485de806f006c3c180130efa1f942a4857f069e00c43b2808b002e1d34000803300ee076c01b876307da0c7a01bc11902020dd2018c76500361e0c04580298f0e047c2138023027603fc45780ce8047004c3be800d0afa151c3f2871700aa004c3be857d0a8e1f9438b87870eca003400b801507920086010875a80371d9400682e100a1004e00b874d00261cfc00d80310009006e176800c80270a7c00680170e9a000419e803700be03fc009871700320bb43c18087008615142fd801b059a0e94011401b801a0bcc000833d124e103400d8029006e000419e805f06d603c41904029867a2832011c0290185004e17a800d8026016c00682df0ef9003601180ff00b60a841b4804f0ec600343c38125002e1d3405080470e7e1e1443785650ade03941ef831b06761e0c0c887648047016c023873f002600ac0068787009e1d8c3c280170e9a000402f833b067a0efc3c1877d08460eac03c83d509da008c01f862e80f3005c3a680a10bae17ec01f886e80b700343c3804580f21e12009c00d0f0e0c2c009400d802e1d340278763001a00fe0808764801b011c39f800d007e016c00b874d01021e1201fc0170e9a1e14023873f001a0cf43be83ab004e0cec3c18325009e1d8c0508001007e017407f886f0ada16cc15a845702de005c023873f001a0cf43be80010e9a013c3b180a1064a0cec3c1803f00ba03fc3c2886f0ad615243f28717004e0eac2b685b30f3e1dfc15a876b08ba0bac3c4403f802e1d343c283ab004e00ac01a87170ed61f942a285af02c60ad2006c03f001a15d201fc8cb0efa011c39f800100be) (ReplayFast.packedGroup 6 0x127c0098969092619b4335899d088217dc2cb89708027044c29681fb0026009c0b740138a5a13a40fd802d002e004c31089a504fa0b2c42680df00521dd43b6822b0eb1004e296801709d207ec0098039005a0b2c00a80298cce088c1e685930cb218e40b0865a802f12d424f88da802b00540af862b0e9e065c3aa849f006500562408748802700e4477802d00ce096400984e10a5a088401c800700760b2c32482230b1a16542e98017072600a431e863f079a00541564029805219aa00bc659002e18e201dc16f09c200cc3a487470e860f0c3a5803b09ce07e201dc36f10fa12743034039805a03340338037017a00cc36c80070b2100de29684e10f6900ce0af81630d5223ac350402d8a5a036c3f588e70fda02f41c884d509f207ec249802d044e164c2c685f30992111c2308668805b057c0b186ae804f127c01384f8804700240c289a50511002e38f824b043a002c4ce80228017092c10e852700160f2c0b2802b003608540ec402380160e6200cc00d0915002e019800d1312002c019821d00160f2c0b280c700320fec36d40198032059400584f10c2217bc1e580230c1d0066005816500b21982005c2c707f60fe4364800b00660f2c20884b50582251400c400b82ca002c1d487aa80170554221802d0a02059401b84f100161eb430882ab02b205d40cf403782ca263c351402d931200dc1e583cf00720ff437283fd0d0600b437c40398d0e1a0c0168692806f0034019c0070796059401988e105560b0c3d5825280670f441e5800702ca197c1fd84f10c9e1844473858f13b900c60a38064805f127c3eb402d858a028c22a803900ae0efa015c455024d00a62598590804f134c2b14023895a02fa00bc167088612c40d08223047a19342c9858d004e16242fc8811037a06ec25384a9047201fc082832b03de0d64091880a802317b44a08626801b00341c386b0801b104c293800d0332057426281c904de04bc0d2400d801a0f6c21c400d801a22fc00b400d8d6210e417c80170d6200440068071098d003600b86b10172003411886b108720bec22540178826149c291800d0bc213543e9802304620fbc4678185002e009438340238d620be421c401188260d841b3869e801b003420985270d620044011852280231ac41c68413001a1b844e085a30d6200440fb88a480470e34370400d8022104c284852700ea01bc03986b106c20e0c20e8367001a195a008c4130a12149c014802300560fbc00883610d610046011802d0021008e2098761005203b401182690f4d00b61ad82768023104c2938509005200ac1f78257063a004407b806b01ba180c146402b89aa0e8420085208053095c2098527118e0fcc0f4839f0f520db2011c5270c76107437d401f803e0f64337401f87962624335816509de18442c7801e804317a4093401f844a27d40ac80bd04c500761b7837080370b0c4db83d70072015a00cc38706921ffc0d340178646120a00ac4c908b20eb2009c8190d590036138806109aa05e2005c1650f5500260bd8000800b142c283870903d9000e003881c80031d9400580130f06109c04580090f020d5c00b874d00061dfc000877d004e0a5c193802d06f21c5c2e482e90b621f8c3c2400180061dfc00980050e7e002c3c18427023e005c3a6800105be1c5c00680410031000e00580150efa000c00e401580121e0400580130f06109c01680150e2d000e00980050e7e002c3c184270116047c00082f505e6000c2be85c9005204ea00cc0ff1165004e005811f00121e0400b874d00261df4013801900360bec17087170efe020c02185470579006e3c280090f02004c3be800b06ae047c00c801b00961c5a00cc00b0032007c38b40158016005c1e08015079200843c2401f85ca0bec022401d87821e1200cc06303b6004c3be80090f02002c1ab801f0efe21641e083c90f0a1d6c17c8019003a1e243bc80b90645007e00082e106c61e141e1875b00ee00760048781025a22ac0244019800207840f1877b10d21e2a009c0130ec60074096809b00121e0400580170e9a000400c80830086150c2da80e903b601dc1b383630f161dfc25f890c803b002c3ad83c900d9004e00580090f02005c3a683e107a6026a006c0190165002e0048781001a0d541a6877f0f06002c16c877c8017002c0048781001a1e1400b874d00261c5c00c85b70a8a16bc1d58297061a0aba009c0090f0200341aa877f069a008a006c00d0f16004c3bd811d00161e143c380170e9a000400e87170032020c2db80370a8a15240f081e70a9e15fc3bc89ab003e00cc098873f08561d8c0e0878302020634231877c803b00343c580130ef6002c3c2878700121e0400b874d000200ac00e81e103ce1de44d5802f02621dac3b180a1020200c417e82f10f121df422e829710de0acc2d9856c8063005c3a68787001a1e2c00080130ef600ac00e81e7135604c43b18101014204d43ad811d00161e143c18191078a02743be402b8f0e0dcc0058785002e1d34385808b00fa02243c1873f0ef200ac05c82fd03a604c43c4889d05e20c643b584710efa246c22e88e70756196200ec787001a1e2c1b980130ef604740058785002e1d34000855d0ab616f42d8854f0af2007c39f802b003a03fc080805f0ec60c94098807703ee1de413a813f08561e0c17282f10efe)) (q (ReplayFast.packedGroup 5 0x5433340018006005400180050042004c000852d0032096446484f70cd619240088640800b194c007865d0cce00143358163005900160078007000a1904505815f0b210016001852d04290006001800b001e1f5c0028013043200bc17f80cd090209fc0b787130002062c3a2400b8006002c19287d7000a003c009802f05e6033424089990ea1002e001801f04ae139c29681a304d6005c00685e30df6002c30e801d00360c0c36e40178006008c00b8013079617544984023801e008a00bc017001e0304011c00d0d91007e00187d705f2004a00bc017001e001434388eb000600140078219004e066a00bc003000a005c0198690802f000c019800f0dd6001c00983cb01821b9c2ca85d3003d0016001801704b214b40028936802f1a9c00180e10a5a0964145829104ba0094001852d04b20a2c14881f501c2085c00b80030a5a0964145825d0522072c01140258122008e08a80bd04761922010c0370005007e1c983ae801f000c1ec8012800b0a4400780910396001200dc41b0cc500460b382230b2616342fc8811002100360068276803300341104017801a1f2a007c50d001b1384001c0030cdd002e2398022800700942fe839d0bfa003c005842d0bfa1134006800f05de002c00c8165002e000a00cc4b50042098c1628030801717f400782ef0be2002c42180a280171fc42fe800f096a002c271800d050e05b41648035068d002e00d85fd0032049c00584eb09c6003412c886b00521c941ca894f11ba23c43b085190c75006e2fe8019024e002c00d8019001a282c0b281ea8033002c2fe84b505de134c2768019003e11bc0a182330459007e16085fc803314a4134826b014d002e006800b02ca13bc308859b09a617f400c88bb13ea282400f8159017a008420140198016059426985fd000e00ac01080bd0031007e308859b0016134c2fe84ab13ea282c0ac82ef12ee11bc155801e805713542fe800d0a52001c13183bd058a119c2728150801b00342fe400f82ca003a001c00b000614544f8800b09de18442c7895d0ce6159c33b401f8962083c28a401982b208a2006c01f001a0564276801913e9003609382c109c6049c29484b5003e13b400c846f09b2134c228844d03aa0034015852111d220c409384b508de134c294844d08a206042c2402b84f209ec29586e10716023c0d8400d801a0f7200fc039003e00aa01cca03073a14a400f88d711c2119c272860080670f6c00980ee805b1444034402984ce14a410a8028802f149c2718017024e136c269844f03fe1b2c234402984a218ec0df897f0601009e13f8008802f10b4093401587b6004e29684e912d2) (ReplayFast.packedGroup 1 0x100060014003400380060024336400384fe000a003c7d70005001624e8002800308bc000800f000e12044758004800f003c32e40058006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18237 : (runProg 6 (evenMask 217) (s18237,get4 s18237 0) p18237).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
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
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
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
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h56 h64 h76 h80 h84 h90 h91 h100 h107 h110 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u3 := (R (R (R (R Z4037 u12 12) u56 56) u76 76) u120 120)
  have u67 := (R (R (R (R Z4038 u12 12) u56 56) u76 76) u120 120)
  have u5 := (R (R (R (R Z4039 u12 12) u56 56) u76 76) u120 120)
  have u69 := (R (R (R (R Z4040 u12 12) u56 56) u76 76) u120 120)
  have u20 := (R (R (R (R (R Z4765 u12 12) u56 56) u76 76) u84 84) u120 120)
  have u26 := (R (R (R (R (R Z4796 u12 12) u56 56) u76 76) u90 90) u120 120)
  have u27 := (R (R (R (R (R Z4810 u12 12) u56 56) u76 76) u91 91) u120 120)
  have u43 := (R (R (R (R (R Z4873 u12 12) u56 56) u76 76) u107 107) u120 120)
  have u53 := (R (R (R (R (R Z4898 u12 12) u56 56) u76 76) u117 117) u120 120)
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u59 := (R u57 (R u43 (R u27 Z3034 27) 43) 57)
  have u61 := (R u62 (R u57 (R u53 Z3129 53) 57) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s18237 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R u71 Z1174 71),(R u62 Z2362 62),Z3823⟩,⟨(R u7 Z338 7),Z1641,Z2646,Z5006⟩,⟨Z653,(R u100 Z1866 100),(R u62 Z3191 62),(R (R Z5850 u56 56) u120 120)⟩,⟨(R (R Z966 u67 67) u84 84),(R u100 Z2057 100),Z3475,(R Z7591 u28 28)⟩⟩,⟨⟨(R u1 Z41 1),(R (R Z1282 u90 90) u91 91),Z2454,Z3875⟩,⟨(R u1 Z392 1),(R u65 Z1698 65),(R (R Z2714 u84 84) u120 120),Z5271⟩,⟨(R u7 Z716 7),(R (R Z1922 u69 69) u117 117),(R u127 (R Z3260 u125 125) 127),(R Z6886 u80 80)⟩,⟨(R u53 Z1032 53),(R u121 Z2128 121),Z3613,(R u53 Z1032 53)⟩⟩,⟨⟨Z141,Z1484,(R u57 Z2509 57),(R (R (R (R Z4781 u12 12) u56 56) u76 76) u120 120)⟩,⟨(R u26 Z459 26),(R u100 Z1750 100),(R (R Z2850 u56 56) u63 63),(R (R Z5635 u56 56) u120 120)⟩,⟨Z811,Z1963,Z3341,(R Z6999 u28 28)⟩,⟨Z1105,(R u43 Z2194 43),Z3665,Z1105⟩⟩,⟨⟨(R Z296 u69 69),Z1555,(R Z2582 u58 58),(R (R Z4877 u12 12) u76 76)⟩,⟨Z599,(R u100 Z1849 100),(R u126 (R u121 Z2992 121) 126),Z5761⟩,⟨(R u20 Z877 20),(R u71 Z2007 71),Z3388,(R Z7310 u28 28)⟩,⟨(R u7 Z1137 7),Z2310,Z3739,(R u7 Z1137 7)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u20 Z1187 20),(R u62 Z2368 62),Z3835⟩,⟨(R u7 Z342 7),Z1654,Z2658,Z5029⟩,⟨Z683,(R u100 Z1870 100),(R u126 Z3203 126),Z6030⟩,⟨(R u20 Z971 20),(R u100 Z2069 100),Z3531,(R Z7595 u28 28)⟩⟩,⟨⟨(R u1 Z45 1),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z2469,Z3881⟩,⟨(R u65 Z415 65),(R u65 Z1704 65),(R (R u53 Z2744 53) u61 61),Z5292⟩,⟨(R u7 Z723 7),Z1928,(R u127 (R u126 Z3294 126) 127),Z6890⟩,⟨Z1060,Z2147,Z3619,Z1060⟩⟩,⟨⟨(R Z268 u5 5),(R Z1495 u125 125),(R u57 Z2522 57),(R (R (R (R Z4823 u12 12) u56 56) u76 76) u120 120)⟩,⟨(R (R Z487 u76 76) u90 90),Z1757,(R (R (R (R u57 (R Z2948 u25 25) 57) u58 58) u59 59) u61 61),(R (R Z5714 u56 56) u120 120)⟩,⟨(R u65 Z843 65),(R Z1976 u110 110),Z3355,Z7091⟩,⟨Z1115,(R u43 Z2207 43),Z3691,Z1115⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u127 Z1588 127),Z2607,(R (R Z4889 u12 12) u76 76)⟩,⟨(R Z625 u5 5),(R u100 Z1853 100),(R u121 Z3046 121),Z5768⟩,⟨Z897,(R u71 Z2016 71),Z3415,(R (R Z7451 u28 28) u80 80)⟩,⟨(R u7 Z1145 7),Z2332,Z3759,(R u7 Z1145 7)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1222,Z2429,Z3859⟩,⟨(R u71 Z363 71),(R Z1658 u80 80),Z2665,(R (R Z5039 u56 56) u120 120)⟩,⟨(R (R Z702 u80 80) u110 110),(R Z1893 u5 5),(R u127 Z3244 127),Z6713⟩,⟨(R u20 Z977 20),Z2083,Z3566,(R Z7752 u28 28)⟩⟩,⟨⟨(R u65 Z65 65),(R (R (R Z1443 u76 76) u90 90) u91 91),Z2486,(R (R Z4745 u12 12) u76 76)⟩,⟨(R u65 Z424 65),(R Z1735 u36 36),(R u62 (R u53 Z2781 53) 62),(R (R Z5310 u56 56) u120 120)⟩,⟨(R u71 Z746 71),Z1937,Z3317,Z6894⟩,⟨(R (R Z1075 u69 69) u117 117),(R Z2162 u58 58),Z3635,(R (R Z1075 u69 69) u117 117)⟩⟩,⟨⟨Z287,(R u126 Z1530 126),(R u121 Z2542 121),(R (R Z4853 u12 12) u76 76)⟩,⟨(R Z491 u90 90),(R (R Z1788 u3 3) u36 36),(R u121 Z2953 121),(R (R Z5729 u56 56) u120 120)⟩,⟨(R u65 Z851 65),(R u7 Z1986 7),Z3375,(R Z7129 u28 28)⟩,⟨Z1124,(R u43 Z2248 43),Z3708,Z1124⟩⟩,⟨⟨(R u71 Z330 71),(R Z1600 u91 91),Z2612,Z4926⟩,⟨Z632,(R u100 Z1857 100),(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),(R (R Z5786 u56 56) u120 120)⟩,⟨(R (R Z914 u84 84) u90 90),(R u71 Z2022 71),Z3443,(R Z7524 u28 28)⟩,⟨(R u71 Z1158 71),(R (R Z2344 u110 110) u125 125),Z3778,(R u71 Z1158 71)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z1233 u84 84) u120 120),(R u127 Z2437 127),Z3866⟩,⟨(R u71 Z370 71),(R u1 Z1668 1),(R u20 Z2681 20),Z5261⟩,⟨(R u7 Z707 7),Z1908,(R u127 Z3256 127),(R Z6829 u28 28)⟩,⟨(R u20 Z986 20),(R u121 Z2115 121),Z3572,(R Z7768 u28 28)⟩⟩,⟨⟨(R u65 Z69 65),(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R Z2503 u80 80) u110 110),(R (R Z4774 u12 12) u76 76)⟩,⟨(R u65 Z431 65),Z1743,(R u126 Z2818 126),Z5570⟩,⟨(R Z779 u12 12),Z1951,Z3323,Z6898⟩,⟨Z1088,(R Z2185 u110 110),Z3645,Z1088⟩⟩,⟨⟨Z292,(R u126 Z1542 126),Z2563,(R (R Z4862 u12 12) u76 76)⟩,⟨(R (R (R Z540 u67 67) u76 76) u91 91),(R u100 Z1845 100),(R u121 Z2961 121),Z5736⟩,⟨Z864,(R u7 Z1993 7),Z3382,Z7211⟩,⟨Z1128,(R u100 Z2282 100),Z3727,Z1128⟩⟩,⟨⟨Z334,Z1633,Z2623,(R (R Z4934 u56 56) u120 120)⟩,⟨(R Z647 u69 69),(R u100 Z1861 100),Z3118,(R (R Z5825 u56 56) u120 120)⟩,⟨(R u27 (R u20 Z919 20) 27),(R Z2052 u36 36),Z3469,(R Z7578 u28 28)⟩,⟨(R u71 Z1167 71),(R u62 Z2354 62),Z3801,(R u71 Z1167 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u71 Z1175 71),(R u62 Z2364 62),Z3824⟩,⟨(R u7 Z339 7),Z1643,Z2649,(R (R Z5009 u56 56) u120 120)⟩,⟨Z654,(R u100 Z1867 100),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R Z5854 u56 56) u120 120)⟩,⟨(R (R (R Z967 u67 67) u84 84) u91 91),Z2058,Z3517,(R Z7592 u28 28)⟩⟩,⟨⟨(R u1 Z42 1),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),Z2459,Z3876⟩,⟨(R u1 Z396 1),(R u65 Z1700 65),(R u53 Z2735 53),(R (R Z5274 u56 56) u120 120)⟩,⟨(R u7 Z719 7),(R (R Z1923 u69 69) u117 117),(R u127 (R Z3261 u125 125) 127),Z6887⟩,⟨(R Z1044 u5 5),(R Z2131 u107 107),Z3614,(R Z1044 u5 5)⟩⟩,⟨⟨(R (R (R Z163 u3 3) u12 12) u36 36),Z1485,(R u57 (R u53 Z2512 53) 57),(R (R Z4782 u12 12) u76 76)⟩,⟨(R Z462 u12 12),(R u100 Z1752 100),(R u127 Z2868 127),Z5636⟩,⟨(R u1 Z817 1),Z1966,Z3351,Z7039⟩,⟨Z1106,(R u43 Z2196 43),Z3677,Z1106⟩⟩,⟨⟨(R u7 Z305 7),Z1581,(R Z2585 u58 58),(R (R (R (R Z4880 u12 12) u56 56) u76 76) u120 120)⟩,⟨(R Z620 u5 5),(R u100 Z1850 100),(R u126 (R u121 Z2996 121) 126),Z5762⟩,⟨(R u26 (R u20 Z879 20) 26),(R u71 Z2010 71),Z3390,(R Z7322 u28 28)⟩,⟨(R u7 Z1139 7),(R Z2316 u61 61),Z3750,(R u7 Z1139 7)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u20 Z1193 20),Z2401,Z3837⟩,⟨(R u7 Z343 7),(R Z1655 u80 80),Z2660,Z5030⟩,⟨Z686,Z1871,(R u126 Z3208 126),(R Z6410 u28 28)⟩,⟨(R u20 Z973 20),Z2071,Z3550,(R Z7596 u28 28)⟩⟩,⟨⟨(R u65 Z62 65),(R u27 Z1358 27),Z2472,(R (R Z4734 u12 12) u76 76)⟩,⟨(R u65 Z418 65),Z1712,Z2772,(R (R Z5295 u56 56) u120 120)⟩,⟨(R u7 Z725 7),Z1931,(R u126 Z3302 126),(R Z6891 u28 28)⟩,⟨(R Z1070 u69 69),Z2151,Z3620,(R Z1070 u69 69)⟩⟩,⟨⟨(R Z269 u5 5),(R Z1496 u125 125),(R u57 (R u53 Z2524 53) 57),(R (R (R (R Z4835 u12 12) u56 56) u76 76) u120 120)⟩,⟨(R Z488 u76 76),Z1758,(R u121 Z2949 121),Z5715⟩,⟨(R u65 Z845 65),Z1977,Z3359,Z7092⟩,⟨Z1118,Z2242,Z3692,Z1118⟩⟩,⟨⟨(R u71 Z320 71),(R u127 Z1589 127),Z2608,(R (R (R (R Z4891 u12 12) u56 56) u76 76) u120 120)⟩,⟨Z628,(R u100 Z1854 100),(R u127 (R u121 Z3055 121) 127),(R (R Z5771 u56 56) u120 120)⟩,⟨Z909,(R u71 Z2018 71),Z3417,(R Z7491 u28 28)⟩,⟨(R u7 Z1146 7),Z2334,Z3763,(R u7 Z1146 7)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1229 u84 84),(R u127 Z2430 127),Z3860⟩,⟨(R u71 Z364 71),Z1659,Z2666,(R (R Z5044 u56 56) u120 120)⟩,⟨(R Z703 u110 110),Z1898,(R u127 Z3245 127),(R Z6738 u28 28)⟩,⟨(R u20 Z980 20),(R u57 (R u43 Z2086 43) 57),Z3568,(R Z7753 u28 28)⟩⟩,⟨⟨(R u65 Z66 65),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),Z2488,(R (R Z4746 u12 12) u76 76)⟩,⟨(R u65 Z427 65),(R Z1736 u36 36),(R u62 Z2790 62),(R (R Z5548 u56 56) u120 120)⟩,⟨(R u71 Z748 71),Z1940,Z3318,Z6895⟩,⟨Z1076,Z2166,Z3641,Z1076⟩⟩,⟨⟨Z288,(R u126 Z1535 126),(R u121 Z2547 121),(R (R (R (R Z4856 u12 12) u56 56) u76 76) u120 120)⟩,⟨(R (R Z492 u76 76) u90 90),(R u100 Z1792 100),(R u121 Z2955 121),Z5730⟩,⟨(R u65 Z854 65),(R u7 Z1987 7),Z3376,Z7158⟩,⟨Z1125,Z2254,Z3713,Z1125⟩⟩,⟨⟨(R u71 Z331 71),Z1606,Z2613,Z4927⟩,⟨Z635,(R u100 Z1858 100),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),Z5817⟩,⟨(R Z915 u90 90),(R u71 Z2023 71),Z3445,(R Z7529 u28 28)⟩,⟨(R u71 Z1161 71),(R (R Z2345 u110 110) u125 125),Z3780,(R u71 Z1161 71)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1234 u84 84) u120 120),(R u127 Z2441 127),Z3868⟩,⟨(R Z386 u80 80),(R u1 Z1672 1),(R u100 Z2695 100),Z5262⟩,⟨(R u7 Z710 7),(R Z1919 u69 69),(R u127 Z3257 127),(R Z6846 u28 28)⟩,⟨(R u20 Z989 20),(R u121 Z2117 121),Z3589,(R u20 Z989 20)⟩⟩,⟨⟨(R u65 Z70 65),(R (R (R Z1470 u25 25) u30 30) u61 61),(R (R Z2504 u80 80) u110 110),(R (R Z4776 u12 12) u76 76)⟩,⟨Z436,Z1744,(R (R Z2821 u117 117) u120 120),Z5600⟩,⟨(R Z780 u12 12),Z1954,Z3326,Z6899⟩,⟨(R Z1098 u30 30),Z2186,Z3651,(R Z1098 u30 30)⟩⟩,⟨⟨Z293,(R u126 Z1546 126),Z2572,(R (R Z4863 u12 12) u76 76)⟩,⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R u100 Z1846 100),(R u121 Z2962 121),(R (R Z5740 u56 56) u120 120)⟩,⟨(R u26 Z869 26),(R u7 Z1995 7),Z3384,(R Z7217 u28 28)⟩,⟨Z1129,(R u100 Z2285 100),Z3733,Z1129⟩⟩,⟨⟨(R u7 Z335 7),Z1634,Z2632,Z5002⟩,⟨(R Z649 u69 69),(R u100 Z1862 100),Z3119,(R (R Z5835 u56 56) u120 120)⟩,⟨(R u27 (R u20 Z926 20) 27),(R (R Z2053 u36 36) u56 56),Z3470,(R Z7588 u28 28)⟩,⟨(R u71 Z1169 71),(R u62 Z2356 62),Z3803,(R u71 Z1169 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z1182,(R u62 Z2365 62),Z3830⟩,⟨(R u7 Z340 7),Z1650,Z2651,Z5013⟩,⟨Z657,(R u100 Z1868 100),(R u126 Z3200 126),(R (R Z5860 u56 56) u120 120)⟩,⟨(R (R (R Z968 u67 67) u84 84) u91 91),(R u100 Z2061 100),Z3519,(R Z7593 u28 28)⟩⟩,⟨⟨(R u1 Z43 1),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),Z2461,Z3878⟩,⟨(R u1 Z398 1),(R u65 Z1701 65),(R (R u53 Z2740 53) u61 61),(R (R Z5289 u56 56) u120 120)⟩,⟨(R u7 Z720 7),Z1924,(R u127 (R u126 Z3291 126) 127),Z6888⟩,⟨Z1051,Z2136,Z3615,Z1051⟩⟩,⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),Z1487,(R u57 Z2516 57),(R (R Z4815 u12 12) u76 76)⟩,⟨Z473,Z1755,(R u127 Z2869 127),Z5709⟩,⟨(R u1 Z823 1),(R Z1971 u110 110),Z3352,(R Z7085 u28 28)⟩,⟨Z1108,(R u43 Z2198 43),Z3689,Z1108⟩⟩,⟨⟨(R u7 Z314 7),Z1582,Z2602,(R (R Z4881 u12 12) u76 76)⟩,⟨(R Z621 u5 5),(R u100 Z1851 100),(R u126 (R u121 Z2997 121) 126),(R (R Z5765 u56 56) u120 120)⟩,⟨(R u26 Z881 26),(R u71 Z2012 71),Z3412,(R (R Z7413 u28 28) u80 80)⟩,⟨(R u7 Z1141 7),(R Z2318 u61 61),Z3756,(R u7 Z1141 7)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1206 u56 56),(R u43 Z2402 43),Z3854⟩,⟨(R u7 Z344 7),(R Z1656 u80 80),Z2662,(R (R Z5033 u56 56) u120 120)⟩,⟨Z695,(R u53 Z1874 53),(R u126 (R (R Z3210 u110 110) u125 125) 126),(R Z6554 u28 28)⟩,⟨(R u20 Z974 20),(R u100 Z2074 100),Z3563,(R Z7695 u28 28)⟩⟩,⟨⟨(R u65 Z63 65),(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59),(R Z2475 u64 64),(R (R Z4741 u12 12) u76 76)⟩,⟨(R u65 Z421 65),Z1729,(R u62 (R u53 Z2777 53) 62),Z5296⟩,⟨(R u71 Z742 71),Z1935,(R u126 Z3303 126),Z6892⟩,⟨(R (R Z1072 u69 69) u117 117),(R Z2157 u58 58),Z3632,(R (R Z1072 u69 69) u117 117)⟩⟩,⟨⟨(R Z270 u5 5),(R Z1497 u125 125),(R u121 Z2535 121),(R (R Z4851 u12 12) u76 76)⟩,⟨(R (R Z489 u76 76) u90 90),Z1763,(R u121 Z2951 121),Z5725⟩,⟨(R u65 Z847 65),(R u7 Z1981 7),Z3372,(R Z7097 u28 28)⟩,⟨Z1121,(R u43 Z2243 43),Z3696,Z1121⟩⟩,⟨⟨(R u71 Z321 71),(R u127 Z1594 127),Z2610,(R (R (R (R Z4895 u12 12) u56 56) u76 76) u120 120)⟩,⟨Z629,(R u100 Z1855 100),Z3071,Z5772⟩,⟨(R (R Z911 u84 84) u90 90),(R u71 Z2019 71),Z3420,Z7497⟩,⟨(R u7 Z1148 7),Z2336,Z3775,(R u7 Z1148 7)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z1230 u84 84) u120 120),Z2431,Z3861⟩,⟨(R u71 Z366 71),(R u1 Z1663 1),Z2668,Z5258⟩,⟨(R (R Z704 u80 80) u110 110),Z1899,(R u127 Z3247 127),(R Z6796 u28 28)⟩,⟨(R u20 Z982 20),(R u57 Z2089 57),Z3569,(R Z7761 u28 28)⟩⟩,⟨⟨(R u65 Z67 65),Z1447,(R Z2501 u110 110),(R (R (R (R Z4748 u12 12) u56 56) u76 76) u120 120)⟩,⟨(R u65 Z428 65),(R Z1738 u36 36),(R u126 Z2815 126),Z5549⟩,⟨(R u71 Z749 71),Z1945,Z3319,Z6896⟩,⟨Z1079,Z2177,Z3642,Z1079⟩⟩,⟨⟨Z289,(R u126 Z1536 126),(R u121 Z2548 121),(R (R Z4857 u12 12) u76 76)⟩,⟨(R u43 Z506 43),(R u100 Z1797 100),(R u121 Z2956 121),Z5732⟩,⟨(R u65 Z856 65),(R u7 Z1990 7),Z3378,Z7168⟩,⟨Z1126,(R (R Z2268 u12 12) u36 36),Z3715,Z1126⟩⟩,⟨⟨(R u71 Z332 71),Z1614,Z2619,Z4929⟩,⟨Z637,(R u100 Z1859 100),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z5820 u56 56) u120 120)⟩,⟨(R (R Z916 u84 84) u90 90),Z2024,Z3446,Z7535⟩,⟨(R u71 Z1163 71),(R (R Z2346 u110 110) u125 125),Z3782,(R u71 Z1163 71)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u121 Z1279 121),(R u127 Z2443 127),Z3873⟩,⟨Z387,(R u65 Z1689 65),(R u100 Z2700 100),(R (R Z5265 u56 56) u120 120)⟩,⟨(R u7 Z713 7),(R (R Z1920 u69 69) u117 117),(R u127 (R Z3258 u125 125) 127),Z6884⟩,⟨Z1023,(R u121 Z2119 121),Z3591,Z1023⟩⟩,⟨⟨(R u65 Z71 65),(R (R (R Z1472 u25 25) u30 30) u61 61),(R (R Z2506 u80 80) u110 110),(R (R Z4777 u12 12) u76 76)⟩,⟨Z440,Z1746,Z2825,(R (R Z5614 u56 56) u120 120)⟩,⟨Z782,Z1957,Z3328,Z6900⟩,⟨(R Z1101 u30 30),(R Z2187 u110 110),Z3661,(R Z1101 u30 30)⟩⟩,⟨⟨(R Z294 u69 69),Z1553,Z2576,(R (R (R (R Z4865 u12 12) u56 56) u76 76) u120 120)⟩,⟨(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107),(R u100 Z1847 100),(R u121 Z2963 121),(R (R Z5744 u56 56) u120 120)⟩,⟨(R u26 Z873 26),(R u7 Z1996 7),Z3385,(R Z7253 u28 28)⟩,⟨(R u7 Z1132 7),(R (R Z2291 u76 76) u107 107),Z3735,(R u7 Z1132 7)⟩⟩,⟨⟨(R u7 Z336 7),Z1637,Z2642,Z5004⟩,⟨(R Z651 u69 69),(R u100 Z1863 100),Z3120,(R (R Z5840 u56 56) u120 120)⟩,⟨Z956,(R (R Z2055 u36 36) u56 56),Z3471,(R Z7589 u28 28)⟩,⟨(R u71 Z1171 71),(R u62 Z2358 62),Z3805,(R u71 Z1171 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z1184,(R u62 Z2367 62),Z3833⟩,⟨(R u7 Z341 7),(R Z1653 u80 80),Z2656,(R (R Z5018 u56 56) u120 120)⟩,⟨Z663,(R u100 Z1869 100),(R u126 Z3201 126),(R (R Z5866 u56 56) u120 120)⟩,⟨(R (R Z969 u67 67) u91 91),(R u100 Z2067 100),Z3524,(R Z7594 u28 28)⟩⟩,⟨⟨(R u1 Z44 1),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),Z2463,Z3879⟩,⟨(R u1 Z405 1),(R u65 Z1703 65),(R (R u53 Z2741 53) u61 61),Z5290⟩,⟨(R u7 Z722 7),Z1925,(R u127 (R u126 Z3293 126) 127),Z6889⟩,⟨Z1054,Z2140,Z3616,Z1054⟩⟩,⟨⟨Z247,Z1490,(R u57 (R u53 Z2518 53) 57),(R (R Z4818 u12 12) u76 76)⟩,⟨Z484,Z1756,(R (R Z2874 u117 117) u120 120),Z5710⟩,⟨(R u65 Z840 65),(R Z1975 u110 110),Z3353,Z7088⟩,⟨Z1114,(R u43 Z2204 43),Z3690,Z1114⟩⟩,⟨⟨(R u7 Z316 7),(R u127 Z1583 127),Z2605,(R (R (R (R Z4886 u12 12) u56 56) u76 76) u120 120)⟩,⟨(R Z623 u5 5),(R u100 Z1852 100),(R u127 (R u121 Z3045 121) 127),Z5766⟩,⟨(R u26 Z882 26),(R u71 Z2013 71),Z3413,(R Z7418 u80 80)⟩,⟨(R u7 Z1143 7),(R Z2320 u61 61),Z3757,(R u7 Z1143 7)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1210,(R Z2425 u63 63),Z3858⟩,⟨(R u71 Z361 71),(R Z1657 u80 80),Z2664,Z5036⟩,⟨(R (R Z701 u80 80) u110 110),(R u53 Z1879 53),(R u127 Z3243 127),(R Z6562 u28 28)⟩,⟨(R u20 Z976 20),(R Z2080 u120 120),Z3564,(R Z7737 u28 28)⟩⟩,⟨⟨(R u65 Z64 65),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),Z2485,(R (R Z4744 u12 12) u76 76)⟩,⟨(R u65 Z422 65),(R Z1734 u36 36),(R u62 (R u53 Z2780 53) 62),(R (R Z5300 u56 56) u120 120)⟩,⟨(R u71 Z745 71),Z1936,(R u126 Z3306 126),Z6893⟩,⟨(R (R Z1073 u69 69) u117 117),(R Z2159 u58 58),Z3633,(R (R Z1073 u69 69) u117 117)⟩⟩,⟨⟨(R Z271 u5 5),(R Z1498 u125 125),(R u121 Z2541 121),(R (R Z4852 u12 12) u76 76)⟩,⟨(R (R Z490 u76 76) u90 90),Z1765,(R u121 Z2952 121),Z5726⟩,⟨(R u65 Z849 65),(R u7 Z1984 7),Z3373,Z7124⟩,⟨Z1123,(R u43 Z2245 43),Z3707,Z1123⟩⟩,⟨⟨(R u71 Z322 71),(R u127 Z1595 127),Z2611,(R (R (R (R Z4901 u12 12) u56 56) u76 76) u120 120)⟩,⟨Z631,(R u100 Z1856 100),(R (R (R Z3092 u58 58) u59 59) u64 64),(R (R Z5776 u56 56) u120 120)⟩,⟨(R (R Z912 u84 84) u90 90),(R u71 Z2021 71),Z3441,(R Z7512 u28 28)⟩,⟨(R u7 Z1149 7),(R (R Z2342 u110 110) u125 125),Z3776,(R u7 Z1149 7)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z1231 u84 84) u120 120),(R u127 Z2435 127),Z3864⟩,⟨(R u71 Z367 71),(R u1 Z1666 1),(R u20 Z2670 20),Z5260⟩,⟨Z705,Z1902,(R u127 Z3254 127),(R Z6808 u28 28)⟩,⟨(R u20 Z983 20),(R u57 (R u43 Z2095 43) 57),Z3570,(R Z7766 u28 28)⟩⟩,⟨⟨(R u65 Z68 65),Z1461,(R (R Z2502 u80 80) u110 110),(R (R Z4749 u12 12) u76 76)⟩,⟨(R u65 Z430 65),(R u100 Z1740 100),(R u126 Z2816 126),(R (R Z5569 u56 56) u120 120)⟩,⟨(R u71 Z751 71),Z1949,Z3321,Z6897⟩,⟨Z1082,(R Z2183 u110 110),Z3644,Z1082⟩⟩,⟨⟨Z291,(R u126 Z1541 126),Z2560,(R (R Z4860 u12 12) u76 76)⟩,⟨(R u43 (R u27 Z509 27) 43),(R (R Z1817 u67 67) u107 107),(R u121 Z2957 121),(R (R Z5735 u56 56) u120 120)⟩,⟨Z859,(R u7 Z1992 7),Z3380,(R Z7205 u28 28)⟩,⟨Z1127,(R u100 Z2279 100),Z3726,Z1127⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R (R Z1628 u28 28) u30 30) u64 64),Z2620,Z4932⟩,⟨(R Z646 u69 69),(R u100 Z1860 100),Z3107,Z5821⟩,⟨Z917,Z2030,Z3449,(R Z7568 u28 28)⟩,⟨(R u71 Z1165 71),(R u62 Z2351 62),Z3783,(R u71 Z1165 71)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u121 Z1280 121),(R Z2449 u107 107),Z3874⟩,⟨(R u1 Z389 1),(R u65 Z1692 65),(R u100 Z2706 100),Z5266⟩,⟨(R u7 Z714 7),(R (R Z1921 u69 69) u117 117),(R u127 (R Z3259 u125 125) 127),Z6885⟩,⟨(R u53 Z1030 53),(R u121 Z2126 121),Z3593,(R u53 Z1030 53)⟩⟩,⟨⟨Z87,Z1475,Z2507,(R (R Z4778 u12 12) u76 76)⟩,⟨(R u26 Z446 26),(R u100 Z1749 100),(R u53 Z2838 53),Z5615⟩,⟨(R Z783 u12 12),Z1960,Z3333,(R Z6961 u28 28)⟩,⟨Z1103,(R Z2188 u110 110),Z3663,Z1103⟩⟩,⟨⟨(R Z295 u69 69),(R u27 Z1554 27),(R Z2581 u58 58),(R (R Z4876 u12 12) u76 76)⟩,⟨(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107),(R u100 Z1848 100),(R (R u121 Z2964 121) u125 125),Z5745⟩,⟨(R u26 (R u20 Z875 20) 26),(R u7 Z1997 7),Z3386,(R Z7255 u28 28)⟩,⟨(R u7 Z1135 7),Z2295,Z3737,(R u7 Z1135 7)⟩⟩,⟨⟨(R u7 Z337 7),Z1639,Z2645,Z5005⟩,⟨Z652,(R u100 Z1864 100),Z3121,(R (R Z5844 u56 56) u120 120)⟩,⟨(R (R (R Z964 u67 67) u84 84) u91 91),(R (R Z2056 u36 36) u56 56),Z3472,(R Z7590 u28 28)⟩,⟨(R u71 Z1172 71),(R u62 Z2360 62),Z3806,(R u71 Z1172 71)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18237 ok18237)
