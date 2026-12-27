import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s30616 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1105972) (lf 155653) (lf 155653)) (node (lf 55528357437477) (lf 117655261069364) (lf 55528357437477) (lf 55528357437477)) (node (lf 42336231399437) (lf 675616914483101708) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449960551) (lf 127555160834096) (lf 7449960551) (lf 7449960551))) (node (node (lf 1187975) (lf 83566373699608) (lf 1187975) (lf 1187975)) (node (lf 97318390292621) (lf 119860458373196) (lf 97318390292621) (lf 97318390292621)) (node (lf 14295916739) (lf 122055186694156) (lf 14295916739) (lf 14295916739)) (node (lf 2040033) (lf 130855440597066) (lf 2040033) (lf 2040033))) (node (node (lf 116558702772373) (lf 117658213859356) (lf 116558702772373) (lf 116558702772373)) (node (lf 105015642841255) (lf 9150611993433217990732) (lf 105015642841255) (lf 105015642841255)) (node (lf 123710025195679) (lf 8781695096670051434518) (lf 123710025195679) (lf 123710025195679)) (lf 3309873)) (node (node (lf 15944730714125) (lf 123152819290152) (lf 15944730714125) (lf 15944730714125)) (node (lf 55531042086981) (lf 6051252706886319079432) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805324288199) (lf 855785095276511268) (lf 135805324288199) (lf 135805324288199)) (lf 3457381))) (node (node (node (lf 872488965) (lf 13422362631) (lf 872488965) (lf 872488965)) (node (lf 127005875298467) (lf 116560447045686) (lf 127005875298467) (lf 127005875298467)) (node (lf 6376005711) (lf 828750301761896460) (lf 6376005711) (lf 6376005711)) (node (lf 1657386792661942320) (lf 936857586492899398) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 2214731785) (lf 119856968712216) (lf 2214731785) (lf 2214731785)) (node (lf 4228243495) (lf 123159664394326) (lf 4228243495) (lf 4228243495)) (node (lf 14295908500) (lf 7674566191972782178324) (lf 14295908500) (lf 14295908500)) (lf 3227913)) (node (node (lf 118209782210711) (lf 8265105201110486532124) (lf 118209782210711) (lf 118209782210711)) (node (lf 136351858475160) (lf 981902374027870294) (lf 136351858475160) (lf 136351858475160)) (node (lf 15101321425) (lf 1044919782925172762) (lf 15101321425) (lf 15101321425)) (lf 3350935)) (node (node (lf 2080595991) (lf 116559775957036) (lf 2080595991) (lf 2080595991)) (node (lf 127008023044291) (lf 7010510420318724866056) (lf 127008023044291) (lf 127008023044291)) (node (lf 57731273498697) (lf 96768163708966) (lf 57731273498697) (lf 57731273498697)) (lf 3441009))) (node (node (node (lf 1368199) (lf 15301640199) (lf 1368199) (lf 1368199)) (node (lf 57727649128457) (lf 116560715481146) (lf 57727649128457) (lf 57727649128457)) (node (lf 16040845519) (lf 8191102043237306908684) (lf 16040845519) (lf 16040845519)) (node (lf 2023543) (lf 1044939574134472766) (lf 2023543) (lf 2023543))) (node (node (lf 7674638256168252833928) (lf 8412670144302153367576) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 62125695672337) (lf 136354475212896) (lf 62125695672337) (lf 62125695672337)) (node (lf 1108003719927611542) (lf 122055723565076) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3227927)) (node (node (lf 101715094462613) (lf 12482723880) (lf 101715094462613) (lf 101715094462613)) (node (lf 483357) (lf 1117018059967430756) (lf 483357) (lf 483357)) (node (lf 15772475619) (lf 96767761055776) (lf 15772475619) (lf 15772475619)) (lf 3457357)) (node (node (lf 53328528777241) (lf 963872580610506804) (lf 53328528777241) (lf 53328528777241)) (node (lf 57729796874249) (lf 936849886690279432) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129453998121) (lf 130853024677926) (lf 62129453998121) (lf 62129453998121)) (lf 3187075))) (node (node (node (lf 1155085) (lf 1117009264881107028) (lf 1155085) (lf 1155085)) (node (lf 129205167055019) (lf 981886980865081402) (lf 129205167055019) (lf 129205167055019)) (node (lf 123709085556937) (lf 12349177868) (lf 123709085556937) (lf 123709085556937)) (node (lf 16577650871) (lf 14898937924) (lf 16577650871) (lf 16577650871))) (node (node (lf 29138736029715) (lf 8412490002516081475612) (lf 29138736029715) (lf 29138736029715)) (node (lf 837769598262853778) (lf 8043744296414825070664) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 122060489179290) (lf 891813891356016662) (lf 122060489179290) (lf 122060489179290)) (lf 3162407)) (node (node (lf 85232590831888008332066826) (lf 954873077803057192) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015575691422) (lf 5682263782215928414216) (lf 105015575691422) (lf 105015575691422)) (node (lf 1892455) (lf 122056528871456) (lf 1892455) (lf 1892455)) (lf 3391835)) (node (node (lf 2617548835) (lf 981894675969933364) (lf 2617548835) (lf 2617548835)) (node (lf 120410416455883) (lf 114358336749576) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407411962059) (lf 999900284157935664) (lf 131407411962059) (lf 131407411962059)) (lf 1116976279532273688)))) (node (node (node (node (lf 548875) (lf 12214255623) (lf 548875) (lf 548875)) (node (lf 125905692565667) (lf 1053965465221333044) (lf 125905692565667) (lf 125905692565667)) (node (lf 1495237412451287052) (lf 6125012663782550487052) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 131407411994799) (lf 891817192172601406) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1302663) (lf 94568200896536) (lf 1302663) (lf 1302663)) (node (lf 96768634470564) (lf 128656551526476) (lf 96768634470564) (lf 96768634470564)) (node (lf 14430134419) (lf 82473304375316) (lf 14430134419) (lf 14430134419)) (node (lf 3195139) (lf 130855843250256) (lf 3195139) (lf 3195139))) (node (node (lf 84023517438318590189256710) (lf 126454307012636) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 135802505322663) (lf 8043744303011894837332) (lf 135802505322663) (lf 135802505322663)) (node (lf 122610245099679) (lf 7305631313796454940698) (lf 122610245099679) (lf 122610245099679)) (lf 3473717)) (node (node (lf 88521223397517) (lf 126451354222632) (lf 88521223397517) (lf 88521223397517)) (node (lf 56630687899719) (lf 7674566185375712411656) (lf 56630687899719) (lf 56630687899719)) (node (lf 127008828350631) (lf 104464611000356) (lf 127008828350631) (lf 127008828350631)) (lf 3408231))) (node (node (node (lf 1409392645) (lf 13691314252) (lf 1409392645) (lf 1409392645)) (node (lf 1035927981061849222) (lf 125356540198966) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6375989319) (lf 7453205258689818394636) (lf 6375989319) (lf 6375989319)) (node (lf 974899) (lf 1071965575314260038) (lf 974899) (lf 974899))) (node (node (lf 5436088337) (lf 128653061865496) (lf 5436088337) (lf 5436088337)) (node (lf 11879702695) (lf 14362214486) (lf 11879702695) (lf 11879702695)) (node (lf 47834326425623) (lf 12349243412) (lf 47834326425623) (lf 47834326425623)) (lf 3244301)) (node (node (lf 7896026205551489900678) (lf 1026915279751708712) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4228341803) (lf 9150593984532266614870) (lf 4228341803) (lf 4228341803)) (node (lf 123709957996704) (lf 8191291202118238208026) (lf 123709957996704) (lf 123709957996704)) (lf 3162439)) (node (node (lf 6375858207) (lf 125355869110316) (lf 6375858207) (lf 6375858207)) (node (lf 8486466157489772093574) (lf 8560036922513145774088) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 62129454243881) (lf 12349390886) (lf 62129454243881) (lf 62129454243881)) (lf 3359091))) (node (node (node (lf 79790579942186610048679940) (lf 15704342535) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10920940892388331913224) (lf 125356808634426) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 62127843418185) (lf 93467883945996) (lf 62127843418185) (lf 62127843418185)) (node (lf 8121147447) (lf 8781587032269226901566) (lf 8121147447) (lf 8121147447))) (node (node (lf 1812127763) (lf 8265123213309972791320) (lf 1812127763) (lf 1812127763)) (node (lf 11879694508) (lf 136354743648356) (lf 11879694508) (lf 11879694508)) (node (lf 52232909840411) (lf 5903651740395191353366) (lf 52232909840411) (lf 52232909840411)) (lf 3424537)) (node (node (lf 88520954912905) (lf 13422362664) (lf 88520954912905) (lf 88520954912905)) (node (lf 1423169371576303644) (lf 5460866824533992112136) (lf 1423169371576303644) (lf 1423169371576303644)) (node (lf 15772442787) (lf 999900283084193824) (lf 15772442787) (lf 15772442787)) (lf 3342673)) (node (node (lf 10625756950164884652048) (lf 13690830900) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 114912455614601) (lf 1071957875511640072) (lf 114912455614601) (lf 114912455614601)) (node (lf 136904835915977) (lf 12349423658) (lf 136904835915977) (lf 136904835915977)) (lf 3383707))) (node (node (node (lf 81000834017453136398098442) (lf 1117010364392734806) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1053944579064430763) (lf 112163608428616) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1008921229322191048) (lf 8560145011103226118156) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 206716307161192) (lf 1071984262045827140) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 46731190542357) (lf 1053928081825628188) (lf 46731190542357) (lf 46731190542357)) (node (lf 1499191) (lf 9150611991234194735176) (lf 1499191) (lf 1499191)) (node (lf 6510338139) (lf 1071957876451164182) (lf 6510338139) (lf 6510338139)) (lf 3309863)) (node (node (lf 120407194837147) (lf 954875276826345512) (lf 120407194837147) (lf 120407194837147)) (node (lf 13624729795) (lf 8559955857719852957704) (lf 13624729795) (lf 13624729795)) (node (lf 57731273252903) (lf 6494001601647080685604) (lf 57731273252903) (lf 57731273252903)) (lf 3277151)) (node (node (lf 11208532131) (lf 981896874993221684) (lf 11208532131) (lf 11208532131)) (node (lf 129207314784459) (lf 127552476479496) (lf 129207314784459) (lf 129207314784459)) (node (lf 130857656139946) (lf 104465416306736) (lf 130857656139946) (lf 130857656139946)) (lf 10469212171)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963870384875814966) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125355869642914) (lf 1053968763756265524) (lf 125355869642914) (lf 125355869642914)) (node (lf 114362968260748) (lf 693631312992616460) (lf 114362968260748) (lf 114362968260748)) (node (lf 131407344681134) (lf 1044939579503476798) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 1695903) (lf 1026904284635496472) (lf 1695903) (lf 1695903)) (node (lf 1433647) (lf 119860995244116) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 693635711039127572) (lf 1744981) (lf 1744981)) (node (lf 3350935) (lf 127558247841886) (lf 3350935) (lf 3350935))) (node (node (lf 100615582834835) (lf 8043681221830785957916) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653869361651925142) (lf 8486529211176512684116) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1008928926708908190) (lf 7305676349792728727578) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3408183)) (node (node (lf 87971467575444) (lf 954857684640104492) (lf 87971467575444) (lf 87971467575444)) (node (lf 98531217821735768159698950) (lf 6493992579054663139336) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076870068535266394278) (lf 8191291207615796346916) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3359083))) (node (node (node (lf 4630814725) (lf 14227767307) (lf 4630814725) (lf 4630814725)) (node (lf 22542605918217) (lf 136351656640566) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027448519) (lf 6125057699778824273932) (lf 14027448519) (lf 14027448519)) (node (lf 1666396739890462770) (lf 999913478834339920) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 11879456909) (lf 7822320290746845429784) (lf 11879456909) (lf 11879456909)) (node (lf 12819226795) (lf 126458467762266) (lf 12819226795) (lf 12819226795)) (node (lf 122609976631495) (lf 936830091722784788) (lf 122609976631495) (lf 122609976631495)) (lf 3211535)) (node (node (lf 13745439023113) (lf 125351036878888) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015911211163) (lf 8412724223781565628506) (lf 105015911211163) (lf 105015911211163)) (node (lf 6778806307) (lf 90170691190816) (lf 6778806307) (lf 6778806307)) (lf 3293511)) (node (node (lf 14966595743) (lf 136350985551916) (lf 14966595743) (lf 14966595743)) (node (lf 57729259987013) (lf 792708305771692040) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642341) (lf 936839987327434790) (lf 66528037642341) (lf 66528037642341)) (lf 3252619))) (node (node (node (lf 83572548509830) (lf 917515) (lf 83572548509830) (lf 83572548509830)) (node (lf 90068884532267570048622602) (lf 136351925076026) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 62128917192777) (lf 7010555458514021908492) (lf 62128917192777) (lf 62128917192777)) (node (lf 7986798679) (lf 8781695118660283990078) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161191059) (lf 85765396955164) (lf 14161191059) (lf 14161191059)) (node (lf 3691421747) (lf 15704391786) (lf 3691421747) (lf 3691421747)) (node (lf 1558295504352788506) (lf 7674566193072293806102) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3244315)) (node (node (lf 6789122479188201341064) (lf 14630469672) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 4228309023) (lf 6051162634893771505672) (lf 4228309023) (lf 4228309023)) (node (lf 1603338648727339044) (lf 8191210140623480274976) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3473749)) (node (node (lf 123705863954589) (lf 15033172020) (lf 123705863954589) (lf 123705863954589)) (node (lf 114362699792520) (lf 909801896486141960) (lf 114362699792520) (lf 114362699792520)) (node (lf 128108541542600) (lf 114360618450986) (lf 128108541542600) (lf 128108541542600)) (lf 3506559))) (node (node (node (lf 112711552966797) (lf 1035951068658057312) (lf 112711552966797) (lf 112711552966797)) (node (lf 26941055131685) (lf 123158724870216) (lf 26941055131685) (lf 26941055131685)) (node (lf 1008921229187940496) (lf 7453376395475658784780) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16712130745) (lf 8781587036667273412678) (lf 16712130745) (lf 16712130745))) (node (node (lf 83417800140907063963435012) (lf 8633895967397272535068) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11437512784544503578646) (lf 1053952271484534856) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510338079) (lf 10066886678) (lf 6510338079) (lf 6510338079)) (lf 3195179)) (node (node (lf 120409073901723) (lf 1026932871938015272) (lf 120409073901723) (lf 120409073901723)) (node (lf 15235375299) (lf 8559964864919107715080) (lf 15235375299) (lf 15235375299)) (node (lf 108203214782563847118798886) (lf 8781397866791225835556) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3440993)) (node (node (lf 11476983971) (lf 981901273039798324) (lf 11476983971) (lf 11476983971)) (node (lf 981897982156300482) (lf 828743704692031500) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 62129856929895) (lf 936845484885573680) (lf 62129856929895) (lf 62129856929895)) (lf 327687)))) (node (node (node (node (lf 1335443) (lf 12483354682) (lf 1335443) (lf 1335443)) (node (lf 88858040197222780681601030) (lf 102266795671606) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13960323212) (lf 84671790792716) (lf 13960323212) (lf 13960323212)) (node (lf 62129856716849) (lf 114361557975108) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1140957193) (lf 109961363914776) (lf 1140957193) (lf 1140957193)) (node (lf 7449485359) (lf 128657088397396) (lf 7449485359) (lf 7449485359)) (node (lf 1531270608053633044) (lf 828750302298767380) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3547567)) (node (node (lf 118209782161559) (lf 7896161312436369653788) (lf 118209782161559) (lf 118209782161559)) (node (lf 136901614297241) (lf 1053958868554301524) (lf 136901614297241) (lf 136901614297241)) (node (lf 53332689952801) (lf 101165405077530) (lf 53332689952801) (lf 53332689952801)) (lf 3178813)) (node (node (lf 2214846491) (lf 7822239236948668891180) (lf 2214846491) (lf 2214846491)) (node (lf 118211393167559) (lf 8560027915313891016712) (lf 118211393167559) (lf 118211393167559)) (node (lf 9076870067985174806694) (lf 8560289139485441769508) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3506539))) (node (node (node (lf 319495) (lf 14630838362) (lf 319495) (lf 319495)) (node (lf 57727112241161) (lf 9150548930943806783542) (lf 57727112241161) (lf 57727112241161)) (node (lf 14966972619) (lf 6272640659568023879692) (lf 14966972619) (lf 14966972619)) (node (lf 1859795) (lf 15973417070) (lf 1859795) (lf 1859795))) (node (node (lf 14026940553) (lf 7822338305145354944536) (lf 14026940553) (lf 14026940553)) (node (lf 16040583343) (lf 125359358771296) (lf 16040583343) (lf 16040583343)) (node (lf 122609976533143) (lf 8781541973183208931348) (lf 122609976533143) (lf 122609976533143)) (lf 3326223)) (node (node (lf 1261021641035644936) (lf 12214255656) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 104466155389082) (lf 1035951067114553440) (lf 104466155389082) (lf 104466155389082)) (node (lf 15504023779) (lf 91270202834976) (lf 15504023779) (lf 15504023779)) (lf 3457353)) (node (node (lf 12819095703) (lf 963870381587218484) (lf 12819095703) (lf 12819095703)) (node (lf 57729259986953) (lf 8560081958509419560968) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500738601) (lf 8191291208715307974694) (lf 66527500738601) (lf 66527500738601)) (lf 3449251))) (node (node (node (lf 106507) (lf 1117002667811340360) (lf 106507) (lf 106507)) (node (lf 102815948431523) (lf 8634031091878768312378) (lf 102815948431523) (lf 102815948431523)) (node (lf 101553901350691461298454544) (lf 855785093665898508) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16712130775) (lf 1044946171204288580) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013756563) (lf 774704901304713244) (lf 12013756563) (lf 12013756563)) (node (lf 12282388643) (lf 8633995070778330677320) (lf 12282388643) (lf 12282388643)) (node (lf 122610245001371) (lf 828753600967917590) (lf 122610245001371) (lf 122610245001371)) (lf 3244321)) (node (node (lf 828750302635278472) (lf 15704342568) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 860289795624386718) (lf 630578719186059272) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15571132642) (lf 8191246169420499304480) (lf 15571132642) (lf 15571132642)) (lf 3424599)) (node (node (lf 1008894837821505688) (lf 917556) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 127557309112456) (lf 1044909887320522760) (lf 127557309112456) (lf 127557309112456)) (node (lf 1630363545429098570) (lf 855785096081817648) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 83571943735320))) (node (node (node (lf 918828892453732493) (lf 6346382606463792283672) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 24741897609229) (lf 13422690376) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107619411) (lf 7674755338759085572108) (lf 6107619411) (lf 6107619411)) (node (lf 210014640652382) (lf 8781650087062056714310) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 117108525703317) (lf 8633913981795782049820) (lf 117108525703317) (lf 117108525703317)) (node (lf 105015777091751) (lf 963882477960216652) (lf 105015777091751) (lf 105015777091751)) (node (lf 6376054815) (lf 8191291199919214952470) (lf 6376054815) (lf 6376054815)) (lf 3178801)) (node (node (lf 981886983952621714) (lf 981901273039798312) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 46734412161093) (lf 7010456377123196321800) (lf 46734412161093) (lf 46734412161093)) (node (lf 128108608643239) (lf 7010555471708161441828) (lf 128108608643239) (lf 128108608643239)) (lf 3539297)) (node (node (lf 15235113123) (lf 981902372551442484) (lf 15235113123) (lf 15235113123)) (node (lf 1053962173398212802) (lf 7453151215494289850380) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7584211047) (lf 111062486171696) (lf 7584211047) (lf 7584211047)) (lf 11543085063))))) (node (node (node (node (node (lf 286725) (lf 425995) (lf 286725) (lf 286725)) (node (lf 55528894308389) (lf 1008926169741606964) (lf 55528894308389) (lf 55528894308389)) (node (lf 44535388872717) (lf 7453160222693544607756) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449960527) (lf 130853695766576) (lf 7449960527) (lf 7449960527))) (node (node (lf 1302673) (lf 10200875032) (lf 1302673) (lf 1302673)) (node (lf 95119232770189) (lf 123158993305676) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916691) (lf 8781650055176219508748) (lf 14295916691) (lf 14295916691)) (node (lf 2031840) (lf 8781695125257353756746) (lf 2031840) (lf 2031840))) (node (node (lf 1237015) (lf 119857237147676) (lf 1237015) (lf 1237015)) (node (lf 105015642841239) (lf 1035940071998275660) (lf 105015642841239) (lf 105015642841239)) (node (lf 123710025162959) (lf 828750302701420570) (lf 123710025162959) (lf 123710025162959)) (lf 3375413)) (node (node (lf 18143888187405) (lf 125351842578472) (lf 18143888187405) (lf 18143888187405)) (node (lf 97926090784102505085681668) (lf 6125039683181291503624) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 128108608413863) (lf 12349374500) (lf 128108608413863) (lf 128108608413863)) (lf 3506533))) (node (node (node (lf 1409359877) (lf 13422878792) (lf 1409359877) (lf 1409359877)) (node (lf 127005875364007) (lf 117659958689846) (lf 127005875364007) (lf 127005875364007)) (node (lf 7449747535) (lf 7010483400919983849484) (lf 7449747535) (lf 7449747535)) (node (lf 1657386792259289136) (lf 13289062470) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 3288473609) (lf 123155503644696) (lf 3288473609) (lf 3288473609)) (node (lf 7449468967) (lf 125358687682646) (lf 7449468967) (lf 7449468967)) (node (lf 14295908500) (lf 87970862596116) (lf 14295908500) (lf 14295908500)) (lf 3293449)) (node (node (lf 6715326495144419672198) (lf 8265123215508996046876) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 136351858475160) (lf 9150566962934502342742) (lf 136351858475160) (lf 136351858475160)) (node (lf 123710025113761) (lf 108861986488346) (lf 123710025113761) (lf 123710025113761)) (lf 3547567)) (node (node (lf 4228112411) (lf 117659287601196) (lf 4228112411) (lf 4228112411)) (node (lf 7896134315035445444742) (lf 747672309497905160) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 57731273498665) (lf 8560081975002093977638) (lf 57731273498665) (lf 57731273498665)) (lf 3457393))) (node (node (node (lf 1630343) (lf 15301640203) (lf 1630343) (lf 1630343)) (node (lf 10920940892388331929636) (lf 117660227125306) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1712209) (lf 8560036924712169029644) (lf 1712209) (lf 1712209)) (node (lf 991351) (lf 7674737351848366751806) (lf 991351) (lf 991351))) (node (node (lf 1204243) (lf 954846691403137048) (lf 1204243) (lf 1204243)) (node (lf 62125695639569) (lf 126459138850916) (lf 62125695639569) (lf 62125695639569)) (node (lf 1108007568553853078) (lf 127553281785876) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3277079)) (node (node (lf 88520954929289) (lf 963872580610506792) (lf 88520954929289) (lf 88520954929289)) (node (lf 434221) (lf 9150639029324633423974) (lf 434221) (lf 434221)) (node (lf 15504007363) (lf 8560081971703559094304) (lf 15504007363) (lf 15504007363)) (lf 3490125)) (node (node (lf 53328528744465) (lf 1053944574500094004) (lf 53328528744465) (lf 53328528744465)) (node (lf 12101532530700077023300) (lf 12349145096) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 66527500509225) (lf 8781695105466144456742) (lf 66527500509225) (lf 66527500509225)) (lf 3219847))) (node (node (node (lf 80999653353768227677749252) (lf 981902375571374166) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 129205167022243) (lf 1035930176393625658) (lf 129205167022243) (lf 129205167022243)) (node (lf 114912724066449) (lf 1071957875780075532) (lf 114912724066449) (lf 114912724066449)) (node (lf 1117028512710705334) (lf 15570108484) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 46731190509587) (lf 10469408796) (lf 46731190509587) (lf 46731190509587)) (node (lf 3557187621) (lf 981894677446475848) (lf 3557187621) (lf 3557187621)) (node (lf 120410617757850) (lf 12349259798) (lf 120410617757850) (lf 120410617757850)) (lf 3211559)) (node (node (lf 85232590957989897410068490) (lf 1026930672914726952) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1597507) (lf 5903624711100845686792) (lf 1597507) (lf 1597507)) (node (lf 57731273482311) (lf 127554087092256) (lf 57731273482311) (lf 57731273482311)) (lf 3440987)) (node (node (lf 2886000675) (lf 1053952271081603124) (lf 2886000675) (lf 2886000675)) (node (lf 129206509478091) (lf 8191291192222633558024) (lf 129206509478091) (lf 129206509478091)) (node (lf 131407411765419) (lf 1044936280431722544) (lf 131407411765419) (lf 131407411765419)) (lf 819740903148535836)))) (node (node (node (node (lf 286739) (lf 12214919222) (lf 286739) (lf 286739)) (node (lf 11544076450) (lf 123152819290164) (lf 11544076450) (lf 11544076450)) (node (lf 1495239061920055308) (lf 6272586616372495335436) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 131407344877774) (lf 936853188446388286) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1433735) (lf 7822194189957278826520) (lf 1433735) (lf 1433735)) (node (lf 96768634470540) (lf 13691125836) (lf 96768634470540) (lf 96768634470540)) (node (lf 14698569923) (lf 8559964871516177481748) (lf 14698569923) (lf 14698569923)) (node (lf 3227907) (lf 8560289163674697580624) (lf 3227907) (lf 3227907))) (node (node (lf 84023517546404981246148614) (lf 128653330300956) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135801968320663) (lf 8265105231896812109908) (lf 135801968320663) (lf 135801968320663)) (node (lf 1008928926708973774) (lf 7674566195271317061658) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3506485)) (node (node (lf 86322065875085) (lf 128650377510952) (lf 86322065875085) (lf 86322065875085)) (node (lf 98530627489893313900199942) (lf 87970057289736) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407143297191) (lf 8560145024297365651492) (lf 131407143297191) (lf 131407143297191)) (lf 3424615))) (node (node (node (lf 2483134469) (lf 13690830859) (lf 2483134469) (lf 2483134469)) (node (lf 1035927981531652230) (lf 126456051843126) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7449731143) (lf 7674566187574735667212) (lf 7449731143) (lf 7449731143)) (node (lf 811091) (lf 936859785516154954) (lf 811091) (lf 811091))) (node (node (lf 5436219409) (lf 10201464856) (lf 5436219409) (lf 5436219409)) (node (lf 12819243183) (lf 136353804124246) (lf 12819243183) (lf 12819243183)) (node (lf 52232641372183) (lf 999900282278887444) (lf 52232641372183) (lf 52232641372183)) (lf 3260685)) (node (node (lf 7896026205551422750854) (lf 94565516541992) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 34638576050203) (lf 1035945569556414550) (lf 34638576050203) (lf 34638576050203)) (node (lf 1859683) (lf 8560226083593100328986) (lf 1859683) (lf 1859683)) (lf 3211591)) (node (node (lf 10805829787) (lf 126455380754476) (lf 10805829787) (lf 10805829787)) (node (lf 8486466157489704943750) (lf 8781397851398063046664) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66527500755017) (lf 999900283486847014) (lf 66527500755017) (lf 66527500755017)) (lf 3391859))) (node (node (node (lf 79791760533807327459983364) (lf 15704580202) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1400875) (lf 126456320278586) (lf 1400875) (lf 1400875)) (node (lf 62128917192781) (lf 8191120057635816423436) (lf 62128917192781) (lf 62128917192781)) (node (lf 974951) (lf 122058542137406) (lf 974951) (lf 974951))) (node (node (lf 10134659219) (lf 1008889886931681304) (lf 10134659219) (lf 10134659219)) (node (lf 11879694480) (lf 128658296356966) (lf 11879694480) (lf 11879694480)) (node (lf 1558297154224275530) (lf 7010456384819777716246) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3490073)) (node (node (lf 101715631349909) (lf 13690830888) (lf 101715631349909) (lf 101715631349909)) (node (lf 1564735) (lf 5534653800828964536328) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 1071957877122252832) (lf 1876069) (lf 1876069)) (lf 3375445)) (node (node (lf 10625756950164884619280) (lf 14227767348) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 128106595147913) (lf 855758700554993672) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835899593) (lf 999900283755282474) (lf 136904835899593) (lf 136904835899593)) (lf 3408255))) (node (node (node (lf 95118293082253) (lf 1008926169741606923) (lf 95118293082253) (lf 95118293082253)) (node (lf 1053944578930204834) (lf 116561655005256) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 941365585509941392) (lf 936825693676273676) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 25233924214) (lf 8781560015069509140550) (lf 25233924214) (lf 25233924214))) (node (node (lf 46732801155093) (lf 85769423585308) (lf 46732801155093) (lf 46732801155093)) (node (lf 34638307680279) (lf 8634112164368642523208) (lf 34638307680279) (lf 34638307680279)) (node (lf 53332690001999) (lf 104463671476246) (lf 53332690001999) (lf 53332690001999)) (lf 3457321)) (node (node (lf 102814874558611) (lf 963882476215304232) (lf 102814874558611) (lf 102814874558611)) (node (lf 14161600707) (lf 828744803935240200) (lf 14161600707) (lf 14161600707)) (node (lf 61029808365639) (lf 828753601907441700) (lf 61029808365639) (lf 61029808365639)) (lf 3318163)) (node (node (lf 11476967587) (lf 1008918473160097844) (lf 11476967587) (lf 11476967587)) (node (lf 120410416439491) (lf 130851011411976) (lf 120410416439491) (lf 120410416439491)) (node (lf 130857655943338) (lf 8191210149419573297200) (lf 130857655943338) (lf 130857655943338)) (lf 963856091224653852)))) (node (node (node (node (lf 1204359) (lf 1008906381149601846) (lf 1204359) (lf 1204359)) (node (lf 15302230181) (lf 126451354222644) (lf 15302230181) (lf 15302230181)) (node (lf 114362968260748) (lf 7305604284502109274124) (lf 114362968260748) (lf 114362968260748)) (node (lf 131407076245678) (lf 1071961177267748926) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1695919) (lf 83570400329752) (lf 1695919) (lf 1695919)) (node (lf 3288719403) (lf 123159530176596) (lf 3288719403) (lf 3288719403)) (node (lf 46734814781461) (lf 7305604288900155785236) (lf 46734814781461) (lf 46734814781461)) (node (lf 3449251) (lf 130856782774366) (lf 3449251) (lf 3449251))) (node (node (lf 118207768879251) (lf 8265042150715703230492) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076626847213796245654) (lf 9150611997831264501844) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1008928926440472734) (lf 8191120065332397817882) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3424567)) (node (node (lf 87971467575436) (lf 1053936877918650412) (lf 87971467575436) (lf 87971467575436)) (node (lf 113812943986883) (lf 828752500516749320) (lf 113812943986883) (lf 113812943986883)) (node (lf 8781695141208057757862) (lf 8781587017975575740452) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3391851))) (node (node (node (lf 1105927) (lf 14362402902) (lf 1105927) (lf 1105927)) (node (lf 57727112241189) (lf 7822338321638029361206) (lf 57727112241189) (lf 57727112241189)) (node (lf 14966989007) (lf 7010501415318493364236) (lf 14966989007) (lf 14966989007)) (node (lf 2023651) (lf 1071971072872398928) (lf 2023651) (lf 2023651))) (node (node (lf 14026940557) (lf 8265042148516679974936) (lf 14026940557) (lf 14026940557)) (node (lf 16040452267) (lf 128657491050586) (lf 16040452267) (lf 16040452267)) (node (lf 122609976631447) (lf 9932668948) (lf 122609976631447) (lf 122609976631447)) (lf 3244303)) (node (node (lf 18143619768329) (lf 126450682724392) (lf 18143619768329) (lf 18143619768329)) (node (lf 102816351084699) (lf 1008926170815397978) (lf 102816351084699) (lf 102816351084699)) (node (lf 7181492323) (lf 8560027928508030550048) (lf 7181492323) (lf 7181492323)) (lf 3342663)) (node (node (lf 10671579287) (lf 8043681230626878980140) (lf 10671579287) (lf 10671579287)) (node (lf 40136939708425) (lf 7305703361494888349704) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129454227529) (lf 11140628518) (lf 62129454227529) (lf 62129454227529)) (lf 3375481))) (node (node (node (lf 109960827576454) (lf 16644104312) (lf 109960827576454) (lf 109960827576454)) (node (lf 90068884532267569981440010) (lf 7527172404258653405242) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 62128917192721) (lf 7674638245168773726220) (lf 62128917192721) (lf 62128917192721)) (node (lf 7986798647) (lf 13288128580) (lf 7986798647) (lf 7986798647))) (node (node (lf 10403111059) (lf 10469310492) (lf 10403111059) (lf 10403111059)) (node (lf 3959873587) (lf 136355146301546) (lf 3959873587) (lf 3959873587)) (node (lf 12765570287405265141786) (lf 87970996813846) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3277083)) (node (node (lf 720660063086346376) (lf 15033172008) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 11732412989545260630046) (lf 6124949611188743929864) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1603336999258325028) (lf 10737975328) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3490133)) (node (node (lf 88521223381137) (lf 15301640244) (lf 88521223381137) (lf 88521223381137)) (node (lf 1044949476249747592) (lf 936823494653018120) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 136355080093896) (lf 8191291210914331230250) (lf 136355080093896) (lf 136355080093896)) (lf 3539327))) (node (node (node (lf 94568470151309) (lf 1053965465221333003) (lf 94568470151309) (lf 94568470151309)) (node (lf 3288703019) (lf 125357748158536) (lf 3288703019) (lf 3288703019)) (node (lf 1728595) (lf 108861046964236) (lf 1728595) (lf 1728595)) (node (lf 16712016057) (lf 122059079008326) (lf 16712016057) (lf 16712016057))) (node (node (lf 86321931657363) (lf 102265050841116) (lf 86321931657363) (lf 86321931657363)) (node (lf 11437512780695877238806) (lf 1117002666804641864) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6376087639) (lf 108861718052886) (lf 6376087639) (lf 6376087639)) (lf 3244331)) (node (node (lf 120409073868947) (lf 1053954470104891432) (lf 120409073868947) (lf 120409073868947)) (node (lf 1017928978064261315) (lf 5903651732698609958920) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 108203214755541699262988326) (lf 7010528450110397169700) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3473761)) (node (node (lf 12013854883) (lf 1035944469373550644) (lf 12013854883) (lf 12013854883)) (node (lf 1053955576194228418) (lf 7010429357724455305228) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 7584211051) (lf 11811717168) (lf 7584211051) (lf 7584211051)) (lf 1105960)))) (node (node (node (node (lf 1597587) (lf 12482723851) (lf 1597587) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 837769593765707830) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1695823) (lf 8191048000041778364428) (lf 1695823) (lf 1695823)) (node (lf 62129454063665) (lf 1507396) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 2214731789) (lf 112160387203096) (lf 2214731789) (lf 2214731789)) (node (lf 3154468903) (lf 14227996756) (lf 3154468903) (lf 3154468903)) (node (lf 186922681532436) (lf 7010483405318030360596) (lf 186922681532436) (lf 186922681532436)) (lf 3383707)) (node (node (lf 100615985488019) (lf 8634031075386093895708) (lf 100615985488019) (lf 100615985488019)) (node (lf 12416630936) (lf 9150639019429028773972) (lf 12416630936) (lf 12416630936)) (node (lf 193520556818512) (lf 12349292570) (lf 193520556818512) (lf 193520556818512)) (lf 3309885)) (node (node (lf 2214846487) (lf 102266124582956) (lf 2214846487) (lf 2214846487)) (node (lf 127007486189767) (lf 8781388844198808289288) (lf 127007486189767) (lf 127007486189767)) (node (lf 1908841) (lf 8781695104366632828964) (lf 1908841) (lf 1908841)) (lf 3285391))) (node (node (node (lf 581639) (lf 14630469643) (lf 581639) (lf 581639)) (node (lf 26940786647049) (lf 9150620988537844842550) (lf 26940786647049) (lf 26940786647049)) (node (lf 16040714443) (lf 6494001588452941152268) (lf 16040714443) (lf 16040714443)) (node (lf 1859763) (lf 1071978769453793374) (lf 1859763) (lf 1859763))) (node (node (lf 11879587985) (lf 8265060162915189489688) (lf 11879587985) (lf 11879587985)) (node (lf 1450033) (lf 126458870415456) (lf 1450033) (lf 1450033)) (node (lf 1108007568553951430) (lf 7674755343157132083220) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3227925)) (node (node (lf 1261025489527668744) (lf 954863182198259752) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 102816283967642) (lf 1053965465624068192) (lf 102816283967642) (lf 102816283967642)) (node (lf 15772459235) (lf 8560036935707285307424) (lf 15772459235) (lf 15772459235)) (lf 3195211)) (node (node (lf 14966579351) (lf 100063074762804) (lf 14966579351) (lf 14966579351)) (node (lf 57729796874309) (lf 855785093397463048) (lf 57729796874309) (lf 57729796874309)) (node (lf 57731139051561) (lf 8560226090190170095654) (lf 57731139051561) (lf 57731139051561)) (lf 3473785))) (node (node (node (lf 221195) (lf 981896874993221643) (lf 221195) (lf 221195)) (node (lf 129204227498147) (lf 8412679170193105797178) (lf 129204227498147) (lf 129204227498147)) (node (lf 114912858317001) (lf 101164465553420) (lf 114912858317001) (lf 114912858317001)) (node (lf 16712130743) (lf 13959299140) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161240211) (lf 94568469331996) (lf 14161240211) (lf 14161240211)) (node (lf 12282388627) (lf 9150503904843137646664) (lf 12282388627) (lf 12282388627)) (node (lf 120410684874907) (lf 91269531746326) (lf 120410684874907) (lf 120410684874907)) (lf 3277089)) (node (node (lf 828750302635262088) (lf 917544) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 105015844192430) (lf 7453115184498247565320) (lf 105015844192430) (lf 105015844192430)) (node (lf 127558718603428) (lf 8781541979780278698016) (lf 127558718603428) (lf 127558718603428)) (lf 3473751)) (node (node (lf 1008894837821505680) (lf 16643981364) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1663051) (lf 108860778528776) (lf 1663051) (lf 1663051)) (node (lf 1630363545429098538) (lf 101166881472560) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 837753102634795032))) (node (node (node (lf 112161730035853) (lf 85772107743256) (lf 112161730035853) (lf 112161730035853)) (node (lf 3288703013) (lf 136352864600136) (lf 3288703013) (lf 3288703013)) (node (lf 5839151123) (lf 8191264172823892541452) (lf 5839151123) (lf 5839151123)) (node (lf 210014640652350) (lf 114362765934666) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 85772108734610) (lf 109961632350236) (lf 85772108734610) (lf 85772108734610)) (node (lf 105015777091735) (lf 9150548943038434689100) (lf 105015777091735) (lf 105015777091735)) (node (lf 105784551419033653416149022) (lf 122055857782806) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3211569)) (node (node (lf 1286173) (lf 1026937269984591912) (lf 1286173) (lf 1286173)) (node (lf 55530505183301) (lf 693629113969360904) (lf 55530505183301) (lf 55530505183301)) (node (lf 135805726957799) (lf 96768029491236) (lf 135805726957799) (lf 135805726957799)) (lf 3375461)) (node (node (lf 8338730055520019054755) (lf 1008923970718318644) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1679437) (lf 7674512144379207122956) (lf 1679437) (lf 1679437)) (node (lf 62129856897103) (lf 114361021104176) (lf 62129856897103) (lf 62129856897103)) (lf 11543830572))))) (node (node (node (node (node (lf 548869) (lf 109960223064116) (lf 548869) (lf 548869)) (node (lf 55528894341157) (lf 1053962166686400564) (lf 55528894341157) (lf 55528894341157)) (node (lf 1495239061920104516) (lf 7674521151578461880332) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 7449927759) (lf 8781695110963702595632) (lf 7449927759) (lf 7449927759))) (node (node (lf 1433745) (lf 1026904284635398168) (lf 1433745) (lf 1433745)) (node (lf 97318390243469) (lf 125358016593996) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698602707) (lf 828744804740546580) (lf 14698602707) (lf 14698602707)) (node (lf 3162371) (lf 122059750096976) (lf 3162371) (lf 3162371))) (node (node (lf 47832447000599) (lf 123155772080156) (lf 47832447000599) (lf 47832447000599)) (node (lf 100617327796375) (lf 1053954470507790412) (lf 100617327796375) (lf 100617327796375)) (node (lf 123710025162911) (lf 7010483408616565243930) (lf 123710025162911) (lf 123710025162911)) (lf 3391797)) (node (node (lf 2214830101) (lf 1117018059967332392) (lf 2214830101) (lf 2214830101)) (node (lf 97926681079912863791333380) (lf 6493974564656153624584) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407143526599) (lf 999900283352629284) (lf 131407143526599) (lf 131407143526599)) (lf 3539301))) (node (node (node (lf 2483101701) (lf 13422362635) (lf 2483101701) (lf 2483101701)) (node (lf 819750800901554310) (lf 119858981978166) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5302214727) (lf 720652910756888588) (lf 5302214727) (lf 5302214727)) (node (lf 974947) (lf 999907981276201030) (lf 974947) (lf 974947))) (node (node (lf 5435957257) (lf 125354526933016) (lf 5435957257) (lf 5435957257)) (node (lf 7449600047) (lf 126458199326806) (lf 7449600047) (lf 7449600047)) (node (lf 1745044) (lf 8560009907512451268628) (lf 1745044) (lf 1745044)) (lf 3178765)) (node (node (lf 7895918115861830975622) (lf 1008892085954936860) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16644513944) (lf 8412724221582542372950) (lf 16644513944) (lf 16644513944)) (node (lf 15101321377) (lf 8781541976481743814682) (lf 15101321377) (lf 15101321377)) (lf 3178821)) (node (node (lf 4228112407) (lf 119858310889516) (lf 4228112407) (lf 4228112407)) (node (lf 8486430125394151096454) (lf 7674593206973476683784) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642343) (lf 855785095410728998) (lf 66528037642343) (lf 66528037642343)) (lf 3482023))) (node (node (node (lf 1122313) (lf 15436144742) (lf 1122313) (lf 1122313)) (node (lf 10920940888539839889416) (lf 119859250413626) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 62127843434569) (lf 7010528436916257636364) (lf 62127843434569) (lf 62127843434569)) (node (lf 8121147495) (lf 108864402407486) (lf 8121147495) (lf 8121147495))) (node (node (lf 1543675923) (lf 8043744270026546003992) (lf 1543675923) (lf 1543675923)) (node (lf 11215841098488869093392) (lf 128658162139236) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 9076798001593970114710) (lf 130851816718356) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3293463)) (node (node (lf 101715631349911) (lf 1035930175722176552) (lf 101715631349911) (lf 101715631349911)) (node (lf 434205) (lf 1117019159479058534) (lf 434205) (lf 434205)) (node (lf 15504007331) (lf 891813892027105312) (lf 15504007331) (lf 15504007331)) (lf 3178833)) (node (node (lf 10625473221738958618640) (lf 102262098051124) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 12101532530700077006856) (lf 999900281473581064) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 136904835916005) (lf 7010555475006696325162) (lf 136904835916005) (lf 136904835916005)) (lf 3416479))) (node (node (node (lf 81000833945388945089052676) (lf 1035945571099918422) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 837765199746654370) (lf 1053944574903140410) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 123709085556881) (lf 7453340366678639755276) (lf 123709085556881) (lf 123709085556881)) (node (lf 2039929) (lf 15972810820) (lf 2039929) (lf 2039929))) (node (node (lf 46732801122323) (lf 963856087936040988) (lf 46732801122323) (lf 46732801122323)) (node (lf 3557072917) (lf 8486529204579442917448) (lf 3557072917) (lf 3557072917)) (node (lf 1826911) (lf 999900282413105174) (lf 1826911) (lf 1826911)) (lf 3227943)) (node (node (lf 87421711769747) (lf 109958679560232) (lf 87421711769747) (lf 87421711769747)) (node (lf 4765294659) (lf 7674512142180183867400) (lf 4765294659) (lf 4765294659)) (node (lf 61029942616135) (lf 130852622024736) (lf 61029942616135) (lf 61029942616135)) (lf 3473755)) (node (node (lf 3422871587) (lf 109958679560244) (lf 3422871587) (lf 3422871587)) (node (lf 120410282221763) (lf 8560226073697495678984) (lf 120410282221763) (lf 120410282221763)) (node (lf 129207851638955) (lf 1071957878195994672) (lf 129207851638955) (lf 129207851638955)) (lf 10469212167)))) (node (node (node (node (lf 548883) (lf 12214255627) (lf 548883) (lf 548883)) (node (lf 125355869642914) (lf 125351842578484) (lf 125355869642914) (lf 125355869642914)) (node (lf 114912724082829) (lf 828747003226963980) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407344877742) (lf 12752191550) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1695879) (lf 8412490000317058220056) (lf 1695879) (lf 1695879)) (node (lf 95119165653132) (lf 136353133035596) (lf 95119165653132) (lf 95119165653132)) (node (lf 14698569875) (lf 828747003763834900) (lf 14698569875) (lf 14698569875)) (node (lf 3260675) (lf 8781650092559614853200) (lf 3260675) (lf 3260675))) (node (node (lf 84023517546408279848181766) (lf 10469900316) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 7010591510958326464662) (lf 9150548947436481200212) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8265145767599913156766) (lf 87971265249306) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3522869)) (node (node (lf 88521223348365) (lf 136347495825448) (lf 88521223348365) (lf 88521223348365)) (node (lf 98531217785703672605851654) (lf 8560009900915381501960) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805189808295) (lf 936838887815807012) (lf 135805189808295) (lf 135805189808295)) (lf 3457383))) (node (node (node (lf 4630618117) (lf 14227767303) (lf 4630618117) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 128655075131446) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449862223) (lf 87970325725196) (lf 7449862223) (lf 7449862223)) (node (lf 811059) (lf 13557497930) (lf 811059) (lf 811059))) (node (node (lf 9731940489) (lf 136349643374616) (lf 9731940489) (lf 9731940489)) (node (lf 16040468655) (lf 123159932829786) (lf 16040468655) (lf 16040468655)) (node (lf 12618104422856248672326) (lf 891794094777991188) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3293453)) (node (node (lf 1253401) (lf 426024) (lf 1253401) (lf 1253401)) (node (lf 105015911276715) (lf 9150621006130030886998) (lf 105015911276715) (lf 105015911276715)) (node (lf 6913040483) (lf 122056126218266) (lf 6913040483) (lf 6913040483)) (lf 3227975)) (node (node (lf 10805829783) (lf 128654404042796) (lf 10805829783) (lf 10805829783)) (node (lf 1646665) (lf 828759097586614280) (lf 1646665) (lf 1646665)) (node (lf 66527500754985) (lf 1044936279760633894) (lf 66527500754985) (lf 66527500754985)) (lf 3424627))) (node (node (node (lf 79791760605864921497911300) (lf 15704342539) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 90067113590792198824411146) (lf 128655343566906) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 53331750395921) (lf 8560054939110678544396) (lf 53331750395921) (lf 53331750395921)) (node (lf 974935) (lf 127556100358206) (lf 974935) (lf 974935))) (node (node (lf 10403094675) (lf 1026904285441196056) (lf 10403094675) (lf 10403094675)) (node (lf 11879678096) (lf 15435956326) (lf 11879678096) (lf 11879678096)) (node (lf 1558297154224275482) (lf 828750302432985110) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3522841)) (node (node (lf 101715094446217) (lf 14227767336) (lf 101715094446217) (lf 101715094446217)) (node (lf 4228341815) (lf 5682227753418909384712) (lf 4228341815) (lf 4228341815)) (node (lf 55531981545509) (lf 7305766425083811184672) (lf 55531981545509) (lf 55531981545509)) (lf 3391829)) (node (node (lf 10625756950164750401552) (lf 14362001460) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 128107132035209) (lf 104462731952136) (lf 128107132035209) (lf 128107132035209)) (node (lf 1117020816129425608) (lf 7674737340853250474026) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3441023))) (node (node (node (lf 112710479126669) (lf 1053962166686400523) (lf 112710479126669) (lf 112710479126669)) (node (lf 1053944579064422562) (lf 117661166649416) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1008921229322190992) (lf 9395798028) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 25233924200) (lf 114362497499206) (lf 25233924200) (lf 25233924200))) (node (node (lf 46731190509573) (lf 100066027552796) (lf 46731190509573) (lf 46731190509573)) (node (lf 34638307581975) (lf 1035937872975020104) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510338135) (lf 909809593067536406) (lf 6510338135) (lf 6510338135)) (lf 3522857)) (node (node (lf 120407060603027) (lf 981896874993221672) (lf 120407060603027) (lf 120407060603027)) (node (lf 15235342531) (lf 7674521149379438624776) (lf 15235342531) (lf 15235342531)) (node (lf 61029808136231) (lf 91270471270436) (lf 61029808136231) (lf 61029808136231)) (lf 3375457)) (node (node (lf 12013838499) (lf 112157702848564) (lf 12013838499) (lf 12013838499)) (node (lf 129206509461699) (lf 8560289124092278980616) (lf 129206509461699) (lf 129206509461699)) (node (lf 129207784521898) (lf 8560145030894435418160) (lf 129207784521898) (lf 129207784521898)) (lf 1116978478555529244)))) (node (node (node (node (lf 1335431) (lf 100064618741814) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 128650377510964) (lf 1368103) (lf 1368103)) (node (lf 114362968260748) (lf 7453178237092054122508) (lf 114362968260748) (lf 114362968260748)) (node (lf 62129856913489) (lf 108863999754308) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 927837191354318982) (lf 100065759117336) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3288719399) (lf 125358553464916) (lf 3288719399) (lf 3288719399)) (node (lf 186922681647172) (lf 7674539170375017906196) (lf 186922681647172) (lf 186922681647172)) (node (lf 3482023) (lf 130857453863016) (lf 3482023) (lf 3482023))) (node (node (lf 100615985504407) (lf 8265060165114212745244) (lf 100615985504407) (lf 100615985504407)) (node (lf 9076653869361651826838) (lf 8634112170965712289876) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1004422578034032798) (lf 7010555466210603302938) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3473719)) (node (node (lf 86321998758028) (lf 94565516607532) (lf 86321998758028) (lf 86321998758028)) (node (lf 118210990497987) (lf 7674584199774221926408) (lf 118210990497987) (lf 118210990497987)) (node (lf 9076843046387410583718) (lf 122056797306916) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3441003))) (node (node (node (lf 73735) (lf 14362001419) (lf 73735) (lf 73735)) (node (lf 26940786663433) (lf 954863184077553718) (lf 26940786663433) (lf 26940786663433)) (node (lf 16040730831) (lf 90169349013516) (lf 16040730831) (lf 16040730831)) (node (lf 2023635) (lf 14899675230) (lf 2023635) (lf 2023635))) (node (node (lf 10805715081) (lf 8412616101106624823320) (lf 10805715081) (lf 10805715081)) (node (lf 12819226791) (lf 14630649946) (lf 12819226791) (lf 12819226791)) (node (lf 118211661586583) (lf 1071938082557165588) (lf 118211661586583) (lf 118211661586583)) (lf 3260687)) (node (node (lf 18143619751945) (lf 7516618792) (lf 18143619751945) (lf 18143619751945)) (node (lf 104466155454634) (lf 9150593986731289870426) (lf 104466155454634) (lf 104466155454634)) (node (lf 7181459523) (lf 6494001599448057430048) (lf 7181459523) (lf 7181459523)) (lf 3408201)) (node (node (lf 12819095707) (lf 1026915280557473836) (lf 12819095707) (lf 12819095707)) (node (lf 57729796874311) (lf 7674638242969750470664) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129454227497) (lf 108862791794726) (lf 62129454227497) (lf 62129454227497)) (lf 3408249))) (node (node (node (lf 109961364447366) (lf 16643981323) (lf 109961364447366) (lf 109961364447366)) (node (lf 102816082665643) (lf 900822187572265018) (lf 102816082665643) (lf 102816082665643)) (node (lf 101553901283135817486237712) (lf 96766418878476) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7986667575) (lf 1071965570347876420) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013723795) (lf 1026906483658653724) (lf 12013723795) (lf 12013723795)) (node (lf 3691405347) (lf 16643981424) (lf 3691405347) (lf 3691405347)) (node (lf 122610245066955) (lf 8560009908611962896406) (lf 122610245066955) (lf 122610245066955)) (lf 3178785)) (node (node (lf 828750302635278484) (lf 15301640232) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 105015911309487) (lf 6493884492663606050824) (lf 105015911309487) (lf 105015911309487)) (node (lf 1603338648727093284) (lf 1044923081460056096) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3539285)) (node (node (lf 123705863938201) (lf 15435874356) (lf 123705863938201) (lf 123705863938201)) (node (lf 127556839325832) (lf 9127362568) (lf 127556839325832) (lf 127556839325832)) (node (lf 136355080077512) (lf 127554758180906) (lf 136355080077512) (lf 136355080077512)) (lf 1105931))) (node (node (node (lf 112160656195725) (lf 123152819290123) (lf 112160656195725) (lf 112160656195725)) (node (lf 26941055131661) (lf 126457259802696) (lf 26941055131661) (lf 26941055131661)) (node (lf 5839167571) (lf 8191246158425383026700) (lf 5839167571) (lf 5839167571)) (node (lf 136905708339384) (lf 127556637229126) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 117108257235091) (lf 7822257242551085383708) (lf 117108257235091) (lf 117108257235091)) (node (lf 101717107957927) (lf 9150539935839179931724) (lf 101717107957927) (lf 101717107957927)) (node (lf 6376087631) (lf 7674755344256643710998) (lf 6376087631) (lf 6376087631)) (lf 3260715)) (node (node (lf 837756402579759250) (lf 112157702848552) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 55530505150531) (lf 6125012661583527231496) (lf 55530505150531) (lf 55530505150531)) (node (lf 108203214782563847118569510) (lf 93469494558756) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3490145)) (node (node (lf 15235080355) (lf 1053958868151468084) (lf 15235080355) (lf 15235080355)) (node (lf 1053962173398221003) (lf 666609715228344332) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 62129856929871) (lf 7674737344151785357360) (lf 62129856929871) (lf 62129856929871)) (lf 327691)))) (node (node (node (node (lf 1597603) (lf 900822189115768890) (lf 1597603) (lf 1597603)) (node (lf 88859811120685952352403462) (lf 109963377180726) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436465227) (lf 8559982881516640485388) (lf 5436465227) (lf 5436465227)) (node (lf 1657386792662138960) (lf 122058139484228) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 3288473613) (lf 116558433779736) (lf 3288473613) (lf 3288473613)) (node (lf 4228243499) (lf 136353669906516) (lf 4228243499) (lf 4228243499)) (node (lf 1745106) (lf 720657308803399700) (lf 1745106) (lf 1745106)) (lf 3178761)) (node (node (lf 118208171532435) (lf 954848890426392604) (lf 118208171532435) (lf 118208171532435)) (node (lf 16644513974) (lf 1117009263874408532) (lf 16644513974) (lf 16644513974)) (node (lf 193520556818464) (lf 999900282681540634) (lf 193520556818464) (lf 193520556818464)) (lf 3277119)) (node (node (lf 4228128799) (lf 109962706092076) (lf 4228128799) (lf 4228128799)) (node (lf 127008023060679) (lf 6494001586253917896712) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129454243941) (lf 828759099599880230) (lf 62129454243941) (lf 62129454243941)) (lf 3375473))) (node (node (node (lf 1122439) (lf 15033491552) (lf 1122439) (lf 1122439)) (node (lf 57727649128485) (lf 109963645616186) (lf 57727649128485) (lf 57727649128485)) (node (lf 14966972615) (lf 7010510422517748121612) (lf 14966972615) (lf 14966972615)) (node (lf 1728691) (lf 936853181466968126) (lf 1728691) (lf 1728691))) (node (node (lf 14027071633) (lf 8412634115505134338072) (lf 14027071633) (lf 14027071633)) (node (lf 62125695688745) (lf 128657893703776) (lf 62125695688745) (lf 62125695688745)) (node (lf 999917328870719638) (lf 114359142055956) (lf 999917328870719638) (lf 999917328870719638)) (lf 3162391)) (node (node (lf 88520954929301) (lf 1008906378532012072) (lf 88520954929301) (lf 88520954929301)) (node (lf 483381) (lf 1035953266137808996) (lf 483381) (lf 483381)) (node (lf 15369789635) (lf 828759099197227040) (lf 15369789635) (lf 15369789635)) (lf 3375437)) (node (node (lf 14966841503) (lf 1116992771199516724) (lf 14966841503) (lf 14966841503)) (node (lf 44535120437257) (lf 101164197117960) (lf 44535120437257) (lf 44535120437257)) (node (lf 66528037642313) (lf 122056931524646) (lf 66528037642313) (lf 66528037642313)) (lf 3506553))) (node (node (node (lf 352267) (lf 1008918473160097803) (lf 352267) (lf 352267)) (node (lf 129205167038635) (lf 8634040099078023069754) (lf 129205167038635) (lf 129205167038635)) (node (lf 123709085573325) (lf 909828289194442764) (lf 123709085573325) (lf 123709085573325)) (node (lf 16577781975) (lf 999913472794427460) (lf 16577781975) (lf 16577781975))) (node (node (lf 7748434236364146507923) (lf 7527046286976412385308) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550824099) (lf 8043735289215570313288) (lf 12550824099) (lf 12550824099)) (node (lf 122060489244874) (lf 96767089967126) (lf 122060489244874) (lf 122060489244874)) (lf 3293473)) (node (node (lf 1269787) (lf 16643981352) (lf 1269787) (lf 1269787)) (node (lf 105015844192414) (lf 7674476113383164837896) (lf 105015844192414) (lf 105015844192414)) (node (lf 15369781412) (lf 114359947362336) (lf 15369781412) (lf 15369781412)) (lf 3490135)) (node (node (lf 1008894837821472912) (lf 918844280247222324) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 58829979623499) (lf 7674755336560062316552) (lf 58829979623499) (lf 58829979623499)) (node (lf 1630363545428901930) (lf 936849889374634032) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 10201653272))) (node (node (node (lf 253969) (lf 702645112269930520) (lf 253969) (lf 253969)) (node (lf 26941055082509) (lf 116561923440716) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430150867) (lf 8781559983183671934988) (lf 14430150867) (lf 14430150867)) (node (lf 210014640521278) (lf 8191291228506517274698) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 116558434312338) (lf 112160655638556) (lf 116558434312338) (lf 116558434312338)) (node (lf 101717107859607) (lf 1008918474234003532) (lf 101717107859607) (lf 101717107859607)) (node (lf 123710025195735) (lf 127553416003606) (lf 123710025195735) (lf 123710025195735)) (lf 3244337)) (node (node (lf 18143888236565) (lf 1053958868151468072) (lf 18143888236565) (lf 18143888236565)) (node (lf 55531042054213) (lf 7674539163777948139528) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407277777095) (lf 8191147092427720228900) (lf 131407277777095) (lf 131407277777095)) (lf 3391845)) (node (node (lf 1351717) (lf 1026938369496236084) (lf 1351717) (lf 1351717)) (node (lf 44535388921925) (lf 81373255860236) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584211023) (lf 8191291214212866113584) (lf 7584211023) (lf 7584211023)) (lf 11543085067))))) (node (node (node (node (node (lf 155659) (lf 117656804573236) (lf 155659) (lf 155659)) (node (lf 88255274378863047984037892) (lf 119854284357684) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1495239061920104460) (lf 8559964867118130970636) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 131407411994831) (lf 104465953226814) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1695889) (lf 774702702281457688) (lf 1695889) (lf 1695889)) (node (lf 792728653582860428) (lf 126457528238156) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14430134467) (lf 7674521155976508391444) (lf 14430134467) (lf 14430134467)) (node (lf 3187075) (lf 127557308317776) (lf 3187075) (lf 3187075))) (node (node (lf 84022336846697872777953286) (lf 125354795368476) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015642742935) (lf 1117004865827897420) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610245099727) (lf 720660607338283034) (lf 122610245099727) (lf 122610245099727)) (lf 3424565)) (node (node (lf 88521223397525) (lf 1053968763756265512) (lf 88521223397525) (lf 88521223397525)) (node (lf 1630279) (lf 7010483398720960593928) (lf 1630279) (lf 1630279)) (node (lf 131407143526567) (lf 1071957877390688292) (lf 131407143526567) (lf 131407143526567)) (lf 3359079))) (node (node (node (lf 4630585349) (lf 13690830855) (lf 4630585349) (lf 4630585349)) (node (lf 1035923583015338118) (lf 123157516910646) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6375989323) (lf 7305631306099873546252) (lf 6375989323) (lf 6375989323)) (node (lf 974931) (lf 1044943977549987910) (lf 974931) (lf 974931))) (node (node (lf 3288604689) (lf 126454038577176) (lf 3288604689) (lf 3288604689)) (node (lf 11879702699) (lf 128657222615126) (lf 11879702699) (lf 11879702699)) (node (lf 1761367) (lf 96766955749396) (lf 1761367) (lf 1761367)) (lf 3195149)) (node (node (lf 7896026202252887867526) (lf 11543085096) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1531963) (lf 1008923971792142422) (lf 1531963) (lf 1531963)) (node (lf 15101206689) (lf 114359544709146) (lf 15101206689) (lf 15101206689)) (lf 3195205)) (node (node (lf 6375596055) (lf 123156845821996) (lf 6375596055) (lf 6375596055)) (node (lf 8486466154191170060422) (lf 91268592222216) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129454243913) (lf 936849888703545382) (lf 62129454243913) (lf 62129454243913)) (lf 3506545))) (node (node (node (lf 40134926082057) (lf 15435874315) (lf 40134926082057) (lf 40134926082057)) (node (lf 10920940892388331929608) (lf 123157785346106) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 53331750395977) (lf 7453250294686092181516) (lf 53331750395977) (lf 53331750395977)) (node (lf 8121147479) (lf 114361960628286) (lf 8121147479) (lf 8121147479))) (node (node (lf 1812111379) (lf 8265105198911463276568) (lf 1812111379) (lf 1812111379)) (node (lf 11216124826914795126800) (lf 15301738596) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1794139) (lf 8781695095570539806740) (lf 1794139) (lf 1794139)) (lf 3326231)) (node (node (lf 101715094462601) (lf 1053944574500093992) (lf 101715094462601) (lf 101715094462601)) (node (lf 368669) (lf 1117021358502314090) (lf 368669) (lf 368669)) (node (lf 15772442819) (lf 12349341728) (lf 15772442819) (lf 15772442819)) (lf 3244369)) (node (node (lf 10625756950164884652056) (lf 13422362676) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 128107132035271) (lf 1044936277747367944) (lf 128107132035271) (lf 128107132035271)) (node (lf 128108608659657) (lf 96768432144426) (lf 128108608659657) (lf 128108608659657)) (lf 3359103))) (node (node (node (lf 81000834017446539126980612) (lf 1053959967663112203) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1053937981860438178) (lf 1116994970223247418) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 123709085524113) (lf 104463000387596) (lf 123709085524113) (lf 123709085524113)) (node (lf 206716307161192) (lf 1044957166320730180) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 29139004497941) (lf 1026906483658752028) (lf 29139004497941) (lf 29139004497941)) (node (lf 1387137825643986964) (lf 1026930673720262728) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 53332690034775) (lf 1044936278686892054) (lf 53332690034775) (lf 53332690034775)) (lf 3260711)) (node (node (lf 102815008792731) (lf 1117002666804314152) (lf 102815008792731) (lf 102815008792731)) (node (lf 5033746499) (lf 81372987424776) (lf 5033746499) (lf 5033746499)) (node (lf 61029942616103) (lf 8781695102167609573408) (lf 61029942616103) (lf 61029942616103)) (lf 3490139)) (node (node (lf 6644097059) (lf 963882476215304244) (lf 6644097059) (lf 6644097059)) (node (lf 129206375243971) (lf 122054918258696) (lf 129206375243971) (lf 129206375243971)) (node (lf 130857656139978) (lf 7453340386469849055280) (lf 130857656139978) (lf 130857656139978)) (lf 10470088732)))) (node (node (node (node (lf 548899) (lf 900819990092513334) (lf 548899) (lf 548899)) (node (lf 15302172834) (lf 1117018059967332404) (lf 15302172834) (lf 15302172834)) (node (lf 13960323274) (lf 7010456379322219577356) (lf 13960323274) (lf 13960323274)) (node (lf 1076488969238724782) (lf 999903583229689918) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1433759) (lf 10200973336) (lf 1433759) (lf 1433759)) (node (lf 96768634421388) (lf 117661971955796) (lf 96768634421388) (lf 96768634421388)) (node (lf 8043744303020015894674) (lf 7010456383720266088468) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3318163) (lf 8781695128555888640080) (lf 3318163) (lf 3318163))) (node (node (lf 84023517546408279781031942) (lf 136349911810076) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076653869361651925158) (lf 8265123246295321624660) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1008928926708973726) (lf 828755800259641370) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3359031)) (node (node (lf 720662262378037388) (lf 11543150636) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 98531217821735768226848774) (lf 6125057697579801018376) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9076870068535266394310) (lf 1044925280483311652) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3539303))) (node (node (node (lf 4630683653) (lf 14228185172) (lf 4630683653) (lf 4630683653)) (node (lf 26940786663461) (lf 12214730806) (lf 26940786663461) (lf 26940786663461)) (node (lf 14027448523) (lf 8781370831999322030092) (lf 14027448523) (lf 14027448523)) (node (lf 679987) (lf 13960151120) (lf 679987) (lf 679987))) (node (node (lf 10805715085) (lf 7527172385566955733016) (lf 10805715085) (lf 10805715085)) (node (lf 11745452199) (lf 125358956118106) (lf 11745452199) (lf 11745452199)) (node (lf 12618104422856248672278) (lf 909808493555908628) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3162383)) (node (node (lf 18143619768341) (lf 119852807651368) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015911276699) (lf 1053959968065929302) (lf 105015911276699) (lf 105015911276699)) (node (lf 7181475939) (lf 6125057710773940551712) (lf 7181475939) (lf 7181475939)) (lf 3260743)) (node (node (lf 12819112095) (lf 11543642156) (lf 12819112095) (lf 12819112095)) (node (lf 44535120453701) (lf 7010555456314998652936) (lf 44535120453701) (lf 44535120453701)) (node (lf 57731273269289) (lf 8560145025396877279270) (lf 57731273269289) (lf 57731273269289)) (lf 3473779))) (node (node (node (lf 110511187435657) (lf 1106032) (lf 110511187435657) (lf 110511187435657)) (node (lf 90068884478223274941366282) (lf 12483166266) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62127843418129) (lf 8781415867995595816972) (lf 62127843418129) (lf 62127843418129)) (node (lf 974903) (lf 130854635290686) (lf 974903) (lf 974903))) (node (node (lf 12013707411) (lf 774704900767809564) (lf 12013707411) (lf 12013707411)) (node (lf 1466419) (lf 136354877866086) (lf 1466419) (lf 1466419)) (node (lf 1558297154224209946) (lf 7010483406417541988374) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3195163)) (node (node (lf 101715631349897) (lf 14362001448) (lf 101715631349897) (lf 101715631349897)) (node (lf 4228309039) (lf 5903588682303826657288) (lf 4228309039) (lf 4228309039)) (node (lf 1603338648727339076) (lf 104464342564896) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3424597)) (node (node (lf 88521357631641) (lf 14630469684) (lf 88521357631641) (lf 88521357631641)) (node (lf 127557309112518) (lf 8560145008904202862600) (lf 127557309112518) (lf 127557309112518)) (node (lf 136355080093924) (lf 111062083518506) (lf 136355080093924) (lf 136355080093924)) (lf 3473791))) (node (node (node (lf 112711552868493) (lf 1117012563415990362) (lf 112711552868493) (lf 112711552868493)) (node (lf 1417261) (lf 119860189937736) (lf 1417261) (lf 1417261)) (node (lf 1008921229322158224) (lf 1071933684510654476) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16712130793) (lf 8191291226307494019142) (lf 16712130793) (lf 16712130793))) (node (node (lf 46732801187861) (lf 7822239228152575868956) (lf 46732801187861) (lf 46732801187861)) (node (lf 11437512784544503578662) (lf 9150620998433449492552) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332690001951) (lf 936831191234412566) (lf 53332690001951) (lf 53332690001951)) (lf 3162411)) (node (node (lf 120409073885339) (lf 1008918473160097832) (lf 120409073885339) (lf 120409073885339)) (node (lf 14161633475) (lf 82472499068936) (lf 14161633475) (lf 14161633475)) (node (lf 108203214782563847118798918) (lf 8560036937906308562980) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3408225)) (node (node (lf 15235063971) (lf 963886874261880884) (lf 15235063971) (lf 15235063971)) (node (lf 129207314768067) (lf 8781695088973470040072) (lf 129207314768067) (lf 129207314768067)) (node (lf 1957999) (lf 891809487940780080) (lf 1957999) (lf 1957999)) (lf 100064618266664)))) (node (node (node (node (lf 1597575) (lf 12482723847) (lf 1597575) (lf 1597575)) (node (lf 56628540153895) (lf 136347495825460) (lf 56628540153895) (lf 56628540153895)) (node (lf 13758972044) (lf 7674539165976971395084) (lf 13758972044) (lf 13758972044)) (node (lf 62129856913457) (lf 111063023042628) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1187857) (lf 102264782405656) (lf 1187857) (lf 1187857)) (node (lf 4228259887) (lf 126458065109076) (lf 4228259887) (lf 4228259887)) (node (lf 186922681647124) (lf 84672327663636) (lf 186922681647124) (lf 186922681647124)) (lf 3514795)) (node (node (lf 118208171548823) (lf 918820093407363100) (lf 118208171548823) (lf 118208171548823)) (node (lf 9076653868811560468630) (lf 1035944470044786772) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843297) (lf 96767358402586) (lf 1843297) (lf 1843297)) (lf 3522871)) (node (node (lf 87971467526284) (lf 100067101294636) (lf 87971467526284) (lf 87971467526284)) (node (lf 127007083520195) (lf 90169080578056) (lf 127007083520195) (lf 127007083520195)) (node (lf 9076870068535266164902) (lf 127554355527716) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3457387))) (node (node (node (lf 188423) (lf 14630469639) (lf 188423) (lf 188423)) (node (lf 57727649128487) (lf 8486466144289054965814) (lf 57727649128487) (lf 57727649128487)) (node (lf 13893198023) (lf 8560027917512914272268) (lf 13893198023) (lf 13893198023)) (node (lf 2023603) (lf 15570763880) (lf 2023603) (lf 2023603))) (node (node (lf 11879456905) (lf 900803495874592792) (lf 11879456905) (lf 11879456905)) (node (lf 16040452263) (lf 136354072559706) (lf 16040452263) (lf 16040452263)) (node (lf 135804653068487) (lf 108861583835156) (lf 135804653068487) (lf 135804653068487)) (lf 3293455)) (node (node (lf 1261025489527685140) (lf 136347495333928) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 104466155454618) (lf 8634112177562782056544) (lf 104466155454618) (lf 104466155454618)) (node (lf 7181459491) (lf 828753601639006240) (lf 7181459491) (lf 7181459491)) (lf 3424585)) (node (node (lf 14966579355) (lf 12214255668) (lf 14966579355) (lf 14966579355)) (node (lf 44535120453641) (lf 96766150443016) (lf 44535120453641) (lf 44535120453641)) (node (lf 66527500738633) (lf 114360350015526) (lf 66527500738633) (lf 66527500738633)) (lf 3424633))) (node (node (node (lf 900803498022609030) (lf 1035937874518523976) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 129204361732267) (lf 918836586081779770) (lf 129204361732267) (lf 129204361732267)) (node (lf 101553901350691461298487312) (lf 8560081960708442816524) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16712130791) (lf 936859778536783940) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161207443) (lf 85769423487004) (lf 14161207443) (lf 14161207443)) (node (lf 12550856883) (lf 8043699260418551283784) (lf 12550856883) (lf 12550856883)) (node (lf 122610245066907) (lf 90170020102166) (lf 122610245066907) (lf 122610245066907)) (lf 3211553)) (node (node (lf 828746454143238280) (lf 15435874344) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 105015911309471) (lf 7010393326728413020168) (lf 105015911309471) (lf 105015911309471)) (node (lf 128108474425509) (lf 108862389141536) (lf 128108474425509) (lf 128108474425509)) (lf 3359063)) (node (node (lf 123705863938193) (lf 15704342580) (lf 123705863938193) (lf 123705863938193)) (node (lf 1044949476249747592) (lf 999873890375729160) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1925227) (lf 130853293113386) (lf 1925227) (lf 1925227)) (lf 136348502523915))) (node (node (node (lf 112161729937549) (lf 126452897808486) (lf 112161729937549) (lf 112161729937549)) (node (lf 3020251173) (lf 128656283091016) (lf 3020251173) (lf 3020251173)) (node (lf 6107603027) (lf 8781541968785162420236) (lf 6107603027) (lf 6107603027)) (node (lf 7449862207) (lf 130855172161606) (lf 7449862207) (lf 7449862207))) (node (node (lf 117108525670547) (lf 7896044218846057807900) (lf 117108525670547) (lf 117108525670547)) (node (lf 101717107957911) (lf 8043744298613848326220) (lf 101717107957911) (lf 101717107957911)) (node (lf 6376087583) (lf 114359276273686) (lf 6376087583) (lf 6376087583)) (lf 3309867)) (node (node (lf 981871590655615122) (lf 1117004865827602472) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 55531042021443) (lf 6493947543058389352456) (lf 55531042021443) (lf 55531042021443)) (node (lf 128108608643271) (lf 828759099465662500) (lf 128108608643271) (lf 128108608643271)) (lf 3514795)) (node (node (lf 12013887651) (lf 116555749425204) (lf 12013887651) (lf 12013887651)) (node (lf 1053962173263995074) (lf 7305577262904345001996) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 62129856929839) (lf 108863462883376) (lf 62129856929839) (lf 62129856929839)) (lf 109960223064104)))) (node (node (node (node (lf 106663500726406) (lf 963872583899070522) (lf 106663500726406) (lf 106663500726406)) (node (lf 100617059360931) (lf 112162400469046) (lf 100617059360931) (lf 100617059360931)) (node (lf 5436465223) (lf 8781343810401557757964) (lf 5436465223) (lf 5436465223)) (node (lf 1657386792662138928) (lf 130854232637508) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 5435957261) (lf 117657945423896) (lf 5435957261) (lf 5435957261)) (node (lf 7449468971) (lf 119861129461846) (lf 7449468971) (lf 7449468971)) (node (lf 14295908500) (lf 7305631310497920057364) (lf 14295908500) (lf 14295908500)) (lf 3211529)) (node (node (lf 118209782145171) (lf 8043744272225569259548) (lf 118209782145171) (lf 118209782145171)) (node (lf 136351858475160) (lf 8412697199984778100822) (lf 136351858475160) (lf 136351858475160)) (node (lf 193520556703776) (lf 936833390257668122) (lf 193520556703776) (lf 193520556703776)) (lf 3309887)) (node (node (lf 6375612447) (lf 112161729380396) (lf 6375612447) (lf 6375612447)) (node (lf 118211393151171) (lf 828753600028393480) (lf 118211393151171) (lf 118211393151171)) (node (lf 66527500755045) (lf 7010555472807673069606) (lf 66527500755045) (lf 66527500755045)) (lf 3408241))) (node (node (node (lf 1237127) (lf 15033171979) (lf 1237127) (lf 1237127)) (node (lf 57727112224777) (lf 112162668904506) (lf 57727112224777) (lf 57727112224777)) (node (lf 16040714439) (lf 7453232280287582666764) (lf 16040714439) (lf 16040714439)) (node (lf 135255098540210) (lf 12751241278) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 14027202705) (lf 918817894384107544) (lf 14027202705) (lf 14027202705)) (node (lf 62125695672361) (lf 15033303136) (lf 62125695672361) (lf 62125695672361)) (node (lf 1108007568553951382) (lf 8191291198819703324692) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3211543)) (node (node (lf 84122774184073) (lf 1035927976698888232) (lf 84122774184073) (lf 84122774184073)) (node (lf 483373) (lf 9150621013826612281444) (lf 483373) (lf 483373)) (node (lf 15369789603) (lf 7305703374689027883040) (lf 15369789603) (lf 15369789603)) (lf 3391821)) (node (node (lf 1318945) (lf 12482723892) (lf 1318945) (lf 1318945)) (node (lf 57729259970569) (lf 891813890416492552) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642281) (lf 127554489745446) (lf 66528037642281) (lf 66528037642281)) (lf 3539321))) (node (node (node (lf 614411) (lf 1053954470104891403) (lf 614411) (lf 614411)) (node (lf 129204361715875) (lf 963872582355566650) (lf 129204361715875) (lf 129204361715875)) (node (lf 123709085573321) (lf 936849886958714892) (lf 123709085573321) (lf 123709085573321)) (node (lf 16577781943) (lf 1044949469739221060) (lf 16577781943) (lf 16577781943))) (node (node (lf 1220629) (lf 7822194192156302082076) (lf 1220629) (lf 1220629)) (node (lf 12550824083) (lf 9150539933640156676168) (lf 12550824083) (lf 12550824083)) (node (lf 122060489244826) (lf 8781442895090918227990) (lf 122060489244826) (lf 122060489244826)) (lf 3309861)) (node (node (lf 85231410240267290920763402) (lf 918844280247222312) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015844126878) (lf 8559919828922833928200) (lf 105015844126878) (lf 105015844126878)) (node (lf 15571132580) (lf 8191291205416773091360) (lf 15571132580) (lf 15571132580)) (lf 3359067)) (node (node (lf 1008894837687255184) (lf 963880277192015924) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 99740291233317385788735498) (lf 8560199052099731406856) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1630361895557480490) (lf 12349472816) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 981868290710913048))) (node (node (node (lf 81605370723245044590002182) (lf 774702701744554008) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318390292645) (lf 117661435084876) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698586323) (lf 114358605185036) (lf 14698586323) (lf 14698586323)) (node (lf 210014103650366) (lf 8560226109981379395658) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 116558702747794) (lf 116558702215196) (lf 116558702747794) (lf 116558702747794)) (node (lf 135802102669479) (lf 1026932872743518284) (lf 135802102669479) (lf 135802102669479)) (node (lf 123710025195727) (lf 130851950936086) (lf 123710025195727) (lf 123710025195727)) (lf 3260721)) (node (node (lf 18143888236557) (lf 1117010363385823272) (lf 18143888236557) (lf 18143888236557)) (node (lf 46734143692805) (lf 8559982879317617229832) (lf 46734143692805) (lf 46734143692805)) (node (lf 131407277777063) (lf 8560081973902582349860) (lf 131407277777063) (lf 131407277777063)) (lf 3424613)) (node (node (lf 29140078370853) (lf 1053959967663112244) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535388921869) (lf 6124994649384040972300) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584210991) (lf 122057602613296) (lf 7584210991) (lf 7584210991)) (lf 425991))))))
set_option maxRecDepth 524288 in
private def p30616 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18c63d786308e331ea431843498e320d22346c71b0691004634680108d171a2c00846898d12004279ec0391e793d3e06480371e9d3f0e0cc8fc29f8f02b47a44f7b80823dea7b5c03d1ed508960208224845b01041164229808208a2113c041044d08ae020822a874b010c1d24123807e048a094c03f025104ae01f812a80af00f402b4127807e049a092c03f02490e9e02183a68753010c1d443a380860e8a7b0c1411ec13b5e1b48ed69d9302e47644e9b80823a6a36cc6d903893f1601f81ad028a048a7e1c05b018e05f40af46fb8a8e007a378c6fb0de13e3e0d1803905da3e3a7e0c12d06350eae02183aa8deb1444289848509c51b4e37a86d28e3f1dac38f4fbf834a00027dec0c5025e041a7ddc2031d693ee60f4820e9f6f044406e420d83d208327dac11709813ece1ce84c08e631cc41294053807a014a7d8c43d0b313ebe19f88f28d6b169c77e407f8d6a01fa7d6c43301293eae2558af68d1f1a3c0334051827e014234ec7290d393ea677585989eff3dfc0e54f3d85363cf239dc72b0f861cea7d3c2a701293d5e03f8f5702113e960588fa293172624300898a9f47010415480949f430bb40004f9f810e0b2a7c0c02100cd3d163a284549d77146475d47ab82663e02357c6af00fd1ba63e287ab0c611b1601a8231004a0122005c133014208d414a8001806a00043b586e90432002c0018f44800300d435186c500011c763cd871c9f3b1b043684f47802201fc7a386888def1dac37b4f9b812611ba7ccc20f1f2f07ac1454f6181963d82399c7210e651a3e347807e9f2b0a0c7c9c1eb04151ac6358807e9d7701fc22c8ebb0d5d3e4601a809900c6012c354c6a10d513e3e0648106849b0cac1264f8d88f2139c2664f3780823cda7c5c2ab06bd3e2623b84949f0f01741264f858dd61eea532ca15067a29927c1c33d14993e0601a80a1033607140838f7f8d821b6237ac79b0de923e619e88f89efb190c27487168d0f1a1c3a44f7b85520892375c7a50dd53de6041808900a13cb623b8f2c8d2f1a5c3a94f3785523cda7bbc6430cd13dd63e587618f8a1d827b9c3c708d511c628e84710cd51ede3dc87b68d6f1adc03f4f718eba1ddc3e8474d8f8a1d327b7c64d09da19f27b6c59f1d693d4e0578f528f8f1f243e38f249ed702d40a180509ed310d404a4f67888214427b2c0ad00e53d8e04180729ec300fc0dc82fb02453d06127873180fe3d1c37846ef8f821bba372c7b10dc91a863d886a08d4f1f0c35346e39d4e1dea370c5510d7318c47a0877a8d231b8c3e186f08d1f1abc3e086a48d0f01fc34886b8800b1b8437486870d1e1a7439880048d671acc03f4005800a01327afc07f071a1acc396c7b10e593d7606487008003012400081068df71f0c37d4f5b885e02527accf5700fd1c06380807e8d831ec43604f578d821ec435947018d6a3b7c08342c7858e1a3c3804005800a0e327aac1e904153d4e0c680728d7b1f0435e4f518f361b4a7a1cf430dc13d3e0d081069e9b0ad41894f4b8b8e083a7a4c03d00a11b3e3e186ce8e531f043944f478f861ac279cc0a70dcf071403f8f390da91b0e361879b0dcd3d1608380490d7a3d0e3e0869c9e831f243d44f3f8f961e4e3e287929e7b078c10c4f3b81a605e237cc2c500fe1be479cc7c10d5d3cde0f4822480ab00f402a4f3580820ad40f482268f471f3c30f86958d2a1e8a799c01d04153aa6221840e86bb190c754435b86ba023c1ad4f3181220d7a38bc4510b7a3be234cc6990e2d3cbe0f981f50c7d3cb624b8f2b8ea619ac34bc6970f791a6e34d87c69e5304641894f2780da1062792c6430cf93c8e3da87058f8a1c1234dc69b0f6619aa790c0930a253c7e321866a9e3b3b6400f4f1b8a3a11d43b88f198e9e125a78bc64f0cf91c3e3e4870e9e2b146c789c74d0f8a1dba788c1d31e1f03e40c84f0d88fa3c2e07c849e9e1311dc24b4e718bf20e2473847ad8f5a18c23a7c7b90e9d1b2e34b86ca8ebf1f243af46938d261c4c17847578f921d5a783c33706720b7413347078f721c1a782c06d03ae064a781c6551e0304142574685855e099a1c1c38300221c943e086849dff0fa42074efd8cf2187477dc7c70f921e7277cc6671def146c238c7b70f721dc2234c469010e11c277ac47509293bce0f681eb06753bc619b833b03d63bbe15882669ddb00f405b80509d6f0da475b4eeb886e0da41fc4ee9819603ea773c019041d3b9604180870a213b8e02183a50cba0e8a770c72f1dbf1e6c3614edd874a15de2bb85810c7d3b6e046801e9db307b40f7863e897b197425e8043086e0e9276bc043086e0e8a76ac43907f13b4e22080949da303442474ecf8c6618e425f4ecd8cae19d2765c01b01fd077e05a803d029e01420ecc1df01060762764c03d079a014a763c43308dd3b161658ec3811e076a760c5d50ba2195c31f4ebf807a02dc0294ebd81760b2a75dc7c10e893ae615686129d6f10dc1f844c3898618d425e450f886611bc04185108a17143c048850a9d6b19a42a88eb38f6a1df63e2877c9d630f742684eaf81a2036c0c84ead88be119c04a4eab8c8616542cc859b0bde3aa6334867b0f663a9e3e487c69d4b191c3354ea381b605da750c6390c6a16542c782b704493a7e324866a9d3b1204241801e9d3707c4157822c9d33139c74bc4790995) (ReplayFast.packedGroup 6 0x13260bc18302fa305a647c77f0f9930b66478183181d2fce0be817f17e525ee0c08c2c92d30abc0f8822692c325ec4b4837b12c142c60fb81f90c7d42be31f81f9067542b63b0876f0a3942ae02e82930d6d1cee0f4822687bf144c041846c872310941b383910e760f7a854c0bf08d9429e82783f8a14b398428c8d52a147192c33d50a1835e025284fce1b077a38ba84ec43f0751426e05a8f48a13316dc2d88aeca12f16942d5859f15cd1f1e3e387b2a12b14bc75a50938b621554759ceb30cd1424624384b706da18fa847c395003d420601f9080a11b121480d508b8a5e154a5fac3ff07fa2fd2841d0830645422630f90878d2a1eea841c1af210542167ba84cca1071a040ee50818086130a83fc3bd19e108b62c5822ca0fb3d443558064a0f70aac1b05079883a3d5a83bc2b1012941d62f48eeaa0e70ad4112507181b205e27abc0371ead057e0d0815f1f3a0422837c54320cb197c31f46f185260b143788f86a0c7021c02950518366034c0955041886e41027acc19b1eb2043250bc5db141f0d2c1258334941b1d9c3e887650f0e17cc2ec86250cf10b361af832f1fa90b261668085059124de03881969263283449889370b6a283a498c5bf0b6224c2506ca17126a16e45064563a0ca158c19e90628ac7196c8289065067a19641ad89cd136e13b41a682d31ede1f2c3e687590cb2273432b89d50c8218d4337849f139611d437484ad0ac63932833c0750515419682889bf0ce241bc32d8a1905a2196452186571496190431a84ed20ca19e43e587cd0eb219bc24f8a4108ea1ba425685631c6d41962fc8a4ea0a3196432080df20a24194833834511e6290c52780f90bf22904836906f8d02291a836d05f09da41ae3a590699d4e19e2833c9bf20cb0cf41a080df0cb619644db88e3139a0d3407c89cb20aa418e34089d0a0c314b42a8505f88ea125a82ec5710e921dea82ac47520a9415e3be85508dc314b437050518cae415c828505b89da3dbc28e90598eea1f4282bc33d13a941567b7849720a71d3c3e650518cae292a827c48509bd41362f9867aa09740b424e504985620d82823c47f093941162208612a08702cc236504186d20e9281fc54f207b1cfc3ca503b816601da81cc4e90a3940de3a6877d0a9e18ac24a44d389e6134a81ac4750e9a1252819c47f09454036038900ca06305bc0ca502f8cc20c42810d0210bb940b631c8558a05711f424f50298cc20464188502784ba0cea2eec5f30bb9409629d85e6a0470fa426e50218ed21cf280fc74d09da40763b7851aa03705bc26f501989d2133a80bc7bd0cd53c6623b8f190ec540563da866aa02714fc29e801ea023110c28d500f892e037c806c197083206fc221851ea017017c02e85dca013075c0e88094a00f09742f450058a76156a801c25d0669400602f80591ff53ffe02f805d1fed3ff63db87949ff7112c2034ff99f1a1d8c3db866a9fef14bc2ef46d788ee13420e2c0af0129018e0e286d700c53f5e05e8fd698a71a9c395469d814a02640518c52871b0e3434e80349f5b06c405e8fac8d7b00a401b809b1fee1e2c352c6bd0d493fde0c180629feb0a5c1a94ff38a82179a638cc7d0ada31c27f8c48509b93fbe0a081229fdb06941768106813f121427e84dc80cf027c016840300cd3fae0d681dc9fd306bc0ee46fb8a921bea7f3cfc7031d3f961b6836b0c7d1cc602e829d06561cc27f1c43107493d0e23b84ca8d8b0cf40af421983c21b147a182189fc302fc16545238a4607727efc1bb02453f7605b86d29fb714ec2ac4fd98de61b047c74fd78a46076a7eac35f1fa70d8416b833a9da706f47694fd18c2618442a085ec9f9f11f424e4fcd86ca0e2a7e5c0cb02551b5e35386d69f9311043e04ed385723b4a7dec53b0bd93e462a085949f031d7c3b6851a9e8b053418d4edd803a083a762c57d07551b0e76c820e843b1b0c10e40119dbe00423e4c4e30a291f16174831c8f871abc7a247c18572184a3dccef304151b4e0a68f4884a7057c36982528d431a8401a47b186ca0e323d7c4310755084600c82108f5b0ae41b04149816a05247a447a98eea146a3d2c3cb00a51e6e23b837909290c56330830e861b0c3431b83148d1f0164347479780863b72002c03b000912f625e84be849b0174126479180b23e423c6c0bb1d891e2e0cd8fbc8017066c005404d80b23e0201ac0350099012601a8048809700d4025415f80b6057a10cc0390431019e02c8066849f0174127416180b605820b1c05b02c50e3601d838c80c70164031438b80760e2a1c8c03b07210e3e01d838e843b00e410e421b8072086a087c037021d042601b8108821700dc085410d806e0432083c037020d019602c806480d30164034425380ba094a1efc05f07bd094602e825080a300fc028477f8f721eb23bbc7b90f151d663dc87588e6f1ee439b47138f721c4a364c7b90d911cfe3dc877e8e471f1439f468b8f621a2a35dc7b10d751abe3e086ae8e1b1c8c38646ed8e461bb2366c7230d991dd63bb87748ecf1ddc3b3475d8eee1d723a9c7770ea51d0e3bb87428f0f1e943cb47818f4a1e323a0c7a50e811ce63d287388ed71e943c047198f921c623b4c7c90f211d263e487868e431c843a4468d8ed61a3236fc76b0dbd1c9e3cd87688db71e6c36d46898f861a2238dc7c30e4d)) (q (ReplayFast.packedGroup 6 0x234646788d5040a23427f7c0cb05ee3fba306c1b906c1182e30580930c19452612e8288a28f17e433d87cd0e261ddc177862d0ae1417629690610bf241728a2c2a9044d3e767ce8162a287062403a469b8d3619e289fc4c70a1942ae26c81768def3e1c37b90aaa27700a40c180638136018a60cc18302fa306289bc6350c7a0c5a80bc647095a1d7480b40658306026c03251318cc20c5a897c5590c72128a7d0c043008219742ca4db5a10e1872005c2ed00151a1e29c855888af1a1c22b48778bf215ba3f5c043007e18e431984c4800300f400087eb228621da3f5c7eb008639b41de8e528fd70ecc0f3c3b71cb5000601f87eb00020ecc67881e7000212ac27291368003010c0208db5008600fc6799131008637dc3f5912f0086000409985271aad000614a87eb046a028c0f381a700023e8417480431c8a022c0448360a25f0eb489747eb83ce1394021803f007a2f6c5b784ab226d1f161a287ea8b2f394c1df8e7487730ecc1dc8e6283cf165c0f3913e843308c410c41e783ce1f1402191311bed1f1604583b70f8a14848988dfa8f8b44ec74241e78082079c1db83b30f8a39840458089007e14942908d5d19ee002c17482ed06c2391a3e2cdbd0a4236da0f3c0431c46079c8a38681008645143e2800aa28f010c01f8cf2a28b39cc2928d56a27f010c01e913f17b600f48a1cbe1075e2f528a0c7c71eed44fe2cb8521227144f632f831ca263022c04082ca9c2b2f742008b5c9a7305bc89048578cce41a43d941e7808601046da41e583ce079438c472d8cce1c643d940078e5e1cb476f86b3000e04222cbc597075a0234040846f10ad336e29c855a977318e431984c097532ee45d4485790ae00f45f04ccd8baa174c644c5390ab9165e2cb83b310ae0eb4046808108de396a613c3450fd9165e42b83ad011a0204021846f1cd9164e2cb86330b25304e1d98e1896e72dcc6848181184d2dce0c1817d18252d8e3368b618d2e3bd25a7c13319112d36321867896930fa42f3485796920ef442b80431ca52d2642b8877807a010c5ed487180e2106242bc3af076e00f45ea469f8d3e2d8c5a4817f16c11a7e34f8b4f03022dca34fc18302fa2d321c6c7750a39003e3fb8bbe8007003c001838c8097009c02583850e361a7a40ac52d0a9d1fde1db83bd1c291fbe0828cfa8fb31fbc40a87f70fb2110c021803d0fe6215c1eb882290af1f74044808103ba0054438823119b6083c2e58822902b00f46668be68fef1f646668043007a2f9c1db8e728fdf33343ec8043008200f400a8be71b7a39cc1db87f7046208e471a8d951d220c643f7820e8fef110c021803d07a21fda3f7c5c510ae1fbc2288815042e21da409c2d11025215e2e285cb10ad34c61178231176d1f6666687d8990b02340448043007e144c642851099b700fc01e8cd799ae2e5c0998d3090e3010401f803d174e336c0998d38902714b483086530d711fbe409821710e11f6601f8cfb1d0a44e404480810fde07746b08133008236f4045913d0fb11fbe0208dbd007e33ec74291392262022c0448319227a1fbc17683611c9544f611a913b9fc237fa89cc03d17cd44de01f8043226b130c41951338b96083a898ce35199b02340448043007e144c2888659190b12142604b6d96da04cc09a8c8496db32640988ccc96cb2db40978b649a9304cc6a4512f81020234237512d8f5219f2895c6790f531ea43e84bb9845e2ee2893c16f032135168938f02990f04cc09a8c86970b2e0c11b8b849a6b08e41208d348fb70cf43ed4ce1808600fc01e8ce1177e04cc6a24d77846a08c46bb4857901e085c42b51298a721652893c7570ed94496075905e9feb06747fa4005800a086a891c0d9019e0642890c2d7066d1d1e24e80fc8d431a843a3511f802e007488ece9d0941446e21f83a4a233160c39d4d439a8608d469d51178c0e15042c744d789ae05e288acf2f0449444e0d080c9021d44461b8863ea21f04f4092510d89b23ada885c0d7096a04aa884c1a5021d441e0568052a20b064c0cb80cd02f1178621d85e106e20fca881c7870ec944063228666a1ff11f487ec6610c7d1ebe1ea87af07b11d561be849b0ea21d543b5870d0aa643ee31682e6a1f30df487bc52f0a9d43d633084be9e470dec2db854e8c5316c4314876b0aa2189431686691e460b9a314c7090f760b9c3148668a1e706bc83b50ef89d243bc315862721e3176479f8678a1df13a450690dca1db080c17387090e161dac3a985510c56125a875c5b321d30df481b44938c56124c2a950e78f3e188a872c3e9082d33be29c8ceea1c71d0c3c150e18cc212ea86fc3e3082940fe297903f0bb1437627484caa1b717c429985d8a1b301c414550d78576187a86ac1fd0aa1434e39f87a0a1a3085c6d650cf81be0b9a866c74b21971d5c2574cef8b8e1562602c4490c3930066778c0507fa3002677c3ff080233ba864c3791c31431e753867aa18b1d4c24a50c387ba3a62646c5ef0cf52fc664c8c8d02fe2fc27d9c65d1f6535e61a6835c98a309e41388c50986730cc13a8d78a18314bc2a850bf8b7e19a285ec3dd0bb142ee2da8550a1730f742654c9b87ba177a616c47f09c50126010804898471a5430e4bf3985a2fcc64d818118451a4e34987cc985b30b468250b78d321efa85ac4e9099942ce010804b0d52) (ReplayFast.packedGroup 6 0xcd28f2d1e51e494a86300826b1e7e428a94fc2d70cb618fa94eceb321ed43161358f3f25251e0e87b90c50f0549be8c0926ea53708141018926a5330dbc25d526fa4de238a8c0c345230149369268666a52f08942cc529581d6125a949c6010c9619e280ac2d10dd24052948c381206d4a3e1a189a6a51b0d0c4d2528b8cb218fa944c2cf06753f4e0bb8fd306714a1e27686789edb14b43228f6ca38f0b4432987188ebb1dd43ae87530c9a11d427691c6a50b05bc26f92838c7218f4778855ca50318ec778527f8cbe0c4a93ec48521c149ee26d863ea4f326c41a189daa4ef0d0c4d4521380da064c9098194a36319741ce84baa31316dc87c51818686236a888c36f222109ae29986010bb107de8c491810d0a09ac0b7908d0326024c04883eb1db6137c0ca8f0703ee18d407e910f236149d61a189a0a4e70d0c4d65271868a49be1a3898ea313006400d9188a4db40dc8cc526b84064182934c4930929499e21783f2a4cb080c469526387023bd2930c65d0b1d497e1b4843707e5497631e83369fa705dc7e9525b835606bc19c525985ae0d5c19a5257841e0a2292ac33b24a70cd40da817682a30c740a8525186de036c76d83f8a49f10bc24e848108fe0fe2926c7b50ec23a62925c42f08dd492632b8598a48f19742cc524581ee007a921c3f9085e1062920c0fb094548fe1018948a47b02441b0523b9d3a127258fc4ed163d48de91b89c6a4731e5439f90f6a46f0cf451e485980022162411c001104548d6666855ea46719943415231867a293a917c2a704d947f6047809123f948b615881b506bd48ae0ea9229803603f2913c477244b01c4911d00f0cd9488619e8a46a43f0cf4528521d867a291290dc2d105cd48662318094a41f005c9074f2d81d63cb290bc15d0dad48560e78094a427074c07e52118c4a199a907c08d07f148361b883f8a01f1ed43de874d0eea403a905d1c909d248263b387d10cf1481e221861ca40b197425d472d8a66191439652038ea61e0a900c3710ab147fe0fc81eb0ab547f6136801d07f147a68f489daa34b16948ed91a50f9947ee08c84c2a203169488051f98c7218cc25d51f78b7a199a8fac59b0ab147ce0698176a3e307f42ae51ef8c5e125a8f6c0bd08dd47ae08184c2a3d30d1448751e78b62187a8e7d1cf13b147961a5815d066d478e2e2853923a91a1e2e28686a3c305741a5877f059e0cda8efc79323bb1e7c30e4e7989e639e28edc64b0bf219e28ecc52f21752c668c6861f045e15c258acb151631475e32c84baa3ab195c2c751d395a217e456550d1a1a2275a8e8c3451205473e1a2890c9cf30e2473c4b158bf22c52576c5f30c022bb28e6cf4907a12ce62f9860116712c5e2f98601162d2c2627484ed1611472e2f986011425472623b90dca38f125425683af0a35471600f82df2387122431f51c181de03ac43d51bf841e0a3a8dec345120d46ee1a288ec8f8702ac3e151b98a5e3eee2dc8fbaa36f427c5e14f2b9e56126a307c60f02b146d64e5833d148146ce04781dca3630d840a583128f8f1f1c33551af8be616c442b48f986fa3bd2474c8f911d146b62cc85910b920e8a578c7530f7a3dda575caeb15e146ae2e48590a35317cc1ae51a78f0e1f3c33d51a58f6e3dda8d1c5f9214546860d58094a33f27448cec34512093d6601b8f58a33715a442b51998f6a3dda402c0011009465e81e8550a32b190c75a5193854e0b2a738c7b50ccd350e8c78d42942b272c1a288fe8fcf1f9c4004a1183e20abc13649ff819a03fa4f1ca1513c628444ff84511ce1464619e834511e923e61a288f88fcf0d143f3518f868a0cf447950d1868a242a82ec2b30c21270e2dc892c91d3270c1a088e89a87238c1a089be8e63068c3984d358b3a417243bc64b10ed314669a8d4298673144619506d8b5a43422cbc64d20d90f7e21983de87730ee42cb50ef8be643ba84cc59f2131057e064815e89a711e4269424d853a09323c8c0210f2145a60f9916891cf06dc47350ab836e42aa032c02900c9443e0d6910ea31b1674830422d856e08b28c5c1bd0f593f5e0d88fd68f1700dc3c5404d8132013226bc1b709ad46068c0807684d70fd41f9801d06de406c135518984ce024c1f940038ada000a8c3c16f09c146160b7918389be18f419d5181810a021c133801d07e545fe22082b3012945f6225851aa2f70cf440d517986861ff2433c05f10ce3a644365177a24a1a5e34b8ea4a2eb05bc8a8517383d208928b8c2d7061d42ee10190baa2df1d0c3d3516d8b460804830516b855208aa8b4c2f50451459e0f48228a2cb3f947f1516387e23ef28b0c623210e19b27e5c63d0625183e0948fcb02b5001621d82b30bc6183a001c0030009457e220915d837a1442686c33d111d30661c0908a92f730644bd8d0c96db2db45e1515b817e02ec29449858b66261259fc5b30b4e16f459f4aeb8bf217cc57551598cbe14e42c75157816e0b2a84bc98515d216fc4b149858b8216f44c2495f87020df44af4aef8b3a16cc2d88aee95cb2ba484b8ae4a2ab15548a9d0d30c3d135e06d84d691c302b403a48dd91ba23841c088dea2a311fc26f514f8a8a007a42bc64310ad45362be911a8d0b07c4342514b81b6136c0bc48e78872136428848d58a8e0f9c2f348d191a2235446c820311c123560ff820111cd))) (q (q (ReplayFast.packedGroup 6 0x41dc1f09305230d4c0e0b793790c7a0cec342824b261618d4245863913ea02440e792c720ba064c27091ad081a0f6c93993551fee0f3c3ca859b0e7e4a6c86049f582de4c2c95a89f505ae3bbc19d8337002a0064158835724264864981809493eb05bc4fa8659211a12142848c8509c6412499ec3e525e527d6287816f26f218d431c863d09160cec19b90490d0a0ac40488611235a4dba4f9c9f5254227ca985c16f267a1274271901b26f24c241f286590c764c2a99ec47f26794de60b784e320360f84963851291030804440537786fa3e223c1c343135d1de64d6878313411b363668778a6eb434c3114783934a26744d4837d0b6611dc3c153738a66194c2f89371842e15c29b7c213136e263c4ea892d13a6085c1008d6ca6134c24777536d803203f29b5c43b22220fe290cc45b24314da636b9367a2061762208c3f920ee01b42318410a6cb143c93b4c2d82de30b29b1c3dd080949de93b89d2a6c34ab44e3535f816a015a946d28d139d4d7693989d6a6b7267c1a189c8a6b326941008950a6a73bbc19d801926a54d5e3af877aa6ab3f941d55353803a123c8585351897e130421e8510a69f1124202534d81fa0642965c01d25954d2e15b9114a19b11d48665317a0763eb40c9530d810e144a287c50f02de4c3498b531987b6436a7fcc6471ff135166a2851aa56f02f40ee809108d94a0695b8e989d530f6c75449df890e0e541b947fb857e25423f5c61f0f3e277c3ce450f8a1e1fec4e8450f8a1e1fec34185cb250215643f59319140e1f629a4c43907e9143e2878682a68f0afc30f5345890e18fa9a1c42f07e945862df82bf22c1485e2f992ce9e23057485a4a0587b6485a4efc7931d4e4aea287c9df0b8a1fec4e889cf09d2275c30591cb138e3a4c2878e8908a227624efcf1113be1fec4e449df8ff6277c502501fa03e3bd2502c9d1139e272c50289c68f4f1dd43d3533d82de4cf2942c44b088e29e2781c47909ce3c0a3fdd28506861fec9a14f119e224d0e98c8558a6830c6433a533f85f20cd2942d28f0d06166c2e585c5068649cc4d7899d135617cc228864b1dfa139427492851349412619d9049066d4c2600c9308a67b18f42469308a6771d243ce5337a66e269a99cc1e90b294cde15f8952942f1e7c3ce87931d4e19e433f8625142d4cd62f9864f0cf14cce1b08f06a66310e41f9532f86f23bd2996c539264d4cae96c89c8a03b197480e5261a4c24ca615b82249f0f0e741eb46f38de63e1a993c39d24c14a261259288a6470b44178501d873a1652502c47706f2111c9918f8907ba1d34502901ca64b11dc992532386f2111c991532586f2111c1ee9323892a10143a087509def3bdc3355321832206540578076a2630464898531f88ee3ac298ec44b263717cc30e44b3896618fa832c53920c942d623b90b4a63314fc29e92f4a62f1ee42ae5315a4ea272a989c2bf259d4c4632e8511096211042cc530f85ba0cd28a3c64f228d1fae0b5816702de14fc29e8edb0fd64bd2986c63b0a7e3bba985c63f190a4bca984c0fd25fd4c1e9638513260b10cc981c3e1081d4bee21c8512a5bb3a1c6b185191d214b2e00c848f25b54a0e97983349f7f02f479340a385420bb409880a31f7d483e6718da91786377c6a3800b1c193c460408f109f0304941864f11811a483c237840e9cf3112c22889dc940b13a45024a0b81f23c4403b8194940314cc2f885da93bf411c4ef49eb8b9615624efd2cb25061a0c7e78a0b13d6281c96e89df0b963a424efc49d0d06282c9418fcf25ba18e4240855908d227ac2e2860b074e278c50089df08a217cc7468a0789da13a44fc49df93ba277c7c089e09403280450389e51426472c73c4a0b894a4bec24e4a09889236d23f5c5110fd527ae50189fb13d6282450592c387ba4b0a980cf6f14014bfe973833725fb06bc0c852fb8c7218f4240855d1de2062c92152f98be6215a97bd2f3066d4bd6979801f02d63bba6a7cd4f1c8e146472552f385ba0b7c00f52f183a6065c0568152a5df14fc0fd52ed945e28b486d8a2aa5d719ac974c6490c8e288a973c191032a02bc0ee4f8188960f747c05243a486105a972c42f07f14b8e20b92e1816611ba941d04725054b7e2f98b4ca5bb3f3c28552db85ba14fc31f52d987ba43ba7c0c4e71f023a627aec0371eb92b8e225844715c544ae326912aa58b36d47bb52bb8a66180450b90a2a5074a3494792bb068649cc94192c4a5af171433a5283882e127494184a48f5313b43d48b4ca58b267c1ee92c4a5ab13b454f5245a48a128a940c5592502157a969c47309394b462798b4ca59f42247bb52cd8bf2169430e52cb8b36412a964c5950b2210fc1d152bba57610e44738511258f023c0de8f06a57745d490792bb07ee007491d52c5a1de26ba95dd24f093a129420c928383164a0a595d2a11ede4aec59552c388f213cc50684caa58313cc33c52bf9db2082a95ec15d09a14aee2f985d90c4a19ea95cc65702de42348c283e507c2137c342905d0c7246b243bc38910ed4ade3ac8762a56b03e42524b1f89d22c7a959c65f0a8a18fa594c4f309d22ca2958c68506694aa631c863525513bbe19d8eef066d4abe223851a9b4f369c11a8bc0a55b0d0c4ce52ab868626aa954c2210b312c962798b24a54f18ec19a52a58cba18fa951c2d706aa) (ReplayFast.packedGroup 6 0x1a0412882cf03920a1415682cb2012065c0c980df02ba2adc8ad84e5099e1d8c3b387070fa20b9c33c864f13790726377853b04ba17b42f4843b07e20dbc2ac92b90d020722377c53b04ba17b42f4807121b20f9c14682ad04120b2c04080bb003e05ac0c946d58a7609742f485ef0ab2166c91986d5055a0b2c8ad84e510ad1b5612e853b0bd217b421d83f106de156495c92330cca072618e801704de0a2c03581c884a30cec19a81670f59072628b85d71da60ce40b3809505220c9c6ef8dc90392094437786d49da70ae476987c1201214a42e3846a839305ec19c8e0d0312351c053819d03914ae612e82d720de1f0419a52398be63bf2507ca0f209909ce9ae92b904e614bc4c78643247109ce139834313b14d4e2dc892a831b411c0c64fdf89823f7c25d53339e920f5a990c52f1e450636230849d094a120420c840f031a4c82995c5d51c6d4c8676a85288bbf092c2ef531782de138a783cf071d61177e1ed85dea61702140418360a61314bc2ec53078b422d124b2c5b70b7216c44b24f0189e63c02982c10519c5283e50789e2a607197c2c853018b72256a97ac47708ea2a7a780c4791e012b6e1c08adaa5ab14949a652c789fa42323aac0eb0ea947763be91dca5734a2493c52b18c9a3dc433c528f8c9a193c51c4eef86aa0d5c77752898d02001293ac3431255421632684f308f2421433c4f05810e1452777c00502de3bbc7828015012a0f8427f918695b70df456d527388ee11e4586445d88ca117404a5103a2063ac291ccfbb124d484e2f984510b663bf28a7c65d0c7e150e2a1914ea3f70e7427291faa3cb13cc8cb4f719ee212ba8e6c343124d09ce2f98272a34f11dc8cbc7b50f661d8475391e509991f1e32187c6a21f0a5c05586f8a197432c3d950ed82de43b48464005800a1a0a876c5092091431e1b082b9056a164a857c2d10c9e1dfa7bac4870a864a9213bc4e9216a3dd478b42738b6209cc3cf877d0f26430413b89e2a07748e44f146f785261bda80ac64920293c4617290949e0f4d5c8454ef1a4063062393d0c70f390926023824889f701fc39384fa96570b5c95891709643193423c84f3210a19f250bd28f13a10016002928f000a27424fac15d0321264e2da90ec8ef317cc2da86790a1f1b8c860413d93c63cfc33f40058f0604f4002928d0a1e2c441a1932a8a1f267c96c89ac827b143c93b813d0f0509ee9398992827b143c09e8659000a09ec786928d13ea26b44c78779134217cc23b8a17164219d42e482132536182c6c34b218a5e0c6494d89972182193c16886b8942f16d449349f5962213a42f9834313ea09cc3ce8a171d4e0b5c99a89b693eb16d4496427b827a001413d8889134a26b44c7852f1f9e26840758b211e12265c3a582d70ebe3c44984427b9622001409e89f509d209ec29785f316420d0c4db82d7142e09cc2da834312592c8623b849109d2193c99a87cb0ec21ba485a82cf02ba4c22588c34313ad09ee7e7931484e714bc30f827304f6465c4f1413d827a05740028b110f071e0c4ec4b1193e62c844d189a5162226b2590c9f313ea0d0c4e689d7162319347c685f3241127d61a189ce882313a42768b20827b4d9409e80050a1627d458882d71de21042588c005027a27d4595834b066e0b3c4f98343132e268c4d789a5135a193c5884b2b800a04f44fa878324e627cc29785f30cfe1f2c3e6879313c6092c19d82cf0686265c4d189a50c9e11e43bf49f593ea0b5c32d92b526a527d650389f506960cdc16789b9139e275c4db89d9139a2c46297933508f2323a4faca0713ea275a4dcc64d0c9e26e24fac52f139e26dc4ec89cd0c9e3c5c2f984790f961e4c374928913c5231627484ed118927ce27492d4827b04f44f982df0c7a1d1a4f9c19125ce023c0d78f06827b4d94777813d00321d1c97f41f7a34e278a09ec13d06761a1477880050a1601540fb8411868610424f1c52f0bb510464d1929b134a13cc6ca41f7940e2f9c6ca8dbd046224b209ec0051dde007400c848f027a07dc22d840e83ef0014777801d0c6a0cdc1a5833b03f21a1412580150a1e104482e8357235a4d540fb844324ee4d74297831b0cea166c4f185db0c0217cc56649e38f2a1cfc860929b0f261e7c3c387cf26364c020fbcf7907a104f600e8eeb07f2493c04391cc800b05bc00281f70cb24234242850909c6278c92f82d705be4ccc9908fcf010a03f403b8193027a13020fbc16f260a18d431e847f091a0cec9818685264207dc96385132092021c18c80770626443c0c9400582de4bd400249e3a15e3bba002c16f260e05bc9bc863d1dde11fc2469213066e0d2c19d824b002a11cc4fa850f09c20f6c95c83e1000a11bc879819101be278c588816f09c2037c1ed8ff70f2a1d3c24b927513e52c4658884970ea21d2c3c38ea716552c469508b1093c73b5c93989e293eb05bc4fa930b0cb24234242850709c6497c1f984c100364c843a3813f027a0f4481d8192a61705bc98286350c7a11fc777833b066e4c0c00a868505624c840fb92c7262e41242898319087a0c4c09f83d083ef05bc0fb84e0a60b05bc80d84e3258e4bea981c16f261127d60b789f525eb19648468485190a138c1f292f3215e4bd24fad3030a1e26a41a189f4a60705bc9bc863d066e0cec98592b5091a484c77780152606)) (q (ReplayFast.packedGroup 6 0x4ee631d8633062100a6014819d00c54ede23b8498a76b197c2ca53b388fe120c0bc53b18a7e08242ad53af8662064a9d6c08523654eae0d58178a753065c0c980cd01f92cd60b680f303292ca616d817896132ca45848b34a74f06bc0c753a59b4a08c45dd53a38cc21ab608c84c0858f0b1c35653a1803e05ac97b539f890e0dca9cec11301b94e6e16b8db4a68b19849a2539981e63eda9c7cd9717d208c46df51c394fe0de45364dc5882e493c20c4d758cee36026b9c65d238530d60d7928f03b930ce9c78e3e84f330cc6e28c4504fa35ca13ac1bd066d09c61388dc718aa09e46bd427184ea09c413e8c4884eb30d413a8d74a72f0cfc4df53958866144a9c9c33d148525064a0833f124d4e4629e8558a71f398433b8e649da705b476950fd890a43f29c6c2a7055a17a29c5c1b302494e260f6820aa70f06cc0698122971700641054b678ebe40625a7cb8b19462d3c5b35385818a04225c5cb8b16de04d46694b8b825e04c45c542b1856209b29c1c36f07e14e06189830f037204929bfc6390ab94df631e849c802f14ec00b537b9786377c11a8da89e0b020c7825379823236d4817936f856a089a9b2d2fb09c54d0621e83a482cb05940c881ad01b94b561f2840e9beb2ed46f883b31be9460e1d88bda9b3b383471a86771c710fce246816d07e64cc427143f389ba137c1f9816d1db505a6284816909bd35de32f92070c7d35ae8c18938972736745c98d771ad54ae618980d70c7d4a3e042808306bd49166ef8d8304e23722910c6612385487e276869aa40f0b6490352158222054a7c0c1a91c1936767c08d9c802f005c2f4520f9d2a393433b8e90a40f0b6c00f4ded9bda2f3c11a8daea3070d344a05123856e089a882c9f314e11a6e321869a8cc7198c97350c9a4422742843ca51069a28c2591c4470a3d2c262768b22918f2c2446350699b52360c1188bc29fab28b43008a2a9f0308ec1178b9e9bc7111c1e24dad863a38da5e3cbc71bc608d46d64f298cc2122416d863e9c4b3a74922480f901e24b26f0c197032a073c0bc4db58cc23ca26d5c07108292c3e08c830c961718f418748c983aa14a2463cb0b09e62c3a462c8c5119213cc4634d9d9b3a35dc5d64d1d81ee127a57bd21f13b52b860ea868295af29041a68a2094bf1c4c3e649ed819e034431f49e58c864a3a4e2c0870122077242cc0d1032920760d88512900b074c90a47318b8e38da381c7031b3a08e45d6466383620642282c65b2681094618c830e802f14ec2ac89c5002e0944343868284a314ec2f6843b0c26082400b853b0bda10ec0458085011e0ab415b82b904a20fbc00f868302da12342e5866f09be453431f8513080f03542604251a1b211b429d85ed03920fc4288801b06de05e4203853b0bda436475b85d70d06172c33990e1093a1414331841109d213b4584825115ee432457046639c1e38947188dab1a3a372c6f0803b083e02ac0f187308a0b29c45568abb154213cc1c48e24880f0824170863f0cde1a0a00bc53b0ab214ec2f6843b138a07244f28663041217bc2cd8a5f0c2633bc2be865f0d02201400b88590a0a0fbc203450590b2197c1f88f8106de141440e8aab151a29ec224864d1b69005e00b83ef1046101e804801f15ae05b40358192802f197c1ed83f1002e0dbc7c080830a0a0b2c4f6828b00c2101a7c0d009012a01ac8824ad79f020252203cf770f6a1c8c19e8a3d147e112420348058d02276c40289d90cda422415d828b00d6025456b83ef1f0305a4280801f1da7123426f4ad787e20dbc15d828b00d6025456b85058a0a04842624ad794c2215a52fc53b0bda10ec4e2859b0392279433182090d0217bc0458085011e182415b82b90ba63b4c52f4a61939e13cc4e64a5f87e2006c0bc8eb706de127452f8ae30a2a2b5c530921e95af2b5c4ed4db5956e13cc77e4a6193da29847bb4ae3864a3e02530c1d50a52110c6da4a5f8cc22b8c26049ed867a29844f68a5e95af3ddc8438ad69da70fbc00f816d091a137c27e85250a420eac0c883d101e63d2256bc9d91d6e0fc400d836f02f2127456b830d064a07540c886d31847481c1e84ad795ae2b8e08c92d521c12b5e28a812514cf0754903852893db13cc42b49e580e243641f482ad0596020c0eb9104938b0a34144806b137b0ab4165466383921a0429d85ed0412198c2ac481d867a299a407c33d12811c0e11b8241173d1bbe4db834d137d198e21d853b0dde0fbc3318635091a007c02080430116000430985c710b2203c40e834d1d55198e1f7843b0a76198c304857b0c7e0b8489180132011198e21d86130116007c0b684df09fa149433191230c7d1bbe2cd81fd087617bc29d8eb707e2006c1b782e10c7e19042bd86130ba6021404781790dde110c293819101be1c0c4de923118461c22381c9db0cd21eec34a861d138a35e44dd46ef87a23d240ea85290322139406f86ef0e0626f619e82e705a22862381d0690e051bbe42b89da839314ec12e85e9039205bc8c18339057206f47ea46d593da111c4f2425188a22b8c56b41c9839214ec12e85e90bda10ec37783f106de156495c855d1d6e094434186370d0e172c33991670c263ae43e08085011e0a2c19c80530a22062425d9051241d072629d825d0bd217b421d86ef07e20dbc95c855d03fa005c36a83db0bde) (ReplayFast.packedGroup 6 0x153a608cc11030205f46124c119822060c6834bf799262fda64ec6111f22184a64bcbfd192e05fc6514c91992205fc64e4c93993e05fc6495169984205f46064d038302340a89cc5bb168144d611a8c42a21f0ae430846ff8db61bfa86dcbc30266338a17fcbb702663372015c22b044e0bfc7974021804200ac5cc410981920422869c0c902c1432e304825f0bd1410e85882649fdb131c0bb4ccb833a332a7f5c1bb02513e3e02e805b18153dfe0cd8f7f020d3e362ac820e9e2702d47f54ea581720f34237910708d210bc20b4e278a7217142ad4dbd83e20abc1124d61a2e602147a44d49850a08ac06b808f024533ee05b82a9059533960d6819099c3034c9c54c8f816a0772613c1290106015a603c43706d20eaa5ffc2ad1f3e3ae25e2c42d0846146a5a5c03700720bca571c3e909c521be0a088698196049a432c2b70455218e3a6912488ab107422a48618cb219d241ec47515e2125a41cc63909be138c1b89330905f323c33e48298c7a18dc25f481f8be6477486048118c3a434c2a748078be64a7498483fd0c391fb632f85410b211f8e21081a9221d1f861f784dc8dc706a41a786f88adf12242604427a3461b8c8c643298be6190c2998f7706ba215c98987b50f7606a43c987810d2a176c2b7803b0652109a37cc0ab08421be23efc52f0ed61e1c86d85508fbb477c2ec47db881a410a3ecc76f0f96146c30a86788faf15b42b38e268fab1df43a6855505ca1262349c64f0d263c5a362cf1309291a961308255000919060d580bd1eb5109625b84b121610d9e0c58176850b3cbc114421da2d20eac9aa801d05fe08a210cc42506ce0e2a0fcc26904ca07e42f341e580ca1a943c541518bc64172019cc07169608e45ff40238a7617a2009cda905da3832008c541200d0006000808d0112144c41e8043008200fc00886431e3e1ecc753883309da3dbc89c8e731b7a33ec66093d9054212a486580c5034a04c408381e504390046000808d0112144c419883d0086010401f803d006613b432687d9227239cc6de8cfb19821f5c01184a9026203143f08153037e004c430903310de14743b7876d0ec23a9c0f28e991f1a3dbc1b380111f1d004e254864d09da14743b7876d0e9a3a9c0f28ef51ede0d940088fec801705bc92e400181be02340448513107a010401f8013002a054407f80fd02f604b441984ed22721f646de8cfb1c6a052c0008d61014219049ec82a1001608646ff8d95041609bc14287911901190627687c720aa21820a8c08d0112144c0a8864110c61f64362880710d21f1c3ea93d910211f56020803f0f8e0d2c18b82d727ad1b163208863011a022428988010d8a0234044851322721f64040803f0faa1f8467d813303ba35823eac7d9184d1b1640083450c9a01046de803f19f6010c73984a91d4a200404480130faa03ec0bb812d1a5a06840648f4f0d7e1b3c36247d58c9a20f40208dbd007e33ec0218e7309523a9489c80f90faa04cc050819b0fbe19343e382a10fb91f5641e87c58c9a11c2320c08d0112144c3e28641100244e43ec847f09be054401f87d5068a1fb4785818719f61f840998d608fab44e43268043008200fc7398dbd19f612a47528345008211fc26f8089007e004c3ea8f0b02ea1f8c16b881f062d1f5601f8cfb002603ec80d81871ac204cc3ed464188fe19023e2c47f011a0224289883d09da1906403833d0f8905460a8844c8c0b388c2b48da8889b20f442987d90cb213b4419415182a2139431a844d10021f9c19e901b10311136272883d008600fc41c84e72269054641e86410c6600cc33587b50f661ef43b08ea70eea21940a882e90cbe20043ea884525261f1c34d884b0bde0a9430285e707b63a6441c83e91052146c28e844d033a1c7603f871d27b91f7633587bd0eea1ecc3ab87b50ec211e47fc8e990a3612bc02d841d1eb911ee062847b095d054643287dd107a190431a8151105e3c2c3f341518cca19ac3da874d007e00f482f847101be0542432c637011a0224021803f10ca20cc40584c30f8e14441a6881921da1f9a0a8c1bf02a1219604680890cc2144c43247dd8cca022402080130f8e0d2c3ee866115c51f765e287dd010202240ee866500820c7c67088330cba21148658da8978b1f74040808903ba1994046803f007a129c28993df063e33946a48bc4a7bf129c04486650082004c3e3834b15c54f7619e8352a7b70f6c2f34865808601046de8e732196219432f88110f8e4f66020803f1b7a0bb467d481f86961f1a3e2c7c5103d4f5e19e881e8f8b406c3e2519b85a60bba256c4750959432e2b6919a9d4b1f1c17690cb1d49218e41e84ed09d2218a613c0f9184d4f5627491a6a7a704c40978b8c977f2e7c2b68bbea7a30b5c80153cf8efa1e4c83090db93c607f4125828896c32d8478f4b198a5a1f2c3e687cf0efa1ddc34a8b188def401c12e92a6884f17e432290db0a66176c96692cf084e15c40f186f6a62716fc98946f781561bda69ac64b1a694f3603884168e0300dc3804007806e001a9e5c77d0aa94f2612a8338a78f32a45e1813119c54f162748f16a78702140438610a307023c048861087730ee45ea918317d14f0608f84c1268212fa9dfc11f062548869039220a77b044418951138da21b04889539da5e6007c079816b09124e729ddc0ad00ed)))) (q (q (q (ReplayFast.packedGroup 6 0x33a40998bc887cb0f9420b427d845e09f404e86e4a85f1974260542d829e015aa15c5330c0215c2a14c19f033a45028a9c2bf22a5509e2a0854504d94dce06a82e0a3bb17cc8ee90f6a60f17b42f382b30c251c9e393861c902317e44084f4180ba3d02958c0bb03b9495626080cb1fbd45b62d493729a6f098c0fd4cd986220c4c15a8f68973f34dc66c8133173d440e1ee91030bb1457e2969422a21b0b4c3745023890a408a870c387098132362958625191a17a2856cf9904253f2637d85ec9df719fc77d90d68d5b0ae40de835f032605bc8af84410a2a1ab47e4803f00860204198834b0bde1a045dc8fa10b3626f4145835d24f11ab67e482b9037a064c1af816f22be462c2208515032e0cc416b8d030a8243fc2f686ad08ba1062356c661270644341f886ad2451423e31d855884cf14ec9ff8ee121ca07ac14182669f5f15fc4324ceda1ea438408f908e97a73ebc46d497197a60ffc5e84961980233b24afc95f12c225c24b1cfe5074525864b0895f06f2258a4afc95f12c13f662f989e2849b078c7ec824c8a07140c294843109852d0612e93e30392495259fc0cd02ed2cf606681ab02ed1b7e27490ad099916ae36f8b3f168216dc2d58b3c96832cfc5a0854b167e4c1a83ec54927fd376e2d8835c975b2eb46ee83bd1bb50586016809b02fe41f40b051538b6a17e48a9916c871b193494392b10b2e1f44097838ca84b097414650fb889618726b8c37107ed2eae3be870521f615425cdcb9b1b86366c1188bee97372e6c5d5823f1ae142fe2df90bf1f0a0912a11c3810a9d508624383a10981507e9038218a83b189c24b5129873a44a24fbc39d098523ae00d80fa81cf039c07480eb11d5039e48e80e713ed506e2308418966710445994b2985ae2ca2a0cc6350c7a0c42a0bd1230bd150561c48574a8272f9c5f58677179950460f383bd17b528361ee8a0d099d20462ce852d1021503e86d8d46a3cb11e48f2540d87de179aa05c16b06760a0c0c74a058c6618dc12e9401140a0ceaa04c3db1b55501e1ed93cca80b4dd414485ef21ad4bee80d931704ea4beaa01c1bd0a25500612e85eca7ff0fa42f6426780e602140598eff04cd4ff620793a7882e02cc03950a18c7618cc1875099884206a43574fab857242821b3c0cd06cd1ace05386b2912f22541a6889695df13247d54ae5836a4e9a36fcae521322bbc579440d8c16184c21d85ec80f3103403c46a387c63fca350c1530635089613f82c8840f02141124027804e0ef435040359b7a3cdc1464025846207840128035040e1b7c3514f699e5e089a359c2990d651ec620f83af0f613b8629d855c8b1b0ab47f0438b817e0e2a10cc5890b1a18fa087c10f1dc208621c5c2ad1ed1001e003838a9f9b0ebc7e6410d9dc204321c7c4ab071d4fce21f83aaa72f06e4095429d834a0a7222ac61b08a91f0e30c87c29d77108475d50638796160c83183a4853b017414e86b2a3bf06ec09240a585563af201ac0a5006944d626c8eeaa16701ac0cb41e7a166079c5ea50b3875e0ecc5f04bf199624e5a37ec6fd17e135a6120823b1b2d34be514834d149134364cb834d1335264625884b71e5d2366513834d148d222e903902e90f321e444588df01d62362445c0e701d2264243cc88b10f203bc4434cbb88f24d9a658c343067a266a62bca9114fa477c5474bfb9a1a225a5facbf519612fe65fc8cbb08022fea5fcc40307fa2fe2350c0a50d421152628c05d27e530ee04c90b288ab0ff422a494592660cf44a2400d9eae001c006838a978f0cec0da833496ab2f1c61d8b55046e2d4a61dc239048230ea5e3cc57226a2d7a381c703178d2e166288b8517192e6e119823917352e066b48d2f04722e026b4c23f04662e0a5cec1fd22912e664a981c111a52e4606c8174971f2e645ce8d69171e2e645ce8d6917214fee05c8056a7f324b494d8954973b2e6411e823f04662e725c7c237171d4fde1dd8e6ca54b11f495253f58896147a64bc46d07b125ee4bd8c96a6cf0f749b384caa7e70a7438053f1844a16429f7c6370c76163a9f6cfd10bd535a611c8241047e35a25fbc28b04152dce5b98bf6a7d717cc98953e991c6243485d88d2a4bb16dc92e53e785020aac19d81b501294f969f2825925054f9600f817325ed4f8e29d801b04ba0b7c8038fbd067610ec0b983f0a7c309748a4828d016201d29efc53f041215729eec871249e4f329ecca43224e2a7a9ebc38121ed438e1f1840e8f830ae42f446a988761f02026c6a900991ca67d185908817102c87185548d731ae42a7421b852a086a392c7290e494e160d29384a3e747cc824538b8cbe0c5a287c50f20994dd62a085e8a6e3194c9b847df85761f7a81bc9ed003d39c681b8e70a443096419d519b877a37ca8c3d221003d42de9ba85549b470fa48c34ba9869a19242d68ba9216e3dda13ac1b704e935be24293829753085c8cd4b999ade2ea45cc4d6f9ade08d41188d7e9adf35bc11d8da2a4f713a45a64ef98c8e139c77c4f7188ea19347b784ed1ee149767599188a3bf11e485c5169863204640ab50aba4f60cea7c8c25d06720cd431d80d9215617b2681c441221d1bf67c88d0322d11b9637286fd058941ce2ce85f90c963bf27c8c18322d12c2e31a8b0a9a0f292c1a68a2a992707a41839072800710ac0014c2586f6) (ReplayFast.packedGroup 6 0x77c7c69013043a030c4a28e031c9e375c73b8d65034a017405394451efe10a428b85131d25251610a89448e3707a4532912312d2459c11380851e92083c011854b025a0ba49b7914503960eb40fe8215008a166c1e690630b963d7c2728ca716861c6c3218f6b1f0a199a653d12326de25a47448e031c9e33146eb8e77083e02ac0d280c500ba511238dd36f12d22d0c32186670f663a9c7fa90bf0856069438d8cbd1bf63744062805d288a0b0c949471b885625a430c8dc7194e37cc02e80c5005e0d94a228107089e1afc38d8384a17f391c30c8de89feb39b430c8df69ebf31445a186430cce1eec3758f5f1ed709144c54f5f98a23d7c30c8e470cee3a127afcde90cee37fa628ce891c06393c6628dd71d2602ac062842118a1348e1a68a4e80770d9401d4cd3a68a461a560cc551a821af46534a6583d23d2c9804a13806e29942558e851a5a3a4c5098dfe94cb39b46918e771bee284e02d87c28617392c2558e44839707a46b081cb061633d40f4803d22ce044410790131f190c2e0e5830b03d235848b38505041e3f6c8918cff14262b3c4ab8acd0b7e33f2509ca6314262b542f88ad294c717e44ad4a138b5a33f24a2cb430c8625142fc860114c925163df90bf12891efe531833d14251b769dc8f8c8617072c980403b807610ac7af42c597723e320e5c1cb03d2083c2e585170d05072e0f48c01044e024c047912312d2459c6b083cd0b3600f410785cb0046155c0e58f6b06160c1408c94a50a2a14a455f8abb12a62b041948abc83973584600916703d2083c2e5822705220ba49b791450b3604b40fe8215008a334c105826f19ba33ac053819d058a072c12286dd0dda1c7c3df8ff5067a3ddc4ed4cd399c6077c6694a1194220a2aa52c63f091b1234245801ea93738e430c8ddea60307a467ac20f0a723e3266ac63919a930060f48f4a92c330044b08cf5180535867a480850e7607a46b085878afe161c7c64d619ac2418c9804d619ac23d24042873b03d2526a67ac40319e9526ea4d820ea6033d24042873b03d216247c6515983d24dbc4b494a49cd707a48ac820e9b9f017402f8dce883b107c211841d1cd5186e30d86151c051f263e485289bab2b1c9808ad498a30694628429d806e38046ea8e4d01560a72a55c26f1ea952a609f80cb1ef20492a53c14705fa3582a52c1e9007a4a0c9c8820ea9473f84049948ca943172c7ed545ba8b64c1aa0ed18f11c534163a6941c999f500421d9006973b0aec5ce4ccb978e1eb2127c1e30536093a664c54904b617a20d1c1a30342066c0d28d04834733240cc81a3199d33266658cc8a93f0974145549d8b96218259dcb391675526e2e39158a93305cca4bc48d01b9418e1e590630b0600740298085044d115605583bb08a93f367e68c5398a6019a5c8c1b5065e2e42001c09900054406041809108dd362646888f31b1127ee27989fa8bb30ff42ec4ffda2023ff4500545da8ba3b3a103c20700a540de01e9036a92b121425f4893835e076a43ec0e710fa03bc44947c388461f0aa49ce890c2e37eaa48c35b25e64122a47d065044d523605f846ea917097401154898c6e18ec2c8548780e2490aa42c5a10a5a3092a41c3e91fe552064b18598a8ff120c07d537fa6fe12727dbc2db1f6d51f612d854903f551ee32584e90cf951e60a281d8a8ef4e347f0545f8896188a9bcc11902aa517c00c8489019e3ecc9bc5475886a11baa39c0b500a543fe903801f0a9243faa38c6450b5a19a2a37c5c719b551b66c18ddf045e36a2a35c31d02a951a621d83f0a8cf089c4b482a9050d51968098558a8c707bc10754618c7618e408f80dca8af1984a2b545f823203fc0aa545da6822ee2a2dc6091fe551661e38558a8af13047a6d419056a2d1a445d207111523cea2b88f28dff069c69642c5833a029c16286ff0395222e3308f4d1115515e1a688ec809302640244cd581ba150a652cca527a63352a2ac63b19b14a4e4ab929312b1514e4e4834511f951460898bb8a89f18dc260544d81aa4e5a52dc34d1edd27f61a68f16938327f419e8a5a91cb51344e0834111c951361a2833d11ed50ae07a801ea50f192ca15438f88520e3a865c64d250d148e0d8852287e700641f94fcd883e3f325f8c26f17e13ba609f8ee89e271514865414382863c4a3edc42f0fb5054621d8150967b061c59e4f8f80b23e3a79dc1b31e75512e01e8f1ca623121498852b985b64ae294cc369253146b632b91aca89307c49874f018c9a3c02959c2d92565494626d9250a88f084c0fd5143815e450a084c1a102115116114822705d20a443804fcb806e069435b4ed589b23b525a3c6351f95079e0f38b471ca5003e0078e20a88703dc2a15441879a21c2a1fcbc3287b3b247175211856a08aa738c3811ce13c8e957876f0ee21df43db92111e45403e856828e8db311d480746bb8576110c311468d89da44b223dc68d0d6d11c6274912c81e311d4323866b08e21ed43d987bd0e9a1d5c3ba905f1dea12bc23d851b005e066c09780f101521aec36c543b80d60302399c7330f6150e62f78856a86f25a419a5435844207eaa19c5f91632476a844d0890cd127d623b8f09099a037c4fa54319dae103aa08c52d26e1483e1a5920e968f50447364b458b923b325a1cb43168a18045a34b438be617e45a146e59a96)) (q (ReplayFast.packedGroup 6 0x19e4c290970b6a259a01dc4371ade3b5a01bc2f50431003601e8053010e0e8c00680190912507c103400d829a014c04380b920c602dc0418085220e053c004803d003e07cc10c81f1050e08840f983a30b12162c66d8485096217a4294800d1d460cec1ac828712f63622006c18f000a05e2004c1e90012014c042873b001a418c67a402d87624fda014ce631cea0ebc743400d83d2002402980850e76161c0048055001a00a40a68e2280530034004910718e600ec00680290152002402980850e7600f402a81e9040e39ac2bc865f025a0ba404b947300b200b464f8d5b018a108c38081a5034e35340338d58805b00ec0068029006e002488381e9040e015402980a9025a0ba404b819b020e32e46568423080600b4a55868e820f066c02c80c503ca1c0421186be807700340048053017239b2006c0290012441c0f4820700aa014c042873b1cd60ba405c9473001a00ec6ae8c7f197a082c13786bc80cf0c04a528cd31e0900ee022814d287d003601480a90012014c042873b00aa07a41038e6b0ac204b417480971d7e51cc883803b00ce042c1d787b1001a1cbc76f8107029a3182083c59b025a0ba41078bfd0b8a03143c58107185e069430c914115e5042e0338009220e31b2033c1e90012081c02a947300a6025c042873b0ac202a4014805900ce107c09682e91aa6066c38080c51966053470d40678f62043c395854b0d4e083413780668077380c6a08c551be6066c02c83af007500a60048053010a1cec0f482071cd63afc014810b021a3372087c403005a0ebc1b287b10e4a0e12086c00900a6021439d81e9040e39ac014810b0012014c05c8cff19ee186467883af14f1042e0048053010a1cec2bc81e9040e197c02a80b9010e020c75f9473008a00f4a5383050232529428a8ddf1c7214a4a1f861914f22afc1d790a4805352ac679800900aa04b4a399107192604fc65b8c731c8a355c0c180288153002475f80a91bee0a6473b40a99eaa0024a39810b01523594004910700aa014c05c81e9040e09bc74480850e761584086814d1c710436174810d0d7a1e2c63787330d8d04365fe8cb518a61ec2054c299021600f40048053010a1cec0f482071cd602a413785790cbe0ba405c808701063afca399107021a0c04a528cd315821b3c22a84130662145414e410d85320a946f4410b80123afc08582a5053204346498de8821b002475f8cdc8217002475f810b19be529c6f2410b852e33fc6498e4e8153002475f80a9053e0a646e340a99c060a4c6eb400983d21b7400482911e961cea004c6dd03d200247a5936e801b069c255810d071d002636e81e900123d2c4b440098dba07a47a58d610dba418c0e5800d034e0f34085814d025a05241d681e9007a45148b3822722460ba404780090152108408784ab000e02ac390410f821e02ac215410f8842069c01b871b1a4a345c6848d110c32017475d40a9825a38cc6ee8e21085a069c2558007014e3572006c6dd20c60f340858d61029a072c0f4810f07f61acc532914522ce25a4113936f015238ba004c7bf03162fda003c00d0012001a054c14d0206515c7a68093011e17bc0a480a900fa066c0d281a302c6354406684d9083902a60a6814908b202ac0548d3c88b3108c0a6810328ae024c04782e9025a0eb438d845904160a2c0c58d1a88b304b421182e90e3600dc01e88e10f7e3e3c68b86af0e0218643a280c308b2145c696850d208e03fa3dfc0cd083a007c8238eca8f4b016402f8c148e37016c7ae46cf8c7e0dbc81b44d589aa10e49c146bf9caa100c63b410f821e1ace36e810b1ac205340f48c01224638e220ecb29066a05e20b1c14d02064ee4174812d007a0dcc20e801f018603340d187c90e02144c0b144558bce2842087c6dd03d23d2c087442b815234fa0b1c05d00b6344a087c1e90dba44cc0858d61029a459c0e581030dba418c0f4822728ae3d34049808f05d24dbc4b49145079a04b40a483ad0b9e043c22a85290a2a131c26c81a30e363774693803700b603247a786bf0d821b3c0b187a508561acc6ae47a59b9a0cac721471ba6de040c0d18969006e108c38d8d1700b60324a2287218152350238dc7c300ba016c68744558bde008c01b851308aa353c0d28e311bfe1f0c02e8dca821f053408193b902920ba42f783ad007a0dcc00f80c3019a068c3e4851314262aa438d8e6f021e39f238dc6191bfd1b760858d61029a072c08181e92602459c9b786dc88ab2cec59c85f9166d0a766fb8df31bfe37e46fd8d1707fa2bba10ec6610539042e0f48a6522ce072c081803d043a1984085829d89822ee431e8cd28217087422a8a6522ce07a411380851e92083c253912312d2008c096829105d24dbc8a281cb020600f43d283c922b2141436e8f8d28ca077ca308ecf01862d0c89a810b1b9e1b0414e871b1bf6350421180a91eb10a76743842305391c6e30b898b0b5a1efa22aca6522ce07a411380851e92083c253912312d2008c09682e926de45140e5803d1c06393c7328cc5270a1b1c390871b0f4a0f241ca8f8d28ca3a547448c5128c2115476a8e808e3707a45329145044e02147a4820f025a072c0818ca717723b242ac421d83d22994891896922ce089c0428f49041e008c0968093011e0ba49b791450396040c0fe8045007a1c6c8ac85050dba) (ReplayFast.packedGroup 6 0x43625e9c2d7286e44c24cdcbd306820d1c4cd4b31a8323da2592cb25166105a6242816883f307e42f54cd381064c32662c47f0c7d32e67e38418996f40d43e54cb589da2ab2659c5430b21329e1aa8ca6995b3e0c4eb4ca786ae025264fc63914a6127a649c48109391f2616b87c8990b047c00f4c778c7212d49da4c738862258a637c1bd0129314662885b10cca375210ec11f043931b627e927c98bf0b6c9de47c98f920cda62ec2d7066e338418b4c5584424ed2629c16d292d31466288ac68fb313b482f874d0fb131462df895494270d144e949b3a5724e0237dc4871425134e27491751365133e1a58c8c870b526c717429d87024a72005c7b114e61bec6288a73143a192491b8f7700161ed43b08a79104a208453789c706862674629834b06a20d3c14e84cf14ed0a761a18f770f761a543da877d0be646bc8ec83850539133e12e86af06720cd41ed815d0c7a133c2698f0b09ca29b49c3882898a329cc50e923718a21bec005c16f0c923ddc3da879314f2271c1a1899d18a60d2c005833907b6092c12e8ff714ed314e7bb87b31d4e0d748d1904d0bde29d40088a7698a31bec3248f770f6a1d8453c8a6f14d6271c23b82d106861f54374899d070215345348c150c5130be27e9494897b130c25e83a1208130ae0388192984717cc3814c1581be1c92600c1d503223cec0aa4bf78c0e182404a44378c0e445c21b8ff28f171e2c7f94b8185be3f7a4f1c77b0ed2278a5acc0851d850ffe5ac8b8107fe0ff462d4b819c2e100c62e42a3854638541fe840316b52d6662f8e2b08023862216c42d03291aee35d8870967701c46f04b3985120a3459bc0b105952ca631c863d29012bce0da92fc8003000488e4aef800245fa574c00123410876000821c95cf0004a52448d8002123256fc00119a92b6e0008cd29583000487f4a6580023c7252bc0012855222e000888a94ab0004a484a538002510a2a1c0010a85284e000914e942300046764a0980023d6a1c5c0010715281e0008faa940700049f349fb80024f924c2c0011aed260e000901292e300048e24967800248ea4a2c001250519060008640924700049d048e180024e72402c001100921660008e2488bb000422e48538002481a427c0012679212e0009218908b0004979483380024bda411c00121e520660008fa69027000483b41c580020712405c001201120060008fac812b000404a47f380023ab200fc001003d1f9e0008e9c8fc3000475047df870222ba3e4cce106211f0e22c90068f7f139c3e247b191f61e9e1a289c68d2f1a5c931478b9dae16623a2c00100e224dc43893cd0c820652399c5b10d8d1cbe31594228e57080c2d188128e4b01c49e6819507b64af2390c07105191c0e34a87df0c3d1bee53c85b114f51b761ee903e8d9f11a472f46c7a522466235fca3d067e267235ece671cb2132469046b380022b8c0b983e906623f22357c25d254e5002353c47f0d4d002e00593168d4f00040b7931707de4bda347c63d262d176622086f48b0f2b7c56d8ae88a1b000424687e1003d136631f845980021bea22ac7a721f5113612c8071089a0dbc20b444d80024e8400f833110b11116000918520360964246442da756065a215c2f91b79107e05d9192883b08849814413a3ee16f450443b1817e3e8a1c7c0cb02490a8e4b88b5880070a8c00143858df218721acce231b5215b471c42938c7a513a0e6c3fd0995071e10b85a9228d01f60e6807d038d023630081f681172e046998b8d046234ea040c3170c7a1302020c5a50081010e26383f0808319142f89088807f139c8be403d80e20a3a009c01319c500562f787268003208c021808b0102010401e8015007e214c00085cb0fe60b2c1078b9280031a04000403f811a2114427804301160204020803f007a005433287f305960a4c2e7947117261eec3d9820b0f023a9c1ac880b061a0d2c8d1435990020cf440c884f22da212c0e487e6811b0234149400190c2000214ec5b10c924222149c04301160204020803d0fe60b2c381408d8116020400a85c70fe60b2c1078043008200f45c940898be21872021c84f01120004021803f21022ee42728c85053a1132044c84f01120a4c4194089909e1a04429808d0116010c01f8359071e02242b085f90c2639dc2558cfe8113190c42283850bde02221c7c823008600f42cd83d4870b19ac3dd86951046010c01e8c2286cb08ec5d340898086010401e85930fe6166c04492cf17d608d46e0408989ca022c0448043008200fc2f98677109615042cc865f06c20c2e1858cea86b3213c34088530c8619ac3d98ea7008601048ed8679108a17bc2c9859b0cca213c021804110ae476c96f85ef108a212c2a0913d0b310a4e021803f21022ee42728293053b0a748d28844853b010c0208fa1248e166ca1c42938d02214a10cc52d0b3a153a106c2630675081e12e9027067218ec16b81bd0f5a401a0f9c47f1d45079631d86370c7a16549a593ee8397179c2f682b32085069e0d38a53089629520d3c44708a2295a0d1c5cb2095060e2fa84450c3906062f881638bb21872086c53f03d2156a085c10b030205fc650410b97fa05f46154107924613cc49040a9940e27ec5014067a20e0024147400da0c6002466d800d1d9a38dc0338965212e2b9c2e1898280cf019c57991391319))) (q (q (ReplayFast.packedGroup 6 0x1e0c3fa86cb027248cc1a4892d0feb19241a189a122ee3cb46e589a3258e26921a4cc510fea309c137817b0c92199c3d98ea70f761a54401892d0ffe46a42f9921725be0d341a7861d058642641a44c2793b21fd63328491246604e462886490cce1ed438283231c861fd46138d5720120c7c53550098cca03ac90d81fd24693e9e03893a89aaf11ec3058d56984f192433387b30e1e0b445a585171d4e1eec34a8fa7184e29b4547883503063cb48d4921725be06a41a782c309f53e9e32486670f761e048b68731152e45dc55247f58c92199c3d98ea70f761a543fa4e438c922a6c7218fa7258e3a027c2c2bf13453a7649b8e21807a107c390447b8b8e388218fc047212d04e6248831f02f6314432486670f663a9c3dd86950f021fd48b6813913aa11ec365d3eb131d11ee3ff880304de33bc4e381832352485c1a78351069a0b0c23d41398cca0c8c1a181391f9e3a744d1413989221994191831f18a2192433387bb0f021a543d98ea70fea45b43de86cb0e1e1ed438293dd1f9e04e490d80df223e360c104885882730b4432481fd05ca04e40828aa514fe17cca37841314d91fd63f887f5125a0d0c3f1431f9f9e0c7a6e8c047178504e609c823105e512466e88f8518a2192433387b50efa12426e8cc510c9240247c28c510c92199c3da877d2182374481a852f0cca0c8c9f4810120853e166288f850c92402633387b50efa42927c2cdd11f9e3e12673c5d519cd3e1633283231d3a3dfa6e8cc510c92199c3dd87810f6a1df48098ac712aa45b45618dd109232294628900909223e126e8c8a50cca0c8c6e88e9d154537466e8932aa027314432486670f6a1df480990a5a14a220a809cc51202542e633387b50efa43040fe852f0f2642e42ef89aea027192433387b50efa43040fe852f0f26199419190090bbe404c10189c92522272c7e78e9d1399404e324852f125a404c9699014a17f0a34917828ea1732a6c7388a8aa14b229445591d9111d12462488a94a12f01545e15095a3822852840c87b068a223a83bc21713a9412e11a8dd8a087272c0748ca8a07f192433387b50efa43043a68fb4a06b0d149324de3808e378a809c94d1ce2252a804d27721823fd694d93f90402263a7efcfb51f9327344e4926313953ed610182e5129a417c4a74f859f0a2a8a35dc6bb0079230e86b82888fc717cc90b91a925be1f8c30e487d94fa0f7454840e790fa039c4614fad88a202227d5c60b1c713e9e4558f2d15693e8e6e389d49f430b4c4df449198a2192433387b50f261d3438288a50922274c50982d101d60b9c7848e7d03fa2abc94a908d090a05a4963816f262e18ac2ef933124524b9a675d0950a5e33960fe85de90d301ac04a4129825241444348ce4984f33ac61393049f0b2a548bb89d29c87390c54d4ceba60a04a443481ad19d53dfe4e6834512010dae1b5849c9b9f373c937400b8cca002a7aec64b1eb93c8e2db8f229ed7171c9964a378b8e28da20ec5450839148e05e852287e7006c1f947a580b61e92181c303289909f614a827c963316d458c4f5f8c724c427aec5b5286516b616f940a865316b41944f5b8cb24a62431ca991152218c5534f4f9e9e49da7acc343132d3d3e1398dca8bbf1c842ef93cc9e9b238c44781c113a13d2e4d0834711fd39961d0939e9be7396c6f986191cc93cee7bb8f1d98461eea45cc37d06f622e276fd18329113b2e0988cfc9d870e842cc4ebb83aa3952756d1cd1259186e30d94929d434aac4ea431f824e0c7a74ec12726093a4e89381bf0a3a13942224e81a462276273eca491ceb0cf44e94d77800a35da737caa320be2a52735ca9b20be2aa2733c5f3219539661c384ac9cab51ac82881909c9f05bc824431f8cca0c7c45593051551390e4ec91771551049e0938869093f120c24f4407880e18fa3d4c5f30f5138c64ea8345121138ae5e381f3067538966de83349c430e749d8853924c228da509ca13120d385677683d89bf306d43d64b25851209644b34b1f963e2c926fbc1e9051137a698792569bc3139434d4dc7867a292a0b8c1711b8e138431e82749b8f05c42714a1b873a371c31e811704ea130a322c6451435347631c8d1d1305375e23b90b89bab0b7ca4c433f867e291a6e8c65d073a11f492a902a9b9f00146e54dcd837a06e42614dcb99622fc44c74dc78cba0e747da47e1a6721f826c4c65d073a2ee42ca4a378cba44a250dc6470c9228da4ddc9bb067a286a6bbc9af067e293a6b2c92d068a234a6b0c0cb23bd34264b48d089ab702cc1454d59803e260c9a24ced891233b2690c59b225e157c07b8d209aaf17cc71c4d3f81e6314a67fc2d7257531b604f925f18d9314667f8d3f18a214e48fa4d518cd61ed43a6870523de0b9a67fccff1aa134ee244811f098133fe67f8d3b1aa716f44ad4d519aa2256a687c6330c7618e466c80cb024a023c0dc8d0e9aa316944ab4d4d8036344a684cd09044d34fe2df85ad159934f6042809308d934ee4a485bf14f134b611186109a4b4f0ca3a4d218b364e442ac86390c66299268dc53b1e51345e4b494169a27166c688c9830ab1343e29f822721413426154828899ff33bc6284cf381e64852678d393139933b633093c099bf18ec66f4ceb978632a409a8d4699bf4e242ad4cdd82ae51cc0aa4cdb810e02440ed4cd584ba) (ReplayFast.packedGroup 6 0xfc62882d524de199418e86490cd21eec3c081d30e62039432486690f761a543da874d068a27644e589c7068226fc4e6932f28a64be42f991a914c218741a5808881cb199418e86490cd21ed43dd878103a61cc434a874d11f624043f487e511fe238c48688d308ea40540c185350a6e3bd482f837f01ca4be490b84f9057a0b0c7a341d389de0d140e989d885ab00c401f82d488a74f7c4b34409a39e0dde2f98c0485ab127431c926f053f15740c0c20912cd03c61ee840881db11e453740e3980e0f42020cc23153500c60768041007e314432486690f6a1df4509926f006240fc07889ca806309bc32486690f6a1e4c3a6877d0f6614bc7ff929d218200c40c0845311c627343ff8fc91396038c230847506ee103c1a0871907b60b547fb93090d160a7c37944538c923c420c0c74d0c921c92076c03f18a21294937864914261244431904710421272044c9fb08864b52020c041007e04e40968c51011227444e689c713b211443d440898c92199c3d9870f05a22d2c33387bd0eea1eec34a87b1068a467448087e90e2e2432020c03f0c92314433487bb0f021a54076818119de17d447189d1139a272c4ec89d508ea0d1c0448ffd008245b4396834108a60b5437845f585a2285471883450dce1cb2277c8d3121a45b44844181827200fc0768c510cca411c0c084a5093a12043f3831d24864f7c7b18f531eca183a0c0d0470cca514c6778e31063a14cc32486690f761a543da87930ffa386c0c089d881db192462886690f7a1dd43da87bb104a1d746e786bf11c627444e688030ffe274c4e589d901da2d84071852f08ea0ddc374818505aa1c0c3e2851f0d1217dc2fa84ef08a61ac2412c64918a219a43da84a5208e12742398a131b9e14bc37488631043139c3f347fda02a0d14480847912051afe35f91bc8ebb1d34509852f0e4b3bdc16883450dd22854373c47512011afe3be86bb85ca4302273c2dd04b20cfe19d8bc7167d074e496916d13a903c687c89c6807f00fc09c864918a219a43da87050e9a03c419f81d2888b07f435d433f83aa199472a80df01e6417c4c189cd23e2486a0e9d2b5151e2a6c4e59315067a290497c84e509e6111454840f1807e04e40ea8c51256a03c40e9819120a21994a3541d38c9219a43da87930e9a1df406f8e6f20be14bc87b90c1070229fc6728c2681e3314409c92b5152a192433487b50efa43043a68fb5139500fe72186490272314433387b50e9a1d8401f80f115262a84538932f150611d482f80df067e24dc3928871279a074c55683e108dd03c601f8c510c92390c33387bd0eea1ecc38787bb0d2a05ec09c812d01e2139c35f8071244618bc23a8b4b106a29b4554818308a21d7430e46bf98a2199c3de87750f761a540bd8139025a00146bb86bf0306114430e86231282147c2fb80a7057e1fe43fe86e68ebb188c2fb851f014e1b9a273c6491c86314433387b50e9a00fc09c812d0f761a543de877501e2139c06f817b0eba29b453f89cd16464c9419e81bf27b11d7632486670f7a04b43ae86490cce1ef43ba87bb0d2a2082273d05f23863caa078c17b151e20c44168a6b0e2e2a6a01fc8251c8600fc5498aa108ea03c219fc005067e269a078cc5113a20b443968cef157500fe412803f18a2192472186670f7a1dd409c8f2d201a373a01fc8251c8604e47968c510c92199c3de87751b9e315c01f89cd05a20cf45218e9325ea1cb46778aa4807f11d467780f105a200fc3968a8681e311d432486670f7a1dd40bd80f113aa139c39689cf1d26218a01fccef0c92199c3de877505a20cf43968a4b1d262b3401f8ab098af1ef43ba87b50ec22a3c4e5833d14823a4c54884e718ad3cb662886490cce1eec3c087b50e9a037c0798f2d20be27344c191f11aa13cb64c18559153625342e3916d152d2096721882518a2192433387b50f261df45498aa1157239c423a852f21822a0c88681fd148e3c062ef8272904b1924721882518a2373c33387b50f2633ac0388a95154611d49114ef79396417c4e648259e02390c62886490cce1ef43ba87b50ec23d3c77b8aa3150a39f474988249def192433387bd0eea1ed43a6877d0a5e43047e482e5067a405477b8a8f148211e47498a909e03037c62886491c86199c3da874d0efa39bc7ef90c09def199c3da874d1ce2417c53f4e43a56a04e2412d0c3155d1c5e0c184510e2e1874311851f09de390a410c821104a29e4534928527ea43ec8be8623033e2f14721c5f71e71355e1a189cc984f27341a189a290c70b447d044918cd21ed429792d30dd104e609c8a2d02721244454471d84b22512248c49102724342248c13913ae314432486670f6a19947c184911532218c7968ab3258e1a0a248cc510c92199c3d987571f9e411c5538f011565104e7ac89b6863f46ec4db41398272314449c866d0f663a9c3dd8695145e203440489b7235217cc90b92df052e06a430e82c308421c7209cc31f0272420218fc4130272124462886490cce1eec3c08665064635948b68e3119de309c1a2831f138d309e18f88fa8827473c09cc13908261b2e4448343111d104e09c86cb18a2192433387bb0f02220c8b688a709221a5433283230be618742218e370b8e226420987f590e2226a373c51f1dee067c37346cb827222aa1a4c01d045104e691981390692)) (q (ReplayFast.packedGroup 6 0x2da23efc8b10fbe22d2459c8b31c7d299e50f8a4b869a28fa4c0d24b082d225e1ad889692eb0f9c230840e891705bc24583ef09c525060d78c8e9207024c91e48ff890e4a2a1dacb17162900b604280870c2500a6014802d1cb60ed4729437387de0dca205c44b081522fe2f98b1c87270da41c99306917722ec45f8b1291970e5425d48bf86f20df458048bb86f60df457a48b7868e243a457c3a7268220a244bc897115d22ce5e683b31c8922be28588c51c95218e15c840c904f142c413484f87ce17b2424d36509bd209e5848e34904b0e0458e48219fca1302404c5f320751ffe1f38fbc8ffb11dc38c47f7874207922fac5f5176d1f966618ecb17d11f862648bde8faf329409a813319151f562a086fb9ae61bec00f47c5a082446c81247a9877a0edc6f7475d97f22fd465747318e62111c22889748e632604224896e8e5f33dc83f8b6e8e5b14e4687472580da11ba38bc37d203d17de2fb871707760ef45f4471797c20efc7434703a7a62dc2379c8b7115e112c45946f19b1636bc1188bce8db31b64465844911751b9e76b909d20491b966de8faf00451b6e5768aea8db3111c22888be800736a46308e23000638e2366c6e50fae2e7a35fc40d0bd11ac676b857d20491aae3458eb9081a151c76d468b88b217a230dcd6317d204cc67e45f79cc6396c1e08bd486cb0d946988b97046a35ea1b2cda106ca35b22fad19b1bf502862fa8ba6813302640508c208beb36cc1de8db68a6f10c4a4644f99fca3b6c4b144ef97620ebc5d944eb8c7218d43f0431f8be61c9a007c00f063e304c5e0449188d2079a23dc61b1d2a380430c8e8688db12ac7144411882211b207cc0f91c3511b659384f316650c7e3fb83af1779074e05e846c827713b47ae413996863eaa07ccbc30766388a04dc51f0d9a04ea03ec661023230ba034cf050a5101068378543130900c60188a2d0062104c018831f01f204e428b812d03aa010403883fb02f609bc332831d1a8e318404d80690d561b6c03e409f88c221c2020c0310082074c628809f08f6287433687bb0d2a287c1bb8a2e813f00c407c81d318a2190c33487b50f26027c9768a1f07ba28920e9c1d301f200c409c8c51063e199497486690f6a1d3475d80df1442417c511404198a200c40e9849114520c7c2098643008112465148a1f0c8613e207cc0f9092200c46288dcf144e13ac4db8a21067a0d1450c88ed0bea489c51244eb944e288c4db8a21068a11d491288ec81f304e40188491063e373c07c93cd10e2447c81992e4892300c4513831f18a200c409c817b0cda1ef43ba87bb0d2a04b4404880d143e067c51741d38062390c18f403183a600c49ae44458c5612620e9c1d3006243421bfc16f1071074e018864902723144568923303aa074c49b89d701be19a416887b50f761c1434a844505cd074e018923303a604e47868a990c923144544837f13ae19a416887b50f761ecc7c1874d0ec21a549638ab308ee1c642958ad103aa3e244fa837909ca156453b88c90b8e110c204d1d30c390dfe018813903a63c3454c8a89158a0e04018864918a2275c33487b50efa0a6639787d4833f112c87d93f522fa188c5e28299033e3ce20e9c031154e074c55e813918a2199495a8a99107a037c75d41d380622b44426884902f6192409c812d18a2199c3dd87bd0d2a1dd40e98a8900e21b647218a98869f4f7c00041d3a7ea112c8be90fb033e188c27582991e71039623b8c151e11010633484ef0f6900c6018926f006204e42049232806300c40728c51027201047e7837f2466192433487bb0f02074c3248c510cd21ecc75387bb0d2a1ed43c9874d239e28542f99335209a4224805861d09ca0d441a780ab0886108424885350f623e241d7840f1dd6079c71181470985074e67781d28923145c25384c709f61f941a287fe86ff04e401880e518a248cc03881d5032e037c7e786490cd212441bf92c70a6d0dfe32486690f6a1d341bf8f09156912461bf8a9a8083314402086491426473c78e866880830394018813918a23c3424880710c9219a43dd80410bee0dfc56345f7a4ba506c005404180822a5229bc37f1d01124609c803101ca314432486690f6a1e4c3be84910a6e17d42fb86898a5e339486045f79572489c55745f5890a4c5c42790ec8a6f192433487b50f2633ac73e44919e1a124454a4535a3a2273a277c79319d50396072926f027248cc07284098c9231443c1837f0cd10a76299860126e1039607284ef006219246289453053a284c29a87b10cce1eec34a84088a6b11ec32486690f761e040e9429d942a1924628829c81cb48cc27780310c9204e4628853701ca19a462887b50e9a1e4c04f837f153629e4545879b15690dfe3d98ea70f761a5429a409f813e13f424285f524be4812072c64908f619a43da87bb0f661e4c34a8ea70bea03941bf85358be614d499a437f93b22ad41bf8acc8beb4b1c04f8e8126323e8a29bc4ef04de19246288537150a272441588270cd246e43dd87b30d2a3a9c3f190b88a6f48cc09c84ef18a2192427c8ac70cd217cc3dd88570d2a14d62728a6689f33acc9eb849089df3f3c01840e58f6a1e4c786887d01c912464e591b912990dfe2998477238d0b564e4826b867a28fa0c1d21d139d03961358a968113092c7fe403f81f2139c52b40318062) (q (ReplayFast.packedGroup 6 0x415a6bbd10700a602e420c4d6d84b24c3a672c37d06f629f265cc84f07ce0a0c20b4c018c7a2b6a571c49d28fe12924b2c071215a00f2498cc2107ce103a202c9310686101220ad23311ae199420a807115c60c8ca0d896495c700c446b841524663424332854b03aa0c7410789651992118429485ef1bc12596332854b0baa259471b44158cca105419182c92466152c6728e370baa118465c82131b0608ec9fc497597263ab220ac8d7256a48cc332854b082a11842ea89651b59105691980310cca152c57183e712ea105400585d5220e17da571c8d7006248cc0ea852915c619942a5831d0426339471b8d830cda173c3da85410e9a300466c8d6c98030d6c6008e0d01be2b5c78493589ae7096c3904d6d9842462c46a4d37882a179c2f6806d15dd34c60b5833a95c70fa427f8501082a01b404a945b0c7211640b68ae295d72bac2f34d0f87ce007a684c0710e4200f412b8fe1083133b66a880eb111117665a486390bb1126e1c0926909351436769850c99d7118c7934ce58b7216c4332854b24ea24c2528c54114a107e604983e3198a07e266cc16b01e60642662c3e3086a103a1c9c397072532ee3f384d8995f17542e7839b07a1329605c8f2691ab23542f48263003d29465fb8a5096930fa498b4a518bd2179c3528a508bb30fa45a48da302de05c42ec4c9183fa0d2c646855099171ef43ba87bb0d2a1ed43919001033d30866108922990b4e1c09182df066d235e46b8031190a350a501c25d229250944278845128a240c5014c85a4de473c12e884f190e376c1a58c84990f49bc2f785f9002238c2642c8452005308613189449827098c19f497d8bde004248ed27b18424372359c3e928021abc31c86b291af152c46b491b84ba0044304875c91e313b448f48df870225f246bd45311ae0d144e188d716c607f401883451eee3db44ea87b524e2350c3be801104ba155430483810eba4df450a48d78c862d8c0fe88d718a23ddc75a87b50a5e1c144eb88f124360a6406f84a51235235e46f85b10b72235a46fcb6303fa190c7bb8eb50f6a1eec3d9862d0efa1c1434a8ea70aaa0e0447182e701be12941a1852b11be464412e9007191a17bc48e834b23ce0cd415d81ed24ad304616e8c1096c7009450994531a8649bc5b18f7f27c231446098a15239e434429785f3182a411c29a4c1589e632ea609c6471ce12d8e6a1926f18a24f848688643253a0e047e78a1489330e0424c48c18a82261245ec5f9182522e61be8b6290ef14b443b48b5917a23041bc88b48fbf22e43ef4b7188862dc2609c5a3282130462a48d3697f3006c6764bd383924f725d9c5451765213e2a3884e8e37068438d468d8c9a1a325b8c4e525b905860cc8160940702c45014b618a5e4d9a594d401199e0fc214cc77d053126d610193ca932b09d42894929a78a49ec1a585ef0ded058e2f981628b7f0de46f14391a90a0e42223c5f91809101620285b126a5101649485bf13690e46957844706f64c8427484ed080a0e441e148d18406265214cc381053121e61c085548a0721e41a388d0804b3224012416585963c148ad411b89ca50e2088c08727862ca2012c665004a1a0a026c11f19b100967708b71009a199401285030aba18ec319853f0e5a04441928c15182242849c0811b17f104462ae853f0c6618ec31c898301e604440b28c128e5b2d8468445039b96009664883ad1dc22dc40268c510a9619942818c8b04de2f4c2ae86330a7e0c946848c150e5a338464381950a4e3f1c0124bd383aa2f4c62bc9830ab92f4e16b816b01e6044475780dc8a072dc402682d71dc23144332866118ae140c2ae853f0a7a321460a450383aa04642818bd3194e01ac9d7828c992319942e9855e99170b5c62b4c87832205ac4c14c578cda1ecc75387b50f264d7495d8ea0985f30149a78c218bde4f6a60ac3251789304e5fc8316982334243308bc5214206e45fcc2b11f160a225b8c04d16e2314433687b50f661e4c75390d11a8633fc7184bf589aa179a5efc0931e612f3e1108316978b18e4a2a4bc1a776056a5dec9ed01fd2ece16c943497631bec00f863d074213120aac11902a9087e10f86be89671984259902e973f098c42c4b979b3608bc6e1423b9b062f0c11d8dde809b3b840184049809a01225b8d26f27c2350a012cd831b5238bc0128bc296df06dc04a4b698cba25c25b2cd811b4a08bc6ec4b6192d22d2e10f8b38967f0aac1654ae195c2065a599c969267d2cb69d28d80964f08e46d04b2393062b9a0fdc63f03f61f9a348cfc71dda0a2a127cf3d0d22093a3c5c5410f152b7e997890094a30f8c04a49e393c643024bbc9770b6a2c1a51dc5f107ba1f7251cc95512961b1c4a6490f9b7a4dd2358c63b15bd19562e386b08ca3195451c865114751956329865516591b9611486e502191ea61158b8e88ab11549fa4341921e0d0452844ef9bea1ea42774b1788ba105258ad111082d22ee3f983d08b0f22ec2c34825904a2c1a1b9c373003d2456228844912292c4e6088c9117f92c066438b648de70e0478346d98bd217ac2a383f0891b1b643794373891a0dca576c459281a007a575c441260d038e071840e9363150499348b7916e26c24b0c459198922c61ca84c28faf4e1c82481b9066d1d7619a8bc706c10a8e3ae82a302622582381c7d70e06) (ReplayFast.packedGroup 6 0x2d5e5d08c3b187926ee11c89bb17962d5c59dcb8702c22de24ddcd070b52085c4dd417f96aa08bc5c28c3b11e605fc5bb8b75046e2dfa1c5c8611fb60e640d1868116760e2c44b80fd00060fcc77286d3192d0e2e2af8b3b0cb20e5425885590c7612dc25c8681166a4d441c58c531baa350a59dc55f096e082a59ac1b701ba007a394c085055a1ca2158c3310561243626383f891a3211419d4897820203ec068849c8f23043499447478a5e01c420c844311a118ce24291b08a470a5c30f43e582de097480442518cb609421d8c55103fa0a9a1c5c20916450d8e2c88595087e417218ac213059235fa06cc90d1155026608b91f28097214c18a4003800624dc61580cd0e8e01c40bd83fb04de152c06c85230e4243644c6898310e23d8c7a0836327220f947f083b1071605e476493cd20ea16645e992a301fa00c4096863329460eb42e5831d159e407c5df809900961e4462d46338a4643643908f41000630ac7b18937019a21c41d880d9130626349e6807107ca0e2c83a85992722027c34085d28a4703640018937185603343a380710a4626341f293cd22220ccc8fe90708a47000c49b8c2b019a315a06cc6330aba03640018937185603343a38071131a0f949e6852323fa05e2291c003126e30ac066898d272219bc06c81671fa61a0a06cc637000624dc61580cd00e21c8486c898d1ec621c41f28fe11e5a05e2001c523002e148c06c8747112e14ec4f680f3279a01c42f18e21213609fc4c488711fb63c741d68cef078e378c5e1937b00051d1e721898d1ae6007a06cc8970a46072406c8b3b0e8d036644b80d90d05225e29180710a4e005c86f82571015036603881950a46072429d86812942403406980db02da0364a39863f0cb219c432d8157278e225a291c8710a46404c7108071131a2cd4a4350138a4607549c893cd085e404c341501f97921e4463145238a46405629388708e8f4f3400d836f1f7e077404787470e89148e34189c5279a404c9c8900d138a148c1fc50138b9647b4438500d931a3882291ced30a4621c23ffc1c90ffd402e9c69066a013081c8c249b3864a26ca71dc84b10e11d4e32784e9247111162a98753088933a632685f3258111b671d846d19d1400684384151a5d2b7605a942c922336dc6fd823517c103be56e89e101de24427ffc4ed225531be2198c6e81bb18e431d80dc9ffb131c2854ff78cca48d23fbc7f70df53fd61ed85ef204a275a7f1c1bd10253f7e32b92d69fa7095422e88709f9317bc78247ff8a761acc12e900728021ffc4a288450d52409c5e3891b1d46230252fc64f05de297c78b4fb585ae2ccc62e4fb186964f427d5cedd16513ea631690ba9bdb314490b4b3fa6162cfa6cfc80524dd2f3e31e8635179d26a65638955057e26a25d7c25d1fa52636104801e93130c6c32d832484fb07b49b9422f9bda08bc12082391b3d08be5d78237174102063308080843708dc4c641e183c209f4117821a8c2f185c2b3823713113e866d993f913a607fc4d44da38982130c2428ee4921b24340e08abe9a6f275c101895884d300141344cb9a6d63ea23cbc4b10f2d0ee62fb8fe307712d2613a85148ecb409c31d94008c2b082465c8a57069d05c61f48b491b4605c431c85211a6d153e2978eb122061d8c3b2873f0e82153c30a93629f3f0e042da91dc871b13b423a838c9a2f168c2968572896f12dc2588ed884cf1ed43d987611d4e247210fc969043e345a0fcc3e904ce17649e681f89933040464c4f89865e41c27c1cf8311113e164e2802d2366184a7b1c08f1ec53e0e15f88aa9ec7020c1654f5984ae0a327a7c94f1e8f3e145544f4181263e7a79ed11124cd3ad60cb8eb503293ce6958808f1d793cc611b8bb687e344441f84f2d85560cd278ec9c523d93346339855e971332845c4813119a13c560cb8f11832a06ac6474f0d886a184a4d9c63513653c1e2208fb09e0b31441ae4eff81ba136214dc03905351b1631386c49def4e9c2344bc58c662f1277ac25917653b2e07f8cdc992b10e4288429b83c60a6c7a04c17851a107c1474b3b803601c41f28b3a924b042c685810b182e3252026c6390a7a0132478c4e911e124569d8801e9227244c48a8924809b1984429804d003d222e08f8e531116089a56cc5f315b13aee2748f151e113ad60d592b09ca7198472944efa86213ba759c7370f41111e2d384469d2714ec35f4e6f8b96141272ac4ed0a36381682c91da8d6b17e435a4de383d2345a355d38d0d552cc63058b431c0926067b280e2926b5064260492b88ee1b7a468d4070fb90a9e390803d054e3f844384887a0aa2aa2102c06f0181080610088d112550806100820512690c469c08f350e760c44047812491030b644b3487f930211a2186c65b16620c323d1c88110fe080c44346f98b3a1e8c85144f18b66378a150c59d20c217e42138d350ef61df41508ea70f3e476c30e861f09e21be2729c2db277d23ae475911e9c9744441fb49b38c7218f44d94e4387ce4f3242ccc9310b132de228868c8e4b32dc86541f9a1ca07e43928efe9beb3b5c20b4def8a8e51726f1c451103d212623f8848910308144404de197ee16426edd3d5139d010616b80409b67152c7fa4daf97ee17a26d6d1cb13ad369634585ed0876281a6d0c65f20560e7452985951b1708844b34d818c4a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30de23f848b108a4bea1a3cc3718a20d0c4e8834704de238c4e58f1f1b9e30e46e5817105ae376a61bc26f186e16c420a834318734c5436389c8986f256c2dc841515361b1c5454c339a1e103a5c4c26f24dd21fe05f887e96032c045c44c318d860a22617cf97051d30968f48c1d91ae284a5c0c01d0a922e0260bc20f03de2e0612d8b5096db007c4229220847308e400f4b518bd251a42f6478596da22623aac9490b6625523a4c0031a851c367f08d5a8e1735b4002423f8c7a2e0211cc1ed03d6494c7794107894e13b40834233969e2fea118c23104662d4411c8c30846708fc11947099b7a45ac14446ed82023f1c0a493a88bf702147cd44459f8e05247bc93b30325101e2428ea2854b1224203424584060e0417387090e161dac222424384061d520d2c2d10ca61c3c3a491c705e615cc239810321c1001e10b82d10ca614b410190bb0ef61e1438787490dda1c3417782f30ae2345c12182452436069415285fb058604c40034c139dce03f2604c2171a6916862ce85a114f12fde95a926e97b30afc4d64bd3832e3f1c3814b5d8a7617a4749802d20151a3e0b7868e8d3b275c62890c0813b1a74055809d16b92f2e9c88edc979305ac4278459128a37e42f44bc185f6420a5dfc64b08a21ad25ddc45121d6439a5d8cf9508312e9e3a48d16923b2a6c4a685b51eee1ed43d9877d0ec23a9c4e591b5142a42ec1f2852b0c56247454846e78a761b9c47f87c49747503c5c988829743114472a41cd88f213cc83991db0f961df43b081cd04312e361a2892c970f305c0cb4b858c924c8a1c5c17107151e467d7879082ab0c640aa4b8388623dca5bcc5411bdd2dde16d939896eb169c7d64b699a9a3b725afc2e9082901e605980788ca3033c07f45d98a8a31520d0c1a121a505c60b885d88c8b191432846a3836a3e22303c6070d452cce32e8bb08fb319343ec4821890e20822a3c2f516650e4e2a3839296af14b41c086b896a74ad419247f78a724ec45b486fb05ae1fda1c7c2d7071e2d0259dc2dd24ad2cd629990bc8e831a543a0876b184a0dec2958c2e81cb1d343b080e496630e3c77040699f9e118424e841908fe01cc7a9806896473e0c4414a3785e61c3c3bd46e384321df43cf877b1d4e17e48d1881123b61b8c30f45a58bf2169496749ffa12a238a4ddc49d094a18f42408c1314ad262e2f98ffe930f4a0478148778b6617e443b933b0c3900ce2e5803291674e3459b4891a67645b2446c4c3105215f48b24885994e00c2188c6350c7a120c188423384662d4a118cc37188608c45af48399aea361240ccf331f26458a3d1d04b177505de3d1817686130c247b447c782de17cc7ec930904960f6c347c68f06751d1e12a8e3a8adf17cc3a345098022275a250cbf7002111968669124880b34742ac439589b63a8a1c7c53b280208249f183ef003d0e2e001803105ae3bbc69c426788ee099a195c9d718a24a72162c4651e4d0aae3238c511df23aa4926428580061e0a13ec5f325890936066818b01f5087610b8da8823f047c4c5421b9166504c61983b31ce619dc73b41ff979208d46f240d7871e049406b84a082c30b241098fa10f0605841a18d7b02ff0afc49641619f421e0c93b927902c207fc0bf812d1eda26ac4c78dcf0a82372c1a29181134e1fe43369195191618ac4cf85d904ce26920bfcfa1042605fa0ffcfa1042605fc0ff927902c21e0c93b8fa11d5a3db44c786292302037c6e58ea1262a07548938197134a11dc126827d043a086a13ec31d082a2f02126cfa102c2084c2ea8d96843b0b5c7bb91e5232e47ec7a3421b9f42084c1648d7a83ff084c7d0817f131e4ad48c0417f864a360a0bbc88d112207fc4424161880a49e2026c04d1ca63442026ccef0ab2043402682288227157c0898d108273006410e41138066002451b81131ca63f6c0188138823f17e42f989868227077c7ed84890186006c00c8009146e00cc253811307320f240bb8661023e214c508831709ca0d2c0de8325025a013c0a68fb7012a3b5414882ab0f8e05820bbc033063905863058b4302c211ec6e0821b1c0505865a1860b16623a0c6808d671d1e029c02f819b20f1044e00c83cf01723d2408982c48067218432c80331a2215bc08f81768133053407e40338cb20e540198099292a413c242855f01a6263495f40dd974e3cc45f440998066058404c84b501ba05fc31d827d0ab505fe32c88610c7e260c0bbc1130635037625a865910c20bdc31f803301b902667ed8033072a2184340809905ae058408f812105f60cdc0bb817f19a10266430831b1fb600cc1ca88610d0233442ac863b1d9e0264089817f931a00120b0cecf0ab1037631c853f142100ce1ca83990cb21a0425c84b10abe12dc1c580330a2245740db80dd14ca20cc0798d4281bb2cd47c6403389621964430838b0632157c25b84b9072a00cc7a2944b1f1a03746ea816d1a8500ce25885090cb20e74430838b06320a142af84b709720e541cc81a30d020f64263812d075a51647ed863b04162c8c13780c31a7e3f5c0a989ff14aa412441c84e307f6118c3ed80331ad6319c0248b3b179500ce0bf8819065626ec0198c3b171a2dfc0b08bd8806700cc6268c69049a30724ddcb7518850cae4dd8b571a0e16a45ba8c0918720cac5274b7598762e0c5ba81611745) (ReplayFast.packedGroup 6 0x2dba1f5c44b13150e7e81e91d886db168c93542b18b6a15ba14ec5a90fd5063e14e87890f021e4c3e792ba82d30394438876f2021017e1f18cc50bcd01765988b4080b709743ff8b5c80b3200c8bc805b10a2016402f805d031e1ed43d987931d4e1774426881b27a20d2c78291a302d1016e401917900b200c402d884305620d143f442b1839245ea02dc059101a1924018885100b6017c46b85b10cd21ed43b0881b07ca20ec36b84d1106211e47e78834831f3c7c02cc0590fd20d14401416992fa211a02cc8550d0201620a8c63f066e444406d848e826705bc2458c370d4e05a452a405980b245e440140a98cae46aa02cc81b07d61cf405493cd00b232540994059a79a016c02c805d0122059c6058c2b032a09740e783f91b8a48a2099c73d07d602a49e6805b00b201740998c0b183630ac0ca825d04aa054460f844d031e0d8433b8c0e831f016c02c929f181a48340a589c482671cf402c805d02660cc462441339ada02a400181330d4a083c39041338e7a0fac054887102d638ec9e68059085e19045048ca510fe4364a4f815106663baca43920d24a23d6c888929f0256195c3378671108e3a6c5aa86cd0c1e220a054c73d00b2017c1f9805d188e09743d2816707d602a4272851110ba10cc4158c7908962142054c3f300be016439e8c7b00ba311c12c825d0f4a0ac4632833302ce02a41f5836d0266238447f839f23f104ce1f5841109a620fa054c43902660fac39e80a915ca063c7c786a30bc20fd41f8949f0cb641ea2f0c73d0f81063e198825d031e27141fa40a98e7a0fac21c87e51d6e01640998bfd0bc235c41fb83f50e720dbc21d89c5253e3d6c0c788010666392c32b88471d361ccc46288c701d602a2400c05900ba313c625867718891786a1281c90dee17847d547e580b6016402e934911ce097460544398e7a04cc21c87c1938a065a21cc73d00b2017c3d2805d188e0cc4632816704ba0fac1b6413387d61cf402f805900ba0fcc62387a5066209740b38c6502660db602c805f00ba311c82e851118fa19dc63d41338e7a1e9402f805907d60174623833102d6059c12a825904ba0ccc043892300b2017c099854306da211c3058c71044e30fa099c05f00b21e9459e8c2911fe04942858c0318f623140998f4916b50fce1f5873d07e610e43e083f71eb60fac41f87e510551f06a1281c907da305a1f9c3f5284a2e040e4820e87d71cf440d816f07ca1f040b787a500b6017402c8c0b04aa2004818816f0f4a064c02d805d00b2302c12c825507e60fac914933110b50fae40283eb1db520060b7819307c220143e0885b03622004793809490b740c476980fc8f833f3c3e04849851603f475a47c1832645440d888488e7b01c43e0873c89a7017c269885b21de217a3e0c83f10a201c43e0881b90360cf440147c187ca1f04415473d80be016441f886b0e7a21447fd882a90d720ec3af805b00be4062269c05b00be01647fd84d30e7a2d9c436485d80b621744398875141a21aa433c45928011f96428805f00b23fec269873d0ebe219a355c06b00e20f940b3816b04ba45242508b8108b21aaa3e0c4d310991ce6251903309020fda399cc41190615b463a472381d2223a269c05f00b201748108ffa893715fc89141df97a6077c3f243918062105424d866b068e269c39983470936099c209864907223c8c4ce439189ca235c1c884d3246d0e462db86690f6a1eec3de877d0e461ce43ba83908e670d1c20a899f09361a5e20a80310cd7167c24e463384ba1abc3b28df90bd5167e241847f09022e0400f449b84ce1054018849b14fa288453586490b6e19ac3dd87411535126e20a849b14d216dc672926c8937152c36385b70015099e133859f0e6610541a392eb0f6a18cc24d899f0d2e268224dc761082a00c446b87c105aa0f9424d8a808f831d8401888d70d2e1efc52083e509362a423dfc33d139518ce2cf8733082a2a0c34b8a928b3f099c97587b30e1e1ed43b087330062235c1a3859f134e289c95a88a3020a27445c2833d0696291c35786a704ba0f6c556863308f24af22cfc7b30eae235c3998031068e167c3e0891d132e26947fc87bf1e0605740df8f0f1111247646b80310f821ed43b087b30e664ad424d8a25123a228224dcff909363a6248ec8d700621f043ab870f0e66041478189cf170a0d2c37b85ef243d167e399859f137e1ecc7538a5b136d167e46b873304ce199419e859f14311cce133803111ae0d1c4d18733153e0f9467848d1867a2732399c2671542288c1a389a300623a7c4e687b3067a3a9c4948a428c670cec16e89668b3f4ad41918bfb02524c1224dc15d07b61d92133cfcf00620d1c1338a93123a2682133c64304ce0e043998f1f0f6a3cac3be874d09360b944ec4267882a00c446b83470a962a0c4cf8a1f1f9e29f478f87b31d4e099c51f8a6713fa4f142728a810c662a1c2cf8ba91471099e1f28a8109d2099c31d91a6917316dc45c47c1891605bc5cf88d0868f2fc45c483471926270c1378005068e30e407b8845173e308422c8ac10f821d7261cc3472056270a505c5b90b62256a4e1c34313860d1c1378005186e19941a180a922820d2c61c8c3b066e0b5c20a8a0b064530ee1378347068627440028c3702ba27347fc89ce987309bc1a38343000a30dc054850b1c69)) (q (ReplayFast.packedGroup 6 0x2a6454b853b004636f4054421b836e2a740038033151e1a04549894d1442432c3e68777043633bc54b421b953645b4a508a98836f001c08dc03113960cf4520811b2629001e54a8007153a00c40db8a970a822a6c2d88a210c9219a43dd869511ae10544e5834313420cf452083e504ba2ca476e9404836f2a6c2d88a210c9219a43dd8781117a2532003ca210c9e2a5454d894d0b6a001c54b86811526172432b81b713961efc1018a41262a285410d839d143607948638e4f12360cd45488a990e8e21f4877421b953616d45498a8f09da1de454c8541086e401c1f28609100a17bc28592dd08863bf20dbc68115261724510889d036e2a3c27681051d223fac67e41b78b921a041ce81b704360d6c726421b8cae08fc3eb942f1772130c24291d504ea3d9a0dbc65706962b5c11f87d7066e0cd45dc84c31b4606dc57791d4800f2a541d68a211536272c4a682d10b3a194c10b800704060db437083f90ef612a45d3415780222a620a8d1b50237072450a4107a0ee26da06ec43301b9028608d8343053e14e432f82d70c7e041c050811181de1f9a050ccef053e041c9378c510cca2d4c0508e36820f041c32f829f013a33bc08d8665068a236c1c592352596082a083c09d19de3c7c3da874d133e26844d1932f1339028633286cd061d027632f8539053e0b5c0778ae70c7e33bc08d809d000602842ae810706ae0d54751845d17620cea083c2d702a20cd47ca841681df082477a40a180062ef416b8f1f014203bc08383451232247c47891a6820f0d1449040ef8a16000c0778345020d03be32382d70c7e11cc78f87b30eae3a9c25790170cfa2d340818387069617bc18b855d0012086a050c50b14da441466091e501dd027632f8539053e0b5c16d863f08e633bc2a58561004a082457381571f2a0274050846914da44142858e611d0a3204087901681433c7c3da87610f620e3c0ae8a6914de29dc98f8a6a813b009432f8539053e0b5c677863f205a02742c1857f0012124407c82f903ce148410d409d823600947ca827f0cbe14e414f82d7041233bc16d863f1e3e1ed43a686650222014c1b3809d22e23174269938a813b197c16b8ae70c7e0ba41988ca708363c1c1c78469236e02842fa81e7064a0bec14a809d09f204b439780c30e361bfc380438f832a064c9158ed086cf0d14a298adf1429055e32f8539053e0b5c16d802504122b9c7258cef0c7e0cec19a8bc701b60d2c75184f9071e021c7a0805305160d9c8a1815701f20be475541578696197c75582f9060e055c3c2438fa5460b5c19a865f1fa22d24653859900d61c3400482f9060e003c21783ff15b229e216dc25d199e50043ff90ab07e10a7e111811b067a28fc08d829f19de3c7c3da874d067a46d4521932f14790a7e6e585390aba082408d8f1f0f6a1c140fe87e70a72197c31f863d059e433c251411b99de14e408d855d1e3e1eec34a8c51053e06046bb898f13b209bc0bf82c90c46271c22184ee853f276414f89c7139211248b0892c853f263c08d8539053d088e3a48dca823714e432f8c510cca088c1a582db0b8e1cf432a811b1d560be4366411b98a23c7c111834b0e72009439e87b31d4e0e3c08d8a611e491ce6111834b05b61ce429c865f18a21cf432a8eaa8e7b27648d489d68e73088c17c82db0b8e199429c865f0d9a0be41838003177a1ce4004910719f60a3a39cc157278e223a16dc2230a72197c628855b19de2f2c96482f91c6d088e11182db24de34e46e542db93b23c7c3d98ea70f6a1d844e787391399088e11189d91e3e1ecc75387b50ec20b6c39e89e70e7227a239ecf1f0f6a1d3416d89d90f663a9c3b0873d13de27e4677879b14d91cf639c89f1265e33bc4f0473989e64b446748ff51d2d0b6e29c82230cbe1cf408dc025041214e432f8f1f0f761a546288ae705b633bc012820913b2350c39c8aed0236143239cc9d7246e0ddc4e442238a72197c11187390006350c39ec2d713f60074573473984460996937838b1b95088e5308cef13b214e432f8f1f0f663a9c62892df10ae275c2f7902500461e2c11182210e7209940088d4284cb3c7c3d98ea725be275c62888570bde008c64382648e73000c13282d702a11cd633281608dc71c7c35b405980b21b8a150c05905410e0e02c83828e6701643f1419f80b2067a384c0591f9513ee02c84fa88af016422b470180b21c0236ac0591ead01fe02c807e8d6f016435b41a7834e291a187c65f05ae0c3c1a585390daa171c7e485908dab4d8432f82d7061e0d2c93f90650a723aac16b84b512c631cc0438053236d1b369b08ccd0b06002407c45d580461752317c65f276a34b42c742ff85fe35022a9ce790da909161c08203048a18b4317855324061262353d1670e111a9632c848709811a8e48194028c1f40741ce94510a8517864488b74878b011c2dd83c5136a1cd22eecef124c5134e0a08145032d122e0758d5088db1c2c49144398ff62692219c433046a09046df4433964e38021b8c36906e21662108c21101f9035617b80d51f8910be2368e1f18c638cc7e68e2885670acc2178a9a8567121432d8433073a17248d88ecd0a0e0bf42c98c9d05664a8c8da44339536121401987bf08222904272901b142910be24280331f6643d42728411952a3d7454b43f9a31a085c51b43f38866) (ReplayFast.packedGroup 6 0x563d884e926c20dcc00a85ef002248da00ac43314e6005491b8a79085a09749e8841105160d2c77d413381be1d12076c00b01da1a1c1b940ed8f4e29cc4a489c714f223ec9b0923707ca125c1cf8a76802b1ec41b9800b002a1a1c5394015a46e0dcc20d8015143a271c168864f14e229e40998a770a5e17cc7e78a6d09da399c87887cb07b61ba461680ec82670dcc20d8015138e28745388541026629bc9568fcf12365004536863d07b63c2c4c388988837271c50e8a7106e648dc2198a73255a0b44327841b0e0e124a20dc4910ec61e5424b8a6f0836472485a834b07b6057419c86af049629dc64d93cd14d1125e1f28a790f8e29da249c64f255a124439f90af247e124c90d44918a5614bc53b83e50022500453785ef07b6482a21bc56f14ed10ce1b986870015106e274843286e729d41b987b0834f0cf40d3437386e6106c21b8a768837002c340841a885f29dc5378a7125b229a220dc46914f210bc00583730ac21b6c3058e330ce63a3c20d8a78886f29e49b0800314e616842b744178392016a1b9ca790bf24d841b991a30f9648dc3d8877d039229cc8c68b9d0df10dce21b8a790bf24d842b0834b246e145c005825d20061abc19c863b05be0b7482088e702ba0dcc4a28a6f1eb6105a21bc00b0d0229c2219c477105d10be534844b14e110b62da8948883716a44a44417a10a29b21f8c8391b0d002e53d8f1f0f663a9c3da877d26c21ec41f88a7b246e09740e48a7300164f44208834b284a32340fe8c510aa1002e3d883f126c248dc0e4800b14f5104603593d105ae329c8138ccf02d611621f8c7b114f60fc478f87b50f261df46288a770a5e43040fe92371e02104453d83f11e3e1ed43c98a7718a2190c3dd869513ba201c53c441187e229ec53b852f0c863eec4a443ff834e0cf41fcc55313a10fc64e38a7314f64ab401887b114f63c7c3d98ea714ee29e40018949004a082491b8643209a0ca416b834b14ea248c7ba80a0871f17cc1b3438b8ba610121b3c7950f9a283a18fcf931dc1083616e820c861f0cf450c42db9cfa31448da86c705a90b06038842c85671ffc02e429f8e960b9424b42758e62252210dc883091a369c6ee41578a7a245204ec7b31d4e1ed43c98e3125764342044c0ef0a720b5c1378adb0139001e4e58a9b000e036c54e8f1f0f761a5462882e9105a0cf48da8089259e18747828857052e02ac21081a9036d022698a8089152e2a6c2f785f302ad036e50a8007262a25340448a9701b61a0454d821b19de1efc5208a950b6a172428280710ade2a64684825d1dce212210dca7d1536036c3408a9308962534003821b1532262c96c8a8f05662a4210dc089152e036c2e48ecd000e4c542a0821b151e407417a82f90f7e400c520421b9536022454b86811526112c98a821b1ffd036e4a68007153629ac2e080db063222740238055023719cc5f440db8d02022454b8007236a046c110931505ae272c54d894d14d6197c5498275152a080c2788a990a82409ca00863f01b6444400f427581123f7c54b411b8d02001c0448a970cbe45c41aa834b05ae29ac98a8a9b152632dc5478e531b6a285408d8a950b8a1fda08dca6b113a2a6c22889cb129a4c541e28ce501fa1d12044d315153602242f88a990236054454a4089a36a4c5400382d701122a7432d811b152a2a6c13a90a30f961f343c9877705b62a64160829e85b714ec16d42c18576046c54a8089153a15840038a9b0bae2804305824b051625342d49287046a0b048838bea858339bc2e5869117dd09d600382d70696400c54c82c1052e09d2160ca9b000e0b5c14fc29d129909d600382e9064e2a6c16b834b20062a6429983350496176c3c387cf23b606a41a9871f0f261e7c416823f0c3a16a44a6423f8156108435b4089800e0ba454d882d1e3e3c143dd834b0d2a46d419382d7047e2684801833501122a6211fd1a5035216949668297058210840dbc6e306a5046e54d854b0ac206dc08d8411129906de54d864b0bf2428c58c894c82372a6c2fc859d023606dc30e411b953617e42ce811b0c3e06de3cf877d13960db44a6411b884206a400382e9105a0a5c05586b70e3e1efc1a9400781522a743408a9b1442005454b8653000e29ac5498451236a046c54781b709ca1ad208dc00714d62a6c549845102362a5400a8877152d06de50a800714d62a6c549845102362a5400a8a97211a2a4427490728237005454b8a210236085c4a6411b823629f400a8a97000e29ac54d84470f421ddc3898a210ca6112435a84e50bf2169ca0a85710aea2a3c316838723d60bca08dd31500062852054c0a902362a52054c00714d606dc54d4015953602a454a800714d6005454e81b78b7a2884324841514fa19a43dd8741006102a600a811b1539005698a80a9152a1a0454981b715322884327800714d62a6c22885b3047e00542348ce51c3219cc72f423f81522a543408a93036e2a64510864f000e29ac54d84510b662a442748efd043717bc00891b4802b1acca418ad7002906de510864f000e29ac54d84510b6614bc90985f30ea61f7427284ed15220f6c7f88a8e8153001c5358a9b0d022a4c228894d0b821714510864f01522a6491c831f0ea613942768ad715222a3c3fb908d1e9502a62e28fda800f2a6c00381b7153a086c2f785f30bf2))) (q (q (ReplayFast.packedGroup 6 0x9241e280310cca0c8c33687bb0d2a425c0238bfb0ffe522c2f78c05113505461bd810504920d3401881fd13b2190c455848b02a1092600587830b7a0d3433687bb0dd60dec0fe800b000e190c1a78343111e3ab40bf8248869f33b44c7434d869a101402a434d820a0e2c202837b069a00c49378d4304121f9c9f19240869b10141c5837b020a19940188fdb0ba60d3444b834e869b181c7ed88eb17160e241a6440587160dec0828405006210cc30a8437041510ce1bd838b020a18544cd44219bea10c4970440586f612748238639090200c45a881eb12cd0f162e18d5287170414018853b07160dec3328fdb078a006400e81eb03da174c2ea8b510af625821e2c3c504160dea1e2c0310cd60e2e0828665071635dc18e810506f600c468e805f080a000c0058b8b1e6603e41c4c6551dc611f4532437b80623b84082436b9f262d421a6c00b064203e2082c34d208e002c082800706fa0e441a6864311ae16dc20a8e7106d622e453f436ba58e0d6c5338e3e869b002c08285b701b60d340038af126ed0d36082800b0b6e10541b58fcf26b60dec97486670f6a1df41a6436b8d2e04121a6cdb30aa904a681980da820b0d3451484330cca002c7e792b5154604a419188a5158e04142de8ce6869b002c3328031152a309493b8e7d07ca3c7c06d87b501ca1d343cd8a8484870f9406d418382e2036a070c791121d036e070844f0a6a036c28b8183048611a4001928c8487060c00580e101b62ad42288243144a25442e08e870b8a2ac42f0821715661b946db40db81b603840c1800b156a114422740db956a2abc1a68a9f01c2060c005853506d64ad406d8717089d0dae07088a106d6036c1218a25153e22840828183024e25440058047063601545b5436b8306002c1be89cf078a25421a6caaf069a2ac40708183001616cc7e780db06fa4774559854112a2273c101833d06d642dc52282bb08722ca476e914886d725440c1800b0b664774559853504060cf485b8a450576335421c434d81c2060c0058877069a108454f434d8306002c1be881084870d345588183139e002c070895108b622842778aad06d6036c12184f1155d0dae22d834d1f9e25440c1800b1142011c5588a9f071201545ed836b074d13c60708ab50306002c2d7853501b60d0c4d280031502111c75985be88b703843408aad06320d34558865b0306002c55a845109e2116c08c8bbf0bf238bc272888d1c71116e0708681155a2ad41a68ab10306116c00544f18306002c070886108b72e8454f434d81c20d343438aae869b2ad4070834d089f1a04556434d81c2145c1a689f30a16113c18c8e34889f25440c1800b1142011c02a8be6869b2544070834d08433f3c06d434d8306002c4e7820309e22acc2d9853517760cf415d8439148a1044a4f418381c214d42a98ab50ae22abc1a689510b6a060c55885c9073a368428289cf0272036c45080eb01fa330a0c1c0e10aa62ad42b88aaf12a216d441b84a70c9617e47ae8b1921463f3c0d480db03062a041c0915f10221df4210844f08961e7c29184fa830714d42b88aaf069a254455a9153134a17e43258b1921460d2c2da856f03062aca1a6cab50ae22abc29a8a250c9e4a342ba80710b422ac42fc859d0ade2acc438845b08861c9c1a5834d148a527c75c86f68b434a3429a857500e203842a98571155e2ad42e489510b6a15bc55985411a12407400a91728aeb2ad42b88aaf0aea16d44a8457581c2154c55a8571155e13bc5568a8108964a347e780db0702204455885c9144a193c8ee8ab30a8226c45c0901d0bde18247bd872722e60d348a48a448ae30384019855381c2154c2e581a3153e036c32684ef155a13b42b890cb1ffe1f3422187591cb20f3a2b8cab50bf233bc558455389de2abc2a98cb5153d154e28580e1156a25442da8f5d1d22172455841c386a6070c38f870889f309749e8841119220a32277c68101c1133e12e83350eba240c15c86d889273dbc8299262885f169c00543ad88b6098214bc4112849060e4e793d1243903860708ab3156a2adc07080311e3e1ecc75387bb0d2a0ba46288643242e4b7c826931b139e0cf414b81a9106e0d4c38f823e81c30eb455a8aaf099e10e455b80e1082a16c432186690f761e045128951117a124c0c185410bde0d746bc834b148a3eac21744cf956e2abc2d88ab70c8642242f781610b4a060e5588011030503860708aaf075b14d494681c9030503862a5816101c214d40fe8d091702259c55b8f1f0f6a31441d68203139d0eb6497896d053225e2070c9cf0a96058455b8f1f0f663a9c3da877d18a248742a8825d099e4f42017c02f01be0eb495a84a317f6167c1fd80e087db14ec7de8b5107da2064770426185ae329c19a833704c2059c04a445b88b6438a224c4490015134e1be800a892f452412e942514064a8c59b4493944a22f4558443988722ad2034c06909490d9e2f990c10e7e0d9a248c5a9031d10de2a4801904c60b7410693ff24a510ce1748c1c885f00c412e8339140650943558b62885b15bc139441b829a04021cfc0b928e90e0e21f8ec481c303ac0708382845b162c116801d07490dce45f8b1a81db003c005401584ae4e34145400b80161a0453880ed14de1ec400a8a7926c20dcc4a4416989d205a21b9c43314e603b42da8437085d) (ReplayFast.packedGroup 6 0x273419e8a4301c62a8c01f8aa70a5e2aa40728a7f129e01a42da91d90f3e1dec3b485f30f8e058c36e80da807f309c072803f0d022a844688a4304ba0f945c089cd01c62a8c5548c2701ca29fc4a7925700d216d415d879f28bd038e61380e31efe072467840e39efe2a9c55480e514fe00fc0718aa119e203d42e58115822a4b6406d411586fe156207accf101ca29fc55480e31542112c553803f00161a1c55285330b4e2dd42f88a3b0f3e1f7406d879307b6176c125868e81cb309c0728aa300063dfa072c94f139a00fc19e8343068a01a452189a312021e7c038868115422aa42da856f027e2a9c4f9825d293e3d7415d8aa50c3e17bc9ba40e38d0200fe555803f113e3dfc95a8f7f1556039455180e3139a001c1a18f7713461ed43d9877d0f260a647538a7f082a1a2408a8aa681cb253c6ab89a301af2734555833d068a290c48081c915522a9c018832901422a92034c77d00d20db4552403f9efe035c07a8aa3007e001c3218cf11e3e1ed4628929114fe1d34093800b027e036c0728ceb075a09ca09fc171155210b45534127a4ba4ddc0c18aa6807f03d401f8aa281eb035c4e68f7f067a290c0508aa5139a3c7c3d98ea70f6a1e4c1a189a3039233fc55340d781ea035c55140f5a5d210540718a7f007e39c4003403f8cca00fa06bc12d02a200c43328ee1129e04b41918a2319de0874552403f939a2aac7bf812d01ea0d1c1c889a31e3e31443da80d7154e00fc5d5833d01be290c12e84111d6a0a2a06bcaab1e3e1ed43be8c5101ae430207acaab01ea31445538f1f0f6a1df401f90c0822b13e49c940f59efe0d0c4d1849d0c72167c23f807110b230bc00a816481c716c455440d7807e2732034c0690b6a2aa2034c0691542080c19e8a430ec21df48608343154e268c12e8541155217b485d83db0c560d1486e8243120101a60348681155501a6101833d14861df42a585b921820d0c55389a304ba004455486430bde0d74844834b057637a201fc203129d000601f8681000100fe06b803f256a0c6c00080d7007e01a41ad8fcf256a049c823850b093a18d40d1867519d617247a480e3078e0a540bb940f1c1a4eb47c28d0704560d62034c13f094900fe000849d090212948238ae300d22d146a189bb007e37149fe87db058d01a62528ae3208e3f3c24e84810c7a18e431a814d00d21ebc6a189bb067e00fc342836280d319cc000cfcf208e036c00080f500d2097c07a8001068101a607a84a5022a0e240c693df00d1063600080d706b60c740c6411595c603d600080d7256a03d4191835b022a06368008e0c822b129424e8461256a3f3c677844501c503d695a8001208e035c7e7850b031a03d408a418da08e3f3c06b92b5024e00046778d210c8a33ac1908f4901c6110c41386690f7a1dd45fd90c921b6147a08ac35b022903d607a8b08822b0c8c8008e0e81eb099c58f4001a08e03d408a818d19d6035c251911f0c72120c00082ab00e20014610820d1bf22352155c197248630841318da4831b03d408a813fa08e216406b801d027e490c1318bc9041904fe038818b041a001208ac0f5256a06342528461283603dc619824d041903d682380f5094a259c27388b681eb035c018843712cd035e823813f01ea035c0d183250621035e155811508c2118c07a84a5093a18f406b818703ba06bc1a640d79f9e03d4155811508c2118c24e850b02ee3d2431e82131f42335c67080d703720d3619b8dca862333bc07a8fcf093a0c449bf42ab822a411c07a8ae3052b127431c8c9300e22164a439477185d097e86482ab11c9045608a8871027f03d45714115822a04fc6e7417784260b244628177164635f208ac49d022a103c1f380f508323f1c7e7863904be17a208ac49d0832103c2f285e307ce0f8c07a8fc71f9e1f9c07181f1235a26ca07ad2b5094a03d424e86350c7a0d3465d811504c6096c4cd4115869a045420c84a5192603d495a8fcf0d16067c7b2825f87a20e0c1ec4115894a324c82392b5022a0a5424e863908c2084c4f58682822b0d3425280f5093a18e431a863d197615741c5825f04b607c4425811502c20c645a3438b997607ec5d9821e869b4ad40cf834d249e4ff21a6d2b5033e127431e86390c6a1294823834d0712088465c93fc8713324c52b434d833e0b1e6499047256a3f3c4c09242852b00fc6a1419f9926411c252803f256a350a09fc18d00d1019631c8c0080bb0b5c02e4049809251cc024837b001236a475f81510cca002c0ad819f027e38dc6ef8d471c3632a4029829501560ebc88385d30106388c63085810afa442c201949b257e019413782c6833f0d3402480970cda1ef43ba87bb0d2a1ed4382837b001236a401c8151025a07f40828cdd01be0d0c124921b068a067c549415ba87a38da04bc51706f600246d480391d7e19940058e371bbe014c76482951c36441ca3985d3012e38bc6308d4708060ebc711857d1c72526c211942908ad01261a6837b03fa002c5e1909f0092056c06f838882b70544293815a871319b43da8249000d0126005837b1c6e03e45e1909f08620544096853708d211bc1fd808501664464630937b068601220cfca35133223bc0cf8003146508768b3821c82a30d341bd81fd00160f140a88883125a19b43da80a9069f03ac124cd051aa105460a8800b020a)) (q (ReplayFast.packedGroup 6 0x3ddc3dd86950811044e33281a9036e009410e8031014a044c026c46704121984636804d26862e0c2ab89df1a762632089c1a9036e00940fe8c51043a276419e80a508ce117c0188f770f6a19940508a4f0c16058c16b8ca70a42092419a8d9d01be0a0c5708324814b08740d48453006206dc01281fd0c8633bc05289d9067a044c5278163091622aa089c9d918a23ddc3da87610e9a23240ea84e50d360ed412489f501be036c8938e80814b06a46778113035233bc30584e50149044e6288f770f663a9c34d92df23a5029633288c90a520c946ce80a507090136026908f02260c940ea8cf31ab108760d4806f0f06087411c93130bde00c411f8f6b014108fe9f591d3262508e64d6821d0f0606a46288f770f761a5403783292636110c01889ab0142171c0898f86843b06dc3c18c511eee1eec34a806f001608744d68377133d06de0378239036e08769f58b10836f08e40d48003043a01bc6288f770f663a9c0db92df26b906de11f803105d2036c27b84f504f637b43fc898f05860af419e81b6847f31447bb87b31d4e190c826827a84730a140d4421d84ca06a632180311e3e1ecc75387bb0d2a0ba40178c5100de2b144208ac71bda4c6c82692df057a06a411f871f06a600bc73a41fb805e284a099c16f0f7102a681180da80df2e34469802f12aa256c756826f101e072478f87b31d4e1eec34a8c510fe21ccc4ac402f84ce07f4099821d005e01bc31a863d047218e43f38b4b03f501be125826701523c7c017813308fe036c10e806f0b3e1ed43c987b308fa11cc139852f1a6d09ce64d89d705c600fc323871884cf04cc017821d00de167c78f87b50efa314434e8bab01be129211cc02f026601bc10e859f006107ce14488b3051904ce24e802e8153099c054813300623c7c16b87b703e601bc5448133843a00bc037866a815301bc545402f941608e4054813311ae0874018806f1eee1ed43b0802f07ca18cc06d8eb7099e0f6c5028f4309e618f427284bb14fd00be054806f0266287c017894a815304cc0548a0b0d8d08e6054813398a2001c3638133000e08e4133c06f05a908e610e8f1f0f663a9c3da87610efa314403782d727a20974813834b02ba3c1464685ef0bd60f6c36b80db07ca43545b1413380de3c7c00381330f6e0b5416b8a89151607ce321838e82673c7c3da877d18a2508c3128f1f0f6a31441c082990655027e7ee8fc7051d01be037809f00163c7c3da8c5121d2001a037c21d04e60aac20a81331b8a01c4037413384e6099c78f87b518a208740f9803d21b207f412a8133175507ce13982671e3e1ed462881f303fa2eac06f911f2066128c241823883e70874592827280df0b5c3328dc500de0a0419d8bc7058207cc20784a3052a0cfa160c2d725462f1c22e868284e70aac04f800b04ce3c7c3da8c5105820c4419e8a5d1f9e09cc52c837d27950c4613383451e3e1ed43c9852f043a31443be90c103fa177c04f800b23120b0418888f51f9e23da188c33d04cd0b0678f87b50e9a027c00588f905820aac133877d18a20c4406f86bb067a40cc52c431186223c7c3da82ab04ce1e4c3be8c51043a2eac19e82730d125072188c34504cd0b06133833d04ce3c7c3da8c510622037c5d5820305823f3c4a183410622037c1338c511e3e1ed42978bab01b61ecc323847906410d061338f1f0f6a314418880df1756080c15589468623099c188820305820aac25189470a5e099c1018fcf128611cc1338f1f0f66191c190c2e30e310c4610e8c511e3e1ed413382ab05820c443be8320862301c4188911f24850c4603880df175607f485f801d24850b0678f87b50e9a027c00580db26ee0aac13387930efa314410e8a590d124642155c267082a3c7c3da8c51043a152c18881fd1756037c77382ab0582087416b825d25462f1c3a28bae8583152c10e82670622314478f87b503fa0aac7738bab01be0b046a142ab8556083a188c21d1a12087424b8d4282a309740a8409f8622087404f84150a960d0412e8437041e05421a0c09f1a850c46188809f1e3e1ed43be8c5121824342190d0c111d10c4604f903504cd027e10e8665013e1a0a169c16b01f90b1e0758006852b4b544fd83e1110909ce101894684cf0a54139826708290aae12d907c84cf099c6a1429584e63c7c3da877d18a208742a580711a120ec4295801510e23f847cc427393ae08746288f3b13b1099e4ec8f1f0f761a543da877d18a2087412e82d72546496419d86b3109e3a8c46086bf0a5615440fe82890576321c8f3425f89ba036a121d15101b508762a58734805f152c017416185d22b5c1c08a4a805f0ba40188b5f0c9219940b0802f067a276410e81fd212627241c0866b2369087617480310cca0cf44ec82d30c9216e433487b30e1e1eec3c0831d06b61bbc6bc88bd05de17bc4ea8215043a4dd2017ca4f0c9216e4174866511ae00c433487b50efa05840828b5f147e205c4df89b521760a6410183750a6246d40178628843b2d94596825722ad079e84680da831b0de4005418396362bd41b98b6082ef449c06d417182d6219a0b2c59b06c5058e54d8111027e259a0a8d2a3167104fe16b820904b21cb4977411185ae044483241279c3a385c2648d1881eb053402a40e582a62d3c59140e396f613245e8406983ce0f44005403f9efe) (q (ReplayFast.packedGroup 6 0x9ac01f8fcf000d0ebe13581f2859b0cec19c81bd05990dc60e4806f02de0ebc272868305c60c24292819300d6025412a823906760ce45b6863d0c6e340c15a832107b60dc486281fa80930f74135804921890ec623b81f2875f05bc194c3290046036c1b78b6c865305bc19443ad82de0e8680a8c2a84fb09f445a439fa6c645bc98d43998586097a1c8c5f3013908965f687e116fd017e2da82252586017a1c7c0df02510e2e217837712b50e2618f832880170f0c0054383875e002a1bfc3b300150df61db800a86f70ef400543798782002a023c04700150dde2d7800a86eb16ec00543738776002a1b5c3bf00150d76228800a86a71704005434f8b66002a1a3c4c70a290d06263848e867f131c2884331898e0fd2195c4c707ed05e6263817881b7137c06d432989c2036a190c4e301b50c7e1f480da863b136c06d431187de036a184c4ff01b50b8e28080da85b7141c06d42c589fa036a0b9c17301b505be0b780da8587121406d42c1a1221e5a09fc08f0e5103be077813e84ff09fc90842bd879a0e7a116c43f0459038607086e485571974a104295828a2f02142cfb50f910a0e2a18b328503321c6a1427f856a0c2213ec54b0fbd09ee221940884e7112c87d8efd1b021e7a135c5330c962cd41ee84770f2a4da48f092a084cf166c2d487f703f5079e27284e903cd09966f38d15099237aa130c63917e900a61e780290015095e2fb800a84931ebc026423f88ee1bca11cc2df1a61060e2158126811b192c04640f981f2002a0b6c16d01b5003e00781828453003c1b94225801e25da10ec00f1591082600788ac83f7003c56741f9801e2bda0f9c00f153906de00788248353003c2c34181801e2d0a0b1c00f24e5056e00792788267003c8f44113801e2c32087c00f15a9041e0078af4820b003c57d40d7801e2a3204ec00f160d025e00789da80df003c5694065801e28c202fc00f12fd016e007895c8063003c58e402fa7920252012c3312459008e76980da802f11fc06d400f801e017c02d809700060604012400f801e008c8da400f820a00bc78f87b31d4e1eec34a809700be016c0018025041200c4011800f002e27247d191a509ca143453080650139005e78f87b5012e016c02f8003004a07f40118017069e2fea00bc02f1e3e1ed4382805b012e017c001802503fa00c400b828318a20824037866515c2037c07982e7107a0b3c6ac80d6820b008c740402f8062017c04b853b001e016c00180251bc6199418e8da900de00bc10b8023061e041a017c03100be025c29d800f00b6000c0128de30cca0c746d48017050609fc011835b00de00bc68387a31bb2316411b8e110ba60f341e58e071c16043c7044097805e008c73e401580e2342410785491992096c00a840c80bf372c011c05b0062008c04b8ee124660724099805f1f260fb202fc1c90f7214ec02f82c5283609847ca8bc8814b36f41149211261d025e39a8665001e00bc2e780970d4e01bc18e8ac320da28a204bc031001e016c39a82d704ba409c951816b012d01262748a928047016c007803100460414024825d052e4a8c773809788b21afa024c7350047016c00780310392012418f8e9300460ae44a2405b801e00c493781fb00b6463c04b40a1a20e3afc7cc4097812e00bc4e9409da3b6111c2728a110015025e018926f001e016c6a14089873222ea007c0970062150404480a5001e0274a00400f806202942a0825d014200bc0078edd16520f9450940a183e600c204ec3e7108a246a044c08905ae0292044c00f0e6a003c01880890226028404e41138062150432f80a5022318fc667940102b64e0a052c02f001e39f2044c0310112150432f863f08e63c7c0078111014a056c08990c882b7500412e90aa82270224007802f09da2702052c031001e3c7c2a0865f0c7e11cc044802f0222029426d90271cf902963d98ea7014904463d98ea70f6a1d8401780db163e132c1ed80a59fe617bc5a640898062025c0508089246502862a08085011e095c6d740898062022404b800f013b181c01786651cfa284c00893d104ba104440586ad058214a2044c089012f003c39a40898062150487e92a5268a00c42a08b2905b6003e0188541001e028468d8089004a025c9a290fd131a0daa04bc00f014233bc31e82d710a60e849d1800b00de199402a8bfb064a3742044c031001e02849198ee11a36150404482d910a6343c732408999de3f6c6bb865f0a8218fc3ea81eb1e26008c2be806908ba04846e68bce80933ccc7fb400f806201bc33280e1011233bc00585c3012e0c7402489d113b2114404e815b001e11a40fc8f7d01b5003e0078da70afa2eb41128022813b3f6c01840978cca0c740378cef0016170c01880e10a82025c8db947726f50226a37837a80fb006400d888a806300c4919404d8772002a018c031009a49ba018c04d1a8600c40d4804d18a23ddc16b80890139013632181a900de06dc01281fd043a00c4026800b014a276474081630112122c0188c511eee1ecc75387b50f2601f45828cff160501f67bb87b50e9a1e6c99780db115601f401f40a5806231440528f770f761a541948377150e2724044826a814b00c46288f770f761a544eb833d1512111c5658a4d01130444044404d843a06a401881b7004a19940528443009a02840898c5104fa) (ReplayFast.packedGroup 6 0x1aac19c421d9f52264a104c00f067a291c4a9865910c200cc2e48ab91576080c2138d350696085410b9171144d03660ec80d91931081e343800e83f70afc51741f99c7e39141bf8bcc83ef0b241858f4f04c907ce5f98279119d061e0c381d883af003c2e48d8883ab182c1c993f283a311a474281b7a50a0d7454541a9801e068c234409f829a027a0c1c0f504ad0606340800e82e318f4715416b908a13620b2c0171309058e0478f2082b71934835905e827b146c362912c826711d43268718824f40b402d92010641044e18f8389064218e4575410f89ca036a007c00f0265041e0de833e820b139427480a881ef11d45ab40f19bee495a06bced7081e02762108468812f0d4c3aa405b80b60c8203ac25d066a0b7416f86af012e343c03a409784ba0cd416f83390d5e020c7f68311108902560b780da811b34ac74584c91cfd022600c82dd1de607ac5e38fec80df06c419f406597ba13245f1400f801e07e202fc4b100d1016e99880da8063006400e85490061010627482728063007c131868b0bda00be21d80428047110419f400f82b61a0c007816702d6008c017806f00620d54208949f1d7a0b2c3e186ad22b500c63d687c2805f003c0118025069605bc0b3815d00b60874017907b21b2043c0188fcf13ca035c1ee85f3209a3cfc98440318a5e017a017c5d7001e008c1978683004a05bc0b38355005e3f3c330808900ca00c423b8040811301c486c8b15162e3d044864065805e3f3c02d821d0a5e003c0b7815d00bf17cc06b83dd26d207ca017c03f00460d2c007816f02ba2c82011c0231f9e003c0b7805f004600bc9be8334805f1a0c7e7800f02de059c0ae805b043a092c12e806f0a5e3f4c04687990f0e1d9c3e78eb1020a33a404e4023801e05bc0119003066a01bc12a802f0083016c10e852f001e05bc0b3815d0d0607cc133910326d2035c1ed845d1b5500be23b80068047003c0b783b1001e0ccc0b7815d00461d8c017806f02e20f6c36b8006805f1e843b18eb101ae436415d810f04ce134413d86208047016c04b82d7043a00bc037852f004500be39f87070d06016c04b82cf001e059c10e802f03fa0b9c06f81f3021e03ac8c6820903f6075485984a0805f1aaca124023a15e0192007c68300b60874011800f0672448419b824b04ba0b3c16f806f0a5e0e8404687950e9e02247e78041005e0642044c9e50efe017e23c803e808307440ea8123059e1494414816313ca1dfa017c0df03e611dc044400f8d0600bc00785251855003e017805b043a081c037852f09ca008c02084730c7a0cec1258259011a1f9c3cc800f0ece375c06b4041805e016c10e820700de14bc0de84e50696008c020801b0472017c52a809704962ddc04682090f2a1e1c3a787cf012a189c33e4095801e03ac044c49901ad010602d802f040e06f468184e50696008c10e8b6d0082412448183610c6e18ec1a382b51d860ecc037404180de0b5c020833b0302092c09e402f805e017c6498b6c80bf03dc24f402f8d060e8401781f300b608741c080d6805f016c011821d005e0b5c19d9027049601bc297808d0f2a1cfc3a7908b073e4edc003402f8d0600bc0ea81d700be008c8248903064618ec1968a070bd20cc4093402f8d06064c0c8806b01be02240788903005e0252078c06100b6008c10e82d708220cec037824b0a5e02343ca87990e9e1d0c9db80f1020d02362ed8c9b07210226341805f00b606a401783550fe614a2017c19101be017c017834b2092295431b82df1196022202fc34b00461a0c02d821d011e02440e8835703722bcc6158113008621145b687650676336407b806f04960c8c02f8127011a06a44fb81fa822730ac011805b003a006c0898fcf050622c430981a90b5617343e183310d79044e00d801d01be259c044409588d614a2044c9e500b6008c10e816300be409c3e182cf012e17bc33d87cb0e0a1d3437482e70a9a4edc0f9405f8046058c4f2805b043a01bc297805f059e1ba43e5904d021d017e02d821d00de279419d824b03ee099c037402f86961a0c02d86350c7218f419d90270496095412c802f230607441ab8eaf16da02547f29296805f18f4813806f0676092c31c86350696008c02d821d209200bc1718089090e3f94240809500be17bc1c882290b320e040c1405f843a01bc297824b0bb61e543c3873f0f9e05940db8ce9020a044c02f93d682cb092c093903b05f2059204ac06f043a07ec0c0864b03ed0226011863d204e1a0c01782e300b601bc19d825904aa02240358b6d0fce0254757852703aa0c240fd8181075e035a184c30903520e6c9998fc7195d022631c8635032606540eb81d510461f9c0689037068202240d48309864a049a171c36f065500be31e844d0675008e341802f032606540ea82e30046090c07e42e38d0600bc0c982e303ae0eb2171c339066e095431e880b0612036a017c68300d60ca418483b505c600ba1dac32900d60eb634183ad040e0c247f183b4875b0eb434143b5869601bc0b7833b0c7a18dc31d82d70642036c1ed925f059a462c95082b50b3207ea1cfc2e5012d0dc612e82390c3a17bc3e1405b86e20724037800300b60ed2133c5f3021d016e06b810f00b64b0c01f8cef04ce11241cf8fcf031a07ca1dac371039201bc00183b383f6060406b8533182a))))) (q (q (q (ReplayFast.packedGroup 6 0x3044012828700090ae665e8e2f0216030a0fbccbd008a00247178fb9018605343698fdd1f8e02140fb841b01fa0c6c4c4922926da27b417c82271246509c1438dca83ef38bc65e80c30da605347e38087010a3de47ee804500123ee47e780012952060415c815f05ea0be46c58969044e00ac9aa82870032007400b930f227e05e40218fd103ee0b3c7d08d90859f3e8433b8d92857332f40618f451c5d003ea50800e85574a24007411b8236003a14ac6a5001d0a46373800e806700cc007425184a2003a0aac155001d09de7ef800e84a70c34007424d91fe003a0d1c1a3001d08dea4e800e83d32d1400741e58a0a003a0f1d169001d0706430800e837b46b400741b5a492003a0d0d1d7001d066e2b1800e83333b3400741858632003a0bec671001d05ae337800e82bf196c00741378cb2003a098c657001d04262e2800e820f172400740cf8b96003a062c675001d002600785cb034600cc08380cf03d200245f28b690189033e00780cf17ca2e5411e8bb505520b2459b93b11c4e519a067ce2f0da602140a680fd06364db406880cf291d041e0078e2f0346172c083810902170534376410997ca2e9411b8bb4820f38bc7ee83d881c3003c18c814b01e641ec615801f0a8632cc6b6813f0c2205e418f40cb9f9e294c9aa40c599de03141e94045808a030e06183d8818b0eac049822680170b7400580cb018a003c28b803f13b213b47ff8e551d0a17bc4ea816319a61724165847a8197003c717800b018a00cc49689d913a616d43398e86818b003c7178319111e24b4023805517c1029e16b833700ff057485a816e801701fc05380c5000e041c084876f0ee21dcc3a687370eee1a5400786ef136e002c4ec8033125a032c4e988bd13a9002e4db800b13a627644968cf706a60bb498d8db701c2275a005c00f0cb2134c24a8473125a13041ba83870015042600781070cb20b74053851b09ca13a416184be820f003c16e80c5000e26e44db803f09da3ffc23a851b0bde1dbc3b8874d0eb2125425684af070e0bac3bf852b0ad627548f191d513a6172426940cb801e075c1ce85c903ca3892064c9d913aa20444e940c798421c2a062c07f1c8d030e00786731c5d029e03f8e2f014e05140d68c8505cd029e053807f01860b747178fc10a2e031472386ef02ee38bc44781471d0a3ff425c8068818b139427481770dde353a053c0c305ba238c717851728f235740c28cbc80ff030c16e8e2f018a0bec0dc860d20f60ad403f9387028e2444496407f9c5e0bec985829506b60c9c30682b9056a0a4448181b9102641ec081834b00fe031c05384e520920b3c34989b6818f0c0c19d40a78586036a03fc51709d20cfc6948d5f197e37f46dc8dd31d1a0664053817d1f86031c01c81e304a63d44301807e818b0b7406180c9018a001c007815d069638bc065831906b605bc13b89b68197145c4478107138a30d4065816e820f223c6ae82df19ed0316064834b01860b7428b89cb0d1a031444781d90216238a062c00f172206d428b8e2f025a0c64985836120f6224c14882b9139a196420381531bf633dc6ae8cbd1d1218fc08380a7033603145bc86d50c06275a083c00f036a38bc18c836105720ad41ad907b12062e440128659080e00cc0eb8821097e041c0b9944b02d630c46d68fa11b2503261a580c305ba0324084868d001e145c71783192616224c0078e2f06320d6c1a5892d136e00fc471892502a6441c4ec81c713aa286c1558a548213032406182dd0a2e0764084410b838203a46504109911e2c0428b8f4d1f8e3284685810b13fd03261a580c305ba145c064888f0d1a042406581310cc6036a098c2c31399032e28b84e9020e032a084c9c51fce2c02065ccbf19f204bc0988d5f12822f8a064c00f02f60d2c06182dd0a2e38bc096831906b6240c19380c909d2041c67c8d290d1a057a064c00f06320d6c28b8af3209218f406d800f12061a8c0de86f50cb20b0c260836914a9030e00780c31c5e032c447831906b60c9c0a58f610696037c16e868d064a33dc6ae819b0192349c066816f01fd032608480c91f39032e71780c3025a0c6c17482dd06961a34080817b1ec2037c67b80071d76093469391130341030e06f82dd064a0c24194824d025a0404174817b01be0b7428b8e471a4e030c0df89c50a3e1dc436481370192068436886c12212129c276881d1d09030e0968d5d020205ec9a686ed0186032c5f087ab19ed0936096810105ba145c126818727510ca6184812d063638ba192cebb000d0c2600780df05ba38bc447831902820c24723800719ee3aec4db82ed1b6e36f4191865106690c8e0b7833886233084236430b84ee05ba184c00f1c5e0c64173c6ef1c8d0b8e339800e8147391c6fd8db7197a2f8467b891101450b7e0978cbc85bb06044e842838e5a1a9a050c0a1042509ee23483f91ab909ce00b849c81cf003c019831902323f7c5fc8eca81b3039c06c426796262dcc1bf869e84cb1394274809481a705e424480d30989025e4ad82590ab2257c04b8e5e844b0d4c1ba88cc81c74b8c234408d801e08ac88a863923a90196046822501c609941b5806516f9099672b84c91a3d038e1bc837301c50896112837906e62f5a112cbe306d63972046c2250d7a0dec046425986ba11244b7425582de0cda114c25d284a) (ReplayFast.packedGroup 6 0x2be0af8317096a18fa04cc0ef000901ee305810a80db0034034c05300d10036025806d001a01ec00e8853010e015404c90631b6a0e8a04cc0b91c5e388c1c18e1a80f7061402a406d813201b400e88450302003404383a5074615dc161930b0e3a01ea04cc0af009602e49858098815f01b41a5801d030202b438e926e815b007406340999c8a391c1c18e3e80db012c05680b7057100c60c08140801b012c05c8087003a02c405a806d009601540c2930b028e00640188099017202b405b80af010e020c042801d0262150c0c08197185e05d401483a3001a32cc30880bb17e643246a78f5f03963bfc25b8425067e0c7c66f8279009a237471e40bb832e25ec47940b580da012c02a8185003200c404c80ad015e020c00e8845016a04c42a1863f032e02ec82440b58096007405c808701630e94014406d809602e4043801d03820e8c0144031806209ca026c913250a0d7448b4031809602e40c080ad093a129407a8e2f08320fe40d380b7015a30bc03d8031055605c477481f1168d012e026804b0ba201340368087003a012c1d2806927be00644c18087010602140c0816b0aba038c77984690c264b6c46a800507290136025804c80f700744228083010a0064824875d1fda098c134404d803a0132036c01d00da012c026406d810e007402583a500d201b40c0822308d101e61b28d6a80db1744025c06d0032150c098801d00f2214c03d80c1009618fc05980bf0442007442981090032150c05892a905c602d2025c06d018201e4110801d05c6012a060c079044200744298083003203049c582510249030603c8221003a021c00c8543037a01ec05980bf00da0424058c087221e4a3c608949f042501ee00e808700f60e8c034407b80f2088400e885300da042400c8543015e021c7e78069016a061407e807b01622d3c13e82c10a52123472d407b80f23c9c03d40b582123b0425a927e80f701a403d80b1896a4aca03dc0af00323f3c07f8b4f03c6420203cc06d021202bc043801d003201e405883a3096a160c7e780d101860b2405a807b1e4e053203dc0d1015e01b406182c90182042403c801d010e02c41d18583096214a48a6863d0032150c042807b1ade179c13494468187007404380b107463f3c057807909620344294806d261604242c184b5010a35b40618123166e050620c83fe82470814171940f02b2086a068c0bf016630bc03680af021201e400e808701620e8c25a8583017e0b8c05ac15904262e8a058c069017e02cc6178069016602fc03c806d0212021498581f9016235ac68680b504260d9205acdbd22e609c2058c63d021200642a18085042602c40da8dbd0eb902c604380850afe30443084079803a00642a181310c7e21146a1801d0032150c098863f108a42c476c8dcb010e020c0428869051901b600c8543026202bc0438083010a00740cc8181016a4acc797863f21623b649648cb3108a3f442ad8fcf0c2201e403684bd067e0c7c234828680db06040418fef032e02cc058806d01862e3c13a40799f9e4c2c0578083010a00640ba80ff16720b245c78d6b030607cc03c80c2816b021c042801d016a02ec06885d9083a0e8c25a8611179e083494740d1826202d405d863d030200642a1808701060344161833f024607c40f58cb306c651f42f18140824704c40688fcf016a066400c8543015e048c2ca84b5029b03fc3504123810e020c098818101a20b0c19f863d016a02ec8248199015e021400e801922e62ce4091822d26ea24340a0cef700c9048e98580831b4601a40fc8123016623cc0a0826681a304c405a80190a86021c042801d07464b242758dbd167249ba05dc0190a8604c40438083010a0074203839507464b242c785d91b7a3f4205ac63d026200642a180af010e020c042801d016a02ec1d192c90b1e17646de8fd10eba452a05dc01d015e006405a818101063f3c1618179017611a405f80b3185e065c00280fd04c607945e440bb810600640bc818101763c9c01840bb8262021c0418085003218440028cb3083a21a401a943a816b021c0c980b300da01a41d184b10076019416140af815e02ec04380d1003a05348a68c2f074a162c05a80dd1d590ae66178dca8307256c1ae8952829b007404380d1074a02bc05e80b5017605342c1810903050a1e1ff80c283ef256c4af825918d637c46d881e11b19060e0c082e3083230bc7178213172609d20a6c01d010e03441d18ee3074a02f405a8083003232cc20e8dbd1e5e2644985894526ea0b0c0bc90a700c9042e717823b2936256a07dce8517ce0df473940d1817a02d403440cb86ba256a02fc43d0c7a017c4b140c39cb60d6c7238ad709a634ba022c4d3031a2a12021c04717c100260048e2f05c6060c65e4009808a2f840048cbd021638ba004c009197a38bc7e78001018605343698f791f8e060404381f7093a034400b8481227e010c14380cb01f50a1e72d8e6d18fe3a1473d84ab080225aa0fbccbd01863f3ca548cf6819738bc65e80c3029a0c6c4b382d9003a26243698087010a3f3ca548f7900020f2c01280cb093a362c20e81650c2244dc018835e801301140048be0804b3f3c64983aa801332f402280091c5e05347ee8fc7215a07dc7178cbd029a262418d82b91f9e52a444083170da63f1c0a481811fba2b8c94789670326)) (q (ReplayFast.packedGroup 6 0x160c880805701d9004e0e081810036023c0488f63004600b4752801303d2184c1c24013838200b40c08ea5004600740099107083100b600d81c1030200b4083910100da38ba016c04b005a36a2025c01b0122023c309804f00a201e4129804b036206ac41483371ad6384a03cc1811f9e045c0d681b3023a220c9a68b991a95014601185f912ad013e0d781b90097503c0ac8882805b006c048808f0c26008c7b1801d172607fc11b82130bf217cc5658cc9041d008e00d8f6312b64dec00d895b003a07a46d481c10796012c6e681210101007600d8f630106007200dc1c1030204dc00d81e9005a0f2c0118da9009e050c14983130095013e016801b1f9e060401180391b5207a402793790095013e7e78181005a008c01c8da90382006c1e683cb03d201e403f804f02aa012e025895a809f006c0168fcf0302008c01c804f03820f2c09b805103160a4c18990491d0101fe0278137032e10640c9805101e60a542618bb90982007c26a84d7185e2bac0024039991e3f1c9d480d88047008c03c946d0302070400d802d079a38bc4a98ead0896252ca208d64804704dc016801b046e3b9c76e944b058607041e68e2f00f2060401c84e91c6a008ca4d402d80f24dec01640539586085c514404b945e085c5664039830202aa016c01b03d2255c4ad802d04de006c11b80790382166c0c089550096254c0fe8d3500720a82025c2890bf23f3c4078d6504ba00f4029804b12a5014e3be93cf0432237c4b9404b8bf21e7c87d894a805b006c11b807900a5006e03c8181003601b4717804b005a014e1098974809701b47178181009a03e4218846f0166012c8df404d830201b4717802d84ee028c07c401b80f207040c081371f9e441c7528e2f083201fc1478c2f0516028402994730aae0214016826d12e2006c1268333032603fc37e804c805b01e4883807f051e014c0508277005a021c04281c10aae015461781811d4a106409b949f204a0d7c6b79041161e18fc15282e080ff07040c08ea51f9e01fc1098019041501fe7e7818103823a94883841900f63b842e8856128da07da03dc1811b9d01e60c08079016202b404e80931b52085c11b81e903023f3c5638a2f000e27641b6807d00f61dec79c80d9269a3a043af807e816302b4057c181157d02b604981e917fe17e471c40ab8412274204ec093057607042cd818112b617e430f879d1d4e203c6b2895303ce476a049c1e912ae08dc0f48ac303d22b340f489d503d22ffc11b82c904063e8c71c8d830be63b9c3e18aca80f72c3c9cd8f8a801f0604007401384b211a4717400f801e0664083801300f601cc7178ea5013a03e2039c199020e09dca4d895b012601cc9bd85831c45024e6ef91070142360c1478201135101ee0078199020e01e6a518e2f1d7e01b2009c00f0332041c2be8e23002616344de8e2f016e01ca009c00f033215f42bf8da9020e09dc2b08ddf01f2441c0508c6103c2360a007c00f1c6a334c0b182cb00f238e400983851ffa2b343008ad10f063a048e7825d02de0b32009ccd302c63ff49ca83df18de0fcc0dd811304a608ac0098fd4801f003c55284ed15750076029937a801f00740078e2303aa4272007c0931c6e00740138da90c16175c5ff8ddf005a10a405680af26f651b410b81fb057a014c4cb8e2f001e083c055825b03da372403d8f81053502be01f84ed12a502b60498e37003a2ffc6ef802702d602b44ad80af1e9e13b499b40af85d236a430585d704de093c6e4825d101d02b63058027005a2ffc9bd946d00a63d240078c5f041e1b0c109845904b6218c585402792d2126c15b81f5081900762728e39003a388c1ac85f91b3a18049b79211060e07d467184ab043e2cba00ece39012638dc2728c07015a0eac013801d26de3672056ce1b1c5a3d0421883851c5e103c1fe8afd09da2be2013ce1b180e38b41d483ab019e0f1c1e58edd1c5e2f0c83485f9004d024e2cd80c502be024c0568e390aca159c7118da906920eaa056c59b018a057c1c5886503aa1812049c59b018a057c1c580931e8208ac6ef8da90c2e15a471c81d51c45028e218904101c5026609b8da31d8e130a03cc163208901ce1be8bc280df04dc26084c300de0b0a036cbc306f6386a018d30b1fd100660c0806d003a02649a08019108a07b44578073074a024c048836104563d04006805300f243246a780d51c5e51b4065401980e601b400e8099074a024c0488361074e04dc7a0800d00a614fc00c863f221600c46b68181015a03fc0ed815301ca0c6c6ef40778012037c0514031815e02640369041001a4f7c1718e2f081e01dc01840af80e601b400e8099074a024c88d809106c208ac7a087c5001a014c0c080dd1ad6047c0c18e48813301cc00680530a7e0064098810903024ec4164810d0ab647fc65981ed00f60cd406e8d6b0306391a03dcccb06b501ce036800d00a614fc00e801902be214c03d81e501fa0604086863f00e610749648c77087e0c5c7f48ca7046501ce03d810d003a214c036853f074e01cc057407b803a214c0af806d001a014c29f801902120e9414883a7012602447a0818100e602bc31f9119289212d403d818501fa0774119407380da007442983a5074e0604048829102be003400c8bdf25b603bc04c84b5080e039c039805301fa07745a7897b10f5) (ReplayFast.packedGroup 6 0xe1c2b684bb0982069416281030ef60bcc34c87d30156028405840ab8b362052051c59b0a5a0b4432580a3042e256a043c3430c0217e42f780a1010e159c1a1809f0c0217e42f780ad0e221f2c05540b19f9e001c1c08a8b15a22afc0828f168157192c16882f102060ba478b84e50162001c059803f026e02ac23984be8157192c05586e0816714b4168864b08ea04cc14f86e081633c5c7e7803f09e609ca056c09f0efa021c2b383430c0217e42f782e920c202ae0fe8ad1135e027474040a38ae61e3c34c80a105dd021e1a1809f0a5a0b4430085f90bde028c05082e90c960bbc38887150dd21e042398573070e02ac01f84a908f211d40038cfd010e04a2055c1a109ca297a051c09f0bf2168c4ad40a186962b444d786f71a45027e1a186010bf215845638ad1135e105c918409da2921bdc803825d20f618ec5e3409985d2025e096804a81273f3c01f400d81c20032048c09f0019023e4c4800c811b151c006402b80560032043c86f0019021617e800c8107053c0064081830a003203fc2f9001901f617a800c80f70bdc006407982fa003203bc2fb001901be44084d880db0b8c006406789e603ea002c00d05c6001202fcfc702923c4201dc5f3173500a612e8338800b0604002802900be1e3466d8b5900da01bc3088067007501bea4f825d24b6071201dc00d030200ec01480050032017c3c6814f01ba3592033c13100cd01b602f8d4280cf4ec429c93f080bf003400281310076052c0a2805f1e823af409f85450a721ac40c4820f170d017e002802900be081c00c406597ce09046ff405f801a00ec0a580050262051402f81890d6201c40e792f1029e060402b85910b2a10fc50381d302621ac41b1833903020f641ff807680bf003401d81cf026205140a592f1000a00a41458dbd00ae0d8c29c900f0009015e09885411bc100ee0068029063500c60018c131c4100a600680050302061479c81d900d200340148181030a07640188013256e0f6201bc01307b100a6103800d000a06140c08f3903b23c740348031002600a401b85890b0a037402b4037801a00c40988181030a3c740028f3903b201a40338029002627149d680370c7a017c01d896307323ca425a8065030e06ac0c48179293e18440ef82a308f6015c1ba8afe80cf220c13e848d044a397a01bc00d0302061478e8031000a3ce40ec80690052004c01b80dd012d00c60068181030a27140ec8f39000a00c4033806980062592033cc9f093a3f3c098863d0b3e258c3174031801a00140988181030a076464f89c5275a0004440863f0fce167c308841c800b06040028bf70062000495b84a502920f62018c031000a2fdc9af8066808704a40c38242806300340028bf70635001698a818100d20014021806d0d96104c01889c503b2372c00681bf00e60cdc31e80d504ca01bc40e87ef007d01ce0ae892b02dd01b60c08a16800b00340a7806907b2060405e806d011e2d6469e80051b9501be1ce806e800b2944002406d801a053c03483d50736367a034c0430262060403491ed0bf610d4218808d0b2501a60068add00d201b41b9837917a901b6006811b06f6398a034c2c900da3a1c5f082411d59010e0068181030a0b240ec801300d23c740368b2300863ab2036cbb71bf60de47004069801a06040c281d900260f540068181030a27140ec8013275a0f6405e8fe915d200346778181030a004c034863d069901a60068213059200dc5c78eac808700340c281811e3a011c0218be906e62f52033c00d030206144e28fcf103a3c742528187048600a476b806480af256c4af8df280a300340c2804f81d227fa026c44b05a9008e01189c880970c6c006403991c6001c47e890711a600b401c81811209009e01390d08073241c1c088d31c62009c485908b0efa1e7c8e785b5263900b6168864f0b460db4296821701ee1dec01f81370349009e0068d4324de09740c280111236473c2f78b3b0b6a0aec8aa40238896276200ec03f0b2e001a00dc16f00b500666de80f105523cdc59c40139f8e1bb478a400fa12a27fc3918006801b003c009801b001a36f400c86a704ee03c47a08fa50069006600982c9001a36f400c8f55248900660e08013001a3ebc71c82c91bbe36f449389af0bf217cc4d5937517b1003600d801303023f3c0e08137004604e40168039001a07a411b80271ed21cec11386390c7a0b0c10f801d1656432481484b301a613a49b683f125ce140c655400d809600b401181390036004c0e081811f9e25a401382270ba2003400c8e931d8e00746ce404b8072008c00981c1030215fc2bc8221009638bc04c83050df5012e1648072807300b400981c10096041c01c915700cd012e39d82828073008c07c402d8026070415482af007200b402540398302008ca2b811900260adc154801b03823f3c75283850071012e00982af2546372a011c0130382160c0138023060e12e46ce40238382004c2c1807d12d2418c00d8bc5043e007412982a9004600b607880cf0099008e00981c10b062f1410f807a803b25a415a827f06023cd41af82c305060cec1558fec8037004c0e0808f1ec6006c00e80230b06446483182530476013a011c01d003604dc6e68934803b020c04780130382060411581070b064404034401b8106004c0e08181026e045c0908d49020e))) (q (q (ReplayFast.packedGroup 6 0xac00b834b05ae01cc19b402b8002002402889ca801f0004003801703022744004800f007e057c4ec892d09da0e3432685ef010e17cc4ea89d70fda150410a858f070e12b43ad87591fb61bac3b889d30a3a146c2da81350c32091a007c001069604b400786ef002a27644db803f13a211d4276838d1a8a17cc22180231262275a00ec2c900b5005e4ec8001001204b400b804f1395005e00e892d002e00040048181003a0b244e88007131e05fc015803f006638042da927680573dc4097905a803b0004004818113a2037c096801d005600dc238912d00160b0c27280db04be1f6c0cb93ad0c8100de000818113a204b4221803706b900ae00089d1025a00ac0118fa71e7201a2015c68d007d0076326803f0c960074325818113a204b427284e905860e6404a804d000a3ce49d68c3500be00ac1178932809b0004004818113a2037c49b81970fb60134005401d800200240c089d101be00740df8937000e008c4e4813d031a0e04023c03313a500764e8851d0eda3a9c33f85ef0be6275c4ea8005136224dc13d4017859204b402a805a802b00040034013800a2752004c00900020054096818113a2012c00b892d003a011c66180650026019c0198c131ad24e3c70080851e72186a033c001000e04b401f838d016a021c6b089d5000a186a032c00100262fa2023c001125a001c2da87d9015a274a00ec001025a04040ec8f4d1945002600a8017003a24b40238181000204b44e8835d0012026c2348f1d1f4e3d3200ec783003a49dc03285b51d59019600e812d0002330c108805d9f42365a00ec097002e00740c082c9002a04b44e8835d00124fec02dc98f125a0afc037401d800200540c0803313a2001c01f898f20aa2e241a5805d17e1005e4ec8015830200040498079000e04b4047804b002a473c74082d7003a01741a5807700fe016c7849053002d016e0b78065204e016a00bc001000e05a475d947b002e075c566405d85ae095478c80a6803b000400388871cd60d2c055874a802b000419e8079000e026400a803f003a193427690550bfe17f478d8465033a070a00ac001012601e4003812d016e01740338d430446005403880052751019e096804b05ae1ffc12e902702a24a8c92c8ee700ce02a418f82db27d9019e0b48fec80bb0004096804b011e019c16b825d27a201740a881110d2201dc60981ef24ae3ce45a7406780020cf40038067101d02de000833d068a04b4025808f00f2001c05b80bb017a02fc0608067947e091422580671cf9030616b805a817f00041a2800711fa09142258067142502f600080071e123aec3a8835d08961dac019821d1509016e161816f0642444402d40bb92b2234c4a5880f25b2112c16b82c302de002479e8320816f00041a2812d0096024c03c8007016e234c40782d700c902de049833d01720004096804b05ae024c003807900ca040405b8cc300660d4a032c001025a05a4038816f00ca00c497f40b99a86088c52682b1149102de0008101142616d466140ad806600fa049c7831d5a373c7ed8fa124ee084c2da8d9680f3285c00080070132289c19e8a4712a62afc096919d00f22ae412285b5150615bc0388abd293e0a5c6098eb480f3000455f8099144e4674003833d148e0b5c00182b315062af403c803f0066005c234800880f317cc961815b02de40b4087406f808e2eda033c009006611a2032c16f0325010e23b8322804b0ba40254017836e2a0c2248abe8003000400b8bf70095005e000819f0095000624e8181002e0004649808100aa01b47e784830492035c2ec801e802f020403681811f9e019c02180171ec63d04854851304e613cc55f8e1503a1005e0408043004a005c7e3806712ce30bc3c1404380ce3f3c55440178086005c139806712b606042798abf00ca02d2021c0670159005e033895b00860204036818100f23f3c7fe801702521b0c6b082ff0c3608f466b4025810206044e2802480cf024c036818100ce252c4a9844b1caa3ffc4ab85ef083a259a033c09300ce010c03681811f9e16d403780b7004604ec22580b50406365c5438ffd1dba518c0b240b780de110c03385b5008602040c089d11506080c22480b71f8e3bb4807806d03024cdc18a40b780da0f62037c06f03023f3c1ef8ffd071e0022037c0670b6a024c326804300da060405a89d11506080c40f8abd00de13cc0e68efd1b322aec86485ef0022084a037c079002e04a412180cd00dd02d603684ed1d21019e0218fcf1546060455c8a8508960fac34692771cfa3ec45624043810201b40c081a300aa06a412b402580da06047e78005103a074c0ec80250086017c1eb8066816702cc18789b6816717bc51785f3082628b404fccc904ba027c37b408780da021a051c4e9063d021e53180a306ee021c2fc8a2f01620204023805517d102c651780ad810222aa051c6010bf217bc051815f03022b444ec8abf015a3f3c0d18001007e2b1c27685a304063a446cb82610d8502b60c08abf010222ac2b0800701d602b40198ac70b46080c6cb8c13198502b604088ab01d6057c443833d06960a1452740ab8ebe029a051c0870bf228ba043c0870bf2276204fcb3f24ad021e04f85f9010e1cac4ad408788e6021c24e8006810f11cc043816b0b360d0c04f852d05a218042fc864b0bde11d423b803f0146) (ReplayFast.packedGroup 6 0x97480192dd007b1e3459d40279a8649bc40f90d105021abc0518efc8047000400580151aca005c50985b5142a004c0fe945300460e0440f8027019100b600a834b001602044db801700264e44000926f02ba350c50a898d128a05cc12e84e9216a43443b387d12669005600085170026002c0408015262a3ccc6e584130f720c441a5801a802b005c0058081002a203c377803b005a3e8a01dc1c7136d00b6103800b01020054377835b101e005c73e80258b6a393200ac0170016020400a802502ba05bc85a84e90ece1f448ed89d5003a19e432789b6804b004c0058bcb00433bcc00fc081003e248c07985ad04724c2c4818822802f005c4ec401b82ba0c2a00bc001153602bc00580130f06005c2a58edd0102145c00d8021167e473c1888e8080431e0c00b854b239e00844b28a8a80433a048e7800b12b61e0c00b80810a96008400c81370a2e004c76e8ee7005a091456680df000a06440b383110f5a32ca010c51700261e0c00b854b04de07f400d803f239e3a040078a8b0702124c2ee87250bde028200dc0090161005e00480b1002e473c563800100160204009820722ce256c74081c915162b343058ad1010e085c6e18d13003609ac54d401b82da049a00bc01b239d004e0098783239e008400b801b80062b1a00bc0010042004c8e787831d02005c5638c890ab606045688a8b159a18e429e80870092006a010c0010026473c3c18e81002e002c4ad8a9b010200841018a2f15a2193c168852f054e2a2c016824518322b3406f877b000a1ff40bb40218026276200bc00b0102452459f82288027009400b854b0b6a017400982a70002004c00b8007004a002c0408021006200ec65681811f3e112c864403b8002001c00b800b01020094009802100620e042da803b049620244eb82031b1d00ee00b800b010200940098021006200ec59f82888077000400383810b6a0c8c19c847702ba153c0c089d7157a080c27484cd006b4d5c43c4031800216d400389c905aa287c544820323b2193c16885f30a5e278c3b5850f0c62092c1a580428043002c040802105aa097404e9149055a2ce2010c0010026060401280170b6a001c0058081070200848a4828f06b60184720802b8b6a1bbc46c8203081500860bd826f001602040048b3f005600d41468f59083e455c04586f10462067401080628057002c0408b3f04523d8c7a0806b1f4a2cdc02b82ad1f46021c73440138002005c0038025001602046a1801328a600ac868942522922cfc03a402b870216d42f993d720761df4125879f1185004e6a18025002e16d400580810302280c00990d118461f3c0158031040646ec8ce8d33103e146499a40318c1643440058081136e274499a8e67007e139427492dd058646c4692402b8be602046cd9035136e193c99a867b09ca483a00bc02b002e00dc018855f142500de73e822305a900c60158017004a002c0408031150a3a7401e8d090e4200640488f41158a417401d4031a00a3224001855b15122a1c50f863b092100ae93b8dcb24de40141554017804a002c04080171426350c8028c890ab6182c86880a51c6218ec2f985a9172e0a7200bc00b004a020400b8e7d06b64014644855b0c1632b47d181570be616a40798e511b36331c17286ee802f009400b802b0b52060455d8c89157100ae012800b0102060455c8a27200a32242ad8abd157618ec0c7401780020fec00385170896157c0158017008a1b3a00bc00b004a157c28b80810062006400b8ac300a6021c019cdc31b7634f478640318a2e00fc2768e9107be3a1a015c00b004a157c04083530b522b0c09880050032336400b8cb3007e17bc7ff40259aca3ab4407802512aa4014001818112b2252c08a8952804b00040058ead04de020400389390fe200ac4ab859d00b200941c0894a80570004005892d000e152c4078d651d5a020409880050302254c015834f003233643078cb30a8600fc2f785950b2e13b41cb839b05ca21144ca8d94805700044968007101e3594756802512960e0414c844b0f3e47741b88958804b3ab46b2856f1a12256200ec5ef0be6142200bc60f0015004e0058081000a1e345ac80830f51003e0058edd010201c41078311167e30ba005c025001e002400588ab17f6223c44a888305ae0acc45485f30302228c009803f0fee00cc04688a70c160d4c02a8dc3053a08d45f740138be63ffc1a283eb08861fd443d400f80121b2a005c0090d960004009800b03020024007803118560b4c5fd401380020024009800b111e220c00388a5113616d414c879f17f61b2c00b81811145005e225931d06e222a2009c0091155003e0388937032a4eb44e28fbf15d1002e004888f068a21ec004c00100160b1c004400b825a012c000800f0302274400480df025a00ac00981bf026a276400b835d001611a49fd89370039005e4968181006601942da89d280270004003800f002e24b44ec8013006e00146b183530b6a011a01bc9d70be6182c74a85a91f45004e49689d9001e06044e8800901be004c03d807d009a00dc4ea404d800204b400281d706ba0d4c00593fb0e05004e00b800f0302274401581370012037c00982c30c7e15047d180378b52021c22a8037020a272201bce050a39004e0c089d108ee13a481c86df0eda057475391db0026064200bc18113a2)) (q (ReplayFast.packedGroup 5 0x20400182131dce0014006800f84ba027c5ff8b3b066a1aa4433400d800200340058081002600148b380031dba084c0048181002a005c305800f1c62001c5158abb0c9e006a007c001010216a43258dc3042e001c513801b2375003600280130016000c1098009002e02042f780870be6027c565400580020024009800b0006084c76e8181002e07f40408007000a17bc2f98011157a2b1486885b50042003c0b7815d006200d485a40058002060400a801303fa005c006800705a2193c004800b0006084c76e8005157216d48cf8021001e05bc0ae8a8308ee08fc1c086b9157a39a4295802f280100160008015002607f400b800d000e193c002800b00063b7410980090036284c2da83450072006427284ed09d200fc05490d116e2207a00cc001001a004c0fe80030016005c00482131dba193c00a80070036284c1a280390b6a3bf400c835c803700840b7815d09d2482485a400d8016020400180b30012004c1098edd0302005400b81fd1452289c2da91bb0042003c0b78041143d000e10380010012060400a8017001a00741a181c7000e26ac55d841715960d14484801b00062a1c96c8126803b009400680090302005400b8013001602042d4808723461f3c5138695268e43ec4cb8a1f082e2f2c0018845003900361a5800d001602040c08009002a0d1401188ec804b002c0408a2a801b0d2c0048181002a00341a2890900474e44188400d801602040099167002e16a404382171b863f6c30540098302005400b8013001602041ad833d231e32c440790c91432008c004854b0006081c01b91671a0e112c2d48087042e00ca004c00b0026005c00a808106b607f4011833d1432203c69780091812341a004c0010016203c00b801501020d6c0c080231a5e16d419e8a1906a246d41a18009000a00345338161048a00ac89d8d54801b001400580131dba3b9c00a833d101e066c658918f002e01c405c89370c0e083c2a18fb903d630bc2f68f630019008e19e80811432203c0e38dc7040e0094524401da376434471884911ac9005600a82dc8033000400580131dce03fc1098edd0102001400c801d00460f540a9839d20a24e5c095833700523b7a011c13128960f24275401d82623b74773840f07b233d4a258ef301120c7200ac001002e004c0fe800b010200549378d431aca28544db864f004600ec718801d0cf61f2c3be8207142616d486088790aa24344a29852b086e3e32011c0151a860d2c011802d272220ca011c34b0016020400a89b70c9e35946a1926f0a2e005c00981fd142616d401180270886010c86885f30ef2278c1b38b71049600f2021c5171f22) (q (ReplayFast.packedGroup 2 0x444ac40058016000c04089388003000400180090302004c0058081000a047c0068d65001e3b74003893d127e24ec325801a800f000432780070036254a007c00b0026000c6b28009001a4ec49c8801e801b000c75640058006002400284171d5900160048013001602041098ee7001d000e00480130016) (ReplayFast.packedGroup 1 0xda000c6b28001000600240c080170026002c0028ead040e3b7400385ef0be6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30616 : (runProg 6 (evenMask 217) (s30616,get4 s30616 0) p30616).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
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
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h44 h63 h64 h66 h69 h84 h90 h96 h98 h108 h120 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have good : Claims4 f s30616 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4262 u32 32) u90 90) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z877,(R (R Z5387 u90 90) u120 120),Z877,Z877⟩,⟨Z1931,(R Z6909 u98 98),Z1931,Z1931⟩,⟨(R u63 Z2836 63),(R (R Z7728 u44 44) u108 108),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4752 u84 84) u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1105,(R (R Z5600 u32 32) u96 96),Z1105,Z1105⟩,⟨(R u121 Z2117 121),(R (R Z7031 u44 44) u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u128 (R u126 Z3302 126) 128),(R (R Z7839 u44 44) u108 108),(R u128 (R u126 Z3302 126) 128),(R u128 (R u126 Z3302 126) 128)⟩⟩,⟨⟨(R (R Z492 u66 66) u90 90),(R (R Z4982 u32 32) u96 96),(R (R Z492 u66 66) u90 90),(R (R Z492 u66 66) u90 90)⟩,⟨Z1378,Z5741,Z1378,Z1378⟩,⟨Z2431,Z7292,Z2431,Z2431⟩,Z3550⟩,⟨⟨Z657,(R (R Z5175 u84 84) u120 120),Z657,Z657⟩,⟨Z1729,Z6779,Z1729,Z1729⟩,⟨Z2647,(R Z7522 u28 28),Z2647,Z2647⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4421 u32 32) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z958,(R (R Z5433 u32 32) u96 96),Z958,Z958⟩,⟨(R u7 Z1986 7),(R Z6936 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7749 u28 28),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4830 u32 32) u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1146 7),(R (R Z5618 u32 32) u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R Z2186 u98 98) u108 108) u122 122),Z7077,(R (R (R Z2186 u98 98) u108 108) u122 122),(R (R (R Z2186 u98 98) u108 108) u122 122)⟩,Z3353⟩,⟨⟨Z538,Z5022,Z538,Z538⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5793 u120 120),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u128 Z2488 128),(R Z7375 u98 98),(R u128 Z2488 128),(R u128 Z2488 128)⟩,Z3613⟩,⟨⟨(R u7 Z716 7),(R (R Z5237 u32 32) u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1805,Z6809,Z1805,Z1805⟩,⟨Z2669,(R (R Z7584 u44 44) u108 108),Z2669,Z2669⟩,Z3828⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4445 u32 32) u96 96),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z989,(R (R Z5511 u32 32) u96 96),Z989,Z989⟩,⟨(R u71 Z2023 71),Z6968,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3018,(R Z7774 u98 98),Z3018,Z3018⟩⟩,⟨⟨Z386,Z4862,Z386,Z386⟩,⟨Z1198,(R (R Z5636 u32 32) u96 96),Z1198,Z1198⟩,⟨(R Z2239 u108 108),(R (R Z7167 u44 44) u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3425⟩,⟨⟨Z575,(R (R (R Z5102 u32 32) u84 84) u96 96),Z575,Z575⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5860 u120 120),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u121 Z2544 121),(R (R Z7440 u44 44) u108 108),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3675⟩,⟨⟨Z771,(R Z5331 u90 90),Z771,Z771⟩,⟨Z1837,(R Z6843 u28 28),Z1837,Z1837⟩,⟨Z2685,(R (R Z7629 u44 44) u108 108),Z2685,Z2685⟩,Z3866⟩⟩,⟨⟨⟨Z247,Z4582,Z247,Z247⟩,⟨Z1064,(R Z5563 u120 120),Z1064,Z1064⟩,⟨Z2067,(R (R (R Z6997 u28 28) u44 44) u108 108),Z2067,Z2067⟩,⟨(R u121 Z3060 121),(R (R (R Z7812 u44 44) u98 98) u108 108),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z443,Z4931,Z443,Z443⟩,⟨(R Z1282 u90 90),Z5672,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7250 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3498⟩,⟨⟨Z621,(R Z5128 u84 84),Z621,Z621⟩,⟨(R (R Z1604 u96 96) u127 127),Z6732,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2613,(R (R Z7483 u44 44) u108 108),Z2613,Z2613⟩,Z3735⟩,⟨⟨(R u1 Z814 1),(R Z5355 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1899,(R (R Z6874 u44 44) u108 108),Z1899,Z1899⟩,⟨Z2757,(R Z7694 u28 28),Z2757,Z2757⟩,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4317 u32 32) u96 96),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z897,(R Z5399 u90 90),Z897,Z897⟩,⟨(R (R Z1949 u46 46) u54 54),Z6919,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2864,(R Z7734 u28 28),Z2864,Z2864⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4771 u32 32) u96 96),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5604 u32 32) u96 96),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u121 Z2125 121),(R (R Z7049 u44 44) u108 108),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3319,(R (R Z7845 u44 44) u108 108),Z3319,Z3319⟩⟩,⟨⟨Z515,(R (R Z4986 u32 32) u96 96),Z515,Z515⟩,⟨Z1385,Z5753,Z1385,Z1385⟩,⟨Z2440,Z7300,Z2440,Z2440⟩,Z3568⟩,⟨⟨Z680,(R (R Z5184 u84 84) u120 120),Z680,Z680⟩,⟨Z1773,Z6788,Z1773,Z1773⟩,⟨Z2655,(R (R Z7535 u44 44) u108 108),Z2655,Z2655⟩,Z3786⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4426 u32 32) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z967 u84 84),(R (R Z5437 u32 32) u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1995 7),Z6940,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2941 57),(R Z7753 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4834 u32 32) u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1161 71),(R (R (R Z5622 u32 32) u96 96) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2204,(R (R (R Z7133 u28 28) u44 44) u108 108),Z2204,Z2204⟩,Z3375⟩,⟨⟨Z544,(R Z5067 u84 84),Z544,Z544⟩,⟨(R u30 Z1449 30),Z5800,(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R (R Z2502 u108 108) u110 110),Z7389,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,Z3642⟩,⟨⟨(R u7 Z725 7),(R (R Z5241 u32 32) u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1816,Z6816,Z1816,Z1816⟩,⟨Z2673,(R (R (R Z7593 u28 28) u44 44) u108 108),Z2673,Z2673⟩,Z3833⟩⟩,⟨⟨⟨Z162,(R (R Z4453 u32 32) u96 96),Z162,Z162⟩,⟨(R Z996 u28 28),(R (R Z5515 u32 32) u96 96),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z2042,(R (R Z6978 u44 44) u108 108),Z2042,Z2042⟩,⟨(R u57 Z3022 57),Z7790,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4876,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R Z5641 u32 32) u96 96),(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨Z2310,Z7173,Z2310,Z2310⟩,Z3434⟩,⟨⟨Z583,(R (R (R Z5115 u32 32) u84 84) u96 96),Z583,Z583⟩,⟨(R (R u30 Z1521 30) u32 32),Z6713,(R (R u30 Z1521 30) u32 32),(R (R u30 Z1521 30) u32 32)⟩,⟨(R u121 Z2551 121),(R Z7450 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3696⟩,⟨⟨(R Z782 u32 32),(R (R (R Z5341 u32 32) u90 90) u96 96),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1851,(R Z6847 u28 28),Z1851,Z1851⟩,⟨Z2700,(R (R (R Z7648 u28 28) u44 44) u108 108),Z2700,Z2700⟩,Z3881⟩⟩,⟨⟨⟨Z271,Z4614,Z271,Z271⟩,⟨(R Z1073 u69 69),(R (R Z5587 u32 32) u96 96),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R Z2077 u120 120),Z7007,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7817 u98 98),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z453,(R Z4948 u90 90),Z453,Z453⟩,⟨Z1341,Z5696,Z1341,Z1341⟩,⟨(R u63 Z2404 63),(R Z7256 u28 28),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3505⟩,⟨⟨Z629,(R Z5138 u84 84),Z629,Z629⟩,⟨(R u65 Z1698 65),Z6746,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2623,Z7490,Z2623,Z2623⟩,Z3754⟩,⟨⟨(R u65 Z840 65),(R Z5365 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1905,(R (R Z6879 u44 44) u108 108),Z1905,Z1905⟩,⟨(R (R Z2767 u118 118) u125 125),(R (R Z7701 u44 44) u108 108),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,(R (R Z4071 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4334,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z915 u66 66) u90 90),(R Z5408 u90 90),(R (R Z915 u66 66) u90 90),(R (R Z915 u66 66) u90 90)⟩,⟨(R (R Z1972 u98 98) u110 110),(R Z6924 u98 98),(R (R Z1972 u98 98) u110 110),(R (R Z1972 u98 98) u110 110)⟩,⟨(R (R Z2875 u120 120) u127 127),(R Z7739 u28 28),(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4793 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1129,(R (R Z5609 u32 32) u96 96),Z1129,Z1129⟩,⟨Z2136,(R Z7060 u98 98),Z2136,Z2136⟩,⟨Z3328,(R (R Z7849 u44 44) u108 108),Z3328,Z3328⟩⟩,⟨⟨Z522,Z4994,Z522,Z522⟩,⟨Z1390,Z5774,Z1390,Z1390⟩,⟨(R Z2451 u127 127),Z7336,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3574⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5198 u90 90),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1791,Z6795,Z1791,Z1791⟩,⟨Z2661,Z7558,Z2661,Z2661⟩,Z3801⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4431 u32 32) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z973,(R (R Z5441 u32 32) u96 96),Z973,Z973⟩,⟨(R u71 Z2010 71),Z6946,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7760 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z363 71),Z4839,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1169 71),(R (R Z5627 u32 32) u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2226,(R Z7147 u98 98),Z2226,Z2226⟩,Z3384⟩,⟨⟨Z548,(R (R Z5082 u84 84) u90 90),Z548,Z548⟩,⟨Z1487,Z5817,Z1487,Z1487⟩,⟨(R u57 Z2516 57),(R (R Z7407 u44 44) u108 108),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3649⟩,⟨⟨(R u71 Z740 71),(R (R Z5245 u32 32) u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1821,(R Z6831 u98 98),Z1821,Z1821⟩,⟨Z2677,(R Z7607 u98 98),Z2677,Z2677⟩,Z3854⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),(R (R (R Z4459 u32 32) u96 96) u120 120),(R (R Z188 u66 66) u84 84),(R (R Z188 u66 66) u84 84)⟩,⟨Z1047,(R (R Z5519 u32 32) u96 96),Z1047,Z1047⟩,⟨Z2047,Z6983,Z2047,Z2047⟩,⟨(R u57 Z3032 57),Z7796,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4905 u84 84) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1239 57),(R (R (R Z5647 u32 32) u96 96) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7197,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3445⟩,⟨⟨Z593,(R (R (R Z5119 u32 32) u84 84) u96 96),Z593,Z593⟩,⟨(R u63 Z1572 63),Z6717,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R (R Z2582 u54 54) u58 58),Z7458,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3712⟩,⟨⟨Z788,(R (R (R Z5345 u32 32) u90 90) u96 96),Z788,Z788⟩,⟨(R (R Z1866 u98 98) u108 108),(R Z6857 u98 98),(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨(R (R Z2715 u84 84) u120 120),(R (R Z7678 u44 44) u108 108),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3885⟩⟩,⟨⟨⟨Z293,Z4654,Z293,Z293⟩,⟨Z1077,(R (R Z5591 u32 32) u96 96),Z1077,Z1077⟩,⟨(R Z2082 u120 120),Z7016,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u128 Z3104 128),Z7826,(R u128 Z3104 128),(R u128 Z3104 128)⟩⟩,⟨⟨Z461,Z4962,Z461,Z461⟩,⟨(R Z1364 u28 28),(R Z5702 u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u63 Z2411 63),(R (R (R Z7268 u44 44) u98 98) u108 108),(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3519⟩,⟨⟨Z641,(R Z5142 u84 84),Z641,Z641⟩,⟨(R u65 Z1704 65),Z6762,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2635,Z7500,Z2635,Z2635⟩,Z3760⟩,⟨⟨(R u65 Z849 65),(R Z5374 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1919 u69 69),(R Z6891 u28 28),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2826,(R Z7707 u98 98),Z2826,Z2826⟩,(R (R (R Z4137 u32 32) u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4370 u32 32) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z938,(R (R Z5418 u32 32) u96 96),Z938,Z938⟩,⟨(R (R (R Z1976 u98 98) u110 110) u118 118),(R (R Z6928 u44 44) u108 108),(R (R (R Z1976 u98 98) u110 110) u118 118),(R (R (R Z1976 u98 98) u110 110) u118 118)⟩,⟨Z2888,(R (R Z7743 u28 28) u98 98),Z2888,Z2888⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4826 u32 32) u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1139 7),(R (R Z5613 u32 32) u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7072 u28 28),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3339⟩,⟨⟨Z529,Z5012,Z529,Z529⟩,⟨Z1430,(R Z5783 u120 120),Z1430,Z1430⟩,⟨Z2463,(R (R Z7354 u28 28) u98 98),Z2463,Z2463⟩,Z3598⟩,⟨⟨(R u7 Z707 7),Z5212,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1796,Z6804,Z1796,Z1796⟩,⟨Z2665,Z7564,Z2665,Z2665⟩,Z3808⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4438 u32 32) u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z980,Z5479,Z980,Z980⟩,⟨(R u71 Z2018 71),Z6959,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2961 121),(R (R (R Z7765 u28 28) u44 44) u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4849,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1175 71),(R (R Z5632 u32 32) u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2233,Z7157,Z2233,Z2233⟩,Z3390⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R (R (R Z5089 u32 32) u84 84) u96 96),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5844 u120 120),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u121 Z2535 121),(R (R Z7419 u44 44) u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3656⟩,⟨⟨(R u71 Z748 71),(R Z5318 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1828,Z6837,Z1828,Z1828⟩,⟨Z2681,Z7624,Z2681,Z2681⟩,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4506,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1054,Z5547,Z1054,Z1054⟩,⟨Z2055,(R Z6992 u28 28),Z2055,Z2055⟩,⟨(R u121 Z3047 121),(R Z7806 u98 98),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4921 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1276 121),Z5659,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2336,(R Z7217 u28 28),Z2336,Z2336⟩,Z3471⟩,⟨⟨(R Z597 u108 108),(R (R (R Z5123 u32 32) u84 84) u96 96),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R Z1600 u96 96),(R Z6723 u98 98),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R (R (R Z2607 u98 98) u118 118) u122 122),Z7471,(R (R (R Z2607 u98 98) u118 118) u122 122),(R (R (R Z2607 u98 98) u118 118) u122 122)⟩,Z3719⟩,⟨⟨(R Z807 u96 96),(R (R (R (R Z5349 u32 32) u90 90) u96 96) u120 120),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R (R Z1870 u98 98) u108 108),(R Z6861 u98 98),(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7688 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z3978 u84 84)⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4734,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1082,(R (R (R Z5595 u32 32) u96 96) u120 120),Z1082,Z1082⟩,⟨(R u57 Z2095 57),Z7022,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7831,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z479,Z4975,Z479,Z479⟩,⟨Z1372,(R Z5722 u120 120),Z1372,Z1372⟩,⟨(R u63 Z2420 63),Z7284,(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3545⟩,⟨⟨(R Z651 u69 69),(R Z5149 u84 84),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1723,Z6770,Z1723,Z1723⟩,⟨Z2643,Z7513,Z2643,Z2643⟩,Z3764⟩,⟨⟨(R u65 Z856 65),(R Z5382 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1923 u69 69),Z6895,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u63 Z2830 63),(R (R Z7719 u44 44) u108 108),(R u63 Z2830 63),(R u63 Z2830 63)⟩,(R (R Z4201 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4263 u32 32) u90 90) u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z879,(R Z5390 u90 90),Z879,Z879⟩,⟨Z1937,Z6911,Z1937,Z1937⟩,⟨(R u63 Z2839 63),(R (R Z7729 u44 44) u108 108),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4755 u32 32) u84 84) u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1108,(R (R Z5601 u32 32) u96 96),Z1108,Z1108⟩,⟨(R u121 Z2119 121),Z7035,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u128 (R (R (R Z3315 u96 96) u120 120) u127 127) 128),Z7842,(R u128 (R (R (R Z3315 u96 96) u120 120) u127 127) 128),(R u128 (R (R (R Z3315 u96 96) u120 120) u127 127) 128)⟩⟩,⟨⟨Z493,(R (R Z4983 u32 32) u96 96),Z493,Z493⟩,⟨Z1379,(R Z5744 u120 120),Z1379,Z1379⟩,⟨Z2432,(R Z7297 u28 28),Z2432,Z2432⟩,Z3563⟩,⟨⟨Z663,(R (R Z5180 u84 84) u120 120),Z663,Z663⟩,⟨Z1734,Z6780,Z1734,Z1734⟩,⟨Z2649,(R (R (R Z7527 u28 28) u44 44) u108 108),Z2649,Z2649⟩,Z3782⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4422 u32 32) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z961,(R (R Z5434 u32 32) u96 96),Z961,Z961⟩,⟨(R u7 Z1987 7),Z6937,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2904 u54 54) u64 64),(R (R (R Z7750 u28 28) u44 44) u108 108),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4831 u32 32) u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1148 7),(R (R Z5619 u32 32) u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z2187 u98 98) u110 110) u122 122),(R (R Z7078 u44 44) u108 108),(R (R (R Z2187 u98 98) u110 110) u122 122),(R (R (R Z2187 u98 98) u110 110) u122 122)⟩,Z3357⟩,⟨⟨Z540,Z5029,Z540,Z540⟩,⟨(R (R Z1445 u84 84) u96 96),Z5794,(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨Z2489,(R (R Z7379 u44 44) u108 108),Z2489,Z2489⟩,Z3620⟩,⟨⟨(R u7 Z719 7),(R (R Z5238 u32 32) u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1813,(R Z6810 u98 98),Z1813,Z1813⟩,⟨Z2670,Z7586,Z2670,Z2670⟩,Z3829⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4447 u32 32) u96 96),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z992 u28 28),(R (R Z5512 u32 32) u96 96),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z2030,Z6969,Z2030,Z2030⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7777,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z387,(R Z4865 u120 120),Z387,Z387⟩,⟨Z1201,(R (R Z5638 u32 32) u96 96),Z1201,Z1201⟩,⟨(R Z2240 u108 108),(R (R Z7168 u44 44) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3427⟩,⟨⟨Z577,(R Z5106 u84 84),Z577,Z577⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5864,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u121 Z2547 121),Z7442,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3677⟩,⟨⟨Z776,(R Z5336 u90 90),Z776,Z776⟩,⟨(R Z1839 u44 44),(R (R (R Z6844 u28 28) u44 44) u108 108),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2686,Z7632,Z2686,Z2686⟩,Z3868⟩⟩,⟨⟨⟨Z268,Z4590,Z268,Z268⟩,⟨Z1067,(R Z5578 u120 120),Z1067,Z1067⟩,⟨Z2069,(R Z7000 u28 28),Z2069,Z2069⟩,⟨(R Z3069 u127 127),(R (R (R Z7813 u44 44) u98 98) u108 108),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z447,(R (R (R Z4939 u32 32) u90 90) u96 96),Z447,Z447⟩,⟨(R u30 Z1293 30),(R Z5684 u120 120),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R (R Z7253 u28 28) u44 44) u108 108),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3500⟩,⟨⟨Z625,(R Z5132 u84 84),Z625,Z625⟩,⟨Z1659,Z6733,Z1659,Z1659⟩,⟨Z2616,(R (R Z7484 u44 44) u108 108),Z2616,Z2616⟩,Z3737⟩,⟨⟨(R u1 Z823 1),(R Z5359 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1900,Z6875,Z1900,Z1900⟩,⟨Z2761,(R Z7695 u28 28),Z2761,Z2761⟩,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4318 u32 32) u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R (R Z911 u66 66) u84 84) u90 90),(R (R Z5400 u90 90) u120 120),(R (R (R Z911 u66 66) u84 84) u90 90),(R (R (R Z911 u66 66) u84 84) u90 90)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6920,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R Z2872 u120 120) u127 127),(R Z7736 u28 28),(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z328 71),Z4774,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R (R Z5605 u32 32) u96 96) u120 120),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u121 Z2126 121),Z7051,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3321,Z7846,Z3321,Z3321⟩⟩,⟨⟨Z517,(R (R Z4987 u32 32) u96 96),Z517,Z517⟩,⟨Z1387,Z5754,Z1387,Z1387⟩,⟨(R Z2448 u127 127),Z7302,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3569⟩,⟨⟨Z683,(R (R Z5187 u84 84) u120 120),Z683,Z683⟩,⟨Z1787,(R (R Z6789 u44 44) u108 108),Z1787,Z1787⟩,⟨Z2658,Z7537,Z2658,Z2658⟩,Z3787⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4427 u32 32) u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z968 u84 84),(R (R Z5438 u32 32) u96 96),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1996 7),Z6941,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2945 57),(R Z7754 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4835 u32 32) u96 96) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1163 71),(R (R Z5623 u32 32) u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2207,(R Z7134 u28 28),Z2207,Z2207⟩,Z3376⟩,⟨⟨Z545,(R (R Z5070 u84 84) u120 120),Z545,Z545⟩,⟨Z1461,(R Z5808 u120 120),Z1461,Z1461⟩,⟨Z2507,Z7390,Z2507,Z2507⟩,Z3644⟩,⟨⟨(R u71 Z733 71),(R (R Z5242 u32 32) u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1817,Z6817,Z1817,Z1817⟩,⟨Z2674,(R Z7594 u28 28),Z2674,Z2674⟩,Z3835⟩⟩,⟨⟨⟨Z163,(R (R Z4454 u32 32) u96 96),Z163,Z163⟩,⟨Z1023,(R (R Z5516 u32 32) u96 96),Z1023,Z1023⟩,⟨Z2044,Z6979,Z2044,Z2044⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R Z7791 u44 44) u108 108),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4886 u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R Z5643 u32 32) u96 96),(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7179,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3437⟩,⟨⟨Z584,(R (R (R Z5116 u32 32) u84 84) u96 96),Z584,Z584⟩,⟨Z1553,Z6714,Z1553,Z1553⟩,⟨Z2560,(R Z7452 u28 28),Z2560,Z2560⟩,Z3707⟩,⟨⟨(R Z783 u32 32),(R (R (R Z5342 u32 32) u90 90) u96 96),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1854,(R Z6848 u98 98),Z1854,Z1854⟩,⟨Z2706,(R Z7649 u28 28),Z2706,Z2706⟩,Z3882⟩⟩,⟨⟨⟨Z287,Z4623,Z287,Z287⟩,⟨(R Z1074 u69 69),(R (R Z5588 u32 32) u96 96),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R Z2079 u120 120),(R Z7011 u98 98),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7822,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z456,(R (R Z4949 u90 90) u120 120),Z456,Z456⟩,⟨Z1353,Z5698,Z1353,Z1353⟩,⟨Z2406,(R (R Z7261 u44 44) u108 108),Z2406,Z2406⟩,Z3512⟩,⟨⟨Z631,(R Z5139 u84 84),Z631,Z631⟩,⟨(R u65 Z1700 65),(R Z6754 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2625,(R Z7491 u28 28),Z2625,Z2625⟩,Z3756⟩,⟨⟨(R u65 Z843 65),(R Z5366 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1908,(R (R Z6880 u44 44) u108 108),Z1908,Z1908⟩,⟨(R (R Z2769 u118 118) u125 125),Z7702,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4342,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R Z916 u66 66) u84 84) u90 90),(R (R Z5409 u90 90) u120 120),(R (R (R Z916 u66 66) u84 84) u90 90),(R (R (R Z916 u66 66) u84 84) u90 90)⟩,⟨(R (R Z1973 u98 98) u118 118),Z6925,(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7740 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4796 u90 90) u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1132 7),(R (R Z5610 u32 32) u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2145,Z7061,Z2145,Z2145⟩,⟨Z3333,(R (R Z7850 u44 44) u108 108),Z3333,Z3333⟩⟩,⟨⟨Z523,Z4995,Z523,Z523⟩,⟨Z1391,Z5777,Z1391,Z1391⟩,⟨(R Z2452 u127 127),Z7340,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3575⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5204 u90 90),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1792,(R Z6796 u28 28),Z1792,Z1792⟩,⟨Z2662,Z7560,Z2662,Z2662⟩,Z3803⟩⟩,⟨⟨⟨Z88,(R (R Z4434 u32 32) u96 96),Z88,Z88⟩,⟨Z974,Z5454,Z974,Z974⟩,⟨(R u71 Z2012 71),Z6950,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2955 121),(R Z7762 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4842,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1171 71),(R (R Z5628 u32 32) u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2228,(R (R (R Z7148 u44 44) u98 98) u108 108),Z2228,Z2228⟩,Z3385⟩,⟨⟨Z551,(R (R Z5083 u84 84) u90 90),Z551,Z551⟩,⟨Z1490,(R Z5820 u120 120),Z1490,Z1490⟩,⟨(R u57 Z2518 57),Z7409,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3651⟩,⟨⟨(R u71 Z742 71),Z5250,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1822,Z6832,Z1822,Z1822⟩,⟨Z2678,(R (R (R Z7608 u44 44) u98 98) u108 108),Z2678,Z2678⟩,Z3858⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),(R (R Z4462 u32 32) u96 96),(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,⟨Z1049,Z5521,Z1049,Z1049⟩,⟨Z2050,Z6987,Z2050,Z2050⟩,⟨(R u57 Z3033 57),(R (R (R Z7799 u44 44) u98 98) u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4908 u32 32) u84 84) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1248 57),(R (R Z5648 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2321 u61 61),(R (R Z7198 u44 44) u108 108),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3446⟩,⟨⟨(R Z594 u108 108),(R (R (R Z5120 u32 32) u84 84) u96 96),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R Z1574 u32 32),Z6718,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R (R Z7464 u44 44) u98 98) u108 108),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3713⟩,⟨⟨Z795,(R (R (R Z5346 u32 32) u90 90) u96 96),Z795,Z795⟩,⟨(R Z1867 u98 98),(R Z6858 u98 98),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R (R Z2717 u84 84) u120 120),Z7679,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3886⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4659,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u30 Z1078 30),(R (R Z5592 u32 32) u96 96),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2083,(R (R Z7018 u44 44) u108 108),Z2083,Z2083⟩,⟨(R u128 Z3115 128),(R (R Z7827 u44 44) u108 108),(R u128 Z3115 128),(R u128 Z3115 128)⟩⟩,⟨⟨Z467,(R (R Z4966 u32 32) u96 96),Z467,Z467⟩,⟨(R Z1365 u28 28),(R Z5705 u120 120),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u63 Z2413 63),(R (R Z7274 u44 44) u108 108),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3521⟩,⟨⟨Z644,(R Z5144 u84 84),Z644,Z644⟩,⟨(R Z1706 u98 98),Z6764,(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2637,Z7503,Z2637,Z2637⟩,Z3761⟩,⟨⟨(R u65 Z851 65),(R Z5377 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1920 u69 69),Z6892,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u63 Z2827 63),(R (R (R Z7708 u44 44) u98 98) u108 108),(R u63 Z2827 63),(R u63 Z2827 63)⟩,(R (R (R Z4138 u32 32) u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4371 u32 32) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z940,(R Z5428 u120 120),Z940,Z940⟩,⟨Z1977,Z6929,Z1977,Z1977⟩,⟨Z2897,(R (R (R (R Z7744 u28 28) u44 44) u98 98) u108 108),Z2897,Z2897⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4827 u32 32) u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1141 7),(R (R (R Z5614 u32 32) u96 96) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z7073,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3341⟩,⟨⟨Z531,Z5017,Z531,Z531⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),Z5784,(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z7358 u28 28) u44 44) u108 108),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3603⟩,⟨⟨(R u7 Z710 7),(R (R Z5222 u32 32) u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1797,Z6805,Z1797,Z1797⟩,⟨Z2666,Z7566,Z2666,Z2666⟩,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4439 u32 32) u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z982,Z5501,Z982,Z982⟩,⟨(R u71 Z2019 71),Z6960,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2962 121),(R Z7767 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4852,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1182,(R (R Z5633 u32 32) u96 96),Z1182,Z1182⟩,⟨(R Z2236 u108 108),Z7158,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3415⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z5092 u84 84),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5847 u120 120),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u121 Z2538 121),Z7421,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3663⟩,⟨⟨(R u71 Z749 71),(R (R Z5324 u90 90) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1830,(R Z6839 u28 28),Z1830,Z1830⟩,⟨Z2682,Z7625,Z2682,Z2682⟩,Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4523,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1056,Z5553,Z1056,Z1056⟩,⟨Z2057,(R (R Z6993 u28 28) u98 98),Z2057,Z2057⟩,⟨(R u121 Z3048 121),(R (R (R Z7808 u44 44) u98 98) u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4924 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1277 121),Z5661,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2339,(R (R Z7223 u44 44) u108 108),Z2339,Z2339⟩,Z3472⟩,⟨⟨(R Z598 u108 108),(R (R (R (R Z5124 u32 32) u84 84) u96 96) u120 120),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R (R Z1601 u96 96) u127 127),Z6725,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R (R Z2608 u118 118) u122 122),Z7473,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3721⟩,⟨⟨(R Z808 u96 96),(R (R (R Z5350 u32 32) u90 90) u96 96),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1871,(R (R Z6865 u44 44) u108 108),Z1871,Z1871⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z7689 u28 28) u98 98),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3994⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R (R Z4738 u32 32) u96 96),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u30 Z1087 30),(R (R Z5596 u32 32) u96 96),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u57 Z2099 57),Z7024,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7833 u44 44) u108 108),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z487 u66 66) u90 90),(R (R Z4979 u32 32) u96 96),(R (R Z487 u66 66) u90 90),(R (R Z487 u66 66) u90 90)⟩,⟨Z1373,Z5723,Z1373,Z1373⟩,⟨Z2423,(R (R Z7287 u44 44) u108 108),Z2423,Z2423⟩,Z3546⟩,⟨⟨Z652,(R Z5151 u84 84),Z652,Z652⟩,⟨Z1724,(R Z6771 u98 98),Z1724,Z1724⟩,⟨Z2644,(R (R Z7518 u44 44) u108 108),Z2644,Z2644⟩,Z3775⟩,⟨⟨Z859,(R Z5383 u90 90),Z859,Z859⟩,⟨Z1924,Z6896,Z1924,Z1924⟩,⟨Z2831,(R (R Z7723 u44 44) u108 108),Z2831,Z2831⟩,(R (R Z4202 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4266 u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z882,(R Z5393 u90 90),Z882,Z882⟩,⟨(R (R Z1945 u46 46) u54 54),Z6912,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u63 Z2842 63),Z7732,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4762 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1114,(R (R Z5602 u32 32) u96 96),Z1114,Z1114⟩,⟨(R u121 Z2121 121),(R Z7043 u28 28),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3317,(R (R Z7843 u44 44) u108 108),Z3317,Z3317⟩⟩,⟨⟨Z503,(R (R Z4984 u32 32) u96 96),Z503,Z503⟩,⟨Z1381,(R Z5747 u120 120),Z1381,Z1381⟩,⟨Z2434,Z7298,Z2434,Z2434⟩,Z3564⟩,⟨⟨(R u30 Z664 30),(R Z5181 u84 84),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1735,Z6782,Z1735,Z1735⟩,⟨Z2651,(R Z7528 u28 28),Z2651,Z2651⟩,Z3783⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4423 u32 32) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z964 u84 84),(R (R Z5435 u32 32) u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1990 7),(R Z6938 u98 98),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2939 57),(R Z7751 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4832 u32 32) u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1149 7),(R (R Z5620 u32 32) u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R (R Z2188 u98 98) u108 108) u110 110) u122 122),Z7080,(R (R (R (R Z2188 u98 98) u108 108) u110 110) u122 122),(R (R (R (R Z2188 u98 98) u108 108) u110 110) u122 122)⟩,Z3372⟩,⟨⟨Z541,(R Z5039 u120 120),Z541,Z541⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),Z5796,(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨(R u128 Z2490 128),Z7382,(R u128 Z2490 128),(R u128 Z2490 128)⟩,Z3632⟩,⟨⟨(R u7 Z722 7),(R (R Z5239 u32 32) u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1814,Z6813,Z1814,Z1814⟩,⟨Z2671,(R Z7588 u28 28),Z2671,Z2671⟩,Z3830⟩⟩,⟨⟨⟨Z141,(R (R Z4450 u32 32) u96 96),Z141,Z141⟩,⟨(R Z994 u28 28),(R (R Z5513 u32 32) u96 96),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z2036,Z6973,Z2036,Z2036⟩,⟨(R u57 Z3020 57),(R (R Z7778 u44 44) u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4868,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1203 u32 32),(R (R Z5639 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2241,(R (R Z7169 u44 44) u108 108),Z2241,Z2241⟩,Z3428⟩,⟨⟨Z578,(R Z5110 u84 84),Z578,Z578⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5866 u120 120),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u121 Z2548 121),(R Z7446 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3689⟩,⟨⟨(R Z779 u32 32),(R (R Z5337 u90 90) u120 120),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R Z1844 u44 44),(R Z6845 u28 28),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2694,Z7634,Z2694,Z2694⟩,Z3875⟩⟩,⟨⟨⟨Z269,Z4602,Z269,Z269⟩,⟨(R Z1070 u69 69),(R Z5581 u120 120),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z2071,Z7003,Z2071,Z2071⟩,⟨Z3071,(R (R (R Z7814 u44 44) u98 98) u108 108),Z3071,Z3071⟩⟩,⟨⟨Z450,(R Z4943 u90 90),Z450,Z450⟩,⟨(R u30 Z1305 30),Z5693,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2401,(R Z7254 u28 28),Z2401,Z2401⟩,Z3501⟩,⟨⟨Z626,(R (R Z5135 u84 84) u120 120),Z626,Z626⟩,⟨(R u1 Z1663 1),Z6743,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2619,(R (R Z7485 u44 44) u108 108),Z2619,Z2619⟩,Z3738⟩,⟨⟨(R u1 Z825 1),(R (R Z5360 u90 90) u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1902,Z6876,Z1902,Z1902⟩,⟨Z2764,(R Z7696 u28 28),Z2764,Z2764⟩,(R (R Z4069 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4319 u32 32) u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z913 u66 66) u84 84),(R (R Z5405 u90 90) u120 120),(R (R Z913 u66 66) u84 84),(R (R Z913 u66 66) u84 84)⟩,⟨Z1954,(R Z6922 u28 28),Z1954,Z1954⟩,⟨(R (R Z2873 u120 120) u127 127),(R (R (R Z7737 u28 28) u44 44) u108 108),(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z329 71),Z4778,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5606 u32 32) u96 96),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u121 Z2128 121),(R Z7058 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3323,Z7847,Z3323,Z3323⟩⟩,⟨⟨Z518,(R (R (R Z4988 u32 32) u96 96) u120 120),Z518,Z518⟩,⟨Z1388,Z5759,Z1388,Z1388⟩,⟨Z2449,(R (R Z7303 u44 44) u108 108),Z2449,Z2449⟩,Z3570⟩,⟨⟨Z689,(R (R Z5190 u84 84) u120 120),Z689,Z689⟩,⟨Z1788,Z6791,Z1788,Z1788⟩,⟨Z2659,(R Z7541 u98 98),Z2659,Z2659⟩,Z3789⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4429 u32 32) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z969,(R (R Z5439 u32 32) u96 96),Z969,Z969⟩,⟨(R u7 Z1997 7),(R (R Z6942 u44 44) u108 108),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2946 57),(R (R (R Z7755 u28 28) u44 44) u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4836 u32 32) u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1165 71),(R (R Z5625 u32 32) u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2210 u44 44),(R Z7145 u98 98),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3378⟩,⟨⟨Z546,(R (R (R (R Z5075 u32 32) u84 84) u90 90) u96 96),Z546,Z546⟩,⟨Z1484,Z5809,Z1484,Z1484⟩,⟨(R u57 Z2509 57),(R (R Z7392 u44 44) u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3645⟩,⟨⟨(R u71 Z736 71),(R (R Z5243 u32 32) u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1818,(R Z6829 u28 28),Z1818,Z1818⟩,⟨Z2675,(R Z7595 u28 28),Z2675,Z2675⟩,Z3837⟩⟩,⟨⟨⟨Z164,(R (R Z4455 u32 32) u96 96),Z164,Z164⟩,⟨Z1044,(R (R Z5517 u32 32) u96 96),Z1044,Z1044⟩,⟨Z2045,Z6980,Z2045,Z2045⟩,⟨(R u63 (R u57 Z3030 57) 63),(R (R Z7792 u44 44) u108 108),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4891 u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z5644 u32 32) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7192 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3439⟩,⟨⟨Z586,(R (R (R Z5117 u32 32) u84 84) u96 96),Z586,Z586⟩,⟨(R u63 Z1566 63),Z6715,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2570,Z7454,Z2570,Z2570⟩,Z3708⟩,⟨⟨(R Z784 u32 32),(R (R (R Z5343 u32 32) u90 90) u96 96),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1863,(R (R Z6852 u44 44) u108 108),Z1863,Z1863⟩,⟨(R Z2713 u120 120),Z7668,(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3883⟩⟩,⟨⟨⟨Z288,Z4635,Z288,Z288⟩,⟨(R Z1075 u69 69),(R (R Z5589 u32 32) u96 96),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R Z2080 u120 120),(R (R (R Z7012 u44 44) u98 98) u108 108),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R Z7823 u44 44) u108 108),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z458,(R (R Z4953 u32 32) u96 96),Z458,Z458⟩,⟨Z1358,(R Z5699 u120 120),Z1358,Z1358⟩,⟨(R u63 Z2407 63),(R Z7266 u98 98),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3515⟩,⟨⟨Z632,(R Z5140 u84 84),Z632,Z632⟩,⟨(R u65 Z1701 65),Z6759,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2632,(R (R Z7497 u44 44) u108 108),Z2632,Z2632⟩,Z3758⟩,⟨⟨(R u65 Z845 65),(R (R Z5370 u90 90) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1909,Z6881,Z1909,Z1909⟩,⟨(R (R Z2770 u118 118) u125 125),Z7703,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4358 u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z917,(R (R Z5412 u90 90) u120 120),Z917,Z917⟩,⟨(R (R Z1974 u110 110) u118 118),Z6926,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2884,(R (R Z7741 u28 28) u98 98),Z2884,Z2884⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z4800 u32 32) u96 96),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u7 Z1135 7),(R (R Z5611 u32 32) u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z7063,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3335,(R (R Z7851 u44 44) u108 108),Z3335,Z3335⟩⟩,⟨⟨Z525,Z5005,Z525,Z525⟩,⟨Z1392,Z5779,Z1392,Z1392⟩,⟨(R Z2453 u127 127),Z7344,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3577⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5205 u90 90) u120 120),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1793,Z6801,Z1793,Z1793⟩,⟨Z2663,(R (R Z7561 u44 44) u108 108),Z2663,Z2663⟩,Z3805⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4435 u32 32) u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z976,(R Z5470 u120 120),Z976,Z976⟩,⟨(R u71 Z2013 71),(R (R Z6955 u44 44) u108 108),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2956 121),(R (R (R Z7763 u28 28) u44 44) u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4843,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1172 71),(R (R (R Z5629 u32 32) u96 96) u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2230,(R Z7151 u98 98),Z2230,Z2230⟩,Z3386⟩,⟨⟨Z557,(R (R (R Z5085 u84 84) u90 90) u120 120),Z557,Z557⟩,⟨(R (R Z1495 u94 94) u125 125),Z5821,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u57 Z2524 57),Z7412,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3653⟩,⟨⟨(R u71 Z745 71),(R Z5300 u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1824,Z6834,Z1824,Z1824⟩,⟨Z2679,(R (R Z7614 u44 44) u108 108),Z2679,Z2679⟩,Z3859⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),(R (R Z4463 u32 32) u96 96),(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,⟨Z1051,(R Z5529 u120 120),Z1051,Z1051⟩,⟨Z2053,(R (R Z6988 u44 44) u108 108),Z2053,Z2053⟩,⟨(R u57 Z3034 57),(R Z7802 u98 98),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4915 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1250 57),(R (R (R Z5650 u32 32) u96 96) u120 120),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2332,Z7200,Z2332,Z2332⟩,Z3469⟩,⟨⟨(R Z595 u108 108),(R (R (R Z5121 u32 32) u84 84) u96 96),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1590,Z6720,Z1590,Z1590⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z7466 u98 98),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3715⟩,⟨⟨Z797,(R (R (R Z5347 u32 32) u90 90) u96 96),Z797,Z797⟩,⟨(R (R Z1868 u98 98) u108 108),(R (R (R Z6859 u44 44) u98 98) u108 108),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R (R Z2718 u84 84) u120 120),(R (R Z7683 u44 44) u108 108),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,(R (R Z3923 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R Z4663 u120 120),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1079,(R (R Z5593 u32 32) u96 96),Z1079,Z1079⟩,⟨(R u57 Z2086 57),Z7019,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3121 u108 108) u122 122),(R (R Z7828 u44 44) u108 108),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨Z470,Z4969,Z470,Z470⟩,⟨Z1369,Z5715,Z1369,Z1369⟩,⟨(R u63 Z2415 63),Z7278,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3522⟩,⟨⟨(R Z646 u69 69),(R (R Z5145 u84 84) u120 120),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1718,Z6766,Z1718,Z1718⟩,⟨Z2638,(R (R Z7508 u44 44) u108 108),Z2638,Z2638⟩,Z3762⟩,⟨⟨(R u65 Z853 65),(R Z5378 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1921 u69 69),(R Z6893 u98 98),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2828,Z7713,Z2828,Z2828⟩,(R (R (R Z4139 u32 32) u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4374,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z943,(R (R Z5431 u32 32) u96 96),Z943,Z943⟩,⟨(R u7 Z1981 7),Z6930,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2899 u54 54) u64 64),(R (R Z7745 u28 28) u98 98),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4828 u32 32) u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1143 7),(R (R Z5615 u32 32) u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R (R Z2183 u98 98) u108 108) u110 110) u122 122),(R Z7074 u98 98),(R (R (R (R Z2183 u98 98) u108 108) u110 110) u122 122),(R (R (R (R Z2183 u98 98) u108 108) u110 110) u122 122)⟩,Z3351⟩,⟨⟨Z532,(R Z5018 u120 120),Z532,Z532⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R Z5786 u120 120),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z7359 u28 28),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3610⟩,⟨⟨(R u7 Z713 7),(R (R Z5235 u32 32) u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1799,Z6807,Z1799,Z1799⟩,⟨Z2667,(R Z7578 u28 28),Z2667,Z2667⟩,Z3826⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4442 u32 32) u96 96),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z983,(R (R Z5509 u32 32) u96 96),Z983,Z983⟩,⟨(R u71 Z2021 71),Z6962,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2963 121),(R Z7771 u98 98),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z369 71),Z4853,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1189,(R (R Z5634 u32 32) u96 96),Z1189,Z1189⟩,⟨(R Z2237 u108 108),(R (R Z7163 u44 44) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3422⟩,⟨⟨Z573,(R Z5095 u84 84),Z573,Z573⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5854 u120 120),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u121 Z2541 121),(R Z7434 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3671⟩,⟨⟨(R u71 Z751 71),(R Z5325 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1831,(R (R Z6840 u28 28) u98 98),Z1831,Z1831⟩,⟨Z2683,(R (R Z7627 u44 44) u108 108),Z2683,Z2683⟩,Z3863⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4527,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1058,Z5555,Z1058,Z1058⟩,⟨Z2058,(R Z6995 u28 28),Z2058,Z2058⟩,⟨(R u121 Z3058 121),(R Z7809 u98 98),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z436,Z4926,Z436,Z436⟩,⟨(R u121 Z1279 121),Z5664,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R Z7244 u44 44) u108 108),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3473⟩,⟨⟨Z599,(R (R (R Z5125 u32 32) u84 84) u96 96),Z599,Z599⟩,⟨(R (R Z1602 u96 96) u127 127),Z6726,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R (R (R Z2611 u98 98) u118 118) u122 122),(R (R Z7479 u44 44) u108 108),(R (R (R Z2611 u98 98) u118 118) u122 122),(R (R (R Z2611 u98 98) u118 118) u122 122)⟩,Z3722⟩,⟨⟨(R Z809 u96 96),(R Z5352 u90 90),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1879,Z6869,Z1879,Z1879⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7692 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R (R Z3998 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4748 u120 120),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1088,(R (R Z5598 u32 32) u96 96),Z1088,Z1088⟩,⟨(R u121 Z2112 121),Z7026,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7834,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z490 u66 66) u90 90),(R (R Z4980 u32 32) u96 96),(R (R Z490 u66 66) u90 90),(R (R Z490 u66 66) u90 90)⟩,⟨Z1375,(R Z5735 u120 120),Z1375,Z1375⟩,⟨Z2428,(R (R Z7288 u44 44) u108 108),Z2428,Z2428⟩,Z3547⟩,⟨⟨Z653,(R Z5153 u84 84),Z653,Z653⟩,⟨Z1726,Z6774,Z1726,Z1726⟩,⟨Z2645,Z7519,Z2645,Z2645⟩,Z3776⟩,⟨⟨Z864,(R Z5384 u90 90),Z864,Z864⟩,⟨Z1925,(R (R Z6897 u44 44) u108 108),Z1925,Z1925⟩,⟨(R u63 Z2833 63),Z7724,(R u63 Z2833 63),(R u63 Z2833 63)⟩,(R (R Z4203 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4278 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z887,(R (R Z5394 u90 90) u120 120),Z887,Z887⟩,⟨(R (R Z1948 u46 46) u54 54),Z6915,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2863,(R (R Z7733 u28 28) u98 98),Z2863,Z2863⟩⟩,⟨⟨(R u71 Z322 71),(R Z4768 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1123 u94 94),(R (R Z5603 u32 32) u96 96),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2123 121),Z7048,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3318,(R (R Z7844 u44 44) u108 108),Z3318,Z3318⟩⟩,⟨⟨Z514,(R (R Z4985 u32 32) u96 96),Z514,Z514⟩,⟨Z1384,(R Z5750 u120 120),Z1384,Z1384⟩,⟨Z2438,(R Z7299 u98 98),Z2438,Z2438⟩,Z3566⟩,⟨⟨Z679,(R Z5183 u84 84),Z679,Z679⟩,⟨Z1765,Z6784,Z1765,Z1765⟩,⟨Z2652,(R Z7530 u28 28),Z2652,Z2652⟩,Z3784⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4425 u32 32) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z966 u84 84),(R (R Z5436 u32 32) u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1992 7),Z6939,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2940 57),(R Z7752 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4833 u32 32) u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1158 71),(R (R Z5621 u32 32) u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2189,(R (R Z7124 u44 44) u108 108),Z2189,Z2189⟩,Z3373⟩,⟨⟨Z543,(R (R (R Z5060 u32 32) u84 84) u96 96),Z543,Z543⟩,⟨Z1447,(R Z5799 u120 120),Z1447,Z1447⟩,⟨(R u128 Z2500 128),(R (R Z7388 u44 44) u108 108),(R u128 Z2500 128),(R u128 Z2500 128)⟩,Z3633⟩,⟨⟨(R u7 Z723 7),(R (R Z5240 u32 32) u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1815,(R (R Z6814 u44 44) u108 108),Z1815,Z1815⟩,⟨Z2672,(R Z7592 u28 28),Z2672,Z2672⟩,Z3831⟩⟩,⟨⟨⟨Z161,(R (R Z4451 u32 32) u96 96),Z161,Z161⟩,⟨(R Z995 u28 28),(R (R Z5514 u32 32) u96 96),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨Z2041,Z6976,Z2041,Z2041⟩,⟨(R u57 Z3021 57),(R (R Z7787 u44 44) u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4869,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1206 u32 32),(R (R (R Z5640 u32 32) u96 96) u120 120),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2295,Z7172,Z2295,Z2295⟩,Z3430⟩,⟨⟨Z580,(R Z5111 u84 84),Z580,Z580⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5869 u120 120),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u121 Z2550 121),(R (R (R Z7449 u28 28) u44 44) u108 108),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3691⟩,⟨⟨(R Z781 u32 32),(R (R (R Z5340 u32 32) u90 90) u96 96),(R Z781 u32 32),(R Z781 u32 32)⟩,⟨Z1850,(R Z6846 u28 28),Z1850,Z1850⟩,⟨Z2695,(R (R Z7639 u44 44) u108 108),Z2695,Z2695⟩,Z3880⟩⟩,⟨⟨⟨Z270,Z4607,Z270,Z270⟩,⟨(R Z1072 u69 69),(R Z5584 u120 120),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z2074,(R (R Z7005 u44 44) u108 108),Z2074,Z2074⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z7815 u98 98),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z452,(R Z4946 u90 90),Z452,Z452⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5695 u120 120),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2402,(R Z7255 u28 28),Z2402,Z2402⟩,Z3503⟩,⟨⟨Z628,(R Z5136 u84 84),Z628,Z628⟩,⟨(R u1 Z1672 1),(R (R Z6744 u44 44) u108 108),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2620,Z7488,Z2620,Z2620⟩,Z3739⟩,⟨⟨(R u1 Z827 1),(R Z5364 u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1903,(R (R Z6878 u44 44) u108 108),Z1903,Z1903⟩,⟨(R (R Z2766 u118 118) u125 125),Z7699,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,(R (R Z4070 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4322,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R (R Z914 u66 66) u84 84) u90 90),(R Z5406 u90 90),(R (R (R Z914 u66 66) u84 84) u90 90),(R (R (R Z914 u66 66) u84 84) u90 90)⟩,⟨(R (R (R Z1971 u98 98) u110 110) u118 118),Z6923,(R (R (R Z1971 u98 98) u110 110) u118 118),(R (R (R Z1971 u98 98) u110 110) u118 118)⟩,⟨(R Z2874 u120 120),(R Z7738 u28 28),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4786 u32 32) u90 90) u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5608 u32 32) u96 96),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2131,Z7059,Z2131,Z2131⟩,⟨Z3326,Z7848,Z3326,Z3326⟩⟩,⟨⟨Z519,(R (R Z4989 u32 32) u96 96),Z519,Z519⟩,⟨Z1389,Z5761,Z1389,Z1389⟩,⟨(R Z2450 u127 127),(R Z7333 u28 28),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3572⟩,⟨⟨(R Z699 u94 94),(R (R (R Z5195 u32 32) u90 90) u96 96),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1790,Z6793,Z1790,Z1790⟩,⟨Z2660,(R Z7544 u98 98),Z2660,Z2660⟩,Z3792⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4430 u32 32) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z971,(R (R (R Z5440 u32 32) u96 96) u120 120),Z971,Z971⟩,⟨(R u71 Z2007 71),Z6945,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2947 57),(R (R (R Z7759 u28 28) u44 44) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4838,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1167 71),(R (R Z5626 u32 32) u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2212 u44 44),(R Z7146 u98 98),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3382⟩,⟨⟨Z547,(R (R Z5080 u84 84) u90 90),Z547,Z547⟩,⟨Z1485,(R Z5811 u120 120),Z1485,Z1485⟩,⟨(R u57 Z2512 57),Z7398,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3647⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5244 u32 32) u96 96) u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1819,Z6830,Z1819,Z1819⟩,⟨Z2676,Z7603,Z2676,Z2676⟩,Z3839⟩⟩,⟨⟨⟨Z185,(R (R (R Z4458 u32 32) u96 96) u120 120),Z185,Z185⟩,⟨Z1046,(R (R (R Z5518 u32 32) u96 96) u120 120),Z1046,Z1046⟩,⟨Z2046,Z6981,Z2046,Z2046⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R Z7793 u44 44) u108 108),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4904 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1235,(R (R Z5645 u32 32) u96 96),Z1235,Z1235⟩,⟨(R (R Z2319 u46 46) u61 61),Z7193,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3443⟩,⟨⟨Z589,(R (R (R Z5118 u32 32) u84 84) u96 96),Z589,Z589⟩,⟨(R u63 Z1571 63),Z6716,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R (R Z2581 u54 54) u58 58),(R (R Z7457 u44 44) u108 108),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3710⟩,⟨⟨Z785,(R (R (R Z5344 u32 32) u90 90) u96 96),Z785,Z785⟩,⟨(R (R Z1865 u98 98) u108 108),Z6854,(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨(R (R Z2714 u84 84) u120 120),(R (R Z7674 u44 44) u108 108),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3884⟩⟩,⟨⟨⟨Z289,Z4642,Z289,Z289⟩,⟨Z1076,(R (R Z5590 u32 32) u96 96),Z1076,Z1076⟩,⟨(R Z2081 u120 120),(R Z7015 u98 98),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u128 Z3102 128),Z7824,(R u128 Z3102 128),(R u128 Z3102 128)⟩⟩,⟨⟨Z459,Z4956,Z459,Z459⟩,⟨(R Z1363 u28 28),Z5700,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2408,(R Z7267 u98 98),Z2408,Z2408⟩,Z3517⟩,⟨⟨Z635,(R Z5141 u84 84),Z635,Z635⟩,⟨(R u65 Z1703 65),(R (R Z6760 u44 44) u108 108),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2634,Z7499,Z2634,Z2634⟩,Z3759⟩,⟨⟨(R u65 Z847 65),(R Z5373 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1914,Z6883,Z1914,Z1914⟩,⟨Z2825,(R Z7705 u98 98),Z2825,Z2825⟩,(R Z4130 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4369 u32 32) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z926,(R (R Z5415 u90 90) u120 120),Z926,Z926⟩,⟨(R (R (R Z1975 u98 98) u110 110) u118 118),Z6927,(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R (R Z1975 u98 98) u110 110) u118 118)⟩,⟨Z2885,(R (R Z7742 u28 28) u98 98),Z2885,Z2885⟩⟩,⟨⟨Z334,(R (R Z4813 u32 32) u96 96),Z334,Z334⟩,⟨(R u7 Z1137 7),(R (R Z5612 u32 32) u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R Z7064 u44 44) u108 108),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3337⟩,⟨⟨Z526,(R Z5009 u120 120),Z526,Z526⟩,⟨Z1393,(R Z5780 u120 120),Z1393,Z1393⟩,⟨Z2454,(R (R Z7349 u44 44) u108 108),Z2454,Z2454⟩,Z3579⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z5209 u32 32) u96 96),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1794,(R (R Z6802 u44 44) u108 108),Z1794,Z1794⟩,⟨Z2664,(R (R Z7562 u44 44) u108 108),Z2664,Z2664⟩,Z3806⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4437 u32 32) u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z977,Z5476,Z977,Z977⟩,⟨(R u71 Z2016 71),Z6957,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2957 121),(R (R (R Z7764 u28 28) u44 44) u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4846 u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1174 71),(R (R Z5630 u32 32) u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2232,(R (R Z7154 u44 44) u108 108),Z2232,Z2232⟩,Z3388⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z5086 u84 84) u90 90),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5843,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u57 Z2525 57),(R Z7413 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3654⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5314 u32 32) u90 90) u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1825,(R (R Z6835 u44 44) u108 108),Z1825,Z1825⟩,⟨Z2680,(R (R Z7623 u44 44) u108 108),Z2680,Z2680⟩,Z3860⟩⟩,⟨⟨⟨(R Z192 u84 84),Z4494,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1053,(R Z5539 u120 120),Z1053,Z1053⟩,⟨Z2054,Z6990,Z2054,Z2054⟩,⟨(R u121 Z3046 121),(R Z7803 u98 98),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4918 u84 84) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1274 121),Z5655,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2334,(R (R Z7211 u44 44) u108 108),Z2334,Z2334⟩,Z3470⟩,⟨⟨(R Z596 u108 108),(R (R (R Z5122 u32 32) u84 84) u96 96),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1591,Z6722,Z1591,Z1591⟩,⟨Z2590,(R (R Z7470 u44 44) u108 108),Z2590,Z2590⟩,Z3716⟩,⟨⟨Z799,(R (R (R Z5348 u32 32) u90 90) u96 96),Z799,Z799⟩,⟨(R Z1869 u108 108),(R Z6860 u98 98),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2719,(R (R Z7684 u44 44) u108 108),Z2719,Z2719⟩,Z3967⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z4698 u120 120),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u30 Z1081 30),(R (R Z5594 u32 32) u96 96),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u57 Z2089 57),Z7021,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u63 Z3231 63),(R (R Z7829 u44 44) u108 108),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z473,Z4970,Z473,Z473⟩,⟨Z1370,Z5717,Z1370,Z1370⟩,⟨(R u63 Z2417 63),(R (R Z7283 u44 44) u108 108),(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3524⟩,⟨⟨(R Z647 u69 69),(R Z5146 u84 84),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1720,Z6768,Z1720,Z1720⟩,⟨Z2642,(R Z7512 u28 28),Z2642,Z2642⟩,Z3763⟩,⟨⟨(R u65 Z854 65),(R (R Z5379 u90 90) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1922 u69 69),Z6894,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2829,(R (R Z7714 u44 44) u108 108),Z2829,Z2829⟩,(R Z4142 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z4386,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z954,(R (R Z5432 u32 32) u96 96),Z954,Z954⟩,⟨(R u7 Z1984 7),Z6931,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2900 u54 54) u64 64),(R (R Z7747 u28 28) u98 98),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4829 u32 32) u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1145 7),(R (R Z5617 u32 32) u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),Z7075,(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,Z3352⟩,⟨⟨Z535,Z5021,Z535,Z535⟩,⟨(R (R Z1443 u90 90) u96 96),Z5790,(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z7372 u98 98),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3611⟩,⟨⟨(R u7 Z714 7),(R (R Z5236 u32 32) u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1802,(R Z6808 u28 28),Z1802,Z1802⟩,⟨Z2668,Z7579,Z2668,Z2668⟩,Z3827⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4443 u32 32) u96 96),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z986,(R (R Z5510 u32 32) u96 96),Z986,Z986⟩,⟨(R u71 Z2022 71),Z6965,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R Z7772 u44 44) u98 98) u108 108),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4856 u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1195,(R (R (R Z5635 u32 32) u96 96) u120 120),Z1195,Z1195⟩,⟨(R Z2238 u108 108),Z7164,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3424⟩,⟨⟨Z574,(R Z5097 u84 84),Z574,Z574⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5855,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u121 Z2542 121),Z7437,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3672⟩,⟨⟨Z758,(R (R (R Z5327 u32 32) u90 90) u96 96),Z758,Z758⟩,⟨Z1834,(R Z6841 u28 28),Z1834,Z1834⟩,⟨Z2684,(R (R Z7628 u44 44) u108 108),Z2684,Z2684⟩,Z3864⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4539,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1062,(R Z5556 u120 120),Z1062,Z1062⟩,⟨Z2061,(R Z6996 u28 28),Z2061,Z2061⟩,⟨(R u121 Z3059 121),(R Z7810 u98 98),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z440,Z4927,Z440,Z440⟩,⟨(R u121 Z1280 121),Z5670,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7247,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3495⟩,⟨⟨Z620,(R Z5127 u84 84),Z620,Z620⟩,⟨(R (R Z1603 u96 96) u127 127),Z6729,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R (R (R Z2612 u98 98) u118 118) u122 122),Z7480,(R (R (R Z2612 u98 98) u118 118) u122 122),(R (R (R Z2612 u98 98) u118 118) u122 122)⟩,Z3733⟩,⟨⟨(R Z810 u96 96),(R Z5354 u90 90),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1897,Z6872,Z1897,Z1897⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R (R Z7693 u28 28) u44 44) u108 108),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4018⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z4751 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1103,(R (R Z5599 u32 32) u96 96),Z1103,Z1103⟩,⟨(R u121 Z2115 121),(R (R Z7027 u44 44) u108 108),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7835,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z491 u66 66) u90 90),(R (R Z4981 u32 32) u96 96),(R (R Z491 u66 66) u90 90),(R (R Z491 u66 66) u90 90)⟩,⟨Z1376,(R Z5740 u120 120),Z1376,Z1376⟩,⟨Z2429,(R (R Z7289 u44 44) u108 108),Z2429,Z2429⟩,Z3548⟩,⟨⟨Z654,(R Z5163 u84 84),Z654,Z654⟩,⟨Z1727,Z6777,Z1727,Z1727⟩,⟨Z2646,Z7520,Z2646,Z2646⟩,Z3778⟩,⟨⟨Z875,(R Z5386 u90 90),Z875,Z875⟩,⟨Z1928,Z6904,Z1928,Z1928⟩,⟨(R u63 Z2834 63),(R (R Z7727 u44 44) u108 108),(R u63 Z2834 63),(R u63 Z2834 63)⟩,(R (R (R Z4261 u32 32) u90 90) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30616 ok30616)
