import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s35810 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3449251) (lf 8781541983078813581350) (lf 155653)) (node (lf 1333122667527872548) (lf 1026906483658555416) (lf 1333122667527872548) (lf 1333122667527872548)) (node (lf 129207314784459) (lf 126455380754476) (lf 129207314784459) (lf 129207314784459)) (node (lf 57731139051561) (lf 114359276273686) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 7527046280383705464964) (lf 85767678558219) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 35737416572945) (lf 1144040757645852696) (lf 35737416572945) (lf 35737416572945)) (node (lf 1008921229322158224) (lf 139650862661696) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2023651) (lf 13289062470) (lf 2023651) (lf 2023651))) (node (node (lf 10256524826167014998022) (lf 1144016569262653498) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 69823216705567) (lf 1026906483659030556) (lf 69823216705567) (lf 69823216705567)) (node (lf 999919527894007962) (lf 9150593983432754987092) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3244301) (lf 7010528436916257636364) (lf 3244301) (lf 3244301))) (node (node (lf 35736342732817) (lf 1138774) (lf 35736342732817) (lf 35736342732817)) (node (lf 125907840311491) (lf 14630469672) (lf 125907840311491) (lf 125907840311491)) (node (lf 15772442819) (lf 9150639028225121796196) (lf 15772442819) (lf 15772442819)) (node (lf 3260743) (lf 6272613645666841002010) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1204363) (lf 3441023) (lf 1044953872215113770) (lf 1204363)) (node (lf 8633859947400709554314) (lf 1008900880973791256) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535388872717) (lf 9371864826031473524794) (lf 44535388872717) (lf 44535388872717)) (node (lf 109412288176133265261609002) (lf 91270202834976) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1695903) (lf 105562176487464) (lf 1695903) (lf 1695903)) (node (lf 12550824099) (lf 1116978477548240924) (lf 12550824099) (lf 12550824099)) (node (lf 186922681647172) (lf 125357748158536) (lf 186922681647172) (lf 186922681647172)) (node (lf 2040055) (lf 114362497499206) (lf 2040055) (lf 2040055))) (node (node (lf 6862900449933387776138) (lf 12886040640) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 140200551866527) (lf 125354795368476) (lf 140200551866527) (lf 140200551866527)) (node (lf 69825498701911) (lf 1053962166686400598) (lf 69825498701911) (lf 69825498701911)) (node (lf 3490073) (lf 7305766414088694906892) (lf 3490073) (lf 3490073))) (node (node (lf 1008911880453062800) (lf 1026943867054456839) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 47834058006599) (lf 17046683688) (lf 47834058006599) (lf 47834058006599)) (node (lf 128108474179749) (lf 1044912087619141644) (lf 128108474179749) (lf 128108474179749)) (node (lf 3375445) (lf 7674611231267590848538) (lf 3375445) (lf 3375445)))) (node (node (node (lf 11074183301) (lf 112155286503435) (lf 999913478834339920) (lf 11074183301)) (node (lf 11068532859376786243596) (lf 13422362648) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 6376005711) (lf 125356808634426) (lf 6376005711) (lf 6376005711)) (node (lf 7315693645) (lf 114360215797796) (lf 7315693645) (lf 7315693645))) (node (node (lf 1543675923) (lf 954857684640038923) (lf 1543675923) (lf 1543675923)) (node (lf 12819259543) (lf 102265050841116) (lf 12819259543) (lf 12819259543)) (node (lf 65426780905495) (lf 1117004865827684428) (lf 65426780905495) (lf 65426780905495)) (node (lf 136904768684216) (lf 130857453863016) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 10805813403) (lf 1026932874555457612) (lf 10805813403) (lf 10805813403)) (node (lf 106115624206496) (lf 11543085096) (lf 106115624206496) (lf 106115624206496)) (node (lf 1144037465621381278) (lf 16643981398) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3195179) (lf 972862191839690772) (lf 3195179) (lf 3195179))) (node (node (lf 8338730055520019054755) (lf 15301959780) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1646665) (lf 8265060173910305767468) (lf 1646665) (lf 1646665)) (node (lf 108203214782563847118798886) (lf 107761535320076) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244383) (lf 882806692772347936) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1269899) (lf 139647037456408) (lf 8560289158177139441734) (lf 1269899)) (node (lf 7449468971) (lf 123151745466392) (lf 7449468971) (lf 7449468971)) (node (lf 16040845519) (lf 116561118134336) (lf 16040845519) (lf 16040845519)) (node (lf 1144045712696983726) (lf 96768432144426) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1946329107) (lf 954865381221548043) (lf 1946329107) (lf 1946329107)) (node (lf 11585104749883086422042) (lf 9371846795140289593372) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 50033349713947) (lf 9150621000632472748108) (lf 50033349713947) (lf 50033349713947)) (node (lf 140204243271870) (lf 8191048000041778364428) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 6375596055) (lf 14227767307) (lf 6375596055) (lf 6375596055)) (node (lf 8338874188302428700867) (lf 954875276826345512) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101272225) (lf 136354072559706) (lf 15101272225) (lf 15101272225)) (node (lf 3391803) (lf 999900282278887444) (lf 3391803) (lf 3391803))) (node (node (lf 125355869642884) (lf 16644104312) (lf 125355869642884) (lf 125355869642884)) (node (lf 128107132035269) (lf 1116987273641639980) (lf 128107132035269) (lf 128107132035269)) (node (lf 131407143297191) (lf 108861583835156) (lf 131407143297191) (lf 131407143297191)) (node (lf 3424615) (lf 828759099465662500) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 286739) (lf 3187075) (lf 8781587019075087368230) (lf 286739)) (node (lf 90068884478223274941366282) (lf 1144000075715018776) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8043708269824413548682) (lf 136350985551916) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 136904835915977) (lf 87971265249306) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1187979) (lf 1026906483658555399) (lf 1187979) (lf 1187979)) (node (lf 864788446912544912) (lf 17046683672) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6107603027) (lf 116561655005256) (lf 6107603027) (lf 6107603027)) (node (lf 1859763) (lf 14899675230) (lf 1859763) (lf 1859763))) (node (node (lf 18143619768341) (lf 105562176667712) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115691405487) (lf 8265123215508996046876) (lf 106115691405487) (lf 106115691405487)) (node (lf 1794205) (lf 9371972926716181774420) (lf 1794205) (lf 1794205)) (node (lf 3211535) (lf 972870987395973132) (lf 3211535) (lf 3211535))) (node (node (lf 87046200935750735069642768) (lf 139647037456470) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 117111478853765) (lf 15033172008) (lf 117111478853765) (lf 117111478853765)) (node (lf 59930430971973) (lf 128658296356966) (lf 59930430971973) (lf 59930430971973)) (node (lf 3162443) (lf 7674566195271317061658) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1597587) (lf 9060401163) (lf 882809992917844030) (lf 1597587)) (node (lf 1417261) (lf 1144008871808172056) (lf 1417261) (lf 1417261)) (node (lf 114912724082885) (lf 8634031091878768312378) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407411962059) (lf 108862389141536) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 3288473613) (lf 116553870016523) (lf 3288473613) (lf 3288473613)) (node (lf 169328146415636) (lf 7527046286976412385308) (lf 169328146415636) (lf 169328146415636)) (node (lf 14564368595) (lf 9371999941716876279880) (lf 14564368595) (lf 14564368595)) (node (lf 2039929) (lf 130855172161606) (lf 2039929) (lf 2039929))) (node (node (lf 8043618172539877081226) (lf 954873081225707592) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1581121) (lf 9150638988642703196188) (lf 1581121) (lf 1581121)) (node (lf 52232909938719) (lf 1026943867054456918) (lf 52232909938719) (lf 52232909938719)) (node (lf 3375389) (lf 8191246158425383026700) (lf 3375389) (lf 3375389))) (node (node (lf 2886000675) (lf 1053965465221333003) (lf 2886000675) (lf 2886000675)) (node (lf 98530627489893313900199942) (lf 8043618180232095678508) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 125909249589412) (lf 792723702625468452) (lf 125909249589412) (lf 125909249589412)) (node (lf 3539285) (lf 936849887898239002) (lf 3539285) (lf 3539285)))) (node (node (node (lf 188423) (lf 9060401176) (lf 972885284402790462) (lf 188423)) (node (lf 97318390243469) (lf 1026932871938015256) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731147) (lf 9150639005135377612858) (lf 7449731147) (lf 7449731147)) (node (lf 69826438324327) (lf 93469628776486) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 5570224147) (lf 1053936880133685292) (lf 5570224147) (lf 5570224147)) (node (lf 1107989974287270054) (lf 864776896133988380) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 123709622493385) (lf 9150566957436944203852) (lf 123709622493385) (lf 123709622493385)) (node (lf 1007675) (lf 7305577262904345001996) (lf 1007675) (lf 1007675))) (node (node (lf 10805813397) (lf 13690830859) (lf 10805813397) (lf 10805813397)) (node (lf 5033730115) (lf 102260353220648) (lf 5033730115) (lf 5033730115)) (node (lf 193520556818512) (lf 8634085152666482901082) (lf 193520556818512) (lf 193520556818512)) (node (lf 3440941) (lf 6272613642368306118676) (lf 3440941) (lf 3440941))) (node (node (lf 55528357437477) (lf 1144039658738401380) (lf 55528357437477) (lf 55528357437477)) (node (lf 57729796874309) (lf 9150503889449974857772) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108608643239) (lf 14496661516) (lf 128108608643239) (lf 128108608643239)) (node (lf 3440993) (lf 8191237162221244547104) (lf 3440993) (lf 3440993)))) (node (node (node (lf 42334217805837) (lf 774704907143184412) (lf 999917878088810570) (lf 42334217805837)) (node (lf 11879702699) (lf 1053962166686400536) (lf 11879702699) (lf 11879702699)) (node (lf 53331750363153) (lf 119859653066816) (lf 53331750363153) (lf 53331750363153)) (node (lf 9372022478413690945710) (lf 111062083518506) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 5704458261) (lf 981886979388424203) (lf 5704458261) (lf 5704458261)) (node (lf 102816351084699) (lf 112160655638556) (lf 102816351084699) (lf 102816351084699)) (node (lf 12765696388194831515674) (lf 136353133035596) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3187075) (lf 828750301761896460) (lf 3187075) (lf 3187075))) (node (node (lf 14966595743) (lf 1144030862645379156) (lf 14966595743) (lf 14966595743)) (node (lf 55530505150531) (lf 13690830888) (lf 55530505150531) (lf 55530505150531)) (node (lf 1859683) (lf 125359358771296) (lf 1859683) (lf 1859683)) (node (lf 3211583) (lf 8781559987581718446100) (lf 3211583) (lf 3211583))) (node (node (lf 88859811084653856798556166) (lf 17046683659) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 972891882211819716) (lf 8634058105779951190060) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 8781695141208057757862) (lf 122055723565076) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3441003) (lf 999900283352629284) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 1106053) (lf 3416479) (lf 828759099868315690) (lf 1106053)) (node (lf 102816082665643) (lf 119852807553048) (lf 102816082665643) (lf 102816082665643)) (node (lf 8634058124478159274122) (lf 8412580091001303466042) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136355080093896) (lf 12349292570) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1695889) (lf 10470088732) (lf 1695889) (lf 1695889)) (node (lf 105564995944592) (lf 918820090991149084) (lf 105564995944592) (lf 105564995944592)) (node (lf 14698586323) (lf 1008916274136924232) (lf 14698586323) (lf 14698586323)) (node (lf 8523817079) (lf 122058542137406) (lf 8523817079) (lf 8523817079))) (node (node (lf 50031738740763) (lf 981890277923356683) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953575583) (lf 119857237147676) (lf 12953575583) (lf 12953575583)) (node (lf 1745101) (lf 9371981933915436531796) (lf 1745101) (lf 1745101)) (node (lf 3326223) (lf 828759097855049740) (lf 3326223) (lf 3326223))) (node (node (lf 106113677893777) (lf 1053962166686400523) (lf 106113677893777) (lf 106113677893777)) (node (lf 125908377182341) (lf 1117018059967332392) (lf 125908377182341) (lf 125908377182341)) (node (lf 13134568226422340206660) (lf 9372063008604333998182) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3293515) (lf 7305658335394219212826) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1409392645) (lf 9060024344) (lf 936856486981271620) (lf 1409392645)) (node (lf 59926403964965) (lf 954868679756480536) (lf 59926403964965) (lf 59926403964965)) (node (lf 14027432133) (lf 12482953274) (lf 14027432133) (lf 14027432133)) (node (lf 130857656139978) (lf 122056528871456) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 5436219409) (lf 125353654517800) (lf 5436219409) (lf 5436219409)) (node (lf 12416606359) (lf 8412490002516081475612) (lf 12416606359) (lf 12416606359)) (node (lf 117112149942421) (lf 8486457149184428113996) (lf 117112149942421) (lf 117112149942421)) (node (lf 25233924200) (lf 14497218640) (lf 25233924200) (lf 25233924200))) (node (node (lf 15944730714125) (lf 13422878792) (lf 15944730714125) (lf 15944730714125)) (node (lf 1441187619047604256) (lf 9372062967922403770396) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 140202833862863) (lf 1053967664244621398) (lf 140202833862863) (lf 140202833862863)) (node (lf 3522845) (lf 1044953870201847820) (lf 3522845) (lf 3522845))) (node (node (lf 11476967587) (lf 1117015861950873696) (lf 11476967587) (lf 11476967587)) (node (lf 127007083520195) (lf 8265006130714777223212) (lf 127007083520195) (lf 127007083520195)) (node (lf 61029942616103) (lf 82472767504396) (lf 61029942616103) (lf 61029942616103)) (node (lf 3490135) (lf 7453376403172240179226) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1368199) (lf 123151744958475) (lf 1044953873959944260) (lf 1368199)) (node (lf 95119165653132) (lf 116554004594712) (lf 95119165653132) (lf 95119165653132)) (node (lf 14027448519) (lf 9372062984415078187066) (lf 14027448519) (lf 14027448519)) (node (lf 140203773485287) (lf 107763280150566) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 14161191059) (lf 864793387331960843) (lf 14161191059) (lf 14161191059)) (node (lf 1107989973884518550) (lf 105563585773596) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1117015867454554312) (lf 9150593979034708475980) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 69826438225983) (lf 7453160222693544607756) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1302559) (lf 116554004594699) (lf 1302559) (lf 1302559)) (node (lf 13624713411) (lf 12482723880) (lf 13624713411) (lf 13624713411)) (node (lf 193520556703776) (lf 8634103167064992415834) (lf 193520556703776) (lf 193520556703776)) (node (lf 3211569) (lf 7453205263087864905748) (lf 3211569) (lf 3211569))) (node (node (lf 6778298373) (lf 15436177510) (lf 6778298373) (lf 6778298373)) (node (lf 1477237857751474244) (lf 8412670155297269645356) (lf 1477237857751474244) (lf 1477237857751474244)) (node (lf 135805324288199) (lf 87970862596116) (lf 135805324288199) (lf 135805324288199)) (node (lf 3342691) (lf 8191291205416773091360) (lf 3342691) (lf 3342691)))) (node (node (node (lf 95117487743109) (lf 864776899422322716) (lf 1044953874765250640) (lf 95117487743109)) (node (lf 11745452199) (lf 1035951066443415576) (lf 11745452199) (lf 11745452199)) (node (lf 114912858317001) (lf 123158187999296) (lf 114912858317001) (lf 114912858317001)) (node (lf 974899) (lf 104465416306736) (lf 974899) (lf 974899))) (node (node (lf 117108525670533) (lf 1026922978950807610) (lf 117108525670533) (lf 117108525670533)) (node (lf 102816283967642) (lf 8043735265026314502172) (lf 102816283967642) (lf 102816283967642)) (node (lf 14967070875) (lf 1035944469373567060) (lf 14967070875) (lf 14967070875)) (node (lf 3326211) (lf 828752500785184780) (lf 3326211) (lf 3326211))) (node (node (lf 12819095703) (lf 119852807929867) (lf 12819095703) (lf 12819095703)) (node (lf 42336097181701) (lf 1117009263874179112) (lf 42336097181701) (lf 42336097181701)) (node (lf 106993846205060452603936802) (lf 128657893703776) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3408193) (lf 1071975468502990868) (lf 3408193) (lf 3408193))) (node (node (lf 1035923583015338118) (lf 85764591550488) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1044953874766045380) (lf 8412724198492798189612) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 1908841) (lf 87970996813846) (lf 1908841) (lf 1908841)) (node (lf 3482023) (lf 8560289139485441769508) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1597573) (lf 3539325) (lf 1044936280029069354) (lf 1597573)) (node (lf 129205167038635) (lf 139646432772120) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535388921869) (lf 8043699252721969889338) (lf 44535388921869) (lf 44535388921869)) (node (lf 59930564976683) (lf 14496776218) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1302663) (lf 1144000076319801372) (lf 1302663) (lf 1302663)) (node (lf 417811) (lf 1008892084880736284) (lf 417811) (lf 417811)) (node (lf 14698569875) (lf 119860189937736) (lf 14698569875) (lf 14698569875)) (node (lf 8523800663) (lf 114362363281476) (lf 8523800663) (lf 8523800663))) (node (node (lf 102814874558611) (lf 1035933476472012864) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819325103) (lf 8634085118581622439964) (lf 12819325103) (lf 12819325103)) (node (lf 1826911) (lf 136353669906516) (lf 1826911) (lf 1826911)) (node (lf 3227927) (lf 882806691430170636) (lf 3227927) (lf 3227927))) (node (node (lf 1008894837821505680) (lf 14630871130) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 8412670170696942895236) (lf 15704342568) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13134568226422339960868) (lf 139654620758136) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3178833) (lf 7010528444612839030810) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4630683653) (lf 105562176487448) (lf 936859785516154954) (lf 4630683653)) (node (lf 59926403915789) (lf 1144019866924613656) (lf 59926403915789) (lf 59926403915789)) (node (lf 936861435992506508) (lf 119859250413626) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1071985919098699946) (lf 96768029491236) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 11879587985) (lf 136348770959400) (lf 11879587985) (lf 11879587985)) (node (lf 12416508055) (lf 837755298369716252) (lf 12416508055) (lf 12416508055)) (node (lf 14295802005) (lf 9371900864724097204300) (lf 14295802005) (lf 14295802005)) (node (lf 136904835801273) (lf 15571026024) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1279038238836817932) (lf 112155958018059) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115691323553) (lf 94563771711528) (lf 106115691323553) (lf 106115691323553)) (node (lf 1144037465621479630) (lf 1144040757645852758) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3309863) (lf 6051225691885624573972) (lf 3309863) (lf 3309863))) (node (node (lf 12013854883) (lf 1144037459110920203) (lf 12013854883) (lf 12013854883)) (node (lf 8486430125394151096454) (lf 109962706092076) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 56631493189671) (lf 91268860657676) (lf 56631493189671) (lf 56631493189671)) (node (lf 3473755) (lf 828752502127362080) (lf 3473755) (lf 3473755)))) (node (node (node (lf 221195) (lf 1105944) (lf 8191291226307494019142) (lf 221195)) (node (lf 4228259887) (lf 1053958868151468056) (lf 4228259887) (lf 4228259887)) (node (lf 14966972619) (lf 8633995066380284166208) (lf 14966972619) (lf 14966972619)) (node (lf 140203773485231) (lf 14496874534) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 12013756563) (lf 900822189384204346) (lf 12013756563) (lf 12013756563)) (node (lf 34638576050203) (lf 8043681221830785957916) (lf 34638576050203) (lf 34638576050203)) (node (lf 136354476007624) (lf 9150611993433217990732) (lf 136354476007624) (lf 136354476007624)) (node (lf 14093884496544365527102) (lf 7010456379322219577356) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 2080595991) (lf 1026937269984591883) (lf 2080595991) (lf 2080595991)) (node (lf 14161600707) (lf 1026926274868150312) (lf 14161600707) (lf 14161600707)) (node (lf 123710025179345) (lf 9371981937213971415130) (lf 123710025179345) (lf 123710025179345)) (node (lf 3473717) (lf 8560027921910960783380) (lf 3473717) (lf 3473717))) (node (node (lf 125355869642914) (lf 15704342535) (lf 125355869642914) (lf 125355869642914)) (node (lf 119311039013063) (lf 9371900847131911159852) (lf 119311039013063) (lf 119311039013063)) (node (lf 131407143526567) (lf 96766955749396) (lf 131407143526567) (lf 131407143526567)) (node (lf 3457381) (lf 828755800930730020) (lf 3457381) (lf 3457381)))) (node (node (node (lf 112711552835717) (lf 954848891969896476) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040452263) (lf 1053967664244621336) (lf 16040452263) (lf 16040452263)) (node (lf 1008921229322191048) (lf 128655746220096) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 811091) (lf 14496956464) (lf 811091) (lf 811091))) (node (node (lf 116558232961156) (lf 12483387450) (lf 116558232961156) (lf 116558232961156)) (node (lf 35738356244511) (lf 116558702215196) (lf 35738356244511) (lf 35738356244511)) (node (lf 122610245066955) (lf 1144030862041071700) (lf 122610245066955) (lf 122610245066955)) (node (lf 3514795) (lf 7305658327697637818380) (lf 3514795) (lf 3514795))) (node (node (lf 1318945) (lf 125351037157383) (lf 1318945) (lf 1318945)) (node (lf 97926681079912863791333380) (lf 126450683002920) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369789603) (lf 139653010145376) (lf 15369789603) (lf 15369789603)) (node (lf 3547567) (lf 8191102048734865047574) (lf 3547567) (lf 3547567))) (node (node (lf 57727649128485) (lf 918820090991050776) (lf 57727649128485) (lf 57727649128485)) (node (lf 99740291179273090748661770) (lf 8634103141776224976940) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 66527500754985) (lf 12349259798) (lf 66527500754985) (lf 66527500754985)) (node (lf 3252619) (lf 7305703377987562766374) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 286725) (lf 3473785) (lf 8781559997477323096102) (lf 286725)) (node (lf 1400875) (lf 1035913683047514136) (lf 1400875) (lf 1400875)) (node (lf 129206509461699) (lf 128654404042796) (lf 129206509461699) (lf 129206509461699)) (node (lf 66527500509225) (lf 14496743446) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7527046286980976582794) (lf 85771235803164) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11215841098488869093392) (lf 15704342552) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1008921229187940496) (lf 8412634141893413404744) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2023635) (lf 13557497930) (lf 2023635) (lf 2023635))) (node (node (lf 10256777031044682629126) (lf 900825487650652224) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11732417495893935505438) (lf 1035913683047989276) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1843419) (lf 8634103163766457532500) (lf 1843419) (lf 1843419)) (node (lf 3260685) (lf 7305676342096147333132) (lf 3260685) (lf 3260685))) (node (node (lf 53330676293661) (lf 136348502523990) (lf 53330676293661) (lf 53330676293661)) (node (lf 125908377182403) (lf 1144034160575987752) (lf 125908377182403) (lf 125908377182403)) (node (lf 15772442787) (lf 9371999957110039068772) (lf 15772442787) (lf 15772442787)) (node (lf 3408201) (lf 828750302701420570) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1335435) (lf 3506559) (lf 8560226095687728234544) (lf 1335435)) (node (lf 8633913991695816810634) (lf 1026915279751708696) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 12249124497688531386436) (lf 954865381355978810) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 109412288176133265261412394) (lf 96767761055776) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1695919) (lf 105557411561483) (lf 1695919) (lf 1695919)) (node (lf 12550824083) (lf 1144000075715117084) (lf 12550824083) (lf 12550824083)) (node (lf 186922681647124) (lf 9150611991234194735176) (lf 186922681647124) (lf 186922681647124)) (node (lf 17114783975) (lf 14497136710) (lf 17114783975) (lf 17114783975))) (node (node (lf 8043492070650799079562) (lf 1116998269764829248) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 17114325167) (lf 9371972895929856196636) (lf 17114325167) (lf 17114325167)) (node (lf 53332690001951) (lf 14630469718) (lf 53332690001951) (lf 53332690001951)) (node (lf 3522841) (lf 7453340366678639755276) (lf 3522841) (lf 3522841))) (node (node (lf 2617548835) (lf 1026943869403299936) (lf 2617548835) (lf 2617548835)) (node (lf 56630687899719) (lf 1144050653250650152) (lf 56630687899719) (lf 56630687899719)) (node (lf 127558718603460) (lf 693635714730115092) (lf 127558718603460) (lf 127558718603460)) (node (lf 3391829) (lf 972870988335497242) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13221666949) (lf 116557292929048) (lf 122060287705182) (lf 13221666949)) (node (lf 97318390292645) (lf 1117002666804314136) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449747535) (lf 9371972912422530613306) (lf 7449747535) (lf 7449747535)) (node (lf 7315693613) (lf 14496858148) (lf 7315693613) (lf 7315693613))) (node (node (lf 1812111379) (lf 981879282806915083) (lf 1812111379) (lf 1812111379)) (node (lf 12819161239) (lf 9371783744745506291740) (lf 12819161239) (lf 12819161239)) (node (lf 12618104422856248672326) (lf 1144026463994560588) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1040507) (lf 6051198665889813790732) (lf 1040507) (lf 1040507))) (node (node (lf 86322065875085) (lf 1053954472319729740) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115221553312) (lf 1116987273641295912) (lf 106115221553312) (lf 106115221553312)) (node (lf 1144036915530023070) (lf 17046683734) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3244331) (lf 8559982885914686996500) (lf 3244331) (lf 3244331))) (node (node (lf 1351717) (lf 1117018060974129252) (lf 1351717) (lf 1351717)) (node (lf 44535120453701) (lf 8412634126500250615852) (lf 44535120453701) (lf 44535120453701)) (node (lf 108203214755541699262988326) (lf 108861046964236) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3318163) (lf 891813892027105312) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1400971) (lf 139646432641035) (lf 8781650087062056714310) (lf 1400971)) (node (lf 4228243495) (lf 704536) (lf 4228243495) (lf 4228243495)) (node (lf 1712209) (lf 1053947873035206720) (lf 1712209) (lf 1712209)) (node (lf 1076488969238724782) (lf 12349423658) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 5704425491) (lf 954865384912748602) (lf 5704425491) (lf 5704425491)) (node (lf 105015911276715) (lf 7822338307344378200092) (lf 105015911276715) (lf 105015911276715)) (node (lf 12765696389844703002698) (lf 128656551526476) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 140204243140798) (lf 8781343810401557757964) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 10805829787) (lf 14228217940) (lf 10805829787) (lf 10805829787)) (node (lf 1613893) (lf 112155958018088) (lf 1613893) (lf 1613893)) (node (lf 15101206689) (lf 139652607492186) (lf 15101206689) (lf 15101206689)) (node (lf 3440955) (lf 1071957876316946452) (lf 3440955) (lf 3440955))) (node (node (lf 1368103) (lf 16643981323) (lf 1368103) (lf 1368103)) (node (lf 128107668906181) (lf 1144008871808516140) (lf 128107668906181) (lf 128107668906181)) (node (lf 135805189808295) (lf 111060607123476) (lf 135805189808295) (lf 135805189808295)) (node (lf 3457383) (lf 7674638258362913259556) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 548883) (lf 3219847) (lf 1044953871946678310) (lf 548883)) (node (lf 90068884532267570048622602) (lf 94560953106456) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8634004080183119200394) (lf 139649520484396) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 136904835899593) (lf 90170288537626) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1187975) (lf 1026906483658555403) (lf 1187975) (lf 1187975)) (node (lf 105564995961004) (lf 1144050653250650136) (lf 105564995961004) (lf 105564995961004)) (node (lf 5704933395) (lf 9150539933640156676168) (lf 5704933395) (lf 5704933395)) (node (lf 1728691) (lf 15570763880) (lf 1728691) (lf 1728691))) (node (node (lf 153933775577108) (lf 105558888153099) (lf 153933775577108) (lf 153933775577108)) (node (lf 106115691405471) (lf 8412697168098940895260) (lf 106115691405471) (lf 106115691405471)) (node (lf 1843413) (lf 8634112170965712289876) (lf 1843413) (lf 1843413)) (node (lf 3244303) (lf 8191120057635816423436) (lf 3244303) (lf 3244303))) (node (node (lf 87046201075363972919820304) (lf 139646433148939) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 125907571875973) (lf 1117015860944044072) (lf 125907571875973) (lf 125907571875973)) (node (lf 59930430971941) (lf 9371999958209550696550) (lf 59930430971941) (lf 59930430971941)) (node (lf 3195211) (lf 972865490777276442) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1597603) (lf 85770966892568) (lf 118760007991358) (lf 1597603)) (node (lf 26941055131685) (lf 1053944574500093976) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724082829) (lf 116560715481146) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407411962027) (lf 111061412429856) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 5435957261) (lf 9060401192) (lf 5435957261) (lf 5435957261)) (node (lf 20669825044) (lf 7822194192156302082076) (lf 20669825044) (lf 20669825044)) (node (lf 119311307530437) (lf 136352864600136) (lf 119311307530437) (lf 119311307530437)) (node (lf 206716307161192) (lf 114362765934666) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1286173) (lf 109960223178824) (lf 1286173) (lf 1286173)) (node (lf 35738356162593) (lf 9371999917527620468764) (lf 35738356162593) (lf 35738356162593)) (node (lf 105785658223678075989245982) (lf 15033172054) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3391773) (lf 7674755338759085572108) (lf 3391773) (lf 3391773))) (node (node (lf 3422871587) (lf 15033491552) (lf 3422871587) (lf 3422871587)) (node (lf 98531217785703672605851654) (lf 8633913990591875072044) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 127558718357668) (lf 14497022075) (lf 127558718357668) (lf 127558718357668)) (node (lf 3359063) (lf 118759605092378) (lf 3359063) (lf 3359063)))) (node (node (node (lf 319495) (lf 5771558923) (lf 1044953873557291070) (lf 319495)) (node (lf 96768634470564) (lf 1035940071326973976) (lf 96768634470564) (lf 96768634470564)) (node (lf 6375989319) (lf 9371999934020294885434) (lf 6375989319) (lf 6375989319)) (node (lf 61030076833871) (lf 96768163708966) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 10134659219) (lf 11543085067) (lf 10134659219) (lf 10134659219)) (node (lf 1107989974287270038) (lf 8412580074508629049372) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 136904298930389) (lf 9371927886321861476428) (lf 136904298930389) (lf 136904298930389)) (node (lf 1007725) (lf 972858892767887372) (lf 1007725) (lf 1007725))) (node (node (lf 10805813389) (lf 13691347020) (lf 10805813389) (lf 10805813389)) (node (lf 5033746499) (lf 981886979388424232) (lf 5033746499) (lf 5033746499)) (node (lf 1585320401457250336) (lf 123159932829786) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3457325) (lf 6493974571253223391252) (lf 3457325) (lf 3457325))) (node (node (lf 2751766533) (lf 1144039658134208523) (lf 2751766533) (lf 2751766533)) (node (lf 12101532530700077023300) (lf 9371864818334892130348) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 135805726957799) (lf 127552744914956) (lf 135805726957799) (lf 135805726957799)) (node (lf 3490145) (lf 7453376406470775062560) (lf 3490145) (lf 3490145)))) (node (node (node (lf 80999653353768227677749252) (lf 837755301658050588) (lf 8781650089261079969866) (lf 80999653353768227677749252)) (node (lf 11879702695) (lf 14630469656) (lf 11879702695) (lf 11879702695)) (node (lf 101553310987325458780586000) (lf 9371927879724791709760) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1007735) (lf 14496907306) (lf 1007735) (lf 1007735))) (node (node (lf 1946329093) (lf 981886982677020730) (lf 1946329093) (lf 1946329093)) (node (lf 104466155454634) (lf 9150503880653881835548) (lf 104466155454634) (lf 104466155454634)) (node (lf 104576584825607806998102042) (lf 139651667968076) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3195139) (lf 7305631306099873546252) (lf 3195139) (lf 3195139))) (node (node (lf 10671579287) (lf 1144030862041055243) (lf 10671579287) (lf 10671579287)) (node (lf 55531042021443) (lf 1117004865827602472) (lf 55531042021443) (lf 55531042021443)) (node (lf 6913040483) (lf 9371972933313251541088) (lf 6913040483) (lf 6913040483)) (node (lf 3309887) (lf 972891878654083092) (lf 3309887) (lf 3309887))) (node (node (lf 10847144907794593103878) (lf 17046790270) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1044949476249747652) (lf 119858310889516) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 9076843046387410583718) (lf 127553281785876) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3457387) (lf 8560172045895129923620) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1138821) (lf 3441021) (lf 972874287944171562) (lf 1138821)) (node (lf 129204361732267) (lf 123151745089560) (lf 129204361732267) (lf 129204361732267)) (node (lf 1679437) (lf 105565599039546) (lf 1679437) (lf 1679437)) (node (lf 136355080077512) (lf 107762474844186) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 1302667) (lf 10469212171) (lf 1302667) (lf 1302667)) (node (lf 1466419) (lf 954848888546983964) (lf 1466419) (lf 1466419)) (node (lf 14295916739) (lf 13422477384) (lf 14295916739) (lf 14295916739)) (node (lf 8121147495) (lf 127556100358206) (lf 8121147495) (lf 8121147495))) (node (node (lf 85231410240267290920763402) (lf 1008911876090232843) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 17114341567) (lf 9371927859933582409756) (lf 17114341567) (lf 17114341567)) (node (lf 1745053) (lf 128657088397396) (lf 1745053) (lf 1745053)) (node (lf 3178773) (lf 7453277316283856453644) (lf 3178773) (lf 3178773))) (node (node (lf 123708011454621) (lf 14630469639) (lf 123708011454621) (lf 123708011454621)) (node (lf 8412670172896167502018) (lf 1144039658134208552) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13134568226422340206628) (lf 136355146301546) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3342667) (lf 7453232287984164061210) (lf 3342667) (lf 3342667)))) (node (node (node (lf 2483134469) (lf 102263641554968) (lf 936857586492899398) (lf 2483134469)) (node (lf 26941055082509) (lf 1026926274868150296) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724033677) (lf 1144016568389910586) (lf 114912724033677) (lf 114912724033677)) (node (lf 130857656139946) (lf 127554087092256) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 10805715085) (lf 126453166161960) (lf 10805715085) (lf 10805715085)) (node (lf 12819308711) (lf 8633850931400998748188) (lf 12819308711) (lf 12819308711)) (node (lf 14564368581) (lf 8634031101774372962380) (lf 14564368581) (lf 14564368581)) (node (lf 136905775456473) (lf 122059750096976) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 18143888187405) (lf 13422911560) (lf 18143888187405) (lf 18143888187405)) (node (lf 175926222913568) (lf 864785690750451752) (lf 175926222913568) (lf 175926222913568)) (node (lf 140202833862815) (lf 15301640278) (lf 140202833862815) (lf 140202833862815)) (node (lf 3244321) (lf 8781650055176219508748) (lf 3244321) (lf 3244321))) (node (node (lf 12013838499) (lf 1117015862219309152) (lf 12013838499) (lf 12013838499)) (node (lf 127007486189767) (lf 8412580083304722071596) (lf 127007486189767) (lf 127007486189767)) (node (lf 57731273252903) (lf 84671790792716) (lf 57731273252903) (lf 57731273252903)) (node (lf 3359067) (lf 972888580521803802) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1630343) (lf 123154631229464) (lf 8781650085962545086532) (lf 1630343)) (node (lf 96768634421388) (lf 981901273039798296) (lf 96768634421388) (lf 96768634421388)) (node (lf 14966989007) (lf 109964048269376) (lf 14966989007) (lf 14966989007)) (node (lf 131407411994831) (lf 108862791794726) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10403111059) (lf 864793392365174842) (lf 10403111059) (lf 10403111059)) (node (lf 16711688377) (lf 9371810766343270563868) (lf 16711688377) (lf 16711688377)) (node (lf 123159866671304) (lf 9371954907919625748556) (lf 123159866671304) (lf 123159866671304)) (node (lf 14093884496544902529118) (lf 6051225687487578062860) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 2214846487) (lf 981901273039798283) (lf 2214846487) (lf 2214846487)) (node (lf 14161584323) (lf 1144016568389681192) (lf 14161584323) (lf 14161584323)) (node (lf 15101321433) (lf 125358956118106) (lf 15101321433) (lf 15101321433)) (node (lf 3375413) (lf 972865490374623252) (lf 3375413) (lf 3375413))) (node (node (lf 125905692565667) (lf 1117019160754192486) (lf 125905692565667) (lf 125905692565667)) (node (lf 114912455614661) (lf 8486457131592242069548) (lf 114912455614661) (lf 114912455614661)) (node (lf 135805324288167) (lf 90169885884436) (lf 135805324288167) (lf 135805324288167)) (node (lf 3375461) (lf 999917875270238240) (lf 3375461) (lf 3375461)))) (node (node (node (lf 95118293082253) (lf 864776894657298443) (lf 8781650092559614853200) (lf 95118293082253)) (node (lf 12819226795) (lf 1053965465221333016) (lf 12819226795) (lf 12819226795)) (node (lf 123709085573321) (lf 9371954901322555981888) (lf 123709085573321) (lf 123709085573321)) (node (lf 1007715) (lf 108863462883376) (lf 1007715) (lf 1007715))) (node (node (lf 85771907383428) (lf 1035930178205564986) (lf 85771907383428) (lf 85771907383428)) (node (lf 855786745484361882) (lf 8412670146501176623132) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14698569931) (lf 1053958868151484500) (lf 14698569931) (lf 14698569931)) (node (lf 3350935) (lf 7674584201973245181964) (lf 3350935) (lf 3350935))) (node (node (lf 14966579351) (lf 123154362794070) (lf 14966579351) (lf 14966579351)) (node (lf 55531042054213) (lf 1144030862041055272) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504023779) (lf 9150639026026098540640) (lf 15504023779) (lf 15504023779)) (node (lf 3440961) (lf 8560289130689348747284) (lf 3440961) (lf 3440961))) (node (node (lf 26940786663461) (lf 774704900767711256) (lf 26940786663461) (lf 26940786663461)) (node (lf 1663051) (lf 8634085127377715462188) (lf 1663051) (lf 1663051)) (node (lf 66527500755045) (lf 91269531746326) (lf 66527500755045) (lf 66527500755045)) (node (lf 3359091) (lf 8781695104366632828964) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1204359) (lf 3359103) (lf 8781541985277836836906) (lf 1204359)) (node (lf 129205167055019) (lf 864785690750451736) (lf 129205167055019) (lf 129205167055019)) (node (lf 59928551710789) (lf 8633995063081749282874) (lf 59928551710789) (lf 59928551710789)) (node (lf 61030076801067) (lf 127553684439066) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1433735) (lf 1144000075715018763) (lf 1433735) (lf 1433735)) (node (lf 1532083) (lf 1026906483658653724) (lf 1532083) (lf 1532083)) (node (lf 981901281160872082) (lf 9371927884122838220872) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 7986798679) (lf 14497120324) (lf 7986798679) (lf 7986798679))) (node (node (lf 120409073885339) (lf 1035933476740448320) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819325087) (lf 123155772080156) (lf 12819325087) (lf 12819325087)) (node (lf 53332690034775) (lf 139652204838996) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277079) (lf 909828289194442764) (lf 3277079) (lf 3277079))) (node (node (lf 1008911880453079196) (lf 1117012563684425818) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 8412670172895966150788) (lf 1117021358502264872) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 128108474425541) (lf 9933119508) (lf 128108474425541) (lf 128108474425541)) (node (lf 3211601) (lf 7231889373497756303386) (lf 3211601) (lf 3211601)))) (node (node (node (lf 10000375941) (lf 105557411430411) (lf 118760813297738) (lf 10000375941)) (node (lf 11068262641749675245580) (lf 918844280247222296) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1695823) (lf 123157785346106) (lf 1695823) (lf 1695823)) (node (lf 7315742821) (lf 12349374500) (lf 7315742821) (lf 7315742821))) (node (node (lf 14027071633) (lf 139647037456424) (lf 14027071633) (lf 14027071633)) (node (lf 16577405095) (lf 8043618171436002656284) (lf 16577405095) (lf 16577405095)) (node (lf 972894631594852500) (lf 1026932871938097228) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 136905708339416) (lf 15973679214) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 1279039888305586188) (lf 981896874993221643) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 106115288670369) (lf 981879282806915112) (lf 106115288670369) (lf 106115288670369)) (node (lf 1008928926708908190) (lf 15704342614) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3424553) (lf 6272586620770541846548) (lf 3424553) (lf 3424553))) (node (node (lf 15235080355) (lf 1035953267949748324) (lf 15235080355) (lf 15235080355)) (node (lf 1035937878814244998) (lf 7822338316140471222316) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 61029808136231) (lf 93467883945996) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490139) (lf 7453223284083444187168) (lf 3490139) (lf 3490139)))) (node (node (node (lf 352267) (lf 196619) (lf 8560226107782356140102) (lf 352267)) (node (lf 7449485359) (lf 14227767320) (lf 7449485359) (lf 7449485359)) (node (lf 16040714443) (lf 112163071557696) (lf 16040714443) (lf 16040714443)) (node (lf 140203773452495) (lf 122056931524646) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14161240211) (lf 918836583665713163) (lf 14161240211) (lf 14161240211)) (node (lf 11585104751532957909034) (lf 8265042150715703230492) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1117015867454554312) (lf 9371972922318135263308) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 140204310257855) (lf 7305604284502109274124) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 4228112411) (lf 1035944471588290644) (lf 4228112411) (lf 4228112411)) (node (lf 15235342531) (lf 1053947873035026472) (lf 15235342531) (lf 15235342531)) (node (lf 123710025179297) (lf 128657491050586) (lf 123710025179297) (lf 123710025179297)) (node (lf 3506485) (lf 972874286467776532) (lf 3506485) (lf 3506485))) (node (node (lf 1026915284114751620) (lf 15704342539) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128107132035271) (lf 1008900880974135340) (lf 128107132035271) (lf 128107132035271)) (node (lf 127008828350631) (lf 12349243412) (lf 127008828350631) (lf 127008828350631)) (node (lf 3506533) (lf 7674611236765148987428) (lf 3506533) (lf 3506533)))) (node (node (node (lf 112711552966797) (lf 954848888546885643) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040583343) (lf 15301640216) (lf 16040583343) (lf 16040583343)) (node (lf 8265082710607389065360) (lf 9150639008433912496192) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 811059) (lf 127555160834096) (lf 811059) (lf 811059))) (node (node (lf 954848892909928580) (lf 1116994971229945914) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 69823350956091) (lf 9371900838335818137628) (lf 69823350956091) (lf 69823350956091)) (node (lf 122610245066907) (lf 8634058127770183745620) (lf 122610245066907) (lf 122610245066907)) (node (lf 3383707) (lf 7453232280287582666764) (lf 3383707) (lf 3383707))) (node (node (lf 35736342749209) (lf 128649974693899) (lf 35736342749209) (lf 35736342749209)) (node (lf 97926681115941660810297348) (lf 128649974693928) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15772475619) (lf 9372063005305799114848) (lf 15772475619) (lf 15772475619)) (node (lf 3227973) (lf 972874286601994262) (lf 3227973) (lf 3227973))) (node (node (lf 1333091880732508196) (lf 954848888546885656) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 99740291233317385855918090) (lf 125355869110316) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 57731273269289) (lf 107762206408726) (lf 57731273269289) (lf 57731273269289)) (node (lf 3375481) (lf 7453376409769309945894) (lf 3375481) (lf 3375481)))))) (node (node (node (node (node (lf 548869) (lf 3506553) (lf 8191291208715307974694) (lf 548869)) (node (lf 58827831877675) (lf 1053928081825431576) (lf 58827831877675) (lf 58827831877675)) (node (lf 129207314800843) (lf 9150638997438796218412) (lf 129207314800843) (lf 129207314800843)) (node (lf 136904835916005) (lf 122055857782806) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 7527046286980775231620) (lf 981870486713761803) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 106114751783085) (lf 1144042956669141016) (lf 106114751783085) (lf 106114751783085)) (node (lf 1728595) (lf 112163608428616) (lf 1728595) (lf 1728595)) (node (lf 2023603) (lf 13960151120) (lf 2023603) (lf 2023603))) (node (node (lf 10671546515) (lf 954868683179196480) (lf 10671546515) (lf 10671546515)) (node (lf 11732696719070832476190) (lf 10469687324) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1794261) (lf 125358553464916) (lf 1794261) (lf 1794261)) (node (lf 3293453) (lf 7453250294686092181516) (lf 3293453) (lf 3293453))) (node (node (lf 35736342700049) (lf 136348770959446) (lf 35736342700049) (lf 35736342700049)) (node (lf 125907840344261) (lf 1026943867054456872) (lf 125907840344261) (lf 125907840344261)) (node (lf 8634112179769926238370) (lf 136354743648356) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3424585) (lf 7305631313796454940698) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1597579) (lf 3539327) (lf 1044953872617766960) (lf 1597579)) (node (lf 8633913990596238000266) (lf 1053936877918584856) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12248998395249496195084) (lf 8043735281518988918842) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 109412288167125515646877738) (lf 12349341728) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 7600842271574581133446) (lf 105562444922920) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 20669939748) (lf 7084324429206577840156) (lf 20669939748) (lf 20669939748)) (node (lf 1531270608053633044) (lf 126457259802696) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2089207) (lf 122059079008326) (lf 2089207) (lf 2089207))) (node (node (lf 8043618172539944263818) (lf 1144019867529101376) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 17114325151) (lf 126454307012636) (lf 17114325151) (lf 17114325151)) (node (lf 52232909938767) (lf 1117012562409111638) (lf 52232909938767) (lf 52232909938767)) (node (lf 3277083) (lf 8191210129628363997196) (lf 3277083) (lf 3277083))) (node (node (lf 2885984291) (lf 1026943867054456843) (lf 2885984291) (lf 2885984291)) (node (lf 56630687883331) (lf 7527109346167288709164) (lf 56630687883331) (lf 56630687883331)) (node (lf 127558718603428) (lf 720657312494387220) (lf 127558718603428) (lf 127558718603428)) (node (lf 3424597) (lf 7453277323980437848090) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13221798021) (lf 116553869885451) (lf 130856380727406) (lf 13221798021)) (node (lf 97318390292621) (lf 1144024264971190296) (lf 97318390292621) (lf 97318390292621)) (node (lf 5302214727) (lf 126456320278586) (lf 5302214727) (lf 5302214727)) (node (lf 7315497005) (lf 127554355527716) (lf 7315497005) (lf 7315497005))) (node (node (lf 1812127763) (lf 1026915282369413164) (lf 1812127763) (lf 1812127763)) (node (lf 16577454231) (lf 7527136358968959959068) (lf 16577454231) (lf 16577454231)) (node (lf 12618104422856248672278) (lf 8634058123372137234508) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1007723) (lf 6272559594774731063308) (lf 1007723) (lf 1007723))) (node (node (lf 10537361557) (lf 13690830855) (lf 10537361557) (lf 10537361557)) (node (lf 1597507) (lf 1144008871808172072) (lf 1597507) (lf 1597507)) (node (lf 1843297) (lf 1144050653250650198) (lf 1843297) (lf 1843297)) (node (lf 3309867) (lf 6051252713483388846100) (lf 3309867) (lf 3309867))) (node (node (lf 2751766563) (lf 1117018061242564708) (lf 2751766563) (lf 2751766563)) (node (lf 57729259987013) (lf 8633995055385167888428) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407277777123) (lf 111060070252556) (lf 131407277777123) (lf 131407277777123)) (node (lf 3375457) (lf 936849888300892192) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1663115) (lf 85771235426332) (lf 8781695123058330501190) (lf 1663115)) (node (lf 7449468967) (lf 139646433148952) (lf 7449468967) (lf 7449468967)) (node (lf 53331750395977) (lf 12885606464) (lf 53331750395977) (lf 53331750395977)) (node (lf 1144045712696787118) (lf 104465013653546) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 1946361877) (lf 102260353220619) (lf 1946361877) (lf 1946361877)) (node (lf 105015911276699) (lf 918820091662532636) (lf 105015911276699) (lf 105015911276699)) (node (lf 12765696389844703002650) (lf 9150639015030982262860) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 140203706269886) (lf 6051252709085342334988) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 10805829783) (lf 1117009264881107028) (lf 10805829783) (lf 10805829783)) (node (lf 42336097181763) (lf 1026932871938015272) (lf 42336097181763) (lf 42336097181763)) (node (lf 123709622460577) (lf 9372063002007264231514) (lf 123709622460577) (lf 123709622460577)) (node (lf 3506491) (lf 8560172037099036901396) (lf 3506491) (lf 3506491))) (node (node (lf 56627600613411) (lf 16644137080) (lf 56627600613411) (lf 56627600613411)) (node (lf 128107668971721) (lf 8265123224305089069100) (lf 128107668971721) (lf 128107668971721)) (node (lf 9076870068535266394310) (lf 114359142055956) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3359083) (lf 972874287541518372) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 548899) (lf 3375485) (lf 8560289140584953397286) (lf 548899)) (node (lf 90068884532267569981440010) (lf 105557411561496) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8634058124478226456714) (lf 9372062976718496792620) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 136355080093924) (lf 91269800181786) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1302673) (lf 1035913685262712860) (lf 1302673) (lf 1302673)) (node (lf 97318457409680) (lf 774704900767809564) (lf 97318457409680) (lf 97318457409680)) (node (lf 6107619411) (lf 9371900862525073948744) (lf 6107619411) (lf 6107619411)) (node (lf 135255098540210) (lf 15973417070) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1269787) (lf 105562445103168) (lf 1269787) (lf 1269787)) (node (lf 140200686117051) (lf 8486484144393913319452) (lf 140200686117051) (lf 140200686117051)) (node (lf 1843405) (lf 126458065109076) (lf 1843405) (lf 1843405)) (node (lf 3260687) (lf 8560054939110678544396) (lf 3260687) (lf 3260687))) (node (node (lf 106113677910173) (lf 1008926169741606923) (lf 106113677910173) (lf 106113677910173)) (node (lf 125908377247941) (lf 1144037459110920232) (lf 125908377247941) (lf 125908377247941)) (node (lf 57731139018789) (lf 136354877866086) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244363) (lf 7453223280784909303834) (lf 3244363) (lf 3244363)))) (node (node (node (lf 7158066364012550996100) (lf 85763786211339) (lf 999903583229689918) (lf 7158066364012550996100)) (node (lf 26941055131661) (lf 12482723864) (lf 26941055131661) (lf 26941055131661)) (node (lf 13758980293) (lf 9371900854828492554298) (lf 13758980293) (lf 13758980293)) (node (lf 131407411765419) (lf 114359947362336) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 3288604689) (lf 5771689995) (lf 3288604689) (lf 3288604689)) (node (lf 12819308723) (lf 774704903586414620) (lf 12819308723) (lf 12819308723)) (node (lf 14295916741) (lf 139651399532616) (lf 14295916741) (lf 14295916741)) (node (lf 206716307161192) (lf 122059347443786) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 18143888236565) (lf 1008916276754251848) (lf 18143888236565) (lf 18143888236565)) (node (lf 175926223028272) (lf 136349911810076) (lf 175926223028272) (lf 175926223028272)) (node (lf 123710025195727) (lf 1117015860944044118) (lf 123710025195727) (lf 123710025195727)) (node (lf 3440925) (lf 8191264172823892541452) (lf 3440925) (lf 3440925))) (node (node (lf 6644097059) (lf 15033171979) (lf 6644097059) (lf 6644097059)) (node (lf 98531217821735768159698950) (lf 102266124582956) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892455) (lf 127555697860712) (lf 1892455) (lf 1892455)) (node (lf 3408215) (lf 999900282681540634) (lf 3408215) (lf 3408215)))) (node (node (node (lf 581639) (lf 119852807421963) (lf 972886384317087812) (lf 581639)) (node (lf 792728653582860428) (lf 13690830872) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449862223) (lf 136351925076026) (lf 7449862223) (lf 7449862223)) (node (lf 69826438291535) (lf 12349390886) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10403094675) (lf 11543863340) (lf 10403094675) (lf 10403094675)) (node (lf 1107986675349635222) (lf 8486367050803601473564) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 136903762026697) (lf 8634085144969901506636) (lf 136903762026697) (lf 136903762026697)) (node (lf 25502367852) (lf 6272568601973985820684) (lf 25502367852) (lf 25502367852))) (node (node (lf 10537312397) (lf 1144026463994478603) (lf 10537312397) (lf 10537312397)) (node (lf 5570617411) (lf 1026922976333217832) (lf 5570617411) (lf 5570617411)) (node (lf 193520556818464) (lf 9150593986731289870426) (lf 193520556818464) (lf 193520556818464)) (node (lf 3522861) (lf 828750302298767380) (lf 3522861) (lf 3522861))) (node (node (lf 6778331173) (lf 1144039659006836836) (lf 6778331173) (lf 6778331173)) (node (lf 1477237857281687620) (lf 954857684774584364) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 131407277777095) (lf 82473304375316) (lf 131407277777095) (lf 131407277777095)) (node (lf 3514795) (lf 7674755349754201849888) (lf 3514795) (lf 3514795)))) (node (node (node (lf 81000833945388945089052676) (lf 837755296490422283) (lf 8781695125257353756746) (lf 81000833945388945089052676)) (node (lf 12819243183) (lf 1144034160575987736) (lf 12819243183) (lf 12819243183)) (node (lf 12396576851988690042896) (lf 8412724209487914467392) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 974947) (lf 122057199960106) (lf 974947) (lf 974947))) (node (node (lf 5704491029) (lf 1008908580441292858) (lf 5704491029) (lf 5704491029)) (node (lf 104466155454618) (lf 9371864809538799108124) (lf 104466155454618) (lf 104466155454618)) (node (lf 14967070931) (lf 9372062994310682837068) (lf 14967070931) (lf 14967070931)) (node (lf 3227907) (lf 7453205258689818394636) (lf 3227907) (lf 3227907))) (node (node (lf 12819095707) (lf 1144030862913814612) (lf 12819095707) (lf 12819095707)) (node (lf 46734412161093) (lf 1053958868151468072) (lf 46734412161093) (lf 46734412161093)) (node (lf 7181475939) (lf 126458870415456) (lf 7181475939) (lf 7181475939)) (node (lf 3350935) (lf 999917874464931860) (lf 3350935) (lf 3350935))) (node (node (lf 11745419427) (lf 1144050653854679160) (lf 11745419427) (lf 11745419427)) (node (lf 1044953874296258756) (lf 9150566939844758159404) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 9076870068535266164902) (lf 130851816718356) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3506539) (lf 999917875538673700) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 1204357) (lf 3473789) (lf 8560081977201117233194) (lf 1204357)) (node (lf 102815948431523) (lf 125351036780568) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535388921925) (lf 109963645616186) (lf 44535388921925) (lf 44535388921925)) (node (lf 1925227) (lf 111061009776666) (lf 1925227) (lf 1925227))) (node (node (lf 1433739) (lf 10470121500) (lf 1433739) (lf 1433739)) (node (lf 483379) (lf 85767678656540) (lf 483379) (lf 483379)) (node (lf 14295916691) (lf 1144024264971305032) (lf 14295916691) (lf 14295916691)) (node (lf 8121147479) (lf 108864805060676) (lf 8121147479) (lf 8121147479))) (node (node (lf 85232590831888008332066826) (lf 1026926277217255488) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 140200686117039) (lf 8412724189696705167388) (lf 140200686117039) (lf 140200686117039)) (node (lf 1679517) (lf 9150639019429028773972) (lf 1679517) (lf 1679517)) (node (lf 3162391) (lf 972874285930905612) (lf 3162391) (lf 3162391))) (node (node (lf 123708011454609) (lf 14630838362) (lf 123708011454609) (lf 123708011454609)) (node (lf 7822338331541218279556) (lf 15435874344) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13134550210374361710628) (lf 139653681234026) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3391821) (lf 6494019610548032061466) (lf 3391821) (lf 3391821)))) (node (node (node (lf 4630618117) (lf 102258473893899) (lf 999907981276201030) (lf 4630618117)) (node (lf 59926672416805) (lf 1053947873035026456) (lf 59926672416805) (lf 59926672416805)) (node (lf 14027432077) (lf 8412697184591615311930) (lf 14027432077) (lf 14027432077)) (node (lf 130857655943338) (lf 91270471270436) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 11879456909) (lf 1105960) (lf 11879456909) (lf 11879456909)) (node (lf 12819308695) (lf 94568469331996) (lf 12819308695) (lf 12819308695)) (node (lf 14564368533) (lf 116561923440716) (lf 14564368533) (lf 14564368533)) (node (lf 136905775456441) (lf 127557308317776) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1279039888305635348) (lf 1144024265575612488) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 106115691389105) (lf 918828887084204072) (lf 106115691389105) (lf 106115691389105)) (node (lf 140202699612367) (lf 1144039658134208598) (lf 140202699612367) (lf 140202699612367)) (node (lf 3326241) (lf 828744804740546580) (lf 3326241) (lf 3326241))) (node (node (lf 15235063971) (lf 1144037459110920199) (lf 15235063971) (lf 15235063971)) (node (lf 127007486173379) (lf 8633941012189639344172) (lf 127007486173379) (lf 127007486173379)) (node (lf 61029808365639) (lf 87970325725196) (lf 61029808365639) (lf 61029808365639)) (node (lf 3391835) (lf 8560199061995336056858) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1138699) (lf 125353386082328) (lf 8781560015069509140550) (lf 1138699)) (node (lf 3288719403) (lf 1026937269984591896) (lf 3288719403) (lf 3288719403)) (node (lf 16040730831) (lf 7822338327135587500096) (lf 16040730831) (lf 16040730831)) (node (lf 131407411994799) (lf 111061815083046) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 12013723795) (lf 900822189115768890) (lf 12013723795) (lf 12013723795)) (node (lf 16644571321) (lf 7822320292945868685340) (lf 16644571321) (lf 16644571321)) (node (lf 136354476007636) (lf 8634103159368411021388) (lf 136354476007636) (lf 136354476007636)) (node (lf 14093884496544902529086) (lf 6272586616372495335436) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 4228128799) (lf 1008922873824018516) (lf 4228128799) (lf 4228128799)) (node (lf 15235326147) (lf 918839882200645672) (lf 15235326147) (lf 15235326147)) (node (lf 15101321425) (lf 9371972930014716657754) (lf 15101321425) (lf 15101321425)) (node (lf 3391797) (lf 8191075026037589147668) (lf 3391797) (lf 3391797))) (node (node (lf 125905692565637) (lf 1144040758250029158) (lf 125905692565637) (lf 125905692565637)) (node (lf 119310502125765) (lf 8634031084182186917932) (lf 119310502125765) (lf 119310502125765)) (node (lf 128108608413863) (lf 91269397528596) (lf 128108608413863) (lf 128108608413863)) (node (lf 3391845) (lf 1044953871544025120) (lf 3391845) (lf 3391845)))) (node (node (node (lf 112711552868493) (lf 900805696709787676) (lf 8781695128555888640080) (lf 112711552868493)) (node (lf 16040452267) (lf 15033171992) (lf 16040452267) (lf 16040452267)) (node (lf 114912724066449) (lf 125357211287616) (lf 114912724066449) (lf 114912724066449)) (node (lf 1007699) (lf 111062486171696) (lf 1007699) (lf 1007699))) (node (node (lf 954848892909928580) (lf 1053944576715079738) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1564735) (lf 8486457122796149047324) (lf 1564735) (lf 1564735)) (node (lf 14698569883) (lf 14227783764) (lf 14698569883) (lf 14698569883)) (node (lf 3416479) (lf 972867688861040652) (lf 3416479) (lf 3416479))) (node (node (lf 14966841503) (lf 123151745466379) (lf 14966841503) (lf 14966841503)) (node (lf 55531042086981) (lf 119852807929896) (lf 55531042086981) (lf 55531042086981)) (node (lf 15772459235) (lf 9371999954911015813216) (lf 15772459235) (lf 15772459235)) (node (lf 3506497) (lf 8781695095570539806740) (lf 3506497) (lf 3506497))) (node (node (lf 57727112241189) (lf 864776894657298456) (lf 57727112241189) (lf 57727112241189)) (node (lf 58829979623499) (lf 123156845821996) (lf 58829979623499) (lf 58829979623499)) (node (lf 57731273498665) (lf 93468555034646) (lf 57731273498665) (lf 57731273498665)) (node (lf 3391859) (lf 7305676356389798494246) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1335431) (lf 3383707) (lf 972888581595545642) (lf 1335431)) (node (lf 129205167022243) (lf 918828887084204056) (lf 129205167022243) (lf 129205167022243)) (node (lf 42336231399437) (lf 112162668904506) (lf 42336231399437) (lf 42336231399437)) (node (lf 61030076604459) (lf 130852219371546) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1695879) (lf 94567328481320) (lf 1695879) (lf 1695879)) (node (lf 1466531) (lf 1053928081825529884) (lf 1466531) (lf 1466531)) (node (lf 1744981) (lf 123158724870216) (lf 1744981) (lf 1744981)) (node (lf 17114800375) (lf 122058944790596) (lf 17114800375) (lf 17114800375))) (node (node (lf 102815008776339) (lf 12886007872) (lf 102815008776339) (lf 102815008776339)) (node (lf 17114325179) (lf 9150593952646429409308) (lf 17114325179) (lf 17114325179)) (node (lf 69825498701915) (lf 9372062998708729348180) (lf 69825498701915) (lf 69825498701915)) (node (lf 3408153) (lf 936849886958714892) (lf 3408153) (lf 3408153))) (node (node (lf 8265006124671624773776) (lf 1144034161180262490) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 8412670172896167501956) (lf 1144042956669141032) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 128108474425509) (lf 666609718919331852) (lf 128108474425509) (lf 128108474425509)) (node (lf 3244369) (lf 7305676349792728727578) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11074117765) (lf 105562444922904) (lf 1071967774337515594) (lf 11074117765)) (node (lf 11068532859376786292772) (lf 954873077803057176) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5436465227) (lf 9371954898024021098554) (lf 5436465227) (lf 5436465227)) (node (lf 7315742797) (lf 104464611000356) (lf 7315742797) (lf 7315742797))) (node (node (lf 14027202705) (lf 139647305891880) (lf 14027202705) (lf 14027202705)) (node (lf 16577405079) (lf 8412553052910864777244) (lf 16577405079) (lf 16577405079)) (node (lf 47834326425623) (lf 1053954470104973388) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905708339384) (lf 127558247841886) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 88521223397525) (lf 1008918475777507404) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115624272048) (lf 1008900880973791272) (lf 106115624272048) (lf 106115624272048)) (node (lf 1144037465621479582) (lf 1117021358502264918) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3457321) (lf 828747003763834900) (lf 3457321) (lf 3457321))) (node (node (lf 12013887651) (lf 15301640199) (lf 12013887651) (lf 12013887651)) (node (lf 1035941177416278150) (lf 918828887755554860) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 65427854647335) (lf 96766418878476) (lf 65427854647335) (lf 65427854647335)) (node (lf 3539291) (lf 8191093047033168429088) (lf 3539291) (lf 3539291)))) (node (node (node (lf 614411) (lf 1138712) (lf 8781587036667273412678) (lf 614411)) (node (lf 3154468903) (lf 1144030862041055256) (lf 3154468903) (lf 3154468903)) (node (lf 14966972615) (lf 9371864829330008408128) (lf 14966972615) (lf 14966972615)) (node (lf 140203773452463) (lf 127554489745446) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7748434236364146507923) (lf 918836587893719098) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11585104751532957909018) (lf 109961632350236) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1794139) (lf 8634112166567665778764) (lf 1794139) (lf 1794139)) (node (lf 140203773386943) (lf 7453178237092054122508) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 6375596059) (lf 14227767303) (lf 6375596059) (lf 6375596059)) (node (lf 14161633475) (lf 12885426216) (lf 14161633475) (lf 14161633475)) (node (lf 123710025113761) (lf 9150639022727563657306) (lf 123710025113761) (lf 123710025113761)) (node (lf 3522869) (lf 891813891221798932) (lf 3522869) (lf 3522869))) (node (node (lf 125355399856260) (lf 15704612970) (lf 125355399856260) (lf 125355399856260)) (node (lf 128107668906183) (lf 1053936877918928940) (lf 128107668906183) (lf 128107668906183)) (node (lf 135805726941383) (lf 104463537258516) (lf 135805726941383) (lf 135805726941383)) (node (lf 3539301) (lf 972870989006585892) (lf 3539301) (lf 3539301)))) (node (node (node (lf 6346382602072256233604) (lf 954848892238331932) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1450033) (lf 1144039658134208536) (lf 1450033) (lf 1450033)) (node (lf 941365585509941392) (lf 9371999937318829768768) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 679987) (lf 12752191550) (lf 679987) (lf 679987))) (node (node (lf 116558702747780) (lf 1116994971498381370) (lf 116558702747780) (lf 116558702747780)) (node (lf 69823350956079) (lf 981870486714236956) (lf 69823350956079) (lf 69823350956079)) (node (lf 122610245001371) (lf 119860995244116) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178765) (lf 8191102043237306908684) (lf 3178765) (lf 3178765))) (node (node (lf 35736342732825) (lf 1106006) (lf 35736342732825) (lf 35736342732825)) (node (lf 117111478853827) (lf 704552) (lf 117111478853827) (lf 117111478853827)) (node (lf 15504007363) (lf 126459138850916) (lf 15504007363) (lf 15504007363)) (node (lf 3211591) (lf 1044953870872936470) (lf 3211591) (lf 3211591))) (node (node (lf 1333122667058085924) (lf 85767678558232) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 129206509478091) (lf 9150611975841031946284) (lf 129206509478091) (lf 129206509478091)) (node (lf 66527500738633) (lf 108861718052886) (lf 66527500738633) (lf 66527500738633)) (node (lf 3408249) (lf 7674737338654227218470) (lf 3408249) (lf 3408249)))))) (node (node (node (node (node (lf 548871) (lf 3539321) (lf 8560226090190170095654) (lf 548871)) (node (lf 90067113590792198824411146) (lf 10469212184) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129207314768067) (lf 9371999926323713490988) (lf 129207314768067) (lf 129207314768067)) (node (lf 128108608659657) (lf 127553416003606) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 81605370723245044590002182) (lf 1008892084880637963) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 106114751766673) (lf 16643981336) (lf 106114751766673) (lf 106114751766673)) (node (lf 5839167571) (lf 9150503904843137646664) (lf 5839167571) (lf 5839167571)) (node (lf 1859795) (lf 1769656) (lf 1859795) (lf 1859795))) (node (node (lf 86871553228934) (lf 954868683447631936) (lf 86871553228934) (lf 86871553228934)) (node (lf 12953575611) (lf 1144000075715493916) (lf 12953575611) (lf 12953575611)) (node (lf 1794253) (lf 9150611997831264501844) (lf 1794253) (lf 1794253)) (node (lf 3162383) (lf 7674611223571009454092) (lf 3162383) (lf 3162383))) (node (node (lf 53330676293657) (lf 139646433148935) (lf 53330676293657) (lf 53330676293657)) (node (lf 125908377215173) (lf 1053965465221333032) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876069) (lf 139653278580836) (lf 1876069) (lf 1876069)) (node (lf 3490121) (lf 7453205266386399789082) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1335443) (lf 9059893259) (lf 1071975470382039088) (lf 1335443)) (node (lf 8633913991695749628042) (lf 11543085080) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12249124496039062568972) (lf 8412670162993851039802) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 109412288176132714901618730) (lf 107762877497376) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 2214731789) (lf 116557292929064) (lf 2214731789) (lf 2214731789)) (node (lf 20669939732) (lf 7379472334386467536924) (lf 20669939732) (lf 20669939732)) (node (lf 186922681532436) (lf 128656283091016) (lf 186922681532436) (lf 186922681532436)) (node (lf 2023655) (lf 127556637229126) (lf 2023655) (lf 2023655))) (node (node (lf 8043618171440365453450) (lf 1144019866924613643) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9371810785588751483038) (lf 128653330300956) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 69825364451415) (lf 1144034160575987798) (lf 69825364451415) (lf 69825364451415)) (node (lf 3293467) (lf 7453376395475658784780) (lf 3293467) (lf 3293467))) (node (node (lf 6644080675) (lf 1035951068658057312) (lf 6644080675) (lf 6644080675)) (node (lf 56630687948871) (lf 7822257251347178405932) (lf 56630687948871) (lf 56630687948871)) (node (lf 1044961022799544484) (lf 1044916485665652756) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3490133) (lf 909828290133966874) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1105927) (lf 116557561364504) (lf 1071978769453793374) (lf 1105927)) (node (lf 95119232770189) (lf 954875276826345496) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989323) (lf 128655343566906) (lf 6375989323) (lf 6375989323)) (node (lf 1957999) (lf 130852890460196) (lf 1957999) (lf 1957999))) (node (node (lf 3422740499) (lf 1035922481624170540) (lf 3422740499) (lf 3422740499)) (node (lf 855785096216887446) (lf 7822284264148849655836) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 12618104419007622332438) (lf 119860458373196) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1007707) (lf 828743704692031500) (lf 1007707) (lf 1007707))) (node (node (lf 10537361549) (lf 13691314252) (lf 10537361549) (lf 10537361549)) (node (lf 4765294659) (lf 954865381221548072) (lf 4765294659) (lf 4765294659)) (node (lf 53332689952801) (lf 8412724223781565628506) (lf 53332689952801) (lf 53332689952801)) (node (lf 3391789) (lf 6125039689778361270292) (lf 3391789) (lf 3391789))) (node (node (lf 3020234789) (lf 1144039658134208519) (lf 3020234789) (lf 3020234789)) (node (lf 57729796874311) (lf 112161729380396) (lf 57729796874311) (lf 57729796874311)) (node (lf 128108608643271) (lf 114358605185036) (lf 128108608643271) (lf 128108608643271)) (node (lf 3408225) (lf 999900283084193824) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1155085) (lf 774704900767711243) (lf 972891882277961802) (lf 1155085)) (node (lf 7449600047) (lf 1008926169741606936) (lf 7449600047) (lf 7449600047)) (node (lf 44535388905489) (lf 1144019866924793920) (lf 44535388905489) (lf 44535388905489)) (node (lf 1144045712428351662) (lf 108863060230186) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 46731190542357) (lf 102263910219834) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015911211163) (lf 8633995046589074866204) (lf 105015911211163) (lf 105015911211163)) (node (lf 12765696389844702937114) (lf 9371999943915899535436) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 1148553160883421374) (lf 6272613637970259607564) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 12819112095) (lf 1117009265149542484) (lf 12819112095) (lf 12819112095)) (node (lf 46734412128323) (lf 1053954470104891432) (lf 46734412128323) (lf 46734412128323)) (node (lf 1013431976446263456) (lf 8486529217773582450784) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3522875) (lf 8560199058696801173524) (lf 3522875) (lf 3522875))) (node (node (lf 10846892702916925472774) (lf 17046757502) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 8560262142083443769540) (lf 8412697176895033917484) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9076870068535266394278) (lf 14496727060) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3391851) (lf 8560081973902582349860) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391869) (lf 8781650069469870669862) (lf 77978150488493595035746308)) (node (lf 96218878664867) (lf 116553870016536) (lf 96218878664867) (lf 96218878664867)) (node (lf 8634058123378647646346) (lf 7527136375461634375738) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 128108541542600) (lf 93468823470106) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1433745) (lf 1035913685531148316) (lf 1433745) (lf 1433745)) (node (lf 105564995960976) (lf 864776894657396764) (lf 105564995960976) (lf 105564995960976)) (node (lf 5839151123) (lf 981894675970048072) (lf 5839151123) (lf 5839151123)) (node (lf 2023543) (lf 14497071166) (lf 2023543) (lf 2023543))) (node (node (lf 50031738724379) (lf 981890280943468608) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953575599) (lf 8634058096983858167836) (lf 12953575599) (lf 12953575599)) (node (lf 1843357) (lf 9150621005030519259220) (lf 1843357) (lf 1843357)) (node (lf 3293455) (lf 8781415867995595816972) (lf 3293455) (lf 3293455))) (node (node (lf 123708011454623) (lf 1026940568519524363) (lf 123708011454623) (lf 123708011454623)) (node (lf 125907840311429) (lf 15301640232) (lf 125907840311429) (lf 125907840311429)) (node (lf 59930162274341) (lf 139653412798566) (lf 59930162274341) (lf 59930162274341)) (node (lf 3260747) (lf 972867689800564762) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1089541) (lf 85771235328024) (lf 909834889216999492) (lf 1089541)) (node (lf 24741897609229) (lf 918839882200645656) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713566560397) (lf 1026922976333447226) (lf 112713566560397) (lf 112713566560397)) (node (lf 129207851638955) (lf 14496825376) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 5436088337) (lf 123154362794024) (lf 5436088337) (lf 5436088337)) (node (lf 12416606375) (lf 8264916049926136627228) (lf 12416606375) (lf 12416606375)) (node (lf 14295916693) (lf 8412670172889455689804) (lf 14295916693) (lf 14295916693)) (node (lf 25233924214) (lf 127556905664586) (lf 25233924214) (lf 25233924214))) (node (node (lf 18143888236557) (lf 1035937874518523976) (lf 18143888236557) (lf 18143888236557)) (node (lf 175926223028256) (lf 139648446742556) (lf 175926223028256) (lf 175926223028256)) (node (lf 140202833862875) (lf 1144037459110920278) (lf 140202833862875) (lf 140202833862875)) (node (lf 3490077) (lf 8781559983183671934988) (lf 3490077) (lf 3490077))) (node (node (lf 11208532131) (lf 15033524320) (lf 11208532131) (lf 11208532131)) (node (lf 113812943986883) (lf 7527136367765052981292) (lf 113812943986883) (lf 113812943986883)) (node (lf 61029942616135) (lf 81373255860236) (lf 61029942616135) (lf 61029942616135)) (node (lf 3424599) (lf 7453340374375221149722) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1237127) (lf 123154362794008) (lf 972891881875308612) (lf 1237127)) (node (lf 96768634470540) (lf 1144026463994478616) (lf 96768634470540) (lf 96768634470540)) (node (lf 14027448523) (lf 139650460008506) (lf 14027448523) (lf 14027448523)) (node (lf 69826438291503) (lf 104464745218086) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 12013707411) (lf 864793392096739386) (lf 12013707411) (lf 12013707411)) (node (lf 1107989974287171734) (lf 8633941003393546321948) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 136904298930377) (lf 123158993305676) (lf 136904298930377) (lf 136904298930377)) (node (lf 2089087) (lf 7010438364923710062604) (lf 2089087) (lf 2089087))) (node (node (lf 720662262378037388) (lf 116557292945492) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 13356277955) (lf 1053944574500093992) (lf 13356277955) (lf 13356277955)) (node (lf 1585320401457250336) (lf 9371954915616207143002) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3178801) (lf 7305631310497920057364) (lf 3178801) (lf 3178801))) (node (node (lf 6778363941) (lf 15435874315) (lf 6778363941) (lf 6778363941)) (node (lf 1477237857751474246) (lf 8043735273822407524396) (lf 1477237857751474246) (lf 1477237857751474246)) (node (lf 131407277777063) (lf 84672327663636) (lf 131407277777063) (lf 131407277777063)) (node (lf 3539297) (lf 972888580924456992) (lf 3539297) (lf 3539297)))) (node (node (node (lf 81000834017446539126980612) (lf 837755301926486044) (lf 999917878491463760) (lf 81000834017446539126980612)) (node (lf 16040468655) (lf 1026943867054456856) (lf 16040468655) (lf 16040468655)) (node (lf 12396644407632502292496) (lf 8634085138372831739968) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 974931) (lf 12349472816) (lf 974931) (lf 974931))) (node (node (lf 83418980732527781374738436) (lf 1026922976333217803) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 104466155389082) (lf 954848888681562140) (lf 104466155389082) (lf 104466155389082)) (node (lf 14967070923) (lf 1026937269984608340) (lf 14967070923) (lf 14967070923)) (node (lf 3318163) (lf 972865489837752332) (lf 3318163) (lf 3318163))) (node (node (lf 14966579355) (lf 119855827861590) (lf 14966579355) (lf 14966579355)) (node (lf 55530505183301) (lf 14227767336) (lf 55530505183301) (lf 55530505183301)) (node (lf 7181492323) (lf 9371981940512506298464) (lf 7181492323) (lf 7181492323)) (node (lf 3375425) (lf 1044953870738718740) (lf 3375425) (lf 3375425))) (node (node (lf 15503515811) (lf 1144050654123114616) (lf 15503515811) (lf 15503515811)) (node (lf 1044953874766045382) (lf 9371927868729675431980) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 9076870067985174806694) (lf 84672461881366) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3285391) (lf 1044953871812460580) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1335429) (lf 3506557) (lf 999900283755282474) (lf 1335429)) (node (lf 129204227498147) (lf 327704) (lf 129204227498147) (lf 129204227498147)) (node (lf 59928820162635) (lf 7822338323837052616762) (lf 59928820162635) (lf 59928820162635)) (node (lf 61030211084331) (lf 114359544709146) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 1695883) (lf 1116978478823964700) (lf 1695883) (lf 1695883)) (node (lf 417827) (lf 981870486713860124) (lf 417827) (lf 417827)) (node (lf 14698569923) (lf 8265123239698251857992) (lf 14698569923) (lf 14698569923)) (node (lf 8523800679) (lf 111063828348996) (lf 8523800679) (lf 8523800679))) (node (node (lf 102815008792731) (lf 1026926277485690944) (lf 102815008792731) (lf 102815008792731)) (node (lf 140200686117023) (lf 8486511165991677591580) (lf 140200686117023) (lf 140200686117023)) (node (lf 1008926177527169180) (lf 9371999948313946046548) (lf 1008926177527169180) (lf 1008926177527169180)) (node (lf 3211543) (lf 8560081960708442816524) (lf 3211543) (lf 3211543))) (node (node (lf 864779649745649808) (lf 14630469643) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 8412634141899923931268) (lf 1144040757645852712) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13134568224772871192612) (lf 9372063010803357253738) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3457357) (lf 828755800259641370) (lf 3457357) (lf 3457357)))) (node (node (node (lf 2483200005) (lf 102263909990424) (lf 1071965575314260038) (lf 2483200005)) (node (lf 59926672416781) (lf 12885426200) (lf 59926672416781) (lf 59926672416781)) (node (lf 13758931085) (lf 8634058113476532584506) (lf 13758931085) (lf 13758931085)) (node (lf 129207784521898) (lf 93469494558756) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 14026940557) (lf 1138728) (lf 14026940557) (lf 14026940557)) (node (lf 16577454265) (lf 7527109337371195686940) (lf 16577454265) (lf 16577454265)) (node (lf 119311307415701) (lf 9150539935839179931724) (lf 119311307415701) (lf 119311307415701)) (node (lf 136905775325369) (lf 14899937374) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1279039888305635340) (lf 954875276826345483) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 106115691389089) (lf 954857684640038952) (lf 106115691389089) (lf 106115691389089)) (node (lf 140202699612319) (lf 15435874390) (lf 140202699612319) (lf 140202699612319)) (node (lf 3162407) (lf 7305586274501646270484) (lf 3162407) (lf 3162407))) (node (node (lf 11476983971) (lf 1144037459715145824) (lf 11476983971) (lf 11476983971)) (node (lf 927851487757353094) (lf 105564659515436) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 61029808365607) (lf 90169349013516) (lf 61029808365607) (lf 61029808365607)) (node (lf 3440987) (lf 1044953871141371930) (lf 3440987) (lf 3440987)))) (node (node (node (lf 106507) (lf 126452897726488) (lf 972891882009526342) (lf 106507)) (node (lf 3288719399) (lf 1035944469373550616) (lf 3288719399) (lf 3288719399)) (node (lf 13893198023) (lf 918839882871832640) (lf 13893198023) (lf 13893198023)) (node (lf 140203773485263) (lf 114360350015526) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 14161207443) (lf 900822184887795723) (lf 14161207443) (lf 14161207443)) (node (lf 1531963) (lf 900805693153017884) (lf 1531963) (lf 1531963)) (node (lf 136354006204616) (lf 125358016593996) (lf 136354006204616) (lf 136354006204616)) (node (lf 14093884496544902398014) (lf 828747003226963980) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 6375612447) (lf 1008922874092453972) (lf 6375612447) (lf 6375612447)) (node (lf 13624729795) (lf 1008911876090232872) (lf 13624729795) (lf 13624729795)) (node (lf 15101321377) (lf 126458467762266) (lf 15101321377) (lf 15101321377)) (node (lf 3424565) (lf 8781370836397368541204) (lf 3424565) (lf 3424565))) (node (node (lf 94569074278532) (lf 1144040758518464614) (lf 94569074278532) (lf 94569074278532)) (node (lf 128106595147973) (lf 116559775957036) (lf 128106595147973) (lf 128106595147973)) (node (lf 131407143526599) (lf 93468420816916) (lf 131407143526599) (lf 131407143526599)) (node (lf 3424613) (lf 8560289137286418513952) (lf 3424613) (lf 3424613)))) (node (node (node (lf 95118293049477) (lf 918820090991050763) (lf 8781695136252470034526) (lf 95118293049477)) (node (lf 12819226791) (lf 1144037459110920216) (lf 12819226791) (lf 12819226791)) (node (lf 123709085524113) (lf 126456722931776) (lf 123709085524113) (lf 123709085524113)) (node (lf 1007667) (lf 114361021104176) (lf 1007667) (lf 1007667))) (node (node (lf 116558702747794) (lf 12482723851) (lf 116558702747794) (lf 116558702747794)) (node (lf 35738356244527) (lf 8634031075386093895708) (lf 35738356244527) (lf 35738356244527)) (node (lf 14698504347) (lf 1117009263874195540) (lf 14698504347) (lf 14698504347)) (node (lf 3449251) (lf 8560027917512914272268) (lf 3449251) (lf 3449251))) (node (node (lf 8191210140627843104918) (lf 123154631229526) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 55531042021381) (lf 123151745466408) (lf 55531042021381) (lf 55531042021381)) (node (lf 15369789635) (lf 136354475212896) (lf 15369789635) (lf 15369789635)) (node (lf 3522881) (lf 828750302432985110) (lf 3522881) (lf 3522881))) (node (node (lf 57727649128487) (lf 900805692213133336) (lf 57727649128487) (lf 57727649128487)) (node (lf 99739700883462732043010058) (lf 9371954890327439704108) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66527500755017) (lf 96767089967126) (lf 66527500755017) (lf 66527500755017)) (node (lf 3506547) (lf 8781415882289246978086) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 1597575) (lf 3408255) (lf 8560199070791429079082) (lf 1597575)) (node (lf 6862972516324592599178) (lf 954857684640038936) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 59928820162629) (lf 9150503897146556252218) (lf 59928820162629) (lf 59928820162629)) (node (lf 109412288176133265261609034) (lf 90170691190816) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1433759) (lf 102263909990440) (lf 1433759) (lf 1433759)) (node (lf 1466515) (lf 10469310492) (lf 1466515) (lf 1466515)) (node (lf 46734814781461) (lf 9371954905720602493000) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130791) (lf 127556503011396) (lf 16712130791) (lf 16712130791))) (node (node (lf 120409073868947) (lf 12885426187) (lf 120409073868947) (lf 120409073868947)) (node (lf 140200551866543) (lf 9371954881531346681884) (lf 140200551866543) (lf 140200551866543)) (node (lf 53332690001999) (lf 1026940568519524438) (lf 53332690001999) (lf 53332690001999)) (node (lf 3424537) (lf 118759604977676) (lf 3424537) (lf 3424537))) (node (node (lf 1008911880453079184) (lf 1144034160575987723) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1630279) (lf 16643981352) (lf 1630279) (lf 1630279)) (node (lf 125909316706469) (lf 792710508485935116) (lf 125909316706469) (lf 125909316706469)) (node (lf 3342673) (lf 7453250302382673575962) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13221601413) (lf 109960223064088) (lf 118761215950928) (lf 13221601413)) (node (lf 11068532857727317475340) (lf 1026930672914726936) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5436465223) (lf 8634103149472806371386) (lf 5436465223) (lf 5436465223)) (node (lf 7315742765) (lf 108862657576996) (lf 7315742765) (lf 7315742765))) (node (node (lf 936845490254913676) (lf 918828891312324652) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 12819259559) (lf 8633913981795782049820) (lf 12819259559) (lf 12819259559)) (node (lf 52232641372183) (lf 13690912844) (lf 52232641372183) (lf 52232641372183)) (node (lf 136905708208312) (lf 130856782774366) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 88521223397517) (lf 1008918473160097803) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115624272032) (lf 1026915279751708712) (lf 106115624272032) (lf 106115624272032)) (node (lf 9371954918371161129118) (lf 1144042956669141078) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3162411) (lf 7305604288900155785236) (lf 3162411) (lf 3162411))) (node (node (lf 15235113123) (lf 15301640203) (lf 15235113123) (lf 15235113123)) (node (lf 1035941177349128326) (lf 8043699245025388494892) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 108203214782563847118798918) (lf 104463000387596) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3211615) (lf 972874287273082912) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1155211) (lf 136348502523928) (lf 1044953874094161990) (lf 1155211)) (node (lf 4228243499) (lf 119852807929880) (lf 4228243499) (lf 4228243499)) (node (lf 16040714439) (lf 8412670166292385923136) (lf 16040714439) (lf 16040714439)) (node (lf 1144045712696983758) (lf 130853024677926) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1220629) (lf 954865384644313146) (lf 1220629) (lf 1220629)) (node (lf 11585104751532957843482) (lf 9150485866255372320796) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 52232909840411) (lf 126457528238156) (lf 52232909840411) (lf 52232909840411)) (node (lf 140204243271902) (lf 972862191302819852) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 4228112407) (lf 14228185172) (lf 4228112407) (lf 4228112407)) (node (lf 15235375299) (lf 13422362664) (lf 15235375299) (lf 15235375299)) (node (lf 15101272273) (lf 9371999951612480929882) (lf 15101272273) (lf 15101272273)) (node (lf 3359035) (lf 118759605043220) (lf 3359035) (lf 3359035))) (node (node (lf 1026915284114751620) (lf 1144042956669141003) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119311039013061) (lf 11543429164) (lf 119311039013061) (lf 119311039013061)) (node (lf 135805726941351) (lf 107762072190996) (lf 135805726941351) (lf 135805726941351)) (node (lf 3408231) (lf 8560054952304818077732) (lf 3408231) (lf 3408231)))) (node (node (node (lf 7526974222789667537028) (lf 85770967367708) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 35737416605737) (lf 15435874328) (lf 35737416605737) (lf 35737416605737)) (node (lf 1008921229322190992) (lf 136352327729216) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 13651140118577370775602) (lf 13154844740) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 47830433718291) (lf 1144016568994218042) (lf 47830433718291) (lf 47830433718291)) (node (lf 69823350956063) (lf 1008892084881113116) (lf 69823350956063) (lf 69823350956063)) (node (lf 120410684874907) (lf 123159530176596) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195149) (lf 828755799320117260) (lf 3195149) (lf 3195149))) (node (node (lf 53328528777241) (lf 704523) (lf 53328528777241) (lf 53328528777241)) (node (lf 125907571876035) (lf 1053962166686400552) (lf 125907571876035) (lf 125907571876035)) (node (lf 15504007331) (lf 128658162139236) (lf 15504007331) (lf 15504007331)) (node (lf 3227975) (lf 6051252716781923729434) (lf 3227975) (lf 3227975))) (node (node (lf 1333122667527872550) (lf 1008892084880637976) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 129206375243971) (lf 9371972904725949218860) (lf 129206375243971) (lf 129206375243971)) (node (lf 66527500738601) (lf 111060741341206) (lf 66527500738601) (lf 66527500738601)) (node (lf 3424633) (lf 8191246172719034187814) (lf 3424633) (lf 3424633)))))))
set_option maxRecDepth 524288 in
private def p35810 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bc400746ed8dda003a375c6eb001d45fe363917e8daf1b0c36b51258d3e4492872c06321c9438603190e0a1c7018c87150d38ab6434a204c0650811021602f80848103017c040440b80ca102a207c065081d07c602881f0844f018c113421f80c6087a110c0630441088e0318222a12b018c84a422580c608921dcc053077101fe02f807e80fb017c03e408380be020a083c04f020d420e030908282470184091412180c20482093c061024d0eee02983ba877b014c1de50bb86ae42ea8e0c57706c146fe2c0802c886710cc23e51bd8aca066a8ddc1690ab606621dfc053077d46e62ad91b782d215028dac0bb08f946ce34186e28f271db43c941018182042408051b184a246be05a828ea35b00a41cd51ab839a424a84bc063212d13862709098a35311742f747f581421fd28d3c48d213d451e22980a48e0f451c03746e984de0a3a043c0870dd21c1a8d2c77d0f17202c3c551a380c609a4052440d80ca10328d0c0b9033110460328410a33f0244051828ca33b0244147519b84f619928ccc2750cc9465e046809f051944ee383808683d344ec0f447f5813e19923e1c8110fea19fa39cc00f010e1ce437547458f861d1289fc063227d46560518480a327013c0b981068607056c02c83028ef71fe43bd51918362093a8c7c04f02ca041a3b5c335051d0c0e18181130ed61f0c3935147a28e021a8c6c03d048e462e0d881d68e131c240435189a2d60cca8c3c0b50511461619a82d0a3070acc1a051818d520b52103c2d9040d45fe246851b09c945f628d8d6aa2f705b48bcc26d064d45c604f9170a2ef016c103510784fe0cca39dd1070e7545d617d832ca2e7207c3b0c8110ec145c6046828ea2df1ae416a516d81720a3a382c7450f861c128b5c7ff0ee51bce379879e95ef45ac07280e915ed45ae52c80ed14091ab635691698d9a1ff4408880ea2cf1d6439ec7f10e79459624491208df31be43d35163890615328b0c6910d59457e40f87b590221ed23ffc8010ffd1c3e3878086a2bb1ec43e688228f4720443d1515b852a0a9a36bc6990a421b5a8acc29505491bd637a86cc9037207440d911aa2af1154052515588c214fa8a9c0910cc9454614a91508e83082404387390e811cfe404873e8e370124043871b02054546152910505b91d7e40e875ea29f02ec2b2819ea29b0a943a8d1190d590a0e3a0875105051bfe40586fe8e9f1d3c14150998cfe1b3484c87f2a2971bec36b514990161d028a3c70710121bf2388c0a904660a0a379c0870de61c42385c70b010d1dfe3fc877ea28b0d2c25f83aca28729fc544864915051fbe37f875190161d42386c70d010d1c663fc87188e371c643fc870a8e1b1c3438d81008e2b202438a47258fde1c928a0c1cd1a5144fe0d882268e73202c384412580c204920f0c06303c11bbe3778738a27b207c3f3c8110fcd44ee39c80870dde1c3a0f0c273044507660ec801703c104a603080d302511d3e043874f10121c1a89cc4b701f144de0288277035e07c289ac69517c544ce84486aaa263014c1a783baa25f006401581d6a25b1a5c895c6d50df7206c37d880d901a1b32894c0610251422e348908aa24f02841935105a20a1d7a0dcc1b903761a32892c4cd2247182435d512189461e9c35786f98df2201288fc17f0a9944760878134a2371a4488450f3a1e61d7a88cc7fd0eab20443aa46f78ffe1bdc3b9832c8f3309f419646e98dd21e6423651178d360e8c26151158d420b4c35f51138f961be43ba832ea223061c197510f8a9244363d188110f8d442e0c1832ea2131b0c36b47578eae0cbc883c6f70ee5441640e8752a2070a9c85fc6cd217e1d5a880c72d0f4b20043d247b38f66207439450ff8d3a1b8287ec0bb068543ee3ad810b0e431be439050f98f761f343b250f78f4243d640e87b2a1e720743fd50f189861e843d5c81d0f5543be17682ef05420882876d0e70d1943ae39690e990021d5a873c02700521612872c1bf04ea0882871c273043d43861388220a1bf1aac86ec54909071ffc40087c888f311e40488482a1b7121c25050d9802a00a41ca50d7836606c417850d585da0bc403181b104e60882869c45d215d434618682eca19f142c0cd819902ce0cf2852c3572149433667485f319bd432e75883c71d454326079802703b91cde141873710121d3a863c08d012214ea862c1730a75430e04880a103310ede02983b68f031e0438dc7ef0e3517462e385d10d19430604b809d00591f5e36687d7217f200440950bd836606d434650bb80a6115c1db50b98d3a14e285bc0530d761a7c1df50b58d72136a859c461014942c6068849aa15f05a429d41a1811602640ce419b834202340cd50ad8d3a1afa855c09f033942a605c833b051d429e1378666a14b019422b8408a14705a42ab81988a7b01941a890a28a7314f40508538a14710a42278408a1431b34196880f10221dc237ac8130dee1d5c40786f50ffa41fa84fc6c707ea18f484ec4e321371b343d99099903a203284bc275044542560db821e8c471b1c31e83f50c45424e35685930ffa1f5640887d4a1231b1c322908f847a1d2e366874b0fe22052846c6c707ea13a2845c6ad0daa42263fd9087903a206a842c6950d5d420e06d8122a103124c24a802ca0ff1abc83ec671054941ee31f8b98a0f31b1c28d848d09c5) (ReplayFast.packedGroup 6 0x3a415392e325d14bb607492e8a5d70fd427152e98912128a423d2e901ca03b442352e9905e03a443e52e789464b9615392e38eba1ea240ac05f0042004c0308815029d4b86009802303ad4b7e2e2868ca5bb1fcc3ec85909e77017c03180611daa3e040998f3aa5b71f9431052d9849e4b5e04a8089051d4926009802303b9250e92486209283250c8f48940a5ab1b243e652d38bfe22da968c29522054b3e28e84e4a59b1be425152cb812a02241465255a4aa1f42964d27f09413bbe0988eee9e3f3d7c7d581311e3d4b1e13881b703e14b1613592bc84731d543e68239055544b6361863f0c9244b2961c1bd037e1a32960d0790a361ed495fc7c70a994af60d781f0a577023423f52b9817a11fa834c0b906760a227e7d0690a8e3f3a95bc16d05ce048295ac6970da94ace05c92b182d20292957c45f07794ab6134828ca55709a4121915f8362087a3c9c81b0ff51e262b685968e0b457c272420d8f26003a006c22d0019044602080f8801b01ac3829176800f112430e82610156106403686fd0e7e1de41fc83fb000e00343c4811104194aa63e5880ea54f036489452a58ee20cba951c0450b420772950c04500594a7e2be929d8d4e1a321cec45707394a6e310929985ea080c17542918cda1b4a040c0b501010a2e148808f05154a5e8748772a52b0c1c14d82eaa527421c36952918ad6164a947c48709454a1e2439286a51b148436b928b8a9a4a263e58822a50f1b5c25187a5104103de07e801501ed4a1605b847e873b0d5c1dc4393872600641ce5283807e10bc940c351072949fe3d3880ea4fb14742a652378c7648da93dc7a30faa164433c84a0a4f30dd421352778a4e13aa93ac2fb05bd49ce290854ca4e31fcc3f28624a4df1a1c2d285a3008a0d4c1ca526d871a16a23b1c76321d2456a935c21905e149a62ba8630a4cf0bd417652658e5e203a931c7a30a421f1c2a45261870e168a92fc5790059497628e84e6a4b7016402e922524b3122492bc7b724ab1e9425152538d221aba928c7fd0d5d493e2bc8577005949368b5832ea49703b409c52498fca1fca923c2f5065d49163af8728a487086431952418d9a19ac357523f901a0a543af82e0a47b0864175523b8f2e1ee291cc29505c148de02e805b244d48d637186e105d609d42308662a46745a4357523180b2015c917c183026d48b68bf922b8f6e48a63ff86aea44f15b43125225891213a23c4c05d08921e22911c05f01660292910c01503ad487e1a783d5076d451e01f807e860b0b6418247818082077237fc6ff0ef9111e0b480bb228d040e02484bf088e1e04081521b80620124053921b0202487638a86fca43704cc03552198af618c290bcf2f0b763c9a715ce2b014e371290ac5030a1a048c00a807ea42705ac0698120a42313ec84146658af61992907c0ab006a1084037520d82e2041a905c3e5101546fe2c191be8bbb137429d45d78bae17743465209877e0faa903c6a50dbd0d6e15882bd06b30d6c1ac868c886b00ec21a520584da0cd48ff520386aa0e52900c48909c547fe05e828ea3fb15d42d151fb813e065a8fcc29b05e10c2e18580a4a16705d485951f78cce19948fac57b0c6d47ce1a383a8a3e3041c01483b6a3df0b14160868ca3db11741df50b384f642ca8f5c45d077947a62ba8636a3cf05c440951e588ba0eda8f1c29505b5478687a87c50a91477e2868394a3bb00ac0ee51db88a20eda8ecc7710659475e2e683be886b02dc0a6843500fd47561a783b6a3a700ac1cb51d184f6199a8e7d0d703ad47362818540a3970d3c1df51c9a17a077a8e3c45f069e0ee28e2c50f032d470e22883bea2a31f5c2cb514b804e077a8a4c2b70d19451605d8198a277142c0cd428384aa0a0a867c6cd21931ddc197508b8a1a06721aac35506a61a3240ec25504560a0e0d2828304111bee37d86d29033203c40bc7cb0a91205628980f89027032c083481187821362405c6b90c211da68a48768859f020428a807c858f0b1c34282ce8e0f015c38341e9809607a2404c6c32295081e02d8206888f111c8a248018a26433a3fcc041219104060a981008fef1b248a847f18082075a3f5c6c32115189e36286268c4b1b1431246218d8a188230fc6c50c3d13ae36384ea89cf1b1c27344e38d8e138a089c0590225079e02581e680df015c037420980b6082208ac05902290eae02683aa80d7015c03543f980ba0fe21d4c04d07510eb602683ac83d7012c0f541038092040a1fbc05d07ed0fee02e83fa80db015c036420d80b60832369c6c30da50b6e36482da89d31b1c27444e58d8e1392170c6c905c10b7e36482de85bb1b2416e46d58d861b5236cc6c30db1082e02d820a8fc320043f047af90021eba3c2c8010f091c7e400871e8f9b20443fb479590221e523a3c8110e8d1cae408872a8ddb1fe43764789901244ea3bcc8090f111dde3bc87768ecf1de43b3475d8ef21d723a6c7790e991cc63bc87308e471de439147cb8f9a1f2a3ddc7cd0f751ec63e687b08f4f1f343d347878f9a1e1a397c7cd0e5d1f963f887ea8fc71fc43f147978fe21e5a3ecc7f10fb11bc640e86f08edb20743f245718eda15c23cfc76d0f3d1bae40586ea8d9b2064366480f902e1b323fbc80f0d991fce40a86cc8fa3204c366467f8fee19fa378c7f30cfd15c63e88570801f)) (q (ReplayFast.packedGroup 6 0x441e18e4d1cfe0e6445a85a1051e4d4a46ac85926e220c435986b9268e02640458051009e006c008819f26d6037c16382cd01f20bd414d84cd11aa240c48a89198eae456a457c0531bd60f1c6f048798f464afa418c83101324d1c0458859033e4dc404e804f003600444578e051be214ec48a84cd01f221e46e648af906202649a3808b10b2067c9b8809d115e38c480785411c66014c71480511c4216cc02789190036004449784cd12b603e40748dd0915f20c49a3808b10b24dc404d80510036004448a8109099a03e46f58dd5115e07dc1478dd8906302649a388590a9602740298051009e4de48078541106224662f585ed0d121b7416848a180a6013c70383c71bf920c604c808b033e228441888af270120c604c808b033e4e040c388311232269a9c0c0531c660f1c714491980a64e02450c0531142242448c93818bf60e8c753537f8d3a1af29bec0531bc20f0c6ef5347a6e24dec35c9347013a02642a08e8890f3142443c537b8d420b4c35e537980a64dde75283c71d794dd607484a6a6e703a46f35371a22a216404c808b033e38bc4d5818712394dbe0f98e78a6db4be4152454b90b202649b6808b033e152c9b993710136022c7588e2f26de22bc75c81f7051e39e29b9d36d0132022c0cf854b0136004400e81dd26e2390c7588e2f115e07cc8ff8e78a6e3014472c536d85a64db29b7c09d01164dba807c09d0132403a9b7c60b09014db62a5809d0132410c35f900f8d3a15022a5c09d0132152c2a0900ea6d738946ed804f26d304246fc53659c0204246f253638036004407c506385a6067a807d00f26923aca830c04f1c0a38c40848de8915f22bc0c388a0a01f02642a5809d0a824d8c9ad854b013202742a0804f1c0a152c42c84cd05a6026404e85410116006c008819f1c62042407c8de8a01b41848068fff0b5e403a830d36520c216c483153658b6616ec83b53638d720f948205293a5261f12332c5eb0cca17b29adc6a10d794d5e3bb8824934707cc73d492d8eaa0a9a48ac92d107e061c481483192e6061c484454ba6ae1ae42a582d3106122ae2d98dd4914f14540cc48318d3a02740458831122a22ac4538481134620fa9acc5130a2a0e524d1c05300a23a8475a8e570b66180442b935110a9229e0298051030e24b49a48ea11d6a229c72b48ab813a022c481848100a601447508eb51156395a48ac0990116067c04e84811c5922ae2d9860112324d4448a48a78b6618044d39351134520c604c808b033e20c445788a1030e4d24716454ba6ae1ae4266935907be152c41888ab115e229c16988a1030e153c3e387a32689255671081f71c45241604d808b051d152e34e82d30a95237e28481988f9f0c341a0454b8036004407c80990116067c9ae935b1ba21f3c2a5936312091f3e46f80e91065152e00d801101f237442a589550a9e1f1c3e787550eee456419981f91c65152e074884f26ca152a9b3c5090a754d6e9ad89ab26c6061c419854926cb1f1c3aa9159038607342d58854a6c7242441c88cf26c303a49a2935fa5c6456a9aec051009e0c7414d82d0a6b302640458053003600441f5836305a6067c07c8e2d26b24d6e4218955030e24129acd35b26b2213a9add3591092121c88784a0a6b303a46f253578d3a1af49ab83e51d094d5e269809d0132022c240904126ab141429d53539c7607cc737535180a601449a7c5730bd54d360298e80a697004400e81dca69302740458480a68f01440278313058d4d16074928ea687089c9a0c29b05d94cfe0b58106a67b006400f80250056420425d47278ef61e32381c45f077109560508091033d0456329857b0bc9044e21780c386a21022035c0c302620452006c6a50dc1002627d912880030b64116806b02260004004800c80d71c9c39287450e06081c001806a801b0954006533b816604fc03e533986be1a3299bd24d0d614cce22d862906be102a998c6952662140c69153318d261a5469b866f266e0bd418e8c312662146436e93330af619c433792190c660fcc10184e321f20b6a998c68f0dbe191c3288d3b266219ac33683f50c7a1fcc3f2861ea66f1a54337868f0d2634dc37186e10a32194499953358fca1ee2999cd3b213e4cc62868cbea65f041c168532da65a28040748af2a65b03940768a5490f3039407488788f6701440f88023014904de3d98136a6571a8c36f45fd8c8217f28e1c3ed23860fc2994c6a10c1e1aea993c67b05514c96337867125cd4c8e35283130dc517f61b785fd0b214c3e2b9930ea50316942d1804525014c862ba82130c654c7e28e84e2a63b01ec127531b86fe0e2c01651ad802a46b298cc643039209fc1205317807e02128fac06500c647d298ac69f0d794c4e3e6867509454c46073928ea61f181c2d1530d84663bfa985c34b0e714c26954854c8cff19fc983c7a709414c161fa9078928319144a053038a761b9279ec6470da93b1e7a68f3d025e3b1a980c7fd0eaa456a462c06500c6231297fc2a711931d7440386ae918b190431e88c523d2232297ec05f00c6093a97dc59325f31f643ac4ec39e8a04bc76152f78a06066297ad0bf22b14bce3fe8f498eaa4562458c1c7039e22c279dc56d0b253b160318f3b1d8a04bc0988f489d8b3cec02f80631d8a04b4773494180ca018c31f864312814bc61fa861ea5df) (q (ReplayFast.packedGroup 6 0x22bc00545598da642243574433801622bc023818909660f0400f8011072a0264045850d0a2a136c0cc86b927010e8637b86b0868f4aa42a8426389fa048a0d6d0630e11057e24d868c814f04cc0968ede808f05242ac804707422122023c5590016057c71781890292209c0a980511cb203041e0809b0116011c0808717035a1c3405780a7015a3ac46e48e7908663a6c1a3803920c639ac122828c835b014472c825704c639e46cd8e8e82bf0f040a481ad1d620f0c74d8ea1031205240d68eb1001603042ac843f02be1ccc04c808b033a1c6445380470e1a05640a08e18914f014472c809b04ae42a473c473388d2119c845893c8e33015c02c8dc9027e38620afc0511cb2011c19d83371cf23a3c12b80b102be209c38641ad8ab205241e0809d011606b4240470b8f961dd20d6c55d035a3ada2acc14900160f040848e2f0ab23a6c1e18eb10ac64d222acc00b021238bc1e080990116007c008855926b2066236dc6830d160b422acc3c11d410626743804f1bf2002c06f818926d605241e0809901161b6c2ac84bf1d12156c0cf934709b11b6e00580df03124dac0a483c11cfe0f0c2de8e848ab3062400580df0782156475088308ab30f0400f80110db6156489c46db8312002c06f936b0326039443f45598312002c06f936b0132022c4534189809e37e40a481ad031205242ac8e85078e3a1c0288e4d00a6013c744855b11aa152c4d882c705ea23244db86dd0db63a3416685bb0d1217bc4d341898ab23a140a4843f0016013c6fc80471c4a209c05789030e32013c6fc815300a23934023801b0e661c2c0c4826304ba04ac0968e7d2196398a2acc3c1013a022c240804f1bf205244248e87097e15647444433813a022c21951df85ea0b1a845c0990116145484547198e320402481c545120544e625983949207151c481406d826601b2831c05b03521baa036c0a700d9052602981491d453a8600f80110a16477a0a4c0530292002c0278dfd10b204242b08e28915f042442c414980a6002c0a48e80909f213c2a389aa909f240c4d5414980a6013c6fe83c10132022c75184d90a964d24750814920c638a20a4c1090a8e213a005c3c1013a022c45784810016014c0a48e959d0239fc1e18e848293002c0a480531bd3130474a8ea107923a9a260cde91d3e0f0c75a4149829222bc26050cba56e3842457c00b0292006c008855f0a16143c07a88aea16b013c6fd83c31c0137a61e39386915f4df46f246f3846601ba2dec5652691130635c8810885f15cc2d141ad897e21220d5c50d0901002e0a483c10022007c0d58395096e06b4005804f115d09966ea85bb1bd906ae0a4801b002244e428681ab0782027404593888357002c0d6844b0b7a05241e083c71bd609941c681ab0a8a42d20d5c42f0356013c6e681610826011c23780ab086e36ba237c6f308dd10be02b805d1b5e10bc6f14265835a16f41e38deb02921ae413241ad898206b26e3c4b32169366e19a8904898313040a449c38df21ac2414c75d055516f60a484b326c6376a0a4c01b00220524287850b01f6379a0a4cde70782052404e808b26e211ea0a4c00b1bce16f44e188290132022c0a449c380360044287850b01e925ce3559119054d22be6e684bf12f920a60278e2f1d62380c2a384bf12e516f60298ea2875b432c75c400b8b7a0eb4005805310523a8c1e08eb1078622bc74d48c98f264582457c01f002212e48ef4829875a16f42aa8eb68fa71a7435d45bd875a157c00585bd0fa63acc1e184c11d391f4e2a983ac8e373aac20e8dc68e1f046c9a046ef8d4a4d722dec053075a154c75245b99192456a260c4b726c50eb69c289aa84cb0f0430941eb8ce20a9a005c00b035b014c6f040c987824d22063c50f0245002e6f483c10016152c26c8de6801701446ea804f1b9a376c04e8047271a37440a98de70ab237949be88af087e0f1c1e180af0d72002c1d184bd0982031c0d580c900ae017402c8daf1bc6373c27e8112835701446ea809b0116098c12b8ddd0ed63762064c1530e1e1bbc0f540c79bce376c35c8d9b00a237540d181ad018e374c3e987fb0b42165435589c2818f06b40d586f08017366c0288dd5009e37340238829130609949c582630e161c6c3bf800b018e03241d685bd0b724e3a9c5d38b1bd909962dd82650e161dfc1d6800b0e354e3e35586f10ff54e362ad8de6a71737743f586dd13114e262408de4a70b15149c25387878a3a629c2c54b12060f0404e808b0902136475853838ada18ec2c953798ae616929b8c01b0022144428a80fa9347268c72e4f858c261844775c5730b5117b63aa82aa8bd317b434085e89db73b6c7c281311dd53b6e099812d1db54d4e37c90da829305240cc534d8d221b4a4a3c4010c61240e02988d512063a8a46ac54b078e0f0c4f086b10ffa1e8c46a895f21b625f246ad34d0a9611944a383c30782235474d838d0c254d361e383c31d723a7c25983c71d720f042a584d0a6030bec88d52bf86960fda807c7fd1c131d541524db5839a45626d9d3010d6124be48a8dd11b5e04bc6e74915922a36d40988e08922b04cc0968db292070f0446ac54b09b120c604c808b033e4daa2a5c0990116152c9b8934710621ae446a8903033e24541e18e7f096e4dac42c49158d724d32481d34d0782026c0458051003e) (ReplayFast.packedGroup 6 0x357c6038d970d8e190c0e786f4a0fb1d7483e54758c820dd496454738d2648caa38c6490d2e1b4aa37c489259151b62938d28a8d703a4917546984060942a33c10d05dd51960e79412a5cb4b94253546385364a5418386a105a620441645461839a2d12a2fc5210da551761d185f70d5e200c3f185bea4bf16ac2d2838f24bd516e17a8798a8b34be415554578bfe2dcaa2ac187068d514e3bb9106a8a31c7c085544f89fe1a32a22d445101d513607489f6a8974a5c155544990223a82a23d3db055151163d39344a8874b949a25441821a04d2391c7a90e46042aa1ec69d0dbd2f4e3628bbb287a2f4aa1fc03d010950f631e943aa6730d7499c482990521b32a1dc7f30fca33525e1c63b178533562b786490c3d2fe614d830705d92f165fc86430c822f125fccbf90c8a33525e1c63f0c7a2f0aa1cc0ed245d50de01e807ea86b060c86753dd8fb61f743ae87a7286a0aa2917d32527b90cc6398877703060bc4175810d05ea48bc198806704fa093aa1ac67d094950ce31e863b19b150c605b807ea85f070c152542d8d0a4342a15c06704a550a60e68b6ca84f1d6c3ae87a70d9a19d42525425863a508e35286e2a67f4cfc25248798a4221e49475421a4fe129aa0fc29b253d50762909308a0c7418c371541b8536506618d82eaa82f0bc4a0ac2eb02da048aa09c6c50ada18eca08c7d70b25503e076925a94df060c0be8a6ea81b4ef43575119a2321ac2a05d3bd0d55502629384e2a80f1a642938808946728cc56554058cde4422502c1831409120e2a684830d5510460148410a807148468f52298d2248a2a00c9e7135614844be4f859f0a16aa9ffc269044d4ff60138029044e028c20853e5813e02849f2470b8e160cca9fdc029003203e223ac475014946268c486aea2cb03a48b252278c76489a9fcc67d05494fd618e93f4a71f1b142b78693271d4fde07693f0a7eb1a943735105a20a478a968c6c925a143ce17d916121e6478a9f9c7a70fb54fc68ad911922c14fbe22d827527c94fb699a84e8a267203493890f522654fae35185eea7d30d7c1a885a2a7cf06fc0d885a4a7cb089c0158410a4571a4491593baa7c70e1498753e185964f7e0b580d302454f7635793478ffa1d543d19346a7b719f425153d981761202807d00f0d614f5e17a86d4a7ab1ff435841eb8f9a1f443fe90e903d61aaa9e9d0791a854f4617a810d05d94f1e3028573278d4f3e0c1813a885f181421753cda4fe12929e5c29305d94f2635c8e24a78f1a7c2f253c58c9232929e1c6491ad94f063248d0ca77f03b40748a08a77b17b43fe53bb89124c7a87bc489244a43dc25049f581da03a44fa53b98a3a23229dbc1cd173546ae2ff91aaa76b0ccc8b586aaa243121c89053b38a9e43d43e253b1a1d21eda9d7c01903b94eb60b18340a7570a1c12953a9813e067a9d3c4830d611e4e3c986aea74b15bc3248626a7470bec61853a181da4a3a9cfc5ef0bce18241db539d813600b2890c0ed22414e6e1c285a8a2431a548905399871e4e5e0ea85a8a72b2cb40768d18a72743a4153539182c602929c6c5b3104d49c63629270a7171b0c3e687fd22c14e26134828ea70f1ff43554a3382fe28ca9c2c0ed2703129c9bed2e3055524a60058928a6e3060c09a4271836e09c411353638d3a1b8a9aec18318fd4d66593863b16414d4631d8d68a69318ec682534789464cfe33e82a6a47f1b2491f52b78d864aa63489232a2d345a435852778d2a48ca0b0c6c52465000612c800082070584081430584be0c123c4c68905d91bce31d87888867058c219403380661bca90ac50f2429197e2469276840f097c103426382de197a03ec16f04c501b605a807c806300c4036521181a64cfa080c049020100260b780088193172406448c58c8a231289cc16f2421439631590e4a12b09c484a51338cf213a2870c05900b648e2865c461216b09d4052508b85ce0d02844c6c30d8e267a831c68505d53e2e0e7823e8df31be48424eefa1ea13a276fc6050d7a0acc2f34ea185360b22713c4cb0d7d386634c86d29bf30c343704dcb862600326e3c027002a07726cdc40923d12ac62ba85a4951b0a9433e84a093631a2c16649a788b609d4316866292b7010407d478986ea1e2249ec93d1afe1904671493d8c7a18ec66b40a7814e3bbc7c549038d361a5434c8d9091ab29ec526837514b522be35385730bc9229e7198dcb1c0e486c6f548a181da4a1a004c0db0011213e2bf802c904f1a4489986d2902306dc8704717886211e2330c0db09fe44a232fc45909fa14fa2dec58107fe18c2260c4c1038e073455844c1951a073c54d443382824bdc09141898cbe028c33041498432092a064c6810d0e06e413581f080fb091401f807c808f19042c8400b8016011c0278e02808f013c005818902920f0402380c91be216f485a8e011b8e2282064c00b009e011c064884f1c01011e2af83c10292002c75090b4801710cc023800b0312052442c810909821c5a399c3c31d65130626083c10a16135a38bc81109830f0435c84c108c616f438b83c51c4d1c6624284a08867011c0c484330d720f0426b84b3008d1c2624484a0886710cc02381890292002c3848859078212cc00f801107321c649a886b709ad1c6602887170e3216cc72b85bd1c411c66074895a8e2f3ad42de8e328e13)))) (q (q (ReplayFast.packedGroup 6 0x144c68994e12a830434aa087430a260a6ca52948729d3009c015849aa9c3537c40787bb1b2a4b3c6ad54db8e862f06a708bc121de046ca74544381d2510a5e0d4e10a2a2f046b886c50d9a1d34a6d551f863a52b2a6dcc7117ea2e240e3827f29b608f2a70cd790a2a35c4284851329c233faa85c29b0d425294015950aa9c3352c667848929c2427aa7dd4711ad94c4e217837f093546ce0488540a1df0c3487751778d861b146cb50d58a921f1c3d193129ab31f3440f86d899ef0db486d47438a121d0a5e4c6c50f991d0e28a874317923582679cc0505360bb417a91090ce233dc1524bc9979246cc6794cf7838e2e6a5e4ccf32a3e2f24407946f06c61eec6bb9557021a0a6c86a4cf38a26547c5e4880f0f76340468a8cb707ea33da3a1c51519e63562376c1a50dda1d0c8bb4d59a4e253ec6ac831d29b2080c6ad86c5101a48cc3b6866d0c42191c0064d59a9f6537c6ac94d18cde48ca6acd4fb29be1f443ff90e925920d8caac955d0ce21a4c6ac857329a15576a6f9232aab353ec95b554d83625462938c51319f933ce28a8cf324e246ccaa654d18d62534415253f58ae6169a8d9c6c729ba0434a65880f0f76556428c91b327e95536aa694cb2ab9558620f8548aabb0a6c24486c7101e51bc3dd836321aa0434967917f211a34faaa6d4cb05361b1c407946f0f760d8c86a810d259e45fc6615271a4e235c45e084890d8e203c3dd8ccf211a51fe08694dca5371464371527185361b1c5e0880f0f7651fc244929b07ea423408682f1040649c433687d10ffe1aac2f8954ca5374adc669512da25a19242b7929aa8ff35d45e092b699e75594679947eaa9f0d8c2d54cf3aac2144caae86c729ba53640868203101e1eec8bf954f19e551feab295610a265574363956707ea5264a3f556785361b1c68b86910a3a203c40487bb05ea0bb4086917f19e555962898cb4aac7061c19955618a2633faaafc269068153460e194d0a1bb4374357555daaba191431e8bd4aabb32cc31f8bbaaab7426caac50d5aa8243542d44a4381d2290aaacc48909c9555e967922519da0fd46cb555589124232aa9c01700560e52aa8c6c70d8a3522aa7c3f522655536aa090d50b494a762b9929ca4570fd491554df8d8a537aaa5d2410eba552615286770ce248ca967c489259d2f06aa4863d0c7e2f02aa4cccd0c8a2fcaaa3c677054953f6a7e87ccaa8b344c31f8bd6aa87128483fc7a90f4e1d74402907e99f71b1c3628cfaaa831a242bc94a4aa7f09fc196553d801620faa9dc02701f1542e013849b2a1554e6a9282eaaa6f148428e8d22aa6b041c16354e98d3a0c34a8890ff08c214ec04994e8a3c345fc28d91e0aa671034a98c45908b650f2a97c2ed05de018ca92552d80c2018c177552b88c242baa94c0890126067c40a54a7a9ba0464a6e94a7022e041aa93c00b1261549615082a30059548e2bc81c0a1df0bbc17680630d0a43baa16d42d2a215486363880d21ea45fc2748c5707ea318aa8fc6c70d8a3572a8ec51b213d546e1fa9504a483201c920551984d20882a74c16f29d143be18690ef05de545e13a86e0a94f0a6c18e86a5294e0b42a8ac0a30a754fd614d93f5063a1a94a89c2eb21ca1a328d9c31d2365544618686e2aa1f203487a908caa1b0fd4a4c550b854215e43465509aa1218f431f8bcaaa13301c3228ce6aa0f365431f8c0aaa0b146c8f09078a997532c31e863f178d540e2328ca6aa0311945dc54ff8ade192494d92b4a9fb356c31f8bea979353f431e863f179153f6602864519c9519e1019466a9f7532c31e8cc6a9f306441a054f785260a92a7ac68309561aeaa79c30705364cbaa78c1c7054938662938e18a9df18fc5fa54ed8bd6179ca75c45f076d53a604f817521dd539e17a94aca9331b1440690f50fe61f9428e925d263e043433c866f0c4a20241019498a9cb148441353d3a7a6358aa71d0bd03ad50262469408a95b1a8414d94aca9c3149c69554df8d861b1c6af54dd85360c7417654db8406536614d831d05d551be363946ea9af1f34a6ac7710665534e0c194b302753d5e0cd8f56a9a317c42d354ad85da0bac08b8119295904e6a598138a8934a541839448a99f148488f54cd84660aaaa65cce30c8a300aa64c51d0a3634faa63c7af0f6d53166bf864318054e4e9c9866b0cee4bfaa61c2c305e553068b08e09a1261ff433d8e08a97f19c49b654bd8f7652ee320880ea9734ef435854b782fe04d2a5ac1cd055552ce396873121d21b3433b82a6a9634be494854038a3a500a59ec1cf039a2cf2993d0e9264d52be28e9470a95b204499754ab8d4e15fc3464b43839e07345a154a98a4e147469654a790220baaa4ec6870d065272a52c2f105da09cc11054a388ca1522a50c6910d2a349aa4fc6930d2a34e2a4ec1ef0bdd526e1019270a9330bd417754978142048a9dac1832769525634482eaa72748cc3e886712725524e357949183864ef2a47c21504a152360e38b84a9170a6c18c82eaa91314743db882124ba446e9e8911aa90f0a6ca42c6a10d192f362468bcc8def1bdc3555483a1ba458267bd07919ed520614d82f2a8ff203c3dd907919f144f62468cf699ab335489e9470a60f4c1c3ed547d8a1e048c178547b8912121c6924b33839e073459950f786ea43daa3cc0e9094551de074940c8deb) (q (ReplayFast.packedGroup 6 0x32746388ccf19fe30ec1b682fb205145766bc8cad1a3633ac232915ca60b1474a7051c983864c146cc8d771ac231346c6851d22b21a5c8e453d3809e026419382c6a7971a5466153c385aa54d299ac6ab22c2527a69cc6931a714c166ae86ab0ffa1d548ac8c391862313c2938826a517094412580730dd148a60fb8e4ca3931d4c3ae9087100e1b4c3558d98a27b14242ba82190c6618dc22d851508120d7489e515d86da413a89ec2190536536494f91d105d50c2e184830aa237145420445fd8ada17f26aec6910d2a350a6a8c1cf298134c62b6861e9a071a9c2f34cf38d861b1468b4bd986ea2f62670c75d27f1321eaac880c98cf1a7c26791228e0b1a64293848d0e0a1b4a5fbc50f05210c86190811705d92f661b98c86979b12245e64743891244f2310c31f2a2e0baa148c291260a1d0c1488bd91a621d0c310829117b2360434a8bf70a0a5604a62923297ef1d0c310829117b23604a538d830d22340c69884870a420a6c2848c671aa12f663a194c517b21b1414892771a652fce30f933509cd213e362950e8b1b52fc2c942918a260a422bec57d109d0a462c68bf717e6073c3218291294e35d434894c10bfe2e1a5fbc58d0522529c31d8c0525162fda664c11b05d92f8e2938be897bb4574262458d97c616345ec87430d8e4bec5ee94c524ed2f8e5ec8c0517c5319e5f486ae980b18ec95b4be38b1a2f6431d86c7180a2f8ca6e810d245a2ce4606c1cd2a95301631d928a97c749dc5f14bed89122fa63fe87fb0f6a421c88d84e4810f02bc04347938d221e4a410c6d7245220822c6cbd90b1a1a44361850917da2fa431d923297db190c919458d8b1a1414a538d6297b3144c14846f5808a47222c6c291294e188428494df17b21bd431d858d25f62fba5eccbd91a2e515ca3242918c421d0c6c28621052235da270c6a729e50a4631093cb294e45dc2848291181a30145f6856d293213845f04291853618849e594a722ee4f0c40690f50d9a1d743e6881f0a120a446cb8d5d0a3a4b3c0868cf285231884a53917727964f0c406876d21ea1f3440f85091b3253fc9e985151992338414892cf18ce51943538647021a20442f885e7037e52929e9c1cf0de54f2e321863b18094f0e3108d18a60b1d0c6b452fb8c864a2a2c6d54b0f9a51bc2c693d4a517073caa5523b8236537211ec2030479426697184a498fb55643a94c6b899a326a631c37506e6321262ec2030c492f0697d87d2884748ec21146218c422f0262bc699091a149c3829108978b4d8cabd853a97874f0c6bc4b9d839e5182310d4630c41297e28d8d428f0f1e1c3ed474da5164422310c5090e8614543108bc32a3e537c52f8b9d28061d343e6950d103e3174698474d97861d3465d4b9d99b6360c5e28d3494bf355468f94030e9b1a64a7388088c431d0c28a951f0a12297c5e194df0c42315c5ce950d0d9a20343a690f518d60a6c633820316f62f740e78c6298d71f3440f8c5c973b537c40690f5173a301c9828be2973b537c40690f50d9a1d349e98d3f039e45fc086829b05e22e741018c6384fe08f262bcbc30c42315ca6f8bc30f9a207c63144e1901a43d43e6881f0d321b5c8bf8c7d09c1318e62e8cbe98af537c6354621a9be188462b8c632a1a2ed2631d50d0f9a1b344068c63103e1d7487a81cf0dae45fc17a810d29ee0bb262bc51d18b2315c2b68699091a2024a90909918fb0bd408693ca94bf1d0c28a951f0a12537c6348d6317861f3440f8771295a0bd436b911114bd31ae6618a4f0a3654ea633c51d05d60bc417a810d101219bc2724c5da9ce1b5a310cc5d18ce31ac5e28c7c852314743e68621103e0a42a33c0e927b71f4488187a527b5188628e87cd101a207c87a876d0db24b3c31082f528cd56260748828a98b531431f863b17f54a4e949854cab0f358c8bf8d42ab0b14742908a5ea6db19246004f3ba6da3ceaac1c6c70d8a356aac0c6c70d8a354296dc7f30ada4b6aabfd1112afb4a5c153557ba1fe11849b14361875e0d8223ac4590a7511c62388474aaf34cd430f55778be2164a97dc2a50be24beaa8ec7cd0ee2061c98492478a32491c9b14bc5891a54725e1cbc3178955d628d854caae70d641df46f38d8a1f5c3795571a7620a9aab7c03b01f155b60749380aad7168c02281d6aad3182c3e9522d8d2a48b276fc5731dbd4c0e05182752605559e230853aaacb146c53151c389aa470aa29c18728a61b32aaec4590819556687a84e4aa77061c9845263a4c6436aa85c0172a7553861b68465221f443c38454db8f6e1e943844cc58d8e1b146624bd388ca32223a1c7432a3e2f4aa2ac51905ea4d8a989c46528a92f4e2848bd32626536a9e9c3f527a5536ea7094db0e861454a855557a636168aa85d4df2996144c406876d101e1eec3e6881f0536542c08695571ac653fc6ab5557aaaa526428e92cf07ea51c46585555a2fe330caaa8cf8a85f0a4ca1753138e8615cc28994870a2a542c08c93130ae6521c289926eaa832044896c2b305d52f4e28485130a2a555c3a1860529b60a6caa086c52996203c3dd8bd3225a33acaaa8d62a25b55645ec4bd38d8a203c3dd8bd3225a55725e9d55917a62eec1fa8bceaabb4b3c5f5512d8d8a20343b6880f0f7644b49678d56aab3346c362880d0eda44b468655578a12538628a94cb29b6) (ReplayFast.packedGroup 6 0x2124aee89098036004426680f89093249442489251306152c43f89ab121203a44f3894e921324944c1854b12de26ac04c808b126a0b4c484819f030e374249ac099011626da492c99d131221fc04e80990a8226ac045892513da4dac83085130331249604c89ab0116152c4b785212802067c4928187001624d46e884cd01d225a2a00c09901160b4c4db499d90fe26ac00d801101f226744f689e7899a57724cec54b13c126264d5885f2bb6152a43fc09d013215044d589e7133a262404e80990a82022c0278eb712de2124a9d8199025621fa4cec5211d6d262600d801101f214144b7809d0132150475b482ba6ae410a0d0c6a513120684a00809d013215042a5882b1356022c42f819f030e0b547e3482b9356248c2a5869d124a148448441a1933a0684352896e83431aa44c4804f00360044282850901f6068441584d52a7520ae4159439108521fe284887e891f030424784c4933b267404c89890d52014400d879305ea4f0a4cec989011602640cf89ab013a1a94492854110c226560c38e3093131a3c4d595d928021a94af2899513122674430848d210a48b43fe87fb100a04343aa87ab0f9613142a6810917f2456c47f4995abca50044d595d912fa21643c9855904ce0ca43478995210a20143e5911f0ff61eac3fe8755091a48b42a684c501fe04248ad8302abcf0fcc31855e58a0a027404c86a50a825004aec86a909aa3adaaf1c10f22fd57860298ea50b763afaa00c6a528010b7614a82dcabbf121c261538d8b764e329b5c9ab13da027404c854112ca006c008885f01f213540748f6c936f237c9b5496f935626dc290851d12dd57760058934abb721842908848abb31a844f049359256148449a49ed93da14844c147d78fae011aaebc0ed094d57560848e32aba7014402795d18d121a0416655cf8d920a543784e4d9c9a16ec74052cda59a1aaaac9c7a321b552569218219292953561c3930ea99b1784a56430582b60c12698c63b1a614fbe31693ee806702a40194edf8d86564a386c0490e1908e634f8ede846f5334365823704725352a66c7cd0fa21dc487494cd06654a262a49289221157361438285014903d602190d901e9572e34e86df04f64d8aae4c0e522b5571e86c93f8ab8b143c07b55c38d46197437055c181da456aadfd11d21d743ac8ad55bd8dc209d431082ef01b2048aaddd24d0d5556e614a92ff81ca4bfa959c26f256556de18b8315014955f6abe9042ab6b060c2a655b39b2618f467455b184a609441428226ab5f4a54183824306814eae03993aaab5b00fc021814ea2a7023c8a955ab8c6642542f755a9ab160a32212c06100be02240498424ab4f0a5417d8756ab4b1a0c34280dcab4715dc1c185a2800302a400055a18b5616942bb8394a73b02549ce4df7821237daacfc6890d020b2a2efc5df0d19567635385ea892b124424a9128ab3715e40e985a4ab334f9c1135597811e4ea269cc02d023254ba481c9031a71536e2908818a777536c9dd42bd857a1a329b4ce2526d2376aac7c2952b1d56560b7814e8397072c8ac55938d921b1462555918c8a18fc60d4c598c8a18fc62c55598406478a986c16729c2067a809c06100c60bc2808c2fb2a7d3f66808930d1fb13f7603295589e1305d41764ef59dea404c78a822f1fc93bd677a822b04663c2277acef5045a3f72ac7c2fb05b90a260448095051156361348222ab1709a41378632a98315d42d294c12b0b01142d141b38d1206ccab5558182da44a2910c027244155661a8802caa77379ca9ace03021238baa90c273044d48361ae84089a9b0b3490682c8803f15d400f4d25a95234942908d4c8eaf1d5c152504584ee07c2821c2fb065d40ae81590430da24112a8fc6a7297e1a32a4cd4991c75545e0e3827f0475543e0e39158aa1b0b34a73c0d70d195386047808d064d53062ba863723161692a5fc29d297d4f4e028809b27a55266a4c8e6e803f007c31954bf853e00b223dc45308f552b613c81f0a94f408482582d91f6d15663488558a2e70bec884917305bd527e66983f51a9d52660f98e4c936f26dc4ce851b1311519634582c8a8c70bec16d4a67ab0a299c2938a60a8c329b4a2bc51b14c94fe602180f88db30bec16d91730db14f56656846519d54ec63509228a60b033c068868ca51703a443c5229853e0b228e4c167064d45769148e6ea093456417d9104884b067c0a74177a5e6458200fc575003e168c31b850906a2116c88d401fa51617c428785750c6e116c2d08425085e195498785cb0a1214e428a85750c6e1424204835d0d1a144c00f82ad2051007e89e85150aea18dc284840900520d74346801f00ca0fcc14985130a12070c0bb8249051e023405c9129029e037c15487530eba43d440386b11b3235843a194a909c505de289824f00e6051c0a580a502ee0ac4814c4d11d0d10962ba863708b6199c28785750c6e116c323808f04de09ec284931d08fe15d431b840906ba15d431b931d049e019c2d081c30be20fcc89e91c90d42182c34682930a2645748148425198e32d460e93bb27624562212d049054a1d643a98797210e43d49828465084a0db46158d0d05f64ad2982cc8927763262824cc5318c24c146345029993a31c46678cff187640a41b682fb0d7241228aecd79195a346c675915d06da119435c9030a053))) (q (ReplayFast.packedGroup 6 0x7a60f489e50be24dfc16985f11c620254044805f0026018c011806103ba0a3c12694810ed638dc73088b103f222720f4c1e90be24dfc4f241e98512279416985f100c607a446680611c1e16b415982b50bd237d436e8e2b818a040c73648cd8be238c404a80890026008c15985e90dba0a3ca1281dd0ed7017c031824d040b23344ee820511f107a62f887d31c560acc03180651cd2018470a85ad012a022402a85f11caa17a412e81a90dba3ab40ae844b03d207dc3b58e749c57019402f8dc5012602ac7158eab066e453a9b5cdbb1c6e08cc7304e318d4615ec7185353812e022401280130a061414283847f07360faa144c28913c94bae04b80930a850a2602f80950112004c03180230be24dec0ee8e3f05124ace147824c8513017c6e180631cce08bc144889d03f239ca94dc9c50bea22e2942c5ff039a4ef48b0527b8d8a487631e87cca3bf091413682f102da02928eed1d3042a54e28e9c02d023e54ba845d08b049d47462ba802904320a8c92191e905e2116c08f8408a347018c03291e8a3430e449cb514184320524878c25121bf02d403f50a785d21a32830c29901c20a9a82ac45b23a1400e320858c97e301148ee8398967b2cf4a468bf0954307345505001a2822dda7ffc67b05493fee08d8bf89d97190c7654ff984324a5258ecb1d01da3402528c9fd01da2942533ca6728c229da5f9c6a705a1188e5f983f50c4619e49f64bf38c7a0fd45f94fdd8af618ca7c1c1cd02ed3de69918d511b95102e9f4840a9e9f058c8d04f4182d2058ca164f3f85d244e4a894f09864a041a77cc2c9059a05c4a8681069d97073c2c64ec9a4f64e1a718c6510bc9382600b91d29bef00ec0424df18ca2372a11cc23921fd354623092b299cb1944a1e4c7388c2116490c4bdd82de3c2258bc6a30ca2179a4d1c9a31c89000e7fe90011ff2000c77c4ae1809201346fe418b8a8e062a56dc02b0046007400b953895a706bc3c04acd8d22190c6a84a398a3a4d324f6c6950a36437a4f3c4870d321b5c2908bdc818f140c06349d586920fe439383789393436c24390f092471234975490fa89e0bc203ec21905de0bac34480d900fa18da39bc9c9121e248a054c23301521cda4e4c133124526de34194649357062433184610dc5267613a8226932b11441de4989ab6e1b8a4c1c4cb0d7525f663293a31a8525be4b78ffb0b5e400a4b7c5b30b62415249ac9351d9125a67658f41025e3d4a49acf4f025e3cfa491cee9025a3b5a487c1311f0523ee47f88fb173d23fe47f8b8f0be62e5247fc5f90bfe35f247dcd850bea363215dc1f1057606e246fd30501e5233e85e878091774b0c10f489988b2030a446c4dd024521fe96190e290e31aa4309486b811a028423e4843802a210a430d1a32529217e0b7812090af37dc6ec485580b6016476a48498b3e077a421c029072d20e658b8a03030e2b32419cae115b6147456c480b8ae61eae30285a48f23115c1ab83be8ef31de46398a3902fe2b4a3bcc779163e05f453b4779830e060c504474584de4674853473f81924b142d4472387c6202a38ac44d088615222c6c7150cda163238ace090d55077e02281de8e2707bc0eb46fd8e46129a377c6470fd511260228fdc885710ac94243fb899e1aea105d35324a50826027952f01a600b2058cb9900df18f45b440078c823392002c21b04220a42001c61d04b6112420c8007045a001400183f904121d143c84007883208b430e825b01621124003806f0dfa1cfc3bc820b021e0fea2a5c06300be093444e41bf888a0d2c1d441018446087c0df8630806300c490e8100897b15d4319448f8f461e0a01bc03712f906868ad80efa5c64a3a04cc2f5253500de04c809d006e14ec28c854b097a0684045819f0e2a123c37780ee891f013c00d80112a76141407c41a1806e146404c809d0a7612f4389854b0dde03bc0d08051009e0c4c1688293091e23ec34a92ff0a1221aa247c6ef01de4d84247850512c9123e04c808b009e123c46f953481df217c07788328e2700dc28c854b0132027438a853a806f12f4991803710b226ac28d871302fe061c4388509121d1c5628284d48e2700dc0458099033e014c389808b0132067c0278df08e2712fc714448f8d2a16e2077c2950d921a5484287fd0eaa1e8c28291591086070c243927721b61f0c2c783630ad216a442a4037897a26ac04c808b009e152c424885f0d2a421499186ef0ffa1fec402819f107220cc3aa87ab0f9616e48ac95b5091e00dc75b84d5093a03bc38987151c62040470248498a9612f44d580990116215c99188491245215e34a89ab0132022c99186ef033e418406f85b9132a233a424c19f132912f625e81a110fe21244be89351356421440287cb0ff6421c3fe87550d5202640298051009e006c26a84d905aa53cc43085210dae156417a864705a21a242f78857223e144c4464861917623fc4ea9159039a53544e444bd834221fc424897d126a26ac34a86a9013a02642a080510036135416a94f3097a218447f8295113112f684287fb210e1a54028804f0d86148436b855905ea191c16882932bc2014c028804f1ffe3de42da84bd0de124d64d586950d520144027893509aa0b34149886111334bfc2898898926b42143fd908700a2013c8ef86d6924b15ec921484990fe26ac49289830a96) (q (ReplayFast.packedGroup 6 0x36f40998a02909f2554719484783ea391a3e0c82f0f8120f670f81f51c4120de244925709c520be417818702fe2a3a417cb5702fa2a623e0ca13141a060c4f8478d9bb21e346f547bf81b204823c6c1f71ba91dfe4d1878d0efe1e3471c478f96662d623c6c9a303f207d4725477f83ee38d23b5c645047d1c2e0c3870b0a991da61e490568e4b10b4277889883bf0e6401581de8dbb005c01583988c7318f44274619830644721e9c3d30b45159636486c511e908160be880f0e5e04d2053c0a712d1040e072939280070814001805f00c2037c0a786dc8007000c10285650c321d74403925313d6040c47c88150a0a2664010801300c203cc44a810f1b9d159642e946b12c5081610285650a22258a2b2c85d0aca266424480e909461ea43ae8619a2b6056447c42058c72024c04491c50c72064c30c82050dbb21740728894840b468c00980210c72064c079806300c21b745fc833b25fa08146eb46dd8026008431c819301e6376a30cc619138118e604980890aca18e40cc851311f221744cc872512c518e631c80930112067c02f80632a5a0ce412746398006024c0448199033e019403186dd0ed2404ca968291061a1a2417a863913d6191c361869122551da636e85650006024c0448199033e05e43b58769135d1dae36386c911d51da642e92b727264c2407485192646144c4b64725852a4bba36ec941118a2f1a30cd2d30005159604980890a124bda097c2d5059500961fa863d2af2138a001c9e50006025c01283bf012e009400183b70be24dec89281590aca024c044819f00be0184009802101f2053c42380650ed604bc30c91f5052a1da4476872511e904be0498089033e004c01080f900be01840a78847025e1b7414a88e711c6511441b412f80be01840a786c91b4636746d2812f10dd18668fa86188ed7243441e890726c2234a30cc05f00c2004c01080f9029e211c153875b0eaa1cbc3b887690c32214c476895726c225da3b4c82f110621f49b0886e8c3301940c18ec526e23d44197861905b223d2392c1831d8a18647a846dd812602240cf805f00c2004c01080f9029e211c8814665a4fe4a3a30ec69f0d7515960018097004a27941db8c67077d0fde87c84e8875747dc31a4305852a55f2103cec31e7107ee7728f7f02623d120f4c5f126f501ae222930a800707ec011809503e20fdc03591a3012e017c010801300c217c433189e50d42081c1fd89830d7603e44e880030aca053c1d581e8840f17c49bd8097012a468c331802303e2024c044805f0042004c031861d049e1454288819d03ae03ec1038305118d1876011809503e2025c044847f13a2000e00185411cbd000e031861d00ca25bc02f80610b6216bc0018f908c3b18742d885af1fe9187680d85b31fed15062d98ea88757017c030891511560eaa1fbc095011217c4147937b13c907ee0358095011201842f885732b3a078c1fb827d051e4dec5fc9379117223f40e181fb0a57459c8ac43f7a5fa004c01185f103ae4de2182c05f00c60184182852b0b66399c71f83f71bc114ae02f806300c2392471a8dd507ef08bc48a886887573b6c49a43059b8616cc6dc42899ce616cc725420780be018c9b582071b6e08ac6de4207845a08bc71c41e990ca223c2fd88748207018c030810280d7018c03081e900d6040e18e948080d707a4035828907564a6c2d785b30d9e025402f801300c6008c03085f126fe07c40ee8e351c9238346dc8e5f034a08bc0818e4f060a1da410341038d9e0ad436e8df30206396a1d5c0950026018c01180610be226ec4e988f326f6246c0f888b303ba07348ac8e0b1c6e38d43aa82d903ee47620f4c06b012a024c2f8815903d2274c4eb88f326f60c9c48d82fb012a004c01181f11166077472781f51c7907a60ac806b051217c42d981e90bea22e404a809300464dec19381f1117a227c3b58e4e83d302540498023138a2734478937b064e245c17d81f11c9d0566031806123f1040e0308e0d02b2019472a834b088a009400984bf09be14ac3e087bf0efe1e2c1d483f707820f1420983971ca101ae3538541075601ac2d6828900ca17c40f485e50af627740818ead097e2602081c0610cca187475f81031c39199603180611c56383a0f4c1e90cc9150644e82f503d2019403085f10a0a140c2a085010a121a0c34385eb05661af44f789851366259c45088968a8307a428185408ccb025c04a806500c647da035c1e9012e024c03591cd075707a4975406b80d622740f48097012a17c435382c30cc901ae2d6828900ca017c012801300c217c46f78db11c0a37fc26f844b02ba0d2c45283f70f1a1e3c3bf8725075601ac1e083c51b9a380c6fd84b70731229670280651bfe01846f784df00be36c401280130826106420e8e011bf622941cb9353133522960328dff00be36c404b8089004a004c209841d1bf60e5c633847e913b07a444e89e48a83025c049854082070314081489d80c2018ca4085f126f6024c04480130046077444e88b10ed623c444f883711a618040e688d918ce23b40cf81871c3d1dae009802303ba018c03082fb122e1dac45248b18026008c0ee806300c2273448088bd0ed707343b5489d8026008c0ee806300be36fc7328e3d045e227471e8095011207e41478e70913b0254044828f0a951dae70582d91c6d) (ReplayFast.packedGroup 6 0x4f609e836490ab015c42a412982d604a2724c31f2b79391e36391329c7f0a7ca864e3d8c763cea379c6410de538e634a945c9c6f1a7c9cf4e358c863e2a715c3152605326e281947c92071a444814c97853a52aa647cc8f1936148464b4acf8c6218dc22f90b4937702cc8a344fd89fa26ea48ac16f019a051448a49b18d0626c251ac6810d1206b2502ca0502fe061c5674a05940a28d2710c3751d91387e9d3911e898f203ca3787bb098e138a70ec521251138368b190849c170fc48e583ee9c0b182498a4e01830e15326ffc1ef038137ee34c82fb22ea4d5c8844df58d4a537414d831d27c137be0878c869baf039c9664dcf82fa42146e6d16b2085370e302937a9b7f06d42ce87809b7b03b409a4db99b1a19246c94db788aa1202054c1f3015136c62b786490b811d2e0ab815511910906034874b0481368e32892189b2f1a941648f090599362e2bd857f044d360e31b86311abf09d4333474180b61d026a7c091011e177c3334ccba442256a661c0b9033d32a610e81c098d75164948427785960b3413b890c98c7132c36047e18fc21b8a625c30d0fc2544261ec1cd171b1fcc36687d90eba3ffc2c94ac78ad219b479e863295174bcc9294a81904a4422532c2fb0dad295e6318c8906de32d2522c3e508f126d607280e9158d219635185310cb61b7a40cc3850b5517ce2f9869322991f8619f833d1aa21b823c3ce9908323a5a3c2c04327f60e623bcc067045a3f6230fc359076d164604791fa8a9f009c015955324be0e62294c86501da039452b45258d461b8a263c41508362062233c0a1257501ae02e806a88471f44339859087a308648e8913d282d0f36066812286e300eca184365819a058c0914347807601fa07fcdb101fe3514625851101fe330c31e8b2f0a0a537c28584cd14ca34bc1a38c9481ff36c459784b50a221414285853901fe332c6768cd30a36334c527817f01ca3d540cd82d31ec103fe2858505189636c459780ff06ca0fd41b88d7b1b462a2a1b8c4cd193e368c522436598d6359207fcc4b0c7a2cbc28294df0952144428583c107a2108c26c80ff1a9e0d1e0bf8465068d03fe1e083f5091a153c28d85290a4a35bc1d180ff09d204340878c3d0d420a6c5fc94870ef2066c1af8fcb035b0d641dd40ff8d360e8c2b789b9136a18f43db87b90f0a1ebc3f087e5098e187c31280ff04c22e342fd83cd079e170c1b2837108ce06b22a7c48d12461edc3da87af0f8e445c6b7846502fe153a211ca6d14ce2a042468923298e445a1e8cc4b1b622cbc25985050a160f4453b84650f0e10bc5368a6714fa0dbc211478788ca546c6b243d1878213642178d7908ca05fc6548d550ada0dbc5c1860107a21e1c0234ca987ea146c9d99078989736c459784b30a2214142858d7519ce357c6cb84cd19522a1429c8d3f08ca05fc28d848d0a9e1f1c3e487b50f5e45fc88b810d021e362c625842f17f2360c0cd836f1f9136c66ca8b2f0a2236c46db93cb0d5e142c2828511293e36dc527817f19961ff4402872b0f96447c26f80e5026936de28283f51b6e29b26d8c505165e36e428585111b62299c53691a714c936e628585050a2236c46dbc63d020536c66658cd31986293c6d1c17f258136762f785eb0c8e17c44134c5f8a3a4a4a089c63704a2116c0894be39a4a35ea2dec02b043e089413a85bc9447073451182aa9797387c71181f31c412d66173800883b7009c00a81da96af0864128435f86be103a57ac29522992bc631d92da908f3b044238e5e95572fe494a830701a64b1c1684a8f86ea011a52ec6732125288e97c85949407280ca504a1f8cd645a2509c81117e52836073925494074cc46a549f18052006407949ef81d2039457c49eb81d2039457849dd80ca1164958494192823c5c77b822b1e19275e0728b2c809301240268f3693a7331c3208d5293a3147469549cd9a9654dc6b149c59ada14746c749bb82de11d24d9c6830d160b2a4d7d4ad0c65268e75b8ebb0da23a3a458c8b11d45266e3508999a4220b2a211c63d07ea108c491491780a2245a4c2c0ed26be129a4c0c68124c125de2468be292df087498d91fc92db121c1ba84a092d3086431b4967880218da4b1c6c72ab5255e34486810591255607b93689283250480a822f1fcd2506119822d1fbd24d60c4866708b618da48dcdaf016a09149564917835e22f248ac4f1024524360dc81f091a709a446949078aea16a20d5c1ab08f923c605e88f09203036406d85da8bc70bb411345db8bb6178c34645df8bb2177a47ec3db23b523e614e949d295523ce13780a5051e118499142bd853e035c15e48f184de455a476c3c323e523ae961822691b317540f848d384860a321a4c43d06920fe2466c27908be198a463c0d529cd2316121828a917b0d5495048b980560eda459c51309a5172e2e592de91633a6c1e18eb0912b1b1444a48ab9446229e3228a48914b190c3208bca9143190450e47378e6e3b1a44fcc5f05f6309a44ed3bf14b9226628a80f6912f225c07280e91555225e50f80ed13e5225636386c9186d2076056881c8e1b117ca6685e100560efa060c0c10e19223e022839a90fb010c07d4875941e03b44f8486f88be0efa434d2c7258a0942432ca0301d22bd2429d15d1d150a263c6884f114e0a240fb8df3243636e2144c8570512))))) (q (q (q (ReplayFast.packedGroup 6 0x3284889896d1909461e61e8b5e94770dd451d516f8a363832889c6411909427631d8ca69ec3190c5dc4dc1a17617ba48cc17d01ca2462681c51515b9328e60a8ca3191125b63e887a512da324a651cc9317b34d8452049e1912245a24d8d4d12591216626987d2808f0dd442c866d0cde4c1c0234965844e267413986e092bf15ecad549319c6242946d1447d816e11f2495c641194124a60429317007a241a478d58b230d22464788c891122142433b867515ba03b497349258c221692484cc8b17b2328a482c00b237d23c62828890918f194449248b58a5e1b7a18fc31f0cb21b82448c6c7193120fe328932a907b03a47fa82a69063444c2a847878d8e42722dcc2e7024910fe25f843e87db002c8e2821912d218d4344941911e1014605c9388806f07bc681401d918e041a008c7871b81002e00e805105a63a1c005803700a2132c9668011107d027607485b8811718f497840539c4a3a242a38e8480a300dc028850f1121014628589e12872257a027c6c70d59006e2679114802324a4005892b003a022c029804f0036004407c803713623a1c07481932376259200ec83100a245bc00e88b51c863d844828e78803b0074a93801103ba0144418860b05a9026e41e8e3280a322d404d808b00a20a3c3bf934b1062002c498808b013a014c16a92cd0d420fb41f783fb12114b6e17a8ff6a49b13742044f6180a207cc72c4f5d87c616a279ac6c70fa138862b58a22929f01ec1294909870a11fa42cc6411c411f5e320856b0fad20c642c801b0022242424e80f9129e20c24b2cf351eba12fc7b0494f809e004400d849d01f23a1c48ec56126d1242648e8051009e006c0088909249a03e49b4817912ca253a926d2db2a4d2596163908505ea4932484d5271212259496dce87099200da969c4b727f126c602793692a792426028804f1362574ca4393d3215a4b34a9e800b1262013c02889b12ba6521c9e990ad1212133c41852cd899e00da960c57b0ca24faa95fc21d05e14aee2489082a427484c069816b29e50ba634682e91175312e186952d18954ac6318863704ea22ea956c2731cc94a8660a846518394a6e9638ea09fcb3f8435c8fe4a52742ec9345071870a168a769d427054e19dc33e93cc963f182c26686ba840f15e40d785a4826704cc1034b0996122bfc2938b1e83f7043c91f406180c24e42099c1fb026604b47694ef18a06142c24d422b84563bc23b4d37907310f161e28768a0a3414482f83c320e139a6aeb80ed1cd13b7602b805d1db949fe34684f908b2483292fc63124bd43de1fa90f6a4c309fc604525f84e2093a92bc68d15d7126424b802c92030ec4480802c8a871b842a14ae595d649dc572521b964e18f457451fba3fe028c8ab4fcb8c163f2a529c57514a6360a43ec95b10fa16a28fcc96908b6490a8fbc03d03b947d654389d7189a31fc7568d9898a31b0c3648c50a3e735a469985211b0d476e320923ea3b33664a1c8d1aa39b314c56e81831939472e2c182170c65471610c824ea34f03b441450cb978635c27f1c11f0dff126406e443f887e1bfc9074fdb80c6432a236c3c108d91efe0b682e50f7d06ae05e845503553bce04680a1090108b67ed8ef3045a3f8a82bc56b039a415a8d2d46d1ad5325628e851b1929462618682eaa2d7464c168516793de03b45035149a97e45228aed15d029d458e0a785092b0145762848128a2af02f42404db99b723662781c05b00ae3c0a0dfc445234a06fa899c219097944ae9329370a23b1a1434485e6a207190c3208bc6891f07346da85f529610f2e86d848f079543e60e19158a1d71a9429786e2a16b0c8cae150938c3e17ba82bc5f50b29406e55883850c2140563ad915a9fef1a5c28e91089feb1d5421e461981ca18627efc1a50e811fbe87c925c8c3343ac30c475182fe039487d915a8e231d448ad403380661fbc3884fcb870a47f2496c33323121dc4338892c9f231b8c3e58f8b8a3256d27c1c67b0b7d3d5634985f90d553d4630393789e1b0bec7864f3d9a2618f465a443d8f8e1dc40c3843d22213cee2b487c2887b02642a640ab815610f279cc385120d3cde22d84089e2f09ec1934f0d865e45ac8b04f0983e24b1c135824c913b4efc44e80e515f53bde08787069dcb311c31e8c1c9db700a400c80fa9d1f30743208c4098fb043c0768e8e94a7195490c43dbab36555a1e9c3db07a504c60878c7d22b5000609880008e0f27ac0768a52887b106421e87069d934d7c9744dbd81da52cc6de4ec781ca3ab2762c6c922d1275e4eb8a86941b0394506867d22053b0e34482769c7b0a540e68e3c9d5b05f41824ea98d120a7caab4aed95da50e465c489f913e34226e6cdcd24a53a3e8758dbc9ceb30ac637c0ed15810f5e2d483d70b492c6663a863b18f129ce53d863b150528165028c6f163205f45394e7394ea28dc0c18a069ce335dc9ae8b2c9cdb04b48214e69a5c60aa2733cb211a0a50e46c24e658d0a1a2c4754e618d121a142f382bf0dc1396e24685270985395634a8c929ca334946b24db18d2e36c207fc51301fd2aae14f8aaa9c571a64a2f48ed8bfe3e0a0adc09f1c5500060ad8000888b111495f4349882a0d2221fc43f11d9393e2a28a02919b17844664e4b88ba46e258bc165229d240e2bd8b16909306d4424442b889e10aa1b2c6a91205) (ReplayFast.packedGroup 6 0x26ea419c09d0ab217c42b987170716000c1bf81ef005a48842d2471787a6156435485f109aa0fc22acc09d0ae6000c2f887172b36168c2ac95a307bd156604e85f10ae6168c35386a909a215641a78355269e0abc74345598d5213442f8809d0e2e15cc2d281d50b46566c1e986a7000653b4016839525d64bdc982925701ae036c29c8e8705aa2fe46a785150676430c21684370c3e497c1d68647106615647b693bf1919353e29c90fc915f53b40f783df0b451c5e04e85730d4e17c4228912f29da07bcab54451813a15cc2f885a4885317c42d143df8ae60e449c843d3813a15cc35380030be21144214959b0b4a168c0ea871727c60f6ca6a83d31d520dfc1ef847f115e4d3c92b808d0176353c8aa80d721fb4dac75b47178be215cc38b85a2885310a404e4db788fe02ec95c91831b6d11462288455115d36de95c90fd08fd10a621485730d4e17c49bc85a307a60e2c389934e885317c423c93790ae6168c022842903ae530401b91531b6d2a8e5b98aa3130a2d4aa26c3c71bc939a673484a0935f4b1c4d7543b800617c4859924f0b4550c607b85f90a52379aa16c57903e2255a990c1f1295a4c82734c67d0912121c7348afc94e31e4421c4839907205f40c18a70a84f12ac3464f1782da3c5aa0bd437049d500629095b4a7db09ac15d53eb812202840ce4833992220cca1c8c8ca7c31a94a6c881105e54f4e8739304a79b1a9419285330dc54f2e31e83f528750266ada809922154ece32087cc8e9b060c3a653a7a58e4af41254c3f8d9230fa6a3d1a51a8d0406080863494270a6c1838291142546ce04691b2a7470a6c1838a12a73f1aa426c4a1397f24a549ef8a12a72f141429c539389221a329c8cca325ed4e26ac9881ea70f0c8c052536ba16254ec533535f86320c6c05249998536266417651f7849647dc127534b8d22147486e45e9876617a29a1c175014946262858b6ea13f4cc46ae4be9a64611846e5409d813a17fc5f48b7d142e1a5407281030b1650326e7c29b060e4f845fc4be9813a17fc54f809d0bfe2fa42898b6e97d302742ff946b142d04c62468130813b1aa404e88fa84831914120409d9a664d2c590809d00061a9c53d8be91b9e361c43290b506264c8c6e585190a6614bc32880e5014a354c0ca848d0262310414d918905e6204497883409b9f2fa4699934b013a2c842818d53091a149c92987fd0f6a1394086810f17f231025f4cd3314f61a9c9a58b21013a31d4842817d100e1ddc19782f517d21b8c37085190a5e19446a98d7f091a427c2868cd697d34d2c699809d164231d453d8d871b9e310414d850317d2354a179c29b063a509416885332422041c179802726854d76183833ea52f456494b9174a6a7145449e534b8a1e02725f4c527091a2fa4842409d813a35a298dc29b29ba0c74984d21105a123fe0f7959c813b23fc69986952612310453d809d262b144c682530985364c24a6e82ed1b0e0bd44105309821a046c9168d528cbb197432d80a491ff23fc6b44fb983063ee49b848ff96424c2447f918117f2043453d80e502fe04d47dcd4510e5923fe47f86a726120a6c7dc830713322fe27dccb21171e31d40c18a7b033603947a6892d0ff207e47dc530ba8820bb2984cb2118820a546998695261130fe3628c3ea6134bfc53d5307a5d61a32733c6a91ccd4be60e19468a133122484c915a9923323c28e8527192147360c98340a30f194c32a80a4822b194c08a8457243137066e09218a227093c85e91f6a1574b0c1125031853605bc176502fa7be0b42495c64328a51c6e18686a52646372c79f92948e2303943884137826e13a220ec92b083a1a7449982d306261f8220ec71b083a32ac56e810314813c664d586e092db1a8c625471b92da144438d492b9e3225b4448892b0fa617c4650902f230d3c762828c98925732ac650841d1256473464e8c93112249dc70691130a36141c64c4f1998a625b46508f1d205e132c20e88911e32473497c8c9ca05f14448894f1d9256136278cc41d15b9320e04790aa9257142c4b64197812202840cb471b9256444c641441d8a2625b220cc41d082b1c6c20c84151e311c6e81784211e350046008871b082a10846e2441d9e3a40e420e90308dcb14cc33186e499931b8ca9586e086430a6c18e832119922f12097c29b063a5374908812ea6071f3421e51b18ca2425a849d1b104952b7e343868b21252b66076944c95af0c34a8895670dc11be637c934493ef2b7c56b8ad913ee1a548b252f9a6125154a1a4fdb816a020a005c00b1fb501860058060a4af002c92b490180162402575c00b15d5312e0058c4aa293002c8a44acf80162b3a1edc00b07b53aa60058ea88fc3002c3f0496f801625ba4eec00b13b9153e005854e8afb002c2be48bd801622f2224c00b089123ce00588f2a3bf002c8ef51dd8016477297bc00b2a3d474e00591d2a49f002c9274861801621827bcc00b1ef126260058988a5e7002ca9c52f1801657326a8c00b1aa134e60058d388617002c18552eb801652fa238c00b08e14b360059524a447002ca9750b380164c6a840c00b2445111e00584469ec3002c85940a580160292016c00b0059328e005908092db3224651896d19422b749668f61213a4b7e10c94d8a59b03b4448880f0f4e4a3c64951bfa6fa4d124b6c8910a2a)) (q (ReplayFast.packedGroup 6 0x240cacd86a512020afc754925727c6143c2d1836303861142551c7d125ea43a4498ce7505550afe2f885730b46459415f850d2405240e3528003225e075c97581af05aa3be240ccb95013a00dc08183ef0a5e206455189018be215cc2d1959b0d4a000c6d18e311206112485d890105860afc98293e30dfe24c2551c5f1013a2064acd85730b460d8c08181c300062a8c73493e31d523cf494e84852a8539a604e85f10ae6168c354803707de1a94268916505663a1a551d25f0205206601b852f0206070c352809d000617c491081d7249e42f4242881920fe168c1b184a116de17e46864819820614bc0eb81af00060274910924f225e00dc0e186a50be2240ca7693e32996552a297c103038602742f881d5008a47f440c852e93ef155c1a049b3a44244bc0eb849b21790fbe1f78b94906712840538af88e2f1a948b593228a5f552c38b85f910650fbe08181c3006e1a9404e85f10ae60fbc371852f0dc219442d183630a1a143c22849b1a5e206541a04819813a15cc40c810287df02742b98103006e1a9435480030be226c44d985a307de0b544fb959b15464a7445e8db781ae0b2a551c6a909aa0b5408181c3013a000c2f8829f1d524bac2248479069e40ecaa5903f075a105c64249f783ae06cc0f782c887df17c42b980030b461a945f493231b9627dcacd87e1154650ec75482bd17e61c341f74aa3a4060abc8b249f7a442075c0d981ef22d526ce26a85730d4a000c2f893e30b4645941c081ef25ee4bac01692571a9e036c06b89b305aa2fa49918515076e42bc21b8431075a029ca9d89f7147926c604e8573103317c4ac24451aa9641fc7348f3c82071144081809d006e15642f88ab110320bd41898c450162552c9208777065a07e45cc86c528e649dc5bc410388a200dc352809d0d5217c42d2857902060b5455189568207027422885590be21aa401b85ab0716000c2d2924f06c62ac440c80b10d4a2fa49918dcb15563c6413c826f0efe285c4d891cd0a5e040a4d8c5f71c15040e44a89b1020648cc34a8aee87df13546db83eea2cb15cc9a7834f29d943260b982d09073432492047c18f8217e441c4d8f8d4a3c64370827905a131165ae85f918ed02c654685f901612a8ea5686e0951b362431e8cde87bf0e0c1ef4a19871a168a508cc5b0c8a2eda507c645199d206e14d94fe87a72a0c31f8a26806f0f4c28580368d5f1c2486d8b74806f0f4c01b85f90d5e34346c786910bf229fc8b285031aad1abe04e85f126f215cc2d18045038600dc30183d30d52000c40d93e306fe283c68d8cf5210a2a2c3fe8c2b25ee284416a9209216650c43574a1197f2036c7784a0f9aba17c42d18363142203a45074a1194c6082c544481b9912290465680e90d22283a357ccb524f6344a01bc09d0be200dc2ac8b6f142e03a4357857517320d94a0681c31032206a507d4930b491abe01b8365141e070c5b7809d0be2168c1b186af0ffa1d543d18a8c941f00dc2ac809d0be22ac440c8b99103701bc622403788a202748c1930f008a000c1bf92eb0ae617c41e986a910360b5401b83db06c6070c97b848501b6143c5fc8aa324a61ff43d184a115162d1a01bd30f06fe01142b986a72442075c1038037269e3bc42eb481b8d4e114404e9183261e0114001837f25d615cc904925721660274987881b07a61584743481b813a0dfc1b1800325d602742b986a725ee4c1406b82cb26d20bd450c8a0f1422298c384852710361e82904c003261e0dfc02292eb0ae61a9c2f882071df1460e22881c3013a15cc2f885a3008a482493791830729482628683d2a307507c9b54d4f81a24fe2622d2b717412e5662286f895b700ac8c143d387a62b6c6a781c306ca1abc28292090bf22e546ab8d8f1a6e0a6c4bb520987a602742f88559070e47f42888b9900de1414a6f8365246541ee2f881af230648240f84d4f813a17c41e9855915b60e1c2d542778d021a2434382770196041c04f817128592b6e1e9809d0be2353c8fe836320f62b6a37cca170df22dba83dc5f91b1e34341058d3695b702746a783d30ab217c48fe838520f6000c2ba81c326d650c41ed896f15b6530482a8632a86347449104adb87a6000c2ac809d0be247f4859896f15b54dae5d08a8b16a1353e1e98c4507a62e642ac809d1a9e0e14037925f20f51be637c8b7ca4bf070caa54a7188e229c41f55209814617dc904507b8d5202742f883d30ab22064558836509aa1abc3fe87a324be41ec2849430a4bf285c5b7934516f9470e2f885aaa30700a400c943aa2ab023c8a350fd83e209ac125507b8bf2362466f8d0d1b1e35b49158d56972f1a4c5cb4e0b89aa382a6a7c3d30ab2027435485f10b4615dc8e14c458bf229fca358d0c972b17e46228a8b1b1d20ce83d8b408e2f362431f8c008bef023c051847e8ab315645af85f91949156630185f717290f4e04e855929aa02742b983d30ab2000c38b838b06fe4bac35484d50be20fbc1d988330d4e179c87e8ef925ee0b548aa959b07b6495c06b82d1066e353a8aac09d0ae61aa426a800307160dfc2f883ef07664bdc9f194c109e6102287ec6a70fea466c646c01d17e520ce04e85590e2e0e2c001857306fe0f4c35484d525ee17c41f792eb27c61a9c0f7870d005a495c48080d7214a20cc74382d517f2353c19d925f0296) (q (ReplayFast.packedGroup 6 0x19e42b584a51a1d55f61fa8e46aaf31a9416591930dc555ae1f7835123d1559e84b81e10dc11b9e26d953a8a87087c871809f014619642a186e6aab718cc31a85810811555e092816d02de1b8aaa6c64519d1388e3848cb490af215c711552f9ad219046674e539ca629020afc35502bd528ea5182ec914b2294a974aaf830e2abaaa1c03722d154f62308d82aa7331043218bac955f05f45575535976e190c63a54338c821b32418c1871061001ea198006aa5f336c3228bfe9acb1b0c3638d64aa57027c1109418aa4b01e40164d259a4a3022703ce071bd528ee51e8a3b147d4f063218bf4a09b160c482904d00c652329bbd5871af146e612a91b8a1e3346c9e08d12a183341c6c245bd8b0216f41ff5051811e0244333504d83122414315809521811bee36186fa97a34ddc75943c5878a41425e1cbd10c82190c5dd43c5878a413c1e3904c875f2f0c6ba435786ae0ebc6c14d078c8233a266cd0f1049532bea928cd91a0d2f465e88645195d549e31b94930c6133661b6837319b154961b78373196d229e32188a6a8f729343208a7aa4ab51ec92a551f8d8e1b2461a517d8d8e1b2461c4d55a2fa3552a8dc0a11b05545610f8934a1831604a4690c10ccd0ffe1ff8636aa27116431a550d86ea3462a73c6c9188553468818bfb0c8a335a728d4d1144d34963218d8497c734945f18e510a363512a68c64314f50e661cc94bea38f471c1d6546f87fe47a21ccd46f07313abe26f8eae800340947db902120963dbc0008f309bab030c6c14dd39ba607cc6ea54c780520e6213bc57304ed52fe74d8eb107923ae2a58c515072552ae15a80dc9c0f575470354a3a4220b1a729ce5314e9528685d92af24d14f1602283969cbf4f146534e5388ca29326e4ce9b1b92108475845418a82394c2d78e5e926b24d4319549fa176173493447339d3a1ccc752549d817256a2a49c275043d5236319863500ca24129b7ce5926de390a735cdc9045e39aaa40c043073151f61c988b0a28b158c8a245418b6215020efc5a103bd51ce27a868ca8df0d3c1d6546da1b62f7a0ccc08f013e066264fc2432a9932561db88b099230d64860861e991f32446478c95193d51a61c6847894bf11e445849cd94be2732a32d1eb255e50f29e2d3c5195951862328ce8939b34ac6bc85271399297ea9b8a5f1399517e02f8065087151760f78ef8a8b309bc33143cb86da0f2a9e4ce331c5f4f247175455863a43aaa28d29f0afa4bdaa27c6950d5939b6ac78e6d22b550c6320938a97ab2acc0768bd4a85b1aac3fe87ff0faa108a96cc06300be4b62a13c6790949489e1b688909a63018c02f82508ddb0fd491b8d31244e098437646858d0a267417186e0974b18f45d254178d521842a01c63d22d14ffea1c8ae8a6f342cc2d4536b8a42528a50ec63f0c7a28729a4c0e502154bd635888030e7a09fc0e38200976305fc5d852f3935a48c444952ad82fa29ba518c27f17bd27d612893ff04a526d64fa89b51461459e31f8bb6975f18f45d749efa2ce27bc52d52418c7a29322c8c5912101488e03980a4a41304349b850af8c7a2aa25d5d591175529be5688187163528ce8578a6f146631b24d9c021136540c618d90309cb71a6472d4a5d8cd629722a7c0230a9d062e057818a9a9f12c46a745b982da16e24c0c60b130111462bb84509dbb016476e42e385c64ab279fc2e71e7d02a612b80a89bdf1b246f751df8d8a250a089c1130c65266e169899a80d7013403551dd80be477a724c09f1c9125be031896e95e31b145784a5d8d9629723bcc27d0ef1153e00b854ea3a754b48e9418b82ae062a104d52d0411470e36492f4a30754b48ee50fdaa5a4bca857cacb1402061c58a507f8d062b7a83dc037207f22548b44da19b4245a26ebc04307352cae1b9836f148d2a1633a86c519e62cac6eb8a849fc73b7c8b44da1806e1b2433586750d8a2afc6148dd71455206636486c51032368455f806918353f161868f189f83276c91b89be81030924040409d813a1f327bbc51112793ba69a48d129cd3331c31e8d5a9a8f0c342924c45997e18f469d443f9f8e3f147748fc11f8610fc7bb4b95a806351a548c17302e21b8a4d9c029002a4bcc9118211023a02924a7d5950a75240e1518fe2915f2a4431e8a9c90731414a6f43b3876614ea31cc10d0c711f06a0b824a8ab3253c12980772b4110a62828b80836715cc50c40b1816e093a04ec6c90d8a311a01bc5f1013a00dc3528103016247f41c385588163040c01b809d000617c445783870366566ca6a850b0b56168c75481d5249e10a417a8313188a144405887c088531a942828d8f1e321b8c08295148367027401b8103115e0e1c3548903136606cc1898323257a10a23e0c5130f8220e2214d22105aa365c34484289547027ca8a41b3920648841c386a50be2142c0d985110dc641ec8b549b3813a040ca6a88ae92070e1c8e148af813a00dc35281030ab315642b980030be2568c45749018b3e509a40cc6c90d8a2eaa297c86f23da1b7a228c3810b450fbe25e91e90cae102215fd2c721f9040e01b86a5013a1aa42f8810307de0c4c2978819057e156428189b32b364114a1d84510aea0b5471f4451857e00dc1f78819063a040c0e1850d0162140c287889515450afe2f8809d0d5200dc08183ef062614bc40c85730006) (ReplayFast.packedGroup 6 0x87c1c591a306fe4bac5588f5107c615d4354871b216613bc32a86a5264613b43464655920e0d8c2ba80370ca91c6e8d18575120e0dfc1c580f725d63d445588363006e009c15e89af24ae240cadb86a516a519565a9936f212a14060f6893489df241c1c591a306fe4bac7a88575225a577210fcab1120e087c03686a92c2a3a1a10fc90721b201b455886a909b64fe410f861109de44f4353890721b215d428481130a020cd419d82452c6e4574894953b02de4c8c5338eb68a03241c129807702962a5a277c21f120e575c0368ab10d52184435390d927f2136c1b18575006e145cada86b10ffa1e8c9ae833b050e451c12882030caa4a7414982af056254ec6e0862d09de043435887fd0ec20b8451644ef8a02029c2778a088cab1ff43d18517090a13d4419421fa82e2ac448390d927f201b41b180370d52087c2849503060e2fe40a08341233e030c6d186b10ffa1e8c5e3421f8d4e2ac448384db2aa615d44948517035657ac4af86550b9e087c31b84f709e64a74158833920d24dbcb004339aa76029c50341ab853651cc5fc406d8a16468c38d81ff120e2ac435481ab00da0f8c743406d920e143c4dd82870aea140c089806d234607fcaeb8ab101ea184486c86a72c22049c54983110672461c2f782c315f72554b104a93867e063c2b08557230e3d7c78f902b277e2bea4ddc25313760d0a0ffc3131b962fa49e689b10bc906ae28780f70e3615d448385032c0a575c8d181ab1ea20e2c1bf90b3057e375497582bd012202848a3812504a656948c241ab8a1e1c6c48385750a06044c10195d706c62ac401b86a90c221a9cb04806d067606ac35887fd0ec21e8c5d58a93052a36cc77b82e0835709f448390d9024e2ac435486112c220d8c2ba80370d621ff440187a30e7a06ac0f181fe83571a9c07b86a90bde24bc0d58a091b3a1464a8056098a1e4d7612989bb007e2a5e1a082ad24051c6e38d850f0aea468c281935d152e1f8618986a50fc14d76183935d293a0cf238dc50f0aea241c8d18ab10d52140c38d950307160dfc54b92eb07de0c4c35293cd003a42541684a978d522ac448395031ea20d8c2ba80371baa028c49a9095152d540e2ba86112aa6582432986550186087c31b471b8a0600dc483850f06c615d455886a905362fe438d95031ea244b454bd62f152d540e4838ab10c224364353959496a71ac45a987fd0f465862a80c4d70acd34e61c5837f1a71388ea818d7096ff1b145bf4bc7978e388c5b29634a69730ac86d8c30978f2fd45e38beb2a024d2c60556399cd241ea711ce23198d39a679e87091cd158de0a78245068158d66b187091a3558ce61c8709185558c631e8d94ac5f18446ea83e32c5b467c9b7562b870e4852b14c0ed268f4c949a386aaa15f19d48b44ab3a15e2aca9fac0ed03d522d643286510d46368c45a80c2a42b181c9fa4b53a71645a43648b528f130c341a090c31e82420219bc9bb031e065419b85a9242a1e22b13cb27188e56e4541562597921ff2b11c7cd27164bfe3628ce694db1ab49c586c70cee2c4c97f8a6cac431cdc5034a0994124dd457d546da1b651b2b0fc2190225587629980a4abaf450401f8b56a82f505c5584a978d621ff43d18a932bae2dba549ca970e122a4ab0cd6192c37436caeb8a94ac332cdc3228b60a8db51b465f5617894257dc9c58d1aac2b0f8c268546dabee1914a3655d39562241c35495d2ac274b1c0f69092ac231734852926889df146427788270c8e49a2b07ccd9068e023c113560da05e0bb28aad5b122aa089aaeecab119525772357c6af16dd44b6963912c8ddf1bbc25e560b89ae3ae250eca1d1449564630885a6a207546419a82ea97572d1c3848b4a967f440c59f4ba5975656445d24b658c8a4e2a59fcb3f0c8a2d92b04c4bd24d2087c05180c2abeb57d45d645d78b96175cb0341058d4a0412b03cde907d61072b02c217022549869308b9eac071b2461545438126150aacac5752b29150e0318089012a025c3d98542a6a34d446b856019dea2d025bcd24f24ad152e34a869316f1150e001805f0a9508962a18224a567018c02f8089012a4aca2a5c9410efe152aaffc6a5013e0c9478c55fd8bd216926d0c0371b4157ee32884bca70f0c949c34105864a04141684c95992a1072afcc5f723fd564e70386b10ffa298cac98a5a955b15ec6e04aa795522ab467b8aa6a4c3498463f45e9a7361842222c65b0bd10d2e1c08f84841b0d2c10684448bcb196432b80a4810300f404043b38d464cac37085e502ea0ecaafbccb50c8a2f5aafac64518392da65b48b8eab874b0c4b24315862a570aaf9ccdf0c8235f2af8c3f5199d57be10195ed87e647a2adac6a30ca256d46d155eba93e184aaf4c607293d07260e49410abcb190465a501ba036241a3ebc3750fad57863208c1cabbb42cc30855db830645ba5b4c64116d157665a0864516d1575655889072ba70e1c30855cd881249a2adec6ab0d5a1ff436486750f4612845a355b7920e1c8c9b755b589de1b7a372c09f01420c5c372554daa9a3022ad5ca270c8a2932680c15b22bd3346680837519a149fe351857b107e49fc6d153c1a78235a2ad4cd930c763612880d101262156560af85a8ab0f0e3c2d4542b84fa50aa657d5cb0cc524266578908aa1b54346744d0f901e1fcc3d387d90b2e)))) (q (q (ReplayFast.packedGroup 6 0x21f4356433781da486a0d5c113066e3d440d5828500da0e540368503006e240a19ec70914b50cde089833701ee06ac0368037067a1a946e5932317d24f34137855b0cc615cc90a8607003a0d8cac9433783563f6c089806d006e532c19b958d1066181c8cf94591b963f8a19bd29517f254640139197018d06ae089806d066e22bc0d5824b12520c3ca9095990af23d72494c561068122be19b833d06264c8c2ad8340867b044c03680371ea20d94a65821e866f0cdc18989f726450cde0368037066e06ac125827126de0cf2373c5a90af2548219ecedf22d23cf445780ed044d0cde089803701ee0cdc90a8607262e40947f78f6f1e6208cc44b433786ca01b4a658037043f45a49c58a848357094c183833d066e0d02089c1ab0a2601b4089821f264614640d580370d52143c49482871f0a554c86c95c710c256c40a591930d621b9c4028a751ca6205a430cbe917f2045c43049298356087c08989259b9609bc2879323051a1424863434f8caa0f7a10fc1ab0a2601b401b821f1dbe45a435481ab00da143c26d84791e7a51ac7298eb0844f4d1c79e421f8d5206ac0368f850a1e0d8c01b829b17f23fec086821f253a121435887fd0f461ed42508d13196a423467e421f8c22136c75c41ab822601b41a78573043e0a1c14285a9228e094403189252aa606ac1138dcb264640c4479492584a2018c2b985a90d4e46841c189e12b6212b496141ab843e0d3c2b985a902260a1c8a38251050a1a9c03680372aa6089c49281ab0a2d24962818903a9be45a443ecf3d2c522046a358a06843f0d3c089881126462fa418a828d011a087c282850b0a75087e10f86a901ee136c4f78de68d5f4c1443e421f80da0d3c2b9821f1022140c9e68125022656347ed86a70d524b2c7bc80f709ae00743578e6b1c8520460368929069f044c03686a9069e204414382851f0a18448a383910b4a566c1288681044e018c555924e9023044c03686ff00da532c01b89031fc60a6c18392951022528a2f7cfe32a121a4488c85ee89df4f7c163434f822601b4354834f050a13bc308825110d21694acc86890d020c1c5fc921305a120ce07b90211fde3cc47b7822f112d20662d485ab0e7e255a37fc3130d4a372c13789aa8bdf1bfc41943958d4a3c621a7c06d2996044c1a78fdb006e1aa4308881922d10d3e089806d0d524a54a8c95530af25642089c06d022615cc4928a090496094c2d480770a261a9caa9839506a60d3ca0f8271133a17ba111c223299626ea111c57307be088c32a4a1d85223f8a504c06d124a143c4a0c2912996142483d492582261a9c2b9806d124a092c12985a925fa451c01f894107064bac9c989e104e22824991850b218d2826353809122a60edc2f749e1842a4e424a0d553072a45541a9941e924b044c2b989410d4e01b410f95670caa2494a6580370d5226ec1ef8f84937715948b44941822601b4494c21f125124960368113043e532c6d04655853a37fa111c6a71022088c84b90ab01462b7a10fc6a705360c1c94a8bf91022484c5f941138226144c32a411380da1aa4492824b043e044c1294929806e26ea492c925006e1aa43088e8a924b01b401b86a90c22240c18986a51b963c64047827904ea020c4a0877f1681240e354861100da532c32a8037120611e44f08925125226eea658fe292530a6c1838bf9225a141481749258d02564426c91310759240e285865490672acc5d295b914391bfe5d2863f0c8a543c5b346af814e54ec4f94655806e1aa4308960a89df18447c2803f2b41044e27781128a9748a48c982c689df1a04492421f8c223e14acd915482274a5410a8aab02b20c1c14d82bf2c1a2de401f8f8480db241c036838323460e442ba8113095a4bda089d5d300db15d448391a3043e3d441c5837f25d613bc03693ab0a12581485989af0226372c08285e48227152c27789070aea087c5588f5100da142408982450406468cb0290b3227a0f8c1b1803706ca1aac3fe87a31d0e0af419d865501be36ccb1946558ffa1d84419814e8a9713bc0368907043e2ac47a883e306c600dc12592c726de14242a586ab0ffa1e8c357406d80da145c483821f0716468c1bf92eb0aea13bc66c821721663d4496382032bae2ac41f18363006e495c34786ab0ffa1d8432a936f1d0e15d415e833b01ee1bfc419d53b021a48e451646558d561ff43d1961b16dd13be483821f1ea201b42ba84ef106626ecac5828d0caa24a448149bb920e087c277883306fe3d4432a89030626372c99183ef068253e40b4800a9207241c1b18575156200dc3548dd5014624d4963962f2bb2240c9c58b969067468c1839295043a34e232ac50909df241c10f838b06fe2ac47a883e300da15d427786552b1652748cf828d011a03dc4198dd51253431c99148339252468c97585750e3620cc0138121020e029c9b48a06906720cc92b465580da145c483821f0716468c1bf92eb15623d441f183630aea00dc38d8655004e26bc92b936f0d1e240eaec95bc8cab241c10f838b06fe1c6c8d184ef25d62ac47a883e32166195418995788e370c1c94a821d23a513be483821f0716468c1bf92eb1ea201b42ba80f70e36562ca4e8335051a145c04684ef004e495c8e988338d4a5452277c929120e2ac41f186a909de048419cc10706711c6e0368517120e) (q (ReplayFast.packedGroup 6 0x1e2412949c1a64614645f48dcb06264f3487589c31382547c356866f0d2a393c6178def1601270649e89c103fd270e0ac92951362002a4d5c6c916a101f610c807d20c524a6036892929a230347658b409253082c036873f171e01b4a688c412386071c5fd473fa646372c35292951e7e2fe2105c0370e7e082c4508c0d174122863208cea8e7f082c0368d86841724a4289873f0d221b0c036820b11421ab2105c9ab00da35a466b86911a0a4e2c8f98d3321ba107c10549ab8a1e24a6036873f12524e2c450c64111422da2494d38b28f61a4474795b9164122d610c9141002a006428288f90d125054935473f8e7e01b445a938a91f325a48fc8408916b3fe449e48ab8c8222965749629196922864768c1c8e7f01b4450873f114a00dc7658c0d1689229e3208bc3250a03b455448a180da361c39fc03700da53449c5422384f60d020b0c8ab114e2282036c06d0132058495985730b521aa411191a107064bac353857305aa51741ef434f8ae616a41c191a113c20d3a111c06d0d5202647a882d50446143c3549028844702647a886a909ae0264354806d05aa15cc2d48f5121b24fe44f78f5e82c302642b985a901320584b15873f006e01b435388b50d520b54111831d133122d6b158ab12346241c32883df293e23e239fc09902c21aa403682d50e7e532c01b88b529be45a245ac50502c11cfe35385732346241c1ef829d28b90a1664b83de82c302647a8809902c200dc354806d05aa0a14a6584d71b5645a2142c907116a06ae26d81aa82c302647a88037050a241c1b180370e7e0d8c0b04285a9960a1439f41619386058239fc6b10ffa1e8c857961681330264289873e90730b54113473f8d5201b439f82d509aa3a1a419c1c71fc12046863800a8e7f143c04c43a185ea09f41d046ef85364c2417642bfac260afa10fc6472bcd0586a3695f6813300dc35880990dde087c28287ff2c4a3cd46ad40998dde0584352806d006e1ac439f80990d622014390863d243628149a48a828133201c3bb88050f96486c62d8099199d0d963228cc684ef00ecb0741618dde087c01b86b10ffa1cfc0b083652c460e1c03686a9299616a434386890d0215e416a82770a0a12ec15f80ff05920bd44e6879286cb087c39f806d0dde00dc35888050f960d9440888392465204631e963118f2311490d94011ae1058639f86ef006e1ac43fe821f02c2588c6758a8d0d621fec843850519c619246678a39198d058639f86ef006e1ac440287cb06ca204495b81611b29204631e9631188a329c9b58d708e7f142c10f46ff98b22ebc5da46efaba6087a2bbcc1d1cda2ba2187c6c717dd089e352831d2536536210fc037043e089c79e830f0d8a344a24fc6c90d8a30a2113c21f044e15dc67a869515f230acadc8a5a843f087c1138037093e1bbc43e91692c521b243628abe8ddf1a9418e94d904223c6224fc227006e241c2bb83630d621ff43aa87a321b6127a2bbd5d7120d127e61895c11609087e1b280370d561ff43d18761044e1bfc10f806d006e241caeb83630942436c33e849f0aee1bbca1c8b068dff00dc37f8cf310fa0c3a37fc06d06ca00dc35587fd0f461d8411389072bae0d8c68d8c6126962be46e6958f025a4fc2377d46305f6080c37746e7890e573a2bbd6291571127eb148ac8844f089c01b94cb061e19ac33b86c50d561ff44b9875517aa53c45bd8a9f22422db2187c6ad0d2a1a4c58193f519e10a168b4866b0d561ff43569623244e33ca113c06d0d522ac4483941707c606ae16a8e868227028c893406d82263d440368513035501b60d5806d050a0c4c2848307006e089a142c30f00da15dc142839500da06ac37380370a12089e35887fd0f463b7c8b48f3d151a089c7348ee528d60a5424f938f15051b9e18781ab0226056494a8bf9022e085496381191a7216a434094f28aef0c3c0d5825302960d0219ac5770b510c3e1878313060e01b4408430f80da0c3c37f81ab00da00dc2878334861f06ac8e6830f26462fa41a0816926cd0c3e0d591cd061d0cd6a658a1c861f01b414888108357044c7a8811310660e1c0d58307061e01b43738335135616a42d5873f0d0e1a2434088eb125126ae03681ab060e0c4c408c03710211b9e036811310660e1c0d58307062600dc3738810906706ac189836500da0c1c01b88328dcf1b9c12548198d0e3b0a408c9ab0ffa4cd22f7d32317d257fc29d41ab822620441c39215035601b42f7932317d257fc9aa45ef806e044c4088387242a1ac43fe89f7103201b40898811006e06ac1c392150d621ff44fb85ef0b520a1c28285ab0e7e1a1c34486810af25834ad8834709760d9407f8a6d06ca1ac43fd9087151a2734a3896268bdf00dc40886b10ffa27dc03691970bde0a6c5fc9103004e141409149f7822620441c39215141228a44fb4a09822620441c381ab00da26ac12585a90d0e1a0450488ea93573b7c4d54a29870e485414d8bf9225a484416886810b5113be94a8bf9258e13ba408c1131ea206ac03688111b962fa4a2c8663141306641a0481180da00dc10fc811043d27de14d9295258e528a408cf3d2872204210fca1f043d26aea6587cc92af4db451441ab8a1606aa494cd4d002a3362457c5a907c616920d5c1131ea201b401b81ab060e0c4c76f88330d262a348b448339dbe) (ReplayFast.packedGroup 6 0x24d256fd39501ee2b7a4e1c0ed24b2270a5c1d11f16592dfe89b92bd04f243fa5bdca352262168a22bc457159d2dce2ba8b730d42353459592c7135e565448389672aa52dd60d789ae96e71a8401389af1c7d2db68b38c7896c72d8c0f84b5596aa2c8a5b1d4e912192d560768d088b334f742cc4b53974617d46c84825904a1b5a5a5cb2901da34525a4c30709df13bc3538dce968f0734a094b45a51e4434a674b3fa59219e496e41cf839e07345a04b2b9a9a44dc95e82cb013e041a58fc5c92ba12c0e361941c95db073c0e68a0a95cb009c14e957885bb043c16e490989b624241c98a6708f2413a208cb431a0e10446878d1906ea433256fd32317c63db2564c01d21ce041a4cdc29b060e266c5fc4ac597d214ec9914abf89b241ba1b0c40306fa0d8255cc4cb222928ae36486c514552ade3508ab38d0e1a2c77c4a938d32149c37d46438c862a4a554c6c329b52a5e9c48e2a952b0a6c91e4a93839e5042542c29b25be188418e8f188cff121c34d867e94fb11949314a6d99da0dd468e4a298d4a28a2533cd7728c232aa52ad2c319b1294e096917e947f0a6ca284a3b9b1609c4ace46539fba18dc329920c94530c747504a1f82320bc2504d53d0c6110463e8932728210ec6208912886af0ec41ab439989b60e62501c02b275d27860ec820a8393190c0e449c3821e4b3a1b4c1c306d126ee5ab836900f24b321d9c6510af60eca4c3d3592872344a4a5c0ed153922aea1c8c24914f29a4a678d208e23073454e421f9472087c98f46f78a422bf2376c029024519be36186c717050746020914b01e5013e036804f006e074459081eb01ca29ea1d0c2a112950746027820b00da074463a893d053600dc03694d102920e8491e41d180da013c01b8b210cde1a5435587fd0eaa0744620466f809e01b469946399a6a1a54388458f8ffa201c3aa87610eee39b22bbc6c329cd0a0e14d836884ef09dc4fa40e186ea1292027c0e1009e163c1418c0d0a0a331431c4283806e013c765858f0aee038445a8505050515de02780e10b1e15da31cc0370d5a1a545b14577806e3b1428285768b1f013c2c78ae9009e082c0368c5b0c7254bc4e995db197d18e628280e08b1f142c0704577a2d21b1c60c4283977a1a544e141d1ab9251ea070c04f006e15dc027803700da038457681d105360c7491e828283a3013c01b86390b1e074231cc037115515de354857715ce1b1431d8ae48aef15dc2c7cc0d03d603b45b045778c7632cc8908cbc850753444dd8ecb03d603b45dd41d19d8a2ada070c615009e00dc105806d0d224e2c8b08643100e1ddc070829b03a20a0c1b488a7167d0da691e945b02910c3e07682ab0b1e4cfa141cc5501da4a145aa41d184162b14554923d02920bd413e86f681c300dc8b088070eee1ff43b087552716190c027820b01c215dc62a93f7181d03868b088070eee1ff43aa8ac5156e45d482190f311da45640568282809f074450f80e1063a0a6c3208c0d0a0a142c027830f05da04341b49277245a2dfa1b4c50506d21b1c3628d2086d3190401b8505181a1ab4406866f21ea2dec8468b74861f190401b8c0d063a0a6caa886ad05da19bc34a8a030c722dea027c1d10c8200dc28585051d96303450f88b5156a0c3c027818317d645bc59c404f97b62f9434a804e861f082c5db41d1806e19047658c0d143e038418e829b13c20dd459b923d16da1b14aa140e1943e28a401b864127160b5c765858d03d627840e883690a0a0c3c45a94df0d5a203434a876d160e261c69f8d2701c21bb2187c5051d964e2c1878a08945300dc320938b181a27841ba8b72943f1904606803713c20dd450f8ec5006e141460691690d8e2d2a50fc0371d8a2d1a50ec57b25ed2826765938b226a1ab24fbc4dd21492786a16866d0cd64b724e1cecb009e2efa4ddcecb155126c69c5889d03d526ae5248a5506da28fa4b9cb2b14751c465918a7d0e22310a0f5c1eb0cd619dc4b9498181d246fa003c587000d252e2c18ca88d0b06f43424105853e041232ac57f0ca90ffe2c083fe9283260458f49298d8a4f2a044c08913611c5e1898716924b1a9498d48618146294a40ac6991c391c1e09587068be70a747544543816a4772105c0370be6144c1058be90a8600dc2f98815124a0a1c6e586a910c21424287847f0ca2135435887fd0f463ae403686a90c2617341f483632c7120561058dcb0a8609bc5f4806d006e17cc354860d28b224a440a8f79031a42040318250902b144c40a81ff09aa3ae2494c20b0a86372c13780370be64c8c14689290a1e431a2f2d3ed05a1150e105831300da00dc2f98be92646372c1a094f9031a002ca6c8543062a1944052893d1375150e105806d006e17cc18994f92646372c1a0818d00161aa430685430bca092c18991cd128124a601b85090be7082c03689290be62da44a5878913561ab434a8b7c9383177c377494b80da17cc5b4820b264614646e58be9062624a49e690eb13c2270c44a86ad0cde1a547278a951bde2d222f9c20b1b9624a403689c112961e24606893d1d1e19440e682950be657ca4a5c9c1041624a4036894b181927860ff8063002633624a5c641127a252c0ff49c1841624a403689c10f12278450f86ad0d9231024f0d52f264614645908e1f28f51e265f4932302b24a5481892f10422))) (q (ReplayFast.packedGroup 6 0x19e4656889115ba030c655923b193253740868c9d245a324a33cc89115ba030c6558ec311222b742878a65190a030c65591610ffa1d545ec81c322b230544488add0cf244f45b28bb88cf332745328c85018632ac8b087fd0eaa2f640e19159182a224456e8ca70cf2142464c46798c7a45843fe87e70f6a14741fa88c9263e497417a8679021a31741774bd981862d7e655806d14cb224468146278406189a499c6470da249a41f984ea912304ac0618cab1266013c0e1889114820394a5c46ad8d9a41f43564933818632ac2888c892c522246061803719551eae882915a8de749b450c81c30be205da1a7c5752732141c10c924312d251bc87e92cd20aa49aca0c90831439030e061851114820d3c65687ab193a1bcc6448a6515ba039c9438c9281871eac64e8c85018632841a78cad0de622449d9881f12651eae5af87ab18a52d7e5328add0de6030c6508a4101ca05f45af832f039a512a5b9c6bf0d3e183a532c5150a26324c0618ca1190a2244644848728e91eae5ec899b18291bce17a80c3194222443d58c1516be07345b98c8914ca2a54653909d0de6469c6818c8496e7266c6298a41268204340618ca116be0734350889114ca2a54653909d0ada144c56e80e522560aac64e875913061f64abb4a658536266c6298a41018632845af81cd177209fc5328add0e1e0bac64c820321223b12532c0e502fa349a3d5c0c319420a545208a65191203a497792e51932141c52b40c38186290208ac575227a0864483961f12ce575a061c34f195a045460a87ab193a266c62980c305ea44443b7908712671b5c64940c3822a305406186a105360b2c7508bef258e31623d5c115182a142c64480e901860d3c350829b17de2dcc28781891cbe03dc7b1411594ca32240748f1c81870d3c65682d318a629040618c1505f6299414a8bd919123274074957e818732942b986050d420a6c79f87ab12660a44727811523fa53040d980c30c5a243a499c50f1e7d1eae79f8ca50ae6521c3028a4105a6314c1a78cad12661eacacd850f03aa328c64e8c8919263d760c3928a9e7f32942b994870c0a29041698c5312662b74072817d1a4e1eacacd81c303aa328c64489811925349e5af8bb91a4e071ca254ca585a63cfc6528c9d18a62d7c5dc827f038e22442868c850482143c56e4ca585a6314c1a78cad16be2ee413f81c7252e305414d8ca514821a840c38d270ee21dbc3aa90870556039456e8509225a326496d86ee9e7f329452082d318a61a841a78cad19263cfc64e81871056305456682f522224d5c36b4f3f869e32b45ec8c15053614342818c8507a232644948ca69def0cbc9ab92b4907b0c3473586e12a2220f4a2c808f04ea0d04127814b2145312e6909458907b39ac78c434f907a3054a1285191896314c1a794551926290464c8ef7091a51e43d090f528fe1392625c69d05a6312a1a7ca41193a20f460a834f01ca0c8456e434f8d3a20f460a8b5f1e3e32241a782ab0eb61cbc28994dd24122b721a7c29b063a107449981c3038e2ee496f834f24693c7e074843d1cd31d543d18e68907b1a74499829517b2327452087e114ca314c41e8c889e3b068464947e185a61f82532c51317b2327456e817f01ca56fc78e482b905629925eccc9317b23bde2858c889d873b0c762c51519093b0e20e8cad006e1a4435587fd194222449d94ea98f461d5418787cc9d1f070c1054e8381ca05fcadf4e6ba27a01f2734c2a70cfa51e2566c29b225a1bba3b4ca0311f11c4e01b8acc87bf1a9c1ef829b2405114694c908e83671a9c2b984510366168c1c794ed0e261da2727d293278d21be4378c749c4f144c89d4e1d95da29ea708cbeb04fe2e02693cd2716bd382634186050d7537fe3bb875d0ece39b26fdc1d5230537ce8979221292e10225d9c1d503a600b2599c6a105a917962908dfa84af1a0434485e52b3d079e13c82bb055e177a0d1c59d1b8d02a60d181f30152095c0f3478f967a061c599878f038e2eca537ca6f02fe4ab46384a3f82b228fa6aace831d12137c7084b959aaa2e5469a4defa3d221848af4dcf870e241a6e6ce092545087e3fe87fb0f6a421c10f49af8b9a4aba280d2c70a0226ba6e0c0f71e9936de17292a69b5753a485e4d55972a35526cecd9d1b56286a0b3c16702d24d8a6d9c25520a24ea43334dab84fe289a6d0cbd704fe31826cec27f146d36461ac852e8427084c1284d4d96fa28c65188c649a4f441c5dc4d2181464672687ccc3013e45b2683c015298d33c699c8408998b09549ec4cbdaa56048ca524cb3994612ea657c26d21fd215e42b8e070f1a213c0fb81091be532a635086be992f47ac95786de98b30a6c90894c298ab11543334c29853e43b204cc099071b0e342d5480190020d0a559c6831565309623091a8835300dc3f5404b809606a25f7c6050d7921be5c7827f17f51e466b2925516e1195613f824086af085432a425d8c0e1e441ab886f24d106a60d4825d0e812f96266911497c732bca1e4bdba08a52b487f4bd5a58e411417546f78a3a1bda5e3c60b26f52f0e0ea83911f092efe2bc81d30b512ef634391a119452eee4f8933c94ab42f452a4bb5a4fa44349744baf9b6e1a325d5c0f71ede417c805889d271a14a256fc6a11c4d1c6e26a8bf90e36046429c8ade974b13e429d4b978aea) (q (ReplayFast.packedGroup 6 0x1f345a0926b00de2e6209dc1c304fa04ec1198b40846b2a7c0be830522b63fd45d04233853605245cc86c500de433c9e8912a80df1444037413b846608d4a694033953e2e7c07280371ce62d740be803317121ac40f594b9125a201c11a81c314e22d02019cb9f00661ff48b086ab26622e82019cb5d153e2e7c395875505560a9c0e18671009e1aacadd8413100e1ddc1998259006604ea739cb9f153e039401b8e7b1742494c9f887fd16a21cac5fc810d1ce63a3607294b69cf72e7c54f80372646146470f8e7397122a7c5cf909f006e1aac3fe80e50eaa0aac0e1850d041539ae55c899b16de2d4472fd36116f908e63028238991f0a6c64783d09cab371c0914e4fac5233fa045c56f01150fde08783f724e92a169af8a948ca31a7454243d78ca21a8c6fc83d69c9b0dfc987496d861a1a8c370865112da0a6c705d5410ddd37f689c90a69be7323c08a4ddf9ce2377ca6b8c7e9bbf1b0c36486c51b32313496f8d929bab381c15a8e929b4f367450b4d9ba88619dca224d659cde1ae473d4d27930233fa252d37d094927b66f480c28b233a5406144c9827e1642097c6a5025d105e20b84cd150d105e2648a63006e349c34a86ab0ffa1ed4363851113da41e4526841722d134e6936806c9a4f141453544c9899229d2514c3cd05aa28a2681c20717b532b6a43831d05361b6c06b8b5e8c3b181430e4cabab1646ba11cc2390d3a0fec4c1937f085e45940f3850d24dd2946011801325fa075a51ec0ed1da514a651e852907462942649c1091bf92ffe947937506da324a5ced5850b492e4e14d960c95bb0bac17782a3018d202634b869b1a8919a604a80970cd11ec632287d08ccb44bc8c58d9a898b043c56e4443973a2e4c0e38bfe82ab1a6429084870d8650743328aa9101e1bec4048155015e1ec4221826701821312653c3c91bbd20fe27f9082874f1a6c1d395de87af194418a883f0d460f5a652c6a9203601b2650c7ff0d6132761868e6a99333ce40364c8f8aea25a40e981d523a2101c0164c8b8912087a639c10d05ea4d024afc183266e1ac417a8f91100922ee01d80cd028603ca1ebc5732bf6257c63990951176457c1eb907e991301141cb84cd111d321603b824e98bb39347464c598c2e314e17d81a8971f4a443ee875d054a19dc5c648339026041c06b84ba882307642088bfb05aa20ca208cb8f0822073c629858d29a214445eb946b144d314e2088b8f1d95312e286850f009d2e3e01b841090670a2c4378833171d1046145926103b2104416a8fe0978353bc6b84b438cee2f0259cc77f16865262484c9091671305680390750b76416a5fed0090b6641722aecd5b299235c223dc55d08f52fbe285839288cb1194061453d89ba14f25ecc51108f12ee628a847897571c740854b91a3da17341f84b7983862ac25b2d12f2442126a5afc6a522d64d8a5a1c6b926dd2cde5df959b0c16554a56cc1d303aa2de20cfc167033d17ae2f385eb08be466256ac1d905163f9a51ecad9147a039456a4847908e312c3bf4a6f94de39ca106c04d00ba08321a7d13d069d2b76ae0875321ea1d7c91295ef247129c60c187770e620ccca1593ce94cb562c3e04a4382fe2ed2154c2a927ba1d6c2cb8a418f4e509a505c2032bda13a2484cb372886282a448d12f120d1c8ea3e841c8e37471ca5f466f8b9e09e495e459981da1662229c45326850376343868901b913d67198e29078e38b2277c4dd0a7113861e6829088670c1c14d94a281e303c46514411968622421e6cbf905360f3427a84110d4e15ec346441188663fe41e68ffb0a0a141c4cd860d11f6076407b804f272a3d646d38411112110ce7fc83cd1ff61cfc5fc84f7023e13d4183829b0aea4a749348d8320a2467c2198340879b0c1c5fc8ff90f224a5410d821d0536404c4cd83cd0a2a143c289814502820d04146919f25721384277820b225e075c2048045298249a45629051261e584426d85e19162030a277c5750a2a0a6c277912f03ae102402294c10bc22f544928d828bc34c3cb088a6709b622c47b58a43191513be4838d3914ce136c75844e1860e2fe41e6814106823fe4287919f0a2a4ae4289899b02321e4414d81d929a2082c48484ef0d4e15ec6f8868d1aca1214906921909c2173ca7944e193360c1c5fc879109c217841f5836325923462277cbf9060e05041a0919f1336183470543cd860e2fe47fc8791252a086c14d901313361cfc27793df02460f3484180150052287455586810cde0cec146919f017a360c1df84090a22143421684d511620fa4a9d8a408cdf0c1c5fc8ff90f22048c14d9013210600540148a1d15561a0494a821d17aa488439f821b13360d048a2933b0e4623ec306877f0cde430c6c183bf081214442168a7109aa1c6c5d594bf191d19be286850b0cdd1c8e5fc8ff9060e1e4409180150536404c8418029143a2aac910899b1562241caea8611070a1c8c28b4791a32e4eb2391c6a7252a087414d8bd50d4a3fe45fc8307133615d428785030a1a142c277866f0f222ac448387232c5a37523c8c575244237cca8d80c68cdf19bcaec9543272a1e42464c4f10a7122465c881c717f90d2e354834b00d919e6922924a8187030c6558037018632ac4488c150cf2070c8ac875d100e39543554679818619e46568b5f083922464488add0a1e) (ReplayFast.packedGroup 6 0x15c02d955d04c6086476a453f80f6015c284805d00b63c1476e82e70432045c7918bc50a7e0954776851310461ea44648f2c8f53016402e805700b61b4479784551e56151c49f898d109626a229fc07b00ae017476e805b1e0a0b9c79181170432142429f41b5836a236a29fc05700ba016c78291990a7e3cbc3d48f2c91b701ec1af48d7a42e07c477d435f80ba015c6e241b58a1201ec46b81b506bb0d7c207835d290d06d65ab913d080601040da48d7881a2d5c10b913d0f0110ae4dc82fb18750f0e485898b05f6239203dc50911ae01ec1e1851300b2016c3dc842b1276476c474442b80b20174363842b24491ee602c805b126e476c470442b8f7a1d9c3dd90e12976236a1e1c8d700b201741e188ef131e43843b285130f7648944ac43c391ae1ee40a3807b00b201742898b3712720f0c12389071562182c9418e1487872cdc49c857500b2016c8f4956b085642942d18f9b1f423e7430583c3018524e634e805900ba016ca9989651f3d235e3dc814729b9208e844805900ba267c4a6896b244a43d4406863d0c82277c89e89ca8f73051c284805900ba26b44f489970fde49743dc87bb0fca208c14d934105e249ac17a82471f823fdc40589ce8fdf016402e805b123e27a447b89970fde49d2426cb9912d1212e31e8e46904b1d9c41248458a0654ca420cefd1e6616ec79447b7a7ca4ff489447a98da227a23b1c7b70a1e1edc4f18763222a133c28688410a061ea4416940f10991ea602c805701d2496c5ff88850f521cc4925484180b2015c43b88411272440492547638f6e278c88a84cb108a21ec072876320f920d602c805724951ede4d6906313c6016483487b7109645fc3de876721c2266c41a47b7a0de017402c87b709ce146483c925d2646262a3dbc0590f6e1ef43d787310ece3a348709075139e423483d848d0a36445c4cd88d6a11b4454266907d9336238283ad0750c124dea83dc9510a26220283ad11509a6266c289886ca0df017402c92250f6e1e94976885aa0d341a44b847638ec64382834c84d00b241a44a9899b11d243843b2872f1d1a144c4425069a6c2266c474506393c6266c47b90630a0a2582831c05900ae4384284876511261cbc925505f8b9e52b282ec911209f140c489504d8b0e40be35484108bff17fc019502b80c6019404a8097075540a69b28e2ca04b444c12546eda1fa1bb41775013a322094a10bc02b0b06085a0dac1dd036a085e10b8632a017570c18e86e09e6f077469846338c663cdc31b5009802a14142898122a00f073c5fd4fff83e21dfa7a6d3951e993e0e34986ab0ffa200c3aa87e31f060a921e9d54528d60f4a0e4c56b0bea07227fcc5152b653fd60a583429fcf142429c4ec394fe17d453d4b139d86030a2f0c4790bc12c26584852116253f8e59e8e1d02fe13027eec3e919293d8e7b191e49fb74dbc0194f91925e281a7bcc69d1b213d8e22e91ed0c1242da7acc08f23293cfe0e68c6b8bea31aa79cc7ab14593c761dd913126790aa60e6864106ea0aa2777c57b0b9a42943184ec58a1e11e2761c3ad226252fa73dcdc7022139ce074937c9cd72ccc4c148118d4a537418e94d9284a05bc40886e09ba7456c5164b138a362c4a657c03313de2e1a5d8c62b0cc52e1e6e98dd896b717348f2943c955f2d6c54e8183170d2a961378cae9443059c8a74a1b8efe00ca4f9caa513e6286c0c18a20954b2abc5d88aa49ab31d747ff4a65a2b230ea39dc5750c662e5c8288a64899309fc0c382010e76441a09fc4c9027e065a321c56b0c852e8634f9122973f133c30586c18d762ccc3604a5394a655d25c4d1ab00652dbe5b786c50f9a18f452685150a22281ca1c8a5a96df1a449284b5d81da29060e682ab144629043ad434fa5be0d3a5a8d0a123861b3413e81c30ece55641254a9f8a3a3562538c1cd0065285e31d92a8916f190461e47e1a93200ca3a5c3910c1d10a62679568846f070c119c51100d9021e34a86ab100a1f2c93994e50a421d2c327864d010e1522037c575143100ce1198513006608dc4cd8b5d142e01bc54f4237846608dc21446f9830e20aa11bc23316a208dc5388b891d06285a11bc513153d08ce11986f9173d08ce119823716dd08ce53887e117422dbc5c48b5d116e2a7c0c180ed046522de5ae87e117422dbc5388b89142e03a40c38bb50a122e023f0cb6f14e22e2434e87e116ba3c7c50b47e1916e1f82019c033142d37ce8d18df28993058c2644a4381ce290a1b0c49306c129f61b68a7c90331a0440c4adb95b6280a47fc3cd289111ee05d847a8aff15fc47f48098d2620226dbc16d1b6d397e8fa8b2c85e71a941794c7d855e44b25ccc57b2099077e02281de811302340444b7d879a4e8a509c3cd142529c650b850f153e29c45ae806f81ca01ba5a0c1c30a2a082a538c50f142e39ac019492d86da030a11bc99b16a2397c50b423587e63bbc3a9406f80de46240378a9f02fa08d45a88c7d0a062e0211ac2370ee208d211bca9f0f464c445be4235953e05f419782f516fa4c44a2187a905261cc4985406f953e05f41948b89033601bc5b780f71e9a2ccc78f8ba1046721e45be413b94e21ea2037ca9f171205f401986a1046a2d4414d806f05561d6c3aa872f0ee24dc49e8911080df0a6c09d83330ee21cac3aa9371279e0a9c0868677046e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b428a850d0f1226b44f48507059d08fe02b805b0c7e050411f432b91ee1ff43b090e085e74894474426384320d3c39d41bd9182492c91288670a12230a0dad0e11459050e03d80b3806e1ac203dc763123e02cc03d88ca816702cc0a0c1c7006502ce059813784fe00ca059c1bd00ae016c11d874921d20aac072885a80f701ec02e8141016604dc0da8885110e22040a19078836b02cc09b81410ec606d44c6891124621ca43af90e1102223a20dac763123e02cc09b89e3135a016402e923103061ca439790f50eea491c27341438f7a1d9c870881110d904de285805900ba04dc39490f50ebe0cac4f180b30d3a050403d90e111d239246fa94dd29b24b7ca1282f32272079c805413780f6224c41a8960816702cc03d889b0ec6249c0a0899f00b2017402b898b091a04dc0be88628167098c4d680b3028606f40da835d06be142c4a8435fa81e06d21aec05900ba123402b805b07ee315c382813705ea191c0be949514590c9e32f897e828705044cb81430fda1eec02c805d244a142c4b0414393c6050402c805d00b6050c19393a51f82273c30e899709960cae9128960864f016402e89910cbe25ea0a1cfc10f7a1d9c4ed89e30ec6017402d93a50286273c63386050ae61434285926f290d098e0de87630282016402e805704c6267c4938183026e12344c542cfa4ba265a131c05900ba02cc918872921ea49740dac997028305044f481b513c601ec281869d04c630eca6e94d9063a0a6c96f9425023e13ec6fe821120162d7c2ec8f1884c7141413181b50ec60b3c46888e1246203b439687a5251e2392131c50504c50b3ea6e84f12849098e3b1807b10e6050444d8503110e278c34e887b1e3e20b20dac1bd0a0a098c02c80570a0606d467f426384c648c4394875f21c109ce7c5936284c7137403d876300b2417443990e10eca1cbc746883a82831d8c0a0891e836b19e48704141836a0504361805900b606f491887290e621d7c93a8507129250cc47b8df3137d06f603d8892836b1d8c82781410d8606d42838df30a0624fc4d2864100ba015c3f98797084e0dd42828cfe836b23dc17d807b1126246442d414380b2016c47b9275123d0506059850713b6050428189ac828301ec36180f11126499491840f18c7a2522059c763123d01ee4f187630a1e142403d80b305221a8414d81b50a2603c40a09339028505060da80b304c60b9c48f807b00ba015c1398f23037a050477641bd80ba015c0de4273828e098e02c805d1c2a03c4059829b0d424ce4289850900f60a440da81438c5e126ca4340f181e202cc14d86a10a1201ec08c805900ba14540a18cf11c29050e08c801501220954167814e827b1a8456640f180f602cc0da850901e2247c02e805702863b74173813d1e463bb40dec32b05163c4a0a1c05900ba050c70a40f180f602cc14881b5043a0a6c350850900aa4ce43179487260a03c424d41b581660a6c178805700b6051c6dd412981d233fa059c0b300b2016c09489e9123e23dc8b9869912fd04a605989ad020327a4290897e816701ec34e8101025202cca1e81b50c5a559a0dac05900b6383a059c129020201ec02c805b036a21540de82631f0202ccacb89dc84c7016c02c8f9900b2016c1458f950656247a0dec10102ea54c49b341b5aa621a74ab3862d21fe05d45d2887e8253040434e807b0252559c316943d21fe2d6443f41298202051c27e95310d3a015c02d9363287a05b43308eff055a1a3431485090761040603d8129028e06d403d869d00b2017402d8f9f2ace09cc080805d00b2016c7cf807b036a438c0de90951f2646c47d38fb3139e1a7402c805d1b221ae47d885b31f6906d603d81290d3a016402e805b21fe06d47cf8faf212a559ca4990e51f2606c40a588f11f1a3e1c7d281f30656228a0dac07b028e04a634e805d00ae016c7828edd2ace04a49b190ff0012439495841298d3a015c02e805b1e0a559c76e90e310fe06f45ac8f2d19ca3c6c6c882b51e4e0a2c76884bf1e2628c4456407b80f60d7c0da85090252028c050953108b60c9c1ae842b0f6e4a9c330862f290904a613181b50a1201ec204885506ba04a434e851526c636dc678412990aa015c02d8f171e0204a498e917108e904a602d805710aa04a47668f0b214a3c0c25f83c288eb44a4014911a86bb01ec42a8263036a50f41ae917b049d0d7602b807b00b63c3c131943d1e1606d4284835d1e01102635084088857098ca1e81b50a1201ec02c80571dc23b8c1ae8ed8881306d428493ef0a2a098ca1e81b50a1201ec852840919e200a423a81292b0214fc3f7842b122514fe02b8f251e423b3c25f8975131614744b8447584c650f40da850900f6016402b8ee11dc60d7476c82ad1dad0d7636883c31372146c4cf4263836a142403d805900ae016c131816f02ea3b7476a93ef21fe14e2131c509036a01ec23a826285cb0ab487f4263a1723b7489492a70012009c346853b00ae017402d8f050146118422e8d8b11ae273a0dac5150a1201ec29f81b50d3a54c4a998cf104321da41728854836b14fc0da850900f6015c02d826306ba1ea442a8f0b1b6e208c3508cf0904701ec02b8daf00b6113c12a8f071dce151c2898cff01d221423d4c2e70432053c12a840c86bb01ec284853f06ba1da65ab913d292a4ccc3b4426380b2) (ReplayFast.packedGroup 6 0x2fac70881c71a46260467e83b30a16352a1d9c69d087a1c2c3aa85192a1e509461c423994d607846a98d631a460ecc61c8651047220421d9c29526c233f42898b1102fa039487d82a683c306d40f08cfd06e629ac538956c863f2d7401941e19ac606d418f84cb1a9629ac5c08601039a07841d98c390ea2144c588442b9c2231a21d9cd63079a4b7c63484c917d507866ad93830fba1d748ac8c39284a0c740f0431f8a16352c6b187d30be229ac5c0881122fa30e445b8751088a331a0dacd63036a3584061831f08ea0c7c2148d531702073453589811a450c7e34e8d4b063e354c4a08a6b19fa3c7c5e38c68863f0c7c6ad83b3099a1f4c2f88b4717010ece18f8d5b0c76560c67e946714d50c7e1ae83b31aae352c18f8c39085633f4634869d1e3e29aa215c5871702123c28889d2863f0ecc6ab856b0d3a0c7c21584cd0fa617c45c081cd092a22dc2888cc6892b1b2c5a143b38c120eca215c69d05360c74a128b6305a205cc5e241b5836a10aa23ac50b19f906d623a86a503320a6c0da4475a64600dc28c84751a9612545888e1f14d51256535946b24e111d62868c39092a082a215c40b085611d225fccfd28722c4223acc3908ea274c0368495838645643ae8807210a348a23ad1c3038601b46a98447981a00ca222c5151621109e01b84268857145458894390a2233f2213cbeb1d96354a205c6a9025d0fde204851107ed102635587fd0eaa45644558aba87ef00dc35587fd0eaa456461b927b18310f0e286806c876339545fc435f8332138439f435d86264dec169860906631a743718ae517b6152a195cd651cf10c9e0748e68845f3f643bc822f1fc10bce72e8ea70b763b0216fc1cd1b010b3e2d293790c210a0e30686110b420fa2138c5e90c1908fe45883e9018503be07782aa84774e6c03641e1a0622f120dad51117ba2b5a0ccd3cd1b960c4c9918be90d4a4a541e6829b0c42002c04493e08287049409180150dd9040616a80f7033639c47a640f1a47a086417a8331150101ee361865480bb06642234059a13e502a02ac07b00aa015e3fe80b280ab01ec01b86b10ec2438447b80570f6a1d543a3805900ba0154078810103860a9433e8505036a050c274893a836b016402e84e911850406078807b03c2015a078c51100ad01560788057100e1ddc3aa810100aa08640da83ff13760404283813f0432070c152829324d6506428a8e54836b015c282807b00ae06d40e181e18a26013a0dac1010eaa015c09f87b5054a19f40da894900f606f601b9002836b016402e84e9131d04fe08a81c3054a0a4c288805b9be60f4202bc13f00ae24dc283805700b6201c3bb89530f6a1d5402c805d036a070c152867d09d1015e09f87b50e56016402e8057244a06f4283924b0a2a22120dec05d00b21ed4912872b00ae24ec925850910ed06d608080f1050608fa02dc1e1036a070c13881bd03861d1c078805700b604dc11d42718e8e03c402b805b118208ec13f88a883c31d1c0788057137e07844609319115107864df874700ae016c71a81bd80ba01643da922511861cac02b8270836b1ed4395805900ba015c0de874701e2015c02d81b52a2e22a20dac05d00b21ed4912807b00da141c4cb413f80f6104c09f81b503c20b3c03689be859f017402c87b5244a1d1c39580570386050c4618271a496142443341e180ba01643da81b5244a104c0f0807b00da013c284898e83c306d402e80590f6a489420987610e56015c870924b03c2263c284888a83c3040402a8c8f11ed06d620987610e8e040403d805512b201b40e181431182438464788e08287015c02d876a827f1e541678413020201ec01b813f12d63b2c3dc92df118104fe03d803728610406080807b006e276c09f92368203276c03d8037020204fe65087e88203040403d803700ba016c4df894900da18f40e186250cf6403a080c07b0202016402e89e924a61ff43da8507064e265a080c05900b6050c3fe876102020bd418e82df11ed040609f89cf02861ff43f387b50ec21cac078805d00b6276c080856f0c4a18f428589490a2a4bca09fc1430ffa26fc09f81b529ba0a6c94e84850f6a016402e94230a3213ec2758996836b01ec07883290d52078494e82d5136e09c40da41e180f603c419486a9053e07841388e65013e4f0a0f0c07b01e20ca435482d5036b016c731413f8ae61d8407883290d4a016402b805b063a0c8c0da81e1253a23ac8f782ad1dfe3e5c09f88bb26d107861918325063a15cc0f0807b01e20ca4354805900b634e424a913f05aa3e5a0f0c48500f60c8c192831d05ea1e8c3b086a900b2016c11f850305e60acc19584d106ba0784a908bbf06c6128416f88e086bb016402e805b203a19847d1432b8ae601ec01b805d00b6181c83884452b32102c80f42f380f600dc354805b05e61344303959920310bce02c805d207619847d5410180b2017402b8961244a492c870899711261c3c47b40f180f602cc48f87fd0ec21f9c0788100859f017402b864124f108fe3da876100b2017411f90e105e508fe3b090e111c104067e083cd21c223da078c32b0ffa1f9c3da87550e8e1cac02c805d079a2fe44ed823f11960b3c0e180f11126143c08d8117135a265c562810109cd03c602c805d00ae016c92582a512c219ec312851101e10b3e03d805900ba)) (q (ReplayFast.packedGroup 6 0x1b2138c6a9036609c2179c54105e513d627a80c28a571a6c37342f785ee17a218dcbfd0b6216bc7fe408b9ac635d46b7808b19a50676352832521921b8a030cc8327d601840ce831b05d90f468d1866885cf14ac0fe420d841a0b9c14d929d05e24d04a6e87fd0166016c1e886051a310f462b986a70b2d0b9e14d82f104064d0417a94dd041a207c02d8f3d21e2346c36a92b50cda477c685420d8536016c10694dd19e617aa106c20d00da150c17382150e920a6c02d874f05361a8409e8bd51d4108361e8811b023e150c10187490536016c0ac81c303aa2b64927868f0d4a1cfc67980b3006e200c3f1820d1a2e1d8e79e92b6841b13743f3875528062d846588cb915c650342b78db103ca19249d2906101d608342df454387a20a6c02d815918c20bac17894d905ea046c08f854303aa2b644ad924f0d1e0adc162873f006e56ec0bc9369148e296431e89b08a870bac12582511a42150a1e8c29b07a11cfe39f86a10d4a32dc68a8cf324391cfe3a7829b02b22cdc92b873e8e9306ac3a481d5101604543a7cf3d179234523a4c29b06ae15cc353815924ae0f461e8873f99f617ae79e87cc8b2f49bc2cb82b30bd51ce601b85fb1b191cc63718cc9129d1cb61c1833489eb40a470384f5078e324c6f046f789264702375cb9d231519aeac3806c84772df40d98037298a40fa0d9c6a70ae60e3c14d868d085a08a411d81b300da2d9428480b30ffa1d5403681c3054a19dc3ff80370f6222920d9c1b3047715cc3358a19085a08a411d86f68cd70e3c2b986a71a72070c21682290aca00dc32f822914224bd4aec442d871e15cc353829b0d1a19ac21681590a970d5c5de442d8dd615cc3358d39038600dc2a586eb04761a9c1c785650ae619ac69c86a905361a3424993930c66462c2168b9c8dd708ec1c785730d4e19ac3758a188cd719ac0d9c1ab047606cc37bc6a7071e1bae2b286a9085b0b54216466b835608ec353838f0ae60a6c34680b30ffa1e8c01b806d0386552cafb9629225e488424d8509154d152ea65865e885b1aa4216854a8acb1bac47f41ab8d4e15cc335838f02b20a6c1ab9257047606ac286856486af074c1ab45658d52134428a829b016600dc40885650e5a1cc439c8aef15fa1bdc5f64739ac5233d2398ce4f15fd1cb6583943919f1159629c85150d5e00dc2b28d630e5a22747b6472d8a361cb22b2c5390a2a00dc2b285210e5b393c58445658d2a02cc3fd908722124d3417a8647134506ae11d81ab0185135e5fc80db018e063c84541ab8d4e15cc335838f053601b40e9823b24061a3435481ab17f2135c06d8c911162159443580c683571a9c2b9866b071e0a6c11d92030d1a49bc35481ab0baa159416a872c8acb134452f41ab8d4e0e3c98d806d0d4e15cc335838f02b20a6c0e992570476159401b86a91206143c0d5472d9d2a157c7434565843247e44b4834f121e33c21c7c5650a2a0e3a394cbad0c7e311a2b2c0b30ffa1d542b2806d03861c3e8ac8c1c8acb02cc3fe875500da070c8ac856504761e8c6158c3119ee030a1c7c56501661ff43aa838f00da070c355438f8aca0e3c615856501661ff43aa870593de456a1c7c5730dfe070c2d4838f06c608ec1a580b30ffa1e8c01b96290ae6128486d848511064bda37fc5650ddb02cc3fe86ad8eaa1aae8ac89308acb15cc69c85650a2202cc3fe86718eaa070c8ac80372bea197a2b2c0b30ffa1d542b98d39038645642b286a703a62ef4303d4f70d19159601b91a30a22159447a940311b908eea6a86ad0d5615cc11d81c30b2e181c9f186a701661ff43aa867105364a74375912f2442126c37f82a50cee1bb237fd4c112de243a376c0b30ffa1bfc3e646eb85360f341838e0a8ce302cc3fe8755038645641528a2d0ce251dc0e182a50cee45645d38c23182e191493b46ad81661ff43aa85730476070c8ac86070f4653542d183630d5a056447390db11c51ab630385731c9a08ec0e9866b29aa02cc3fe8755038645642cb92f707b62bac85882bd01b600dc35482d517f228b475c8e070ac21352355c3292302165a33dc0b30ffa00dc3e6938b0d8e358a33cc7b119d519ae0ea939900d919860ec804e8cbf1ab433586772299195611486450caa00cc31f803729721ac43fe8755054a0a4c338865f01da368467f93b518c1197e11484110d4a2c9c48385070c4b48843124655a7fe57da312c5750d1a057c448849a810f0ae4743405580aa021a060c0550181055602a81548c43015439c446f80aa11ba007c055001d184e02a86ea8bd301543a745d9a54230ea2cbc5730c0e165c2d145b3a6d22a1a2cbc6070d4e1af41bf859700060e2c97586a70ae6181c2d9857f006e4a74a1d80d7260a3a1c1c38a87123a13522d9c3d51d0d165e3038e8a8a971a9c2b9829b1df110b62a5859702b2184c2a5806d1f0a0e3c2e4834b05361a9c34685cf03de00b406d806d03de0a6ca52842d24d1165e0f185f103861ac4401873d03fa00ca2a5c6a711fe49841458e6e8a7f03a42f644fda73a07c2154c2451fe903861ba81cd0c820aa433d867d0b2e4fcc07044eb8ebe43d40878a0b2471139e1f99200899320948f141e18d9e07820b7c16d02de4d8a23ac6b91d29111675186b91d4d08e60f08d531ac608e46e183b385a60c4c198423994d6358c5c08c690472) (q (ReplayFast.packedGroup 6 0xc0e05987fd0eaa001473392fb03b600cc96f81cd1b6a39d42f642e985424afa11dcc3b2a5e4b5204ec5152ab5001604e80010d5208ec96f8411013a536402b800524764b7ca6e86a50aea0ba428a8b6500d908ee28a830d0476070c05987fd0eaa1c3a11dc30301661ff43aa8057061a070c532809d0f4600dc35286cf008e08ec2ba91a324be165c0ea81d322b20a9433e82930942495c20f836d083606d4a828c30847702cc11d87fc861b0c0c036830d062a51aca3d43158d92550a186c06d183a00dc0238c408607580c05987fd0eaa30ac8ac81c300da32d49d98d0484e330fc3e6409d80ae027414880b30ffa1e8c01b83d322d219d424f94791455027600086a9013a09c40d5883884e302cc3fe87a3013a48ec181803704e245a2181c6c70cea1b1467d947914d109c6539946b1dd10276181809d0d9609c204ec0b3013a1ff2181c0b30ffa1d5401b851500da070c115865e84e302cc3fe93530f99015e2878056848b2254a7e422581661ff43aa803700da070c12241db97ae2f7c8908ab480af143402782250a06015c9e6827103b6048ca6e4271844a013c0e186a500ae0a6c281954b0c4a532a122c5970cbd015e11280570ce2013a112c0b30ffa089496f850d009e070c356422f8e6e10644aa89f8845745647724225844a140c44a80b30ffe00dc286887d0fa10896000840a84470d3c02d42218386312a0c8c7cf033206420ffc29b138106469918f4117f213c4562418d88ea37a20b4c169076505ce0628b3482d34c8c0b4937b0b9e372a0b4c2d306260b1c9d89192820b1b1c64340c59fb208bc1158f1080fb363453384790c220c6c60a40598f1a00ca000c0c5020a000402c807d0a161a941898dcb0356088c78c410580fa155c99140c580b2000403e91a303fd020635495fd00d901f60008059045214d403e842d0bdd01f60008df10aea01f40368b75038602cc3fe87550a6a0884562407da6460c4c352800100b214d4354851103562b146648aa3012657fc1a08b632036090c08283ff176501660008059010201f413885a480fb00040408573078601f40b4408183860164286835f00fa000402c85150a6a1bfc2f7407d8002016435483d70166372c3fe865920361d540e19221257a53dc38b40598002020403681c3006e2fa41898dcb0366031403e9459239a27bc02c407d86be14d4352800100da03146d5822500f9031628580818a6a0d7c000806d1a0244bc1f788952996550a03ed12f07dd017637184610dc1002e49e92d518810006000850f00fa004c03e8001264602040c68dcb0322002c02e8be90a6a1aa46a8865d263a1834105847f0732280c44783f121a6581a040c05d00020c4c5f486a50a6a0d0428a820b1b8e0444040873080fb16c4000405d8a2600060008df10d52183402e83030a1a02cc3fe87550ffe01f429a86cf078206d4062815b1e6a54e47288e8309824562062d3230a6a2b140b986a50626332420985192aae00dc35483290a220d0407b84d5018a3df47b78fd5048a00c4798430381661ff403e85350d9e01741e081b50d8e013c0e1875504be1f34137d1592bc1097e02781c304771d540a1d15918810006000814302d314d42f7415b967a2992000c143006e01f429a86a90dca04943528be906264c8c6e58f1928b218342868275011e013ca1b87f9000246ec1114143862600dc35887fd0eaa050c02785111cce00cc4f794b4828714940a181690a6605cc28c83150d4601f489f81c3006e1ac43fe87550dc201f429a955700ba0ca43fc815b0cde0886a7b819c82b71aa40628e07082e13520a1c6a30dc2050c009865d0d461b8432d85250a6a022429d41438a6a08ea03ec07d061a14d41e690ef13c2097c0a18123004e0884286815a84bf01f41e690ef061a1e4203ec53500fa0c0c408407d861a01f429a86a51c923f1210bcb212c52341202ecdcb04be21c402e8217009e09bc1ccca030e064f14b03426f88aa46d210bc05d042e115428693d8842f017412f8871083a1aa4991871b0ab6136202ec25f044601745f4866280bb195c02e821700264bc41898340842f09bc02e822304be21c420e85350d52028433192af279a085c28884d10759085e02782170bd60772137c399044709bc111439988aa017429b805d22ae4bf4303405d90e200dc99185af0a820e6402e939f03b23f547f18fee8c0f4c8c189805d06810e662d788710d5227843038019083a14441cc4607883a21c45f4825f07721aa42d784d9075915062d7853501262b1212fc25f0a8216be28689e08a83097c43283150a6f0c4c9e68089014a004e01180131e6d0c0e4328315061a351ca9680892c39097e35188710a6a1aa419483132646372c6f885190a6e1504aab8303119a2fcc342825e860714d443885410a6e4c8c6f88313062a0ca41814541a64625b481883b10f110c0e28c86a30d52555c51d825f89b2031601b904b1efa3edca539021018a30ec516825f1c3e0c0a29bd32317d2431429ac5071b960c4c2d78509264614dc29a85410a061aa40278a0324924bc41a0805d0a0a223c26a8c9517223f722f5c0452c0d16c628a89e08b5f14242a085070cc1165e8ac95f48a8718fc59345418a12141428186a909aa141407b85410386150c01b80b30d4a4c8c7b787fd09da16743aa86068a8714144f745418a0e) (ReplayFast.packedGroup 6 0x354c09681411ac202cc3fe87550a2a44f403681c322b230e20a0cbeb028210442ba842b1ac202cc3fe8747048a01b40e1912f0c660d3411e4373825a161c6b08033181a14544e94141828235840008d6306e60f341398c3886e735840a080b30ffa1f5401b82450416070c9c18d5a848b14540964141848a05041e68c388283358401b82d7025a354c122857523460dcc6b080011ac645840bb87fd03861e8c1058c990a26241c558866b0b7a0d8c3088141179e1c6450e42459aa60dcc6b080011ac600dc8b087fd071e0b5c122438f9aa60dcc0968bf718710dce6b0812d0a2a01b40e180011ac60dcc89e8a8b18710dce6b0812d0a2a01b40e180011ac61a446ad851319fa50340748b6e86cb190436191511ab250ca10dc57523d218cc1a8840300321994483411785364d7c17582ed0436045c052431f86e6030a119c8070eee1ff43b0904322ea2074a31412d94d608cc285812d28d633f217bc60b032f1a841fd412d9ac204b4119819701862e7c6a982f70b0e08cc28689d285ef0bdc0cb81b50d8633f4a228d2285ef08cc0cb81b50d861a844c180330be230f2170c17d219e31cc1024197832e358458880e5025a02cc402872105c2042a0cbcb110466142c07b80e51bce04b40cb8b1105c305f46344197825a08cc26580f713d6376c35b86b90782042c38e8755054e0a4c6e88197237a187c0f54233825a0b846a58c691622264c61c8183063e3584a1c8cfd06ca070c11984271aa608a40e680b3100a201c2c78d230f961ddc0da8e0d0aa2442c19985230a3e11a417b4365a2b21d7440380b2863f30e40968c691622060c11c882b1a450c0614d82eb042a0bb49ef81590d422e4c1658c7d10164a7421780db11790b860968c691a962c441708d6305360c0417a82ed021a29ac0728fb8860304b46348b1103060cbc3b790870dae348a170c2e10d9e08e46b042e185c21a94096803718d2352c4af8b1085c3358c0968b111a9602cc40287cb18d2060c9398d22846306c49108cbc825b04b42868231025a0f341cc8d6101661ff43aa80011ac61b0c02781c30556142c383921b0f9908c61cc8d61025a143402781c30002358c34880370a161022096cd4b0732358405987fb210e00046b18365025a18541e19471063e355c1c78d52825b15141cc8d61000227341cc8d61006e00046b188270f26099c1b28231045202cc40287cb0ffa1d843488c391622264c14a93f102ee0c04a4184830e2a04b40578fdf05c10d961e683c306ca356a1e1c5450732358400089cc86cb0e646b080370002358c5b78e1f162108c62a283991ac202cc40287cb0ff6421c0008d63006e08c44e683c314260d945b794711c3e2c321e1c23107de0f0a118c3991ac202cc3fe875500020f3411883f7009e070c2cb867a84630e646b080011ac608c45f38ba911da2cea118c3991ac202cc40287cb0ffa1d840008d63006e1c4c61a8b0b1a3e19ec14a93f102ee49cc096823105c10fde1e68575073235840008d6318721bcc1e143ef873235840008d630d2200dc1fb83d783860f4e288804e87870e6425f8d6087670c9c3e3439994d62c444cd83991a961d4461c4399a22a132c1698a6b01ee27ac6ed4365961e229c6a4434d86ca2faa18fc6c3142e356a174c583004e087415082e912ce505218dc51100ad0c3e3fe88070eaa1ddc155812d220d0c3622f91d686072a240748d1a85f3280c1db42df9afe19246c3427391da00ca073c0e71689098e302885884b340ac89e8262844f40ac13140f1853603c204ac09523463c6203bce6b18c501ce0398077152a0a6c9af926b23f204644824217a1762b3c2bd8a3483d737aca268de083d31ae46ed40818102344c2c381eb083a085c0f48373063e2c9a10bc587083a0dcc02b8b2917360b7c9c241eb83d6344c02b8b4b1a7a4edc07741eb86ba02020f0c4d322290206689808103362c9c0768a0501ee36949ed858b0b124e12040c0810b0e015cad480810d96161c9ac8b191ae23aa40c187710f8e0cbc17a82728103015c0408d7318f62ca45a5818300ae4b446de947f189102060f08081039a551c61e408181022a7455782951b7a51fc5a741e18eb21d7487487d90d9a108c363867306ea07842c981cd0a0e2d9a040c94b054d015e01b80b30ffa1d543d180570102085c076830f03d5085e00280570606085c36287110731085e00280570b0e0c0c059831b0ff9020600280570b0e0c0c05987fd06361b14a14839880af00dc10b80812c520c0c05988070eee1aa402b800118c2020467f8183065e0ccc12c88030fc61ff43aa87fb006e0c348308d13006634344ae856f05021a4c41c8c2b22b2072c17c95cf038a07cc2e085c30c960d343104081800a2be400286a501661fec3fe830d0102089c63e931a81031d541d981c3010215a45608b250a562c121d9d15915810c0e181800501661ff43aa8575061a1a9465281c322b2552c15582a505261a341d98e7525be57dc2838b6487670c3465281c301661ff43aa80050556456473a80b30ffa1d541868ca50386000400282ab01da0a9433e80570d52552c3d192df09420d8c32a8ab4875b15d43548ca50c221baa186c1b306190e66365954a861b001418180b30ffa1d541868005060602cc3fe821706371f3431d8986861b19dc3628af7054d085e01b8005042d)))) (q (q (ReplayFast.packedGroup 6 0x2b1420786811966168c07f920b07ba17c40088ae1197e33a466f8055199d01460f58051252a0c1c963807d070e16a434086ee80fb07ac94a92c70a16266c183872d07762f0c3089183071a02641e1807c80a307ac15f829b00662f540288b3905aa5262028c30304221cb40f5805123fe34841df83130ca2250406185130a0a142c29c89cd14de38bc5e8431384fa144403695b30a16144c6ef4303a916424a15fc29b057d04f66bf813d1a250afe0e982152a464a5415f413d8a2207ac1818651128236542858d891a76030c1d1829b0d4206b4671869b1ae211e4711852120664a2417a813c8607364c03681c303da144c59380e5150507b69de80b283d7056414d854b253904ee0e1813a83d312c4a4041df8a0a3cd4096418d8b92174c346415f899e132c043815f1512350c1819361189e1bf44cd8c810a1e05f4597415f81860db467540f581d23d92043c0870aa603d206ec0dd249d03d6a1e869d0dc607ac04384cf018607b40c68087099e132c0f4808703be1a74371831305661ae407a815f109250f434486870c8e4a742ba88470065077e0af95cb287a021c26585030d3a4dfc1e581df0b360ce20efc15f0d12021c26584cf1b2e341c19c415f810e133c34e86e3287a0c4cae584cb01ea140c19c815f26fe077c14587e10797173c5b1415f8d720ab4346815f16ca16946834339810e133c0f580c30d3a1b8ca1e81ed03190be684a8ab710fd07b634e89af29d64dfc156835883d7157c043c0f5222a0be41459363010e4f340f580330a1e0ce42868555262e1f4c05f81ed26dd0ce617c855726c507b687f957b0b9e07b217cc0f5222a42b415981eb05cb0be40194087a15a1f4c34e808706720b9464b4339810e00cc07a9115051642b40f58ba11ef20abc9b74087806603d488a828b279a07ac11f808701862e8423b847303da4dba172c8650b9a0b9430f42f985164dba0f6cbdb03da1eca043d0ad0fa60f049b7808705660abc216860f120e363a132c0ed17ad07ae3e980f503b216840f58265047d07ae07a90ad222a0a2c34e8e790a1615542b1850f0dc6332c15a8123aa76369a07ac1eb01ea017c21540f583d603d42aa943c81eb07ac2aa812303d6115488a869d0dc64b6407a8477270d03d609181eb0fa642b434e86e3240a03d417c8a031b8e093c3078ce505c63bc42e5430d9c26137c74b42f982460be428681eb0fa642b434e86e3240a093c213850f0a0616e4101911501ea4b6428582f508aa118c2f8861d085216745f180c30d5e029c1f682b52a763ce44fc89fb0a520f2c4fe42f98ac607ae0f5812301ea1f4c1328a031ec60c34a1e42658c3a10a4a3241eb824608fc07a80450fa6168450181ea845f09946f041eb8a1a142c1cd41238abe133c091946510ca475421780f5099e048ca32886505f1048e28784cb099e030c091818d03d314341c94123899603dc07a84cf018606342d081ea81eb143407a84cb099e07a422180b5017a02e4048808d0672475485d83b723e200a49fd850f099e030c265850302460fa435c822e87d327bc211433981ea133c06181e90886132c05e80b9011a06341c990d925a6202c2878107067207ae4f781ea86731ae46ed89550a523a0207ac1e9088602d405e80b90122023434e87d30a1e1434285825101ea182c5d0841f0a5e0fa48d68dd70671107e28580291db60ce207ac50d01ea51948ea841e81eb030c285850d1162436407a8339818e0ce2221c1e9154a110c88a828e888707a42a98d31287a110c05088f2888734c4552869d131245c405241e983d2094a216c69d21fe17142e78c8c884f18b442241e98a1a143c285824b03d2109c07b92c7195d10ae34e80b70aaa1b8ca1e8455270d109e63388650c3a0e4c23e841f98ce030c43287d30a061a7445885cd1dde171c2ea90ff20fe0b8c34641e98a16143c28685530ac2157cae5841f099e030c07b85030d3a325c5b1818d007e451c1c990d92b42023408386b903d22554a4c8874883f157c267850d0a1621944058393083d108e6f58ca71bc9107e061818d28ca42d4061818d28ca1a7430f841f1cc21ae42ea87e0883f1a7420f85cd0e1a286a20fc41f120e198a20fc0c30c1e325c6f4441d8c261df220dc50d17dd10662b98605085e566c5ce83de882f140c096440b83363f1a204c7c7299e2cb2201cfbd1efe137c7dd43f7970635da1f7c1d90516390c73c8443167a1e3c5818d4c878717bc0c4439982b22a5410c8a851ec2544a02dc29b00b50e3eaf494a086e71b1c11c434d8a0e04b211ecf350473142409641418a0a04b60968513025a14542878cc71a960504061823919fa29f4691414194d6348c11e8c690282266c5f28cfd26c230e2130c38307224baa11ecd2314d60d341308239047a04b47ae88b30282133467e434d847a352a130c23d1a9608f411c86cf0a7254dc75b424585f62d4211ec50f025908e611c8140836b071c13f8451214105060a08d5b047a06d46b0812d0a2a01b40e180b30ff6421c3fe87e70eaa331c8ac863d054a30e414994ff0366355a11ecd61025a358c002c513000906d611e8d61028204b436781b501661ff43ea8d5b1aa617f428a8cc6847b35840a08d6329be356c50b8d5282bb458440387770ff6421c3fe87612b1e43cc786930122ea314c0ae8261015a11343a0414186e6) (q (ReplayFast.packedGroup 6 0x1424096855d17d90c060ef803306020c4c5b683152a8a50e418d87290522150c55a431b8166201c3bb80372022314c879861718050c56189851129950c4e01b938b060302cc3fe8755000200cca8387cd0cee1b14a788c0683bf1434005800103be33acb1882eba4be01b20efc50f006e45843fe87550016143403681c30a161d8c0ef938a80fb00dc8b087fd0ec21d54ae08295164e01f456842d785d63b9211bcac104662be20efc337055506ae0f581aa8017077c11b800b05ab142c139c0471ccd09c62c78c268017002c11b80471642000401b9161100a1f2c8f9911f14f509be5a0817684b7543c5fd42378a1e011c6bf8239008e35a402381df0a2a335c915931483bf00040238d868133011c620407d98b2518a005c0471ad1000602b807d0d52000405987fd025e1444023800a80fb015c00283d303860c6c03e8503013101f602b81df036600141e981c3046e02cc3fe875500fa299204cc12d0d8e02cc3fe87550d52026411ec22b0f9908de02b81df046e06cc288806d038601f405987fd0eaa08acaa4407d83a60a6c2828bd500f908de0ef823700ae02cc3fe849d008e01549a98270846f011c59086a5006e257c000804718e9077e05987ff00ae0c6ca6581de846708dc8ac41cfa38a516c54a4047808e190422341bd849632ac128415797f21414ad78163076102b694f8a1c808f0b540568157008e013c01b80b303861ff43ea938318b60f3467140478a26011a0abc15705aa30741398cea82af02b416a800118b502b6023850b02ae0b5460e80b30ffa1ed405685ff05aa161c0e792df29ba043465f8ccf127a45fc2c6812d038648ec02741578bfe0b5465f869514e22bd2056c2d519d617fc0ab8615015a45844768295046605da056c0ad05aa30720abc0ad0d9e0b546028300815b1a4416a8587015a24f4671856d171102b616a8047039e2a5417a850b197e20846674047806e06f4023825b015a06f416a8157183a1b0c0e780b30ffa1ed416a829b152a086493582f5021a06a4323863507e6489409685091d522ba20abc25b00ae08f405680b3100e1ddc3fe803705aa2284610815705361f340e7836914b9096e02b81bd05aa096c13786c325fd09be16a8587127a550a12dc0b30ffa1f5401b8a8f0ce60c4a11ec1bd006e011c16a820b05aa015c01b80b30ffa1f540de823d0b0e24f405687b5039e070c52e93830b264a4460d8ce70ad2337414d8bf9252a1a9c346810d048e327c26b8ccd259e04b47fd91a715cd08f60de82d5015a0f3401b8047183902b605682d701661ff43aa82d5062a3a3c13740ad8d9202cc3fe805705aa02b445087cc82af015c64040ad837a00dc02380b3100e1ddc3fd90870ffa1d5416a81cf0452316c980904322ea314c22680ad02ae096c4a28db50bd106f616a8cb505aa579405987ff047a0b5402781c303790c4e05993b30ff90c0660d8ce711da2d9a175c51118550b5628a851113de02cc3fe8a710bd9073e97d904d01661ff43aa87d5006e073c9c18c03079a45645d642578d0e095a15fc0c31c9611ec74a42638a221982106c261120108267e7906681170ebc04541bf9a32364c87b8ce8827b0a6c284926b00e604b408691c50f321dc43b787b5210e501427241198232086442689690c6a32142bd8744823b122426340ff863a5374352865121fe4d8c40884fb03fd015609e80511a0a144407f80c30a161b1449e8cd700aa35a44cd8c75262629ea07fc511127a03fc89280559b0a00dc02a8d3281ff144466b8d7d01fe19446c38929028103fe6be893d1b0a02cc3fe87fb0fce421c04c881b1b0d0266000812e80ab1b14a274051827a0a6c02880550782026467f80ff1a1a15bc08e8d19006e02cc02b86930ffa200c3fd8d1b21e21f9c3f190870fd65394a7f85bf14720bd431e81bf0c4e0baa08ec05101fe343404c8cff133631843288d1b031243c452d8187023a1454284820881ff056414d929d06ae06ac9f1930f1a3242cc6e180db0419026602882f71a3206ac0288d0d0536346405980570ffa1fec68d87e7210e53fc2868f3c80ab04f402880c3013203fc686856f04c6346402b90f100a9098e043850d0a06346c104ccb5125204b207fc159035634642868418813304f4028809918c21b140ac829b19fe03fc104929d0ae60d5c1318605173a346c9378aeb19ea14544e683010d322be417a874c841333fc6308d0d0ca2346c0c490f10d2e296c0c38c5f023a04b428a811b0419047607b89ef1ead03fe67f8d19006e02cc0d5805722d21fec68d90f11e7a421c51c834c8133030c028899b1a3206ac0008d0d21e215bc02ace3919e90146362805100aa142c282829b03d60afc5ea807d01860a6c0f582bf17aa05645de8539139a026435094870a2206b42cf84790e6502664e685390312030c01986110e722dec83b8511201a36e45468d5d2465015614d81eb057e2f544a0850b00aa141403e8539139a144c16a8a6f081501f6352831d0a262e4a02ac50b1282144414d81eb057e01445ea929517f2080c086805500521c5c282812d139a01f46748db90c4501f64e6812d053602cc3fe87fb0ffe1ed4843937700fa51c41fa8cde80fb04b44e69377291253ea02ad295048e2fe4183838702b2142c4a0851107820a6c0f582bf17aa07545d98dfb04122aac066811d0866) (ReplayFast.packedGroup 6 0x1c241f98363007247a493488611b06463462a843b00222752035c04f00021b1c02b913d0a2a144cafb9542806f037c26e804f0002015c89e800b1932003c01b93350ffa1ed4912810d00d6145410d807d231a053a03ed13d0a2a44bc6d982552b9901ae027800100ae44f42704057809e003c00083cd02b201ac02b400b809e003c00083cd02b2002c035c509043201cc8e287451a420272005c00b00af00041e6902e8017013c00780010d5215d489e800b075a18445cb84bd173a09ec87e404f809e142c045404f80fa0004035808b01661ff43aa813f00ae013c0e180b30ffa1d548ac88050f961ed4045849d00fa141409682ab046e30c45298c3a8117015c11e804e80df3d246154057800201f42ba91a300d6003c0378c9920e214440e185f1069e015c283812d0a1a4cd43fe875522b230ec16b8c8b185501be00786a90c22000403e806f00ae2ac40e180330186180c035800f266a1ff43aa82270d5501f60238d33000201ac03e808b01661ff402382d525be31043da8d691642578c1a6408b81661ff43aa800100fa01ac96f804f21f2026203ec07d0002011c05983cd0ffa09cc288825e80fb011c01b80eb011601f459196291a11022e05987fd0f46011c0458143157a4e8461741438166022c3fe8755008e456cae08b5503022b2a075c0b30ffa1d5401b804701d6050c0d38c1107ae45620d3c0b3008e06042c78c40830302cc3fe8755006e01ac11480010c2a00cc0238889157a45640e2815c8287011c31c40eb808e361c03ec00100d62a5417a82190166201c3bb80470352191c8e591f704fa0cb463a406b806601ac03e80eb038e011c99681ec81d7076c03ec26300d701ac03e8511044901f6035803300fa071c376406b80fa00cc0e380b310061cf401b8143034e06cc2888507025a01ac568827f040101ae01981c70ffa1d541528297053219f415588070eee1ed4007800101da03ac6868c611a3654fc883830f05fa0bfc0c084e9126601ac7c141b380fa00cc0e380b30ffa1d5415581a7054a19dc3ff8037036619e49c587b12bee03b457441b3800201f401981c701661ff43aa81a7054a19f433b87ff0aea142c282812d0cf21ec410f8cce834f00042ba800f194a2dd43548a2882870f34000407d8002003c019807d194a300455a851103863d5413293bc80fb013c0e1800f0066300455a8f550ffa1d5415580e5144d003e03e800f052602cc3fe875504420a92045c0471a1231841388af280fb01f40d981a7001e0a6c05987fd0eaa06cc023808b0416070c0a1408b801e0a6c0d9804701661ff4045825f00020a4c3b087550af631042898509025a45640e181bd04060b6c44f84890455022e007829b01661ff40d9804700ae144c12f400f8366003c04581a78d522784208408b8a1a06cc2888057008e02cc3fd9087000215ec04589470c8e361c8f9934c8117144402b8001001e15ec353868d090a02cc3fe87b50366011c354812d29d22e5427184e507e60434a938bf90821003e007850d000215ec35380e3034e022a071c68d23f225a4071920c834f142c007408b8366003c000857b0d4e1a3424280b30ffa08c42818653040600dc0238c4102ee43cc0e1820b18e9003e000857b0d4e1a3424280b30ffa06cc03e808b00ae08ac0ef80e3001e08ea071c9690432243a007c0010af61a9c346848501661ff43d187550ff600dc0d985ad0c2a00cc02382310d2214846778979185e32ec25184a10396573c071817706ce069c007423180ae06cc02385770f461d542d680010c2a00cc4e38d0919b6310c69a84a309420a540e5869501c645641b387c3038a003e2b8800e83bf000403e81b3016615ec353868d090a022c02b822b09e61fec843804703bd08ae3fd90870ffa1ed4023812d172a138c1f981dfa432191c9a68d86811715ec353868d01661ff402393930926144c47c825e80fb06cc288851504e5002e897834a8003022c28980010a0a022a000c07d0002537c05987fd0eaa022c005803703be45a203ec08b093a011c02a807c83bf1444115407d811601f4005829b252a2fe41838b492a824f7c1688681046234e2045c00b036601f40ef929505360c1c5fc808b00164b1c11e804f04661a04168850727bd08f64f79491016508ce35495fd009d077e0ef80b30ffa022c3aa87051855077e000808b006e58a4597808b245e51ac5b78af68117002c00081df00fa022c76f823c83574564516408b81661ff43f387b505223fec5fc8515035604b408682eb0466022a175c29b01661fec84387fd0fce25dc6228d37103634ea11ec0b30ffa1d5428a806d038608f216bcac3287230b2119d17f2aaa34fa03ec001001601f417585070cf501f618080b30ffa1d5400081df00160b5c63c83130c7a304c62d82330a2a01f463042d7860202cc3fe875503be002c000831305ae1454115c06d038608aa16bc0010016077c18083130166201c3bb87fd0ec21d5403e823705ae39b41198d1a85af000400581df06020c4c16b407d8002002c0ef830106261aa424e833700fa31bc91743138d5202cc3fd9087008e06ac02a829b093a0c4c18d8315066f476459743158c7a02cc3fd9087006e0c548658ccf104e141c4e64315893a00dca1c887d164a141c18a431b8c7a14542848a8d19d6333c18ad4af02590c4e6ca9439164e))) (q (ReplayFast.packedGroup 6 0x3f412c80fb120e49a41bf924c81f7105c03e82db037a15bc36382331285022604481311a62142c20b80250a1e143422892f1031e516437280fb03b5063e23e8131082e00942ba8907061214cc3928d8281f706f4206823307ea3da413b8017004e03ea044c18f060e02220c7c02508fa04c4698818f0a1a143c185846b1366065466c9419002e1a24167419588fa04c46988025031e11ac04f830b13660d0408a8215059e1a242f1816b04ad063e0ca818f061602941088adc826311440e182ab0eb61e9c285841725d2022a07ec47d0d4a105c012850f08a220f40989322804b009499184510a16143c07b80fd046606246f6402585b603f40de856f00fa142c28685190a620fa41188233004a069454981de81fb0164239809108fa143428784510a1615d418b82830b5222bc1c591470ace094c19d80fd1ebd0c5e298845914110a0e23e8575012e47e402c847301221434287932305061cea04bc0a10122025c22b405985b618441138058850711f428581c308a20a0c8fe808b06c64e02141c20308a2070c4698283055615843a983410ebe0bd48f1810286232ecc1674309831e0234049847d0a1e143499182590aea1cec93491cb249a00a416788d306220d0212cc1891abe1cea02cc47d0a1a143c2288059082e1a9412c83090dc6544436f8317024a122422d93e924990c2602c847d0d4a105c28784510aae14cc0988c9d06123f12098c5190261096623e850b0d4a566c286850f0d5e3b6c34485752646154c2aa89150a5e0cb4868859f04ed016623e959b0a1a143c2418ab12642096439d92ab00b112267b38f7309be3d0a02cc50b0a1e114407b80588907143428784510466062428584171eea06f476d840b20da0fd40ed447d8a1a0c04137803305b6114479f447b81c2022a23bc4eb0ea504c60e581030262087a23ac92d094d0e061c089aa88d70294184c3092abe2b72228c50f13de143c22844699d7a3abc70d44619c5a38a41e38e3288a32ae411b444da082137c7d44285a6c655ec78c809f0bb9000e001828509563822223c4b32229110e5808abd162a2c8c2f28aca8877144c0e54433a1ea10b60d49079043d10ae0e6830088530e1ca3443c182360bc203bcab900ed089e21380328303113c9264177844e05dc28d818086f30f041bc43cf878211aa1bdc3c106f50ea61e083a881870f3c06143c7878e030a213c5fb0185108e30080c287930f2406143a38746030a20fc4dd0a2d103e26e849a881b1374206440b89ba103a092c4dd0249100626e9128824f1374093412d880204b2202c4050259102627f812c880f13e409643f7880e04b21f6c4f702590fa6296812c87cf13b409643d789f604b208fc11f0259046e08d812c87a7125c09643cb893204b21e2c5a11b99015e96f805687870f345fb43b18c122d6a12ec57504b906660cc87888447468c111407380be01ca1d7c2751761067e043819e8643021c19041e986a607a21c1c3830ded0d862c083608113024404443ad959a26621c6c29f175d0e062c38972869f468c1a7436f8ae61a9c002436da25631cca1a436981da21e21b3d46509a608fa1abc36f01850d2e578830086732a6c50a8b851d062d3219bc6c72606318473992ec865b0f9c1e280c2863730ec59e91c2862b570c8124313a86e22d216bc2a3143d05760d581a501c2057216ac7610eaa456497c91e281d7069416b80eb05aa0574320859880030004550430f80022c720dfc001037d0c060008d8485ff000420442fd80020fda080c00102010bae00085b285bf000454342db8002363216bc00116a50b560008a6c852f0004668427b8002299a139c0012a19001e000800684e30004aa6426f80024302132c0011a49098e0008c5084bf0004930425b8002397a11ec0011ce108ee0009394846f00044eb4233800236e2118c0010e8508ae0009176844f0004a544225800256a2110c00113c9087e0008d4084370004696420b800231fa0f6c001196d077e0008cc083b7000467441cb80022cb20dec0011b2506ce0008b8a835700045d141a9800235da0d3c0011b3106960008cec830300046a24177800235ea0aec0011a39050e0008c1e8207000462640eb80022cc2059c00116d502760008be0813300045b8408b8002346203ec50d00db0004ad9406b81d24b4202bc31d001a4f34281829b0d4a0bb47248b932106177c78c404f80023fe2023c001181100461c08334801f0b7c6be400b892204b2002c29b0d1900060278513000a040c008800b009e000428a806d038605dc61540058002013c28a806d038600140058c4f22b21d744038011009e001400780331eaa144c68840378a26143c67f401181661ff43aa8001009e145403681c3001651ac0d5400180020014005804f001e011c35488fb1b0e09bc6204001802204b402b80370002002c00780470d5223ec6208c7505f64ee201bc50f009d000601b82290016003c00086150066011c6b389a1187631b42fc90f302ee06940ae4057808e00146c34037800a002c02380370aee02cc3fe875500661f3412d9538806f013c28a800b04490016002804e8017013c002804f0a1e0044005812c80231424027400b89ba02cc3fe87a300164ba4027800100ae44f428a85132bee19ea005c06b001e000402b80b30ffa1e8c0058c990aea0f0430a8047006e) (q (ReplayFast.packedGroup 6 0x12a42e882c10f7e4da47298131184a014e0ba85dc8093266c3048ab9222a1ae42598091011a16444d790bb076e372c0148513236604846aa8140805f29eca098a828023004404380fe802300040978004800308a44cd810117f20c1c1e680750d4e01f400080712a2237e489c81fe800301f44cd8229020208ec000850d00c2266c11481010332056402983cd17f2016444680a100021434206807d00ea1a9c07b823b060e4a5414d816b05a21fd4033891b02a2058c16f8211042a15cc2d285a926f223641ef886b009200bc8148ddd1bda378c13380aa800308a44cd810100ea06640298059079a01f420f800106de0044207400185be0c04035842b000206ac0d98a430131019e5fc8229133604040cc805300b2058c183834080b308a44cd8101079a01f403a86a70332014c07b929504222fe408683070536034c06d82d105960dbc0c6822500ce0c0416f90a91c0e016428681be80fb0f3403a899b0452040403e819900a607ac11280cd0379019e12982df00ce072c0728138819b142c288808903b501f64cd807503d608a4080815680eb01d400c801513360c1c94a8211079a0e5411981bd042a080c0ac83ad0d020c441a5407593360c1c94a8211079a0e5411981890452040403e823b01ee009403a407da52a01f44cd830704220f341ca8233037a080c5fc810d0a1605dc31180ad8a22076a03ec99b060e4a5410883cd072a08cc0c4822902022fe408f8417028203cc11d807589aa3dc2038c005252a327c1238215000e2fe40ac86a7047603dc03881dd0ae60dbc6fe84d701b613547b6802d02ee0f4a038c1c3000e0754035c225047608ac4144053882e014a030c30103b611ec0194053853600140d386c3079a06f40d4805306020d3403687f30f9a1f9440f94ff05b63d4410f827b1551014e10f80070d8606f431d87cd05fe0b7a002c00704e60a6c935805316ae00140668041031d00161398053238a0864a458b5703862a5414d926b283601f4180800700c20adc1478d21075620fc85e80050af623ec6e3806b067604b4075826f0d862e32030c27300a6471410c948b00c245b4175406184e6014c5ab81c3053649ac10c941b152a01f4180800701a60b14446834d04de038c2bd860d11f636b45c6405384e60a6c935821928362a54815807d0602001c03a80ad002a01e4038888d04de4d7c1898399080a18d422a80c701fa018402940ad800e09cc03a829b24d60864a45902b031e036c06980ad103224d20c7c29b24d60864a45941b205624144268935107e02b203ac273053649ac10c948b2056001c17480150052047c03a807f0122063a03ac27320560ba4014829b24d6036c00a8a950432001c03a935f07fa18d4323902b143a0bd416d821d05bd0ba610c800706d20ba41ff952486d30a6c10c8a95056e038c482803d06050cee046900903b90ce63cf83ce84e701f4112822b0602001c0e5820b034e1f343e887c721d21e9419c823b01160db499f81a90a1a09ca19cc50b043e001c0e581a9299e0b7a10ec1cb0416069c0be8ef680fb087419c81bd0456022c03e87cd101a207c3b680070396069c8d38a3d1036070c1b18eeb05b501f60458339000e072c0d3821f00fa08f41b481a8843b001c10e8339869e016a0b1c16311190cb601382a121ae06c4a0c888c862f3aac26f8eb2861f18f463c430ba5a21762116c19b061227cc41781c704590c267e88fcd09be3e220b0caed02c22e32178c35517750bbe17692dd059f066c5198bcb06710a5e16d869b07462722141c6c7082d01a6034828b04be367c12042778116095e97782de8463161c02d8050843b06f42c38615093a015412d40fd81fa33fc18782971da504562ba80e3285e045210dc6a5260d07b637487c081fb082c07e85130d4a143c04581a91e3e0b7a07ec11d01fa1904180863d037a15d40f681190a26145411c8271034e022c1058103003e0bec14a820323c61b643b286470f76139c318411d8a26022c287823901fa07b40d486c7023907b628782390352146c10f41439b6a06aa059c0b3028610ac8e14119800e0f0c10581190201041636386cd19c204120efc02d043a52340dac637032b116c926418fa49a0eaa08cc29b04721b1c08c81b50065046632280fc8203011c003c1010602001c08c94dd29b2043408d82030a2a144ca1285190c76063a02fc05f2445063e4b1957d03d9046600392df0379001e2878239034e1b0c08081190a2a001c10c926b05de1a2417a9243035209bc3238a9e800f040418081bd0ada1454003811903b60fd414d949b05e104660d48101060203f408c81a70d8652f208cc0fd021a069c92e818f07e606f41e68118831f0fd492e94090435057666a81a68263113481c4101847244f40de80fd009e143c04440fd8a2a076a07dd0f5210e15ec0d4821f085a0fcc3188da30c8e38ac0d340898d8e0fd484d842c80d72234a0c812680b3022c47d830105be016407480fb082201ac08180fd118e0224a6e40fd81160c0428a826f03b605741ba86c3284103ee045830100d6040c1e6808917f10166180808b05be23ec0e5810100b237c404082250d8a283202cc0e90602016408183cd045608945064089821a046c28a81be80d70a5403580e90b124b9202cd2d10b122612012c47d082e009402c850d0a1e04c4044824b0406) (ReplayFast.packedGroup 6 0x428883970d420bc415886be800f30ec57f8ec71a5d001601981cd1881000602b8001000a00e40a0800700d209c2003c069043e001c0128527034d009624686c7101a43d484380070f0e009470c81a6804b0fcc012864724d206f449181da80bb501c0a0400580ce001412d402580ae009201ac35706c900960008067004a0014034826f006a072c081830100ce098c36687d121d237fc0a140358002082a012c411000300e403080390a16009435380350002159201ac03500d209bc06980b300ba02240de405d806a01a413780d304c6009407d880c806b01a401c802529aa09ec23c814102ee13bc55f402580720174033807d004a022c2888387177e01b401a85f718aa02742ba91a323fa49a48d083e501a6144c65989f103010276033806d006a01f401c80250a2217dc62a82db101208cc04e806d006a017401c85110706113c20680d280db00e402e806700fa0094045838705b6033411980e32b4600e41c380cd037a15bc288806d04560e7c40485f10b7e1f343ef40e380fa019c01c805d004a022c1c380cd0466062428882db1012027604e8140819b09748fe4035806a00e402e807d00ce06242ba91a1004a022c6e78387177e0f445de90510a22144c39d825904860d8440090c322920d0201ac05d00ce01f4012808b00720e1c5df85110452161c16d849d019a15d48d18dcf16ea12f493491a1177a463412180d302ee13bc42085131d3a00d407190c3249a0d141bd8ebf0ef61c0490790050b764162071c34306820ab48a482b72671033602e806700fa009401c851105b608cc066814081a7050401c40cd80da06f401c880902ee02741c183f302b90276036809c81170b6c308822716f601a404540ad962602662d0823e80fb00e402e807d0a22019c04c8647046615d46e784bd24d244bc0d88141249a028c1e695148133026401c807d0a22019c02e81891b9e44bc0a08195079a37ba04cc07d00720b6c033880900ba026428580ad1b9e463425e40ad8072144413880ad0072144400c85130109026601c807d0a2209c402e838700ce0264aea850b066a00e406682da813300e403e806700ba026428582db00ce44bc01c851104e2033640480ad828202760de840b02ee13bc83586fb07ea069204cd12f00720e1c28892690a1605040bb84ef030241cc8298f33084202b401c407d80ce017416d8611044e01f4558818904663fcc04c8a352262169a04cc2db044e184401990650746071c04e407d85b6089c308912f077601f4753408b88f209ec82d807d8746087a034c5110071019e030803880bb00e402e80618a22001a02ec1a70d8623ec1808039006622dc05640578a2600e604c80570232022c01c86c3101e1e9c10f823b251d015e0348102809f1b0c24386990de100e601c8271007201b4137804f082e016c081805703860a54152875b0f4e1f2c01c81a903b601840d3808b043e436c290956080af00e4036826f00b6040c0278417035201840d3808b0d96241c1b1829500ae01747a882db0d2e087c54b89c90b6a19fa02ec03900da09bc483804f082e022c23c827b21b2019a02bc039009e105c0d48061034e148410f404f809e040c045829504ad013e01c826f00b601b2023c3f3277604b201cc07d007209940238103043e145402b40478002001201cc50d007206f431f808b043e011c02781a90396017408180cd041608ec947813b01dd03360de863f0002011a02ec039009e017202bc057011500e628680388157036c207409980fa069a01cc34d0352022c10f84870aea18542c384130a3602649f1838527360b6c34d80ab074e130c1d2803921b6443c3d0846321ea138c1f98637231a10e201cc51b090e03343e387a30f6a4a3c271803907f21c9c1bc40cd8a9a1524057846d0f3a1e6c3bd878b06f20d2401c883681571eb43d787a30f6a1f24947851514a6072a04cc1a9043e146c045857509a202641b185a3071e184407d87c50a92118c11f40998352087c28d90db0f4203ec14b407d843e022c03e84d505be026407b82df268a1e8c3e3809901d206a417e81cb02fe14647a99323033502669b08119020501f6286800680eb00ac2074069852a022c10f944305bd015e11d81a0800f001c030811c800f001c030823725a1001e003810303b60d7c08c80570516011c01981cb038e0904034943f1b51015e13e819104bd001e0818001000e018403a805729ba0434a5981cb047a04d203ac007046d01c634383cb07b649ba030c22104de01b4138857500c201c4081822312d2231c8e882a107ee0c42038c0610472050402ec1cb00ba022a035c3f70059019e24e82df27f2136c0748f6a80c3019c3ad87a700c2022c97682de80cf018404586a504e201b413780670a1e072c08a84c50205019e0338061083d019e08c8103052a09dc030c06d04de09c403080670206043c21d40678aea25a409f83f30a1610cc3a94061843e1234036826f0aea09c4289806112d208d409f40618206087c246806d04de072c23b8103052a087c036826f054a070c6e7850b035209ec8f0405d81da068410f40598bba01742774049a22a2ae402485111489012602c8609222a111c28886b902d20afc2c890bb00922ae4289814110023d3c6aa4059a22a12cc88a84b50a26445435c869f0c122ae42c8833f0a2242ec2e385d50282))))) (q (q (q (ReplayFast.packedGroup 6 0x381400d833f01e6053c080824902064da40b88ac8820706242778033005e3fa482381cd001d03ce000801b047213bc88a937b07ca0f8c1ee8229067e04ac8f3814d087e000400d84ef222a0f8c3058049065203cc7448e7f0a8e02bc0c5844119fe469439a837506710406000801b047213bc88a834326f60f7407f8e05067e09b40a782a9126a032474489c51aaa415462e40ff8002266c000835d00020cfc1a1826d242205b4702881901fe0a3400086a10472051c20088691c7d03fe000833f068609b4702921110322f1c350816d050e0be449a80010d4208e420080db185103ce2f883e501e503f602491150a1e134a07dc049094e1c2411c89ee81e7000474286b91d6903ae02481e081c7108c53d400380060002069c04529c50126000911509660122066d56514e901260008141019a012488a86b90a26133455c80d309de038c2c890bb077a0eec0508029111a3552071c001222a133455c8bd881a7000488a84cd019a012435c8ab928ca183c2c8851100ad03369bd8000816740a40178eb2814f11a404e80a7062e385a053c3c90619027675983c91d39025e08d82ec8117349c6954089833629bc6e0408381d20c9c5d5406d9a0a34cc63a8f5d1b0d019e98293f8805f00bca2b8a76805f149c01740439ca6369c81140398a1e2ee2017c51d14c1009600091150d820004654800100ce1ad4289850b007225045d08511005e12bc4678025008608fc2fb82bb00d1010e000803912821444289802f095e0094a6891150d6a037c033850b174205043638bbb0a5e0fbc70e8828805f000403391150a26142c0cd803912822e842f881410a224cf425d8687008627dc1df8f630146028404b8d21257620cc49e953b006600bc0368e1d039a4e9c5198bca80db066c3638403171a28ca017c001222a144c285819b00ce4cf401c8ba100860efc05088332a76250425d8687012e17c40e1802e8087000403391150a26142c0cd803912822e842f881410d8e144411f84672bf217dc419953b006651ec02193a726de070c5c68a7a8087000488a85130a16066c0338511007208fc23388332a7657e44a0812303b2010c000406780021ad488a85130a16066c01c89410be20504363851106c612b425c802505161bd4a68807d0d1a15a40339211056a0ae4177406780024454145953b0246010e70e8fe480730004289850b0a2200e430e805700c21ad402184ad0b360f14012807d0d19010e5dd83bb047d00e60008b73000201b401c91150a26142c0cd81410a222eec04484bb008627dc47e83b71ec602440508083257620cca9d80668113000425780390a2607442888df701be44540368bbb0d6a17c40a086c70a16534423c828b0c1e08fc4fb94eb076e3d8c2e885d5155a0284067829b21562234167830b045a0582021c06d0085019e00081d9222a066c70e813300cd01b601c851100c20f14036807d855e01a2036c4ad0a220f1401c860f031a01a6000911505c9019e03389fe80c332a400040398072000488a85130a16066c01d8493095e01840218f1d076e1754690803314de2f2a030c03b0a1614440e18061007a17840008683095e124c88a85130a16066c2f881410d8e144478e94eb076e175455680a1127a4aec41980a72a762e345004061800200ec92484930a26144488a8ca30362010c03683b68087142c28885e08073000465484ad0a260096000803b222a4b642858025128210a40218b330b3609843464025800200e401d806900c201f415a82b124220bb4012837d1742142c88a814109de066c96c84b90a220d8c35082b914aa1aec34681dd005a17c41f0856921ce33643178089059e09f486f892f0885022636392dd2a5e2da40e6806680fb00042859115033612e4a9d402580024454285819b09720094a9d4069800200e401d911525b212e40a0850b0a221a743e98a5501fe077466c896500d233943928da280d3000434e896517b6183c1be92eb005a086c0ce862b024a52ac37040618a2200e401d81410a160184000911509de51ec019819b0d8e1a7c5d086bb072e210c23c8e530be20d4451f8127187a28cc184406180024454288947b007200ec01992d902821b1c76186a1265229541be81dd005a336461482032bae28b461e81fb140100ee000850b0a2212ec289911500760dc402b95f920261e0412940578002250423c403b8976144c01d805700d20182036c0911a421f02034c00112821fe2030c00100c21afa02bc001007612ec289803900ae010c35a8dbf11bd015e00084bb12820fc435a88ce8077000401d86bb0d3e0fc4589403b800200ec25d851300ae018634f823f13e20eea02bc03b047e015c2e881ac80af12ec01c85130d12237a01dc0010a22144c25d8ba100ae0d1c048803a80af00045d08513097644541298d21007708fc4f883be8073000488a801900722e841c484bb008200ec129825104d247fc690803f877e08fa01cc0010a16144400c9115007e12ec020803b0072094c12883b704d2467201fc50b0a2211e40008045007e0944129826909720e440a085130a1600542889115008617c402b91711a4245b444685dd014e01a40308b2e80d300049b18ce526560b8c2e5406784123fb426f8f8e80c31b1c030952f153230f458a40618a3a3ada02bc74b0087000435d869f162500e602185e0804b) (ReplayFast.packedGroup 6 0x6ac0208091011a0edc11f86dd08361a340f4800b0bba3adc00581ab003a54ec0664145a7820c6a09ac5f10615017e048808d011e017c128410f812200ac1db857e808300ac04883b70176010411f86dd002e008c013924f2aa600ac0d992eb0d1a02e6207834c8083142c0208091236e3adc09a8140808302ec0f5804102fe02e411f828f0db902e604888b8808307ac1158087017602e4048808d00560ee4307823f0b42063c02081410bba508c1598fda80831454aa9403f807e009401f84b51bc900fe01f804109a63ac2067c2af0bb501066f28041028e5712020c0411bc9019e3c2859b00cd010601295c4807f00cc02a80cf1bca395c0208e7b01ee4fec720810f03e639dc28a8dd71d0a09c40bb8169007d033e6f28055019e3a1403682af03de03dc9fd814502ee53342ef8d4f07d5051674282b3043e00340a282390a2a385c277831704e24932036c26b2a1607c200dc01b00d9010e00d8042850b006c4da41ed803607b2000c28500010c3600d909286174f24000430986ce0002183d51d00010c0e00d83368603006c1874087810e000217fcaa500010bde17b800085fb106400042f980360c0a091c01b0245057e0af800080ef01dc000416f82de0002178c32b00010bbe24a800085d70cc400042e9888a0002089c01b02250b9600d8d4c85c7006c96b42df8036565a16dcf6300010b5e1d8800085a7187400042cf8036288400042c59ef20002160cba100010afe32880008577006c6d342b9803627ca15bcd0300010aa6656800085433224000429796be0002147c01b1c4d067e000801b033d0a3600d886e8517006c98642878036331213dc01b1a1d09de00d91ae84e7006c56a427180363482137c01b146109a600d8d9c84cf2f8c000416782ce0002132c01b22e1098e56f800084c32f6c000425f803647ea12ed35b0001096e00d8cc284b3006c2124257803654d212ad4650001092600d8a04848f0c84000424380364722120c941000108f67e580008477006c58b423780361d1211ac80b000108ce4c18000845b006c4be422ba15a0002113c3fb0001007e00d801e844b006ca704221a762000210fcc6700010876abd8000842b54c40004211aad20002105c01b2a510826a7a800083f738dc00041f9885e00020fbc01b22d907d69bf800083d71f4c00041e1803609520edd3290001075600d91fe83a3449400041cb8d7600020dfc6b7000106f635a800083671a8400041ab8d3e00020d4c69d0001069e2668000834b006c60741a1803631820cdc01b1241066600d8c5a832f006c5684193803631d20c8c01b051d063e00d819a831b006c517418b803628da0c1c01b18f1060600d8c7682ff181400041778c1200020bac01b051505ae305800082d31ae400041638d7a00020b0c01b176d057600d8c7082b3006c64041478996000209fc01b1825033e000804115a6390473b81f91d6a182409f8ad3258e092a020c0010c1605640ae8041035e3ad4a1d8adb01a2033c0a3929d2589057600d80011d6a39040fc8e7704d60a2c8d7959b10163c220acc0010c1605640878e4082b3000400d860b02b20a2c0b0415980020574305815902c33ad472b81f71ced0576000894101ed056600d800104863a1459981591cf6233c2668d4f07e1056600089410002006c2878d2122e2204c0888b3304720344067930505ae177494e82d10aea2f8c8bc4151881e08e20a3c147261e05441f54157837213f20a8c3bf014607c20a3c001035e2b4c2cf837f028e1a7c9828a512165051e00081af008213f4350930482872dfc000413f80360734437413b803629ba09cc197000104d609889d11a8504ce69a851d1a5104c6293851b1af104be67f850f024f012457c412580922bca08fc04913f5047600d91b882370a6c176810d259e046a08cc01b18c9045600d88c4821f395c0fa8eb4821706ec2804103801e0c7c878405380021a7c4d783b10dbe1b841da80528203143c4f740ff821a45fc08d407b8f9655d40a040558002133401240498066000402a8cff010e27bc68d86c300f63414024850d2bc901ee000801b18c2296c0438d1b1d5a30ac286807a80ab03fc00d8c61030601543b887c7065e0bd400086a119ea296c88f94cf0a321b8c68d405580363184395875513de36848ad82ab054e4dc461581cd05260434935805481ff006c630818306661dcc38f801b18c2060c4f7810b14b501ee00d8c61046232d45eb81c700f5022600d89ef011101260e689ef1051006e00082d3003601244f78049003603f607b8dda81f70c7c520401b800205a400d40eb8d2e1a6469b401b8002266c08180fd01f6000400d817900920404361937b0be2145465a80eb1a0a22dc01940eb80022f1c07540fb800203f4081937b0036064c0bc8515000217c407d860b28f603fa07dca4d0092296c729892d0aa21f1c3d180fa82072a2462780491a360a54977823881fb006c0c98c3b0036064c53a80fd047104060748bb5047103ae07580490036064c0bc8e85010633fc5e98cb481ff00cc3618c3d14f503f602481291d9233fa075c001222a03ac1f2937a81d7000400d819301d503ce22e85dc8037000407e800101e603fc00d8515067e0d0c1368049232e467c14680b5029e08e49fd85dd249a3552079c00106ba000411c834326f6182c88a86b301fe)) (q (ReplayFast.packedGroup 6 0x6c0fa805302ee0184175831d064a0f947428087034e0f8c02f85dd042a105405f8033003607d4029817705d60c740b580a5145a2924a3d848f149502960308053034e006c0d981c1003607d4029817700c20bac18e81a7010e04a4065405f81f2006c0fa805300c20f9474283e300be085420a801b03ea014c0bb806105d60c740d380a5017f04640d0818d26c20692052c01b010e018402981a70366333c0e08a4c80bf006c90380f903ea014c0bb806105d60c8c18e8325010e069c0b581b3014a099c05f818f04f603f42008d55249a269c01593391406017c1308293018a526448440fd80c2006c0fa805307ca3a141f1817702d6009c0148dc700ae09840ca862b0216105402f8172817f006c0fa805302ee099c03082eb064a0c8c052920707ca021c0d3816b017e05d407e8dc700ae18ac02f808881fb006c0fa805302ee0bac1928323014a481c07c831d0802355400d81f500a605dc03082eb064a0c74200810707ca02fc0ba81a702d649344d393fb1406017c57d40f9803607d4029817700c20bac18e8325010e069c1f283e3036610e410a834d0bba481c13386290a2a015c00e8121031e03dc57d40eb84e2516206bc0592845014e030801b00a6021c269405380a612cc03040cb8036021c67f8ec91875014e00d80cb010e035c00d805304a9035e5ec859080a7006c065808717b2006c06581f5010e1644029814081ab006c0fa8b1f1031032e00d80870245027e200814e80831154903401b8036143c00d804104c627ba02bc027036638fc822838c8083006c131850f01f9008659f8a7a8037006c12e818f0179006e00d81630321006e0d980610036161c02b81a70042010404f81c31b8e2cac088829b26d228b48e1947b01931454044409f803600cc0e68e3a808306cc16f80210082015c0c78061034e20640f892c7004e00ac14e82cb0d1a0a2c20783c0804304cc0d9805700c2008416f81e10476463c0b280270052007412d83bf07d6068c01981f129310086908811d0366015c00d858700660084083809302e2099404f8ab329320324467814e813f0084083809f00ae01840d3811d036624340f8802b02a103260d980f929320b2401e92ea8043015c908811d04ba06cc01980d501ae032c346814f03120084064826d04410086908811d00ae01840d381b30066032c0a78189011e008400d858701ae30a40518117026a08e40858ddb05864b1c73e80eb045a3a2428d81288313009c0f88277021504d67f3811c8267015c03083e304b9047602b8061034e0222075c02f145a3eb481682d9202d015e00d85870c1e097200dc0610266134c00d85110361006e09a8133031203ac290801b074606040c381e91d11006e07581890a4204d4030813309a6006c0d9851100ae3a1423281990df2061c950829b035a40d408e8fc2826b0184099813509a504ce099801a831303ac00d80611ada04cc26983a30312528474041898312432c6b89037217640f428895f1028103ae00d8d2b1a8634dc03081ef034e0464531818701d6191c3248d3b0aea52842808c5c81d703ac62f814083df0184269813382d6097200dcd69026601840d3801b14f507a6030811d1c4904ce03084d3272e01842698e8903d204cc0a041e9826205020e9c465033102461de80910142085a0e0cf1f196902060408a78836335e423c93d51d0902c68ab80b109010646459806082c706ac0bb816282af0ecc7004147830e020a09ac51100c2069c23c8e531d09048e2698060821f071c803410ba932214c0b58dc681f3214ca4c816b140503666718ceb0c92337a05aca03008a0e5c2888bf080eb062408594ac80830b34163829b0485008e06d80d90d19002e015800b05a60eea00bc1ab02fe4d3a005c041047e15e4005854f2b3a02b2005c041001605d411f85a11fb5002e020800b002e15e4015802700462ecc97581c1041e06447ed4041840e05fc00b8027036608fcaa9802b0172055a018cb1b08ca2ba2005c02500ea002c30780270046005c92780410b5200c401580170046009c966808d0362326c018800b0082024401583b9047e00e423c832d06990106aa984312aa602d40208437017d02f609d8134816b01d401880910056002c1dc80bd016a08fc01286dd0b42523c0ba4031806201d60d981ca8063005c013802501f2002c3078075008202340838033021e02f405b84790826051c0918f151ef63efc0188f5a828f074c12681b726dd043e00b8027004a043c01580230016183c927821b081e02441dc8146821f005c01180270016183c927802500564bac0d9809107721a34207810f028f08fc1a69552821f002c3078091011e199c0a392c7097a043c01280b7017a09340058091011e199c020808d004e005c07c8107024654ec77a902712ae28920a3c0170056008c97581b3004e0894046932e819b04a4066410f802e00ac01192eb0366009c112808d035e4cba03ac0170056008c97581b30016009c03a8157258642f4a91860e80eb009c20b802500e9033661d909919fd002e0f780170056008c975808d004e002c0838bf2801707bc01580910046009c00b857d03f6002c05b80bd021e05fc0a38087019a11e20a3c091233608941d091c503b103360158023004e005c2be81ab25d61a3428880b88017005c015802325d6043c0bf80270afa) (q (ReplayFast.packedGroup 6 0x2401082111cf6053412981b30582375c10981d50a5e08fa015c017001200841088e7b05824feca858011036616149e982a927f255bc4b2802b049a09c417f81d504ce0b6c11f402b80120084108801702ea004473d8fda8043005c9fd8087001207ac0d980670042015c44c8478804300240f581b305ae14ba00bc00900490046004802500360acc0d9800903d6003482f81b92846173c13c8f19037606dc0158027081e101c31b4009803605a40198011008600245588041010e09c41328235002d002600d816900660024008804301360084029809527f614546eb409b8036021c0d9827b02ce1dfc15980d6812b006c0b4803300120044010804300a6091c0d9809501ae09940b7877f2b5a0abc1aa85150735025600d82b306461dfc28a8277235a458a029c087031e03dc0294071803606cc15a8a9101ad010e00d8009010e0084008803302d2010c13d807101de026c11c813a80e3021c13d8d4f0472014e4f780e31ba1010e00d8169006600443bf82b301de0f9ca1140418efe08d415b40218966002200bc5dd04cd004600484b30012021c26983d5002e1a1c1a9801100a6371c05c401180360084004808709a60f5400b80411a9e0d4c00881c306c605a415080710156010c04f8095145a45643ad87a70679027e043827b05fe09dc0a740958036002404384d307aa005c010801106c605a41a982a1008201c406680431a9e00cc0d9809502ce052c06b82f505661e3407481a1087a0b5461540958036002404384d307aa005c010801106c605a41a982a1008201c4066868707b60af46a781c3006606cc42b81431c620c0c79e8c4526c23b92021c01b0012021c26983d5002e00840b483530542010420f807080830b8c97e4017803601140d990bd01de077400b859f06fe1a3410d82ad012900860e1800906c600cc04381b301a621240ec922125c2121434584ab1a9e245c0ce829709a60aa408382f5070a008451695ab04d21b248ac875b0f4e128485081a08043006c0b4817500661e3404381b310ae04a40bc80e9034257dc98186770ead002600d81690086002404f80b725c207640208020816f006c0b480330086027c0ba800907d603443bf409f8366027c15f831d284a40c49a0800d01ae0f5c0ff409f810e027c09d809f0086069c07b8087031e03f204fc01b0012010c0d3803302d20fac04f85ab01a21dfc00d808704f60bfc1328515036608e406b830d055a02dc0d9950b27f6259493f852e81a3006c159870d001902de00d8087036609c413282ff04ee035c2ee814f055a458c90380db0bae0b1204fc01b0012010c0b481a707d6021c10580b704f6099417f8277008208e473d8dc7013d02de00d8009008605a40d383eb010e082c28a81b3047227dc0208a031b8e14bc2078da3062901062f9930f0589002600d8043034e00cc0b4808703660f6406e800901ee091c020851508ce02dc3bf81111cf603448fe95c3086a093a05bc01b03660acc077942301ae0f9a020c01b2a16037c06e846302d21fc43bf82b301de0984a1184851c623bac28c94c50082205c3ad8dd321aa068424f83068083021c53a8cff02b64b8ca3c40098036037402182cf010e010415980ef043a508c0858247001202dc0a7410b8086069c043813b059e03f64f78dd081bb0bfc0ea404180360b3c0b4808700661dfc42781c3008204ec00d816900661dfc16780870366091c12c80dd043a03f40a7816f01ae08e207ec087016f02dc28a847e81bb006c0d990bd03860bd415682b50d1a215c51687f7021a053c01e80dd03b90106427808703661a1c34582a9033a007442b86db145a0bd419187f7021a038c12c814f08e202dc23f84530081038e043813a8087021c2698bd90036021c269803302d212d400d805704aa03f41db802b0366187c157911d0926507c85d82ad1b4626741ad80870282144c28880d7031e099442b95a3204a038c02140fd8cb6117490340d7810e035a07cc01b02d206cc8fe8ab123460832077c01b0566079c006407b826e0354605808717ea06a415d8f1f17ae09bc03d80ef156901ee0c380e500f64052077c137010e2fd415d81a91e3e144c5eb40d5857604dc06a8bf505f624642878ab481ab0aec37c826e819704dc5d640c9810e012406580c90d861b2433b94431865032602480c902fa021c02480331d5207343b88981045a0cba065c27d0536031414182e081930a0c146817d04fa021c6c38ead18820a6c06290cf18e636f2062c50d127a0524935923d0432371c0b68c9a817f03dc11489ef00c605d409b8dd880c7018c0c5408981de0462031c03313de071c155875b0f4e068408c9311032d018607b817500660aec4f7801b0f1a05a47ad405f81ee00cc5168b87265a38f457b4057803608fc0b489ec80a705ac8384021803608fc0b483ea8037018400d808700a6069c02b80c90041015e031805f003607d4029817700c2069c04480d526d2015cab7408980be006c0fa805302ee0bac1918325020e0624019406380be006c0fa805302ee0bac1918325010e0784840405f80c2006c0fa805307ca3a141f1816b00be018c032945f24920b8c0098415018a22fa02fc01b00a601840d3808700be08e40444021803607d4029817700c20bac18e816b034e28b452d86c928f617c446a8020814b4d8409f405f81f2) (ReplayFast.packedGroup 6 0x191c02b8d13150603a403081c3055637ac3ad88990f4e11d4671406180662a0c68980e9084e16b4038806100de3912038cd13150600cc07484270b5a3914179806f9bd6071c03680f70ab2300a030c77f04e20ef202bc5ad0c8e12f493492c7073a0bca00cc06100ae0bdc00980190b5a1b3c3238a5b21e233fc67a84bd0aea2ac437c93e7231a04545ce8c2b238a075a030c01900ae0bdc326864f0b5a1b3c323806f228629d45318155097a08f403095ab04320bec516406f8032004c02b85ad0d9e01bc8658d2b16f2349a028c05102ad015e01980710bea015a038c013003234140d9822714f635a4037c18702ae0c9c36892a480af04e4019801300ae29d40e6808a80d70bd417d94951875015e02b806580660064361801303921a5c3678647039a30f4815805f1ca251ec034821900ca18d428e812c80d328b428a813b2b4d0196367902b152a03c417a813d140d017e0c395a700be055c5eb812718562a5417a813c80bf1b44290911119ea14fc3b84057802600cc00c86490b5a1b3c0078d130366089c54181cd01d2432c2f681870ee21f1c2a680518da24442009c0130366069c0e5403d8d8629ec45b8a4c8027017c2d6864700a2004c01e8057012200cc21380651a66073472240658066109c1d18ea680af191c324805f00a200f4019842700ee16b43678d3b001e432c1d181cd0a42010c8f58ff0807b00cc2d68a03077600f40d782f2807b280c1dd8dc7045201dc0ee8781007a011402b828708f23d64779825f0a2a4af4083828880a3017c03b849d003216b45bd805101f22ac48fe8429015901462c386490b5a1b3c0288a831a76432c37c8c4680bf0064361805f0b5a00cc012806500ee192436780f902822a0c6018d3b2196149c13f870a80cb00cc21381b30b5a043c13980d505ca032c1d1829b035a010a02fc0770066090428894d100be29ec5fd94531ad1017e01994d10bea30f200cc0330366019402f84270b5a47ac75e86d11d2600640d6405f80ca109c02f804280cb193432781b3044e072c0ae818b034e04640d0934526c2039c03087a1027e065c17a90f50235018640a89e7251a4a1c05781530212030202fc3a302310166560850f1875014e289818e8037033c00d404385d2006a020cdd5003500b6158801a80570acc00d4027837e006a011c1bd003500860b4801a803b0ad400d4019855a006a00bc3eb00ad00560d0800929ad00461e38eb2801b0684ad38d1a8013068409b8bd68003021c00481eb004200040bf82c1002e0044006953b031e067c05d85130a2a1c8a006c01b000200240f581b3056a2a4400685c500390046043800903d6004413d80150179005e00d8009000207ac0d982d70b9a0d64156800c802b000485a801103aa021c00482c103d605fc28985150702394c1c98e988023002400082c103d605fc04380150022144c28a838108f2394c74c4011802a00ac5168087000200cc00482c103d605fc00885f1031e04ec5e58a0305ae4b0402b847914f6144471e8080802b00cc004801126de00240f5800102fe0b0405a4001802e00ac00a8a2d0002008400481eb036605d413282ff04ee027c28a810d04721004013802303460c344fa82030aea51ec91f4017802a00ac5168019038645640438017000200240f58515005a05ac2d08479061100b600a802c803300240088fda802b00240128033002a021c13d802b002200240d98019025203a40d0936f087a070c0374019804200246f340158002008400880092a76484404f8fdb00360ad4a1181b3152200240f5919303460072000c01b00020ad40048087031e0084a9d801b00020ab4162802b145a0a5417a800903d600540e182a50ea61d7c50382dd069a00b400c816b0159006600481eb010e00b40b58478802b000419182f500220024034830d005600241018f39004a27ba000c011001200340008275006600548c6827726dd00560159423043a003400083af0082464c0048087031e008442f953b031e3e42000c0150082005c00481eb000205aca11800d043a021c0c78021002206cc1de91932a7600cc03080190162035c056834d061a023c0f6401982d6099477980ad26dd000604381b30032010c0008140808706cc00c800d01d657fc00481eb0056021c0c78021002217c4564953b006628b45158a730102017c71e81c3265a20a200cc011002a010414b82932846464c004802b010e063c0108019028218dc096953b005a374c1528a71265900b60158a2d0d9251ec85f4019805a004400a8041052e0a4ca11919300121464043818f004206cc02c82650032144431b83f3008601e412681c3054a54ec3a9811f21ea4802021c0bf179a225cab884e2803300b400c8015036a0032016c01b002200540208297053a508c004808703660774021805901260234132802d07fe01fc126807c808718dc032806a8083006c00881b3053e0af41684015801a0874043818f0042004400481eb03661a240ce82d100e255cc14b8141002a068c05f8041159219641a6830d02ea225c15c80851e963d1c7a280a91b5d010600481eb010e06cc0b5859b0aea3c647ac823e805700444924021802e03dc123802b010e00240108211028a00cc08780df0bda1dc40208e5104ae54e40c3807b066501068e18829188219cc177402b802e03dc28a802b27f6)))) (q (q (ReplayFast.packedGroup 6 0x2ac42ba94c106c60d5402292210d1a011c0ef8409239d00760ae800b805600a4013801b0d8600c4001802f005600a4013801b0d86000401b801d1782003c8fe8ab1298208f429e92210892134c00540379a56000c34c8d2726c20c9c0e18c3b103e014401b823526a100de0d98036805f000c0d9802b0052009c00d86c3000200bc5fa80312a5e34ac34c8d2726c20c9c0e18c3b103e014411a8037875a432c9eb4031ab12366c76981c32a9e4002017ca0f0066071cac4402b805200b4015850f000602fc55a402b805200b400d86c300561434017850f160a486ca22402f8536014410c822324d6371ca0d80c6805700a40d98227005a143c560850d005500b60be80828057456c3ad87a708ea4d8465f4029800604bc013c01b004e000c2a28187003600045da83271eba1dc488882f5045a0a6c04b80f7031e3742013c003030e0c1401387550f6a0a9c1498cf51856049c94680ff24cd009e00187c70a9a148467a4025884603ea00ecb3d278220a200dc0030002346c00d8001003a06cc0e5850d02bd00760a38d78803700040ac4017a7b619d433b92e68027000c08f400f825a5302003c1270007001c00e81d10142003c1db80030036507a007c01d035600e4012851304660744147800e800f14440128039003a06ac0e584b3002e0504014801d03a242ec36380390356072c25981f9004a001c2898233051e009c0539219240e04349088f770166394c018801301ca0812014c039003a06ac11980f2804f00740e88039004a06ac0e584b3002e42ec0a08513046653ac22f80290bba22340534025807200740d5823303a22f6200ec01d007201da00ec0390006050402a8025004e00740d68995217644c48f583bd0546029c050851311190076012805502820a3c01c80030056005c25b800109de004401784f5003a00b490882ec805701545ec401b80721a0c25481ca8027074c0ae4003800201542888003036600e41198478800f06cc01c84b50395000e0a0828f0026142c2898003026200bc00381188007142c2778003007200aa001c50b0a2604ec277800300423f4a001c0130a1635e461d81b30396082425b801b026200bc08c8b7705f601042118037000634a200dcc3b052a13bc6bc8011243e006c089811905f63a42008cebd00223a9201bc4271ad9006e24686990d8e06cc1cf921f2262006c72d845f0bce3cec3d6402b813a3af2009c54500260094010814109de144c0158037008604ec01d40438a8a04c428e802f023230cc30c8b0680773f447eb83c91f9100de2a28bd8805712cc01240138a8a014a007c13b08c1001600280130042003c0b5803303b2043c721400f801e004c01085f10b5a191c0ed84bd24d24b1c1ce8e590b76010a002c00f0c8e00140c58a63005628b417d8037097a080c79c84c914ea143c28589ee806f28b40198a7b039a123ca3d850d00d100ae14d8a9524d6086417a810d0c6a315c1f640198a1e35a2002c6470026003c01980210d2e16b40028019039a064c0b59269073a04641d18ea28033191c00c813f006600842f885ad22b20b9c3a985b70b76573c015819302d649a41ce8ea2805712148ac87590fb216541b1803b03424d8408c4019a396008454a913324860c6410c8051003a36fc02540058066191c00791cb0452004c01085f10c92193400280df01d203940158019006e2a54899831904320074025d1f703ee54ea01bcc2b0a262b02015c00501d2003c01980130042070c0e6805100560bec01280e913de341428a803702d632d42328830805700e461540058066003c114801300460084324864d0c9e191c01581c3039a071401c804b00a200140b5890700ce379a028c21905f1012e17d83050f5605ec0c282030e8212f44de403980420092015c0130042009415587550ee2193432480130be200cc1148019001e00ac615812700e6073a015c2ab0eaa1dc43268649002617c401982290032003c3618647005604ac28785152b12014402c91332a5d00ae00985f100660aac3ac873d03fa078c100864d0c9208a400c800f0b5a191c07b802b02d649a41ce822e80570aac3ad872f001e00ac6208b21053649ac0be9440805709f415587550ee21d643ec800f0d9e40ac11480130be2191c948805f0056032402c829b018900ae09d806b065d003e00980230be2192432685ad0d9e1b0c015803902d600cc0c18a83001e07343218019075a311a01cc64900720e8c69d40398056004c01085ad0c8e268c8f58ea280571924009803305ea17c4326864f0b5a1b3c3618183150600ac0b5800f039a00e468980e90fae17b406c87710a2a1434124832e8073004c0b586491eee017469d402b80420094541818313b2344c0748021003a00ac01185f11cb2380c6f38327010616ec0a980f700ce05343c18185030e00e46e4846f0185006694b90492b4e0b9c140817b0095004e02b80330032109c009806100ca27bca58806d01d23a7c682851514ad01b653d8a5b039a0c7c7f540658b5a00cc2138deb2a1601941de80a304e23ffa032c033084e16b46f586471c8a0bcc08792c700da092a030c0570066006421380131cf637ac03080570032004c019842713de143c28a803d025203a40328d0480c3015c00c801317e239ec01984270c9216b436781031a2603d454140578066006421380130c92) (q (ReplayFast.packedGroup 5 0xcc0148011000216b40158005002a03dc4f7800e802b004c00480210be2005413e851508f23aec03a92af01324dba015c0031af2061c0418d1a8023000454480030056004c52d8a75140e14545268e53047224b4008402b8a1e281a014c003025603dc001812b009203b400480211bcd009e00b8a7a803f03a40c5401b800632d200bc017000e145400b8033000607342fa95e5171d005e00b800101d2007c9df801b0a2a293a00dc033039a17d400d401f802e03a401985f50d86007c28a87d71499007e00b80ed01d2281a00dc641171d005e01980170002073463585f5039a17b42b586cb1c420094155836b06ee1d4c3ad87a715121a5c00d928f003d006e14c848b0de1005e0198001002e17d40e685ed0ad6006c82b836b06ee4c94155875b0f4e4d14251848b1a86007e40f87df000a1b4c2df85c1089601340f2841d0751006e3ed87dd0f4e1d74a2340178bea15ac18f8a22802b0bc411b8eba802705ac00440118a3a443a006c0210013000c00a8009002600340008a8914b621745318699002e0044516829505f6006c15387ab0ea6080c843804f0daa2b1c30d8a828037000c0808014802f000c0048a27002e00560018013001a00040048a8914b6217453a8015144e06cc01982bb017e071c94b8a2d0536009c1484015800600240008a8914ea296c00a8a8300361454920815514c5006e001800914ea296c0008a89027627bc43c8a62802b003400480011512004c55881c3002a016c51695a7209204ec101801e802b000c53a8a5b0a2a0d3c1a68a07138628b2009c00903150036001800100122a2453d8a71001a293446a8364801b14540048013001a03b453d80030012004c07b81b300660094113800f831e04ec6e8400d8012281a005c0031a35002600180290006006c361800b01d206840948187006600340048bd7002a558c49595f72a8a1dd4682823d001e1f2c93e400d8006002c4f780e9034204a40c3801b0d8600040158d050a2a08c4615800d048a070c5588f3c8057000c01986c303420734ad38c2b053600ac86782f505da025c086851d020900ae00185152bc900a6080800a802f143c05f400b8006002c0d080170232121c0d98227006600a40b08063038e12944968515033100a600180330016066c00b81b3044e068408c8487003600a40c980a5002306cc0e582270a1a0a6c17e855f0aa6105c0d68527002100a600181a1039a0c7c252400f8006530400785752501007614d809724b2046a00bc0030016068401980170326073404440178006002c0d0801d002e006c0148301033214540cb80e7023100a68fe8ab106c6070cab64027a3fa) (ReplayFast.packedGroup 3 0x3c0928007164200b453d400f8066000c093800313de0092003c193000e00cc0078009000606842f88177063e2d7428a8196801f00140c040078006064c0d081990066007c0704005802e00140c98003000a068400980070a2a06644968009004600840c580e91bce019c74d4007800600240108005050a03dc6f340058006005c0008007001e005401380051a0a051c6b54005802203a40028327103e4ad417a82fb1ad200746204027800600540078007000200a400b8b15024a2c8c7ae8b00802b001c01480170a1e2c82008c0031a09003e01380078006002401080290022003c28780f71bce03a4003400f8006))) (q (ReplayFast.packedGroup 2 0x4004817f000a0604007814714fd000600383730016000400880e914f5004600080070a2a335c008803f08ca0062008c4131d890006003800b001200cc00085f1004a30f40748011001217c428a803c80231454450400b8002002c0088033000e073401a85150035000e0018e7a801f000c68640078006) (q (ReplayFast.packedGroup 1 0x29fc00193728013000400382c11af9001e0098001800200240bf800514fe001c000800902fe00140c0800f005a143c5924007800200240bf80051ada) (ReplayFast.packedGroup 0 0xd0002001c01982c1000a00240e6800f1c86)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35810 : (runProg 6 (evenMask 217) (s35810,get4 s35810 0) p35810).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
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
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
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
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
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
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h4 h26 h28 h30 h44 h56 h64 h68 h76 h84 h90 h91 h107 h110 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u46 := (R u110 Z2348 110)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s35810 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3861,Z7617,(R u1 Z5 1)⟩,⟨(R (R Z996 u4 4) u28 28),(R Z4745 u76 76),(R (R Z996 u4 4) u28 28),(R (R Z996 u4 4) u28 28)⟩,⟨Z1905,(R (R Z5304 u56 56) u120 120),Z1905,Z1905⟩,⟨Z2682,(R (R Z6759 u4 4) u68 68),Z2682,Z2682⟩⟩,⟨⟨Z296,(R Z4087 u107 107),Z296,Z296⟩,⟨Z1199,(R Z4897 u76 76),Z1199,Z1199⟩,⟨(R Z2081 u120 120),(R (R Z5651 u56 56) u120 120),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z2955 121),(R (R (R Z6841 u4 4) u28 28) u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z514 u27 27),Z4420,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1569,(R Z5023 u107 107),Z1569,Z1569⟩,⟨(R Z2347 u125 125),Z5772,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3375,Z6973,Z3375,Z3375⟩⟩,⟨⟨Z772,(R (R (R Z4612 u56 56) u107 107) u120 120),Z772,Z772⟩,⟨Z1744,(R (R (R Z5169 u56 56) u84 84) u120 120),Z1744,Z1744⟩,⟨(R u121 Z2550 121),Z5858,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3647,Z7295,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3883,(R Z7683 u44 44),(R u65 Z28 65)⟩,⟨Z1072,(R Z4777 u76 76),Z1072,Z1072⟩,⟨Z1937,Z5541,Z1937,Z1937⟩,⟨Z2741,(R (R Z6780 u4 4) u68 68),Z2741,Z2741⟩⟩,⟨⟨(R u71 Z331 71),(R Z4138 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1279 121),(R Z4919 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R Z5695 u56 56) u120 120),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u121 (R u91 Z3048 91) 121),(R (R Z6864 u4 4) u68 68),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨Z646,(R (R Z4460 u56 56) u120 120),Z646,Z646⟩,⟨Z1595,(R (R Z5044 u56 56) u120 120),Z1595,Z1595⟩,⟨Z2407,(R Z5792 u107 107),Z2407,Z2407⟩,⟨Z3437,Z7002,Z3437,Z3437⟩⟩,⟨⟨(R Z810 u76 76),Z4649,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1770,(R (R (R Z5191 u56 56) u84 84) u120 120),Z1770,Z1770⟩,⟨Z2602,Z6095,Z2602,Z2602⟩,⟨Z3707,Z7338,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4007 u76 76),(R Z7760 u28 28),(R u65 Z69 65)⟩,⟨(R Z1102 u30 30),(R (R (R Z4846 u56 56) u76 76) u120 120),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1986 7),(R (R Z5574 u56 56) u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 Z2789 62),(R (R Z6801 u4 4) u68 68),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u1 Z389 1),Z4215,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1379 91),(R (R Z4976 u56 56) u120 120),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2209,(R Z5723 u107 107),Z2209,Z2209⟩,⟨(R (R Z3123 u122 122) u128 128),(R (R Z6883 u4 4) u68 68),(R (R Z3123 u122 122) u128 128),(R (R Z3123 u122 122) u128 128)⟩⟩,⟨⟨(R u110 Z682 110),Z4532,(R u110 Z682 110),(R u110 Z682 110)⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R (R Z5070 u56 56) u84 84) u120 120),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R Z2452 u107 107),(R (R (R Z5814 u56 56) u107 107) u120 120),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3519,(R Z7064 u44 44),Z3519,Z3519⟩⟩,⟨⟨Z859,(R (R Z4684 u56 56) u120 120),Z859,Z859⟩,⟨Z1818,Z5261,Z1818,Z1818⟩,⟨Z2635,(R (R Z6723 u4 4) u68 68),Z2635,Z2635⟩,⟨Z3753,(R Z7445 u28 28),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4046 u76 76),Z7830,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1145 7),(R (R Z4869 u76 76) u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2023 71),(R (R Z5614 u56 56) u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2873 u120 120),(R (R Z6818 u4 4) u68 68),(R Z2873 u120 120),(R Z2873 u120 120)⟩⟩,⟨⟨(R u26 Z446 26),Z4383,(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R Z1472 u30 30),Z5001,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2313,Z5745,Z2313,Z2313⟩,⟨(R (R Z3259 u125 125) u128 128),Z6929,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4579 u56 56) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1706,(R Z5138 u84 84),Z1706,Z1706⟩,⟨(R u110 Z2493 110),(R (R Z5835 u56 56) u120 120),(R u110 Z2493 110),(R u110 Z2493 110)⟩,⟨Z3591,(R Z7134 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z4722 u56 56) u120 120),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1856,(R Z5283 u107 107),Z1856,Z1856⟩,⟨Z2658,(R (R Z6741 u4 4) u68 68),Z2658,Z2658⟩,⟨Z3787,(R Z7512 u28 28),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3866,Z7626,(R u1 Z15 1)⟩,⟨Z1046,(R Z4750 u76 76),Z1046,Z1046⟩,⟨Z1919,(R (R Z5310 u56 56) u120 120),Z1919,Z1919⟩,⟨Z2700,(R (R Z6764 u4 4) u68 68),Z2700,Z2700⟩⟩,⟨⟨(R u71 Z318 71),Z4097,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1229 u84 84),(R (R (R Z4902 u56 56) u76 76) u120 120),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u57 Z2089 57),(R (R Z5669 u56 56) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2962 121),(R (R (R Z6845 u4 4) u28 28) u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z547,(R Z4434 u107 107),Z547,Z547⟩,⟨Z1581,Z5029,Z1581,Z1581⟩,⟨(R u126 (R u110 Z2384 110) 126),Z5778,(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,⟨Z3384,(R Z6978 u44 44),Z3384,Z3384⟩⟩,⟨⟨Z780,(R Z4618 u107 107),Z780,Z780⟩,⟨Z1753,(R (R (R Z5175 u56 56) u84 84) u120 120),Z1753,Z1753⟩,⟨Z2572,(R (R Z5863 u56 56) u120 120),Z2572,Z2572⟩,⟨Z3661,Z7302,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3939 u107 107),(R Z7733 u28 28),(R u65 Z32 65)⟩,⟨Z1076,(R Z4783 u76 76),Z1076,Z1076⟩,⟨Z1951,Z5547,Z1951,Z1951⟩,⟨Z2757,(R (R Z6786 u4 4) u68 68),Z2757,Z2757⟩⟩,⟨⟨(R u7 Z337 7),(R Z4151 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z4926,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u110 Z2163 110),Z5704,(R u110 Z2163 110),(R u110 Z2163 110)⟩,⟨Z3071,(R (R Z6868 u4 4) u68 68),Z3071,Z3071⟩⟩,⟨⟨Z651,Z4474,Z651,Z651⟩,⟨Z1606,Z5052,Z1606,Z1606⟩,⟨Z2414,(R Z5796 u107 107),Z2414,Z2414⟩,⟨Z3451,Z7019,Z3451,Z3451⟩⟩,⟨⟨(R u1 Z823 1),Z4659,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1787,Z5227,Z1787,Z1787⟩,⟨(R (R Z2611 u118 118) u122 122),Z6359,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3715,(R Z7357 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4014 u76 76) u107 107),(R Z7772 u44 44),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1114,(R Z4853 u76 76),Z1114,Z1114⟩,⟨(R u7 Z1993 7),Z5582,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2836,(R (R Z6806 u4 4) u68 68),Z2836,Z2836⟩⟩,⟨⟨(R u1 Z402 1),Z4240,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u91 Z1389 91),(R Z4982 u107 107),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2279,Z5730,Z2279,Z2279⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6894,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u110 Z691 110),(R (R Z4543 u56 56) u120 120),(R u110 Z691 110),(R u110 Z691 110)⟩,⟨(R u1 Z1666 1),(R (R Z5106 u84 84) u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z5819,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3530,Z7070,Z3530,Z3530⟩⟩,⟨⟨Z877,Z4690,Z877,Z877⟩,⟨Z1830,Z5266,Z1830,Z1830⟩,⟨Z2643,(R (R (R Z6727 u4 4) u44 44) u68 68),Z2643,Z2643⟩,⟨Z3760,Z7465,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z267,Z4056,(R Z7837 u44 44),Z267⟩,⟨(R u71 Z1158 71),(R Z4879 u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2048,(R (R Z5629 u56 56) u120 120),Z2048,Z2048⟩,⟨Z2877,(R (R Z6823 u4 4) u68 68),Z2877,Z2877⟩⟩,⟨⟨(R u26 Z456 26),Z4391,(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1490,(R (R Z5009 u56 56) u120 120),Z1490,Z1490⟩,⟨(R Z2320 u46 46),(R (R Z5750 u56 56) u120 120),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3318,(R Z6936 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z740 71),Z4586,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1718,(R (R (R Z5145 u56 56) u84 84) u120 120),Z1718,Z1718⟩,⟨Z2507,(R (R Z5840 u56 56) u120 120),Z2507,Z2507⟩,⟨Z3608,Z7162,Z3608,Z3608⟩⟩,⟨⟨Z940,(R (R Z4727 u56 56) u120 120),Z940,Z940⟩,⟨(R Z1866 u68 68),Z5288,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨Z2662,(R (R Z6745 u4 4) u68 68),Z2662,Z2662⟩,⟨Z3805,(R Z7528 u28 28),Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3875,(R Z7633 u28 28),(R u65 Z19 65)⟩,⟨Z1051,(R (R Z4760 u76 76) u84 84),Z1051,Z1051⟩,⟨Z1923,Z5515,Z1923,Z1923⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R (R Z6769 u4 4) u28 28) u68 68),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4110 u56 56) u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z4910 u84 84),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u121 Z2115 121),(R Z5673 u107 107),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3019 57),(R (R Z6853 u4 4) u68 68),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z615,Z4439,Z615,Z615⟩,⟨(R u91 Z1585 91),(R (R Z5033 u56 56) u120 120),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u126 (R u110 Z2391 110) 126),Z5782,(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,⟨Z3390,(R Z6982 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z798,Z4635,Z798,Z798⟩,⟨Z1758,(R Z5181 u84 84),Z1758,Z1758⟩,⟨(R Z2581 u58 58),Z5868,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3668,Z7325,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z3978 u76 76) u84 84),(R Z7743 u28 28),(R u1 Z40 1)⟩,⟨Z1083,(R Z4828 u76 76),Z1083,Z1083⟩,⟨(R u110 Z1961 110),(R (R (R Z5556 u56 56) u107 107) u120 120),(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R (R Z2766 u118 118) u125 125),(R (R Z6790 u4 4) u68 68),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4168 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u91 Z1370 91),Z4931,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2171,Z5712,Z2171,Z2171⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R Z6874 u4 4) u44 44) u68 68),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z657,(R (R Z4502 u56 56) u120 120),Z657,Z657⟩,⟨(R (R Z1630 u30 30) u64 64),Z5056,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2435,(R Z5803 u107 107),Z2435,Z2435⟩,⟨Z3458,(R Z7032 u44 44),Z3458,Z3458⟩⟩,⟨⟨(R u65 Z843 65),Z4666,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1794,Z5240,Z1794,Z1794⟩,⟨Z2620,(R (R Z6714 u4 4) u68 68),Z2620,Z2620⟩,⟨Z3722,Z7377,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4023 u76 76),(R Z7813 u44 44),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z4859 u76 76) u107 107),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u71 Z2010 71),Z5586,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2862,(R (R Z6810 u4 4) u68 68),Z2862,Z2862⟩⟩,⟨⟨(R u65 Z422 65),Z4371,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1393 91),(R (R Z4988 u56 56) u120 120),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2289 u107 107),Z5736,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3231,Z6911,Z3231,Z3231⟩⟩,⟨⟨Z705,(R Z4555 u107 107),Z705,Z705⟩,⟨(R u65 Z1692 65),(R (R (R Z5112 u56 56) u84 84) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z5824,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3546,Z7076,Z3546,Z3546⟩⟩,⟨⟨(R u26 Z884 26),(R (R Z4700 u56 56) u120 120),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R (R Z1844 u4 4) u44 44),Z5271,(R (R Z1844 u4 4) u44 44),(R (R Z1844 u4 4) u44 44)⟩,⟨Z2647,(R (R Z6733 u4 4) u68 68),Z2647,Z2647⟩,⟨Z3774,Z7480,Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z285,Z4070,(R Z7844 u44 44),Z285⟩,⟨(R u71 Z1167 71),(R Z4884 u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2057,(R (R Z5635 u56 56) u120 120),Z2057,Z2057⟩,⟨(R u57 Z2941 57),(R (R Z6830 u4 4) u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z484,Z4400,Z484,Z484⟩,⟨(R (R Z1498 u94 94) u125 125),Z5013,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u110 Z2325 110),(R Z5756 u107 107),(R u110 Z2325 110),(R u110 Z2325 110)⟩,⟨Z3327,(R Z6949 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u71 Z748 71),(R Z4591 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1725,(R Z5155 u84 84),Z1725,Z1725⟩,⟨Z2530,(R (R Z5847 u56 56) u120 120),Z2530,Z2530⟩,⟨Z3615,(R Z7169 u44 44),Z3615,Z3615⟩⟩,⟨⟨(R Z966 u84 84),(R (R Z4733 u76 76) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1870 u68 68),Z5292,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨Z2666,(R (R Z6749 u4 4) u68 68),Z2666,Z2666⟩,⟨Z3830,Z7564,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3879,(R Z7650 u28 28),(R u65 Z23 65)⟩,⟨Z1058,(R (R Z4767 u76 76) u84 84),Z1058,Z1058⟩,⟨Z1928,Z5534,Z1928,Z1928⟩,⟨Z2729,(R (R (R Z6775 u4 4) u44 44) u68 68),Z2729,Z2729⟩⟩,⟨⟨(R u71 Z327 71),Z4118,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z4914 u84 84),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u121 Z2128 121),(R (R Z5684 u56 56) u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3030 57),(R (R Z6858 u4 4) u68 68),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z631,Z4450,Z631,Z631⟩,⟨(R u91 Z1590 91),Z5038,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2401,(R (R Z5786 u56 56) u120 120),Z2401,Z2401⟩,⟨Z3425,(R Z6993 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z4640 u56 56) u120 120),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1762,(R (R (R Z5187 u56 56) u84 84) u120 120),Z1762,Z1762⟩,⟨(R Z2586 u58 58),(R (R Z5872 u56 56) u120 120),(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3689,Z7334,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3998 u76 76),(R Z7754 u28 28),(R u1 Z44 1)⟩,⟨Z1095,(R Z4837 u76 76),Z1095,Z1095⟩,⟨(R Z1973 u118 118),(R (R Z5563 u56 56) u120 120),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R Z2771 u125 125),(R (R Z6795 u4 4) u68 68),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4184 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u91 Z1375 91),(R Z4970 u107 107),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u110 Z2180 110),Z5716,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨Z3117,(R (R (R Z6879 u4 4) u44 44) u68 68),Z3117,Z3117⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4519 u107 107),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1640,(R (R Z5064 u84 84) u107 107),Z1640,Z1640⟩,⟨(R Z2448 u107 107),(R Z5810 u107 107),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3505,Z7054,Z3505,Z3505⟩⟩,⟨⟨(R u65 Z851 65),Z4671,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1814,(R (R Z5255 u56 56) u120 120),Z1814,Z1814⟩,⟨Z2629,(R (R Z6718 u4 4) u68 68),Z2629,Z2629⟩,⟨Z3738,(R Z7401 u28 28),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4038 u56 56) u76 76) u120 120),Z7824,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1137 7),(R Z4864 u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2018 71),Z5604,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2866,(R (R (R Z6814 u4 4) u44 44) u68 68),Z2866,Z2866⟩⟩,⟨⟨(R u65 Z430 65),Z4376,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1461,Z4994,Z1461,Z1461⟩,⟨(R (R Z2293 u76 76) u107 107),Z5741,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨(R Z3235 u64 64),Z6923,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u7 Z716 7),Z4567,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1700 65),(R Z5121 u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2485,Z5831,Z2485,Z2485⟩,⟨Z3568,Z7093,Z3568,Z3568⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z4709 u56 56) u120 120),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1849,Z5276,Z1849,Z1849⟩,⟨Z2652,(R (R Z6737 u4 4) u68 68),Z2652,Z2652⟩,⟨Z3780,(R Z7502 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z292,Z4082,Z292,Z292⟩,⟨(R u71 Z1174 71),(R Z4890 u76 76),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2077 u120 120),(R (R Z5647 u56 56) u120 120),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 Z2945 57),(R (R (R Z6835 u4 4) u44 44) u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4412 u56 56) u120 120),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1556,(R (R Z5018 u56 56) u120 120),Z1556,Z1556⟩,⟨Z2332,(R Z5760 u107 107),Z2332,Z2332⟩,⟨Z3337,Z6964,Z3337,Z3337⟩⟩,⟨⟨Z758,(R Z4597 u107 107),Z758,Z758⟩,⟨Z1735,(R (R Z5160 u84 84) u107 107),Z1735,Z1735⟩,⟨(R u121 Z2542 121),(R (R Z5851 u56 56) u120 120),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3620,Z7224,Z3620,Z3620⟩⟩,⟨⟨Z983,(R Z4740 u76 76),Z983,Z983⟩,⟨Z1894,Z5299,Z1894,Z1894⟩,⟨Z2675,(R (R (R Z6754 u4 4) u28 28) u68 68),Z2675,Z2675⟩,⟨Z3854,Z7581,Z3854,Z3854⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3862,Z7622,(R u1 Z6 1)⟩,⟨Z1023,(R Z4746 u76 76),Z1023,Z1023⟩,⟨Z1909,(R (R Z5307 u56 56) u120 120),Z1909,Z1909⟩,⟨Z2686,(R (R (R Z6760 u4 4) u44 44) u68 68),Z2686,Z2686⟩⟩,⟨⟨Z297,(R Z4088 u107 107),Z297,Z297⟩,⟨(R Z1205 u56 56),(R (R (R Z4898 u56 56) u76 76) u120 120),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2082 u120 120),Z5657,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z2956 121),(R (R (R Z6842 u4 4) u28 28) u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z519 u27 27),Z4422,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R Z1574 u27 27),(R Z5024 u107 107),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u126 (R u110 Z2377 110) 126),Z5775,(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,⟨Z3376,Z6975,Z3376,Z3376⟩⟩,⟨⟨Z774,(R Z4614 u107 107),Z774,Z774⟩,⟨Z1746,(R Z5171 u84 84),Z1746,Z1746⟩,⟨(R u121 Z2551 121),Z5859,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3653,(R Z7297 u28 28),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3885,Z7725,(R u65 Z29 65)⟩,⟨Z1073,(R Z4778 u76 76),Z1073,Z1073⟩,⟨(R Z1945 u46 46),(R Z5542 u107 107),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2743,(R (R Z6782 u4 4) u68 68),Z2743,Z2743⟩⟩,⟨⟨(R u71 Z332 71),(R Z4139 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1280 121),(R Z4920 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5696,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u121 Z3055 121),(R (R (R Z6865 u4 4) u44 44) u68 68),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z647,Z4462,Z647,Z647⟩,⟨(R u91 Z1597 91),Z5046,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2408,(R (R (R Z5793 u56 56) u107 107) u120 120),Z2408,Z2408⟩,⟨Z3439,Z7003,Z3439,Z3439⟩⟩,⟨⟨(R u1 Z814 1),Z4650,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1773,(R Z5192 u84 84),Z1773,Z1773⟩,⟨(R (R Z2607 u118 118) u122 122),Z6107,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,⟨Z3708,(R Z7339 u44 44),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4010 u76 76),(R (R Z7763 u28 28) u44 44),(R u65 Z70 65)⟩,⟨Z1103,(R Z4847 u76 76),Z1103,Z1103⟩,⟨(R u7 Z1987 7),Z5576,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 Z2790 62),(R (R (R Z6802 u4 4) u44 44) u68 68),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u1 Z392 1),Z4223,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1384 91),Z4978,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2210 u44 44),(R Z5724 u107 107),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6887,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z683,Z4540,Z683,Z683⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5071 u84 84),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R Z2453 u107 107),(R (R (R Z5815 u56 56) u107 107) u120 120),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3521,Z7066,Z3521,Z3521⟩⟩,⟨⟨Z864,Z4686,Z864,Z864⟩,⟨Z1819,Z5262,Z1819,Z1819⟩,⟨Z2637,(R (R Z6724 u4 4) u68 68),Z2637,Z2637⟩,⟨Z3756,(R Z7446 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4047 u76 76),Z7831,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1146 7),(R (R (R (R Z4873 u56 56) u76 76) u107 107) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2030,(R Z5621 u107 107),Z2030,Z2030⟩,⟨(R Z2874 u120 120),(R (R (R Z6819 u4 4) u28 28) u68 68),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u26 Z450 26),Z4384,(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1484,Z5002,Z1484,Z1484⟩,⟨(R Z2316 u46 46),(R (R Z5747 u56 56) u120 120),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R (R Z3260 u125 125) u128 128),Z6931,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4580 u56 56) u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1712,(R (R Z5139 u84 84) u107 107),Z1712,Z1712⟩,⟨(R u110 Z2495 110),(R (R Z5836 u56 56) u120 120),(R u110 Z2495 110),(R u110 Z2495 110)⟩,⟨Z3593,(R Z7136 u28 28),Z3593,Z3593⟩⟩,⟨⟨Z917,(R (R Z4723 u56 56) u120 120),Z917,Z917⟩,⟨Z1858,(R Z5284 u107 107),Z1858,Z1858⟩,⟨Z2659,(R (R Z6742 u4 4) u68 68),Z2659,Z2659⟩,⟨Z3789,Z7517,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3868,(R Z7628 u44 44),(R u1 Z16 1)⟩,⟨Z1047,(R (R Z4751 u76 76) u84 84),Z1047,Z1047⟩,⟨Z1920,(R (R Z5311 u56 56) u120 120),Z1920,Z1920⟩,⟨Z2706,(R (R Z6765 u4 4) u68 68),Z2706,Z2706⟩⟩,⟨⟨(R u71 Z319 71),Z4099,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z4903 u76 76),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u57 Z2093 57),Z5670,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2963 121),(R (R (R Z6846 u4 4) u28 28) u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R (R Z572 u4 4) u28 28) u44 44),(R Z4435 u107 107),(R (R (R Z572 u4 4) u28 28) u44 44),(R (R (R Z572 u4 4) u28 28) u44 44)⟩,⟨Z1582,Z5030,Z1582,Z1582⟩,⟨(R u126 (R u110 Z2386 110) 126),Z5779,(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,⟨Z3385,Z6979,Z3385,Z3385⟩⟩,⟨⟨Z782,(R Z4619 u107 107),Z782,Z782⟩,⟨Z1754,(R Z5176 u84 84),Z1754,Z1754⟩,⟨Z2573,Z5865,Z2573,Z2573⟩,⟨Z3663,(R Z7303 u44 44),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3974 u76 76),(R (R Z7737 u28 28) u44 44),(R u65 Z33 65)⟩,⟨Z1077,(R Z4822 u76 76),Z1077,Z1077⟩,⟨Z1954,(R (R Z5548 u56 56) u120 120),Z1954,Z1954⟩,⟨Z2758,(R (R Z6787 u4 4) u68 68),Z2758,Z2758⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4154 u84 84) u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z4927,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2164,(R (R Z5705 u56 56) u120 120),Z2164,Z2164⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R Z6869 u4 4) u68 68),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z652,(R Z4478 u107 107),Z652,Z652⟩,⟨Z1614,Z5053,Z1614,Z1614⟩,⟨Z2427,(R (R (R Z5799 u56 56) u107 107) u120 120),Z2427,Z2427⟩,⟨Z3452,Z7022,Z3452,Z3452⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4662 u56 56) u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1788,Z5231,Z1788,Z1788⟩,⟨(R (R Z2612 u118 118) u122 122),(R (R Z6555 u28 28) u44 44),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,⟨Z3716,(R (R Z7358 u28 28) u44 44),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4015 u76 76) u107 107),(R Z7792 u44 44),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z4854 u76 76),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u7 Z1995 7),Z5583,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2837,(R (R Z6807 u4 4) u68 68),Z2837,Z2837⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4243 u56 56) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1390 91),Z4985,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2280,Z5731,Z2280,Z2280⟩,⟨(R u62 Z3181 62),(R Z6897 u44 44),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u110 Z693 110),(R (R Z4544 u56 56) u120 120),(R u110 Z693 110),(R u110 Z693 110)⟩,⟨(R u1 Z1672 1),(R Z5107 u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2476 u44 44) u46 46),(R (R Z5820 u56 56) u120 120),(R (R Z2476 u44 44) u46 46),(R (R Z2476 u44 44) u46 46)⟩,⟨Z3531,Z7071,Z3531,Z3531⟩⟩,⟨⟨(R u26 Z878 26),Z4691,(R u26 Z878 26),(R u26 Z878 26)⟩,⟨(R Z1839 u44 44),Z5267,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2644,(R (R Z6729 u4 4) u68 68),Z2644,Z2644⟩,⟨Z3762,Z7468,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z268,Z4066,Z7841,Z268⟩,⟨(R u71 Z1161 71),(R (R (R Z4880 u56 56) u76 76) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2052,Z5631,Z2052,Z2052⟩,⟨(R u57 Z2938 57),(R (R (R Z6825 u4 4) u44 44) u68 68),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u26 Z457 26),Z4392,(R u26 Z457 26),(R u26 Z457 26)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5010,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2321,(R (R Z5751 u56 56) u120 120),Z2321,Z2321⟩,⟨Z3319,Z6939,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z742 71),Z4587,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1720,(R Z5146 u84 84),Z1720,Z1720⟩,⟨(R u57 Z2509 57),Z5842,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3611,(R Z7163 u44 44),Z3611,Z3611⟩⟩,⟨⟨(R Z943 u27 27),(R (R Z4728 u56 56) u120 120),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R Z1867 u68 68),(R (R Z5289 u56 56) u120 120),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2663,(R (R Z6746 u4 4) u68 68),Z2663,Z2663⟩,⟨Z3806,Z7544,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3876,(R Z7639 u44 44),(R u65 Z20 65)⟩,⟨Z1053,(R (R Z4761 u76 76) u84 84),Z1053,Z1053⟩,⟨Z1924,(R (R Z5518 u56 56) u120 120),Z1924,Z1924⟩,⟨(R (R Z2718 u84 84) u120 120),(R (R Z6771 u4 4) u68 68),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4111 u56 56) u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1235,(R Z4911 u84 84),Z1235,Z1235⟩,⟨(R u121 Z2117 121),(R (R (R Z5677 u56 56) u107 107) u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3020 57),(R (R Z6854 u4 4) u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z620,Z4443,Z620,Z620⟩,⟨(R u91 Z1586 91),Z5035,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u126 (R u110 Z2393 110) 126),(R (R Z5783 u56 56) u120 120),(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,⟨Z3412,Z6986,Z3412,Z3412⟩⟩,⟨⟨Z800,(R (R Z4637 u56 56) u120 120),Z800,Z800⟩,⟨Z1759,(R Z5182 u84 84),Z1759,Z1759⟩,⟨(R Z2582 u58 58),(R (R Z5869 u56 56) u120 120),(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3670,Z7326,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3994 u76 76),(R Z7749 u28 28),(R u1 Z41 1)⟩,⟨Z1088,(R Z4832 u76 76),Z1088,Z1088⟩,⟨Z1963,(R Z5558 u107 107),Z1963,Z1963⟩,⟨(R (R Z2767 u118 118) u125 125),(R (R Z6791 u4 4) u68 68),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4172 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u91 Z1372 91),Z4933,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u110 Z2173 110),Z5713,(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨Z3105,(R (R Z6875 u4 4) u68 68),Z3105,Z3105⟩⟩,⟨⟨Z663,(R (R Z4504 u56 56) u120 120),Z663,Z663⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5060 u84 84),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2437,(R (R (R Z5804 u56 56) u107 107) u120 120),Z2437,Z2437⟩,⟨Z3471,Z7035,Z3471,Z3471⟩⟩,⟨⟨(R u65 Z845 65),Z4668,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1797,Z5241,Z1797,Z1797⟩,⟨Z2623,(R (R Z6715 u4 4) u68 68),Z2623,Z2623⟩,⟨Z3733,(R Z7384 u44 44),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4024 u76 76),Z7816,(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z4860 u76 76),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u71 Z2012 71),(R (R Z5595 u56 56) u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2863,(R (R Z6811 u4 4) u68 68),Z2863,Z2863⟩⟩,⟨⟨(R u65 Z424 65),Z4372,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1427 91),Z4990,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R Z2290 u76 76) u107 107),Z5737,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨(R Z3232 u64 64),Z6918,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u7 Z710 7),Z4559,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1694 65),(R Z5114 u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u110 Z2481 110),(R (R Z5825 u56 56) u120 120),(R u110 Z2481 110),(R u110 Z2481 110)⟩,⟨Z3563,(R Z7078 u44 44),Z3563,Z3563⟩⟩,⟨⟨Z897,Z4704,Z897,Z897⟩,⟨Z1845,Z5272,Z1845,Z1845⟩,⟨Z2648,(R (R Z6734 u4 4) u68 68),Z2648,Z2648⟩,⟨Z3775,(R Z7483 u44 44),Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z287,Z4071,Z7847,Z287⟩,⟨(R u71 Z1169 71),(R Z4885 u76 76),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2061,Z5637,Z2061,Z2061⟩,⟨(R u57 Z2942 57),(R (R Z6832 u4 4) u68 68),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4404,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R Z1499 u125 125),Z5015,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u110 Z2326 110),(R Z5757 u107 107),(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨Z3328,Z6954,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z749 71),(R Z4594 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1726,(R Z5156 u84 84),Z1726,Z1726⟩,⟨(R u121 Z2535 121),Z5848,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3616,Z7170,Z3616,Z3616⟩⟩,⟨⟨Z971,(R Z4734 u76 76),Z971,Z971⟩,⟨Z1871,Z5294,Z1871,Z1871⟩,⟨Z2668,(R (R Z6751 u4 4) u68 68),Z2668,Z2668⟩,⟨Z3833,Z7566,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3880,Z7672,(R u65 Z25 65)⟩,⟨Z1064,(R Z4771 u76 76),Z1064,Z1064⟩,⟨Z1930,Z5538,Z1930,Z1930⟩,⟨Z2732,(R (R Z6777 u4 4) u68 68),Z2732,Z2732⟩⟩,⟨⟨(R u71 Z328 71),Z4119,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z4915 u84 84),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R Z2131 u107 107),Z5686,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u57 Z3032 57),(R (R (R Z6859 u4 4) u44 44) u68 68),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z635,Z4452,Z635,Z635⟩,⟨(R u91 Z1591 91),(R (R Z5039 u56 56) u120 120),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2402,(R (R Z5787 u56 56) u120 120),Z2402,Z2402⟩,⟨Z3427,(R Z6995 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R Z807 u76 76),Z4644,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1763,(R Z5188 u84 84),Z1763,Z1763⟩,⟨Z2589,(R (R Z5959 u4 4) u68 68),Z2589,Z2589⟩,⟨Z3690,Z7335,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3999 u76 76),(R (R Z7755 u28 28) u44 44),(R u65 Z66 65)⟩,⟨(R Z1097 u30 30),(R Z4838 u76 76),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1977,(R (R Z5569 u56 56) u120 120),Z1977,Z1977⟩,⟨(R u62 Z2777 62),(R (R (R Z6796 u4 4) u28 28) u68 68),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4186 u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u91 Z1376 91),Z4971,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R Z2186 u122 122),(R Z5719 u107 107),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R (R Z3118 u122 122) u128 128),(R (R (R Z6880 u4 4) u44 44) u68 68),(R (R Z3118 u122 122) u128 128),(R (R Z3118 u122 122) u128 128)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4523,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1649,(R Z5065 u84 84),Z1649,Z1649⟩,⟨(R Z2449 u107 107),(R (R (R Z5811 u56 56) u107 107) u120 120),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3510,Z7056,Z3510,Z3510⟩⟩,⟨⟨(R u65 Z853 65),Z4676,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1815 u107 107),Z5258,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2632,(R (R Z6719 u4 4) u68 68),Z2632,Z2632⟩,⟨Z3739,Z7405,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4039 u56 56) u76 76) u120 120),Z7825,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1139 7),(R (R (R Z4865 u56 56) u76 76) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2019 71),(R (R Z5605 u56 56) u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2868,(R (R Z6815 u4 4) u68 68),Z2868,Z2868⟩⟩,⟨⟨(R u65 Z431 65),Z4379,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1469 u30 30),Z4995,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2294 u76 76),Z5742,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3256,Z6925,Z3256,Z3256⟩⟩,⟨⟨(R u7 Z719 7),Z4570,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1701 65),(R Z5123 u84 84),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2487,(R (R Z5832 u56 56) u120 120),Z2487,Z2487⟩,⟨Z3569,(R Z7124 u44 44),Z3569,Z3569⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z4711 u56 56) u120 120),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1850,(R Z5278 u107 107),Z1850,Z1850⟩,⟨Z2655,(R (R (R Z6738 u4 4) u28 28) u68 68),Z2655,Z2655⟩,⟨Z3782,Z7507,Z3782,Z3782⟩⟩⟩,⟨⟨⟨Z293,Z4083,Z293,Z293⟩,⟨(R u71 Z1175 71),(R (R (R Z4891 u56 56) u76 76) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2078,Z5648,Z2078,Z2078⟩,⟨(R u57 Z2946 57),(R (R Z6837 u4 4) u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z491 u90 90),Z4414,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1557,Z5020,Z1557,Z1557⟩,⟨Z2334,Z5764,Z2334,Z2334⟩,⟨Z3341,Z6965,Z3341,Z3341⟩⟩,⟨⟨Z764,(R Z4607 u107 107),Z764,Z764⟩,⟨Z1736,(R (R Z5161 u84 84) u107 107),Z1736,Z1736⟩,⟨(R u121 Z2544 121),Z5852,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3635,(R Z7244 u44 44),Z3635,Z3635⟩⟩,⟨⟨(R (R Z991 u4 4) u28 28),(R Z4741 u76 76),(R (R Z991 u4 4) u28 28),(R (R Z991 u4 4) u28 28)⟩,⟨Z1895,(R (R Z5300 u56 56) u120 120),Z1895,Z1895⟩,⟨Z2676,(R (R Z6756 u4 4) u68 68),Z2676,Z2676⟩,⟨Z3858,Z7612,Z3858,Z3858⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3863,Z7624,(R u1 Z7 1)⟩,⟨Z1032,(R Z4747 u76 76),Z1032,Z1032⟩,⟨Z1911,Z5308,Z1911,Z1911⟩,⟨Z2694,(R (R Z6761 u4 4) u68 68),Z2694,Z2694⟩⟩,⟨⟨Z298,Z4091,Z298,Z298⟩,⟨Z1210,(R Z4900 u76 76),Z1210,Z1210⟩,⟨Z2083,(R (R Z5660 u56 56) u120 120),Z2083,Z2083⟩,⟨(R u121 Z2957 121),(R (R (R Z6843 u4 4) u28 28) u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u91 Z531 91),Z4430,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R Z1579 u27 27),(R (R (R Z5026 u56 56) u107 107) u120 120),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R u126 (R u110 Z2380 110) 126),(R (R Z5776 u56 56) u120 120),(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,⟨Z3378,Z6976,Z3378,Z3378⟩⟩,⟨⟨Z775,(R Z4616 u107 107),Z775,Z775⟩,⟨Z1750,(R Z5172 u84 84),Z1750,Z1750⟩,⟨Z2556,(R (R Z5860 u56 56) u120 120),Z2556,Z2556⟩,⟨Z3654,Z7300,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3886,(R Z7728 u44 44),(R u65 Z30 65)⟩,⟨Z1074,(R Z4780 u76 76),Z1074,Z1074⟩,⟨(R Z1946 u46 46),Z5543,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2744,(R (R (R Z6783 u4 4) u28 28) u68 68),Z2744,Z2744⟩⟩,⟨⟨(R u71 Z333 71),(R Z4140 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z4924,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5699 u56 56) u120 120),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 (R u91 Z3057 91) 121),(R (R Z6866 u4 4) u68 68),(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨Z649,Z4466,Z649,Z649⟩,⟨(R u91 Z1598 91),(R (R Z5048 u56 56) u120 120),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2412,(R Z5794 u107 107),Z2412,Z2412⟩,⟨Z3446,Z7006,Z3446,Z3446⟩⟩,⟨⟨(R u1 Z817 1),Z4651,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1779,Z5224,Z1779,Z1779⟩,⟨(R (R Z2608 u118 118) u122 122),Z6111,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3710,Z7347,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4011 u76 76),(R (R Z7765 u28 28) u44 44),(R u65 Z71 65)⟩,⟨Z1105,(R Z4848 u76 76),Z1105,Z1105⟩,⟨(R u7 Z1990 7),(R (R Z5578 u56 56) u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z2792 62),(R (R Z6804 u4 4) u68 68),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u1 Z398 1),Z4232,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1386 91),Z4980,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R Z2212 u44 44),Z5728,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6889,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u110 Z685 110),(R (R Z4541 u56 56) u120 120),(R u110 Z685 110),(R u110 Z685 110)⟩,⟨Z1659,(R Z5072 u84 84),Z1659,Z1659⟩,⟨Z2454,(R Z5816 u107 107),Z2454,Z2454⟩,⟨Z3524,Z7068,Z3524,Z3524⟩⟩,⟨⟨(R u26 Z866 26),Z4688,(R u26 Z866 26),(R u26 Z866 26)⟩,⟨Z1821,Z5264,Z1821,Z1821⟩,⟨Z2640,(R (R Z6725 u4 4) u68 68),Z2640,Z2640⟩,⟨Z3758,(R Z7448 u28 28),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4052 u84 84),Z7832,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1148 7),(R (R Z4875 u76 76) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2041,(R (R (R Z5622 u56 56) u107 107) u120 120),Z2041,Z2041⟩,⟨(R Z2875 u120 120),(R (R Z6820 u4 4) u68 68),(R Z2875 u120 120),(R Z2875 u120 120)⟩⟩,⟨⟨(R u26 Z452 26),(R Z4387 u107 107),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨Z1485,(R Z5003 u107 107),Z1485,Z1485⟩,⟨(R Z2318 u46 46),Z5748,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R (R Z3261 u125 125) u128 128),Z6932,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z736 71),Z4582,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1713,(R Z5142 u84 84),Z1713,Z1713⟩,⟨Z2498,Z5837,Z2498,Z2498⟩,⟨Z3595,Z7150,Z3595,Z3595⟩⟩,⟨⟨Z921,(R (R Z4724 u56 56) u120 120),Z921,Z921⟩,⟨Z1861,Z5285,Z1861,Z1861⟩,⟨Z2660,(R (R Z6743 u4 4) u68 68),Z2660,Z2660⟩,⟨Z3801,(R Z7518 u44 44),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3873,Z7630,(R u1 Z17 1)⟩,⟨Z1049,(R (R Z4755 u76 76) u84 84),Z1049,Z1049⟩,⟨Z1921,Z5312,Z1921,Z1921⟩,⟨(R (R Z2714 u84 84) u120 120),(R (R Z6766 u4 4) u68 68),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z320 71),Z4102,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z4904 u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u57 Z2095 57),Z5671,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R Z6847 u4 4) u28 28) u68 68),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z599,(R Z4436 u107 107),Z599,Z599⟩,⟨Z1583,Z5031,Z1583,Z1583⟩,⟨(R u126 (R u110 Z2388 110) 126),(R (R Z5780 u56 56) u120 120),(R u126 (R u110 Z2388 110) 126),(R u126 (R u110 Z2388 110) 126)⟩,⟨Z3386,Z6980,Z3386,Z3386⟩⟩,⟨⟨Z787,Z4623,Z787,Z787⟩,⟨Z1755,(R Z5177 u84 84),Z1755,Z1755⟩,⟨Z2576,(R (R Z5866 u56 56) u120 120),Z2576,Z2576⟩,⟨Z3665,Z7314,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3975 u76 76),(R Z7738 u28 28),(R u65 Z34 65)⟩,⟨Z1079,(R (R (R Z4823 u56 56) u76 76) u120 120),Z1079,Z1079⟩,⟨(R u110 Z1955 110),Z5550,(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨Z2761,(R (R Z6788 u4 4) u68 68),Z2761,Z2761⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4155 u84 84) u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u91 Z1368 91),(R Z4928 u107 107),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u110 Z2167 110),(R (R Z5706 u56 56) u120 120),(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z6871 u4 4) u68 68),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z653,Z4486,Z653,Z653⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5054 u56 56) u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2429,(R Z5800 u107 107),Z2429,Z2429⟩,⟨Z3454,Z7024,Z3454,Z3454⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4663 u56 56) u120 120),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1791,(R (R Z5232 u56 56) u120 120),Z1791,Z1791⟩,⟨Z2613,(R Z6563 u28 28),Z2613,Z2613⟩,⟨Z3718,(R Z7359 u28 28),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4019 u76 76),(R Z7799 u44 44),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1125 u118 118),(R (R (R Z4856 u56 56) u76 76) u120 120),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1997 7),(R (R Z5584 u56 56) u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2842,(R (R (R Z6808 u4 4) u28 28) u68 68),Z2842,Z2842⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4244 u56 56) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1391 91),Z4986,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2282,Z5734,Z2282,Z2282⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),Z6905,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u110 Z696 110),Z4551,(R u110 Z696 110),(R u110 Z696 110)⟩,⟨(R u1 Z1674 1),(R Z5109 u84 84),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z5821,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3534,(R Z7072 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u26 Z879 26),Z4692,(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R (R Z1842 u4 4) u44 44),(R Z5268 u107 107),(R (R Z1842 u4 4) u44 44),(R (R Z1842 u4 4) u44 44)⟩,⟨Z2645,(R (R Z6731 u4 4) u68 68),Z2645,Z2645⟩,⟨Z3763,Z7474,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z269,Z4067,Z7842,Z269⟩,⟨(R u71 Z1163 71),(R Z4882 u76 76),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2053 u56 56),Z5632,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z2939 57),(R (R Z6826 u4 4) u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u26 Z459 26),Z4396,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5011,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u110 Z2322 110),Z5752,(R u110 Z2322 110),(R u110 Z2322 110)⟩,⟨Z3321,Z6940,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z745 71),Z4588,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1723,(R Z5153 u84 84),Z1723,Z1723⟩,⟨(R u57 Z2512 57),(R (R Z5844 u56 56) u120 120),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3613,(R Z7167 u44 44),Z3613,Z3613⟩⟩,⟨⟨(R u91 Z954 91),Z4730,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R Z1868 u68 68),Z5290,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨Z2664,(R (R Z6747 u4 4) u68 68),Z2664,Z2664⟩,⟨Z3808,(R Z7561 u44 44),Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3877,Z7641,(R u65 Z21 65)⟩,⟨Z1054,(R (R Z4762 u76 76) u84 84),Z1054,Z1054⟩,⟨Z1925,(R (R Z5529 u56 56) u120 120),Z1925,Z1925⟩,⟨Z2719,(R (R Z6773 u4 4) u68 68),Z2719,Z2719⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4112 u56 56) u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R Z4912 u84 84) u107 107),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u121 Z2119 121),(R Z5679 u107 107),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3021 57),(R (R Z6856 u4 4) u68 68),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z621,Z4446,Z621,Z621⟩,⟨Z1588,Z5036,Z1588,Z1588⟩,⟨(R u126 (R u110 Z2394 110) 126),Z5784,(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,⟨Z3422,(R Z6988 u44 44),Z3422,Z3422⟩⟩,⟨⟨Z804,(R (R Z4638 u56 56) u120 120),Z804,Z804⟩,⟨Z1760,(R (R (R Z5184 u56 56) u84 84) u120 120),Z1760,Z1760⟩,⟨(R Z2584 u58 58),(R (R Z5870 u56 56) u120 120),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3672,Z7332,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3995 u76 76),(R Z7751 u28 28),(R u1 Z42 1)⟩,⟨Z1089,(R Z4834 u76 76),Z1089,Z1089⟩,⟨(R u110 Z1965 110),Z5560,(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R (R Z2769 u118 118) u125 125),(R (R Z6793 u4 4) u68 68),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4178 u56 56) u84 84) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u91 Z1373 91),(R (R Z4934 u56 56) u120 120),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u110 Z2175 110),(R (R Z5714 u56 56) u120 120),(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨Z3106,(R (R Z6876 u4 4) u68 68),Z3106,Z3106⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4510,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1637,(R Z5062 u84 84),Z1637,Z1637⟩,⟨Z2441,(R Z5806 u107 107),Z2441,Z2441⟩,⟨Z3475,(R Z7043 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R u65 Z847 65),Z4669,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1803,Z5243,Z1803,Z1803⟩,⟨Z2625,(R (R Z6716 u4 4) u68 68),Z2625,Z2625⟩,⟨Z3735,Z7386,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z194,(R Z4026 u76 76),Z7822,Z194⟩,⟨(R u7 Z1132 7),(R Z4862 u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2013 71),Z5598,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2864,(R (R Z6812 u4 4) u68 68),Z2864,Z2864⟩⟩,⟨⟨(R u65 Z427 65),Z4374,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z4992,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2291 u76 76) u107 107),Z5739,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨(R Z3233 u64 64),Z6920,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u7 Z713 7),Z4562,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1695 65),(R Z5116 u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u110 Z2482 110),Z5827,(R u110 Z2482 110),(R u110 Z2482 110)⟩,⟨Z3564,Z7079,Z3564,Z3564⟩⟩,⟨⟨Z909,Z4706,Z909,Z909⟩,⟨Z1846,Z5273,Z1846,Z1846⟩,⟨Z2649,(R (R Z6735 u4 4) u68 68),Z2649,Z2649⟩,⟨Z3776,(R Z7484 u44 44),Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z289,Z4076,Z7848,Z289⟩,⟨(R u71 Z1171 71),(R (R (R Z4886 u56 56) u76 76) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2069,(R (R Z5640 u56 56) u120 120),Z2069,Z2069⟩,⟨(R u57 Z2943 57),(R (R Z6833 u4 4) u68 68),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R Z488 u76 76),Z4408,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1553,Z5016,Z1553,Z1553⟩,⟨(R u110 Z2328 110),(R (R (R Z5758 u56 56) u107 107) u120 120),(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨Z3331,(R Z6955 u44 44),Z3331,Z3331⟩⟩,⟨⟨(R u71 Z751 71),(R Z4595 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1729,(R (R Z5157 u84 84) u107 107),Z1729,Z1729⟩,⟨(R u121 Z2538 121),Z5849,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3618,Z7172,Z3618,Z3618⟩⟩,⟨⟨Z974,(R Z4738 u76 76),Z974,Z974⟩,⟨Z1879,(R (R Z5295 u56 56) u120 120),Z1879,Z1879⟩,⟨Z2670,(R (R Z6752 u4 4) u68 68),Z2670,Z2670⟩,⟨Z3835,Z7571,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3881,(R Z7674 u44 44),(R u65 Z26 65)⟩,⟨Z1067,(R Z4773 u76 76),Z1067,Z1067⟩,⟨Z1931,(R (R Z5539 u56 56) u120 120),Z1931,Z1931⟩,⟨Z2735,(R (R Z6778 u4 4) u68 68),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z329 71),(R Z4124 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z4917 u84 84),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2136,(R (R Z5690 u56 56) u120 120),Z2136,Z2136⟩,⟨(R u121 Z3045 121),(R (R Z6860 u4 4) u68 68),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z637,(R (R Z4458 u56 56) u120 120),Z637,Z637⟩,⟨(R u91 Z1592 91),Z5040,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2404,Z5788,Z2404,Z2404⟩,⟨Z3433,(R Z6996 u28 28),Z3433,Z3433⟩⟩,⟨⟨Z808,Z4646,Z808,Z808⟩,⟨Z1764,(R Z5189 u84 84),Z1764,Z1764⟩,⟨Z2590,Z6031,Z2590,Z2590⟩,⟨Z3691,Z7336,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4000 u76 76),(R Z7758 u28 28),(R u65 Z67 65)⟩,⟨(R Z1098 u30 30),(R Z4839 u76 76),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1981 7),Z5571,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 Z2780 62),(R (R Z6797 u4 4) u68 68),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4188 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u91 Z1377 91),Z4973,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2204,(R Z5721 u107 107),Z2204,Z2204⟩,⟨(R (R Z3119 u122 122) u128 128),(R (R Z6881 u4 4) u68 68),(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨Z679,Z4526,Z679,Z679⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5066 u84 84),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R Z2450 u107 107),(R Z5812 u107 107),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3512,(R Z7058 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4681 u56 56) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1816 u107 107),(R Z5259 u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2633,(R (R Z6720 u4 4) u68 68),Z2633,Z2633⟩,⟨Z3741,Z7408,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4040 u56 56) u76 76) u120 120),Z7826,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1141 7),(R Z4867 u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2021 71),Z5607,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2869,(R (R Z6816 u4 4) u68 68),Z2869,Z2869⟩⟩,⟨⟨Z436,Z4380,Z436,Z436⟩,⟨(R Z1470 u30 30),(R (R Z4999 u56 56) u120 120),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2295,Z5743,Z2295,Z2295⟩,⟨Z3257,Z6926,Z3257,Z3257⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4577 u56 56) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1703 65),(R (R (R Z5124 u56 56) u84 84) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2489,Z5833,Z2489,Z2489⟩,⟨Z3570,(R Z7130 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z4712 u56 56) u120 120),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1852,(R Z5281 u107 107),Z1852,Z1852⟩,⟨Z2656,(R (R Z6739 u4 4) u68 68),Z2656,Z2656⟩,⟨Z3783,(R Z7508 u44 44),Z3783,Z3783⟩⟩⟩,⟨⟨⟨Z294,Z4084,Z294,Z294⟩,⟨Z1182,(R Z4893 u76 76),Z1182,Z1182⟩,⟨(R Z2079 u120 120),Z5649,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z2947 57),(R (R (R Z6839 u4 4) u28 28) u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4416,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1562,(R Z5021 u107 107),Z1562,Z1562⟩,⟨Z2336,(R (R Z5765 u56 56) u120 120),Z2336,Z2336⟩,⟨Z3372,Z6968,Z3372,Z3372⟩⟩,⟨⟨Z770,(R (R (R Z4610 u56 56) u107 107) u120 120),Z770,Z770⟩,⟨Z1740,(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),Z1740,Z1740⟩,⟨(R u121 Z2547 121),(R (R Z5854 u56 56) u120 120),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3644,(R Z7288 u44 44),Z3644,Z3644⟩⟩,⟨⟨(R (R Z994 u4 4) u28 28),(R (R Z4742 u76 76) u107 107),(R (R Z994 u4 4) u28 28),(R (R Z994 u4 4) u28 28)⟩,⟨Z1900,Z5301,Z1900,Z1900⟩,⟨Z2680,(R (R Z6757 u4 4) u68 68),Z2680,Z2680⟩,⟨Z3859,Z7613,Z3859,Z3859⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3864,Z7625,(R u1 Z11 1)⟩,⟨Z1044,(R (R (R Z4748 u56 56) u76 76) u120 120),Z1044,Z1044⟩,⟨Z1914,Z5309,Z1914,Z1914⟩,⟨Z2695,(R (R Z6762 u4 4) u68 68),Z2695,Z2695⟩⟩,⟨⟨(R u7 Z317 7),Z4095,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1222,(R (R (R Z4901 u56 56) u76 76) u120 120),Z1222,Z1222⟩,⟨(R u57 Z2086 57),Z5661,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2961 121),(R (R (R (R Z6844 u4 4) u28 28) u44 44) u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4432,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u91 Z1580 91),(R Z5028 u107 107),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u126 (R u110 Z2382 110) 126),Z5777,(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,⟨Z3382,Z6977,Z3382,Z3382⟩⟩,⟨⟨Z777,(R Z4617 u107 107),Z777,Z777⟩,⟨Z1752,(R Z5174 u84 84),Z1752,Z1752⟩,⟨Z2560,(R (R Z5861 u56 56) u120 120),Z2560,Z2560⟩,⟨Z3658,Z7301,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3895 u76 76),(R Z7729 u44 44),(R u65 Z31 65)⟩,⟨Z1075,(R (R (R Z4781 u56 56) u76 76) u120 120),Z1075,Z1075⟩,⟨(R Z1949 u46 46),Z5545,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2745,(R (R Z6785 u4 4) u68 68),Z2745,Z2745⟩⟩,⟨⟨(R u7 Z336 7),(R Z4150 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z4925,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R Z5702 u56 56) u120 120),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u121 (R u91 Z3059 91) 121),(R (R Z6867 u4 4) u68 68),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨Z650,Z4467,Z650,Z650⟩,⟨Z1603,(R (R Z5051 u56 56) u120 120),Z1603,Z1603⟩,⟨Z2413,(R Z5795 u107 107),Z2413,Z2413⟩,⟨Z3447,Z7016,Z3447,Z3447⟩⟩,⟨⟨(R u1 Z821 1),Z4654,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1782,Z5225,Z1782,Z1782⟩,⟨(R Z2610 u122 122),Z6163,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3713,(R Z7356 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z88,(R Z4012 u76 76),(R Z7767 u28 28),Z88⟩,⟨Z1108,(R Z4849 u76 76),Z1108,Z1108⟩,⟨(R u7 Z1992 7),(R (R Z5581 u56 56) u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2825,(R (R Z6805 u4 4) u68 68),Z2825,Z2825⟩⟩,⟨⟨(R u1 Z401 1),Z4236,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u91 Z1388 91),Z4981,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2213 u44 44),(R (R Z5729 u56 56) u120 120),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6891 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u110 Z687 110),(R (R Z4542 u56 56) u120 120),(R u110 Z687 110),(R u110 Z687 110)⟩,⟨(R u1 Z1663 1),(R Z5105 u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2463,Z5817,Z2463,Z2463⟩,⟨Z3528,Z7069,Z3528,Z3528⟩⟩,⟨⟨(R u26 Z875 26),Z4689,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1824,(R (R Z5265 u56 56) u120 120),Z1824,Z1824⟩,⟨Z2642,(R (R Z6726 u4 4) u68 68),Z2642,Z2642⟩,⟨Z3759,(R Z7450 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z247,Z4055,(R Z7833 u44 44),Z247⟩,⟨(R u7 Z1149 7),(R Z4876 u76 76),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2043,(R Z5624 u107 107),Z2043,Z2043⟩,⟨(R Z2876 u120 120),(R (R Z6822 u4 4) u68 68),(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨Z453,(R Z4388 u107 107),Z453,Z453⟩,⟨Z1487,Z5008,Z1487,Z1487⟩,⟨(R Z2319 u46 46),Z5749,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R Z3263 u125 125),Z6934,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u71 Z739 71),Z4584,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1717,(R Z5144 u84 84),Z1717,Z1717⟩,⟨(R Z2505 u128 128),Z5838,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3596,Z7161,Z3596,Z3596⟩⟩,⟨⟨(R Z938 u27 27),(R (R Z4726 u56 56) u120 120),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1865,Z5286,Z1865,Z1865⟩,⟨Z2661,(R (R (R Z6744 u4 4) u44 44) u68 68),Z2661,Z2661⟩,⟨Z3803,Z7520,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3874,Z7631,(R u1 Z18 1)⟩,⟨Z1050,(R (R Z4758 u76 76) u84 84),Z1050,Z1050⟩,⟨Z1922,Z5510,Z1922,Z1922⟩,⟨(R (R Z2715 u84 84) u120 120),(R (R Z6767 u4 4) u68 68),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z321 71),Z4104,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z4908 u84 84),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u57 Z2099 57),(R Z5672 u107 107),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3018,(R (R (R Z6852 u4 4) u44 44) u68 68),Z3018,Z3018⟩⟩,⟨⟨Z609,Z4438,Z609,Z609⟩,⟨(R u91 Z1584 91),Z5032,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u126 (R u110 Z2390 110) 126),Z5781,(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,⟨Z3388,Z6981,Z3388,Z3388⟩⟩,⟨⟨Z794,Z4627,Z794,Z794⟩,⟨Z1757,(R (R (R Z5180 u56 56) u84 84) u120 120),Z1757,Z1757⟩,⟨Z2579,(R (R Z5867 u56 56) u120 120),Z2579,Z2579⟩,⟨Z3666,(R Z7316 u44 44),Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z35,(R Z3976 u76 76),(R Z7742 u28 28),Z35⟩,⟨Z1082,(R Z4827 u76 76),Z1082,Z1082⟩,⟨Z1957,(R Z5553 u107 107),Z1957,Z1957⟩,⟨Z2764,(R (R (R Z6789 u4 4) u44 44) u68 68),Z2764,Z2764⟩⟩,⟨⟨(R u7 Z343 7),(R Z4162 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u91 Z1369 91),Z4930,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u110 Z2169 110),Z5711,(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z6872 u4 4) u68 68),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z654,Z4494,Z654,Z654⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5055 u56 56) u120 120),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2430,(R Z5801 u107 107),Z2430,Z2430⟩,⟨Z3456,Z7026,Z3456,Z3456⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4664 u56 56) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1792,Z5236,Z1792,Z1792⟩,⟨Z2619,(R (R Z6713 u4 4) u68 68),Z2619,Z2619⟩,⟨Z3719,Z7364,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4022 u76 76),(R Z7808 u44 44),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z4858 u76 76),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u71 Z2007 71),(R (R Z5585 u56 56) u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2843,(R (R Z6809 u4 4) u68 68),Z2843,Z2843⟩⟩,⟨⟨(R u65 Z421 65),Z4370,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1392 91),Z4987,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2285,(R (R Z5735 u56 56) u120 120),Z2285,Z2285⟩,⟨Z3211,Z6908,Z3211,Z3211⟩⟩,⟨⟨(R Z699 u94 94),(R Z4554 u107 107),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1689 65),(R Z5111 u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2479 u44 44) u64 64),Z5822,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3545,Z7075,Z3545,Z3545⟩⟩,⟨⟨(R u26 Z882 26),(R (R Z4699 u56 56) u120 120),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R (R Z1843 u4 4) u44 44),Z5269,(R (R Z1843 u4 4) u44 44),(R (R Z1843 u4 4) u44 44)⟩,⟨Z2646,(R (R Z6732 u4 4) u68 68),Z2646,Z2646⟩,⟨Z3764,(R Z7475 u44 44),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z270,Z4068,(R Z7843 u44 44),Z270⟩,⟨(R u71 Z1165 71),(R Z4883 u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2054 u56 56),Z5634,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z2940 57),(R (R (R Z6829 u4 4) u28 28) u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z462,Z4399,Z462,Z462⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5012 u107 107),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u110 Z2323 110),(R Z5755 u107 107),(R u110 Z2323 110),(R u110 Z2323 110)⟩,⟨Z3326,(R Z6942 u44 44),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z746 71),(R Z4590 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1724,(R (R (R Z5154 u56 56) u84 84) u120 120),Z1724,Z1724⟩,⟨(R u57 Z2518 57),Z5846,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3614,(R Z7168 u44 44),Z3614,Z3614⟩⟩,⟨⟨(R u91 Z958 91),Z4732,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z1869 u68 68),Z5291,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨Z2665,(R (R Z6748 u4 4) u68 68),Z2665,Z2665⟩,⟨Z3823,(R Z7562 u44 44),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3878,(R Z7649 u28 28),(R u65 Z22 65)⟩,⟨Z1056,(R (R (R (R Z4765 u56 56) u76 76) u84 84) u120 120),Z1056,Z1056⟩,⟨Z1927,Z5532,Z1927,Z1927⟩,⟨Z2723,(R (R Z6774 u4 4) u68 68),Z2723,Z2723⟩⟩,⟨⟨(R u71 Z326 71),Z4116,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z4913 u84 84),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R u121 Z2126 121),Z5680,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3029 57),(R (R Z6857 u4 4) u68 68),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z628,Z4448,Z628,Z628⟩,⟨Z1589,Z5037,Z1589,Z1589⟩,⟨(R u110 Z2396 110),Z5785,(R u110 Z2396 110),(R u110 Z2396 110)⟩,⟨Z3424,Z6990,Z3424,Z3424⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z4639 u56 56) u120 120),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1761,(R Z5186 u84 84),Z1761,Z1761⟩,⟨(R Z2585 u58 58),Z5871,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3675,(R Z7333 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3996 u76 76),(R Z7753 u28 28),(R u1 Z43 1)⟩,⟨Z1092,(R (R (R Z4835 u56 56) u76 76) u120 120),Z1092,Z1092⟩,⟨(R u110 Z1968 110),Z5562,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R (R Z2770 u118 118) u125 125),(R (R Z6794 u4 4) u68 68),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4180 u56 56) u84 84) u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u91 Z1374 91),Z4968,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2177,Z5715,Z2177,Z2177⟩,⟨Z3107,(R (R (R Z6878 u4 4) u44 44) u68 68),Z3107,Z3107⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4515,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1638,(R Z5063 u84 84),Z1638,Z1638⟩,⟨Z2443,(R (R (R Z5808 u56 56) u107 107) u120 120),Z2443,Z2443⟩,⟨Z3498,Z7046,Z3498,Z3498⟩⟩,⟨⟨(R u65 Z849 65),Z4670,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1813 u107 107),(R (R Z5244 u56 56) u120 120),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2626,(R (R Z6717 u4 4) u68 68),Z2626,Z2626⟩,⟨Z3737,(R Z7393 u44 44),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4030 u76 76),(R Z7823 u44 44),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1135 7),(R Z4863 u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2016 71),(R Z5599 u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2865,(R (R Z6813 u4 4) u68 68),Z2865,Z2865⟩⟩,⟨⟨(R u65 Z428 65),Z4375,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1447,(R Z4993 u107 107),Z1447,Z1447⟩,⟨(R (R Z2292 u76 76) u107 107),(R (R Z5740 u56 56) u120 120),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨(R Z3234 u64 64),(R Z6922 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u7 Z714 7),Z4564,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1698 65),(R Z5120 u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u110 Z2484 110),(R (R Z5829 u56 56) u120 120),(R u110 Z2484 110),(R u110 Z2484 110)⟩,⟨Z3566,Z7081,Z3566,Z3566⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z4708,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1847,(R (R Z5274 u56 56) u120 120),Z1847,Z1847⟩,⟨Z2651,(R (R Z6736 u4 4) u68 68),Z2651,Z2651⟩,⟨Z3778,Z7486,Z3778,Z3778⟩⟩⟩,⟨⟨⟨Z290,Z4079,Z7852,Z290⟩,⟨(R u71 Z1172 71),(R Z4888 u76 76),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2074,(R (R Z5644 u56 56) u120 120),Z2074,Z2074⟩,⟨(R u57 Z2944 57),(R (R Z6834 u4 4) u68 68),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4411 u56 56) u120 120),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1555,Z5017,Z1555,Z1555⟩,⟨(R u110 Z2330 110),(R Z5759 u107 107),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3333,Z6957,Z3333,Z3333⟩⟩,⟨⟨Z754,(R Z4596 u107 107),Z754,Z754⟩,⟨Z1732,(R (R Z5158 u84 84) u107 107),Z1732,Z1732⟩,⟨(R u121 Z2541 121),(R (R Z5850 u56 56) u120 120),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3619,(R Z7192 u28 28),Z3619,Z3619⟩⟩,⟨⟨Z977,(R Z4739 u76 76),Z977,Z977⟩,⟨Z1893,Z5297,Z1893,Z1893⟩,⟨Z2674,(R (R Z6753 u4 4) u68 68),Z2674,Z2674⟩,⟨Z3840,Z7577,Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3882,Z7676,(R u65 Z27 65)⟩,⟨Z1070,(R Z4774 u76 76),Z1070,Z1070⟩,⟨Z1936,Z5540,Z1936,Z1936⟩,⟨Z2740,(R (R Z6779 u4 4) u68 68),Z2740,Z2740⟩⟩,⟨⟨(R u71 Z330 71),(R Z4136 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R (R Z4918 u56 56) u84 84) u120 120),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2145,Z5692,Z2145,Z2145⟩,⟨(R u121 Z3046 121),(R (R Z6861 u4 4) u68 68),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z644,(R (R Z4459 u56 56) u120 120),Z644,Z644⟩,⟨Z1594,Z5041,Z1594,Z1594⟩,⟨Z2406,(R Z5790 u107 107),Z2406,Z2406⟩,⟨Z3434,(R (R Z6997 u28 28) u44 44),Z3434,Z3434⟩⟩,⟨⟨(R Z809 u76 76),Z4647,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1765,(R (R (R Z5190 u56 56) u84 84) u120 120),Z1765,Z1765⟩,⟨Z2596,Z6059,Z2596,Z2596⟩,⟨Z3696,Z7337,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4002 u76 76),(R (R Z7759 u28 28) u44 44),(R u65 Z68 65)⟩,⟨(R Z1101 u30 30),(R Z4843 u76 76),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1984 7),Z5573,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 Z2781 62),(R (R Z6799 u4 4) u68 68),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R Z386 u68 68),Z4212,(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u91 Z1378 91),Z4975,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2207,(R (R (R Z5722 u56 56) u107 107) u120 120),Z2207,Z2207⟩,⟨(R (R Z3120 u122 122) u128 128),(R (R Z6882 u4 4) u68 68),(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨Z680,Z4527,Z680,Z680⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5067 u84 84),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2451,(R Z5813 u107 107),Z2451,Z2451⟩,⟨Z3517,Z7061,Z3517,Z3517⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4683 u56 56) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1817 u107 107),Z5260,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2634,(R (R Z6722 u4 4) u68 68),Z2634,Z2634⟩,⟨Z3752,(R Z7440 u44 44),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4042 u76 76),(R Z7828 u44 44),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1143 7),(R (R Z4868 u76 76) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2022 71),Z5611,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2872 u120 120),(R (R Z6817 u4 4) u68 68),(R Z2872 u120 120),(R Z2872 u120 120)⟩⟩,⟨⟨Z440,Z4382,Z440,Z440⟩,⟨(R Z1471 u30 30),Z5000,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2310,(R (R Z5744 u56 56) u120 120),Z2310,Z2310⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z6928 u44 44),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4578 u56 56) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1704 65),(R (R (R Z5135 u56 56) u84 84) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u110 Z2491 110),Z5834,(R u110 Z2491 110),(R u110 Z2491 110)⟩,⟨Z3589,(R (R Z7133 u28 28) u44 44),Z3589,Z3589⟩⟩,⟨⟨(R Z915 u90 90),Z4719,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1855,(R (R (R Z5282 u56 56) u107 107) u120 120),Z1855,Z1855⟩,⟨Z2657,(R (R Z6740 u4 4) u68 68),Z2657,Z2657⟩,⟨Z3786,Z7510,Z3786,Z3786⟩⟩⟩,⟨⟨⟨Z295,(R Z4086 u107 107),Z295,Z295⟩,⟨Z1193,(R (R (R Z4895 u56 56) u76 76) u120 120),Z1193,Z1193⟩,⟨(R Z2080 u120 120),(R (R Z5650 u56 56) u120 120),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R u57 Z2948 57) u58 58),(R (R (R Z6840 u4 4) u28 28) u68 68),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨Z497,Z4418,Z497,Z497⟩,⟨Z1563,(R Z5022 u107 107),Z1563,Z1563⟩,⟨Z2339,(R (R Z5771 u56 56) u120 120),Z2339,Z2339⟩,⟨Z3373,(R Z6972 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z771,(R (R (R Z4611 u56 56) u107 107) u120 120),Z771,Z771⟩,⟨Z1741,(R Z5168 u84 84),Z1741,Z1741⟩,⟨(R u121 Z2548 121),(R (R Z5857 u56 56) u120 120),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3645,Z7293,Z3645,Z3645⟩⟩,⟨⟨(R (R Z995 u4 4) u28 28),(R Z4744 u76 76),(R (R Z995 u4 4) u28 28),(R (R Z995 u4 4) u28 28)⟩,⟨Z1903,Z5302,Z1903,Z1903⟩,⟨Z2681,(R (R Z6758 u4 4) u68 68),Z2681,Z2681⟩,⟨Z3860,Z7615,Z3860,Z3860⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35810 ok35810)
