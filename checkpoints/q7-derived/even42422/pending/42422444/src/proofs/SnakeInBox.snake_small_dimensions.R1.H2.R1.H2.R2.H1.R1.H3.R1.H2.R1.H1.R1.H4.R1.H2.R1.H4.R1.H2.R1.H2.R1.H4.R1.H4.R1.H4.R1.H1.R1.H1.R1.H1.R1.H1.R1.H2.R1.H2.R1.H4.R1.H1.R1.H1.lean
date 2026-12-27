import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s34323 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3473729) (lf 127554355527716) (lf 155653)) (node (lf 12953329821) (lf 864776894657495068) (lf 12953329821) (lf 12953329821)) (node (lf 12819292319) (lf 125357211287616) (lf 12819292319) (lf 12819292319)) (node (lf 9003074085041039229092) (lf 6272559594774731063308) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 106507) (lf 9060024331) (lf 111062486171696) (lf 106507)) (node (lf 57727112241161) (lf 1035930175722176552) (lf 57727112241161) (lf 57727112241161)) (node (lf 47833655337027) (lf 1035947767908483158) (lf 47833655337027) (lf 47833655337027)) (node (lf 131407546245323) (lf 6493929535256949604372) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1543675923) (lf 100064618266676) (lf 8781695132953935151192) (lf 1543675923)) (node (lf 3154468903) (lf 8633977040986658373676) (lf 3154468903) (lf 3154468903)) (node (lf 8634004080183119200394) (lf 134705745166440) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 206716307161176) (lf 8560027923010472411158) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 120409073901723) (lf 13691314252) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015642742935) (lf 8043645207327418089526) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610245066907) (lf 828752500516749320) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326223) (lf 6125057710773940551712) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597575) (lf 3277139) (lf 107763280150566) (lf 1597575)) (node (lf 11476967587) (lf 102265050841116) (lf 11476967587) (lf 11476967587)) (node (lf 106115557171377) (lf 126457259802696) (lf 106115557171377) (lf 106115557171377)) (node (lf 131407277777063) (lf 7010456379322219577356) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 112710479126669) (lf 918820095219302428) (lf 1071964475802632260) (lf 112710479126669)) (node (lf 102816082665643) (lf 981896874993221672) (lf 102816082665643) (lf 102816082665643)) (node (lf 8486430125394151096454) (lf 1103490769484300296) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906480301) (lf 7010483405318030360596) (lf 15906480301) (lf 15906480301))) (node (node (lf 1243008891726479364) (lf 126452897726516) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 8781505959783715651750) (lf 8486511174787770613804) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1695823) (lf 1103512765085892696) (lf 1695823) (lf 1695823)) (node (lf 17249001711) (lf 8781442895090918227990) (lf 17249001711) (lf 17249001711))) (node (node (lf 1946329101) (lf 16644104312) (lf 1946329101) (lf 1946329101)) (node (lf 1414164371814629402) (lf 126456051843126) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 53332690001999) (lf 8560036922513145774088) (lf 53332690001999) (lf 53332690001999)) (node (lf 3490079) (lf 12349341728) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2483200005) (lf 3408231) (lf 1044936280029069354) (lf 2483200005)) (node (lf 55528894275589) (lf 981870486714236956) (lf 55528894275589) (lf 55528894275589)) (node (lf 5570601027) (lf 125358016593996) (lf 5570601027) (lf 5570601027)) (node (lf 57731273498665) (lf 90169349013516) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 647215) (lf 109960223064104) (lf 111063425695806) (lf 647215)) (node (lf 26941055131661) (lf 1035947767908483112) (lf 26941055131661) (lf 26941055131661)) (node (lf 12101532535098123534344) (lf 1103472078725873686) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 974899) (lf 7231916391796985692180) (lf 974899) (lf 974899))) (node (node (lf 12416458903) (lf 1116992772206690358) (lf 12416458903) (lf 12416458903)) (node (lf 105564995944592) (lf 1008911876090232884) (lf 105564995944592) (lf 105564995944592)) (node (lf 5839151123) (lf 5903624711100845686792) (lf 5839151123) (lf 5839151123)) (node (lf 2105569) (lf 122055857782806) (lf 2105569) (lf 2105569))) (node (node (lf 2080595991) (lf 1026943869403299936) (lf 2080595991) (lf 2080595991)) (node (lf 855786745484361882) (lf 8043645209526441345082) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 140752589668568) (lf 8560081958509419560968) (lf 140752589668568) (lf 140752589668568)) (node (lf 3457321) (lf 8560262115688654241824) (lf 3457321) (lf 3457321)))) (node (node (node (lf 188423) (lf 3359091) (lf 972878686393663536) (lf 188423)) (node (lf 88858040197222780681601030) (lf 109955995041832) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 11953940559313576148996) (lf 125358956118106) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 108807751456828358694338600) (lf 12349177868) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 7600842271574581133446) (lf 94567060111404) (lf 122059079008326) (lf 7600842271574581133446)) (node (lf 130304007577765) (lf 819749695953223724) (lf 130304007577765) (lf 130304007577765)) (node (lf 1044953874296242312) (lf 16443015204) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 2023543) (lf 130851816718356) (lf 2023543) (lf 2023543))) (node (node (lf 972865490509791368) (lf 900825487650652224) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1387137825643986964) (lf 16643981364) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 53332287348809) (lf 6272586614173472079880) (lf 53332287348809) (lf 53332287348809)) (node (lf 3383707) (lf 7305649328194964455450) (lf 3383707) (lf 3383707))) (node (node (lf 1318945) (lf 864776894657396764) (lf 1318945) (lf 1318945)) (node (lf 11732412989545260630046) (lf 128655343566906) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15772442819) (lf 108860778528776) (lf 15772442819) (lf 15772442819)) (node (lf 3473717) (lf 7305703376888051138596) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 548875) (lf 3195205) (lf 7231916401692590342182) (lf 548875)) (node (lf 123708011454621) (lf 981870486713958428) (lf 123708011454621) (lf 123708011454621)) (node (lf 175926223028272) (lf 981890277923536960) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892455) (lf 7453151215494289850380) (lf 1892455) (lf 1892455))) (node (node (lf 1155211) (lf 105562176487435) (lf 127555160834096) (lf 1155211)) (node (lf 57727649128457) (lf 981890277923356712) (lf 57727649128457) (lf 57727649128457)) (node (lf 56630687899719) (lf 1117018059967332438) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407411765419) (lf 6051225691885624573972) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 10134659219) (lf 109960491499572) (lf 10134659219) (lf 10134659219)) (node (lf 7449468967) (lf 119858310889516) (lf 7449468967) (lf 7449468967)) (node (lf 1679437) (lf 1103509465208782916) (lf 1679437) (lf 1679437)) (node (lf 136904835801273) (lf 91269531746326) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 8043618172539944263818) (lf 1053954472051294284) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 9076653869361651925142) (lf 8265042165009354391606) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122060489244826) (lf 8560027915313891016712) (lf 122060489244826) (lf 122060489244826)) (node (lf 3277077) (lf 6272640670563140157472) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1335443) (lf 3211615) (lf 122056931524646) (lf 1335443)) (node (lf 12013854883) (lf 109961632350236) (lf 12013854883) (lf 12013854883)) (node (lf 141300197695665) (lf 8265123239698251857992) (lf 141300197695665) (lf 141300197695665)) (node (lf 135805726941351) (lf 6051252709085342334988) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 112711552835717) (lf 981870490002604060) (lf 14497022040) (lf 112711552835717)) (node (lf 129205167038635) (lf 704552) (lf 129205167038635) (lf 129205167038635)) (node (lf 1646665) (lf 1103466580496564236) (lf 1646665) (lf 1646665)) (node (lf 16040943847) (lf 7969714097152671875092) (lf 16040943847) (lf 16040943847))) (node (node (lf 1237015) (lf 837769595309211702) (lf 1237015) (lf 1237015)) (node (lf 4362477613) (lf 100061329932340) (lf 4362477613) (lf 4362477613)) (node (lf 6375989319) (lf 5682227753418909384712) (lf 6375989319) (lf 6375989319)) (node (lf 17248936127) (lf 12349259798) (lf 17248936127) (lf 17248936127))) (node (node (lf 103914386186389) (lf 123154362794070) (lf 103914386186389) (lf 103914386186389)) (node (lf 105016045559979) (lf 1008906378532274230) (lf 105016045559979) (lf 105016045559979)) (node (lf 15101321423) (lf 7010528434717234380808) (lf 15101321423) (lf 15101321423)) (node (lf 3277089) (lf 107762877497376) (lf 3277089) (lf 3277089)))) (node (node (node (lf 10000343173) (lf 3359083) (lf 8560181056392919564330) (lf 10000343173)) (node (lf 94569074278532) (lf 837764092583575592) (lf 94569074278532) (lf 94569074278532)) (node (lf 14161584323) (lf 981896874993303628) (lf 14161584323) (lf 14161584323)) (node (lf 66527500755017) (lf 91268860657676) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1302673) (lf 1138728) (lf 130854635290686) (lf 1302673)) (node (lf 1351106279510458380) (lf 1117018059967332392) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 128107668906183) (lf 1103509462121775126) (lf 128107668906183) (lf 128107668906183)) (node (lf 2007267) (lf 12349243412) (lf 2007267) (lf 2007267))) (node (node (lf 14564139159) (lf 12483354682) (lf 14564139159) (lf 14564139159)) (node (lf 3557187619) (lf 981894675969933364) (lf 3557187619) (lf 3557187619)) (node (lf 119860928987282) (lf 81372987424776) (lf 119860928987282) (lf 119860928987282)) (node (lf 17248821441) (lf 8560262110191096102934) (lf 17248821441) (lf 17248821441))) (node (node (lf 6375596055) (lf 1035953267949748324) (lf 6375596055) (lf 6375596055)) (node (lf 12953559213) (lf 8265042167208377647162) (lf 12953559213) (lf 12953559213)) (node (lf 140752589619360) (lf 999900281473581064) (lf 140752589619360) (lf 140752589619360)) (node (lf 3244331) (lf 7305658340891777351716) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1237127) (lf 3375481) (lf 7305766433879904206896) (lf 1237127)) (node (lf 127005875298467) (lf 119852807651368) (lf 127005875298467) (lf 127005875298467)) (node (lf 125907840311491) (lf 125359358771296) (lf 125907840311491) (lf 125907840311491)) (node (lf 136904835899593) (lf 107761535320076) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 3288473613) (lf 900814492534374444) (lf 8781623065464292442182) (lf 3288473613)) (node (lf 130303739076749) (lf 8043618180232095678508) (lf 130303739076749) (lf 130303739076749)) (node (lf 99740291179273090748661770) (lf 134702523793446) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7986798679) (lf 7010456384819777716246) (lf 7986798679) (lf 7986798679))) (node (node (lf 972878685320413320) (lf 1008911878707740736) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 34638307680279) (lf 1026940568519524404) (lf 34638307680279) (lf 34638307680279)) (node (lf 12691900407449987498056) (lf 7305604282303086018568) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3260681) (lf 828755800259641370) (lf 3260681) (lf 3260681))) (node (node (lf 10625612834976808796176) (lf 1026906483658653724) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 12953575611) (lf 9150566947541339553850) (lf 12953575611) (lf 12953575611)) (node (lf 57731139018789) (lf 8781541966586139164680) (lf 57731139018789) (lf 57731139018789)) (node (lf 3359035) (lf 12349374500) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1106053) (lf 3227975) (lf 8560081975002093977638) (lf 1106053)) (node (lf 123708011454609) (lf 6863008536317934354460) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115691421873) (lf 9150639008433912496192) (lf 106115691421873) (lf 106115691421873)) (node (lf 61029808365639) (lf 5903633720499123699724) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1155085) (lf 136348502523915) (lf 8781695110963702595632) (lf 1155085)) (node (lf 10920940892388331913224) (lf 1053947873035026472) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 98531217785703672605851654) (lf 9150639022727563657306) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1071986469458493610) (lf 7010456383720266088468) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 10403111059) (lf 1138740) (lf 10403111059) (lf 10403111059)) (node (lf 12819243183) (lf 128654404042796) (lf 12819243183) (lf 12819243183)) (node (lf 112713566560397) (lf 1103509465343000646) (lf 112713566560397) (lf 112713566560397)) (node (lf 9187586568371679461560) (lf 828755799991205910) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 18143888236557) (lf 1138774) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953526455) (lf 8043699250522946633782) (lf 12953526455) (lf 12953526455)) (node (lf 745549) (lf 828753600028393480) (lf 745549) (lf 745549)) (node (lf 3277079) (lf 6494019613846566944800) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1089541) (lf 3514795) (lf 8781695105466144456742) (lf 1089541)) (node (lf 8338730055520019054755) (lf 9150503880653881835548) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 9445602264933595545776) (lf 8634085142770878251080) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9076870068535266394278) (lf 7010483400919983849484) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 7527046280383705464964) (lf 1116978478555529244) (lf 1044953873154637912) (lf 7527046280383705464964)) (node (lf 129205167022243) (lf 15435874344) (lf 129205167022243) (lf 129205167022243)) (node (lf 57730333745223) (lf 1103500665357533196) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040911023) (lf 6272640663966070390804) (lf 16040911023) (lf 16040911023))) (node (node (lf 10256777044238822162438) (lf 12214919222) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 91880723694654925561987088) (lf 981886979388424244) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14966972619) (lf 6272523563778688778248) (lf 14966972619) (lf 14966972619)) (node (lf 16577716415) (lf 8560145016600784257046) (lf 16577716415) (lf 16577716415))) (node (node (lf 846764701413228692) (lf 136348502523990) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 105015911276715) (lf 8412697182392592056374) (lf 105015911276715) (lf 105015911276715)) (node (lf 1008928926708908190) (lf 7969759126551875895304) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3260709) (lf 108862389141536) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11074117765) (lf 3539307) (lf 127554758180906) (lf 11074117765)) (node (lf 1026915284114751620) (lf 11543085096) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15235342531) (lf 9150639015030982262860) (lf 15235342531) (lf 15235342531)) (node (lf 7047258185) (lf 7969759128750899150860) (lf 7047258185) (lf 7047258185))) (node (node (lf 1433739) (lf 123154362794024) (lf 8560181070686570725444) (lf 1433739)) (node (lf 130304007577771) (lf 11543150636) (lf 130304007577771) (lf 130304007577771)) (node (lf 119310502109321) (lf 16442982432) (lf 119310502109321) (lf 119310502109321)) (node (lf 2023635) (lf 107762072190996) (lf 2023635) (lf 2023635))) (node (node (lf 12416360585) (lf 1008908580441292858) (lf 12416360585) (lf 12416360585)) (node (lf 12282388643) (lf 1008918473160097844) (lf 12282388643) (lf 12282388643)) (node (lf 52232641470535) (lf 6272568599774962565128) (lf 52232641470535) (lf 52232641470535)) (node (lf 3260675) (lf 6272613645666841002010) (lf 3260675) (lf 3260675))) (node (node (lf 12819112095) (lf 1117018061242564708) (lf 12819112095) (lf 12819112095)) (node (lf 1564735) (lf 8043699252721969889338) (lf 1564735) (lf 1564735)) (node (lf 7181492323) (lf 7453340364479616499720) (lf 7181492323) (lf 7181492323)) (node (lf 3391789) (lf 8781397866791225835556) (lf 3391789) (lf 3391789)))) (node (node (node (lf 9740061023700435124228) (lf 3473785) (lf 107763951239216) (lf 9740061023700435124228)) (node (lf 1035927981061849222) (lf 136347495333928) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 125907840311429) (lf 126459138850916) (lf 125907840311429) (lf 125907840311429)) (node (lf 1117020816129425608) (lf 111060070252556) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 9731940489) (lf 11543863340) (lf 130855440597066) (lf 9731940489)) (node (lf 8707709976289488486540) (lf 864785692227010604) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 129206509478091) (lf 1103512761730449446) (lf 129206509478091) (lf 129206509478091)) (node (lf 16712130791) (lf 8560009908611962896406) (lf 16712130791) (lf 16712130791))) (node (node (lf 85232590831888008332066826) (lf 13422878792) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11437512784544503578646) (lf 1117021358502264884) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16711885001) (lf 6125039683181291503624) (lf 16711885001) (lf 16711885001)) (node (lf 3244301) (lf 96767358402586) (lf 3244301) (lf 3244301))) (node (node (lf 10625756967207516209168) (lf 7379472334386467536924) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 12953575599) (lf 8633977051981774651456) (lf 12953575599) (lf 12953575599)) (node (lf 128108474425541) (lf 122054918258696) (lf 128108474425541) (lf 128108474425541)) (node (lf 3211583) (lf 104464611000356) (lf 3211583) (lf 3211583))))) (node (node (node (node (lf 1597573) (lf 3162443) (lf 12349390886) (lf 1597573)) (node (lf 2885984291) (lf 8043600157037493141532) (lf 2885984291) (lf 2885984291)) (node (lf 141300197744825) (lf 13422477384) (lf 141300197744825) (lf 141300197744825)) (node (lf 108203214782563847118798886) (lf 6125012663782550487052) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 81000833945388945089052676) (lf 819740903416971292) (lf 1044939579503476798) (lf 81000833945388945089052676)) (node (lf 58827831861283) (lf 1035937872303685672) (lf 58827831861283) (lf 58827831861283)) (node (lf 113812943986883) (lf 1103473177297993736) (lf 113812943986883) (lf 113812943986883)) (node (lf 15906726093) (lf 6051252713483388846100) (lf 15906726093) (lf 15906726093))) (node (node (lf 7748434236364146507923) (lf 119856096297012) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040452267) (lf 8412697176895033917484) (lf 16040452267) (lf 16040452267)) (node (lf 112713499443340) (lf 16443572328) (lf 112713499443340) (lf 112713499443340)) (node (lf 2007277) (lf 7231916392896497319958) (lf 2007277) (lf 2007277))) (node (node (lf 1946378253) (lf 15033524320) (lf 1946378253) (lf 1946378253)) (node (lf 136352328261814) (lf 12214517814) (lf 136352328261814) (lf 136352328261814)) (node (lf 630813) (lf 7453232278088559411208) (lf 630813) (lf 630813)) (node (lf 3195163) (lf 7305703374689027883040) (lf 3195163) (lf 3195163)))) (node (node (node (lf 4630585349) (lf 3424613) (lf 7305703380186586021930) (lf 4630585349)) (node (lf 55528357437477) (lf 125354795368476) (lf 55528357437477) (lf 55528357437477)) (node (lf 9445602263833815416992) (lf 9150639012831959007304) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 9076870067985174806694) (lf 7969714092754625363980) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 385041) (lf 9328558120) (lf 7969876249829001691198) (lf 385041)) (node (lf 8633913990596238000266) (lf 125351037157416) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 48933166948361) (lf 134702523645972) (lf 48933166948361) (lf 48933166948361)) (node (lf 202317522337840) (lf 6494019607249497178132) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 12282224791) (lf 1008906381149601846) (lf 12282224791) (lf 12282224791)) (node (lf 105564995961004) (lf 900825483422728244) (lf 105564995961004) (lf 105564995961004)) (node (lf 16040845519) (lf 7453115184498247565320) (lf 16040845519) (lf 16040845519)) (node (lf 140753998954686) (lf 108861718052886) (lf 140753998954686) (lf 140753998954686))) (node (node (lf 1302559) (lf 1053962168632688730) (lf 1302559) (lf 1302559)) (node (lf 855787295844221098) (lf 8486511180285328752694) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 6510288929) (lf 7305703361494888349704) (lf 6510288929) (lf 6510288929)) (node (lf 3309863) (lf 118757993938976) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221798021) (lf 3441009) (lf 882806693846089776) (lf 13221798021)) (node (lf 30239724216359) (lf 1026915279751708712) (lf 30239724216359) (lf 30239724216359)) (node (lf 1613893) (lf 15435874390) (lf 1613893) (lf 1613893)) (node (lf 57731139051561) (lf 7305703363693911605260) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1695879) (lf 126453166161960) (lf 8560262135479863541828) (lf 1695879)) (node (lf 103915460059277) (lf 1035922479140732972) (lf 103915460059277) (lf 103915460059277)) (node (lf 972888033719779464) (lf 1103475378200330276) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1728691) (lf 111060607123476) (lf 1728691) (lf 1728691))) (node (node (lf 14563942537) (lf 1035930178205564986) (lf 14563942537) (lf 14563942537)) (node (lf 837769598262853778) (lf 15033172020) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 103367511432038939215151174) (lf 82472499068936) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3326211) (lf 87971265249306) (lf 3326211) (lf 3326211))) (node (node (lf 14966579355) (lf 1117021359777448042) (lf 14966579355) (lf 14966579355)) (node (lf 35738356211743) (lf 119859250413626) (lf 35738356211743) (lf 35738356211743)) (node (lf 15369789603) (lf 107761266884616) (lf 15369789603) (lf 15369789603)) (node (lf 3309873) (lf 7305676355290286866468) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13490004101) (lf 3219847) (lf 108863462883376) (lf 13490004101)) (node (lf 22542605918217) (lf 12482723880) (lf 22542605918217) (lf 22542605918217)) (node (lf 1026930679425286276) (lf 136354877866086) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 61030076604459) (lf 130851279847436) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 11879456905) (lf 1026915282369413164) (lf 130856380121176) (lf 11879456905)) (node (lf 3288719403) (lf 7527172396562072010796) (lf 3288719403) (lf 3288719403)) (node (lf 120410416439491) (lf 1103509463866605616) (lf 120410416439491) (lf 120410416439491)) (node (lf 16577781943) (lf 6493992586751244533782) (lf 16577781943) (lf 16577781943))) (node (node (lf 120407194837147) (lf 1026930675532202056) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015777091735) (lf 8412553067204515938358) (lf 105015777091735) (lf 105015777091735)) (node (lf 6107586587) (lf 87970057289736) (lf 6107586587) (lf 6107586587)) (node (lf 3211535) (lf 108861986488346) (lf 3211535) (lf 3211535))) (node (node (lf 12953329823) (lf 8412490002516081475612) (lf 12953329823) (lf 12953329823)) (node (lf 12819325111) (lf 9150503900445091135552) (lf 12819325111) (lf 12819325111)) (node (lf 130307766132901) (lf 8781695088973470040072) (lf 130307766132901) (lf 130307766132901)) (node (lf 3350935) (lf 108862657576996) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 286725) (lf 3522881) (lf 8560262117887677497380) (lf 286725)) (node (lf 15100813469) (lf 900805692213329948) (lf 15100813469) (lf 15100813469)) (node (lf 7084410014100092207262) (lf 126456722931776) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 9003056068993060733092) (lf 828743704692031500) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 221195) (lf 9060122635) (lf 7969903263730184568880) (lf 221195)) (node (lf 26940786647049) (lf 900825483422728232) (lf 26940786647049) (lf 26940786647049)) (node (lf 56629748359235) (lf 1053962166686400598) (lf 56629748359235) (lf 56629748359235)) (node (lf 131407546245291) (lf 7010438369321756573716) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1812111379) (lf 102263641554996) (lf 8781695136252470034526) (lf 1812111379)) (node (lf 4228243499) (lf 112161729380396) (lf 4228243499) (lf 4228243499)) (node (lf 8634058124478226456714) (lf 1103500668712976446) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 206716307046488) (lf 6494001593950499291158) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 120409073868947) (lf 13691347020) (lf 120409073868947) (lf 120409073868947)) (node (lf 135801968320663) (lf 8486367065097252634678) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610245001371) (lf 7305649318299359805448) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178773) (lf 6272631663363885400096) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1204363) (lf 3359063) (lf 108862791794726) (lf 1204363)) (node (lf 12013838499) (lf 8043618171436002656284) (lf 12013838499) (lf 12013838499)) (node (lf 106115557171361) (lf 128656283091016) (lf 106115557171361) (lf 106115557171361)) (node (lf 128108608413863) (lf 7305604284502109274124) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 112711552868493) (lf 10470088732) (lf 13289062470) (lf 112711552868493)) (node (lf 129204361732267) (lf 1008918473160097832) (lf 129204361732267) (lf 129204361732267)) (node (lf 1035937878814244998) (lf 16442785800) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1067481769849749676) (lf 7305631310497920057364) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10537312403) (lf 126453166161972) (lf 10537312403) (lf 10537312403)) (node (lf 1450033) (lf 9150611975841031946284) (lf 1450033) (lf 1450033)) (node (lf 5302214727) (lf 1103509466953613406) (lf 5302214727) (lf 5302214727)) (node (lf 17249001695) (lf 855785094336987158) (lf 17249001695) (lf 17249001695))) (node (node (lf 88521223397525) (lf 16644137080) (lf 88521223397525) (lf 88521223397525)) (node (lf 1414164371814563866) (lf 128655075131446) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 12913148743045081579550) (lf 8781397851398063046664) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3178785) (lf 1044936279357980704) (lf 3178785) (lf 3178785)))) (node (node (node (lf 4630683653) (lf 3424615) (lf 7969849217236121141290) (lf 4630683653)) (node (lf 88255274378863047984037892) (lf 9150566931048665137180) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5033746499) (lf 126457528238156) (lf 5033746499) (lf 5033746499)) (node (lf 8121032807) (lf 7969732107153134878732) (lf 8121032807) (lf 8121032807))) (node (node (lf 81605370723245044590002182) (lf 109960491499560) (lf 7969903271426765963326) (lf 81605370723245044590002182)) (node (lf 24741897609229) (lf 1053962166686400552) (lf 24741897609229) (lf 24741897609229)) (node (lf 119310502125765) (lf 1103490770423824406) (lf 119310502125765) (lf 119310502125765)) (node (lf 811059) (lf 7305703368091958116372) (lf 811059) (lf 811059))) (node (node (lf 14563942551) (lf 1116992772475125814) (lf 14563942551) (lf 14563942551)) (node (lf 1466419) (lf 1026926274868150324) (lf 1466419) (lf 1466419)) (node (lf 12470404365078690807826) (lf 6051198663690790535176) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 2105537) (lf 127553416003606) (lf 2105537) (lf 2105537))) (node (node (lf 4228112411) (lf 1035951068658057312) (lf 4228112411) (lf 4228112411)) (node (lf 12953559227) (lf 7527172404258653405242) (lf 12953559227) (lf 12953559227)) (node (lf 123709958062240) (lf 909828288926007304) (lf 123709958062240) (lf 123709958062240)) (node (lf 3522857) (lf 6272640672762163413028) (lf 3522857) (lf 3522857)))) (node (node (node (lf 319495) (lf 3391859) (lf 1044936280431722544) (lf 319495)) (node (lf 88859811084653856798556166) (lf 112155286732840) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 11953940561512800755716) (lf 126458467762266) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 136904835916005) (lf 972878683977744396) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1187857) (lf 819749699241558060) (lf 127556637229126) (lf 1187857)) (node (lf 103915728511117) (lf 8043600165833586163756) (lf 103915728511117) (lf 103915728511117)) (node (lf 1663051) (lf 1103500666968145956) (lf 1663051) (lf 1663051)) (node (lf 8121147495) (lf 8560262109091584475156) (lf 8121147495) (lf 8121147495))) (node (node (lf 972878685320429716) (lf 12886007872) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 169328347742228) (lf 119852807929908) (lf 169328347742228) (lf 169328347742228)) (node (lf 66526963769431) (lf 6493947543058389352456) (lf 66526963769431) (lf 66526963769431)) (node (lf 3178761) (lf 6272640667264605274138) (lf 3178761) (lf 3178761))) (node (node (lf 53330676293663) (lf 900805692213231644) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115691405495) (lf 136351925076026) (lf 106115691405495) (lf 106115691405495)) (node (lf 15772442787) (lf 7969885227341442498568) (lf 15772442787) (lf 15772442787)) (node (lf 3522869) (lf 96768029491236) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 286739) (lf 3342661) (lf 7305703377987562766374) (lf 286739)) (node (lf 12953329809) (lf 1008892084880834588) (lf 12953329809) (lf 12953329809)) (node (lf 175926223028256) (lf 1026926274868330560) (lf 175926223028256) (lf 175926223028256)) (node (lf 61029942616135) (lf 81373255860236) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1269899) (lf 109960223064075) (lf 130853695766576) (lf 1269899)) (node (lf 10920688686960707141640) (lf 1008911876090232872) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 56630687883331) (lf 9150593986731289870426) (lf 56630687883331) (lf 56630687883331)) (node (lf 129207851638955) (lf 6125012668180596998164) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 10403094675) (lf 112159246352436) (lf 10403094675) (lf 10403094675)) (node (lf 7449600047) (lf 123156845821996) (lf 7449600047) (lf 7449600047)) (node (lf 5167996997) (lf 16443293766) (lf 5167996997) (lf 5167996997)) (node (lf 9445854497302812360920) (lf 7969741119849947774998) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 8043618172539877081226) (lf 1053954472319729740) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9076626847213796245654) (lf 8633977046484216512566) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122060489179290) (lf 8781388844198808289288) (lf 122060489179290) (lf 122060489179290)) (node (lf 3162391) (lf 6494001599448057430048) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597587) (lf 3244383) (lf 127554489745446) (lf 1597587)) (node (lf 15235080355) (lf 9150485866255372320796) (lf 15235080355) (lf 15235080355)) (node (lf 141300197695649) (lf 8486484168583169130568) (lf 141300197695649) (lf 141300197695649)) (node (lf 131407143297191) (lf 6125039685380314759180) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 112711552966797) (lf 1026906486276390940) (lf 14899675230) (lf 112711552966797)) (node (lf 102816082649251) (lf 14630469672) (lf 102816082649251) (lf 102816082649251)) (node (lf 48933166964805) (lf 1103472078054785036) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040943823) (lf 6125057704176870785044) (lf 16040943823) (lf 16040943823))) (node (node (lf 47832447049751) (lf 837769595577647158) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362477609) (lf 1026920777309929524) (lf 4362477609) (lf 4362477609)) (node (lf 7449731143) (lf 5903588682303826657288) (lf 7449731143) (lf 7449731143)) (node (lf 17248805055) (lf 972878684648833046) (lf 17248805055) (lf 17248805055))) (node (node (lf 103914386186381) (lf 123151745466379) (lf 103914386186381) (lf 103914386186381)) (node (lf 105016045559963) (lf 1026920777310191670) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101321375) (lf 7305676339897124077576) (lf 15101321375) (lf 15101321375)) (node (lf 3293473) (lf 7969876233336327274528) (lf 3293473) (lf 3293473)))) (node (node (node (lf 11074084997) (lf 3391851) (lf 8781541985277836836906) (lf 11074084997)) (node (lf 125355869642914) (lf 864785690750451752) (lf 125355869642914) (lf 125355869642914)) (node (lf 15235326147) (lf 1117004865827684428) (lf 15235326147) (lf 15235326147)) (node (lf 66527500754985) (lf 8560036924712169029644) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1433745) (lf 9060401192) (lf 8560262132181328658494) (lf 1433745)) (node (lf 1351106279510409228) (lf 1117019159478976552) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 119310502125705) (lf 1103469879971020826) (lf 119310502125705) (lf 119310502125705)) (node (lf 2007251) (lf 104463537258516) (lf 2007251) (lf 2007251))) (node (node (lf 10805747849) (lf 12483387450) (lf 10805747849) (lf 10805747849)) (node (lf 3557187603) (lf 1008916274136809524) (lf 3557187603) (lf 3557187603)) (node (lf 52232775721031) (lf 5903633718300100444168) (lf 52232775721031) (lf 52232775721031)) (node (lf 3162371) (lf 8781695096670051434518) (lf 3162371) (lf 3162371))) (node (node (lf 6375858207) (lf 1053967666190827620) (lf 6375858207) (lf 6375858207)) (node (lf 12953559197) (lf 8486403096093294919738) (lf 12953559197) (lf 12953559197)) (node (lf 1859683) (lf 1044936277747367944) (lf 1859683) (lf 1859683)) (node (lf 3260715) (lf 91270471270436) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1368199) (lf 3408249) (lf 104465416306736) (lf 1368199)) (node (lf 127005875364007) (lf 123151745187880) (lf 127005875364007) (lf 127005875364007)) (node (lf 125907840344261) (lf 126458870415456) (lf 125907840344261) (lf 125907840344261)) (node (lf 1117020816129425608) (lf 8560172032700990390284) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 2214731785) (lf 900814492802809900) (lf 8560289158177139441734) (lf 2214731785)) (node (lf 6936768500368374268044) (lf 8412553061706957799468) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 99740291233317385788735498) (lf 16443031590) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7986798647) (lf 84672461881366) (lf 7986798647) (lf 7986798647))) (node (node (lf 1269787) (lf 1035933476740448320) (lf 1269787) (lf 1269787)) (node (lf 30239992635415) (lf 1117012562409111604) (lf 30239992635415) (lf 30239992635415)) (node (lf 136904298930377) (lf 7453178234893030866952) (lf 136904298930377) (lf 136904298930377)) (node (lf 3293449) (lf 7010528444612839030810) (lf 3293449) (lf 3293449))) (node (node (lf 10625756950164884652048) (lf 1116978477548240924) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 106115691372719) (lf 109964048269376) (lf 106115691372719) (lf 106115691372719)) (node (lf 1603338648727339076) (lf 111059801817096) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3391803) (lf 972878685588357156) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138821) (lf 3260743) (lf 8781442903887011250214) (lf 1138821)) (node (lf 8265006124671624773776) (lf 7379517370382741323804) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 106115691421857) (lf 112163608428616) (lf 106115691421857) (lf 106115691421857)) (node (lf 56631493189671) (lf 6272568601973985820684) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 42333143932933) (lf 85771235426332) (lf 891817192172601406) (lf 42333143932933)) (node (lf 1400875) (lf 1116998268757737512) (lf 1400875) (lf 1400875)) (node (lf 98531217821732469624815622) (lf 9150639026026098540640) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1062978719843958954) (lf 7305604288900155785236) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 14161207443) (lf 9060401204) (lf 14161207443) (lf 14161207443)) (node (lf 16040468655) (lf 136350985551916) (lf 16040468655) (lf 16040468655)) (node (lf 130305886871693) (lf 16443326538) (lf 130305886871693) (lf 130305886871693)) (node (lf 2105589) (lf 93468555034646) (lf 2105589) (lf 2105589))) (node (node (lf 2214830107) (lf 14630838362) (lf 2214830107) (lf 2214830107)) (node (lf 136902151184567) (lf 8265060179407863906358) (lf 136902151184567) (lf 136902151184567)) (node (lf 745501) (lf 7010510420318724866056) (lf 745501) (lf 745501)) (node (lf 3293463) (lf 7969759139746015428640) (lf 3293463) (lf 3293463)))) (node (node (node (lf 872488965) (lf 3539297) (lf 828759099868315690) (lf 872488965)) (node (lf 1351717) (lf 10469687324) (lf 1351717) (lf 1351717)) (node (lf 9445602264933595545760) (lf 8486529204579442917448) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 8781695141208057757862) (lf 7305631306099873546252) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 7527046286980976582794) (lf 1116978478823964700) (lf 1071975470918910040) (lf 7527046286980976582794)) (node (lf 6862972516324592599178) (lf 15704342568) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 48933166964745) (lf 1103466581033435156) (lf 48933166964745) (lf 48933166964745)) (node (lf 1076488969238724782) (lf 6494001592850987663380) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10256777044239291965446) (lf 12214951990) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 106114751783085) (lf 1008908577555300404) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040714443) (lf 6493884492663606050824) (lf 16040714443) (lf 16040714443)) (node (lf 16040845503) (lf 8781505945485701529622) (lf 16040845503) (lf 16040845503))) (node (node (lf 846764701413228684) (lf 1026940570868416602) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 105015911276699) (lf 8486484158687564480566) (lf 105015911276699) (lf 105015911276699)) (node (lf 1843297) (lf 8191120055436793167880) (lf 1843297) (lf 1843297)) (node (lf 3162407) (lf 8560181050895361425440) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221601413) (lf 3285391) (lf 130853293113386) (lf 13221601413)) (node (lf 125355869642884) (lf 94563771711528) (lf 125355869642884) (lf 125355869642884)) (node (lf 14161633475) (lf 14630469718) (lf 14161633475) (lf 14161633475)) (node (lf 7047258153) (lf 8781415867995595816972) (lf 7047258153) (lf 7047258153))) (node (node (lf 1695883) (lf 125353386082344) (lf 118760409858116) (lf 1695883)) (node (lf 103915460059301) (lf 94563771777068) (lf 103915460059301) (lf 103915460059301)) (node (lf 128106595131529) (lf 1103500666699710496) (lf 128106595131529) (lf 128106595131529)) (node (lf 2023603) (lf 8560172037099036901396) (lf 2023603) (lf 2023603))) (node (node (lf 14563844233) (lf 1026922978682372154) (lf 14563844233) (lf 14563844233)) (node (lf 12282388627) (lf 1117004865827602484) (lf 12282388627) (lf 12282388627)) (node (lf 47834326425623) (lf 6493929528659879837704) (lf 47834326425623) (lf 47834326425623)) (node (lf 3285391) (lf 828750302701420570) (lf 3285391) (lf 3285391))) (node (node (lf 14966595743) (lf 1117019160485757030) (lf 14966595743) (lf 14966595743)) (node (lf 35738356244535) (lf 8265060181606887161914) (lf 35738356244535) (lf 35738356244535)) (node (lf 15504023779) (lf 104462731952136) (lf 15504023779) (lf 15504023779)) (node (lf 3440941) (lf 6494019616045590200356) (lf 3440941) (lf 3440941)))) (node (node (node (lf 9740205138888510980100) (lf 3506553) (lf 7969876242132420296752) (lf 9740205138888510980100)) (node (lf 1035927981531652230) (lf 12214255656) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1026932878649893058) (lf 128658162139236) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 136355080093896) (lf 118756651761676) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 10805715085) (lf 981879285827190828) (lf 8560262138778398425162) (lf 10805715085)) (node (lf 8707709974640019669132) (lf 8043645201829859950636) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 120410282221763) (lf 1103478677137915946) (lf 120410282221763) (lf 120410282221763)) (node (lf 16712130743) (lf 8781370837496880168982) (lf 16712130743) (lf 16712130743))) (node (node (lf 85232590957989897477251082) (lf 109960223178824) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 11437512780695877238806) (lf 7379535399074901999670) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 136354476007624) (lf 6493974564656153624584) (lf 136354476007624) (lf 136354476007624)) (node (lf 3260685) (lf 7969786158045244817434) (lf 3260685) (lf 3260685))) (node (node (lf 10805829789) (lf 7527046286976412385308) (lf 10805829789) (lf 10805829789)) (node (lf 12953575583) (lf 112163071557696) (lf 12953575583) (lf 12953575583)) (node (lf 128108474425509) (lf 127552476479496) (lf 128108474425509) (lf 128108474425509)) (node (lf 3244351) (lf 7969849213937586257956) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 1138823) (lf 3195211) (lf 972878685722574886) (lf 1138823)) (node (lf 2886000675) (lf 8264961085922410414108) (lf 2886000675) (lf 2886000675)) (node (lf 106115691323553) (lf 119860189937736) (lf 106115691323553) (lf 106115691323553)) (node (lf 128108608643239) (lf 6272586616372495335436) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 81000834017446539126980612) (lf 837755301926486044) (lf 1071961177267748926) (lf 81000834017446539126980612)) (node (lf 90067113590792198824411146) (lf 1053952271081603112) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 127007083520195) (lf 1103478674856214536) (lf 127007083520195) (lf 127007083520195)) (node (lf 15906726061) (lf 6125039689778361270292) (lf 15906726061) (lf 15906726061))) (node (node (lf 1220629) (lf 123154362794036) (lf 1220629) (lf 1220629)) (node (lf 12819226791) (lf 8486484153190006341676) (lf 12819226791) (lf 12819226791)) (node (lf 129756131049612) (lf 16443621486) (lf 129756131049612) (lf 129756131049612)) (node (lf 2007229) (lf 7305703369191469744150) (lf 2007229) (lf 2007229))) (node (node (lf 18143888187405) (lf 15301927012) (lf 18143888187405) (lf 18143888187405)) (node (lf 1531963) (lf 119858981978166) (lf 1531963) (lf 1531963)) (node (lf 1567305452923486236) (lf 91268592222216) (lf 1567305452923486236) (lf 1567305452923486236)) (node (lf 3244315) (lf 96767761055776) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1409392645) (lf 3457381) (lf 96768432144426) (lf 1409392645)) (node (lf 55528894308389) (lf 126454307012636) (lf 55528894308389) (lf 55528894308389)) (node (lf 1597507) (lf 13690912844) (lf 1597507) (lf 1597507)) (node (lf 1908841) (lf 6272631652368769122316) (lf 1908841) (lf 1908841))) (node (node (lf 647185) (lf 100064618266664) (lf 108864402407486) (lf 647185)) (node (lf 8633913991695749628042) (lf 136347495612456) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 57729259970569) (lf 1103489670777962516) (lf 57729259970569) (lf 57729259970569)) (node (lf 24696963120) (lf 93468420816916) (lf 24696963120) (lf 24696963120))) (node (node (lf 819742003734659206) (lf 1008906381418037302) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 97318457409680) (lf 12885426228) (lf 97318457409680) (lf 97318457409680)) (node (lf 1728595) (lf 76974940848136) (lf 1728595) (lf 1728595)) (node (lf 140753462083774) (lf 8781541974282720559126) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 2214846491) (lf 1053962168901124186) (lf 2214846491) (lf 2214846491)) (node (lf 855787295844221082) (lf 8486529194683838267446) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1585320401457315872) (lf 7453277314084833198088) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3326247) (lf 122056528871456) (lf 3326247) (lf 3326247)))) (node (node (node (lf 7231862348606289805445) (lf 3457393) (lf 891813893100847152) (lf 7231862348606289805445)) (node (lf 56628540153895) (lf 1035922479140667432) (lf 56628540153895) (lf 56628540153895)) (node (lf 55530505183301) (lf 15704342614) (lf 55530505183301) (lf 55530505183301)) (node (lf 8121032777) (lf 96766418878476) (lf 8121032777) (lf 8121032777))) (node (node (lf 1433759) (lf 128652189450280) (lf 111063962566726) (lf 1433759)) (node (lf 130303739125901) (lf 1116987273641361452) (lf 130303739125901) (lf 130303739125901)) (node (lf 1044945627757707400) (lf 1103478676735262756) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1108019663920054450) (lf 118757188632596) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 14564139169) (lf 1053944576446644282) (lf 14564139169) (lf 14564139169)) (node (lf 1387137825643986964) (lf 15301640244) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 103367511432038939215151126) (lf 5903651732698609958920) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3449251) (lf 7969714100451206758426) (lf 3449251) (lf 3449251))) (node (node (lf 12819095703) (lf 774704900767809564) (lf 12819095703) (lf 12819095703)) (node (lf 34638576148511) (lf 123157785346106) (lf 34638576148511) (lf 34638576148511)) (node (lf 15772475619) (lf 7969876220142187741192) (lf 15772475619) (lf 15772475619)) (node (lf 3375413) (lf 7969759141945038684196) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13490069641) (lf 3416479) (lf 7969885249331675054128) (lf 13490069641)) (node (lf 57727112241189) (lf 981886979388424232) (lf 57727112241189) (lf 57727112241189)) (node (lf 1026932878448541828) (lf 136355146301546) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1630363545429098570) (lf 8560262104693537964044) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 11879587985) (lf 1035922481355735084) (lf 127558247841886) (lf 11879587985)) (node (lf 3288719399) (lf 109962706092076) (lf 3288719399) (lf 3288719399)) (node (lf 129206509461699) (lf 134703329247300) (lf 129206509461699) (lf 129206509461699)) (node (lf 2039929) (lf 7231862349700968775702) (lf 2039929) (lf 2039929))) (node (node (lf 102814874558611) (lf 1035937874518523976) (lf 102814874558611) (lf 102814874558611)) (node (lf 135802102669479) (lf 8486340043499488362550) (lf 135802102669479) (lf 135802102669479)) (node (lf 6107521051) (lf 6125057697579801018376) (lf 6107521051) (lf 6107521051)) (node (lf 3244303) (lf 111061009776666) (lf 3244303) (lf 3244303))) (node (node (lf 15100813471) (lf 8486276978811053899804) (lf 15100813471) (lf 15100813471)) (node (lf 12819325103) (lf 12885606464) (lf 12819325103) (lf 12819325103)) (node (lf 128108474179749) (lf 5534689831825006821388) (lf 128108474179749) (lf 128108474179749)) (node (lf 3375425) (lf 8560181053094384680996) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 155659) (lf 3547567) (lf 8781695104366632828964) (lf 155659)) (node (lf 106113677893777) (lf 10469408796) (lf 106113677893777) (lf 106113677893777)) (node (lf 1581121) (lf 128655746220096) (lf 1581121) (lf 1581121)) (node (lf 9003074083391570215076) (lf 7010429357724455305228) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 352267) (lf 100064618266635) (lf 118759067680816) (lf 352267)) (node (lf 57727649128485) (lf 12885426216) (lf 57727649128485) (lf 57727649128485)) (node (lf 47834058006599) (lf 1117015860944044118) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407411962059) (lf 7231799298206673846292) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 5570207763) (lf 102263909990452) (lf 5570207763) (lf 5570207763)) (node (lf 7449468971) (lf 8043699245025388494892) (lf 7449468971) (lf 7449468971)) (node (lf 8634058123378647646346) (lf 16443277380) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 141303956300009) (lf 828753600967917590) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 6862900449933387776138) (lf 981896878013235276) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 7010591510958326464662) (lf 109963377180726) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 120410684874907) (lf 90169080578056) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195157) (lf 6493992592248802672672) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1335435) (lf 3178841) (lf 111061815083046) (lf 1335435)) (node (lf 15235063971) (lf 7379562406379015110684) (lf 15235063971) (lf 15235063971)) (node (lf 106115557105825) (lf 136352864600136) (lf 106115557105825) (lf 106115557105825)) (node (lf 131407143526567) (lf 84671790792716) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 95118293049477) (lf 10470121500) (lf 1044943977549987910) (lf 95118293049477)) (node (lf 102815948431523) (lf 1053954470104891432) (lf 102815948431523) (lf 102815948431523)) (node (lf 1035941177416278150) (lf 1103500665089097736) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1957999) (lf 7453205263087864905748) (lf 1957999) (lf 1957999))) (node (node (lf 10537312389) (lf 136348502523956) (lf 10537312389) (lf 10537312389)) (node (lf 35737416605737) (lf 900819985864507444) (lf 35737416605737) (lf 35737416605737)) (node (lf 6375989323) (lf 5460866824533992112136) (lf 6375989323) (lf 6375989323)) (node (lf 17249001663) (lf 882806692101259286) (lf 17249001663) (lf 17249001663))) (node (node (lf 88521223397517) (lf 119855827861590) (lf 88521223397517) (lf 88521223397517)) (node (lf 1414162721943142426) (lf 136351656640566) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123710025195727) (lf 6494019600652427411464) (lf 123710025195727) (lf 123710025195727)) (node (lf 3211553) (lf 104464342564896) (lf 3211553) (lf 3211553)))) (node (node (node (lf 4630814725) (lf 3457383) (lf 107763548586026) (lf 4630814725)) (node (lf 125905692565667) (lf 9150611967044938924060) (lf 125905692565667) (lf 125905692565667)) (node (lf 13356277955) (lf 128656551526476) (lf 13356277955) (lf 13356277955)) (node (lf 7047274569) (lf 8560027917512914272268) (lf 7047274569) (lf 7047274569))) (node (node (lf 1187979) (lf 112159514787880) (lf 118760007204926) (lf 1187979)) (node (lf 26941055082509) (lf 1117012562409111592) (lf 26941055082509) (lf 26941055082509)) (node (lf 128106595147973) (lf 1103500666028621846) (lf 128106595147973) (lf 128106595147973)) (node (lf 1666396739890462770) (lf 96766955749396) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 12416376969) (lf 900822189115768890) (lf 12416376969) (lf 12416376969)) (node (lf 3691421747) (lf 1116998268757737524) (lf 3691421747) (lf 3691421747)) (node (lf 14698569923) (lf 6124985639985762959368) (lf 14698569923) (lf 14698569923)) (node (lf 17249018081) (lf 130851950936086) (lf 17249018081) (lf 17249018081))) (node (node (lf 6375596059) (lf 1053965467167572064) (lf 6375596059) (lf 6375596059)) (node (lf 12685107373) (lf 109963645616186) (lf 12685107373) (lf 12685107373)) (node (lf 1153045214564909216) (lf 12349145096) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3162411) (lf 6494001601647080685604) (lf 3162411) (lf 3162411)))) (node (node (node (lf 581639) (lf 3424627) (lf 1071957878195994672) (lf 581639)) (node (lf 88859811120685952352403462) (lf 426024) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 112713432342723) (lf 128657491050586) (lf 112713432342723) (lf 112713432342723)) (node (lf 128108608659657) (lf 1044936278015803404) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1140957193) (lf 837764097751072812) (lf 130855172161606) (lf 1140957193)) (node (lf 130304007577741) (lf 7379535393577343860780) (lf 130304007577741) (lf 130304007577741)) (node (lf 58829979623499) (lf 1103509463061299236) (lf 58829979623499) (lf 58829979623499)) (node (lf 8121147479) (lf 5903651740395191353366) (lf 8121147479) (lf 8121147479))) (node (node (lf 972878684649324680) (lf 12886040640) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1499191) (lf 126450683002932) (lf 1499191) (lf 1499191)) (node (lf 66526426882121) (lf 828747002958528520) (lf 66526426882121) (lf 66526426882121)) (node (lf 3211529) (lf 91269800181786) (lf 3211529) (lf 3211529))) (node (node (lf 53330676293661) (lf 10469310492) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115691405487) (lf 981886979388653626) (lf 106115691405487) (lf 106115691405487)) (node (lf 8634112179769926238370) (lf 8191246156226359771144) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3359031) (lf 7969786163542802956324) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 548883) (lf 3162439) (lf 96768163708966) (lf 548883)) (node (lf 15100813457) (lf 1026906483658752028) (lf 15100813457) (lf 15100813457)) (node (lf 175926222913568) (lf 8265123235300205346880) (lf 175926222913568) (lf 175926222913568)) (node (lf 61029942616103) (lf 7969660049559096819724) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1400971) (lf 9060401163) (lf 8560262124484747264048) (lf 1400971)) (node (lf 10920940892388331929636) (lf 1026926274868150312) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 56630687948871) (lf 9150612001129799385178) (lf 56630687948871) (lf 56630687948871)) (node (lf 1071986469458690250) (lf 6272586620770541846548) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 12013707411) (lf 112159514787892) (lf 12013707411) (lf 12013707411)) (node (lf 11879702699) (lf 125355869110316) (lf 11879702699) (lf 11879702699)) (node (lf 42336231399437) (lf 1103500669249847366) (lf 42336231399437) (lf 42336231399437)) (node (lf 9445854497302812360888) (lf 8560036930209727168534) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1286173) (lf 1117004867103031372) (lf 1286173) (lf 1286173)) (node (lf 9076653869361651826838) (lf 9150485880549023481910) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 120410617757850) (lf 6272640657369000624136) (lf 120410617757850) (lf 120410617757850)) (node (lf 3211543) (lf 91270202834976) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597603) (lf 3318163) (lf 8191327237512327004198) (lf 1597603)) (node (lf 12013887651) (lf 112160655638556) (lf 12013887651) (lf 12013887651)) (node (lf 141300197630113) (lf 8634058121173113978952) (lf 141300197630113) (lf 141300197630113)) (node (lf 135805189808295) (lf 6272613637970259607564) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 6346382602072256233604) (lf 1035913685531148316) (lf 15570763880) (lf 6346382602072256233604)) (node (lf 129204361715875) (lf 15033172008) (lf 129204361715875) (lf 129204361715875)) (node (lf 57729259987013) (lf 134702523580428) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943791) (lf 6493992585651732906004) (lf 16040943791) (lf 16040943791))) (node (node (lf 10256632915856606773254) (lf 900819990092513334) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 3288670225) (lf 900822184887795764) (lf 3288670225) (lf 3288670225)) (node (lf 7449862223) (lf 6051162634893771505672) (lf 7449862223) (lf 7449862223)) (node (lf 16577847519) (lf 1044936278686892054) (lf 16577847519) (lf 16577847519))) (node (node (lf 103914654638221) (lf 125353386082390) (lf 103914654638221) (lf 103914654638221)) (node (lf 103916399648939) (lf 1116992771199778870) (lf 103916399648939) (lf 103916399648939)) (node (lf 14967070927) (lf 7453250292487068925960) (lf 14967070927) (lf 14967070927)) (node (lf 3195173) (lf 8560172043696106668064) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221568645) (lf 3441003) (lf 111062083518506) (lf 13221568645)) (node (lf 1026915284114751620) (lf 900814488306286632) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13624729795) (lf 9150566957436944203852) (lf 13624729795) (lf 13624729795)) (node (lf 57731273269289) (lf 6494019602851450667020) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1695889) (lf 119855827861544) (lf 108864805060676) (lf 1695889)) (node (lf 97318390292645) (lf 837764092583641132) (lf 97318390292645) (lf 97318390292645)) (node (lf 128106595147913) (lf 1103472079396962336) (lf 128106595147913) (lf 128106595147913)) (node (lf 2007219) (lf 7969849205141493235732) (lf 2007219) (lf 2007219))) (node (node (lf 12416458901) (lf 102263910219834) (lf 12416458901) (lf 12416458901)) (node (lf 3959873587) (lf 13690830900) (lf 3959873587) (lf 3959873587)) (node (lf 52232775720983) (lf 6051207670890045292552) (lf 52232775720983) (lf 52232775720983)) (node (lf 3195139) (lf 6051252716781923729434) (lf 3195139) (lf 3195139))) (node (node (lf 86441664369572614550798358) (lf 1053967666459263076) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12684992669) (lf 8633977048683239768122) (lf 12684992669) (lf 12684992669)) (node (lf 6913040483) (lf 1071957875511640072) (lf 6913040483) (lf 6913040483)) (node (lf 3309867) (lf 7969741127546529169444) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1630343) (lf 3424633) (lf 7969849220534656024624) (lf 1630343)) (node (lf 819750800901554310) (lf 125351036878888) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 112713432342661) (lf 128657893703776) (lf 112713432342661) (lf 112713432342661)) (node (lf 136355080093924) (lf 108861046964236) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 3288473609) (lf 918828891043889196) (lf 8781650087062056714310) (lf 3288473609)) (node (lf 8707709976289488486564) (lf 7379562415175108132908) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 113813212455107) (lf 1103500667102363686) (lf 113813212455107) (lf 113813212455107)) (node (lf 7986667575) (lf 7010483406417541988374) (lf 7986667575) (lf 7986667575))) (node (node (lf 50031738724379) (lf 1116998269764829248) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638307581975) (lf 1035951066443415604) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101272265) (lf 84671522357256) (lf 15101272265) (lf 15101272265)) (node (lf 3178765) (lf 7969759136447480545306) (lf 3178765) (lf 3178765))) (node (node (lf 10625756967207516225564) (lf 774704901304713244) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 106115691372703) (lf 8043681241621995257920) (lf 106115691372703) (lf 106115691372703)) (node (lf 1603338648727339044) (lf 8191264170624869285896) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3440955) (lf 1044936279626416164) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1204357) (lf 3342663) (lf 855785095410728998) (lf 1204357)) (node (lf 1335331) (lf 7527091322972686172188) (lf 1335331) (lf 1335331)) (node (lf 106115691389105) (lf 8633995070778330677320) (lf 106115691389105) (lf 106115691389105)) (node (lf 61029808136231) (lf 82472767504396) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 42334217805837) (lf 85770967089180) (lf 12752191550) (lf 42334217805837)) (node (lf 58827831877675) (lf 13422362664) (lf 58827831877675) (lf 58827831877675)) (node (lf 98531217821735768226848774) (lf 9150621013826612281444) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1071985919098699946) (lf 84672327663636) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 12013756563) (lf 9328836660) (lf 12013756563) (lf 12013756563)) (node (lf 11745452199) (lf 981879282807259180) (lf 11745452199) (lf 11745452199)) (node (lf 130305886822541) (lf 16443441240) (lf 130305886822541) (lf 130305886822541)) (node (lf 2105581) (lf 7969759134248457289750) (lf 2105581) (lf 2105581))) (node (node (lf 15944730714125) (lf 14630871130) (lf 15944730714125) (lf 15944730714125)) (node (lf 16711622839) (lf 8486421108292781178934) (lf 16711622839) (lf 16711622839)) (node (lf 794701) (lf 7231871349203642138632) (lf 794701) (lf 794701)) (node (lf 3326231) (lf 8781415878990712094752) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1409359877) (lf 3375461) (lf 7010555475006696325162) (lf 1409359877)) (node (lf 55528894275619) (lf 119857237147676) (lf 55528894275619) (lf 55528894275619)) (node (lf 9445602264933595480224) (lf 9150611991234194735176) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 9076843046387410583718) (lf 7453205258689818394636) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 7527046286980775231620) (lf 94567328481320) (lf 1071984267011932264) (lf 7527046286980775231620)) (node (lf 8633859947400709554314) (lf 16643981352) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729259986953) (lf 1103472078591655956) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449944113) (lf 7231871355800711905300) (lf 7449944113) (lf 7449944113))) (node (node (lf 84023517546408279781031942) (lf 100064618528822) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106114751766673) (lf 1026922976333217844) (lf 106114751766673) (lf 106114751766673)) (node (lf 14966972615) (lf 7010393326728413020168) (lf 14966972615) (lf 14966972615)) (node (lf 140753999085790) (lf 107762206408726) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 846763051944411276) (lf 1026940571136852058) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 105015911211163) (lf 8634058111277509328950) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510338081) (lf 828759097586614280) (lf 6510338081) (lf 6510338081)) (node (lf 3211559) (lf 8781541979780278698016) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074183301) (lf 3375473) (lf 8560262121186212380714) (lf 11074183301)) (node (lf 1368103) (lf 981879282806915112) (lf 1368103) (lf 1368103)) (node (lf 15235375299) (lf 15033172054) (lf 15235375299) (lf 15235375299)) (node (lf 66527500738633) (lf 828759097855049740) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1302663) (lf 125353654517800) (lf 127556503011396) (lf 1302663)) (node (lf 95119232770189) (lf 981879282806980652) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107668906121) (lf 1103509462792863776) (lf 128107668906121) (lf 128107668906121)) (node (lf 1859795) (lf 108861583835156) (lf 1859795) (lf 1859795))) (node (node (lf 14564139157) (lf 1026922978950807610) (lf 14564139157) (lf 14564139157)) (node (lf 12550824099) (lf 704564) (lf 12550824099) (lf 12550824099)) (node (lf 52232641372183) (lf 7010438362724686807048) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293443) (lf 7010483408616565243930) (lf 3293443) (lf 3293443))) (node (node (lf 10671579287) (lf 1117019160754192486) (lf 10671579287) (lf 10671579287)) (node (lf 35738356244511) (lf 9150503897146556252218) (lf 35738356244511) (lf 35738356244511)) (node (lf 15772459235) (lf 7969849198544423469064) (lf 15772459235) (lf 15772459235)) (node (lf 3457325) (lf 828755800930730020) (lf 3457325) (lf 3457325)))) (node (node (node (lf 79791760605864921497911300) (lf 3539321) (lf 8560172052492199690288) (lf 79791760605864921497911300)) (node (lf 8486322024707295297670) (lf 1035927976698888232) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 918844288368394372) (lf 136354743648356) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 136355080077512) (lf 122055186694156) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 11879456909) (lf 1008900883591462956) (lf 122060286967896) (lf 11879456909)) (node (lf 8707709976289488437388) (lf 8412580083304722071596) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 129206375243971) (lf 16443113520) (lf 129206375243971) (lf 129206375243971)) (node (lf 2023655) (lf 6125057705276382412822) (lf 2023655) (lf 2023655))) (node (node (lf 85232590957989897410068490) (lf 1008916276754251848) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 101717107957927) (lf 102266795671606) (lf 101717107957927) (lf 101717107957927)) (node (lf 1794139) (lf 7305631303900850290696) (lf 1794139) (lf 1794139)) (node (lf 3293453) (lf 12349292570) (lf 3293453) (lf 3293453))) (node (node (lf 106113677910173) (lf 94568469331996) (lf 106113677910173) (lf 106113677910173)) (node (lf 105015911309487) (lf 8043699256020504772672) (lf 105015911309487) (lf 105015911309487)) (node (lf 125909316706469) (lf 130851011411976) (lf 125909316706469) (lf 125909316706469)) (node (lf 3277119) (lf 107763145932836) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 1204359) (lf 3244363) (lf 1044936279760633894) (lf 1204359)) (node (lf 3422871587) (lf 8412535038512355262492) (lf 3422871587) (lf 3422871587)) (node (lf 141300197744817) (lf 123158724870216) (lf 141300197744817) (lf 141300197744817)) (node (lf 135805726957799) (lf 6493947545257412608012) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 81000834017453136398098442) (lf 864776899690758172) (lf 13154844740) (lf 81000834017453136398098442)) (node (lf 90068884478223274941366282) (lf 1117002666804314152) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 127007486189767) (lf 134702523547656) (lf 127007486189767) (lf 127007486189767)) (node (lf 15906676941) (lf 6272613642368306118676) (lf 15906676941) (lf 15906676941))) (node (node (lf 29139004465171) (lf 125353386082356) (lf 29139004465171) (lf 29139004465171)) (node (lf 16040452263) (lf 8634058105779951190060) (lf 16040452263) (lf 16040452263)) (node (lf 1062962225558880396) (lf 1103503968992739416) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1941693) (lf 96767089967126) (lf 1941693) (lf 1941693))) (node (node (lf 2214830101) (lf 15436144742) (lf 2214830101) (lf 2214830101)) (node (lf 34638576050203) (lf 123157516910646) (lf 34638576050203) (lf 34638576050203)) (node (lf 1826911) (lf 7969741112153366380552) (lf 1826911) (lf 1826911)) (node (lf 3277083) (lf 8781442900588476366880) (lf 3277083) (lf 3277083)))) (node (node (node (lf 2483134469) (lf 3539301) (lf 7969786166841337839658) (lf 2483134469)) (node (lf 29140078338053) (lf 128653330300956) (lf 29140078338053) (lf 29140078338053)) (node (lf 4765294659) (lf 119860458373196) (lf 4765294659) (lf 4765294659)) (node (lf 7047274597) (lf 6493992581253686394892) (lf 7047274597) (lf 7047274597))) (node (node (lf 385055) (lf 100064886702120) (lf 7969885257028256448574) (lf 385055)) (node (lf 1417261) (lf 1008926169741606952) (lf 1417261) (lf 1417261)) (node (lf 57730333745161) (lf 16442884116) (lf 57730333745161) (lf 57730333745161)) (node (lf 24696913968) (lf 8781415872393642328084) (lf 24696913968) (lf 24696913968))) (node (node (lf 12416376981) (lf 1026920779659116598) (lf 12416376981) (lf 12416376981)) (node (lf 864788446912544912) (lf 105558888153140) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6107619411) (lf 8559919828922833928200) (lf 6107619411) (lf 6107619411)) (node (lf 135255903944894) (lf 111060741341206) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 2214846487) (lf 1117012563415990362) (lf 2214846487) (lf 2214846487)) (node (lf 855787295844155546) (lf 7379562422871689527354) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 141302345490649) (lf 96766150443016) (lf 141302345490649) (lf 141302345490649)) (node (lf 3408169) (lf 127554087092256) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1105927) (lf 3482023) (lf 909828291610361904) (lf 1105927)) (node (lf 30239724199971) (lf 1116987273641295912) (lf 30239724199971) (lf 30239724199971)) (node (lf 11953832472922519257092) (lf 16643981398) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 8121032745) (lf 7969786150348663422988) (lf 8121032745) (lf 8121032745))) (node (node (lf 1695903) (lf 136348502523944) (lf 8560199086184591867974) (lf 1695903)) (node (lf 103915728511141) (lf 7379517379178834346028) (lf 103915728511141) (lf 103915728511141)) (node (lf 8560262138234951729288) (lf 134702523777060) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 2040053) (lf 122055723565076) (lf 2040053) (lf 2040053))) (node (node (lf 14564139145) (lf 1053944576715079738) (lf 14564139145) (lf 14564139145)) (node (lf 169328347856932) (lf 15435874356) (lf 169328347856932) (lf 169328347856932)) (node (lf 103367511405016791359471638) (lf 6051225685288554807304) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3482023) (lf 6272631660065350516762) (lf 3482023) (lf 3482023))) (node (node (lf 14966579351) (lf 85765396955164) (lf 14966579351) (lf 14966579351)) (node (lf 96111964126363120197550110) (lf 125356808634426) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15504007363) (lf 8560172030501967134728) (lf 15504007363) (lf 15504007363)) (node (lf 3391797) (lf 828759099465662500) (lf 3391797) (lf 3391797)))) (node (node (node (lf 900799099506311300) (lf 3383707) (lf 8560181059691454447664) (lf 900799099506311300)) (node (lf 26940786663433) (lf 1008908577555300392) (lf 26940786663433) (lf 26940786663433)) (node (lf 1026932878649892996) (lf 1008926169741606998) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1630363545429098538) (lf 5682272796012252938260) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 792721505079361672) (lf 1035922481624170540) (lf 130856782774366) (lf 792721505079361672)) (node (lf 4228259887) (lf 8043681230626878980140) (lf 4228259887) (lf 4228259887)) (node (lf 129207314768067) (lf 2007224) (lf 129207314768067) (lf 129207314768067)) (node (lf 1693419988264484952) (lf 7305649325995941199894) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 120407060603027) (lf 1035937874786959432) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015642841255) (lf 7379562420672666271798) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232909840411) (lf 6272631650169745866760) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260687) (lf 118757591285786) (lf 3260687) (lf 3260687))) (node (node (lf 123708011454623) (lf 819740897712701468) (lf 123708011454623) (lf 123708011454623)) (node (lf 12819325087) (lf 119859653066816) (lf 12819325087) (lf 12819325087)) (node (lf 130307497435301) (lf 6051198665889813790732) (lf 130307497435301) (lf 130307497435301)) (node (lf 3408193) (lf 111061680865316) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 286731) (lf 3178821) (lf 828759099599880230) (lf 286731)) (node (lf 123705863938193) (lf 85767678754844) (lf 123705863938193) (lf 123705863938193)) (node (lf 35738356162593) (lf 136352327729216) (lf 35738356162593) (lf 35738356162593)) (node (lf 9003074085041038983332) (lf 7305577262904345001996) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 614411) (lf 102263641554955) (lf 122057602613296) (lf 614411)) (node (lf 57727112224777) (lf 105558888153128) (lf 57727112224777) (lf 57727112224777)) (node (lf 56630151028807) (lf 1035953265466703958) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407411962027) (lf 82473304375316) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1812127763) (lf 109960223064116) (lf 1812127763) (lf 1812127763)) (node (lf 4228243495) (lf 11543429164) (lf 4228243495) (lf 4228243495)) (node (lf 8634058124478159274122) (lf 1103500669115629636) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 141303956185273) (lf 7305658333195195957270) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 8043492070650799079562) (lf 981896878281670732) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9076653869361651925158) (lf 8043681236124437119030) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122060489244874) (lf 7969732104954111623176) (lf 122060489244874) (lf 122060489244874)) (node (lf 3227925) (lf 90170691190816) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597579) (lf 3178845) (lf 118758396592166) (lf 1597579)) (node (lf 11476983971) (lf 105563585773596) (lf 11476983971) (lf 11476983971)) (node (lf 106115288670369) (lf 1008916274136924232) (lf 106115288670369) (lf 106115288670369)) (node (lf 127008828350631) (lf 7969687071156861091852) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 112710479093893) (lf 981870489734168604) (lf 13557497930) (lf 112710479093893)) (node (lf 129204227498147) (lf 1117004865827602472) (lf 129204227498147) (lf 129204227498147)) (node (lf 1035941177349128326) (lf 1103509461182251016) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7449960551) (lf 87970862596116) (lf 7449960551) (lf 7449960551))) (node (node (lf 85771907383428) (lf 136348770959412) (lf 85771907383428) (lf 85771907383428)) (node (lf 3288703017) (lf 12214255668) (lf 3288703017) (lf 3288703017)) (node (lf 7449731147) (lf 5534653800828964536328) (lf 7449731147) (lf 7449731147)) (node (lf 17248936159) (lf 891813891356016662) (lf 17248936159) (lf 17248936159))) (node (node (lf 86322065875085) (lf 119856096297046) (lf 86322065875085) (lf 86322065875085)) (node (lf 105016045559987) (lf 981884780365398070) (lf 105016045559987) (lf 105016045559987)) (node (lf 15101321435) (lf 828755799051681800) (lf 15101321435) (lf 15101321435)) (node (lf 3244321) (lf 7969849211738563002400) (lf 3244321) (lf 3244321)))) (node (node (node (lf 9463472261) (lf 3342697) (lf 108863060230186) (lf 9463472261)) (node (lf 125905692565637) (lf 94561490010152) (lf 125905692565637) (lf 125905692565637)) (node (lf 13624713411) (lf 136353133035596) (lf 13624713411) (lf 13624713411)) (node (lf 7047274537) (lf 6272640659568023879692) (lf 7047274537) (lf 7047274537))) (node (node (lf 1187975) (lf 1105960) (lf 127556100358206) (lf 1187975)) (node (lf 1351106279510458404) (lf 1035953265466703912) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 110514274869385) (lf 1103503964563554326) (lf 110514274869385) (lf 110514274869385)) (node (lf 2023669) (lf 8781442893991406600212) (lf 2023669) (lf 2023669))) (node (node (lf 14563860617) (lf 918836587625283642) (lf 14563860617) (lf 14563860617)) (node (lf 3959857203) (lf 13422362676) (lf 3959857203) (lf 3959857203)) (node (lf 14698569875) (lf 6493920521460625080328) (lf 14698569875) (lf 14698569875)) (node (lf 17249018049) (lf 8191327228716233981974) (lf 17249018049) (lf 17249018049))) (node (node (lf 4228112407) (lf 1117015861950873696) (lf 4228112407) (lf 4228112407)) (node (lf 12685107357) (lf 8043681238323460374586) (lf 12685107357) (lf 12685107357)) (node (lf 140752589668512) (lf 972878683709308936) (lf 140752589668512) (lf 140752589668512)) (node (lf 3195179) (lf 828753601907441700) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1122439) (lf 3252619) (lf 7231979457584931782704) (lf 1122439)) (node (lf 100617059360931) (lf 5771788328) (lf 100617059360931) (lf 100617059360931)) (node (lf 125907571876035) (lf 136354072559706) (lf 125907571876035) (lf 125907571876035)) (node (lf 136904835915977) (lf 104463000387596) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 2214731789) (lf 837764098019508268) (lf 8560262136579375169606) (lf 2214731789)) (node (lf 103915460010125) (lf 102266124582956) (lf 103915460010125) (lf 103915460010125)) (node (lf 99739700883462732043010058) (lf 1103478676869480486) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8121147447) (lf 6272586621870053474326) (lf 8121147447) (lf 8121147447))) (node (node (lf 972878685320429704) (lf 105562176667712) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 34638307680295) (lf 1008926169741606964) (lf 34638307680295) (lf 34638307680295)) (node (lf 66526963769417) (lf 7010456377123196321800) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227913) (lf 6494019610548032061466) (lf 3227913) (lf 3227913))) (node (node (lf 53330676293649) (lf 85767678656540) (lf 53330676293649) (lf 53330676293649)) (node (lf 106115691405471) (lf 8265123232001670463546) (lf 106115691405471) (lf 106115691405471)) (node (lf 1876069) (lf 8560181037701221892104) (lf 1876069) (lf 1876069)) (node (lf 3522871) (lf 8560081973902582349860) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211591) (lf 7969786164642314584102) (lf 77978150488493595035746308)) (node (lf 15101075617) (lf 1035913683047710748) (lf 15101075617) (lf 15101075617)) (node (lf 106115691421881) (lf 9150566950839874437184) (lf 106115691421881) (lf 106115691421881)) (node (lf 57731273252903) (lf 5682272791614206427148) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1663115) (lf 136348770959367) (lf 8781623053369664536624) (lf 1663115)) (node (lf 10920940888539839889416) (lf 1035933474257109032) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 98530627489893313900199942) (lf 9150621008329054142554) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1071986469458690218) (lf 828747003763834900) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 14161191059) (lf 1105972) (lf 14161191059) (lf 14161191059)) (node (lf 11879702695) (lf 126455380754476) (lf 11879702695) (lf 11879702695)) (node (lf 130305886871749) (lf 1103503967784779846) (lf 130305886871749) (lf 130305886871749)) (node (lf 9445854497302812229816) (lf 6494019608349008805910) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 18143888236565) (lf 1106006) (lf 18143888236565) (lf 18143888236565)) (node (lf 9076653868811560468630) (lf 112162400469046) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 794715) (lf 6494001586253917896712) (lf 794715) (lf 794715)) (node (lf 3227927) (lf 7969741125347505913888) (lf 3227927) (lf 3227927)))) (node (node (node (lf 7158066364012550996100) (lf 3490145) (lf 8560262118987189125158) (lf 7158066364012550996100)) (node (lf 15235113123) (lf 918820091662532636) (lf 15235113123) (lf 15235113123)) (node (lf 7121298999747529801888) (lf 9150566955237920948296) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 9076870068535266394310) (lf 828750301761896460) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 7526974222789667537028) (lf 1053928084040663068) (lf 15973417070) (lf 7526974222789667537028)) (node (lf 129205167055019) (lf 15301640232) (lf 129205167055019) (lf 129205167055019)) (node (lf 40136939708425) (lf 16442818572) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911055) (lf 90169885884436) (lf 16040911055) (lf 16040911055))) (node (node (lf 10256777031044682629126) (lf 918834388602028086) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4362477585) (lf 12482723892) (lf 4362477585) (lf 4362477585)) (node (lf 13893198023) (lf 6124949611188743929864) (lf 13893198023) (lf 13893198023)) (node (lf 16577847487) (lf 104463671476246) (lf 16577847487) (lf 16577847487))) (node (node (lf 720662262378037388) (lf 126452897726550) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 103916399583387) (lf 8265123229802647207990) (lf 103916399583387) (lf 103916399583387)) (node (lf 14967070879) (lf 93467615510536) (lf 14967070879) (lf 14967070879)) (node (lf 3227941) (lf 8781532972581023940640) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10000375941) (lf 3457387) (lf 118758665027626) (lf 10000375941)) (node (lf 125355399856260) (lf 918828887084204072) (lf 125355399856260) (lf 125355399856260)) (node (lf 14161600707) (lf 9150593979034708475980) (lf 14161600707) (lf 14161600707)) (node (lf 8121032805) (lf 7010528436916257636364) (lf 8121032805) (lf 8121032805))) (node (node (lf 1302667) (lf 119856096297000) (lf 7969885260326791331908) (lf 1302667)) (node (lf 97318390292621) (lf 864785690750517292) (lf 97318390292621) (lf 97318390292621)) (node (lf 128107668906181) (lf 134702523744288) (lf 128107668906181) (lf 128107668906181)) (node (lf 2023651) (lf 8781505944386189901844) (lf 2023651) (lf 2023651))) (node (node (lf 14563942549) (lf 1008908580172857402) (lf 14563942549) (lf 14563942549)) (node (lf 12550856883) (lf 981896874993221684) (lf 12550856883) (lf 12550856883)) (node (lf 48934106488855) (lf 6124994647185017716744) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227907) (lf 6125039693076896153626) (lf 3227907) (lf 3227907))) (node (node (lf 10805829787) (lf 1117018060974129252) (lf 10805829787) (lf 10805829787)) (node (lf 864795044787617948) (lf 112162668904506) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 7181475939) (lf 7305766411889671651336) (lf 7181475939) (lf 7181475939)) (node (lf 3375405) (lf 8560036937906308562980) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1122313) (lf 3449251) (lf 7453367408067613327408) (lf 1122313)) (node (lf 1035923583015338118) (lf 126450682724392) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 125907571875973) (lf 136354475212896) (lf 125907571875973) (lf 125907571875973)) (node (lf 128108541542600) (lf 8781541968785162420236) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 3288604689) (lf 11543830572) (lf 127556905664586) (lf 3288604689)) (node (lf 8707655931444491223180) (lf 105564659515436) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 120410416455883) (lf 1103509463195516966) (lf 120410416455883) (lf 120410416455883)) (node (lf 2040055) (lf 87970996813846) (lf 2040055) (lf 2040055))) (node (node (lf 85231410240267290920763402) (lf 1116998270033264704) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11437512784544503578662) (lf 1117018059967332404) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16711950553) (lf 6051252706886319079432) (lf 16711950553) (lf 16711950553)) (node (lf 3195149) (lf 7231916395095520575514) (lf 3195149) (lf 3195149))) (node (node (lf 10625756967207516225552) (lf 6715389547731715719196) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 12953575607) (lf 8265042170506912530496) (lf 12953575607) (lf 12953575607)) (node (lf 1603338648727093284) (lf 118756383326216) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3473723) (lf 7305766427282834440228) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1335429) (lf 3457353) (lf 891813892429758502) (lf 1335429)) (node (lf 2617548835) (lf 100066027552796) (lf 2617548835) (lf 2617548835)) (node (lf 106115691389089) (lf 9150503904843137646664) (lf 106115691389089) (lf 106115691389089)) (node (lf 108203214782563847118798918) (lf 6051225687487578062860) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 80999653353768227677749252) (lf 85771235524636) (lf 972881985465417790) (lf 80999653353768227677749252)) (node (lf 58827831894059) (lf 1026930672914726952) (lf 58827831894059) (lf 58827831894059)) (node (lf 98531217821735768159698950) (lf 1103472077786349576) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906726117) (lf 7969687075554907602964) (lf 15906726117) (lf 15906726117))) (node (node (lf 14161240211) (lf 119855827861556) (lf 14161240211) (lf 14161240211)) (node (lf 12819226795) (lf 8265123224305089069100) (lf 12819226795) (lf 12819226795)) (node (lf 129756131049668) (lf 16443490398) (lf 129756131049668) (lf 129756131049668)) (node (lf 2105533) (lf 8781415873493153955862) (lf 2105533) (lf 2105533))) (node (node (lf 1946378261) (lf 15033491552) (lf 1946378261) (lf 1946378261)) (node (lf 16711688377) (lf 9150503894947532996662) (lf 16711688377) (lf 16711688377)) (node (lf 794653) (lf 7305658325498614562824) (lf 794653) (lf 794653)) (node (lf 3162395) (lf 7010555469509138186272) (lf 3162395) (lf 3162395)))) (node (node (node (lf 2483101701) (lf 3391845) (lf 7231916403891613597738) (lf 2483101701)) (node (lf 29140078370853) (lf 123155772080156) (lf 29140078370853) (lf 29140078370853)) (node (lf 9445602264933327044768) (lf 9150620998433449492552) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 9076870068535266164902) (lf 87970325725196) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 253969) (lf 9060122664) (lf 107764890763326) (lf 253969)) (node (lf 8633913991695816810634) (lf 119852807929896) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 57730333745221) (lf 1103478675661520916) (lf 57730333745221) (lf 57730333745221)) (node (lf 24696963176) (lf 91269397528596) (lf 24696963176) (lf 24696963176))) (node (node (lf 12282159251) (lf 981884783385329718) (lf 12282159251) (lf 12282159251)) (node (lf 864788446912544912) (lf 1116994970222805044) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16040714439) (lf 7305541231908302716936) (lf 16040714439) (lf 16040714439)) (node (lf 140753999085758) (lf 8560172038198548529174) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 846764701413179532) (lf 1035947770123173978) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 102816351084699) (lf 9150566945342316298294) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332690018337) (lf 7010555456314998652936) (lf 53332690018337) (lf 53332690018337)) (node (lf 3227943) (lf 111061412429856) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221666949) (lf 3408241) (lf 8781623050071129653290) (lf 13221666949)) (node (lf 30239321546787) (lf 1008900880973791272) (lf 30239321546787) (lf 30239321546787)) (node (lf 8338874188302428700867) (lf 15301640278) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66527500738601) (lf 7010555458514021908492) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1433735) (lf 126452897726504) (lf 130855037943876) (lf 1433735)) (node (lf 130303739125925) (lf 1026915279751774252) (lf 130303739125925) (lf 130303739125925)) (node (lf 1044953874296258756) (lf 1103473179177041956) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1859763) (lf 8781541973183208931348) (lf 1859763) (lf 1859763))) (node (node (lf 12416458889) (lf 1035930177937129530) (lf 12416458889) (lf 12416458889)) (node (lf 12550824083) (lf 14630469684) (lf 12550824083) (lf 12550824083)) (node (lf 65426780905495) (lf 7305586267904576503816) (lf 65426780905495) (lf 65426780905495)) (node (lf 3318163) (lf 7305631313796454940698) (lf 3318163) (lf 3318163))) (node (node (lf 12819095707) (lf 1117021359509012586) (lf 12819095707) (lf 12819095707)) (node (lf 35738356211759) (lf 12482953274) (lf 35738356211759) (lf 35738356211759)) (node (lf 15369789635) (lf 7305793433487435923464) (lf 15369789635) (lf 15369789635)) (node (lf 3522861) (lf 7010528450110397169700) (lf 3522861) (lf 3522861)))) (node (node (node (lf 9740205152083120300038) (lf 3187075) (lf 8781532981377116962864) (lf 9740205152083120300038)) (node (lf 26940786663461) (lf 900822184887795752) (lf 26940786663461) (lf 26940786663461)) (node (lf 8412634141899923931268) (lf 128658296356966) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925227) (lf 127552744914956) (lf 1925227) (lf 1925227))) (node (node (lf 10805715081) (lf 1026915282100977708) (lf 127557845188696) (lf 10805715081)) (node (lf 1433647) (lf 9150449846254446313516) (lf 1433647) (lf 1433647)) (node (lf 129207314784459) (lf 1103500667773452336) (lf 129207314784459) (lf 129207314784459)) (node (lf 2023607) (lf 6272631657866327261206) (lf 2023607) (lf 2023607))) (node (node (lf 102815008792731) (lf 1026930675263766600) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015777091751) (lf 8043618185729653817398) (lf 105015777091751) (lf 105015777091751)) (node (lf 6107586635) (lf 7453205256490795139080) (lf 6107586635) (lf 6107586635)) (node (lf 3162383) (lf 7969849208440028119066) (lf 3162383) (lf 3162383))) (node (node (lf 123705863954589) (lf 8043555121041219354652) (lf 123705863954589) (lf 123705863954589)) (node (lf 105015911309471) (lf 8265060184905422045248) (lf 105015911309471) (lf 105015911309471)) (node (lf 130307766132933) (lf 8560262102494514708488) (lf 130307766132933) (lf 130307766132933)) (node (lf 3309887) (lf 8560172045895129923620) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 1335431) (lf 3342667) (lf 8560145025396877279270) (lf 1335431)) (node (lf 11208532131) (lf 8486322014807327686684) (lf 11208532131) (lf 11208532131)) (node (lf 141300197744801) (lf 125357748158536) (lf 141300197744801) (lf 141300197744801)) (node (lf 131407277777095) (lf 828747003226963980) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 95118293082253) (lf 900805696709787676) (lf 972885284000301124) (lf 95118293082253)) (node (lf 96218878664867) (lf 13690830888) (lf 96218878664867) (lf 96218878664867)) (node (lf 927851487757353094) (lf 1103489669972656136) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 15906676909) (lf 828750302298767380) (lf 15906676909) (lf 15906676909))) (node (node (lf 10182836931262867980292) (lf 125353654517812) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 16040583343) (lf 9150566939844758159404) (lf 16040583343) (lf 16040583343)) (node (lf 129756131000460) (lf 1103509466550960216) (lf 129756131000460) (lf 129756131000460)) (node (lf 140753864851644) (lf 8560081966206000955414) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 2214830093) (lf 15704612970) (lf 2214830093) (lf 2214830093)) (node (lf 1414164371814629418) (lf 125356540198966) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 53332690034775) (lf 8191102041038283653128) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293467) (lf 891813892027105312) (lf 3293467) (lf 3293467)))) (node (node (node (lf 4630618117) (lf 3359079) (lf 855785095679164458) (lf 4630618117)) (node (lf 55528894341157) (lf 136349911810076) (lf 55528894341157) (lf 55528894341157)) (node (lf 5033730115) (lf 123158993305676) (lf 5033730115) (lf 5033730115)) (node (lf 66527500755045) (lf 7010501415318493364236) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 647199) (lf 102263909990440) (lf 8560181067388035842110) (lf 647199)) (node (lf 26941055131685) (lf 1026940568519524392) (lf 26941055131685) (lf 26941055131685)) (node (lf 12101532526851584983048) (lf 1103509461987557396) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 974947) (lf 7010555462912068419604) (lf 974947) (lf 974947))) (node (node (lf 10805764233) (lf 1035927978913873974) (lf 10805764233) (lf 10805764233)) (node (lf 105564995960976) (lf 981890277923356724) (lf 105564995960976) (lf 105564995960976)) (node (lf 5839151171) (lf 5682263782215928414216) (lf 5839151171) (lf 5839151171)) (node (lf 2105593) (lf 118757322850326) (lf 2105593) (lf 2105593))) (node (node (lf 4228128799) (lf 1117012563684425818) (lf 4228128799) (lf 4228128799)) (node (lf 846779546229620890) (lf 105565599039546) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 123710025179297) (lf 7969786148149640167432) (lf 123710025179297) (lf 123710025179297)) (node (lf 3424553) (lf 130852622024736) (lf 3424553) (lf 3424553)))) (node (node (node (lf 73735) (lf 3539313) (lf 12349472816) (lf 73735)) (node (lf 56628540203047) (lf 105557411659816) (lf 56628540203047) (lf 56628540203047)) (node (lf 97926681079912863791333380) (lf 123159932829786) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047028777) (lf 8781442889593360089100) (lf 7047028777) (lf 7047028777))) (node (node (lf 1695919) (lf 136348770959400) (lf 118760544075846) (lf 1695919)) (node (lf 97318390243469) (lf 100067101294636) (lf 97318390243469) (lf 97318390243469)) (node (lf 1044953874296258696) (lf 1103490771363348516) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 2007269) (lf 127553281785876) (lf 2007269) (lf 2007269))) (node (node (lf 828750302433935496) (lf 1116994971498381370) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 169328347856916) (lf 15704342580) (lf 169328347856916) (lf 169328347856916)) (node (lf 1777753) (lf 6125012661583527231496) (lf 1777753) (lf 1777753)) (node (lf 3547567) (lf 6493992588950267789338) (lf 3547567) (lf 3547567))) (node (node (lf 14966841503) (lf 819740897712603164) (lf 14966841503) (lf 14966841503)) (node (lf 11732417495893667069982) (lf 126456320278586) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15504007331) (lf 7453376393276635529224) (lf 15504007331) (lf 15504007331)) (node (lf 3424565) (lf 7010555471708161441828) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1138699) (lf 85770966892555) (lf 8781541988576371720240) (lf 1138699)) (node (lf 57727649128487) (lf 1026922976333217832) (lf 57727649128487) (lf 57727649128487)) (node (lf 1630279) (lf 1026940568519524438) (lf 1630279) (lf 1630279)) (node (lf 1630361895557480490) (lf 5903633724897170210836) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1204243) (lf 1116987274916986924) (lf 130857453863016) (lf 1204243)) (node (lf 7449485359) (lf 8265042159511796252716) (lf 7449485359) (lf 7449485359)) (node (lf 8043708269824413548682) (lf 134704671424600) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 206716307161192) (lf 90170020102166) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 120409073885339) (lf 1117002667811340360) (lf 120409073885339) (lf 120409073885339)) (node (lf 100617327796375) (lf 105565330604086) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610245066955) (lf 6493992579054663139336) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293455) (lf 127553684439066) (lf 3293455) (lf 3293455))) (node (node (lf 10805813393) (lf 837755296490618908) (lf 10805813393) (lf 10805813393)) (node (lf 12819292335) (lf 123158187999296) (lf 12819292335) (lf 12819292335)) (node (lf 9003074085041039229124) (lf 6124985642184786214924) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3440961) (lf 118758262374436) (lf 3440961) (lf 3440961)))))))
set_option maxRecDepth 524288 in
private def p34323 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1402282c08f0a0909d6035827484e301ac138426f80d609ba139c06b04e50aee04682ba8567023415942b5811a0ad215bc08d056d447e046911e8573023415c470b8dba1c2a250c06d094104ee034813a815f022405740ad811202b2059c089016517fe36f85fe8c0f1b7c30346038dbe180a302c6df0c0901f6033807c8e1b1b7438647118dba1c42387c6dd0e1d444e0459112830f022c0c3418581160612251c06d0945129603684a4a28f11348a35133809644ca884c06b221149363a0871ea4971a7438f520fa41e01c2924c2bd049147f62f0802ea3a71f843eac85d0fa9446607691d29d4b10ac38f869d0499382635082ec905b20b40c8818f1c1120b671a81951d491fde3a483c92231129e03684a68f3b47f43ce47b7905a1fda21bc7b710ce1fca217c4370e2e10ba40fc7f9103d1e5e43b8796a48f0404096524585e6490e07a833ea48308ec88e523f861e0cea91ec21f049d44860469120a477019c025807c8efb14d431c40c38efa030a91cc56d0b91472e8e5809aa46f0c4c19f478990a61e2291ac80d0ec548ce42f880510061032918c56d0b8147fe8ff81ee89d7110c27551a18602468240dc879103548be046830d01c1140e04785028fb3030c3ec812e8a0f023c283522d80d60c3c070522b819a037c19d400b86da002a911d2230a0d48a6066833ea44f1d9c3e45225a396025a911c02101c11e063c080c2a443017c097521f8192036c19d44eb8cf213aa90ec3d303d11dde3bb80c2a347468c131486390f6218c36251bf888a11d28d6c05f04f200dc03847b981d609f417d800b80be46fc41687b904c2002c00191aca37f017c3b58793237d1fd642987f48f371e3c3cd51af801e030c8d7874c8f9b20b43e6521b84420bc240ac7f91029486620a833ea42f1fdc416879ea397472c061521580a20b54909c22104911de63bc80c2a3630e7406191b102dd48468f9840ca41f47640f451b9843e46e2906c05f01ca025c039920b8ece1dc214dc39d0535216e035885aa3f7036c8fd5209810a0a6a903c28d240b1f0443847dd90f61f72901c32508191fae43d87eaa403017c07581bd03d204b48ffc78f0f4d47f642987caa3f7032419f51f9868e46528fbc0fb067d1dd63e6882d0ee9474604480f505be47428fac20f0b9147ce43687fea3e30c3c13651ef8fc21f0642e87c090b70c3c42d51ed865610228f5c391071121b6437886c8eff1dfc06151e9872210ca8f3c34706bd1fa620487618ec21fa28f2c2090869478e1a3835ca3c318fc88e51df868e0e843f4887d10d21bfa8e4c0f12391477610f82488f8b21dc3e251db90ce1eda8ecc7a70ecf219c3b351d380c609f48e951d790fa1fa28ead1930dfd474e01a80708fbb1f741ae476f90f21dba8d3c6c5234e20d28e8c0510159473e3da87c790f21f1a8e6c2090871471603191c4a3971ddc43b876ca393022402380ac8ef71dec06151c7818612443bd881190ce20428e2c21b04c5470e2218555092d47060838752a37f01c4000812ca37b1f6406147538ea6030a3c7c8670f1d1f663c788670ef51d4e3a9877c8eaf1d5c3ec51bb80a209223c5c8770f1546e618d91a980d60ddc136479190a61e723a9c7530f2204b23d9d1a90f6546de0e0812ca36b199412751b390ee1eca3ccc8790f31203643b880ca3631e648d7c8790ef106260458188a35b04b403891ab8f1646a643b87628f0b21e43c251a790fa2182129c08d04a545160479144a34b1d5c3dc484b90f6212a8d1c7b901861d5c3bf4253862e0ada125c24b002e094a8d0c21b04c1467e035831b10b7087c136475d8eba216a8cec59d0b8d466e03684450945466600c802d04911f9e07c833a8317022c0c5475f8ebe1f9a8c2d1850fd108ae114822b0db545d61e5917486b7046c119835aa32f028428f5181a3021fa28cac35f232721ac8c8c87b0fb91d6e436875b0ffe10228c7c6e9091215628c6c6f30dba1d1c1c9870e8ec31d843fd518b88160dc48c4c7fb0fcb21f43f2518783ca102a3efc7df08161d6c3ff518590fa1f6a432c8650d89460e3778736a30321f4434517f84121722411c87d104545f61dd83bd06aa0ad28bdc86f0fbd45e60508207036545de1178319056945d610280a1036545ce3649122a2e30c5c159516f862a0ad28b6c45d001e201c43b874aa2d71a6427b8516a2d31cfc3865167802a00ac23a516587760efc0468221062e0ad28b1c22105a60aca8b0c3e9077544b6226912ca2bf023c297844d0a0d45766f78df3096237828adc3c5077d456606480cd0b61455e0ee85b0a2ab01b436d8627094d454e3a1915187921c7a24fc06d093d453e409914d90a61e428a5c0d301b200ba8a4c223044a1b6a8a3c06d0a5e127a8a2c5310a0d450e036870b0de2129a8a0c53901c144fe0878548a27b074c2d8513b8de21c4289cc02b024d44de06380d5042544d636e86ef0e1d44ce03380f900f944c603384d300f944be07d8427067d44b6047852f09fd44ae3a4871ea2531a843659127879a1c7a892c6cb22470f2c38f512186320ada88fc2270565447637f85ed223721ac41bc87b106d4466350871ea22f1b6436881d503ae0e2288ac10f022e06c2889c117030d44463738700a21f1c04360835ca21b0ca435e510b869a0f4c1cf5109844e0c5413a510786520b1a882c25b0519) (ReplayFast.packedGroup 6 0x3a4606880c506753886748819b1c4138160c781911c0938e60ca8e38a6c30c54113826ea6bf0c3c9ac535d955e2a7c22d8a94845b08b411786daa6b71c5c38983550db608bc1df5359843e09ba9abc063042e1d2a9aac1070fb14d4e2db8df0a6a3075c1da8184a69f19dc15a534d81f64d2e0e880e0a69303ec9a3c1d301c14d1629b84a4a6870c3419d534184420aca99fc1d10622106c201510f88161ff43ff919110da443a99ed11b0dfd4cee99780e101160efa99cd2c70cf94cde35c93358eba21c2999c6950d3213fa905d20b012d4cc60218120a65f023418b80e0a65b1a64347532b863609b2994c11503154c9e3a687648fb301843ec479b838205bc3cd812ea44f489c904532584364822991c059264317ec127531f80b200ba98ec2190586482298dc7410e694c662ee93178df21b6a98ac33507921a8405182f0a627181434e869f01694c46295860b09214c3e06f80cd04de005c03e530d83aa044409d447d8a5e11f28dec1bd237a04ca985c1d7076a0c5c2015309876a45c21a0c2e501ea02c219cc34101960ce2983d17b0ffd4c161f1834f07714c0e05581b6a60317342f652ff8e8e1c7a8b1c31922c54bf61cb870e88fb1134250447388e6006423e52fb8eba1af297cc0530a224bde2238474a5eb02ac0bf81b4a5e71b5430085ff00b2112423a52f18552456a977c0a30a354bb62ea868ca5d7082421952e989ee161a973c17f0b114b962ec802ea5c711ac28f52e190d61c0296fc6df24954b762ec85d7005d4b6e3688586a5b30f1438f52d7a3e6102a0fbc20703ee038296ac3d108154b4e154868ea5a305540d852cf85520ee2966c34707494b2e11082b4a593021c04292c4a58f21b442652c58b9e19fa003c77b000e098a961c08901e60382960c01504914afe04481b2a57b1114261849ea4df07a49378096a577014c05752b9873a0f8295bc5030a0e111c28f52b580aa093a959c443096a124491a805e9caf0bfc1858e568a4b01842aa8525229e04d2958c03b00c2039c957883f0f161db2957c19b012d0f7617e840707b94ab636f824e9c6b176c3464d77807212bc248923500e534e669c8d7701ca38d269cc0eb01ce34e2955c047015d4aa604585a90b4e038400e8186a54f07540888184a54b1a8428e52a38b02444a950c56d0b854a7e188833aa53b025c93781eaa53703e4898c04d22614a660e3836d025949a634b9268a52f06140c481170b0d4a5602584d500f947f62f191fca52715d42d8529186220cf2228c451089e1b6a8d8c085060646c2947c44b08e94a3618880fb08360cda945c217235a1ece3d98260a513108438f52878d321a4a8c4d18908114a163558734a50717542ff528186260cda93fc2e50e3d49f60ef8402a4f70e740e1816ea4f30f9c070514183be45023d7c219053a1ebc12152778bb61a4a93ac43d091d49ce084813aa4e307ac04c926f8ede1e92936c535094d450618f9140a4d714d425252698baa1a4a3c3c7870ee1499e3c28120a4cb47640f552638a6a127a930c79702e121f6161887ca4bf17cc36d4775806603943ba525d868e0e7a337c6090cdd46168f19185073d496e34e851aa4b30d748c892578ffa102292ac61f094d0ba617482e70e3d494e222849ea4a3155409a524f83be16c2177c2ef0805491e09092218f121d42906c445094d477e29b84450941472e36287da85df0c7c39a42eb85de1c7417542258492089434951c38d321c7a8d1c5fb08f1450e0f585b30ae5219e04b88670ee144e62228478a26b1a6c178487d807a08643bac0970eea0a72225c44b08921b6a43dc05105d214540584879857a02b243bc707073121be39f913490cf1d9c03847af8f5e1f22432c4cd247521863848672871b1f1c3f84385870a1b4c1c647f38ece1fca42ec0192271214e04091ca909f018c8d148498dce477a14dc085053513ae04384ea8a4b14948e1484781024832422c6dd2285210e31d915c907f06f492347b9837a488203ac1bd0f71017e02f807480e3017c038407380be01ca03bc05f00ed05be041816e84c3018c130409b8102026a14ec085053905c6041817082eb020c0ba449380ca124a248c0650921025e040809689d3021c274448f80ca123a24bc065092d1256032849482e7020c0b9426580c60992131c06304c504d60308134825f0184097413180c204c2099c061026504b6030812c89cf021c27340998102026204ec081013920e64378864906321bc42147bf90de1efa40cc86f10711f4643d87d08e9f219c3a747af90ce1eba3c3c8670f0d1dde43b87768e9721dc3a5480590ee2062401c80510051f8e40287e28faf20143eb47c3900a1f0a0e6c831039920be418882e90772174427482790ba211240bc85d102d208642e883a8d8b21f4362480b90fa2122404c87d107d1fe63fc88468f5b1fe4405454390a6150a3d4c8530f511d3643c874c8f4321e4404475990f21eb2362c8610d89166e413859a8a8720842a141cd8f420732007c759001d1d563aa800e8ea31d44007474f8e9e003a3a6c74d001d1d2e3a5800ea41f03ac02f920ea343018c8d051b7820e01848db51f180d647c28bbc08d22ed45be046916ea2e302348b851698dba45a289dc6dd2275458e046916289ff023c27f40b5811202d2058c0890161180636f860084db01ac1364501811e)) (q (ReplayFast.packedGroup 6 0x4e9e33188d6a74b01ac03483ef07093d4638d8f508d171a24345862e87bb06fc1ee53a380ce01f400981fb01c1462e0e081c323154e8636a86d904614e7e15d82b5069e4e761e283baa73710f4255848ea733085c1848262894314dc25053978bb61a529cac5112727111c27f53918dee1cda9c7c58103154e361e3871ea71702140418daf076a35b29c4c4550db54e1e06380c5088e015c0175383860209929c0c05708f54dfe078807ca6ef01543025369a5ae1c0a982c2110b8d4bde1e69277836606dc085818aa4b707dc2e351e590161f6a8b1c16b074145461e19304923b01a4033820f02c122de45b88d3046e247245bc23f047222da7efc86b106e17aa7e1c3c30e3d3e0e37a87349ed71b8c37e4f678e9245427afc5cf0bd53d7637b83ef26ed3bde22d86550bd53b9e3278ee7104217b435f86c30dfe464c1b04ee78fc221c41b086c10dfd3a9638e871523c93a860e8932e9d3f175493491630d193a7627b851c9c03174c7004e8f8c0217fc02c92f69d1b1754151868e9c9f1a9c2e8867a9c7f0f3435080ab05e138f605091790e3a146a71dc46708de00ba05ac053016938b6047808d24ed38761e4894c9c37206442c4e1393aa191c46f4e118e8e1c32707d17b06b9380e411855a9c0319942ff4dfd87a21cda6fdc08f0116162a66cc02504d9332e0478089133e133c28c499f811e02240138013133e26d6047808924b5267e23c851893170d6436d49878ade1c3a48fc20f0871229648f9381114a26642c98ca9132924ee04780890d32146a499c6a50e75247e2cb9381114922862d8873a905b3a7c74781911c05103e01183971346103c41688a111e1233e1af88ab8fc621d438048a1926624ec068802504da109c20a8323130e22849bf92b5123d22864559369114122ae37388ab1126193c4674987927610a44aec3c912a31b7c4a6c69f0e3d22864dd8e21073a228249dc3c91257022404682f105d61a7c9b749058bda239e41087e0905b0e5c4d1892b0dce20b44358fd7117d20b620788e71276008c1cb89a31256241444d83c90dce0344044808d004a022c41b826d117e19747eb88710f821d744168233129a0bc41918415084e0a3471088a106da37ec0c781951c21253634d869f12ba3a844aa482d920a226c1e4808f0112023417582f306461054213869b137622844ae882d0cba19e435c493b872e268c495840f11ce24149b4490d868a0d7a482c91926fe2544119891f023624141a283610fc621d4486491f87922316044808b0369103e1cb89a3081e23144954919879602240458fc2921b44442b1894c918b22fc3738905117b08dc1a2890d06b922be8bd91e291533a640c88dfc914302240458e0f1c41103e0119381057a023c009808d004a103c213841702ae2284457829519b23d7c12692ad115122be068802504da02340458ee71ec63d9c7b58d6106da22ba450d381041e2282457c27d117922a693488af0846023c009808d004a093475292690b32262a450c4230856105c21380d1004a09b415e808f0112004c046824919962314450839d115249a445c891e918b165c49d48a1857a004c01282490112023477b88b90dbe1c7c34e88c5012a391c709836d1c9d103e011839713464e0420789191142261c9b489ba930f226444986e70cba0c9c467cfd725f621c2450c2bd01a203149be88a906762282454c295133d2286700808f011a49a445488a10d321d0c46748a1914205b44c348a98b2222a44da4e01811e0234045858d0b161b5434a87430e6610d248cc2bd0026009448c938719b209247af491981a20af40628089011a022c70d937d1eba0b1419d8f66881f0224046808b08422464207938319b3022404582c3057e3872207c40f0842332c9b48cd913752466207842119960af4009802504923d7c48c936919b30e747104ccb857a004c012824901a209b4044808d1132224c44b82371ebe3bdc1ce891f9c7e0b047ef490d8fc621d47eb48b9917208dc11f88d4917322e411c891e918b231411b890c9967173c2f64ca9811e022c2d3858a9377023474689bb0322065474e49bb9d1a02240468e01031e38b248cc089011a38ec0c88f82919f023c009808d004a022c38f86cb0d924da4956858d0d26332c6548919137632cc4674ccb80260094956808d112e224c4578cb3846e0a5466c4ca98112022c0b68ca91966066c66548a98112164445488cf012a0c9c11c8e3ca70f0af47484fd78cba1bfa7e1c20903653bde7eb8ef706da3f0a9c2c6530bd939f614a867c9bf739f46fd81911cfd4e0e70d82c51ecd3d7e044808d0116385c7ae82c11ebd4e061e58089011608040d9537f87960224046808b05d6109c0d9537d80260094124537b8d3e4dca707d37506da39f4772819b1c1d4de632988de8047033c011813aa6ef1d0c39c53758112022c7a78e8b033638629b9c3c90112004c046802522a63d4695682f28fdf0a541d2867d10761fba746c089011a022c70d8f5103363a329b8c0d126e13a862e78ea0a6e3031419f52b38a464aca9b7c013004a093a9b6c3710ebf1d7c37f4ea18c9e17b2710c089011638167028e209c631b9c9b64e059c0a3a840ca8e309c4338847aa536d86e21c043afc75f10e94dae8998438a6d3008c0098126a6cf080421953658112022c9b1c203036538960cd818f1c49) (ReplayFast.packedGroup 6 0x3772243c2fb042e0b14429809b090e1dc48ed8262a843100c6e74c9f80da019c6528ca10956327aa0fc6ef0e1550760de81eea837475448654198d521cdaa0bc02100221b7c23c540f81ae031c19d41a98352019ca0783aea82b1a6c280541182fe0d3c1dd540f82aa37129ddc6f7277506a61d781a908b201b40aa93ec8353440c1d784a900da01ac034805d00420044a0785bf0b7a50440758155213a11e4a0986df0e3e06a48518f291eea406425a8083020e42b47ab8fe9006e085c8d687630f161d2c24087b8915722ac8f354138042004423c869d08e950460aa8fa0a81f0554855540da4ca46b2a05c23b123550262548572a207440c4cb540790d650168c8890ca8070db485d53dd80da01ac8114edda1be12f487143af875e18da74ac021002211d21d7cd49096a3b7c6a49103075e12bc7688e951c663aba74ac06b1d6e09e446843af895235242578cbb0966440c063806b00d200840088edd1d0e3adc7688edb0b7e16f475380eb037a3d5c9ee84791d5e1c7c2f38037042e09e48d687650ed21d643d4824303d607bc15e818d080a02b41e78e0b03220b0c74a83af1d75500636288689a93019c6a453e78dea18e2881c0670b66440c9f38d48a7ff204c408914d0ef6001409753e78b664f9a9fcc25b11b94f9e46b93e727f14ff62568dd8a7f3440c0338dc502aa440c9fbc0671bdd4fce2e98600a7834f046d048b1916207944b653ef8cea19cc2e98604a6ab035c06386750d3e0cea881d3ef220605549aa5103a7e618ec25493f709664fe4381886b10e6464441785bb0b2e440c1198363121d4fee2e685eaa7a303ac03580691e7e409c87a8fff037a00dc10b8071241e1d8c8d993fb08120c1c005510381d6035c063806b00d2440c79f90271ffe06f401b8279042e01c49078763080a46cc9e893fb80d6409c0348f3f05f601d49e98262a7f34fdc25984af27e64fbc46b806b003e409c86993f91ffe09e446e53f98bf64ad29fbc8d727ce4fd603690dea7e74fbc9aa806d27e64fd425e815521bd4fd646b93e700da055487353f3896612d49f7935502aa43da9f7d3ef0c6e12d476f53f1a3220d8a31bc06d1da918ce31b86cf0c654fbe0368ed5095212bc768806b1d6e3d5c7578279118d32ee01080110dbe11e465d53559d924d540a790a911ae4f9a9aac06900ce4d540b353eda146468e257909c9eaf008400891a28013002424b41a9803a00440d481269c6717ec9d4478783361e1a711ce231eae06547194e238336063c71153eb89ee1a32171c2e3066d4fa61b6830723794f9e2b3856113614f9635080ab0a3d4d5625491f991ae15ca6adc44309cd35060e093549a7f1f744354d2b8476478a694d1f90e0534966948d411a4a064469f4d299a5234ac0ca8d5a9a53066c0c78d288f0f02643c38120a2d31bbc8b453e38b624efe1e393bea7c3117c3d08764a7bf06f43bb53b3a766231a9eec021002217dc23c4e118de60e4c708494d929a093a12fd1ad0ec6097c3bb53d58cce137a9e6c39710dd4eae37983950e7e1c3a92cc34524b1421e195840c9deb153c77a4d77887a35da7e4c06d00d6019c6cb89619f920a0c80548d7a7564f0c37793cb0e7e1c2c1ca88d7118e421c377873f0e162584008801f049e035c063806b067e258c487899b06564ec611d8fc49f9701ac0338d9b1f960a0c806496181ae031c036806b00ce19a46cd9023067e12cc806832b12c14e9e8e5835ca10f4e9c9d88663210d4ec69e6856121d94e9e9d390878022007c12780d7018e0cfc843827904fa3f8a9d3c6630cd24ec2843c0c701ae0cfc0338011003e093c6c2806704ee36f246bd3c3072a421c37793ab0e7e1c2c9e580d7018e019c008801f274e19a4333833f049e4f5446b93db9ffe09dc13c8dbe91af22ec9e988d6a7b34c049ebc8e706b94f560359026a7a701b40348f3f21be0db430a90c50e6643e29d3c6ef0e7e1c2c06b80c700da01ac03480670042004419f8def1e7e409c86f908504fa22ec460836d095e4314869873321f218549d38478a7a30cfc84253cf87a20e3a9e6c93904b6270a843d3ab21ea01a48438f40a7970e5c9e153c99272270c12d88d0a78f1a64359508780da421c2a790e0a78b0e544658935122609f413c836d06d70dac92c508780d640a446593c3278a0e5c06b80c704fa0cfc84353c580ce37c29e1d3ab10dd440e034806d21ea3d0487084b30a9e25ca876c9af126a096c46550eba20643ac30690eca207183c30a9102a78309dc6e05303879a4c0a9dfc17f03614ed69ab93b50eed4ef606b80c7067d23de1f488e1878610d245bc8b711c208dc11d88f6a77701ac03483f9069e0e3a9dcc06b00ce4ee49dd8fcb050236129ddc06b00ce09ec1438d9aa77301ac0338df3205609e480053b784fa09e47ee53b1925a096c4bd53ab8ae24eac37780d7018e01ac0338709072e0e5446393b1067e366c815828920194ed61eb836ea763231c9d893b3933a096c49853b181ae031c0338011003e4ebc127833f276240047f182891b094ec613d82791be54ebe036806b275b174c31a53ab8e7e1bbc36e806d004200448b493ab21464eb49d78479274e232c24488c0a75f019c6e2806d2146427425788c0a75b019c6e280d7018e09f413c905f1fd20cfc19d83c905c21c7a9d5c06b20314ea6008801f049d))) (q (q (ReplayFast.packedGroup 6 0x155e2a486da872f0014080800b023601ac2df84b3095e0e5c6ab902721a624749de908501da446413e82fb0ec61e2c8d98e331ffe4a2c10b8263035a4f4c87a44278336063c71343978b7e002c259809b00d6155c213855513620e5c4b393c5204d109e005855710ee12a42df84b3095e341c00281010136046c035806900ce235c0b081e10b7620cc4018d57204e109c4b68eaf210a44643b1878b2532102a213c06b204e109c842827d11b921de4e3935311ad155e00585bf096612bc869806b204e355c25a84a910ee15542ab86fd10e621d441788031eae3ffc13c88d100d6409c7ff82790b76165c9e84877800a16fc00584b5006a12cc080811b00d2019c4d4870302c221cc0f0882f0b7606b42cb92670f1916fe00593f70a9e263a04dc06701363712212c03b010204040de8ed301ce1dc43b6878f0e9e1ddc12e812c8137026c076905f0136039473080eb1f4233f406b80c7067e0cec216842524fd026e00584b500da01ac04d93ed203242b48d68e331fd1026e00584b5215a1d8c3c587650016001403580691d6a4fa48678f292032040494c909510ee026c2df81ad2155026e00284a9282e1dbc01a8021002211d406a801d0a12143c2888e61013206340ca91371eea107c04d4877800a002c0348f29020201ac80c8763006a12a4853808708864d5c7ab8fe8835b07242aa812e81373f0c0c2400b80da428c005806d1d6e41e47f784a92402505c005800527ea00d403680c700420044076809b1d0a4f7413e82fb22321d943ac8e331ff2085c94583651d2a145423c85e704860af405681ad0e3e10ac43b4e8580da3b7204dc06d1dba03b401a84a900da4f7413e91190ec61d943c5876f0eb238cc7fc8e6d042e0084008809b058a142412185e708ed026e036801f0132026c0ca8e85057a0b0477e8f6126123f627f7c15b00153bf603680691dfa3fbc0809298a4034fd4036800b02b64802992c3290819489e86684bb21c5480686f84b921993ade21393bc8017002c75b51d18e7e1c7a75bc06d1f61002e03680690016474475b81bd1e713ade9fa800501d600d4254806d00d601a48118f3920f2040488c827d05f61d8c0d4878b0b661ee475b90df11021f128e8c00b27ea0014036806b00d2428c8118f3902024ef4202841528064802834c7091d5d1f160de810101d601743b187690f161ddc3d487b903d616cc2d091f880174fd400280eb01aa031c036806b00d20074008818d0336063c8118f391cda3de40de80ad030a0af41cd800b23a20b3c7fc9047235a085c18092268017007406a8185073601a40368f3900d6408c83c9069223209f4005876321761f149a89325208d41a6036801d05f60c1c180906926a240e2171c48705c5508e06b80d50756100a9f4c005023601a4033815ea5130354063801d002206aca1180ac85c7035c06382e2a4cb09e47f0515d81ae031c24383369da7066c7694f25810a086c3a64ed980763b4e07380988f0f00ec07387869d6f15342b0856511ae271a6a4c0671af1108603680671bc24ff46f94005800a019c2108dc48c6f01a40338d588843001421081551a9106a69328070800b06a400294270c6d00160028eb580da4fb2742c2c5013532ee2e985fe849b21c438141a9800a01b49f681a90952108400284af096a0934035815519763ad476987091d5e4574760424d80d23c940aa8e84800b12a4010801108ea00142108155285206a4034824d0aaa3a1a126c1a9285214a400284a9282e108403580691a9212d476f8e871d6e07241268e0b0a22145476c88531d8a021c02e93e8849b12a4a0b87090a1209347628eafa6aa214e9de848788524a22126c0e5006601ac75b805d0022007c13e82fb090e214c75782bd0bf60932a14c06d1daa0014a13c1550841434614a910a84bf0f1c0c3400580ce10840d484a900d601a402e90d10a523b246e28f29203212d40e48555215a3d5c0a78fe91f4200dc13c80eb00e21d8c406878b02661ee4002800d04be125a873c7410b8d434603690a2911b1b94380442183521084867888d21ce43449fb54258e821702868d3f50b3a019c2a594271352053486853f580da019c6f050e780da01a4a1293dd27ea3ce483c854d21cd509e0a685c2a84b01ac03484b3204e3cfc8ae9084a32b465437f53e981da09f417d87770fb21d8c0008070a2bb1554873c27d1195375e25884b71bad1086210888d80da352476a84b31db510864468421219d43462db8d78884310849de488d911a433e0369425214612cc8544d5780da019c1d7915c911b06a444684292779327e64f90cf097a434264fc4b90976439a446c4a900da2234a0b8d57193d440e25784b5096643626abcd0b095e12cc869488d8b3a1c7c0a685c5111a4ef21d7c4b3075d22362548067082a355c44693f7072e4d5488153538aaa26a2446c52900d601a402e84b31f72409c79f90c501d6155444693e89aaf12a40368d571dba0e5c9aa4d578b3a01b403480671aea378c9a98d570a9a26a2881c4b1096637ca1d7c4b521ed06a6a14942f09660ebc88181a90e82509a98ec301263950c647385ee9a0f505c6835427a84e42a2a17c3af220606a43a0806d284e428a8e2c301238950b613c928aa8570ca44b154298352440c1d794250e82509e0a685c8a84b019c6e25423878a06126f3cde70956) (ReplayFast.packedGroup 6 0x500437f400781b2035c9e34005800a001c00580690c6e12cc79f400580d2001c0338d590952002c0038075282e01a404d800501ae01ac0108011003e00d425a8f431e121c240ad8eef01d611e423a8f570bce142477f8279042e46b43b18765100a1dbc3ac8ed30486385415e8eaf25f23c7479e82bf0a46110c274934f1e2501d60348637095e3cd2003c00b000a026c1cb800700ea0e9c0d642598eb61c0a0d6c15b095201ac033805d0042004412c8d9b1af206b42848474835b00ec0408101037a039c0d68ed284b312a4a0b815b020201ac0338deb1b3635e469d8523088606f412c8dbd05c604bc3ca8815092e183c8348df285c7019c2aa8df123f2505c2de941305c61c7a12cc4a9037a019c6f58523010e01ac6cd94170202017407782fb06d609643a9855506ca0db46e991f90b661d040f581ef2826063c202871f284635b21d3c075095200840088475095201d4a0b809b0a1e214c1d341ad8ee21dbc3c781ad025e03042408424874f01d4288800700ce0e9c0408d3a874f0e5c003809b02b6019c6bc80750a2214240038067074e34ea1eec583030d0e9e0de8007000a0404005806b00ce01740cd80e71db21dbc0d68d9b05f636f21b5c1bd01de1f6212ec2490c09095e36e8572835b1e3412b877880eb002c0038067035a36f41cb809b000a0e9c69d825d00ea0bec0ad8d4901de06f408080d500ce00741b5929906da1e4c3c787b70f4e0f740f4839b031a063c0c28d6c86d7019c6ec8043087a1084384815b1a9206f403a93fd020212a402e8dd306d60e4420c86750ce6174c24181e904b2019c6e9808311224e2c44288831092221a241c0671946031c008818d015a0ba4989436b837a0404033805d111209640f4848506d636bc792877884bb019c00381ad001636f41cb809b02b6352420384830a5614a46fa825d1ba5120e0338007035a002c6de8397013600140ad8d49080e01d417d80ef08421c240de81010952019c02e8dd91ba610f4021848304b21de47928daf22861216033801d031a063c9a88d6c89070cac44043a78016001c03a8067035a36f417d83970136056c6a480ef037a0014080805d010200ec0cd825903d2101c6e9836b0eee1e0c090436b80ce14ac2948df504bb1ccc6f842598f4e1e8c3c7877704af121409741ad800e0e5c04d815b000a12a40338d49084206f43849355281e4ef49f782bd080a0b7c69d803b0336047e073926e80eb01ac0338d9a800f002c25a84af000a00d41cb809b02b612a403583a700ea16fc075811f000e40ac8108709035a01c47578e331f9506b6257806b2042040425480d901aa1d8c3c58805035a1ee474a90290902121428485110b6240942ba84e6800f03ac25484af074e0174003825704b21c241b5825d1d5e41c21b5d1ad06d5097602e8007095212bc1d3803502021d8c3c587b91d2a120428a851110a642047f1808726ad096607584b5095e00d408084a900ba43549dc900100e2085c3b187651d2a1e2c28887b921de1204043874c84af017400384a9095e0e9c25a80c704ae435443d908905be4572003c1bd01d6040488c827d05f61d8c3b3878b23661ee42448485000d095e0de80eb095212bc1d3810100ba1c247198eaf20e2446413e82fb0ec61d9c440877b0f1612143dc411f895e12d412e811f1cd238cc73b411f896a12bc035811f205638cc810411f8336020411980eb006a12a402e8011003e047c03882570f1a1dbc924809684af06f40758035020220fc3dc825904ae120424291ae84bb03ac25a8035020201ac02e85f104ba40ac24190008be303ac0358e491c8209e48d687630f1646cc0d687b9253239d42448e6727321ccc73c436b9d5e3f8a08fc19b010206f40758035020201743b187650ed21f143c587850f520bec183883f023e0dac0f444838102120a2dfc4a9095e0e9c25a8035020201ac02e8fa91f1a3ef42df8e37010203947198f870907085c24191ad09024c9a2dfc5bf1c663e1a2dfc06b1f1a00d402e82171d2a145428888531f6e3e6c0438443264e4462241c21704f2020407291ad0ec61e2c8d99357025e120c05e826284bb1c24a0440758ade16cc25484af096a056c03a825d277a00d4063806b004200447cd908920e2403407581bd08f23d5c2f38fe304f246b410b81a90eca06340cd87591cb621e4121425d874e01ac463825d211241c48068f5704f23f8a1d3d4171a0909762438eaf2826435203ac5b3096a12bc01a815b020212a4035805d01da0e9c03880750ec61da420283910f5222ec44088cb0256120424281ef0e961ddc12e8f8c874f0c8c035827d20563f2c7ab902080eb03b42d984b5095e00d40ad8101095201ac03887630f1606b41d390d520563ef468c90fb28264a640de8075035216f438f90c706ca063ca118f7e874f03b401a80710ec612bc0ad806b00ba0e9c7198881119640847d4848505f64f7a1d3c0ed006a01c43b191b30f160404254806b0b7e505c1d345bf895e40847d48ff505f616fa1d3c10101da00d403887630f1606b43b2876f236616cc254806b0042004423a941308f214242f883a71f1a40a40de81a91da616f40c78e490e3e4a247b243a781da0bec94c90e70b7a1c7c41983a706ca01d49458f8690673e947f885bf8f72085c2448262874f035c06a8021003a100c2d38731074e)) (q (ReplayFast.packedGroup 6 0x51a4636546b8d4a1ae2a34c5971479519e1dc85bf28b1519663694638b1e31923a6c6f50e99500622385049fdf1cfca00464987863fbc3a18648a8c308fc92c47dda23a21ac36187dca8bf1b049eb545d87a21d6aa2dc8e7260151661ca8dd2a8af174464a4c8b991616442c78c4e9917322c2ca8c4c96cf08fc11d8a5c96a32d442c88b66981b16fc1dc4bf7877e0eec18b82b494172fdc505859316cd2fde2c7859714112fd65fa8bf70b2230325fac58f0b2a2fd2a2ac23f14a945860f29160896312dc25890cca8a71b5c1dc5451a2361bf2a27c11b121951366318591188543d687a82b4a8971b4c31a54499736163c5ce54478722374aa22cb090b1e2c2aa21c237058d510629e8b06a87f50fc2c78593146d50fe62f859714691d6e3ad86fea87b0d3c1e0533da67a3d7aa1dc323280550e629e8c5c949708fc11d8a4aa1eb176487a543784da18d2a1ac05908f150ce0f0910ea5c30d1443192e09d6b1b1c364862e9d2b08dc5574e779cee3ad42998e948c930fa47134617891219242b28616830306041fe85890da21ce230bc6170e0150be40488688c2f21c44138616a5ab078496a5429847e47862e686e323c1509e1a286eb0d894b96303860108e24b92957d3f717453a869578c689cd30f1c277817f1cd2162436a86d922ca0eec30283170a220ad40d99413003e3a82a11c6f90715507e2c286daa82f08fc69fcd3f22214fd61e3817f27e9504e05081ff036550262df8dd2a807078420654018dde1cd29fec23f27ef0d141ae4e69878e39a29c4c45327114fd62c493ed8d961c7a9f4c53301c14f7e1e1834f07c60eea9eed3dd145a165451b53dd8b2e166461f53d997e6166451353d38ac628ca9e8c56318754f1e19182eca78b479433f53bda3261bf29dcc3d108114e8e119835ca71f1b4c784538b87f21bdc39c5385869e4c629c1c44d0a5e1402713ce270e714dfe1cc815e9a7f0d1469f4b79a3ce0d7c1a28b78a6ab00ac28353518792440a9a7c73f1fd14d36002897ea6674fbc3035327861a0aea989c02900560aec06f8506a4cf036c06e9266a61305ac96652ff8b1e2ffa97cc1b525eb046c1af52a380424a8a976c6dd0e8a1c7a95cc323081948469088700a55f158c62b52ab90162152954c1f301c14a8e06c8506a53b1154283528987f24a2294cc7411f054a2e3a1873480171744371800aa5131bdc39e527f8dea174c31c52738a660c64933526f845e08843004d498d4a3522933c2bb005a141a4fcc6e313f2393a7b5c6431ed549962358e0083ab07540888186a48308cc30252019a7e1c0a7f7c3e91fdd47e632786b8a3e721ac37f51bd8cc6174c8de4cbb8cc632ea8eec5cf1b5d46f6378862ea3631f6c1ae48778ac6159c60c43af875e21da8c1d307081945de2e7916f8cae49028b0c40d23e61bfa8aec019049d450e363871e9dcf08ec77348bb9176059a88fc01f01ae0aea88cc33505e93fbe3a18feea2071b7497f50fb8912185a87ac2210c09439e06b802ea19f11ac30250ab88da147a84ad407222141a696b9110a05711c41238604a05311c428f502180c246f2483c005120d4036186833ea003058c268815e92e300144b84ff58ac2316a7f8c227062a0aea7f7c73b0e721bd44484fe98dde1ce27efc39919fd3f2e31e93d8835303ac0d44fb781ce4a727c6c1dd027518fe0e191b0813718fc04d4f518e323d427c3c0f7274514960e485249eff0c0c95c4f6583b24aa261ac6d71869108634d84209ec312d49fe4c9fa206327a74fc71d1d3d3d6e188934c8f37041c3cd4f5780764aba619c3c725e90a6e181829a89d7148c27548478066211a114c22918650f760ec83dc85c703d41714e8d8d363a32792c63d260120fe030883e9e130f0c8b04d578e86355a77fc69725d91ee60ec87b89dfb1cfca0f4edd808e4dfa76cc1d925451a1e34391769da71cfc8c14eb7862a447a75ac5030a0200b422992e705713abe06f85009d2b1c5439a873b0da20ed42c44e8582fe162a73bc71d1cd305fc72dc5890db20efa724c083010a4b32720c5390632038271cc535257938ce1e88ea49c4f1b4c1dc4df58412171a6f8c21f04d9374e1a783869b5f08ec9c24d5987d21cda6abc3ef272135261e893909a77190411c93009a0f0c3c1394c37805200541274c3587760f041e2917698670dd41384a99843e09c254bc4ff24d127e6963870093d31b5c31a49dd8baa1a5c30049dba6661a3a4b6c6bd266a1c0a4b3c6d9071525868d58072923b012c8ee4493887a124a45dd27302d1224629983190d121aca444c21b270522163a08738910701540934427884e38e47ad48538ca2214a440c6510c8a196c64a487b8df2174c31748438c86197454c43af875e210a43cc0f9067d21de6f983af875e3b72433c853186a197454b48538cbe196c56448338c7a19443278c36900b30d43218c328b7b00cc2de47c59c361ae23dcc117271d1e2e07892aa8e9b1b6c22586378bbe00ba2f8c3c3077d128630f84a08b7f089c8b745bd81ca219a274c96104fa4992242c6990bc213d43464483890612144f6823b13f1121611b82391419120e4ed89e9047e2772240c03501da01c2212cbff0ac6301a210c2a905d9106610083cb074f1d0c2194397861e09ba171c2cf035b014c056409b8dc617347ef86fe80eb265c2b1898e8017) (q (ReplayFast.packedGroup 6 0x54a42c79449295e539c92c44658ae23bf433386ef0e7e1c3c36e8465271954a62c78bfcaa4b174437586a704b61862a90c73f01be54a28bed17d02fe52e2a75c73f1da614e47f4517d8e7e1b74a8b938d0dde0f1c2b894eb0e1e199c232d5212a4a119406780d101a6549a232c73f078e11948be80db2a530fec2d88fe8a2fb45f41fe952688cb0d5c1aa94ad2a521194236914aaa53036436b86d90a32029ca4f849908ad549e2d886b31fdd54961e3950caa4704f40a081b0aa430f1ca8f94130db21634279850f0a26129c26c81570365504ea8f83c725462fdc1df83bb003e0c5c1fe9412aa3f16b4277858aaa3b14c42d8551b8a664e242835517aa2e0974a8cc5951881545e2ca8c450b2a173ca48947b02fe519c1e38b8f16060d1411f94eb120b0d7431d8904a55f08fc9575515a7fa2c0aa89c23b068a3f2aa88c6a30e3d54365fb83bf00525432a87c451094d543601685490459542e7698319056954262ff8059049117e62b8950684bb17e45ac85f904ba1cfca3e9490aa0f19a477e55058b3a3fbaa81c0df06322282a80c65d065625b2a7fc5390b6122863a188a0a9fb1bd439b54fb8d4a0f4476954f986520c9c54254f786562bb2a7ac329064e2a22a79c3270d7153c632e832712d953be5ac94b98b1e2d5aa47c0e70ede3d5a2fcc25d0bf20f1ca5c817f28d917e612e83c7291e05fc2fc94eba2d24b4477e54b38b3a235a2fcd4b304ba1cfca3e86df078e1c7c2fc94eaa9db0cac52854eb8672165454f8bf3160608dc1928fe2a91f097439f948ea9d30cac52a54e786522c22a72d4cd29c7014c0da54e19c7617faa6fc3950e19537619586b8a9b70ca435c54d986564182a6bc029005a1522a59c25d078e52cca49d46d02fe524aa63c46f0c0552ce12e94b31dfa45a439f947d078e51ec0bf92d182b64b42a59c73f2965519e1fc9466a9670ce41e386df0e3e17e45858bff29660ca47f1480990122152a43c02d290d2a2e1948a8aa9731d1ca47d47d28f52a2e1938a8a8e9b0e54388425da91e1d3412e94918b2a2d32a47c25d16b151fea3f8c6e84bb535c1e3817f04ba51b61f4948e84bb0974a36874d28ff1654623546d84ba31ba97ac5310a010976a6b817f0e9a0f1ca3a825d132f265c2b185951875265e0bf83c70b2a2c0c5f98b8f06520d14373940284bb0f1ca6b817f28ea2ea43a6946d2972265c4cc8b0b17fe2e741948345298e51fc2d6825d0e2a4bd41de83bb292245f297ac17f078e0f441fd840901c21ff40ff919125ea06c212ec3c70dbe1c7ca6c872b024a529c233825ca98f05fc1e385890b161b6473b94c7077618eca2e54038e02233c43a811b1006500c0d8546d90ee51b45d4870110e21d7460e8b0b17fe196c88654d9a99a06d402880530c0951b6a6285950ace2c0ca368bf2a9af1d34a3d54d58d4a1cd2a69d10729a308dc562549584425252a67c5d30c0553360d881b501e602c2a65c017005a11d2a64d1510b7e1bdca23547ba8f616542c78c3ca98f52e48b28600a62f1b7c2e99316a98b304c2ca8c1ca9870ca43ad5339a6721bfaa60c6e70dc62e82814c69d014e40a2a21c327288552fe19382c6a97b0d14373836ea9731b5c2ec8bf6a9672ab411b8b0aa95f511411b94a99556163c5565377878e0eec1de94af06aa52a2873c325081139a676e815e8e9b51f434e83c70e9a05fc734872b07760ef436c86d706ae02342c690e7014e11c49bb81b4a8ff033ca3f50f589de145a734c69d1cd23a123a6d47d0d3a1b7c87a846908d611c4a59913f297625c4a4f94a3297200a4937874d0ce552ee044808f0a3552ce87a846b12e252cc1e388c528fa1d0c87a847108d2528ca4386f7073152e61e3949f29460ee43929486a96743d423588770ae642a2a57c08b0036529a43bd4af10ee52caa43c0290a92521aa5bd49f07710aae00f823105560382a5ac58f18cd52a6a5494a2a95f3154637856518394a8e045802517ed43d634e92a304ba51f434e83c70a3e52bc04480a70da61c9487a83b8a95f1a7428f94af0112029ca4394a2a96731742b08c24a963466430252a3a546145a87ad0f501ae0aaca5154af878e1b5436c85490c0a05ec8b2425d805a00642eb825ca9271bbc1f494891da614e42d880cf292552b629885331fdd52ae2e886a70cf92ca637386e5165152a606b82b494c3196c32e8a60969f16542c78b4ea94f0eec1de808d293d5296045808d077944f629c913ca9470f1ca4f802f294305ec5fb540987f21bdca4683b902825022a4fc35506ae00baa4ec1ff036e03c40b0549b8bb208c2a16c3072859523e1de83bb011a1b4ca47538fa71e5222a4cc3e90865525e2ca858f1721525618682b4a9270764a3f54918da64d6aa47c74307d245f41de935b86321cda5d4c6e50dce2ea2873c17f078e51f427987230e564d6c873917ca91b0d3c1fc86f7181a0e3aa45c7150e6d1a1e1dc86870db552263a183e90e71521e36f83550bb21b6a8e0c061238152161028434a88f0f8ca235483846e0d72a40c6350c6214dc24f547f81b6077c8be52658d3a4992a3ec6df0d3a4e32a3dcc5f0b2230faa3cc63b0d712e4e5d78591172551de8a48248a8cf1bcc1a783c728cd504ea0980e0a8eb0d3c1fc83baa8e70a4ca38c34f07f20ee25dad3f7176951be11b93f6a8db0ca432d896ca8d3) (ReplayFast.packedGroup 6 0x47e628d92b709da45128f4c6e512e5472e583856515f543ee611856518b53bde5f5856517f539de629856518350aae155825d0e82157ca494dd38b9e3bda42ac29310a930360bf858c90ab138c33f48318e8217042e485a903ed11962e7867a86cf14cc91142ab90aa20c41558dd306cd0aae12e8855078e0aac369820906ce1d241f484350e6e0c8c352846510e21d748fc483184ba1d2410483c707c647a2155c25d10aa24643a4820906ce0f1ca2f83e9077210d421982930b7e0c3415a8465045e0884435884b2a421a9439b873b0d8e16a438f82ab0b9220c4351485586ce30341a78dd306ce303436c834f1cee173c12e885521f62c245688adf28824b8287dc64f065225b273bcb3b15de505c5bf4dd396be2c44a0b8ba2981b39dc1b38dd30c9e30345af8b11047e4804361824c981b173c87d8b0915a251049708adf0dee303287dc5cf0c9e0ca487d823f049943ee12e874116aa1b9437e887110ea1d7440186b90d4a1a9c5ae86f527721cda6e9c3670c9e2cec6028aef047e265a5fbc6e50eb51c3e37c863088cb193c381436786ce11941a786d904ba21545b08c5d162631ec5d28c670a7a472a232cdd308ca09741a786d322f2528c6028c2316222d7c5d183290ca208fc95792590fc20f443ae870e88cb0974369917908c921562d392e688cb09741a786d306862fdc2e78465161251045838ad115be1bb436288351b5e29423fdc6a721f511962e7874508ca15bc385863b26c62d5459d8b27065214f437686c50ff62154a5044658b9e2e6c5ab823f08ca239c2b5865118354d8e11f846497ef09741e392ed0db205fc2c6851326c50fde37893f487eb0fd41fb8bf6a7eb1d142b592fd8cce1c2a951c7450ad617228bcc7450ade4bf25fbc3c7254609740bf8bf722f2007c07084ef0b4a3a121b3ce7706ce374c9eacc670b22311a1b3d45f04ba1d041e392a327aa0d9c10483e9086610d41dc830d056a007c6fa85c90b520384418c0a102aa06da1b3c83128722c4c63d8c070b9e4fd437086f70dea2e941b38c78a7eb50245b048319cee319a1b3c3290c7a1a9c35c885710b2217c4318831100618641b38408a7ab39dc12e9467078e4a8c36e86ef2a1a50ac36d93f5003e0084033806d0bca4f544b853f5878e09743a086dd0dde51841fd93f50db5472e2e791caa34f469c792545f878e0ff40bb83baa81331745898c7b181a173c8e58ba4981b09743a083c7291a0fe4a048c0d029217229fac1770dba39dc1e392a304ba518c9fa94a30bca005c23c945ea9471d042b5949384061722a42c20324714fd612e8177078e177ca5180a7290a16a40fb929d036e015c9fa54858e821cd42e386af03ed518e225845527e94f562b593d4a8c31a1c39b545fa7ea52b4283542b82ee1d041e386d10a920084225845327ea4d6e1fd935b07714fd63a08519034a02842e385a901c139de12e8741078e4a8c0bf85a707762fdc0c08e8527ea0fec00f8e7722f2547c0705413a8be17b231bc5dd0c6d093612685eca807158c5834e039c0621a28e5c23f068a472a9d3c3f90dee3032212c65315890d563e887fc84bb09742128c6904ba10941e3835528da05fca73435586aa109412e83c718022c34a73817f28ea315c5cf86e50ac62d6c1a2832928050d56212835504ba31d262fd50b220d2ea632794c2849b20841264997a90a1c0a212c3c7084a51b40bf899729920d546368c6f1616315462f8b9d0b9e2ea429e93a716b14b8637392e0a6ef0a4c352867ca23b149c2734997884a0f1ca36817f132e52e49bb911d28c54dde2c78c52a23b1b942b195332a4d265e1e3946d06aa54e2212c42506aa31b46378b0b16b2447462a442586aa1094a9b89970b1e52e4a31944518a6447611f85cf0c9e1b9488e499786aa1094a9b83c702fe51d44cb94130db2163404784f3292654b49bb890f12620f44477942b28c1265e4cb9490a82705fca095537878e2c4c5b0823f2a720ca4a9b553982fe52d2a9bd475174a49649fb83d10fc20ef43ea953585260b1a212cc0717f62cec5778c05084a1b94a99c23f0c9e544637e9485a23632ca482d48501c111964828efc86ab0d54232825d18d1374e36e8dd286ab11941aa8c6c9ba70f1c39f9510981b0d3c6068dd28f8b194c19587c5196554be41e88371006215ca50c40929f61ae29d3c23f068a4e9aa33c3c7005252828e5c6ed23964fda551caa30b222af21aac4650b9e0d54a338c5f16b231545ce952f0a7a1bb41a291caaa63029c0db552f96164ff45ce5223811e488aa96c17f078e13cca49949e86ab1b7412e83c70e7e1c7c1aa86a2a8ab08eca2a4839868a1bb441c552b8b9a218aa94c32b0ca61ae2a93c58f161154862e7867caa2f08ec473550b99661f5c41e5493824a029c0da4465878e524c2324bb58b1e306a232c25d28ce545c232835529722ed4a73c58f18c12ed6a948bb50b1e306c5718b1d0ca2239c11d8a54976b08fc194858f183619445da86bc86ab1cfc36e938d078e05fca8f94130db20d542c692e7077a023c289859d0b5e0fec0d988d703fe0382473d3f711ce32ca5dac857106e46446598bb4a95f0d14a35c23f27af4f5c6595233a4661af28bece1b0d791c3ea358ed28763194c54a435586aa0ec4a854465aa2e519c8be857108ca05fc0bb8efd0cce5484a9394eb07a2))))) (q (q (q (ReplayFast.packedGroup 6 0x9324b4c00512ea246c308806d00d2004400f88d711ea199c4e0824f0ca608ec78093531ff523d62e9806d00d64aa2308c611138e270c0028975123617e44e085cd047636bc41e87e323c6253c9dd93f7127118464e1864706d21a943718fd710e21d7430894dd12d118461b480d901ae1acc4e186e31fae21c441386470d4a21ac8c88553279218642e689c10d2e1b7c3a1891b0c223f0c4a746118dbe2dc48a988f48aa70e449d24369a482404c06c80d500d61bec32e907d13861b8c7eb886b10e221a441387e51aae1d0c49c93c919e21a9c4e2836906de0d0c1a6894f07d23c24450901f0e76160c77f866c86d31a9c4e290131aae24e43a183d10e6e1b1c4d4927901ae031c036806b00d20cec47a832720163c0c308855306d2218a678cd57279224e43a189c301b2035c06a806b003e40c430c8cf10cda172c36185d106de27141e88eff0d2e1cdc450873b0d1e1b4c2c18f0922a60aca93fd0910552514a848c69b25a541f6002897500d601b431986651382404c9f38d570b9624e437395aca02701ac036901324fe2704319800512ea199c4e380752b5e502c49c501392d2031c06b833f1386404c83e89c70dc63f5c438875d2121404e8099241938e41f6a8288d6a027270c06380d7067e01ac4b4832b20261a9c4e2806d201601a4781907d0a9e26a283ec96913861b8c7eb88710eba1f040028975018e035c19f832b0c8e41f403595b11382175434b9091201e0a342679240a1230cac323806d20f2185435c507d80da01ac848907d0c2a4042ad8c6fb00da019c2f3809b0cda116426d55af92d20cac06380d7067e179c32e86fb00d60d94ad789c52b624f243369010ab6301b403585db27cd56be37385cf2b5b45bc48d540b8cba01b403580690df2502c31c86d7071e0f4438188751aae200c8f68968a817197435489c50b9e502c12655ab80ea26827bfc1c31efd52663a19498a54b02ac9524df58e9237d2815c6a1205549ce344927288430f142104e9d8d323a727abc0e71ead3fa639f8fe8aaef1a7cabb49878de61d141ca8986a2ab11448aa475380c21d4a8c5c1bb23155036075940ca7ff01849ff55a9837a04ba6a0c0831a81460e8c191e6ab4f0cd419980e0ab1b1d04ac655a580ae4a3aad1c5dd093d3fa63778735063e3fa2ad0c6f50d621cdaacfc7410b8956763a086ef130d566e02b8474ab3316ac2e355978e6e0c649ad83bd022a061aacac2112b1d4b5e96b86feab2713bc2c3559188624d261899348ab1f0fcc1f880e09d4b1d041f8873706263a92ac6c5a70b8d52661e19498ab170bd417983330575446604f9118ab131a3c75b8638ab0f557c19d4de38116023c2c64ddb993e376c6f18df6ab0b04dc1c555838da21b4c08c4b5181e202c25a7cb4f16a156060ac81b6aad355a45fe557f8c0e18042eb8474aafb1b5c36783888c5318a436d557b879608240db55798df218d2aa8d551174955de2ec82450c0149be93782baaaeb05f409181b4aae70d4c0c5529b805e05eca5345bda536371c7f585bd04f2406aab8d3cf0eb555be8018df704f240ba73ec5d11cf955b614a82c6aad72d5c2c88b4caad316445f951e5a3ca19f2aa4c2372a912f9e15f840897a755a45f3859117a555a62c7859517a1553e149954eaaaf022c04683be9cbb1c5c0db4e51811e555a0efc1df0775390e721903d1cba0b0c7f24e439c860afc1628e509c87390c1608fdaaacf16545f95565818a034419b5563818e035c19b546182fa5182ab0c30d056d557e18683130d1d54f62ea86012a7a557602c85feaab7088415c55098dae088ca84555983ae062a960c0292581555e223802e825f04040975555862e0aea59bcb3715b5554e22984feaaa32e742b38b848fbf1f7c1ae554f8d4a1a3aaa6c38702920e3aaa5c31b04dd485e081927b242e3dfaaa4d0e7260e478aaa3c4f30a2d378e2568de2a297151c0be914b25ea16328a5c5870b1214040be914aa87350e4633554582f21622aa1c6d12901550637c95370db5530e405867ca76f530c6c093b71f8d54fe11b828c96e308dc8f14b37966e0a545b8553d8baa1a4c9098600aa6f0d44a9e54c3aa6e530aa9ec353005d54ee18e826eaa73406c7f582791b8d54de14182771b2154ce0bc81f3036154b66e5906304fa4072a93c1b7036a07cc0c5551f8156146a2decdc70b7a398aa86c6d9070d532610185c2a987401c9db8db4a9730d64225410f82f21632086c10d021e1b6aa51c5710e15528608b86daa553198c378863483ff07fc954542ba856401c1408db4a91b06cc0a781b4a8cf0e541c35463813e06ca97bc1f701c2027c97b54618a8e1622a20c3d324b150ae13f82891b21396e1e685d50d360aa4347942b02fe396c39983bca85750aca20947aa8575104a15869b079a4bb49ea5441a882175434d82a90d26023c34783cd015640ac71f84f505e60c4c122833f018e03ec017817b036550ae34d85d505521a4c347853309fe111ca2086fb0bfe18ec010912d0d4a0f34a1580cb013e0bc419188790d5219cc26c855f266e1c0aa15c5d50d360aa434786930a66023c1e686ad01c20ff4a1554418dbe49e634d915287cb0f9493c542b82ee0ef2a04c0110042019c036847b09b14fd69738e8527731514280517f8e9245fa9b1c3130e6d4abe194840d03c21722911c53509bd) (ReplayFast.packedGroup 6 0x26067068e9703223aa24bacea303223a4a4b0ce8b03223a6a4adce2f031e387a4a3c1951ea524fe4a3893f159218f45654957959229c411f8a5c929f08dc11c8b6e927324e435e49478cba193c3218ac69283012ca3b493f8ca6191c64a493d99b20382038c03700e124de8a492b4925f0f2c0d94929845a0aca48bc1d7076a4a5a481c57d1b9124066f2857d1bbd23ce298939291df06f44e0477f8bf61dfa476c22d22e1239637d867491c706fc7744071850601c246bc4430a461242467c34d074123360ec8184916300b401594b8914f06f48ff812c9147012c1278249112b1a7c2ff488b879a1a6c97648878e8a1722297c5d30cc6180218ac227062a09b2226c52f089a129a430c4cf10c121ce22392f483cf1a5c0f3437380c2018c1b9482f89ee163240fc5a70b111fd618e82728fbb16942e047818f021f1e35f94128f031f7437f477f80b209423bcc2690491115636a85890b1a115497a47698a6213fa340c6992205184e27e85868c231f8c8f145bb847a478a2d0c56d2991167e2e78821107618442f6455b80b239422acc7450ad61c2a0b6c2af0542097204ec1cf0309021e221852300ca021c0e087810ef2207c3e3876f09ce48240b6809c8a271a8419c450f811a022417588b4891b08a4253950f005a0dec138448b81ee172220fc5230886123a117c2b7056608bc3464261883e104c38f41e78baa1a3a0f1c5130ff9073680d836d212d072e076805e80bb08ec7e5400781d620fc01a89608007176c84840018dde56ac00188d700022682001c00100061bbc4d840038dde000437b80070dea274c3688399128209342cf89bd0b3a035c06a806d00d601a40018f27202e0db40f1840325ce22c489b8f9e800701ac034855527f23c12000c00712c609342c7800103ce1bdc370870110ea200c43591910df6001c49b834527ee233c119811b073201ac034806702be07842068323276e2332000c1e70dc2001c00089c3068a233c08d836503c21bec034806726fd000636881cd0b3a162412681e70dc21c0443587eb0916001c12686e10e0221d4401840d065600042d088ca80030934380887510061034197832b264a16542cb840b05fa072c4359191000a017406187790fea1dbc04e800123ce233c1a283e0800301740e587770ec61dfc8d280c3229a1e24035806900ce12340008003008200d49fb875304c2353a246c1cb00da01ac034806700be12346a58d751ae20db40809250891b09342cb80d5018e01a40338213034a349c08081208917165c30941e7839a167412686d10dee2404888886b10ea1fac40189130b3e245c0f383d312064b9c2cb889483cf079c97389030b120d348b141e7a30e22520f1c06d00d23c8c2aa9092839b1bdc37a824d0dc21c0443986810b2e263c43488230fca21ac8c880050a1e241c496897b11160d149fb88cf091a07342458873105e079c2dd41cd83c604ac1ec918b0399123608085410ab5122e020800500da01ac033805d02421e0c3c4876900e6122c2ac8d970a7e4d5a245c48d09164ed2287c90f12621b8434080070e02221c435919127ee08cc08d887510061bec03480670a1e4dfc035806703c2056c20683230b6b4edc463450f849a165c45186c70da2036406a806d00d2019c0b081e120d20f4c2da8595129216c4391898109b23034287938c910f233c1a289308d03001c4b145b580d601a4816836d1e8d144e3f5855c800f001c1268975121e01d406a80d90b62144c2a8c5971145144e37086f50dee1c0443588370e861b1c1e5871f0a2624fc2a888e30b2a24bc34e893d047e3c922a8c6a10b2a24ba289c6c707961d0c38f872d0dc21bd4380886b23221b4c36885130b1a30340b585510d021a842da468191ca505c4a9869d0b6b16544a345518fd61b3c96682930b2a1a542a885b513120a5447645b58d3a23bca0b82951395154635089808a270f2c06c80c70042004427185831e1215448f3811b036a144ca0a80b08aa3221c4ab40078dc225d4126890f0dea1bdc03a870110d61fac3a185510d8e1b442da80070b0e16244a784e302d61a0439d83d10aba255c494888793f2256c34d869711ca505c4a94007800e0f2c2c78597114d001e37086f50dee1c0443487e50e86001c1e8872f0dc21b1c036858f0b2a1c7c49b89b7130a0d141b786990d3a1a8487589b9136623cc31d946a800f1d0c37a86c70e76163c2ca871f000e261243fd40f086916d6126875f0b1e264a2a8c24d0aa2263c2aa85b50b2e01b445182011f611d7e36886490b0d184e43f8e4925ce221a2aec3470741154648789750dc21bd437b8551126a26bc1a288cb21da192c3af83728aa31bd44ce824d12ea158c48786e10aa21c0443487e5104615744e1834506e6184c97049c38dee24c2340c0d901ae1a0435945518dee1bd4036806b00d215449d98f06938303ac0f491d900e525d637789a092d312bc86a494f81aa00747e1871f0796061249cd3350dfd23461a386c4849b0934468491b869a0f4c1b74611aa4208cc14982ec86d301b403580690df255e436b838e849b184448d800512ea25a44e3865d1386093433289c104760da44e285cf196645bc41e86e70fc624e48f193bb129d0da630886a906d1270e37a861093530f14967424d92d2271c32e891b0c2201b40358635275e172c4e0823b00ea)) (q (ReplayFast.packedGroup 6 0x34c068893d09cf174c37a8634838b139c0e2474d878a0bc22f8c0d1019e17c2273c4e7194117c645284028b471b4c4f4457d8c66023404583c1186a512a273c63b06f111de37980c5002601f42b8874c871b0a541948fd286f33bf40ae916885370234045829a838b023404584e7038a0a6e1fc943c838b139c0e285f10afa4d5c305860f06ca03440448013011a0094045863b22d209bc1278d7b1b1a357c6978da304320b0c1bc8d931efe0e3414d437986f21ccc6a784771b3d15f60688013011a0094045863b139227544ac8e1112d609bc46c824f124608ec8f18d5d1afa35ec8c8839d04fe495a273c1c50be2139c30789c913aa18ec77e860f0ae225f432c88d889cf034401282751b3511de0458d5f0382023c6cc84430a46009c00985550afa168c41588291022206c24784e7095212b428484771b2922e638a82f08a1f02340458524838b17c40e2850f1941213e046808b078a0ef2287c08d011618ec8b4850f0726103c292c3c30779143e769863b22d23bf439f88d50dea0344062808900260234012808b049e0cfc1758525287a143c6be8da511720a1445a4525818a034419f8013004a093c06980cf00360224013808b0c7624f4a51863502aa056c23c8c35035e3d8428789bb113d071631d88d5038a45a44ec808f011a369c6e185250cf23732292c1c5011e370c0458d650c7645a43998dfb120626fa0e2c5f1194207141c983e9081d071631d808d038a213c0458d610a4a1cfc37a80d1004a09b431d86350dae25e2292c60906ca0ddc1bc86331aa21ccc08385251b65213e31d873f11aa1bd406880c50026009442786330c6a1ccc36b833f12f24e2c127850f81120234175850f0ca6273447c829512a9143e46d850f052a22fa4bcc0d1019e009c009863b0806555c38e94a3297611dc7b089790ca6230a427c0d1004a46a20e2c63b1dfa03440128d31235202340478dad011635ac30480d1018a01fc31d8d990c660c0410d87331bda0714294884f04fe48646dd4d31811e02240ad8d3899434de44e849019a6235f41628da491ab1bd42ed8dfe8be318ec46a85f1011635a40468dab1942034406289010dea34dc39387331b9e377c1ce871d12be3f0c96c896f067a23fc1948db8a6930e746e74901811635a404789009bbf022c6b4808d1b56006c01380131b9e529c1ce895e9a6f02346d5808f1bbe37a431786790bb627622f8c63b22d2022406880c500260234012863b0be238441278d831a6e4c7619f82ea9a6f022469b808d1b560b0cab288b5050a36e22f8c6f10c1203440468025011618ec13686350dae4c742f8840ea63b0344012826d1b2e004c9a4808d1b5609ec98e91cf23894c760468dab0436022c6b480891a6e034406782c3263a0a6c1cd942091ab4d4c31e864711a94d5e4e8864111bd24062c58901137d4d4e46c80d1002600941378d9704f64d261278d82a5cb1a74972447d88fa146a99cc02d00560d62917c69d0bfd3a2e2e98e8aa23f0bcc17a911f245d4cd651092f58b2e2f6a96bc02b0a8a23362c688cd0b0d4b4e5ff8597144d3686a288f5e8caf195c6d052cf8b2e28e2482c3cd12094aa65ec8593144149e627785a50b0d49462ea802b05520d5c848926922b614cc0c184fea48302340479268a45b0aa41e2842123ff0bcc07a80aea3b30d2c08e835ea3ab13c4346518782860e228b1c0ed19e944de916863082630404098421d842e08741ae50ed98ea43ae11d8ab4a12f1b9c8ea93f6a05b1b0c1ae4ab9957240b45aa86df18ae1b743c08c5ca1271b7c36e8674a0fb066c241502d8dbe2aa462b823b16a9407e36f804b049e0884125871b0e323b7489982f0a02f1b7c6348aad04762d6280ac17f27bd2416ad38904a02708242e24d17842e098e17d826299a333442db8d168a23144423d50078ede0262644c1c7025d2aee37392d695731b7c36e8c891576193c55c4c898dbe1b7432e865319113fee3898ff9841a17227e7c7b707bd343e2a7854d1a1d3e7e37c838e9ea70d1c14a83a49e8f1a6c2ed868e9e4f3d746a58d569e4b4074796836d21313c8e2e886a70c864ce2783d1ef2a7d3c160e981cf271d3c061f494eb269e3b4c1e187432b225262774c5db1d531aa43474ea385264f1a74dd50b2ad9167e191859e9d270ca4a974c5f852a317a745c3150c7138be229857f0a0d387e086802e9c3310246fec6a51bf9383611f87809b931b6c31c822b1b91381e152915a9bff1aa43174de59b0a12cc7fc4dc986360df41364da184761e026c4c6a91aad35d634f86009a9714e49a44d2789ee3a12678c5390a6238d20efc1d903bd336637a86a90c611fee32287fa992b32549e08d88992b325413e82791fcd32567e7828320212dbe14282771b412d4638e81b2959b00b4012801f002e0f1ca5b4047808e2d42524caeb159a08ec5244a71a83e0efa4adc6e71fad0f7634d82a9077a0ee436b811507ba1a4a4a3ca71128e256a565c69d0c0d2b1e38d81b094e3066c4ad49f98336063c70c49d3a126183c80a49c78da254324e2c21f07024caa4e1c54f2b5126f601c843f0a1a4f844dcc0e500bd26de35985390e7126ce18c82ba93631bac12d891a9327442c1e987e8931326247f6906304ee40724c4c989050a09ec80349899fba09fc7e349858e86563c39c497592ea381a4b0c9611bfd) (q (ReplayFast.packedGroup 6 0x1d0437088850b82171c1e8855f1af935fe37286e3190135f60f093689af719746b5c6e5156d35a637286e30d5232026b3c08f00d60c749f44d65811e14c49a34d638e2a1c742184d61878610ca6afc1d92a3935761a795729aab1b4436c83889aa354ec3474d398e920f2c9754d378bb6175433549d380d6274a69ad1d306b934ce35386450d6d34c634f86049a5f1a940f34d2d8d2e0ac471d92829a1f1a6c154869299bf13dc94340ad815a032c8b582b4998f28fc2cb8c6e9987031c8cb855b0a35330634c86a104b93286a5a8c6e992b1a84a8f4c358dae1b3c1c3428b8d4e174414549e9863e4d2a3bdc0ef0ef520ce1e58434900b20cc40249d981ea0b3c9a149d5819609b2038c12d235601c24e9c21f127927362b18bfa9393087c99149bb862a216c179422b845609ba4d1c04b24251dee17f877a93331334311930f094926562ea8604894311142504627822a045c313462d8e5a1b6a313c6270c5a1b6a09ac135229e107a4c8c35302220e044c846298c4a18a24c8d39d0b7e0f024c1c31301c20cfc29c8f5c930309f40e5497d8f7237224bcc22d057525d62ed86890c6125be0768070892b1e5440a849492d71bd4317495fa29e04ca4acc555092925560ed813a928f087c990494386fe1b6c22581130a91124622184909283019c07c80e0927b112c98f49278a6238ba491c3a9079a45c2481c6650d3e4fba250c4c5094124061e6809f036d23f68739307290523e686984af1bdd20b64a3882c91bf101c7c948c399c633044618cde91b710f498848d98dbe48f23d8c1bd0a9e04ca069c08501a51e263c487b09187153c55c451180a61b7c28848bf80ae049a288c4470a2122d636e8fde91672ae436e88b3202e158c5b048b3a02e1b7c36e856321d922b62a7854b198d15362a68ab89153330c6868d0f1571227e29b84a6913b4d849af82f2891f1b741cc8d00801b1f649ff800d091d226e13d8fed203a09e46e5427b91360a0413d8d8091373f1c1438d90913315bc3854897a85654b2449d5090495223e0ae8190905709ec1408d8a8ee3165c4f2427f822a06120c8cc950ee2064413f8c950ee206446bf482994be292c5464771992a0a14143827b1b1d09fe13f8d7a8edb1bcca6f416f820e1dc43b687730f1e1e5c3d491b7243a05ba3e7c04d00f91d362cc8c428c1b0f44a5e45a39322158c4cc401b80361974464457da22246048854427884e2602273c9950b22260a00dc01b13450c0e044808d0e2a1c5c17940d386061d4a00dc0d3004e006c24f863b08ef15c477e43378786555a161c69b1c590afe35091268533023c0469396851755b414a94c30f9d008e31d84b5244d006e011801b134507164548e88819f38a47a681951d31006e00d80878c76066200dc1c50036033c04388930112022c31d86ef1dfa1cfca51815b118612d414c4087810e033e31d81551df9021e044808b0c7606bc0ad8efc80370714452863b05020a241438efd0516034406784030036034c062893d0112022c0aa815b035e021c44e889b1132510444b4087810e38849ba839d12950a2e39f863b1dfa1bbc14081c50036033c06980c501a224f44528089011a022ca51815502b606bc15f915b0b460a2c41442bf81a203140098025066e09240c841c58c7645a20c8c28105120a1c7e240938dbe1a7c7b34087811202340458f631c8e06440ca8f89029a3ac2011c0870126008c0e28e130c7611dc70880d301a24904359802501a209bc15f88d912d60cac6de42bf85860afc6d14379869e555a161c60d0c16408a15fc60f1bd1024e043809300450a5e046808b069e456a145d37512c2063c061c1951c55024e06880c50c760cfc7088e12810f008c0e280d1018a022c31d85d32af20954043832306760cfc34f8e1127be4fcc46f892712be08cc14591ef23c5021e049863b0186004c0128249010e23c2061c089011a1a7c1789373079a030c0ccc39522d1030e044808b11be25bc459832b1a6606646b14093a48203140448013011a18ec03e847724ca276446f898d01260a6c4af80c311fe1a7c17883cd0b3222ca061c08d064e0a5481d409381a2031419d937b067d008e4529371038a18ec0118093052e030a14cce2312e90a5e2f8829701a2009413a80c5002601f412483e90bf2237c1cc89888187071401180930be2030c14bc089011a1a7c3a640c38026009431d8249010e23fc47e88b50e7e1bbca51864d11d5024e0e280d1004a18ec13684e6810f0224046807f920201fc69682bf1a6501fe16082c31afd008e0e29241011e022403f808d011618ec4528379115a223c4a189d912de22fc2be802312be227c1e98d671b5234d46e88db71aaa0a5c14a829901d2148c22181c1020e021c06191af09ca1e4404981708afb4904068808d01160ef42be871d105522fe4b7894301a20234012808b13aa09d445f895f07820ef436c83c71bc622cc2c989be917f227c1e9860f1b2522b60e280d1004a18ec37788ad0ba650da456ced32482034c06886b2913f02340458dab269235a2415cdf127e520a644988ad0c9a227a1bcc63b06f222944b788df12861b7c31d84051056257c1e988289057006c06780d3018a034449e808d01160f0442783990db21b4c4a089889053101400d80cf01a60314068893d0c7620a44ea839913a520a6062801b019e) (ReplayFast.packedGroup 6 0x2a6418e8c891f66055c8524c898c123b7c87b90c721fe153c6448eaf8a5612520c1d38f09a2131c254804b11b2087c03383651dbe43dc871854f0262093c3ca84670bfa11ac40a841f21de023c72891a903061a2c43d81e71d5e09ba069c1c701a52646047853309fe46a44c8505188ce022c71d81172a811f660de938f09a2131c10f8edf21ee438c080854f274a0c5442d826d20a2422417b831d010a03bc3ec852b21fd4e9625484c721c6134487b854f271e3b7c4e18795102a107c87781e10252012c0339397843e39441a9844711b2093c0b185f508d60dec0c1868b0db6079c2a39400a71f0544856537f88d6093a9bdc2bd12394de671d824ea6ef012c12753758a9e04d29b3c04b24794d5e2e481d30b814d4e38e871507f251c49bb87369e471b8c7914f559a1e14cc8484eed80a2093a772c0dd09fd26e610680fc853b086c180829c8bc71a6c2f182a70d1d238e47181c1037a071c7aa48e391c606ec0e18eec91c7238c772405f80be26e401a8e0aa6970f14154913484bf097c1e0499180d600bc137826d0a8e4c5a345c5332a764e4c2a386288a0b199443d4183811e0c549b086f92a6e1a2c7f885051322060c9a4c547023139060468e40a58f075c1d9827e9ed70fa4786c3c30771387e7b592c72955018e03080631e1927564ea807c8093019c0248e1ea68f16645145343824606ba99bc04d08f547be33891eea64743e435a9084a63f16942c5530f8a5635da6a5c7371a961ce2983c71529254c163a183e9106534ae350851e8c8308ec695864128b54bae2d38d72a463169c91852e38a664e4a96bc6f70b4e221295bc2a704614a866ca863883c705ac0f1529b93ba11ac33949b187a646244d8528383b2062293ec6e7232949ce3548e34a47703dc91d52578cae2a12913c6e30c961bfa90ec66527e5406e7f5906104ee406a0f1c1e3081548662358994a42f192c542520f8732058a906c53309fd481e0e882eea40b09bc9b0830f05d50076008801d00ce48127b9d57729c1355637d839892cf3dcc1ce903c8637355418d8966a40b049c0b251ef900a42c245fd167117d233e1e988cea35f193c3c04f9b9f361ad47df51ab868e4f5a8d4c6d706a653828c0c605098a18028b4c2f90f5d384e2ed8e129fa337347e849598a522562279c4f325ad0f761e283dc96df0a0c5b750cd8052433288cc3cb2231409636a9024a2b71a7497142ab8bce0aaa80bc0db202d356e2918d5aa0271d248094571872a15c21d0c5b3074133662ed8cd8937300cc4dc4ffb8ada3fea6ccc7411b31453e34b9282a2970fecacb5127878e4a6a884c3c92b15433600a914aa063070c90b50258a8a550a80bc3f12a0540161e1946c830316bc0c04d5f8e924c1220ec5831abd1046208841d0e3d3ff62c1914491b712b446d49678da2259a47ccffd11f212cc2558dd89ffb437c86684b91bc13f7e34e846b0a2d3f4e26993e484e70c6c13941ab8b1a06ac28d4fd184ba3f1e350938c9f271b6436894890b023c227c5c205087110c63a184309f131bc48de93ad27e60c746f84f8589c2483426f4d7b879635ea7c0c26904613d8e1018f4d8ade221a758c9870275380e70186fc9d334cdc37f4e898406171a723c6a125b138be1e988cf031e41a2716c3ff272138ae05191f884eb09d488483b89c5308fc7e54e238d3a13cc234851c9c43388407085af130938862d686ab2515384e3548e350d2a1a6c75b4dff80ae11e2228d33908a137e632395249bdb0fa46f4c6a91da509d618d82749b9f0cac831443188621ce26e6c699271915866e68dcf0ac218ec57d86690cce2c345288b0f0b9a1af442b88371b5e2b426efc59713e9265634b89949ba30d344314dcf8abe53b457793cd1b9b500c58945618ac22c1a6e1c23f106e46446ddd02d0bd936de66f86d5105d294e11d8a52986b30d43184db38ac622326d6c16b1ea536ae8408ffd04ee40926d4c5830a3536960de81ea9b4706f490740ad8baa337c34e89951d3a088402882d50159367e31087f49b331bd42d486af0e6910c63a184330862352c39b4d9588a2127a6c9c31b24f906a60de81a89b2300a401694cb25ca11e2079c0f30165363e3a48fc29af70e449b349a3859a268a6b9c6f50e710bbe1778738809f06cc02781b09ae3015402881b49adf0a54a554d6b8d364d42440c10b030d2016440880498ff1a649f547f78d8e1fda63ecc7d18fe35cc13c8f8a98ff0a0c13b8d7098fb3e146b7827d1f0131261da87b890571a6c15483c505e50a1e1439031200a09e46fc42879056368c1438fd08e2319747eb832b240d15c62b886f30e210a3e32e8fd7240a0a3a4d3c5d30cca531a4d2c6e518fa0e8662486e50dce1b0437087410e6a1cdc5d389a5134e16a42d583d107fe0fe41f78be5181235ac6bd8c7f065610243fe87eb073e0e8414981e719060a5458a92f71482064c0cb918316c535ee3728d6b0cae2d8a6b4c3cd036131263728d691af635fc6248c7c9b171a8417582f5078a49cc28d4d7d8a3e146c22385069a7308349504c499afa1d0435786b10dca1b9c5d389a5134e30241f78f5d0b5603841c882111a7210bc2198a4101ea1c7495b851b1891097e12f83b8989316646244d7d8e821abc35886a50dca35f42d589a5134e03846c58d8d8abe3fe26c5c7031b0321c43ae86b69afb)))) (q (q (ReplayFast.packedGroup 6 0x236435a84a91e32010c8aa8f1b017610f440787a108c10a3e601879b051e1a9c608479b8d4e2a42147c6e3051d18fe7a58ef31e663c842038c03242e301a291d57d11450e0e0b9826c83df14240c6878a80cb019429591c682e7148c54c86f7070607bc10f852304de037c06d80d12a76552c9b08a99072e2664006804b11b2019c124824f0d3e17cc31f817304520e9c0b741738b66037c06d80d106ca019c18d83890b6254dc2ba95470e6e115c7978717083a0bc43c5818d1e263bac0e18f7f073a1fc43cc81728c7f087c291954b2a761cf21c1c21f0a4609bc06f80db01a254ecaa58a9900962364033838306fe04dc12792dd0c7d1a2e29e8bfc83df087c291826f01be036c068953b2a962a6402588d900ce093c2f981ef07060dfc31fc3a70c4f1cf40b7c16f0b6107be2918a99043e09bc17b83652a960e5c3138f1d0c7e3cbc07781ee8c7f101c79746279e52055c77745f5808611820f7c1bf03de3f3c3d54523809604ba24acff105e112463a095a0874f1b6c16ac54705a90dae1018d6885ab1514017426d801a087c0cac04b049e174c45141838936189c017412f843e46d205dcf211e36236c78c403ba5623b0a006c4d30306006c025821f00ce04bc0068a992a9615c449f84671c7654dc01d8157029606541c4403b843e019c26981830036003454c85712a760e5c49f8e3b01fe012caa5826f01be4d843ec8365025e134426384a90076238c05d416f8e821cda05dcf9b264602ec0b7844326ea20420b7d0f10d6a420205dd0790d6a439201dc10b20a5003610f806709a6060c00d93671c7611ac136878b0246012c268807b025e05bc26381e9001a46e41b5400d843e019c269818300364d9c71d816f0096119ca9b846b04da1e2c091812f001a02ec0c686f9098e07a412482d501fe09ac2fe899106ca1824254838902ae238c096878d0f2a1e6440a83a711ae3ec401d8ed4874f3dec860927b20990dae1b5816284db134c0b7936700ce060c00d807b025e1be402584c703d2119ca9b826d02ae0e241b5c6af13d109b6136804b043e019c2698183003604bc0b786f9098e07a49b38467049209ac2fe862511b241440249001074e46e417886a9273d09b6269816f26ce019c10f84d10306006c03d812f0df2012c26381e908ce54dc124846b0c4a236438b83cd0792012413681570b924f7205dc12f01763a1a136c38902c645042e081d1042507a610f887b049d05be10f9377043e09b418e84c709a605ba0cac4d3001a560a097c4d30306006c263821f0096019c097826d15320c7491e816f8bea25aa097c24f026e38ea05dc21f09a6046c00680bb025e05bc025937f1dd63c7479788e31dde3aec081818f080e03bc02382d503d23c4c3d2879924f505be09f81571e5104be4e2836a8177134c08d800d0306006c26384a9043e012c03380f926be216c18789a3247e0b8476f8609049e21ec15e846708d638ec4c880ff026e3cf47758f391e26385429181950922203c3cc876f24f63d5c7978eef03a2260a01dc0670096087c263800d26fe01ec30484d109520784471803b02de06bc7128495025e18fc05d81e91d8a1a2cad489e71cce41ac3c68325291d18fe08084a9043e216c187923f05c20d9412782bd08ce21ec95889911cda4dd47384495801a38940f084d1098e012c0338ebb1dd63ce470a8f2f10b6268c081806501ce4e5c789863f0a463cf20b7c04b001a078410f937f008e1e2c17381b0825f078447187a702de1e3c863812e817702ec07790790a9e12544e1468b8202012c268800d00f600ec0f088e30c12131c25484071d8a3dc483c8eaf0f361a2c1e98135210105be08087a70f4a1e3c3cc883f13860d947bc831524f6411a01dc1e111c6431479f8f7d0202063c01d8e731dbe421420380ef03d21e9c3d2878f0f3220fc93d8365062a413a01dc18f043e039c01d8c8902de025c20382bd247e4212762d0c70a9e101c83c4ebb843e3bac78e8e151dde06ec64484071e5e0dae8dc8f28801b12a40c1836b1e863a1c2638ed509a23b6c2a790a50096236410f806721de0c5442d826d233e3aec76282f7063a3b2c0428ee1038e14ac00680ef1d4e055c76450ef849e17d482850a5843e2a64aa5953b06ca3b2c77081c70c16422e295849502650dae10f80670306006c025824f1c76045408b85f506d63d0c26884c7095223648458157214a0d94828936104de54ec06f87d91e5242a4851854f02621e5440a841f214d431e797854f2175429610f818310b609b418e90af0d6a417a845c21f02c61b6c1bd885b04da0c747cd4a5d94ba0ca4549436b923a07847a1818300361344025806706d6414e46c821f049e058c2fa85fd235238ec1bd94a086d73d0c0c184d1098e12a410f831510b609b454c82f7063a18247a38eaf0d6a3d1482990f921ca0404042854f06d614a429190fd21e2111c7fe4eaf9e3a421483c908b1386153c75748119e723c4c78e8f2f1e8a01949888085037e14ac408877a9e87060c00d821f0096019c8634183830642947a150c782224de2852c14521593b7e16f923e9913063c01d9249023d1f66223846b03ce1402345c4470096019c10f8e51011e236418e8df12a6e1a2c2359366874f216c07c923f05ba0c3c43c8391200227141d34183a71e134426384a9043e1f640c1826d233e) (ReplayFast.packedGroup 6 0x4ce2af80cd019203141a783a710ee170c1fc816e817b2474025800d00fa032c9ac821f13aa07a41b2923b1dba0af41148213017a030687c8fbf1cf2054c9588ee0817b030405e83650a9e04cc3ca881527364c8486b42138452012c006807d01964d6410f89d503d202f4304836522660bfc109854f211612ac4e49070842708a4025800d043e275415e8365226648ec76e82f90096003403e80c5043e019c065935913aa07a4109861b0df223646e4837d074e0b5c16980cd22663b7412785fb0a3e554c1fc80fe85f30bfc1858e571f2e41b495881531d7d08a611482ff001a44cc78e82ff0616003489989c520d508a6006913304523c840a2906484530bf47a289c5028a426a109c2bd0096003403e80cb26b2087c4ea8365226648ec76e8f4704260be4114831b028a051c85942f985f20c1417f8f911c9a40f495881531d710be619682f920ae394c7ca815325623af2196d08f1cbe3e740a992b11d8d0c6e006913304520c6a109c04b001a01f406593590c36087c4ea86f90c120334062913311b2019c109822905ee0c6e78b82f91e410bde2af804b001a01f406593590c36087c4ea86f9019a0324062923b11b2019c4e2837f049e0e9c331826d82de170c43b4229801a44cc185830505fe3c3c4e290348427030405e83650a9e04cc3ca8815092e10ec2219537074e141c8788305209907be0f7907f060a40e20f7c2f905fe412a05dc0bb1b91071e0e4855512be25620d2c1bd038e3e920bac10b0b0604d2041c083238105ce04786db08a60122097c6db008715fc2989552801b04c40218151043e012c006812f2a7642ba09acd5d04be062a07fc68d09290036098804b043e46d400640bb8116445c1d38880801b012c10f80bb025204c454c954b00860544abe814b072e03fc4cc826f0636037c06d80d106ca4d84352800d0952236437b873d009205bc22b85750b0604a4471905f1eea01840418107236e1e343ca878f0f3220540ba81730a5604d43bd8fb882e7411c1ce90ba826b0184295854f24ea1dec7d441318086054405d8129001a087c1368a992a96148a096c65d1b9d03fe0a9804281a7439424990d6808702ec094800d043e05cc54c826f2a96032c021929502ba148a021c1310176087c025800d02e60e5c54c954b2a7609bc9c880d321924d8438a82490e2e0bc412785e705ee0d942548383008615c476b4043838e0404096878d0f261e843c287b707be010c83b84072142055c7d7404380864cc40f7846281a705cc10f954b072e03fc83580ff01a600340b98a99043e552c05d8129026a148c4cc90ba826b03fc069821f02e62a64aa5953b009609bc37b873d049e037c06d80d111b2019c114816f02620e9c35a85f3217d03fe069821f02e64d8454c954b2a76012c13780bb02521bdc39e824f03ce037c06d80d111b2019c09a81a502ae08a4196813106ca05bc1d386b50be64b7482490dd1f6603fc23041a581a6087c0b9839726c22a64aa5953b27221c54025826f019602ec09482490e2e0bc4006874106f6036c1b2852302c62664109818d034a3de476a9031208d04d605d80d3043e05cc1cb8a992a9604a400681350a46266482d413582e62a6410f954b2a761bdc39e9361009609bc12781e701a202ec09488d900ce08a419680d3043e05cc1cb93612a9654ec025826f01963b4c12781e702690cb649386db0bae4b747fe8118826b41e4840903b10ca19e48448c770c8631ea098c1731532012c10f826f0196037caa580bb0252003446c8865091a148a069c21f02e60e5c9b08a992a9654ec9c88715009609bc06580bb0dee092438b82f1001a1d0439e837b049e037c06d80d106ca019c23f816f05aa034c09891b7026a071c09680ff02024b740178e970b06115a09acecd1eee20fc7d381a5042504c600680bb043e05cc1cb936104de552c54c83650096093c1bd953b0dee1cf49c8871504921c5c17880db01be05bc06985750bce12a43c6879910361e8409890b91d9a410c21e8101008613ac22f90c30a12160c3c58f77031a07040b841318f2a20543c987b70f1a206c00680bb043e05cc1cb936104de552c54c83650096093c1bd953b0dee1cf403380d101b6037c0b780d305aa15d417b81c707be0f8409888db026a40f44b384eb0b06420a09ac17315321bdc025821f049e101c854804b11b2055c114925f1f8104c68398407213e055c7d540d38a56179c254854f01a604c421e9275101e204c3d0914d0bea04cc0e38ebe8263419c7609037038e040409881350f2641bc3db85831efe3dba069c54f0a561e6c7689045216e0404069832f065a2a1a3cdc54f0bce12a421e9275101e204c3d0914d0bea04cc0e38eca8c7f0f141dc45718a9e18fc2b890d68c7f04c409981c71d9d15c621e878d0f4217d4770446181de149c0694383aa7643e21bdc21f02e654ec6ab8a98851f10f40324173843e012c8da826c8177003410f81730176065410f804b00ce2a641378137049e034496e88a2817705cc006821f07062a64aa580bb02a2148a05dc17307062a642b8821f2a76552c1cb800d009608cc12a806f049e453c2918157072218fc147837b01763a0474184071cfd0dee7788f31080e3c7a05dc00d02e60e0c10f8397153215c4025824f2a96148c1c888a30daa54ec0ab863f045209bc1bd85e701be)) (q (ReplayFast.packedGroup 6 0x25ec913886b2322478c9dd894485ef001437c93af0cae25da13dc63b12c600740f78907072a4d3400288c10ce60cac37c822906ba1f8c43a91e90dfd08a6035806906861b04ab841ef84f600140f7897f118224b406b80c700d6019c11482f7067e064217bc005125a08a448383451182004400f8233049e4fdc47a87db12f61f94375825b06de0f44377873f269e2264a594229920e001446089630022007c31d8973045208cc12793f711ea1f844bd87c106564412114c01d0e120014460896301ae031c036806b00d20cfc19582f7047625dc47a822912f50bde03580691df249641b68fc485af1a9c74c427b803a355413d85f9134109ee9d4827a851f0d1493e427b83de09ec06b80c700d6243c4d085f903920cfc463899b27664ec213dc9630656231a136c3cd01561a8417a422984b63c0c805854f201d084e3a094fc83df355400ec96303de0074126898f1b6621ac8c886e500ea01a4033821302be046c48788ab121a25249dd893084270784487824d131e36cc43a880300ea01ac033840d00020c8c10989311a7e08cc2da401d92e215b400e421380d601a4033838507160f441a1840b0fbe4da43ff823304f621b444688ca803b01a4033801d02cd07be9e189a0839b0734795401d840600720f4c6a70d6d072639f86ef0cce528a0e3c06d00d607162ed81c18d524f9a0d2c2831b3906562e6863d0bd505ce102946282c7015ca7141338d360aa497883bd0d9a1b5c38f8729212104069539447261903fe36d83b71251034e37286e71269033eac78430818337cc4b490e2817b1b8c3738a74817711ac9174083822e5332040cdf910121ae203ec5d9043e1802032d403161501860e280cf0336063c70b40498092193c433404990a6219c3298a9c801b11e423a869d27e50026025821f001a01f406580cd26b200244cc9253032900ee25690de80130034025807d0012032c9ac8621043e27540cc804b043e236400689d500fa032c9ac80090c42065437c80610466019401d928f06862d1c6128a950cba480201dc06500ce012c10f88d9001a275403e80c501964d6400486252266093c31081950df200ec2fe8249057a01841b2923b1dba11a4a9b802f009255041d39303022e020c0ae8081084e278c32e8a2a81070e240b187330ae6146ca8d86890b8e1c5c89a406580ca019c025821f11b200344ea807d018a032c9ac80090c4a18840ca86f90076092415e806106ca48ec76e815106ea057449e86db251e045c98184270102197c32d89ea81033d247e08e7b25623b8a032c21f001a3b74025807d01964d6400482490c42065403388d913aa031437c8625007648ec03282bd06ca3e8479492b11cc1019603081ef1d910186006804b00fa002406593590c4a188410f89d50df2031491d88d900ce157c03083a706ea44ecac6887680c3019c025821f11b200344ea807d018a157c06593590df2002431280cd0c4248ec0ca803b049e17f412480c91dba018422586db00924bcc0b1839510ee170c46a91f880c3157c1ba834f06a644ec0b1888325ee21da01dc37f074e250a004c21f009600344ea807d01964d6491d8edd11b2019c0f4861b0076251c05e82f700c2031437c860906ca038c06680c900123bbc7d48e371f7e153c21e84ab010214ac0e380651a823eec0d28f59010637244c381330f71002606286f90c120d9407180cd0192030405d8083130e04cc07f854f0f621e5440a80d30a56002481040d3a1ae12ac06940ff8c123d1470a8f35010212ac14781bf03763cbc4be8eea8177157c2e180bb0a9614a461389ab0956408479a40c186ca16cc2db808301773d0487e8e750a9e14ac04090208107157c041406180ce012c10f88d9001a275403e80c5017a157c065935903d21be430d80cd019248ec7d880610b6616dc87080838b620e9c43b837510dd0186025800d00fa439491d8fb1226641e40659359043e27540f480bd05ee3ce42af861b0df20d9407180cd01920184296852721c2436c0b990bb02de101c2c188a7020e3de2030c0670096003403e80cb26b2087c4ea81e9017a0bdc79c923b1f6206f476e8e6d0102018401d861b0df20d94071913311b240843bb875301061e8c0808f7903d6507476a818d1d8a05441be80ba817b030405e804b001a087c4ea836524763b7473690df1f62054c76a937b2561030605e804b001a3b7410f89d506ca48ec10980c102ba3ee47398edb04920af495840c1801a3b74730804b001a01f40659359043e27540f488d92476038c1b286f90c3600ec05e8213010203047538fbf020214ac3a981c1039206947ac80ff1f750306040800d2476087c02589d506ca01f40718edd045214ac9bd80c0845306f43a981011d91084e0a881ef82a642a207fcdc918921ee41d59470817b03fc0ae80bd1e5103fe79f80bd828a051c854403b8096003410f89d506ca44cc91d8edd017a247415e80ff007608a44e28147217a0bf483d403b80760bfc73790e91f6a4ac40a98ed6807741ec7cc8e5902a600ea07fc00d226602f40f7804b00fa032c9ac8067018a087c4ea81e90c36247416b82d30df20334064923b1dba23642af923d0cc604cc7f880ff02e6084ca9b84fd0c4d08a679d82ff1e35084e2af83a704d905ce10f804b001a275403e80cb26b21be491d88d9138a46e41be817302c5) (q (ReplayFast.packedGroup 6 0xc8c71f45eb841e56322cdc34d119e0f4c718918b0816041c0c981710f2e166a2dbc55f06d916d600086f51b3226122cfc0010dde169c9a78d5f07e62614a56931f1bea4a5a2bfc0dd24b515c611d85cd068a509c8d84553857626cc18b87368a47176cac444438886149c2918bc5183e2d1c60d852b15f6154c5da8c1c8aa7154c2c98a288aa708fc1a383cb25da154461182951c1e1f4c3f6956d24ba0c8c719455187961a022a5cbb5185114b634c8ea88a571a849a845238a4e1cfc36e844318362f1460f8beb168e0d1c2c98a29057e2bec11f91e30fc20ec411f8fcb18424f5c61186990d52148a294c69924e5149e2758c1e8a471f5441091070bda0a4c2e5868e89d730945a38657152912b635080ab05e5125e3ae859f0d711256000843107e6033cad38f8a8927000437a874125323664442831f24b5123646a8cd9225a384a231c6d12aa6010c94244618bb61aa434a4457a68e304a221cc130b22306a099c3c5026510f615494531a1d0ed621e83b5105d10f634c84f70e661a4221dd2e91a4e1b541d6439d80021a5c9c692410baa470c1ce80ac884f215ca6d43ad89ee337c48b858a873b337c23882b1075a0e9a1cbc00105aa184c01743838b4e1b5436785870d0a0da21bdc6db06df00048fe436d8b4e5092001c6a900050da62d3931a86bf0fec3568736849b0a4c69741f18ebe52220f6c6a91f05036627b869925d2162c89285470309035e1f7841881ab169cacf40d38d361c7a063c3c7079a2b9205fc6f51ae61cd41e886a5073e1b0c33e40758bb61aa434787151f0501c62d38bee80db0ddc18a406b81da01c2034c0fb20190016134870e800300149e5800080cf17443fd4021806e368a00fc64f1c19000600088c6803b1d241e591cc800325c41af824d00021542008c27719310006002820113420dbc002835f0e8600040089489003a036406a815527c5007600f807500390046002835f0e86007c1b7800106da0f2c0c680d300ea1c0443588710fd61d7400e815525a206dc0b580d7017e02ac4a88011082a1cdc352806c80230044010847b00d6019c63e81ed00d6019c0c8835f049a12a4336860900d2031c2ca890a818f08ec2ae895280d3019c0348368817f00141e581b70e86007c0c684a9018e01ac0338011016207c420a819118fa0da40f684cf06f61c7c34e866d116e1824034cd85000a101403480eb006a270447780bf1aee3bea1bdc06b00ce1b7c45b8c9719ae09f466d41f1800a1d0c43f40d7800a0f2c0db87430002035c06383d10e6e10d4352833b00db0c8c00283cb00da019c010801105ca02ac38f86df08f651e426d401d800a0f2c0c684a901ae031c1bd801d0e3e0f4421a833b0d3e0afca04401f8022007c0f88248803b0014202806b00d200741c18fcd1e163e3c01b88ee803b00140338dd51b0e105400e8dbe870709e413e8ff3082a3f921bdc06b00ce004400f92ad194a33b413c8ce286df00143a1836d079601ac03480670022007c0b384192932157c1e889a106de1c7c9568cdd193a09e4674436f800a0f2c21c940f05ca06cc0b58931222221ac3f5890f0aba25221b6c553000907b6035806703da0db46a282771a8d0db613c82831d6507c600283c90022007c956894c83db01ac0338eab1a8609f475640b783e202dc0f6436980da01ac03384e91f9236e413b8d8286bf0014197c749041e48e2196c48920450c6e13c8f0285f305ac46742f78d4e536a16bc3c7282107be32182d6838f0f4c5f3910a800b0014463401d80d6019c14182771b39001600f8011003a07bc002824f038e0e5406b80c700d6019c19f866d032100160f786f7000908a63a085c8800b00740f783951342231c00282f70c76071c0f7896300d601a403382f912420cac114831b10d621d44019087081207841e8838f0dae46441af832d0236133c0b0432d86ba520c1198d3111f50c6e37f86e5135d0be646389630dc60bdc31d832b12710b5e37182d685ef231c00e81ef072a26840f7806b00d20bdc1e8838f06861b5c487831b04660d743f18875244e0be218dc06b00ce06446ba956285f3071c4ce42f792c6071c17b8921244e21d440184090656258a17bc9630656258c20487fd2322258c0f780d7018e01ac033865d067e3704808822904f20d720e3c00503de1be40e38665275d071e00e81ef038e0e544b182f7139e234c32e832b0eb61b944d642f792c6231c19588c7003a07bc0e3839512c60bdc492823b08121ff441b9191205a36ba17bc06b00ce035c063833f003e004412788c7032218ec4b188c7038e195c5fb8912838f07bc37c801d072a01b4035806907a23e7c1b486d70c7618e435281c711ba232c372827b9b021bfa0e3c963065601ac0f786f900da01a41e88f9f0dae18e435283690c7600741ca81c7124a09ec48941c780d607bc37c806d00d20f447cf86d70c721a9400e800506d2199431d8395038e0bdc4eb865713950bde35c8857106e47744e789ad04f71b9474c4005803a07bc1ca800512c601b4035934d1182241c13d823b12ee0bdc31d82f90df2174c31c832b0d4a47a474c42f9803a07bc1ca934d000a2304483827b0ce60bde002823b12ee08dc474869f0466258c035806900ce2dbc6ba93f30dae1b3c4bd838f0c961b8ca2e427b803a07bc4838395269a0014460827b05ee) (ReplayFast.packedGroup 6 0x4d64b586df0ba6006c03589a70c76533c23387ed0f2a4fcc34e871d0e2a35d44ee86f70e7204d42a4913f06ef045ca7281dd8cba2f0a09ac6f7003618ec1d3858128ea2712035c96b0c76533c9f9869d0ba635d44ee86f70dbe006ca65806b07fe10041fc82b5149a07746cc80e1041a06e41be8135009a4a3a0dcc5d3275a1114a40413586ee0e041be95a502bd01ae4b5863b27e61a74a6794cb0e3a1c542e98d7513ba1bdc00d95a10e6e0ad43579471149a24c419c81dd00d63e1c2e4815d17ce3f54142903280d7006c4b5863b27e61c742e98d7513ba1a74a6794cb0e2a568415a89310dee1ce4a388a4d03ba169c19c87370d5e459c0dc80e1041a04d403585c891bf410c46f903c80d718ec9f9869d0e3a174c6ba94cf0dbe0d9495e93ad01fa02d44a192d111c63c447ea90331ed201ac6d341dd8df62a0c2b9904e83730d9437d81b90b5607740ec8a830ae63c547b68db11fb640f4035c10700d52fbe502859716b129be32e8a6e976b1bdc41a8737063a0e3a54dc65d1769284e34e8a1292e7048c4b94a778e92448a4f1c9e318d5293632d865d149a2a6c14a8a7697cf196c54a4bc98cb6115a5e1ca9f0b3227921bfc65b06fd20fe34f883e94df190c5374bb58c862a3a5c4c0cb25752e16137830f05d92dbe32e86431561210e32d8842950719744d74603874e51ea098c1310c050dfe32e8a8282cb0dd41bf81649697196ca624ae58ba61be403e80050a6e4eb254ed3611aa12a465eb856317b52a1e2638009275927364e68bfe945704340b24a13803618ec30384690f1927c637b84010b561ce24f4c00909b9279e2c78c6293c71654621499b93360b5a4ebc599188102c600a80b093ab07d41e58179009f013c058892e939f0f2c0db49cba8aa29a24e4c053036d27162ef89c384d200148908230826304c426d49c182b6050c1c549af9552158c55649ad87fe03824d5c377070205924d1c6330c6214d4ad142f185da3bb417849a18b2228d24b5c64f12d5219643280e0933b3664248892c93374b549df49919eba14e46ab40d78722035a4c7c20d0ff524b62b6874126ae24b24c2c3e31ac1260e37c8311062630d24bfc3532b0925f62b686248b4b16946fa497b87f20b5a4bbc2692af125ce0be934892e314e43f8493187de24c21f6c3ed01c125ae32e8aae92d30f1493f49678b2e2d2a4b1cc310b2a30524afc9f10b262bf227ec4fd0d1925661e68953815606ca4a6cbc90b2a2f0a4a4c1931575251e3a482091065247e3a4891e927b24f451449458b22304a49ec593183506a601b81a88887110c71a422d845a0ae20eac1d5071d21261e88848926b0a545af49318dee0e442184835936e1cda405c83510165482496cff901c1249e37a86370db524965098597171124865098593170d247638b8736922f1bd4354873c922705dc3d5490f8dee4d4a485c34728d5106e3a1841b1081241e07e87a2920b3984853850d213923ee1f785f10f4500e60de8039138123d639b8313086923a62d586b30e75237639c913d0e6d236e0c5892e91a716a42d588cb87e21e4a463d3f7121a08cc460c11b114d22de14a86a729564aaca6d449187fe1242294c4f70a51229e981943b04d9228e191826c911b05a40b281f30275222e8d78883932e2d7a440c3cd0156549a256c3cd09590cf619e831106261cf243fd24505d9206e99c8d948a4f1b5436c92a087631a941958e988357149c1d881ab07d2143c40d8393183e2d1c54a8b850ca608ec1a28fcb2a2e30846f68c2290cf0fa43a1948929fe1cda432c2110b911a1e76c818706ae1a1a0f8c5a703e102ce07a80b28003000472040cf8002033a1d3c001074d060e000818285ab000416a48418002352a41fc0011ee520c600091a890370004780481580023882218c0010861204e0008d2c902300046b2480f80023642404c00124b518de00086368ab700042ad47ff8002260a3fdc00113d11fc600089048fdb0004aa047df80024b723ecc0011e4d1ec600094b68f570004ad347a38002563a3cdc0012b291e66000912683ff00040ff4797800239421f2c00107c91e5600095368f27000497b478f8002527a3c6c00125c91e160008e3a8ef70004997477780024cea3a9c0011eb51c3e00092c283ef00040fb46eb80024502070c00101c100be000802e89d7212c42043b189d630741d881ab0a4e1b743a944eb983e1bac51484eb0ade164c1b68c1a8dd72fac29381ab078e4bb460f8b470dd6222c3878afb170a08fc194834524b23f2c1e88de918411bae3a086dd0b3e304c2c886eb183507960f293248ebf079484347538e7e3f44a62470f87f251c43418ed28dd7169c74294ad27e91a161b790908c97169c9744625800220c2308c4f51bfd167e7238dcd055514ee308883c8a57169c40f93b90b15110e8a3863883572f1422185270c96307c0d5859f183a0ec42958afb0aa2308c14a8b47068e08fc70787d3297e2a520d5cc1f0c96149c5e284430c4a30740d583b18b2e28a20d5cbeb0e7e1b7415f8afb065206ac6118b47047e0ec474d41ab857e2bec27b8699238649cc60c8c21168e0d1c11f86850a7606aa2cfcca90b3d1a162e686e9234d1896293862508851a0694b858a8c97149c22194c50c4b15bc1b6457f800215fa30dc6a122a5184e3a085a71d1117d620485f38526)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4fdc48682330082385c12e8da3177e497496683db020604842c78783a4c21e0a70bc26d06461af26f0cc031bf22a126e9cbf31ba62faa605d44f16bd2cf65cf8b2715e3195c53947ad8c062c0a3a8cde11675150e59e8af1295e302a007c6e70dfe21ac8c8890d212e010443487e5068a0dcc42585cf25924cf411a8e1710c647642cc859308821d4400785430f5a159422e4e1780821bfc435884b0b9e4b2499e823510c604142209221266138566398ab31c1f08ec9fb4d518d4a35426f6c19d210d37a637393f70eb609dca5e4de1a8de2a126ead3031b9f09b403484ac9b9319cc8584dc185e64c9c17a4dbf8da222126d9d3e50f2e32526d8c6e70dfa21ac41b8cb304762a126d6cdad151a2bd4a378b429b5b32cc525ca4b105208e45674da7988a16546364da3977e0a5457747cd961e43445ef4579a7fa0c1602292c90b9e1b9c1a2890d046a4b841b98441020a1d543a887cd0a8615dc2bc8465258a233c18292089b3b31142c88c649b23383456f46178ba20bdc3538afb0c2e2c1a42ad5110b9e3684119845910a917ce79185f303dd361e0ce93249b0b32a40b34983861e260a6c0c74126ad23ee1f488fa82e70f240b9480f804a203a3c6c37f0f192e163698b84800b177c002443d878a10f26bbc02b219927c63a089f086ff175c1bf4cc38142330a44cc7451131359606d914a9ac3198c7c44813811a204a407c017101d223e44789889abb1a6c91647b18d2e54f22b3c56716251ba6a5287b080cf1ba40334d558b9e3d7c6598dd308b208cc42a8b4c9aa30f441094855895a21549524d4b8e8232722b3cafb0ace2c2a6a3d3d3146d351634e86009a871b442934b858db22e1440f4d4188964e02697c6af019d34b622d8bce9a5728cc2c98c529a4f2e6c2c98a1699d3327437f4a1d943a164c5d84c9d90ea200c438875d06523864a6d4c9997b2163c5ed4c69a9ce31a23bbc3fd07f61dda345c68b17f532263a085a72b1a481c4424c7d87d220d2319c2092af6042c49740838db60434041450397462c9c56f8f5316e904c62e98503026214cc31945818b0225aa5c8c7411b321bd42d393f50a5605e41774b6fa0d20f445c849d58dea0e9a4aac0c913a9160632e858112aa2dbc9328a6a98871bd46214a6394c6164453449558b022dbc932865d0ada2a7c2c8836d1555059e2d384928213059c084895498933b6436d4c438d6218c2620c74923e92e765ce8563173126864d085990b2630f261acc6b0b2e28ea618ca050b322d325ddca3d0b3231124d0c9a114592eae37286e7175505a691a88d6821305a4084816693f31b9c3718bba92c3137c270849b08f5030e4b089f901863d3a614cc410b223182613cb9f18e62c348688c00983b546463449d793ae28e23a6c74d14753066a488b58982b2e742ca8b8e98272e742cb8a1698232e3c2cc8a1697ef4b3c6344be78ee22ab25e4caf90b222bf25c2c5a717092e463a092ea915722ac380811b10d606c43f58dac970b4b1c442468783b21a1a011c0231ec237825a5cdc5096a428a572c5990b262e4254dc6df0d3a4932541cb9b0b222e3a530c565155129362b28c56938b0a542be414f829e055421948d5a28a1cd2301c591161117f61e689508a0f16a40704381913e49b439a437f88d248ba0eec7330b8d060e0f392690d5613fa05ad361170901ae4b5806b06fe060c42186df0dee2f2411980b507a229bc1f78a9b07022714173874112a20f340ee438186da56342af943285cf1a7c36f846b249a0b9c695418386fe2f2405a83f908020ffc03586f712d61b7c00d863b0ba6366407083810d3e55dc0c1850724ca20c41d385fc8a0f18ec2e9869f0bfe55dc00d80e10dbe06e41be844b074e4a3c28392ee87031bdc31d91990492271410f85a71a7252021bfcb6f12d60dfc53092651499060e31d869f0ba617fcabb83f90dee1b7c00d927311aa33642ad914703060e041be810d24ca4d24246437f92d6174c31d8ae52aee1a7c5e486f70dbe006c1bf92651062180a1bfc96b0c762b9434f85d30bfe55dc5418bc9016a0fbc1e8806b04661bdc36f801b169606e41bf846906fa274c88787ed074e04340f081171ad250fa572cb6f00d62f24124821f003625ac96087df23321bdc31d948124ca2b925e4cb6f00d602d44b5863b00b2174c91785ff15ca366438e805500a20ffc00d899d12862f22572c65d14d72ab42ca8a9e938b4b048cc82490a92452205ac0b516dd237e37b81388bfb1e4c0ee43778f5608441e4843482730e441c340b5803616044ce801b00d6271402c896b0dbe174c2c084670f2a499437b863b016a55dc30140b5803601ac4e2805912d61b7c2e9858108ce1fb41bb87950c761bdc54385fd24ca4b0419c92130492274c0028ae519b20e1c1c7954d0d62050409c80e101fa02d412e88de949b524432e8a6a91bf0ce4541865d150a29e446f8ab3052a29421bbc39106ee1de44e349c592d6160493285d300d61bdc36f801b0c76453c2ff87150e3a1a7c39c87372b42267496591990d5e51c49ee81ff138609243f6879504d21ee41c3838f027a06c24e1c05100aa06da4a1c1ff036d160632e8be686ef0f2449841358ada24b42d4942480d72dbc31d896b13ba1bdc36f801b0ba64fcca678d750e3a1a7403589a708ce1fb43ca813507f2270c3c2810d06ed) (ReplayFast.packedGroup 6 0x2992022c579001e14fc1ec83db0b02011440e85810dce1bfc4359191121a185c3a086f5193a27d4a76819d2421185e37386ff10d646444868875100621c43ae86171476361c587481d8d3a15b4932846b1fbe147c22691c909b1201e3528212808b179c022874d878a2a6a022c6e70dfe21ac8c8890d10ea200c3f580451c5e37b453c45798a7e0f6400783db0b0215e422e874c8f9b0f3454d474d8dbe1b9c37f8871104e2d545a3806716ba1d0437a82bf0b7b3274568459b8df619ca2bcc6fb07b21b9c1ed85810dfe21ac8c8890d0236386429f88751006231c101818d001e179c2bc85bc8a7f14fc618853f07b2003c37383db0b0226842cd836d0ada26842d386ff10e21d7430b874d25321a9435b459b87b626842ba87410b0216cc36f85e70d3e4b6437386ff10ea200c43587eb008a16642cd8bce808b0114510453f8dce0f6c2c086ff10e21d7429f87cd221a2b423e6c00f1c2e0f623a7c3cd249914fe1ec8203001e179c1ed85810e9e14fc3e4c6e70ee31bfc3a8c8710eba443229fc6e70dfe21ac8c8890d0236063429f8b03277e180a3a7c6fb0dce1bfc4359191121a046c240ce19040612022dec6e70dfe21ac8c8853f008a51bc53c43d987b22fbc1ec83db0b021b9c37f886b2322243443a88030b7a1d2e5568ded146d16f6a80877087b31d2c00783db0b021d3c2de825d07b116f634e86fb0be62d749328573073242c42de85fb27c916f685880ab079a0af40c6826d27ca26ec2de474f831a003c3a585e70dce0f6c2c086ff10ea200c43591910df6231c12e874f0ea215cc1cc833920c21e26195832914a11d4637385810dfe21ac3f592650f991d2e9ee83db0df61d2c2b9875107320ce4a6c8a6a8ea330641e6800f0d3e1bec3a585730dce160437f886b2322425c4868233023651ec6bb9533027652743a893f312060e643e7888c8ea3278c2a08ea31c3d1d2e0c6800f0bce1b9c1ed85810dfe1d2c12e8c19212e08cc3a789e3243a1bd438a8c9d0a7d1d3e37386ff10e21d7417b853e8e97003c60c869f0dce160437f8871104e425c119921d13c637e4535454183de278a29fc04515cd0dc62ca8bce84333e3439c4045a12e1b9c37f886b23222434020834510d21f943f589c507a6233c2be8de906e2041c10c82430f120482007c3db0b02011400783d70abe1304502859306da2d5a260cb550aca2d1c1eb845d840615021ebcb550ac62d62007c6e70dfe21ac8c886fb001e2434750811b05f2386437386ff10d646444868875100628e40ce9087155d0be65268c1e808b0f6c2c0845d05f201145ad8c310a1216cc37386ff10ea200c438875d10d61fac502859316ae166c59787410b4e0f5c56882f7193a1bd45ae43d78d420f1496c84970d8e5352182ca050b2656345ab40458b0216cc02286e70dfe21ac8c8890d10ea200c1828a391b0e2c32182c6e70b0216cc02286ff10d6464448689d70a1216cc37386ff10ea200c43587eb1472164c0ce8c610b364da45c28b6f17ba0f4431f8c710526387a022c6e70dfe21ac8c8890d212e010443487e5068a0dcc43a880310961fac2e78da125920114a57823525c216648ec8593033a0c1429f859b26d21d3c1eb87c9103a4824a90911d25890be617c8b5b05f2117410183db098215063a0923889831b9c2c086ff10d6212c41b85411aaa2d1a240c3cd09820daa17cc45d0dce0f6c2c086ff10d64644486811b031a011443a880305f2231c37386ff10e21d748868b0c85f3080c37383db0b021bfc43587eb185212049df836b05f22f722bcc3c7036213060db930d1b59120637385810dfe21ac3f58c29277e309c5ee445d8af22fbc2bc83db0b022fdc84b86e70dfe21ac8c8890d008221a43f2834506e621d44018871102e212c3f585cf1b424b240229177295e08d497085990b2e47642c9819d060a14fc2cd936924221d2c3a783d70ec6201c3e4881d0902117490484c11ab64b122bcc57916b60f6c2bc86e70b021bfc43a880310d6464460e88c704ba1d422bcc18d07b6160402286e70b021bfc435884b183221542a0c2ab07b32cbc4e28ad0808b1b9ca888da1008a1bfc435884b2592173c43487e50fd646441a2890d046a4b841b985790a7e1504923412b87b204ac1b847518ea22b5c4e28b348ea31b9c37f88690fca21ac8c890970ea227141e98de914b11d46524946f14fd063e1e988cf031e2aea2a1c96714050f6e6d1854307b6160437386ff10d64644424875115dd212637386ff10d6464443888271bc21b7c34f8a270b262cec5fe890d032e1d0437a85a725b222144248bbe9b63113426c4da387b616046008da316763bdc6d84e218b4e4a626d1c4a90dce1bfc4358da316761b9c99e86ff10d620dc659804510964b242e788690fca0d1411a837310c62fec9ec81050a7e14248b64da3a80a2cea2a1d2d307b716041ed8da30a8536b61cc8e689b47368c59d8ef71c2e2bbc6d68d3e9c2f1b7c6e9c3cd0d3e49326d6c2371509368e37386fb1b4638622a1c58107b6385c37386fb1c32374c2a18dad0aca06aa6d6c6e71c2e1bec70c8dd30dfa21ac41b91911b59374e10193031dee51446e98c009c33080c2b6920f261a06c438b85c89c2f1b9c6d1c11b28362cea565c69d27de2b2a1edcbff139a160437386fd10d621c43ae87eb2322559c59d818d0b02)) (q (ReplayFast.packedGroup 6 0x2a862ca8aa09bd327942c98aaa9bcf26bc55a4de18ce62772430c99510c2134c0d24c9f8b4e1d04ac6815b0b8123ce2338183193e23ca6edc3271d31241e3a18907086923a63a180db01ba0fcc4744dd9865648426aac7410d523d1c0f68213054635526ebc6f50426364c3184dd58f3a33626e2cc350d4e51a228ed3890a3936fe63586049b634a4439d4dada4463e126d1cfe90d6512ee25d81aa984f1c5c2b68bbb184d317662e8c79091230926d0cb851849366e349868d0d5a4d026adc183088e49a26aac5ab0805354689082530e6d1da636787210d191a0e3b487348c4f0acc8b880db01be1ab431341bb8d0606ea6a3c019002e1ab435582b309fe1a4a0ebc18903ae076439c4c9fa2e20c5c201802d1dc932265ce89cd13262a42643c5af2a8913ee27d8c6d8d561a32635c44b0aad2d2e39687690d1923ce27f88f3169530fe3568efe93ab14cc34044dd89ba27540d544fd942a02341b784fd005d309e9ab80e098471b943718c86983f11648b54c0b93ea164c58448ed9b62145a3cec5db0d521bd475b80750d1e364ca4543ad919e302c88541bb91da1cda083c1bb020e05c43ce829c8707169c1c1864b075a36fa5ebc6f517ad305e34c924c93cf279c6354c0b852605ac6db44e59872305c2728c2e97af176c9968eb70c612f161dc81d7077d2eee2b687171ff1240e63d890317c512c60239580807700ec2588bbb21a900ee87b803b21a52eee25590e2975f47fc1764b85970a31d25c9cc670b2628fa5c8c699250e286c3464b8588b6311a5b7c6990a3d2d2e355873a88cb1194a2b867a967b13d494349e98936112c4f48634966b12742ed89da95cb0bac17a869b12f127de8ef83ae897b116c58144bb8cd6271225cc47313ed0426879810920a912de25c84bb097a12dc6ec49d59bb6327c6eb89d4897312ec86a84b91be5293601584788977434c6f784bb21ed292629b928a946f0c546cf81e6945f26543cb92689453451c30f8efe94370c641594a158d1e1a44047836e93ef008c0d541a5a7b6403c0d28fcc93e718ac9a249ef9b3612cc8114679a1f631ea084c6792201030608480c1085d0b3616694949177127c47c40c1a43e22ea011c0230181275664f8de6938b2d2c85649bba146468c6e24967a4d64d147f74903852a2c4a446c3130d6521566118ff518d9052e0a5936a909350bc37f481d93ea166458147cd8f9a16642c889f68f9b27cc2c98b048f071644517452b93e21bdc3a585a706d21a0429985010a5600ac0c2474d940a164c5ab474b87f24b5a31fc6f706d118de513859317f917ce63085931471158e1a784f30f29156e98c86370fd9140e0be802e824309b471f93e5192a08840468059088e156c3cc94612625003e090800f1745048600781210b02158c007850316fe18fc090858118222c9c5cc8a170dca1bfc43588752322200c54d83c516ea479c0ce908714e5140e31f8121001e160428187cd0ac72dfc5cc8adf0dca0ca40f78e990eb635445d04503801e048431f8b7f1506385c56f832903de2e445d043d595ca28542c88a18873f38344f741218c7e158c00786fb0242304caa88b7f24ca2e842f981ef06522b7a11eca1b0b262eba090c63f0ac6003c2c0870310d6464460983d504ba048459391e316e9048600785630c7e304c2c083d504ba51242ba818d0e0621ac3f5919115be2dfc5938b750a0608f41a391e7052a0e7c081812087ab512460983cd015626d471183d5048e0914aba802e87ab304c136832312d9048609083d50f0518fe0078b3c8ac7003c60a453fa92e2e4a007c00f0a7e2d7c37385810dfe21ac8c88b1128de2aca29fc63f057a003c2c08b5f0e96179c29f8563103a1d345f0481d8dce1bfc43a880310d21f9443587eb2322425c1a2919500820f4c88584091bd245a22b1c00f0ac6165c6364563801e158c51e474b801e2d7c37385810dfe21ac8c88e148c7f158c0078bba8c2f3b7417a4563801e1b9c2c0853f0dfe21ac43a91911006158c4638b5e8ac7003c6228563001e14fc37385810dfe21ac8c88c0b06d61b9c2c086ff10d61fac0b588cf001e16445f0817f18c9158e29f800f18da316c2b19501156514fe0078c048903046c1198dd487b72fcc2ca8bfe80f300cc08f405b80f2016a182c5d313a901161e991ec801f003c022830507b61204260cb470aca2d52240d2650a7d0f6e1828045098230c2182c045001e1b9c1ed85810dfe21d4401886b0fd6464484b890d04660c1424086170c7e2a6c3a58197033a233c3e49325078a472a3e4cbc50aca2f5a3a5ca330aca28a231fc69d24ca11ac7ef881d0c0a138c2e586d70d9e1b9c37f886b10961d2c3f5867f0526065c0ce88cf15760f4431f8c8925511d2e7278a3a8c2f1b9c37f886b2322243443a88031a8e26bc19591610e95120618280450abe12042bcc36d134112066a3859907b34f4461f43058dce0f6c2c086ff10d64644486811b008a21d440186fb060a231c2408e190b020f62240c06528de26ba182c6e707b6160437f886b2322243408d8045001e1bec1828e1909020f663e491ca860b1b9c2c086ff10d61fac182825d00ca434454843058b02425c11986e70dfe21c441386fb0d3e21dc90e89e31bf226ba022c3db07b215e402286e714ca0cac90881e1060914fe37385810dfe21c44138b5d1bf2) (q (ReplayFast.packedGroup 6 0x180497980190309180e1078391085d178e15882b2896312c41e586970dbe16de3a1871e89634f7434b86df1ece1d244ca924113ba03dc25883c307de355c4c889f125ae218435684cf10c912c634b86df225510b61f786f7086110ae1c880f68853133c2e440f781ee305407b842915050ace23784670f3107062ea8a5d038103de15980f714d50ace07b8e370b6e1e7436f8dd301ee1e74215800f056610b4258820907961b9c36f80ff14f222ac3018a4e896310ac15980f7154a1644561442d856603dc53142b38f3a0acc215c79d0df61a5c4ee89950852357433986970dbe49341e3874114ee490426788f3187e1892214c6130f390e5e14981e686071d0474441cd878e493207bc1cd0f3a03dc70b947a835f0f340d782cf0869073607b81cd0dbe1a7c8a9800e839b03dc2c086e70f3a0f344a886ff0c3a21d4401830309621b7c0e68411280e046c1cb81e1210e27321cbc3cd1ad23974480817d02f2029427e85e3072d104634f86df22a507364ca879d01ee277451b85810dce0f344a886ff0c3a21ac8c8869f09621b7c37d842d223244c421581cd289e35a20e6d1192262395c98681a5085210440e6442d93ba28dc6f0862c885710b421593b68c3b385c3ce40f78c3a51ec30e879d01ee003c25886e7117a16043a7855f22fd1d3e301895c8c3b12c437388bd1c821e7407b82b394c2003a07fc74f14ed03de37d879d01ee12c42c086e70dfe21ac8c8946f16061b9c37f886b232251bc2ca8b0a81ef17544ee8a37132a490434b86df14ee0e6419c82b3122e4edc2af867322ce532c0268edd0f9e03dc3cb802f145e032c2e48eff08921c5c30e80ff036512c660c84b1001e1e74ab58a61841256323a7c2090e920f2c1f493050b92053cabd89d901ea3dac19d86d31d4912c65308c190d2e1e7436f874f0df61e74258839913ba28dc48b84c089631a5c36f874f05670e644ee8a37132a245c19c91672996406c9db804d02a61f3c2588a2f01960f1c1594a618d2e1e7436f8a77183128165308a9492bb2a7c6138b028f3b30443ce858118621b9c1a286ff10d646449ee8749140a16645e1948312ba2c0a502c79d27ba1d242c086e70dfe21ac8c886df13ca38745024d5d9b321aa437a927306d24e4a6a3c665299d32263738938984f1b9c9de946e942f464c913487d9fd6371c14190608f3b003c4ee86fb132a1e7451b846b0c5b21f4339411589ee31fc66f82a7005e0b542c692e9022a18b23cec00f132a285c6ae86972482160436f86fb0f3a351c90e846f1342530437f8875100632240f38baf0d5a1aac6138de7152227340228b9c9913157c00786fb05260a8c644924d0e821f746134c899bce322419589cc9a8f1e742af86fb1a8e0db443b4d47801e265450b8d5d1a8d1e760078995142e357437d8de10f3935766ae8053105537864ee8995099e380a3cec00f13ba17546f08a290f3a07023d7c3010f5d38d62cd89dc9a8f277437d86730d2e175471a4a17801e351c4ee8a3710f9281650289f528de285a72cc237212d351e6a3800f132a160472c846b0df621dc2af874129823bdc37f887510064abc8e54e599a8e1bec72f8e5910ed397e00789dd0df60e6451b8917178539662af85789caf133c2b94e53960e2c2457d8b0f0a7a46748c74d478df6351c701c3992151378637d8de1001d351e007899513ba1bec267867290c31a5c4ca85d52996459c43086ad1a8e0acc5174b89a6c2099c43f4a5d8c3e44b477f41d583aa4e72520c32b03dd25d68848b890575245e4ee899509a60ce49db48b98b322882430c1e71dfe0acc06f939285030a04807482d8d3a36fa1d1c3a3177d1e0e8ac809f12021cd489788b88b0b008c26d81aa8807161464a440192ea29721d8c9dd0c761a5c19c8a6b13c62184371936107b60ec434742b9857220b43c18a4085731b9470142318fbe08c41d342ad8fbe0e9a097c5db1c2604bc48b422f8c4e0ae2068c08d01120314068931c80eb1b54354848d00ea19d475b862708064f9c1568715225a08ba06dc6f701b6100441a467188e619c401d81aa80eb01d402184609ca31aa40f34455a48213f2190c3ff0641061622a88cd030a037428048bb917606aa726d1a1239e0a726dcc1570b91365e2748d9704ee36e257bc5db088525d61958af690fb175434b86f50d5225d42214355858e0d54873480b8ae619cc846472d8ce221dcab7430b901632ca0d3c4691595068e8ba80e0821341540c686d10e621cb42c690cb220204240d181a706163f0473d80e710f90e5e34d83970e3d13f635686ab01c10e5e1cb872709f93906585859516052baea788aea9c77194c5534ded956a194c63a44038dea1aa40f687370806493a551cded1545276e2d486cf0e62251c4ec83410032276a71bca9f0b222aaa71ac6f50d521e74939912d0c712a3e547809b151938ce3a183f12b4138c6373834d26d92bde1938af68f3b1aa418a8f470f3928c67188a430b2228c2718c5990b263132712ca330a7a28d26ebcd55001d25d60f38eff0cca0c544ba44038d52176c2014b358cca28a2201c49d0a62384c9f343178e8207b42d586f50d520da410985db1bae1e7420186750c720c5c24dc49b166937e672784eb1bf1387e27b882f0b161b543938c7e9c334a6c4ca4e158a7a54aa6f9c69704e228dc03e4ded8b1e) (ReplayFast.packedGroup 6 0x273c0d889d9083a1a521d8c7431232169c39d83f10b4a20221d1c37701c10bce1e487430e7616a42d587ab05e50de615483dd1c4d0ab61568c3085e7083c21a42cf95ae29b4595832719110aee35482128573329467b828319c50ab602989d70cae2f0a14fc2a9087a14944b485331225059e0b38bc284631b0442b919129050626327865d14b1061619382ca82cf195c618416584e6226a09ec239025f08ec56840f7840203dc4c48191008e05444e74129840220ca07bc31504e21fd41398017005220cc38a8a1481e7307432b8c188187013c1f280c2816b33946778279194d02ce18f843481074ce49c4405b80460574856405380b6174c0348d3101661a7c90e80f70dbe1bec04180b500a60f3407940b58d3e48742e98d312996459c36f8d5d24e6111c3cb959b009a1aa437c857308861be40b289ab025d014ea6586f91b82014c0c28475175e0bb4222809f067e48dc13586388107016c2e980691a621a7c90e916701ee1be436f834f251e014c4158083069e1be42e986df1b7d020e4bd80f280d302d407b805b0df2174c034812902ce351c4d3921d0e2a1c7409e8d51056e020c9b285a282cf04a402d80b301ee160437d88770abe1be43a0836d1dee472c73b8c9d0dfe1b940a1c591187504a603480f700b602d437c85d30b0204a46a38665134e487438a871d027a354415b8083011602244628b51291a0534858413d869e09741bc935b12f904a602d806901ee02cc05a86f90ba6160409486050e2a1c7438181430312059c09e41898e0621ac8c8818882cf4d940b34143869e25ec080935b290e0ad2094c05b016603dc05a86f90ba6160436f91670e0621ac8c881290286062660c8a6b2a022bbc5b88bbe82871c0c37c87411b0a04f6ab48c9d0f5904a61a7897b18d504061e39470816b01a407980f680d3016c34b921d13ba03dc37c85d314521aa4291834f07f2010c98b406581c208340b0405b857201941e6869f09620aec05980f70286016c05980b500d20aec4e689af065615046d340b5896211bc23380b305760ae403283cd0d3e03dc92085d50f2a02d495b8785026e25cca3d4069857201941e6869f09620aec05980f7028601a402dc0b51a62176436b86d50d3e0f344ca80d10dee016c3ef85270bfa048c09b897f071e0ffcaaa872905da1e0c19f4069896211bc23380f70166050c032869f05720f342c082bb0e06062406887950dee02d403485d90fbe04dc1c783ff2aaa0bcc176809f067d01a615d947b01ee1bdc36f84b108de119c059814300ca1a7c15c83cd0b020aec381818901a21e540948101016a21d4401886b0fd635dc1568231053e0a4c53581a52a720c8c19f8069059e24040d9813d02d60e3c1e884090745062623784670dee21ac3f5869f0dbe49042ea87950db602d495b82d50f0a356c5a78bd3026e0a4c9e7925c82870ae403283cd096203dc14b83f928e20624237805a80cb02cc15d8065132a0ec421740658b020aec0a1844900ca0ec66d389e314d60c9c0f7414381ee1bdc258846f08ce0aec15c86df248217543ca86db02860ec46ad852b29ae189a295d24107f2178a1d8c97b00ca26bc5488c1913c6285c5b8414389621754059833913ba133c34b812905760ec40a145278dbe35dc6f182ac896338d415d86fb0b0221dc224c70310e21d74309442f9b4e278c5358a4115dd10ae3a0949285770ae422e82b90e8217f415d80b30b02080cac6842b21f63bdc8e5832903de5132215c7410e0621c4434875d10463674ab4944d05ee394a02dc0a5024a016a05acb89016904661e3834f02f6048c09b911502310e1609289c8857726544ee82b90df6080c3a084290ce5097e37b834f07f24e445da8835026e0c6412f40f381e64f7215cd3dd01ee0ae407940438d1a010c39e42b9a7ba26544ee8e35099e15e2159c4e91b2e360a041c4670dbe1e54041878483130a943cc82b30bae34c2059c0f701ae02ca06dc7431eba264406d85b0816702cc9ee41298c0a134c30041019a62133c6ba40b3865e02ca079c52b134102ce05986fb10ee02cc2af8c40816703dc06b80b281875564058c0b10b35013e10483cb009d02ce07984b101ee04042e980b30d3e0f2419a83331a624aec179808d29960aec6ab8f5d0ffe0d3c0ef40b3a7ba04040798e330676038c07b89f113223a444a087d9096214ac30e81891eba16746ab83ef01660d942c086fb072224c438e93f32666188445f83850252018471282b880c301847028d25285a030a080c0f3096203dc37d842b0d3e0f2419986070ce60bcc44e8d7524de1b5c36783e327be04041c7442b896203cc07b922b111a355a0c2c6f9299611d42248445270a3fc44d9863881e703cc06b80f6828721f453540f381ee06142e984b10dbe03cc34f83c905da0bd46988053299611d44ba8449270903ce07b84b1030a174c30e86f908561d0c1f78d571eba35442178d6301e64fcc302862122ce21cc1c289c7119a050c72187cc856f0d447c0422d8df216fc15b9121045a037c293461d8df20d3c1f1915127be16fc0808f9e8c27369c0f489e28c0f19cc99980532afd061621586fb030a15cc2c08dc88b37082431988da830b03dc30e81850b36181a0c2c0f7030a0f2c309418581ee061430ec71d0c270e4448f4185934212c48b386df0df644ac1e186732afe)))) (q (q (ReplayFast.packedGroup 6 0x1d743f292c908820dcc8b68755234a125c69986a52732183439b439f873a059c08287f707921a841d885cf073e1b9c37f886b10e228846e884970d4a0da4712439f94220d1c9eb823b13bd04161d88105076a0e7c706859716150e7e1cf834528d627d21dacbef020b22941d885cf02ce14241ce8e0d08321c0c4cb8c0b10d621c44348241046a169c57388370fd6209c3f28d5f0b6a2b7c84a92e1068e39247af86e708820414583837322da019c587439d8e92059c45283b10b9e19dc1ce87030e9a21ac2d3884b1abe16d4474868109c613bc33d87a312650ec61da83b10862195c55944318886059ca1f86a109ee10c49398459013630d2221c167070610ee32b8de8870b1a8449d8f670d9a1b241c243b196be0ec45f744318e860f2435084f723863a749b986c70d92028c34982a310290ec61d88166885f27fc4fe8a09141e281c1a68e14883b08fc3e343b5876a383432b8a50876b0ed45f742e38e920f0c8e186c70d9a1a641f48f091ed64d6ca4487371eca1a24108851b0a2e0b8c21a43b582ce0ed47068c0b07062c4220cc32f23950ed60b38b5f07630e0c3a6439d865e130205ac4f71a1e10f436a80b4870b0aa44d48f55262a0f9211ec23d0b2e163c50c437785861d3217dc0ed00ee0bec3d942f38e820bca184c741026a032c179c9f10dee13f439a93910b5226b20f2ca0f15b207945b642cf80063552161ce0d18150ade3a0959884f7177c15b41bd8bb614b20ddc5e109f506a638a87688303178459e41318cca04c20bac3c909290316062837682e723144a141658dbe0e7209dc4d3150d03de1f788de8187246431240b5876a10ea042c1d902e901d61a8883080c712f404d401d8e8600741f78d7b055900760298581055a01d405a80630df600740b28415066a1ccc39783cb1bf634bc33690ac80c702d400e872f00ea0ab41e587431256018c35787a3092a081404f89cf02a2241a031c0b5003a1ccc02982ad00ea1bec07b866d0e660fc406186b30a6614dc2c3854504020f2c3a18439037612e426d838508f500761568075016a0fa4031801d267e1d0c0b9808507e63e0c0c0813b07d20fcc1e587a3011602245a8911e83031a6c1618cf10f5505ce0298581055a01d405a83e900c6007420a83f30df619b4680947b0b360b9453b401d855a0f2c03a892b016a0fa403180850f46007409dcd9928f5007605a82730df6014c3368581055a01d403183cb12560fa404287a307e251ec0c685b3041200742d4901312fa0524447815d08e64d747fb8f371bba06a47d640858796081488c809f16a206dc085955880c702d41f483f107e601d40298581055a0f2c3a186fb018635dc09d8173066a4cfc0318f830b5a1e8c04592be80c74cfc20a82bd031a19b413988a500c63e8c6808fed203a42d479687ab22460c240de852105a20b948208e65010a00f4073922482e70ab405a83e907e201d41e587431256060437a8f830b5a1e8c88c8173013e1c643dc8ae4830302d413986fb00a619b415683cb00ea24ac1f88a61018606043d185ad25161b442c3938309f229ac3368989032206ee0ae933709ae19c20c0c3e907961d0c0668205013e240421c82eb2aaa05540a88125005a129c23d84dc81871a6c88c915326e61b1c40a40b58df6014c2c082ad00ea1d0c0948335066602d40dd8181018651ea0c0c743030209ec6b986af0b5e1fc4207841884f71acc4db85330a724b6a0c0c7431f2605fc973818100021492061c74302520ccc48c86250ada030c0d5867508e61fc429b805a83771d0c156812900ea0ccc13d81bb28f509ee3a187370da21cec2d785ad1bc61fc20ddc91905e502d603a82ad0e8604a41998335016a229427e80c328f6321c3688814818716ac2bf40b58d361d0c39b86c7224501d61568075016a030c0b2c73301ef37d4a3d40c38e8604a4189833b01ea51ec05ec3cb22fe053cabd40b580ea014c15680b5017a1ccc6fa80f2817b1d0c3519123114a1b1c1e58431193e03ca05ac0530b020ab403a86a50df61aa435680b5018602f413d40c38cda03dc20a8164816b1aa43fa86fb00a619b435686ab12aa0f2c2c0874302523a4419d894101ea08144e7958d086605545358f850e5901d6167947b0df6014c2c082ad059e01d435180ff07d217c41f883f30796166c53b80470c4a37d42d480c301ea007471b92d112fa556433a8029265602d207fc3cb0e8604a439b921f24561b1c92688a080eb1bec02982ad059e03fc217873107620fa41f987430b6248ac2988075083a2a8a03ac075037510763a18201079610e43368273083910be37d8053055a0b3c07f83b10e8607b4217416584e619b40b287e7131110be13986fb00a619b455180530b020ab41e58c1d04022d3c11d8fed082a10760c8804702a206da1d8c3e90be20fc41f9859b008e37d44be8675091a49ac25c40ff87961d0c09487370e76487c91586c70b6203fc2cd89db24990b3e02982ad0e860b3c35191230d8e0da4079c0f314d506ee93984610e3206ea0b2c66d02c90b3e02982ad076210741678c190cae29aa167c3e907a216041678bab0dfe21ac8c887eb16f2046c1e58201139e06c4023816b261a05842ae855f15d629fa20ec6fb00a60ab41d8874302521d0c39b86f50cda1b3c39d8201083210740a881551b5a49ac338441d8796) (ReplayFast.packedGroup 6 0xce483185e704e22624547832914b50a3e15384ac84831a6428d851f0c2206da112c25104420892111c17b077d06c628b914700b503e632780f882cf02ac1e686991b9e12b4136930303660a8c153810b067e146c9c3851e81f3026c07c802102ce090411186fe82cf026c07c8021001e059c0bcc4f71929059e04d80f900425124a778d3f0902425207cc0f902ce0084381886b0fd6003c04d8175036205e456842418dce2e7211ad2ff17f9088e43a880310d646444e683d7118e2e720f2c15b02aa4c0a0bcc8710eba443459d41758d320f1c0ba93ed02f106c6706802115de00840078ae7075a36420bac17f1c3d059ea228e0d29dd035631c84c90c610086327802080f316b4ac94057a6aa062a010c09b01aa0f2c02b874300421a8430d937322861b340848079040204f6350937307961d0c8a1861b0d9a04248b9912901564c0c497810b053a556463f873325d104263a183cb07d2517c9ad948912e21cda03cc3cb0e861a848a193730182106c03c40c19c7e059c136407987961d0c350914326e6186c05586fb0bce4c0c497811b021608d403c9559018234040ba814f0cd9030620a828e8043026c1008020807314d429b873a8043026c06a805702120fc41f983e90be2179c12580c10df60f2c3a18439027a1c7c0d89173080a063407c930d0e0621ac41b8021036e028447d80b50071008621c8155004100e668a85e702ba15cc254803908b2395c2f78cd5199232fc653804111dd00e625480cd0446145c01c84ed1ffa0d9c7c1866c83630f2c3a18439031a06c49689523023608d4010c43902a210140f28020829f16b43578f82827b035434c8057048203e64d78b9d07ae04f484b40c18bce04243a1809b01aa0f2c37d8415029e1c7c68082b901f219d48cb84cf01810ae61f8833a829f026c1e580d502124a7c05081b702361a6402b8235048104263a18057013603541e58435021202840a78241135e195c1eb4241853e38341208882853f294432b8ad08483383411c8a64829f1d0c34c91732b0d042604d83cb01aa1bec3a185e700ae092c21a8323036e24bc08d814f0246090412e9561243e062c11a870310e21d7435c86a50e761cdc2c186f50cda0424801429da2861ce40ec8da9031509063a186992386450c3668737243e146c27b86891ed6062a11ac9af1dce0f5a08fc29f269501e698180ab057a10140c680790cea3f4c2548235023e09043508487051f38fc1368221256909066e388471cc508d626793e4823f32944238cb080f301e48588fa3213239940a981bf023e00cc6e5407982a205547e090cb1cf637dc0df8078844743d407041e58872055415c4021998a3294671802119a506560929530831f13dc34c80a10a3505e627b8c0c81ff13dc0bc858a80af026c06a820900ae02ac350892f1bea07640c791f9070a166a02bc09b12321bec2f38057055637d42d385a90b56166c05088fb01c2251c71983130cda0cbc07f81ab094a3b7428a802280af24643a48699224a192c6fa85a90b56065405091972af6146c02b84f5065e11e20cac8fb09fa03fa0c7c209015624bc3508da881ab007411980d5031e1e041eb418f8e0621ac8c8801d0466063c41b8dba831f306406ac09b0bce0414061855f003a0f2c10489c3049e088c1108f6b031d030e06a83330185063e11985e70e06265c43588372322063c9f891e3023655ec2f782df1a5a03542b681aa831f2d7c980869b1dd22d72016c02d22b9035610489192026251c06a930511a5060627e8968816308d43cc403999aa342465380391991013e02780b10315059e1108552820b092c00e40b58d3213f48ea409b8c9e059c082800f0482026c05a818f0dce1bfc7069097046606041bb886b106e1a641c184f722d649cc22c81950b2e2c820c7c6e70dfe383484b886b046620dc0c083770d3213dc8b5927308b206544fd40b5816a026c12086e7020a003c0b386ff051e21ac3f5829d03ca063c954429d8dce1bfc43587eb051e0e0c969818f25e902d61208105001e059c05a943f01360414706800f0cee09040b380b503ca16cc95486e70dfe21a43f2886b0fd60f4c48d910b1c622aec3ad829d01de1f2c3d48da483cb041431b40b58dce1bfc43587eb07064b4c1d693348137090437381050dfe059c007809b0e9a21ac41b8699070613dc939916b08b206542cb8b6c81370b0c12086e7020a1bfc43a880302ce003c500874d0d320e0c27b80b524e6079460f809a85870414120800f02ce0b0c37386ff10d61fac1b9859316622cfc1e98949119d0dce37386ff10d61fac1c1859716660eb45a042c384821b9c082800f02ce28044ff86ff07a621ac5d487eb13da0eb45058dd7085d060634c83c5055220ac05480a3030202243c786e9178a1ddc27e84f10d210906693810502ce003c1c18c12823b0474594423585621ba2082c64f020907c63548bd6823b1b94373841d15c104161d88105023a173c60986e722de2f9a08ecbef020b04141e181670e920fa40f894a5046a04140f882c3023908d63fb94891aca16ac2d483a2823b04140f8874c820b0ec4082811d046a09042cb951715590906a8b89e4846b0414609411d97de04160b381050d420ec428487f7073a0e7c578834527ae08d412095170dce1d241e485cf051e1bfc99e811d10d621c4434884b10c6)) (q (ReplayFast.packedGroup 6 0x337c1138b9081331bdc1a383650cee0a542e88d51207e181c33e87ef032e040c4268851038605c48bd87d70f3e1e442dd87b70ee60f7c05c82fd01320b220c8c19125a60f241e1818b07064cd46c494690b7e2f9a0c8c71d287e4f740c881a928d106460f98be70e2e1c74a1f819107062fbc1e29335068e4f7427986f90e3607fc5fb92650ba612542978663205652041ba8245136a0e9a0ffc23b0ca64f5a0f9cbe70e2e2fbc37c93dd198e195c0358bf724ca21dc381887110ea1d74401832b23da06c66fe86b8835313dc939419197ce064415e8405079e1be438b81a883231c5c0c841a997de2fdc32b8cc7035218ec3b641a9864a370c3de87fd2a7e102412a83d128b1064615e86f927ba4994006863b0cc621dc6638c9d0e05062e1e58bee82df1bc43854123850e18740c841158b1a4e8416a410b8ef600040b740578dbe0afc02b9303079a254c0858123095a091c08a41238246015c98183cd12a6042c0d4808b01561b7c0c5854108d2388c9529389076e499c994418b80ae4c0c1e689530216022c2fa826d036240a43ef8d3108d200bc152818a836309b418683cd00ae254c981810b024606a436f817f080625e2091c05726060f344a9810b01161b7c36886d30d9e40ac0d8878d1a621c142358122831747ec0c541b180ae4c0c1e689530216022c2a0837f0e0a0914367902b0da61b4436f81b10247249c3394115848a36ca02bc057022a048c0d4c1a90baa40ac9208541051e00ba0d4c46906e5045602b8e5b05b20f3405581b5039e015c92085d520561b7c8e18e5b022a549c99481170db61c840d48e8d09e207fa02bc5f501560f3434f81f320524f9428d94bb08d2140c0da8dcf048a15040bd817d00ae4c4c06f91f71c7d140e34f93e508d252ec09185f50a82373a02bc0571c46140a2fac6df0c3510f611988031181078e0f1811b23ce1f6c8c891d70ffa17d492e41e381560f3498181b503c2078a042c6f727221cf438a87171cba1a4404281b287bb10f41ee864883631a840d88db28a7b14f441c4185a8de08dc3f087d5030910e636f84388dfb1d142e046e993ee12da18dc31b03491a567de8fb1096a35e2338c9ef204d192e1258ce50c5b18b44ab463393860922318c3c3069e0cdc498462d8c5a253c5b38ada8c5b2b244a78b22834f1bec0d380528c4f160435e462587961b7c3a1924a85bf1bcc3a3839305be463224ac6f10929127e2e986630de252046f880df063a127c8de461384b6184a30ec4c91119184ea3783251e0d10be1c9842e8c2308cc00e460d8c8e0c9c12d8f0728dd181e14a91e523cd17c619285828bc7003ca398f228bc31b7c96c45d98ffa20043e8875d220e536c119863b13b9109e6e184268463376c11894f28b7f0c9c2c1400d8df2174c1bf922f08e252043bc800c8b73197484b45b58b02425a2d8c23b297e1f4c8bd881929061b0c6d745a59a8a014a2d1c5b92465167624b8d428b0708dcab691d316e1154ea3883f91239123624685528aff37947ff45799ef212cc7be4553951a0c9c57a454f9b3227c424880e08a83091c122802e8a5b1c5428f429d853a20a45a1823715e914ae09d8e00899f367c2674527961a3a545ad4521991e2edc12d8ac4823f0f143a183e9023e0de2218c17509ee4a9421844fb8d3a433a27cc3cb0e924b7a27ac81b093d036607f80d889df187c9a244e9a9ae452218dc31b09d213bc13b8d970a9e353a277cd830a9e3532274c4e9050609f477a44ed83a2074c9a744a786560c9c577431b894e153c77c831b1aa513769a78ed30b5613f2170c2e10671121e2438d9486ab0c941aa44d78d522bda230c461228e0712267ced31b263fba264c0df245112f600a8a4c89734e2427f44b186223b4a253cd971fc109ce13987f51da5128e07290070f690d4693593450e6903f628d80fd06a1125e29c877c892b198c386448d86560ca452c44878a6a171a1a8d4ad01c10b6601580ab1c462202133c351048a028c16c80e104ce526a240cda31fdd11d601d87cf075d11b6abb802f048e1e3212fc74113e21d2c12f444f8dbe1754815811488931b7439f82be888713dc3d84441a4d61134251844f0b0d10e634b8a7688631a742ea899509ee366a217c3cb085910ae2989156883b1a9420dc5d518fd09be11a83292889087e10f8a9c845709bca6b822a883311a42388794882b21dc40543e3927e19b47f343b5878a51d21d8c339009219d47f343a38ca627aa1cfc4591d390e7635485228713028c07e43839bbe2c2a097c12f04720e0a097c12f14a10e164e5945504722b521c1c23f14c909fe41792e9254e076413f8388814f11b40538e9c86ef1a6427b80a70a350dce27a92a486cf52145c9431788e6008a16fc34f07c6461c4c242b988e615cc15c42c3869e0a9c1e2935b07f220d215ccda110ee434a153c34f07f226a214ec5e7149509c635082e1055908a66f1927901c10476026847881f303e404d8203023a157c11442418caa38320d8c0a7215506560739270823b00840078699013604741e680f9032a22d492641958136047405583cd01f2008400785e7040615b4120411d813603e4215809b0042003c34c80f90ada179c0d586fb0cea193c0d884590732092c407811d0dfa21ac1388195078e0c5a0cac203032a090489c8edd138909c641b93fb0042) (q (ReplayFast.packedGroup 6 0x19dc37386ff10d621a43f587e50266040c1e98e312216233c48d8107157504ce0bf8132813302e40cc822700fa0f3412c80991942301c0bc8ba516c206c45f1817502fe30cc1648c7a82f302e404c8199180e09645b081c317c60d1c6508259044e01f455a823b27ae05e463d4099837202e40cc825900fa02ac113809904ce08cc3c083d70e06446c1474267844e096413392571675099e03e826d064609fa04cc07d046a53bc3c0809904fd06e605c819904b2099c07c807d180e2e940dc8ba5180e328412c822700fa0f340ba817f18662d8464982c992a6046c47381e1121a08cc8c8826d0ffa4ae2133c0b918de02e40cc82c904ce2ffa164c25900fa25ec14fd4ef0cae52a2133c0b9033209641338b2f0cae29f2133c0b90332096403e822716b2195c6f38266851f17bc1cf888a84cf0d1c3818d29240210f443a425980fa015c63a8c0118d209640078b9f02ea2f740d88b5a84b301f402b8c75180231a4113826704da0c8c143870304b221d41e8880305ae229c5ee811b1a522d6a143cea118e9099e03e8057044e099c5ad427f8b4625b2133c23300fa015c63a8c6912f62f741a38ea12401089e03e858128fe015c6f641ff8ca62ad20f9d1e70fb6475c1a383cd095a09b41498323074a460c0b581e112a5070ea3f8ca100fa0f340bf8c3305ae254c08d83d103c2102c3fe919121d60d8a0dccbe316c206c61e981e2833302e458985811c8202e45778199161a1a745898ad100fa51140b88ae7036211ac7008b0f0dc61bfc435919123c608cc0dc41b181725114720807d02e22c4c5778199161a2b4457383470ace480411981b1037329445878b131c82386419581ef162106c636f86f50a52174c00789b5159608b4238841904f60e9a0ccc29f1625045606e85af090102e608a807d017239040b88ae715de2944195819915be0f4c4d891ed161e1ff48c88ad11c1e4fdc58682330d3a14ba0ccc11506722bbc05c8ad114a20cac0d88233025e2c34720869d0a5e2c3c0cc866908822c2c2b08b0715f6122482d870920f506c6379832b00fa39040b88ae723c61f848c8875d0ffa1cfc8f683d10e6e064635286ba82fb05f42a3882e82e305d412e411580fa112408a41658de6519a08ac07d079a1b74535873f01a625446d38c1d0b9e194c1ed832b2a5e36bc60c4111aa2e3062081c37117b502e603e947b0892511204cc233114501f65f78be700fa304c9ee943f068a02645fb865300ba545c61a852928d1026603e8c1317ce50fc9ee86df0d3a02e438f809925a60f241e18383266a18342df8c3528d21aa420d40998dbe50fc9ee869d00fa304c5f380b90e3e0d141958099198e1bbc0819335078a0e0c0c2860d11fa024461a83d11c4614bc33195a10ba649946f8948082074f7434e807d182651044d882330a5e30d2056c0ad02ca11a422783ce81330cac202809881732f9c03e8c1327ba50fc3a1873f25a6331c19580998dce1974007841d1d3101f60b88cc700d6044461a86e30dfe21c43ae886b00fa02649ee8bef01720e0c6e18bf7136a040c21692d2817305c45f78cc701722fdc32b8be6817305c46638111186a1b8c03593dd287e1b7c30d92d3022a07bc05c8e98822301f40b88cc700d60264a1f93dd03224b4c5f3832b036204448318bf71a020ce44c192430a2626d42e9871f2aee14b48158419060906460b88cc717ce06e40c88bf6837301f404c93dd136a10b203ec39125a6045403e8111a5a605c4663806b287e4f745f381b117ee1b7c4da81f30dee06e493281c308d211c42fd8419074e1fb413d8227022221dc37282591d320f44352859d0e79070e0b88bef0dee4f744da869d0dbe331c0358099287e02b4302946903860e0c11885bf0d4a4cd41a7947518924a220e1c6df048a40ac2b183048373331c9ee943f186a19cc0f7846b015a51a203ed2d302e2331c035943f27ba070c5fb86df0d3a26d437b811503e618049178471083211ac1d3824500fa06e419c841483e717542e9946903de30d20e1cbe7036305c466381918cae2fba0b8c09927ba1b740b88bf717ce194c0c88e1125a60cac39f871f0d4204bc12583391fcd06460b88bf717ce194c36e809927ba0644383839323862fbc969946923ba0caca97419181324f740c8886f199610b45f38383064e05c45fb82390672092c7ee41918dba02649ee86a123a105c636e809927ba1a748e840a98d3a1bcc36e8cbb24ca174c23884190db60e9c03e902481332fbc0c88c350132191c5f340998152026408ac32b17cd02a60548be6822328cc2cb8c54815305c41c18099036208cc11d8bf70386200c20483d1287e1c5c37b87390b5e16b49c886a527ba0f142798191186a26d435c844f10ae51a441a888d1096393c18c831d05d6138c05482670f2a00bc08a8111071d070e0d8823b17ee06449ee943f10be1ae4352841b1b8906c60b88383078a4cd404c871723c61f848c8875d0ffa1bdc0d8840882e3064461a809902e22f9a0d4c237064a06a20b8c237064a4f74284864702e22fdc08181a990ae217c0c5c7d12322200c165948306c6480c1a5878682e3191c1928d3b0cae54bc6634103a7ba50fc17b94db01731074a344099a5a60e449698d570d4a0fbc37b83c3266a0f241c1818b032230d438b93dd0a1250fc2ba809928d213dc13f86d5138e) (ReplayFast.packedGroup 6 0x2a2042c069000201e46038ca10182021463c852901b331ec2f88ab4810b01e404282371569021665080c10002301c03c807d23c61f848c887d510761d743fe8329220e35bca6d932508120b2c149808518f5029e03c80d901fe029c6508c75018208fc29d9300814f1b7403e80690e7e3f440838bdd014e01e40008c01065201f48f1828b0fc2464463987d50eba1ff488382cb29b64c942048293010b024435281e107a20212083c6dd00fa01a439f8fd1000201e411f9301107a1f8c8f18e93177d03fe5b080d916b602fc03c80a714ca03fc98040d981b22d745b08b5b00d201e415e807d0dba1cfc2cf94ef017e04bc597852918be2d7a06cc0d901ad040e03e806900f20af44f3817117bd03fe192952e81b301e46e1885700f204f442b800100f2443454240d780d2000403c82bd00fa30046348c7102e214a45ee8c730be22aba05cc0b901ae26bc38140d78172000454288710eba443403c40b980f202e405f875107ae1c0a05fc001167502e60348509000201e415e807d031a08dc05c823502e22efc8f187e310ea273438140b9846e0c9404586ff244e1b04a4187e10f821f54a9f8291058e0b2c44480330945022e192823710d6062c43a406980f229ac05c947f183208dc0458c1500d601a205cc07914d602e411b8c18817301e400083db14d60af403e80b904ba369c08185f1183102e660c807900020f6c535947b00fa022c60a80b9020655248f183d10fc23b4c3ae86a50d5253cc32389e281730f1c1a7817f05ae0efc1e8829306a9022e03c800107b629ac192947b00fa51bca2092590fc2040c1e887d5078e05fca9a83bc80d300041ed947b00f20af403e86fb1c1a05e460e886b10ea01a48c8880304660d8c8f1811b1336040a000c001011601e415e8a6b0cba041c0108c15183a01a411990971831029e03c82bd025e149a04cc6a529e5000604c807d017201e415e817101161894000858101ae22940108bdd173e31cc373834d052a47cc3a1814f1c661fac42580bf074a16bc0b581a2813301f405c8079057a05c404580990c4a1d0c00080a70da21b6406c802107de355c09c831d1069036603c8bdd18e60a547918c70814f022c2c080b900f2029c0108bdd173e27e4639834d0dfe0a5443587eb10960e940b5858d09c619fc2e88c70814f022c2c08d5714f22ac435280a680031d0c34c84f7031e03648b991250d1a1a4c0878000814f01e437186ff10d6212c73e807918e650a45af40998132022c37d893f00fa02e403c82bd02e2022c03c80ff02222e7c4ad886b2322029c5ad41119aae1a946118dda81ff01e432b823923c22d72053c0790cae2dc45ee40998c4a01f2045c08b16c2022c60c807d0796440c34e8551014e022c03c8b5f16b6026453240a7811602e403e8079057a30640b88b2e811702e403e83cb00f20af404586df014e03043a3910324961a5c12e8102818301e415e807d28fe05c45f140a780fa022c36f83cb00f218943a1871f0d2e369c2df8a6a8117022c63a807d183a154463980b900f20af40b88bdd0b7e2aba045c07d079602e4060910300f20af4a3f817117c6022c63d81ff1215022e03e80b900f20af41e580c1220651fc27b818f06ee08940ff807d079601e411f808b19ca16da045c07d01720f2c881947f02fa022c04680ff18fe34dc053836e811705f466f8db70daa1b5c36486cf1a6e022c053837a81ff01f405c83cb220651fc04684fd0b5e03fa060c111037203043298a6a818301e411f80b9057a01f40b88699040a0d1c113829501820f448c240c180f20a5403e80b9057a05c40e183231ac603043f0883b2a421a9476942278ca62aca102c65314f1070e1a38079047e34d4ab641b983fe04420ccd56d115e1f4a088c079047e02e415e807d022251fc0b8869917c646ac63d4111822201f42a880791b8629ac42b813d864e1af2088c079047e0af403e825d0222369c8d58102822301f403c82bd04ba08fc088813d196620f43f1819927ee29ca0ccc079047e545c1938e9b16e904f65d18079156651bc19392fb0fc1044603e918d1c22332c21740f380fa01e415e825d17c1030603c823f0726478c9fe8b748173030405c94a8818301f41e580c122063282060d47b00fa0a7c3128c68817351ec03c807d0d321a74660946518d2326404cc3270472194c74d4079822202e40cc807d0132030403c86a1027a186c9b9820503ea1b2427e8c7e8183026405c81990bea03cc650802118d101e605c81990d42026403e861b0e864dcc36586cd0d8e01e464381090f5603020d8c8111929066607980b9013201f458981110042189458641118132041e06b807c81e703cc05c80990e8e1b7403e83cb24962c347e88ae70aa22c44528865315a20d1c09793d681e701f422480b9813239040798c1500fa0f2c05c874712a230746b58da714d6194c08840f380fa0f2c05c874712a230746b58da705be3844081863b18320d1c9eb823b14d502e6a3f80b900d605e4435919101e6040c60c861123c503cea3d807d202a02e60108c15183a014c11985b51831026603e809928f6041c4bd8099020602e40cc8227013205e4079886a82f351fc37f87030dca0f642ca8c54826706d4149930881e74644a3f8c1923c608cc02980f2820f0264a3d857507b602e4a3f8199044e01f40c6800f182a))))) (q (q (q (ReplayFast.packedGroup 6 0x67c0d08362833f46443fe819f2649068e11f87d30faa45ec4008d8706c506464088e13092d063e2ea8cdf0442110c3bf92151d3903961bf846c80cf116c32c823b2862383a011c5a70e82008c6b98d991c4232a44c7958c8047563401192d70c7e169c3a0938b13e232a410189d5131d017e072920b00bd008e0c78023041a169c9a785eb0e821cec44286d1103e073c65484fd001e161c6b3930d09c61a942e0819103562014335806702b63c92033cc7917462eb403384eb08c906463a09230804708340c78ca90b4e1d0401187fb063e14dc2e081350ade327c04ec1590975008e0e8818f03220fec1b486d1103e169c2c3844d1fde063c3a08203013a06a43a085c10ada06ac33584bd004506462d383690da2161c2268fef19521d0407082290fba15b40ac81ab0cd60c5a0c7c5eb0b4e1d040c780fb037225441e2933f0e760c4c07d85eb0b4e1d0410181fb032214cc0d141b9a50236c20c8c58b0b0e1a043688739067a0eac4a8418f8dbe17ac2d38741031e0db42c58587039e1b4436c85450e720bbc1c0930b075649a438f92df001e15bc2b6815b02b206e4a6585f704ea225c55a418f8bd6169c3a081911fde0da439d844d0da2207c98581e7031d06e64dd8c24831f003c3a0818e835305642e041918a6606440d1c6b3041a07ec22a41918bd6169c3a08fe90d5a003c226818f873217042b68159184a19cc4e2418b991a08ec562417d8792034a0bcc535149105ce3a188f682df198c0b74171a32e0bca0b6c56b000105aeaae8600827b0d3c0ea4139981637a43a68e591a4d04ce15783ce825f46649098a96822b0f9c47041118c5a3372087c3e51e1904363168fec820f1a5c7e140d98e861b7c3548e3303da1bd406c41038df6386402940ffa432014a07ec69d0dbe015c0b88a77001e0d3c1fa82d681e71a5c6ae914e81b3174c34b8e510a4633c475b8929268246046a140d7879a02ac09984ac817f1b8c424861881731a7c65d852f1ac201648df40a78d3631b2040c6a70656020204cc0bf01ae026405380b91c1a036449c86bf22fa17b206cc329064e297a06bc0bf0172029c04c878115a102fe14e8789017d03062d98000817f030405c8099014e02fc7068a528183026405386e5127102fe533823915a502e6246824b0672149c7f140b18dc624e2053c96b01330ce4200824b0c5a0f8c1d88fdd07320264053800081530e8c52240a78036267204cc3390496100431683b107c6000404c840106723f741cc80a711fe2672053c401014e2d146e188570d79029e5b08dc310ae443204cc401049618b419c83b11fba00041cc83e313a22672043c2ef07fe1ce2042c7431ab101f60658313226d01e627e868480df14e40704069997e1c7a000c07d00f20af4034825d010a2cbc03c807d057a01a412e808500de0d14000948314f100060378079000201f415e806904ba02145df832906ca003c5f187e123221d743fe840907a206447694085800201a404c8085010e04445424099810e01e4034806f06520f4c4c99549052a2aca043c0bf00de01a403c8329126a264a034c06f00d201e415e807d015205c404c8087014e2cba043c079057a01a434c807d015205c427b80b10baa366c20d809902fa284c352806f0a12029c0438a78813301a40548079000214a40378099017e183454240b180d202a4294806f000201e4058834d014e02646008e29017d02c603480a90a5201e415e807d02e201bc1b2810317ba18f407c8be3020e2cba054c06f000201e411a80b119320f4c05494ee816301bc1b2806900fa02e465080f918d2030405881e68183000403c82bd00fa01bc03480b9194209bc37386a50d523a6432189e681630ac40b6947d0baa490436f83c70d32121434684f120521e3c058802f0e4a1ddc08680a102e502e636e873f1fa102a6aa494a8814f0ca41e987e9075901be0378b2700de01f40348079057a51240b88b75068e02a453985f1046e520c5d187e109ee1f5429494bf014e0a4c7149269173d02a6037800116fd029e0378ba0813300046014091a3324b042a44087864a06a435c408580023012037c06f00d602140438c790c8e2ad2042c08500d618ec0348079057a01f40488ca10dba1cfc7e894a903e23264088946481231824042806b003618ec034800100f214a404880a9180e03640604091810a035c0428079047e01f403482bd02e201ac00086530122301c0608c7b06520662048c6f7000201e415e873f1aa20ce41258a8514f20e34559408580d6021c5b0406f80d201e415e807d0172029c36f806f16c21cfc7e894ef017e2cbc4da832901fe2d7445b8b5f0baa0262037c0a70dbe01a4284800100f201f4042873f1fa201bc5df8c9914f206a44da80ff29e6040c35286a7083603ca037c6df00fa01a439f8fd1000201e415e89b500de17540488a8529520ca404cc4310836337c20c86a505263adc2ec840907a20592048c06900f22dc43f0875d0122026420d4091800201e411a954929f653ca037c00100f201bc11a94650be252a2037c6f700f20af439f86df00fa01a47e88d5100020ce44da869d01fe0454087823716e21f843e087d50eba044463b832729e654fc14882cb0d4a095430a806f01220c848ad847d01fa215486f815b20b504462df8078821f000403c8a85156222dc55940ff8cc6) (ReplayFast.packedGroup 6 0x269458b90970eb63a643a08d4915c504be04a816d069502c60b681e101620264097819900a603fc1d59265047a071458e81ef1635071611b81c5064d08f656181ef158106660978b1f17d2303c19494d1033232442ea84fb27a904be119812f163e2fa460791e306521f840cc87d50eba32448838293158a079c72886a518f2191ca6d412f846608f457491e30fc621d457983ab14aa19740978fd6847b08cc11e8bc1064e29ec32e81b90dca2f92193cbc10652160400786f704fe26940008d4b0dfd08f611994f5038b478c3f0875d0c4d02c657e8bed01622f1a097c27f134902c60f0816d185e0ca41a38581016230ac54a88fd04620f441b7409583c205b460d81c5012a0c9c2c0812f06ea0e14312823c870b007411990970a7d0dd61d086ff027221ac3129191003a08cc8f1909716ed04be04a8581064e0fa41e1812f15360074119816b212e0f520b5c3c30872251c10482cd159a18ca097c3e9012a16041938743047a189412e8129003a1a5c2ea8323243e48ac450812f0d4a05ac1ba8231162e15844b6437595422af211ecaab161208dc84b823c864f18c46ab86a5012a01ac1938a7b04622ba2193c99100020e84137886b2322478c119805301fe0ddc94e8fde812b26fc58f8ac5012a355c352837517d22dc42df87e119221d740428c79030b191ca794095958a2c7c19389bf176e0e340c28c79010a38cc9328c91189a160c04a8be9148625f412e41c5870a2c7c5628c8d064e16c432982931b861ef4a9f8255077e2edc290951719221aa424d81c4877f16c4149915117d20d1c2df805d1922362463c4385877e0e148d743bf957e2c642c082370462425c3528d57176107860b681e116910ec600082cf001d07860cf80010e822dac53481e1290a28220f0cb3f0656165c00089a50e823f5c43a8803081a078491c419f865e00020b6cb57075a2aac0b69507033d0eb60e78a95075a06ac3778b87076230ac331889900010ec65a4832b136202043068bc7185a2bf472d893c875b1bbc5f691790a950eaea7a94e915e509962ac8000843b0a348f1821d060e0f8421b8264874b020c27f42c185820b147ec4281850209f4144902e85030a0484643a386324dda1cfc66d09f619ca1c6cbb7158a183458f43838e8610cc107800086f708cc081437789f6014a11dcaab033f31840cf8bd9068e08ec32991e3000201743f087e32322318c41088750ffa17b435f8fd718ce1bc48bc898717fa01145cd419f98c2067c32b8c66833f318411d819f039e2e6c1a2800107ee3f2c631419f833e073c5cd419f8002306c36e8c610e8a0d1411d865327ae019c6328c3d0d32167c51a8fc31c8e2ff40cf8b0886eb0f0c498411f87d20f2c3a1811f0552389c4b4809f077a076427e4373857600021b8c34f28e204041e087171db235ca135c5d30dbe1bdc06f86b104d6310c9f386651b290dbe352821300010db6042810286d34bc41548357077a0ff403c434d8df602621a5c5e701310cf61f583ec864315fc338827704f236f218cd21b05e90c5e017878f1c0d0c1633a858485fb1a3c9068692800f001c66441f583ea20ca177ccb90e3d01be0e9806e85bf136445d42d785ae498a16cc3151a0e0bb216bc53524da199c4224115a43e045216ac3af233612da164d4a5081d0b0e000820f1e990ac63a98840840b1bdc44241e98dd610d20a1c001004604662af8001056216041618143074239dc63286ff040621ac43891910eba0b2408c93070b4247e40558c6108d63f7c2989145253a52c208cce770abe139c61480532ad61b7c11991e306ba0d0c5ec81e9078e0464a2689c30ab61be433282050a910b26197800e82870b0c1648591056200042c082d51852014c0a186df04661b945a690970dfe2e3c43591911096478c1ae8bcf0d860f1c487924c85ab0b0c16482b100020b5417c80572396130454d8625078e3bdc3e485f114090b56000845d05610b262c882b10002160437d8c730cf2316c62286e500ae0cbc5598b5f0dfe2c440458c0485870ac400085810df60b0c33c8b5f1c1a31942c88b11188a1a8405591f90b410b0e161956b0cae38da0a1c14318a50b0e2f382b1000216043a082c305921594a4281aa85932d547068b06858700043a082b10b020afc9f28459267a1b9455c42b1849a0ac421d874c8563093469582b1049a00042b282c30b32164c49e85f3187a0cbc93286371bd2290463142c3946a164449e85f3145a0cbc93286371bd2290451d42b1849a31942c98a3c855f187c9318fee853f0c4c258429d952a0c9ca7b42959516295a147c6f125f90a2e1e680d284eb1b04137c06b0dfd0206323808084cf18f469d8e1b29e509668bd886d06ba1b047eb40b9817214ba126c023000108fe06583ff05e62ed20bac56b2a0d04c6932813081fb05d407e410f866e043a11ac52b243903163a480c48453177c4bb42278dee154a112c6df105908162ee89e883ff1a1c94140438da2010a02dc05b007507ee3678b4a829705440a54131a2be04c205ec749017907060e08cd882571bb409540c5819203120f8c6a10d3a02620eac56f22fd02e6331849f06fe02e48cc41d1986e061a0e7c9870001070e39f86ef058506e637f886b10e21f440d4c75d01b3441c12694da810b1aa437a808501b1068e13b80be833f068c11f83290596)) (q (ReplayFast.packedGroup 6 0x8cc1c891e3177d03ce07981188037046400d80f3800201d443591910ba60ddc119836302360d741a191e301e60a5c4a540f38cca1be498b85d306ee091409892650dbe20fc1d3811706d6268200dc01b0002499433280f2803704640a184050ba60ddc960937d0cca499400d807510d64644119835d06920d0c25486df0df201ac1b28339000215b4879908d029e436409d89d31bee40bc14082fa829f142c2538a9e80871aa434b85d3069e0fe4021931682330004011814f023208140b8869d297647e42a780a10e9905c6011956a82330fbc1e88741004601d443a880302321d342fe8a4723da2b3a0a7cd9900461b7c37c86971ca20aec0b88c1724ca135c13489230e9901d603a814f1b3201ac38181430d520a644f8849101c21d046c641718d521b7c77f81c106fa12e20a7c26f0dc61b9462c407584de1b8c3728c59029e01ac3818ea100d61c0c0a186a90bb609bc37086fb0d2e394443b850501fe49943328235044201d20a7c5e700d61c0c0a1826f0dc61b9437d814f16ca05c413786e500d61c0c0a186e316ca362448a86fb01320f5c17989f100460e840c58593140d05c66c480030131053e32b826f0dca2aa2098c2472056014a075c40d08120b2c0df819481834fdc5ba40358466053c3e980eb006a0304098403580d608cc0a7885903ce1a94a6d86b901d6175434b86df057a1bdc96080c1006a17ec449824d18d500d62ea86971ca2087c92086fb0bfe19cc254824d23320bf401a851f0b2601443ca80f7052a05c44f0413184660af41499213242a088402c81311aae18c450d414fa2f621b413a835c82630af41639107052a008c5b7956881d701ac11882590d4a1f4c075411980d61bdc000874102321c0c64e8b3a8233000401181190982244418440478c1a2ad200dd38310f614cc8cc8500800b174c2f386f90c120d9425492650cca0b6400d806b04a6001444a85ff229e1c5438e84950332556c216813120324eb49c1840105c24164819905d111210fc3da87bb0f421fe43308897008e241472a803f08bd04c62e98665000a17fc38e82d9003610b41298895229e0664aad8715092a01ac93284a90bce09a4004919908020b841249059206636d40288b371caa076c82e8131029e14020edc50d137a2c0c62885bf17a906662e98665000a17fc38e914f112a4e9a002c6650df2099423382d9003611bc3ca86f90dbe174c332800504520e9c0358198800b127416c801b0cca1be436f85d30986094c09d846708de1e5498b83070f0a00144e98387063e508c0ed80e10e6634e4000425385b2006c33285d30dbe1be46a3921d134e35d44ee84670e3a1e543f6825f0986131c183878504d209ec1c393a704a5097e16c801b1a8e119c36f85d3134e1e54332825f00d6499437c8229074e4f52183c11314550b6633290ac80eb1b7c2af814309c21a5c9208eff08de01d41d3912c81d703ac0f342b18b52042a148ca9905b109fe161866c84bf125438a852e843b1bbc27685ab0b861c2444c41b9843a06e211ec86f0477055c443421d85861cfc3778073095215bc4c3889902de259c139823b043a261c5cd8bfd0e7e261c2b7816f04e601cc5558c630912096c195900a843b01cc5b18ab718122e9c640821d0656096c0408b151362403c8058c8317ca12ac21085fb201108ee39f856f0dde0b0c26493710562221a10ec64d0c2506e611d8b56822b237408a416b9e0a05ca06bc3e90e8617f40b5407380e6035c0dc800103c21d0410e8c1b0bfa089c17382330742160437f886b2322478c511859917a1089e3a086df01fe0ddc02986d70d9e175c7ef951b11a908763a0869f0bc1077e3a0800f0dee27c41fc834f076a4e4409e91130c52097a0dcc0d703c206ac0008c6108ba10ea0c5c0cb019a1e4a0b6c6d31ed6405c37a83e90e861acc39d81df1141047e6c582ac818715b4061410187d2047c1ee40d782da30bc000874106cd02c606b8761114d02560b6807303c2324404a8c8d0162303c562842506561f14a8b91dd0d4e20f440187c30fc6421c8f681bf043902c60b681e10316025634f86df17260f349268057191501ce0f0816d012a02c401a8c2f181e01cc08081b90332324458f8c790d4e089c149823c837306e433281e71dfe26fc63c9361071a1bdc1a783f9071e4a24184842a8373175405d93d482032c7c60783290d4a06640dc823d0baa49a4080885729b618ec8a780bb25c504068c887d129a24fdc1b182cb176e06840808a42847b31e464885d1047a212c33d84e31fbe28c4080838c847b31e458f885729b6191c5624227a95621443eb94d2838b34d488341b991223f7c9ea4199a4ca4f52039c16d013100d604a8073006904be8c494bc80e70784058816d075601cc54a865d046e08c412c90970d4a1f4c5c382c70526089a039c0990b020eac0398053233204bc1d089a504fe2fd2097c05304661bfc74c886b0d4a1f4416382930306089c0074073a4ca01cc119823701fe08f2039d2650a12425c6bf86ff1d3201cc43586a515122e043e8822701d70a4ca21407383721bfc045823c806b0254058839b03c22bf4579812f163216041d58a550332499458d86e3244e07bc3ad886b10e221d458e91910f82200c07f9087046606fc84b871106c60a44183803501d60f843f9807283332c1402985950466) (q (ReplayFast.packedGroup 6 0xf2407783e906f203cc3698f0901ea1fdc0b6857301ba00e40c384bd007503d6077824d018a00841e4874307d20de407986d31e123dac15682cd02d60742079c7431aca31f2077c24d01de355c07940ef81de031437d880511ca06ac856815b02ae1ba2077c743049a00841e480b3018a03bc359899101e503be07780210d5603d4156811726de1eaa08bc021079209343a1843507de03ca07ac6ab00421a6c0778743079202cc12694bb0f56038421a8389262a028c1f7872f0d12047c28c9435203e22c2077c0c511ca06ac37d80c9268a0adc2b9847481670c4c0594021818a1bec40280f5004227e437f886b2322093450e80ef0042149c9fb40fd8896147207ac8e500d60e4485640c5849a000406280fd07de3d746c481170e3a04642a7810523f203d43014119822e1c7406280250026022404782510a360ab208bc0c501fa00041f781171d22180a08bc93101f903160008d991c66093407983c907de27c406280e1125609c49b940fd849a03ce01085f281df2da42c98a0c817f28dc33986f509ad022e37d800d073d019e00c919906fe55fa02ec23300ba2e0c53a8b7b23c646443fe806717721d7c2ca8a1f00ae2e52033c741004617f45d98593143d01760028c5900ba0004119944127ee46443fe83d3081603bc1a287db0fca1bb448d91d7221604ac2d9806703d61e9c8ed80452389019e9fb87db23ae064c467405d84664fdc8c887fd0fc21d7454085b918f22a0419591ed07a23b4c35286b90c76197c23b8bca80371a7c2ea9251055249a441f8e8e800b019c0458c07000a006c601805d005e300202ecb3b0116495c603400580ba00146008aef00ce2a1419c94f90472092c1ca8fdc80bb00146008aef180e007c59d40058036300c0338005001a301a002c0670036300c3318a8506722bbca7c83950036300c0339063000a197c5f5401b817e03cc577805d16761a9400d8c010d4e30140f385d50d2e019c37b86df12ca00d402989950836106436d80010c6e1d049c694d7045d03ce02e8b3b0d4e301400d8c010c12019c1538bbf0116301c03a886b23220dec8f140bf8116301a02ec08b180e1b8c0458c0700ba1b0c2e88c0500ce01d443591911676006c60086092746040a045c1cf00cd0176033806b017e3a64079806700ea21ac8c88b3b150a09dc8f18bbf054e0f142f18c048037019c31e801b180e01d4438875d0d6e2cec033801b180e007c577807510d21b8c2e686a7180a0a9c5df88d10002008c345401b9676019c00d86a51da60fe45df834700ba2a1200dc0670c122a14133801b03862bba033c043180e019c6018b7f150a09cc12d8043180e019c601808b17d62fec4b3832c80872dfc59d83450116019c60186fb008503cea7c8aee80cf019c6038b7f0dce022c5f5865b0dfe21a43f2886b0fd646440078b3b068a0dcc1e894bd04aa1184149925d177e000c57794831509019e000808b17d603cc600865116fe2cec1a28a8501fa2bbca3585b100ce301414981bd17e503f60798a8518020b3c6028b3b01162fac328951716fd03ce00086630de22262045c0f3180e17e404540f38116003c07f823316fe2a1432e90971675022e0458c071802193c5bf86e70dfe21a4000802316761a2c1a2801f0d8a2bbc2e683b11805022e04581c91805022e6008b7f1676544c5424043950a01746008beb0c9a18246038673244e21ac8c8835d046616944ee85cb180a1a9c0d181ee80372cec3208bbe801b003406882bd0036010c029401b8df2003406882bd00361b7c2e9834f0db60fe413583710116069c12694870a920ad408b80f30e2e51d2079c6f907f25062068c02f01a200040798023181503ce37c800d0dbe174c1a786db078e03f4a438203222a18cc11240d1805e0464006863100ea21d4401886b2322014c1198aef06c6046c40e899b0f59010e36f85d30df20d3c36d804307f209ac9658370811746649608131259500be006869f0dbe00041e2924c801b006c08c807510d6464437d80d1001a050c3e488770872478c119805302ce281411b91ca801b006c079899f01e61a742e9811900ea21ac8c8808b23c608cc302841901a2006c02b800108e2069c00686df0df200bc59a839c805f1be436d822d04f60e9c01781170926153c8a28e3c8117046406880f300ae01d457380010a1229e404584f9177d04c62e986df031e155a079c0f3023201d4435919100a608cc8f18bce81e7046403a886b2322014c11991e30ba61b7c37c859106ba252c5ec83430db615142a38a790a8253c457340d1823201d4435919101a2014c11991e311722f3a068c01b023201d443a88030df603cc068814310ee281411b91cb01263bdc8f683d10575034608c80f300361a7411980d1034e1a742e982330c0a106423886df00ea21d440188710eba01ac00081310276279411b89f51ece289c8f6832b07a2201c35c413b8b26000437c807510d61fac8c891e7033a065c2ae92cd07a20a4c13d802f074e0e845558dd9026e47ac5fe40d184661b7c464823711e200047b380d08263093495440f3849a046403a886b2322478c954401b81e6006c2e98377000a199493281190df204c41a793170722466496085490276053c8b2817f27b1053e36f87b1102629c209dc1190ba60ddc0029265003604c41c883c727b104c603a886b2322) (ReplayFast.packedGroup 6 0x392ca068d3c80df006c010893b041a0bca031c20d0b9218dc20483230712134408e40218286008c01c801b0df6008401789a100c619ccabb869f13e21d04a5d80e506a604dc5da823f2a9602142d494251382171a031c02305ce089a010c0231342006c03587410df61a84a5d8063004204d406f856d0cda3e146dc90b08043006c35094bb00c627c43a086fb00720d440d58021010a16a403785c702b60272042c6a10e82008c35980e11c561cd2010c01b0d4252ec03186fb0cd606ac3a08039001a008401189f100d6021c71683ff23f21a9418e806f2a9a1b3417490ad02ba048c6f4406f8cd60b542e4815723dd018e6cc86a10046153c0518d7c8043006c4f8806b0e82008c006803903be0f141fc83b505361b7c6b28737016626dc09e8187125a18844f984bd00b606aa00dc01b0136008c2f9401b8046349c00d800d008e0b3c08182330046425c3a6401b808e1a6c01c85d5001a1d04167810324821b7c011863b0176006c01083a51d3e034a023c00d001d00e637786f70dea00e40318c7916c22e940238b1280c7000403180230dee1b1c006800f0d2e01bc04281cd13410216031806f00a608cc37b800d001e00e402186e10b02017637f886b10e21f448c8875d00b901be01c800d0002018c37b8043001e1d0437a86e10d9e1b1c05d86ff10d621c43e891910eba01bc6e6837b00bb01748f180c081071bfc43487e510d646443b88ad123962b9c486857d123601043d7406f8002018c00686e10d9e1bd405d80390dee010c01186ff10e21d748868c0a80cf1bfc43588710fa21d7402e90971a4d017606c8ad080730004031874100461bdc37a86ef0dc20af42fe8067001a003c0218677007237cc0818399203208cc02e86ff10d646444d08a9b05ce0b4c16e8673208204b472693f714c90176007810314de190c02e406780021d0403185fd00461bbc5c940638002008c37786f70dea018c63c943916c22e9463a85711569018e000802300ce30a437b800d0dc2020c380886b00ce003c000874100461bd4363809b00de0a2c0d5865500c6370cab5406380c62c3a041c6f7001a003c00087410d8e020c04d828b00de472c0d58241098101be03380010e821bdc006800f01361b1c14580230dc212a403780730dfe21ac8c885912ad65454541408380ce00040118c2880df1bd4377893e80cf003437b800f00021d0436786c7127603e460b80670abe0be46c09239177602d410184fd01c24cb4151813280cf1bdc00680f9001e2d6c5cf80430dc21c0469f909510d621d43f5880300ce2f7401c852680cf38bc1e981c71472078c5864051805205ca01cc6cf0da600e2027c029293100e64d4872f212100a612683e90a1e0f0c498820b0402083c78282c3009e00343a180510da61bd47b58f0918f2405c0c380e1005200e415a838302b6055c03383af09be30e454a84e51bf22e32033c6f5082209fa028c3e90a1e0f0c3a194890e6e3594037404f809e082c37a87430d521cdc20b841307d20a640f685db1c660644067404f809e0b0c0288067127e00343a18d0102fa092c08640678586013c33640518586013c3368417009e1d0c028873b02ae056c6d682d5035501462118417072207e410582c909f9013e00086970dbe00340118a77009e05d4518404f83fa084422a924105e6008c34b86df0e86104413087370e7613740fd80bf00cd00ee9a193292941008635581bb0d06029a006c02108220934010800d0c4a01442c0803b0272022c2d2403b8042013c2e9808513220fbc6ab803b01050216010824d001a18942c081388107013c06240518042003434e80db0dbe0934274824908e2014428f404f80420034312824d0df6021402780751aae21ac3568e19232208cc9ac80f706860d743a6404f809e0034010862505c60fa406d824d0e860454433404f80420db401085d50121003606d80210dbe09343a1805301ae003402786970baa366c2318083229208bc0c1404f8002093406b80bd019a037402789a0817b2294010800100a6036c36f824d017a1e6c27489a1079618ca048c0db0dbe093404840bd8042000406b800d00a6036c36f824d0e861cdc07785d3012100360108001049a26441f78d57001a02f4077c88d128e268205ec0d7049a036c01086df00a613a411780bc81234b0427480911315035e3a180db0042014c06b80ef04ba0d7c1f49489049a04a48ac833a81df008406d874307d21cdca4486df078609340ff81072009035e06d874307d21cdca4480210dbe0f0c12680d703fe401434b8d8e81b703cc06d80ee81e703cc01080db00a6000437a86df049a0f2c21c924d01ae270c4749277068237d4398894681e7000406d820901df09344d040db8042189412686f70dea1b3c09c80bb8c7602ec42140bda332060a059c7390a721cda010c00100420f2c12687431232082405980bd1bea16a43d58173119610d205ec209056d02ce0108919049a041406d80b307e20fa42cd8df50142141a059c6fb0042041406d80b3079609343a187370e76251c10986d3228616a4336893f065e06ac25280bd01960c34087859b0a2a016a05ec947017a0cea06dc74307e6487c0fa40b38e8608241e580b3123237d42d4873301c202f605080bc8043067c01040c5849a036a01dc88d0c05008612686fb0e8606ac47280c50042)))) (q (q (ReplayFast.packedGroup 6 0x1dac406875711ae006c6898511195d017603080430c123464310805d1a15018602186231a31011e6518d0b0086011c3108d18808f016c30486df0d921b1c36e862f0cea12a4023805d800e458c68d930f1a09011e003871b0e32011c17a851119c2344c01b81690049016e0038cf480a71b7c36e800b0c59010e0038cf50c76182465186b51a3618ac68584b5003e136c021804780b22362021c289000e458c36f871b0dba1c6467080372566344c2888caf05ea0b140c4862c806b1b7c36486c70dba18bc49f40258506072a009c60f18f1001e00980070dbe1b740248d18804319d468c4013a126001e0038013011a00940448f511d21001e033805d000e1b7c36486c7061e0c4c13f80d518820002003c05b1a32010c36f86dd127e3ad435780430dba1b7c49f86c70d9218d4029800700c212a438d87130f5600d40fc885b062a47c406787a30e7216bc00b807303b2164c0318ac725a212b40a88960800f12a438d87130e32016c038836500d60084680806f008e05740ad81550292329c66a800700d101be364871900dd01c602d86c90e320004197800f00df557c19f4067826a000201ac71b0e260e4401a83350f560cf40fc84328087002c02e871300860184199806701c200040fc923880cf1b1c0bc40638dbe1b7405440618dbe1b2436386dd243e48ac19d802f00fa24fa021c6df0dba03240668335008618b4670405d80a6016e7fd800080a713248fd86c70e2603841889362808f050c2c08d1e80871b7c9b787ab049500d636f86dd04960442017c6df0dba192a00fc043184200d400f802f017206aa022c11b0161010e00f802f008606ac208910307962a5457d80450c1a011c1c9959d0001010e021824d005e1cfc0d585fd1279010e57d8043168d011650185430b26008c0f04043808a06ac017873f152a1b7400f871f0086014c5de938b078e28942cb859300e20eb2029c01f0b7e2dc45f887e10baa1f543ae94432a9e0612021c02f152a191c379805300b6215c02191910686520a02dc2370c8e00bc39f81ab030a0bdc352873707a255241aa83971799014e0178a950c8e0d3c1fc80431da61a940c24043846e0c9442c885f0f7e200c87383d10085011600f802f0dba2a540228add164a2df40d5873f046e1c7c3238047078e2dcc2df8b7117161f843ea81a8808f24940118920808b2a5400f802f0dba1bbc0d5873f0e3e0a74022860d11d62bb404089b11602031c22b80ad12bd011601786dd003e1cfc38f81ab0dde242459c808113622d7c59683c708ae280c056859300e5010e017828d04aa059201ac1cf005d007e5a38043005e1c740d5869d0e2a254434b80350df6115c00f8023128a025200fc96304ba007c4a6404383561a7438e871512a22be45e4859500462bfa01dc5e70cdd00d6161802f80163092010c3911a01007e2df8a94803703a41628330801b0f1c044809f014a0da40bd817700f1002e000801b08ba006c00583cd26ca003400f814300d61d042fe86fb007206ac10180210cea00bc15f8473006a153c480815502a212da01ac7410bfa06ac1a8805a805f0f349b282030e8217f40d580391a3e07940aa815d08e624046538d090a9e12bc1a88d10801b003400d800b005e1d04023828b059e17f437d845d0cd6123a017c741008e003416785fd0df611744024021895242b43a085fd0ce9007e15389f10046062c179400b8042002c0238023001a00bc00f85d5006a18ec3218dd50176513201ac5e70016003402180470cee1d0401180390dfe017443a8c9d00a608cc4018adf044e0114041402f80161b943738b988043002c023801b005e007e00580470e82003401c8043003e1b940108b9f161a2d6c1948ce90df618ec49f8cd9057609541e8812e8043002c01180f90c9e1bfc010886a803f2c1c5aa801f18ad00be36f86970399002e01c800b0e820fe439b86a500ea21c43ae806b001a1ae401794ed000900be03a806b0e82003401d400b80ea01ac011800d00c62c24006806b00ea00bc030803500a6018c1a38b1100160344587400b80ea21ac425806b001615dc72740638e8200ee01c803a80a71d0401c8ae700773274002403580c200bc03a886b2322006c01d8053046600d48f18ae680771a7436f89f1004600e42ea924105e6081c0509197083200ec635406180ea01ac3a0800d007216f4002402f801a0d32010d56b1852370c3d6401b80721d04017800d0036008403092df079e0fe439b86a500ea21c43ae806b00460014031859329b62c22031d4db13e9018601185f3003600bc035807510d6008c3a68dc318150136605874d0c6e109c2f9402f8136008c2f98021008e1d0496f800d00360f3c01781bd07520aea017c047009a008c017893c809b003400d874100424b7c1e78023007203fc2358b6f290e46ea017c0470206196ca608047001a006c011823300ce010a010c0231341006e01189a100421a6c00d874100461bec01c893b05e6032c06680a30a3e146c223804d0dbe00bc2ea92df1c32106411582d30a821b6c0f38113071e263c0ee404d804224ec34d801b05e6032c051851b0a3e111c071800d054e1d04011803903ae01d443a880300d60d9415e85b30df6018c1e887370576227c03785c9026a19cc0d58479286a37fc856801700620134902814900c21a544718fb71c8a) (ReplayFast.packedGroup 6 0x74021401987d2149200bc00d105500562b78887004200b437e8015058600649d58f6310de007c77e8d9f0672009c00b86ef02ae083419081ad004a00aa010c021005b005400c93ab1dfa3d8c3a2828f09a6009c00b886f00464a8c0a0827305860ce46f4831b1a55008600a886f002e00649d580271da63fbc2d585a9003e0084139888702ae080c106928d0ef606b4190802b94a2390c03f84b31cda0b0483c4021803e21bc3a28db9002a05bc0138017004600442e48203004215fa013c0191dfa128422280411fdd00862c98482803308f477e863b10de0b0c00a80230dde1d144c380210cd20a3c016821d1ec60e04013802b003212640338eb1024e058410680e107f63b4c352804c805b08f40174021930e08f477e886f0dde087437e8f63005e16a4020805f09de009c0158ed300d63ac41fd8064802f3bf44378015049617ec01d823b005d005600b856f002a3bf401d802d008200847f740418e8a0b5a01dc74502de05d44b340178ade005c017801500b215bc77e85fb049e008c3778060805f23e426c801e802f15bc11e40158ade005400b80fb110d005e00a829f05860cfa00ac6ef002a0bac00b80250ade5092012c0230b560ac200bc7450ade122c4dc80158ade3d8c01186ef284a16ac2d480410196042c77e886f05861d1437d85b3130e01b4267803b003e19a414780150e3a005c6dc9395098a10a40a08de9034a0acc18d8569104a203420f8daa802f1d141478efd0cd221bc00b8745051e4a8c0ab88ec802f16a437787450f1602bc00c838105bd005602e8e09015e005c00a8019004a0d642a4802e80db0f146b240418e1e221a01dc4a91dba261ca1285a910de3bf416182bd00461bbc3a281d7099e017c03693950b920c84338857f029a00ec0208d6d002215ec6f54041802212cc2bc857b21b500ee10b84a9210a3b6c0208def01da46b43b1876523661d6468b803b048501b64c386ef095250942d4805f1dba23e2035c96710ba0aba034c0230021001e00380fc80cf001c2284063800e121a030c00709d1017e00384f480bb001c069405b800e350202ac0072385014e0038fc68097001c9264047800e24da022c007057d00de0038f66806b001c1744031800e1c7a017c0070db5009600b80190bc9006e0038749057d004e322801e802300040dc800b18cd003e02281f28013137c2708f85093211ea003c00f006e001c2af801300221b7c36486c70e261b7467e81570b92006c266866d0c7222cc00488c28037004467e8157000e157c38985c90dbe1b7468c8de70ca60a1a007c037002204fc00d8000800f1b7c36e80070cea001c007801109aa051467f40078026001c0178031004a3482018cd19002600442658034805f003c00881470dbe1b740248d1e801f003c68a402599ee1ad468f400f80261b7c36e800f005e3ad4012402f80221354849400f805e004c00880070dbe1b2436386cd0e361b7438c84cb04ae38e49359147003e1a3428b815d02a6247c01889990716003c0234031805e004c00886c71346002476e8030808f2e1467d40318e32001c38d82f500221b7c3898cff19ba0bbc6568159199e06dc83e402f80221b7c36e80311a2a00bc023801300221b7c36e84cb1a223ad449f4031802611fc0188eb5009634846628d1d1a3e15543058c58809700440ae8cfc808f004438986dd0ae605642e3403180221b7c36e8d15005f135433a4013802233f40ae8d1519fa00440ae8145002600dc01784cd1152055c38985c500161b7466888ad190900be0178013002233f40ae81451a3e33242a68d22805f1b7c00586dd1bd9004e0088cfd0e321c6c00986df0496012c9568151000e0c640a280f126de055c00480370d8e1b34375838f005d004e67e801102ba00dc00580110dbe1b740098031099a3394021d0ed16c100c60238d148027002c67e8011000e1b7c38d86dd0e3218ec021805319ee338c00982850c5a0bb418a806d02ae0e440188a9280a7010c023ccfd00221c4c6dc88b3028a230a021c037001600442638d0519c21b7c36e85e918e9004e6768d1f0d921b1c36e8d0d0c6a004a01bc011000e1c6c38c80430c2e00da021d01f002100de0088edd002233f40a8803700161c6c36e81b70086011c0298ccd1956066c51f4047800e32d465b82c51c15010e36e8b12806f33f40ab80108063001c6818cf7080e334a017c01100f633f40a2815d000e1c6c38986dd241e22940f440218a6e495200dc7132471004600d80070dbe1b740178609006200dc0088c9b19e6339c8b191c523661d8c03b84a910a619d467c40118dba00dc018802f0c12006c00386df0e361c64008824b05e20854651916319d6098c8d98763004201da01bc01b006e016a018c00719ea00c400d8037994609f46754031806e485411092ad00b2015401886df04960af465187190a3e1b7c6578d05197a4d7425481a100bd00de0038cf50023328c00d8ceb005e1b7400d801119c200dc30486df1a2e46cc3b189810043214c01040118086004464b827d19ad004614180108087001c64d8cdb04f2339a017c6df0dba00ba00dc6df0dba006c017c66d004b24fc68c401b9946010c0308021008e016c00d805c80431b7c36e84a90041006e00d8621001600ba00dc6dd0dbe0264202824b0c12346c6858ce105fe0a0c01b80250ec6)) (q (ReplayFast.packedGroup 5 0x72005c0390165001e005800705a2005e1e38026800f002c00b826d00560f1c01282a1000619dc00381210362074c0669292800f09b41e380ab0d420a94427895913860edc3cc8039000d00ae35082a50542213c1e38081077625646b88357198606c4016401780160a84149884f0006017c0088075078e005c015808107761b641a186d3005e021c39b8083010a138c38a80e1258a027c42682f5036a45ec1ad402b811a1d0402a401780160a4c00880750006173c02f86a50cfa213400b80810b22018429e805c802f005c00880750006173c00582930d4a19f4426917b00be0f1c1dd834300620b6c97c4017878e1d04393800d07761b6402a802e801b1d0402a808080170f1c1de8081001638fc032400b878e0ef4040801100ea000c02f800d0d421644030800b2a2e0102006c3c700960ee436986d9077a02040bb8077002200341cc924310fe21e48fb80471cba08640af400d81be0c4c949873c8007004415e83c7031a00d434d8003002e0a9c154800d127e0a44336936f269604048fd839920324104732830104361dd46e5802b10f201ec1fd8078805b00b4017807f062d00461e380110d3e012c02b80548023017c72d803500ae0f1c04083b512a2004404180850e561c9c391884f077a0eec14982a10db20d0c36b80e1010e027c271938310e606d47458d31023601cc11983610ba24f12008c081078e0044016802f011e1b54229869f062e15040b186048023020400840658b220192046c0390e6d022e3a480390b521e8c47a80e08113037406485ab011100f60268049046e00f202ac58f0b220152044c7a30072221200fc4bf003d00462c58010810f163400840858b5e0042041c5ad002102060bf801080ff15140084077878e01da03ec337021101e6427818080bf0f1402f806b804a000202fc05f0b22093400840238002008c035407786ae088a004c9610011007603a801d0615002e0058e3a80eb002c63a4073801631e2038c00b18b901be00582b880db002c481406b80162e4a033c00b131901960058c4680c3002c5cb405f80162d4a02ec00b189501660058bf880ab002c627404d80162d82024c00b1625010e0058be28083002c553403d80162ad201dc00b055651f463a40378046012c93b80a10d4500d60058c7a805f1624008402da8c20042015cedd22660e8a013c04b00010096350804a80430f2c02a401b83aa030c049801b0042002c6d040218126030c00d84730e92075410485b3057a0f2c0c68405009219d47d680b7006e1e9c3d287670ede0084abd8e6b01ce025c01e80331fee052c6ee40219dba00d41728ddd1fee25bc83a401d8466) (q (ReplayFast.packedGroup 3 0x1c4009801e801708cc002800f0079000e001801680131d04022862500420f2c48c80370115001e000806500d1000e38a80030d3200ea001c3c7000e000c0049475001a00c2001c009000e0f1ca3a80810dee0d3c03e83f9002201d400185cf0e2a243c39b884b0d4a215c2c880592a520102003c00700130f1c03540078002001c004872b0e620ff41fd8011078e16a4005936501c2027c48081b30766016c00c897d1202018c0a9830480331cac2e4400b8b5201a40fb859100cd00261818000800f001c3a18053009e014401480030036213c008800b0f5605dc00c808d00de06bc352815102aa0494004863b0526) (ReplayFast.packedGroup 2 0x3002a0002001c023000a001c0018001114a08046fa80890011001601180070006010c0f8804d0016478c8c887fd0fc2205c3ea8347000614240c680010b661d041019239000a01140248329038a0b2c075829300da00fc0198ee900e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34323 : (runProg 6 (evenMask 217) (s34323,get4 s34323 0) p34323).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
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
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4538 := (m.poolC true [37, 52] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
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
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h40 h42 h46 h56 h64 h76 h84 h90 h104 h106 h107 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s34323 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3617,(R (R Z7559 u40 40) u104 104),(R u1 Z5 1)⟩,⟨(R u76 Z796 76),(R Z4939 u90 90),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u127 Z1598 127),(R (R Z5611 u42 42) u106 106),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2608,Z6889,Z2608,Z2608⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z3903 u84 84),(R (R Z7718 u40 40) u104 104),(R u7 (R u1 Z195 1) 7)⟩,⟨Z980,(R Z5110 u84 84),Z980,Z980⟩,⟨Z1767,(R Z5791 u107 107),Z1767,Z1767⟩,⟨Z2748,Z7042,Z2748,Z2748⟩⟩,⟨⟨(R u1 Z389 1),(R Z4254 u90 90),Z7851,(R u1 Z389 1)⟩,⟨(R u7 Z1141 7),Z5254,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1920,(R Z6562 u28 28),Z1920,Z1920⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7213,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z641,(R (R Z4514 u42 42) u106 106),Z641,Z641⟩,⟨Z1384,Z5435,Z1384,Z1384⟩,⟨Z2334,(R Z6796 u28 28),Z2334,Z2334⟩,⟨Z3390,Z7398,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3703,(R (R Z7607 u40 40) u104 104),(R u65 Z27 65)⟩,⟨(R u65 Z843 65),(R (R Z4969 u42 42) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1643,(R (R Z5667 u42 42) u106 106),Z1643,Z1643⟩,⟨Z2646,Z6923,Z2646,Z2646⟩⟩,⟨⟨Z288,Z4080,(R Z7747 u28 28),Z288⟩,⟨Z1051,(R Z5140 u84 84),Z1051,Z1051⟩,⟨Z1814,Z6002,Z1814,Z1814⟩,⟨(R u126 Z2818 126),Z7073,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R Z4294 u90 90),(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨Z1177,Z5293,Z1177,Z1177⟩,⟨Z1977,Z6698,Z1977,Z1977⟩,⟨(R u127 Z3242 127),Z7247,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨(R u46 Z670 46),(R (R Z4582 u42 42) u106 106),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5468 u42 42) u106 106),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2406,Z6816,Z2406,Z2406⟩,⟨Z3465,(R (R (R Z7448 u28 28) u40 40) u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3786,(R Z7650 u28 28),(R u1 Z43 1)⟩,⟨Z884,(R Z5021 u107 107),Z884,Z884⟩,⟨(R u1 Z1668 1),(R (R Z5711 u42 42) u106 106),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2670,(R (R Z6954 u40 40) u104 104),Z2670,Z2670⟩⟩,⟨⟨(R u7 Z316 7),(R Z4142 u84 84),(R (R Z7782 u40 40) u104 104),(R u7 Z316 7)⟩,⟨Z1079,(R Z5167 u84 84),Z1079,Z1079⟩,⟨(R Z1843 u40 40),Z6178,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u57 Z2941 57),Z7120,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z578 76),Z4362,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5345 u90 90),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u57 Z2099 57),Z6733,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u127 (R u126 Z3293 126) 127),(R (R Z7284 u40 40) u104 104),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R u7 Z716 7),Z4650,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1499 u125 125),Z5513,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2501 u104 104) u110 110),Z6837,(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨Z3512,Z7484,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3833,(R Z7693 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z938,(R (R Z5076 u84 84) u90 90),Z938,Z938⟩,⟨(R Z1736 u42 42),(R (R Z5762 u42 42) u106 106),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2690,(R (R (R Z6996 u28 28) u40 40) u104 104),Z2690,Z2690⟩⟩,⟨⟨(R u71 Z333 71),(R Z4190 u90 90),(R (R Z7824 u40 40) u104 104),(R u71 Z333 71)⟩,⟨Z1115,(R Z5213 u107 107),Z1115,Z1115⟩,⟨(R Z1870 u104 104),(R (R Z6382 u40 40) u104 104),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z3018,(R (R Z7166 u40 40) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z594 76),Z4422,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R (R Z5380 u42 42) u90 90) u106 106),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2247,Z6767,Z2247,Z2247⟩,⟨Z3341,Z7313,Z3341,Z3341⟩⟩,⟨⟨Z758,(R Z4908 u84 84),Z758,Z758⟩,⟨(R Z1579 u63 63),(R (R Z5547 u42 42) u106 106),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u121 Z2550 121),(R (R Z6864 u40 40) u104 104),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3568,Z7515,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3633,Z7580,(R u1 Z14 1)⟩,⟨Z800,(R Z4944 u90 90),Z800,Z800⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5617 u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2613,Z6895,Z2613,Z2613⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3923,(R (R Z7725 u40 40) u104 104),(R u71 (R u65 Z221 65) 71)⟩,⟨Z989,(R Z5119 u84 84),Z989,Z989⟩,⟨Z1773,(R Z5805 u107 107),Z1773,Z1773⟩,⟨Z2761,Z7054,Z2761,Z2761⟩⟩,⟨⟨(R u65 Z415 65),(R Z4268 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1148 7),(R (R Z5269 u42 42) u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1924,Z6622,Z1924,Z1924⟩,⟨Z3117,(R (R Z7222 u40 40) u104 104),Z3117,Z3117⟩⟩,⟨⟨Z649,Z4538,Z649,Z649⟩,⟨Z1390,Z5447,Z1390,Z1390⟩,⟨(R (R Z2344 u110 110) u125 125),Z6804,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3417,Z7411,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3752,(R (R Z7624 u40 40) u104 104),(R u65 Z31 65)⟩,⟨(R u65 Z851 65),(R (R Z4992 u42 42) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1650,Z5680,Z1650,Z1650⟩,⟨Z2657,Z6932,Z2657,Z2657⟩⟩,⟨⟨Z292,Z4092,(R (R (R Z7759 u28 28) u40 40) u104 104),Z292⟩,⟨Z1058,(R (R (R (R Z5148 u42 42) u84 84) u106 106) u107 107),Z1058,Z1058⟩,⟨Z1818,Z6038,Z1818,Z1818⟩,⟨(R u127 Z2862 127),Z7078,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z493,Z4314,Z493,Z493⟩,⟨(R u56 Z1197 56),(R (R Z5318 u90 90) u107 107),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u7 Z1995 7),Z6715,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u127 Z3246 127),(R (R (R Z7252 u28 28) u40 40) u104 104),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨Z684,(R Z4594 u107 107),Z684,Z684⟩,⟨Z1475,(R Z5474 u107 107),Z1475,Z1475⟩,⟨(R u127 Z2435 127),Z6820,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3472,(R (R Z7463 u40 40) u104 104),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3801,Z7671,(R u65 Z63 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5059 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u65 Z1694 65),(R Z5717 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2674,(R (R Z6966 u40 40) u104 104),Z2674,Z2674⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4152 u42 42) u84 84) u106 106),(R (R Z7790 u40 40) u104 104),(R u71 Z320 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5181 u84 84),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1852,Z6226,Z1852,Z1852⟩,⟨(R u121 Z2951 121),(R (R (R Z7132 u28 28) u40 40) u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z4382 u42 42) u106 106),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u57 Z1244 57),(R Z5355 u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2131 u106 106) u107 107),(R (R Z6743 u40 40) u104 104),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u126 Z3306 126),Z7288,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z723 7),Z4676,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 Z1541 126),Z5525,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2506 u104 104) u110 110),(R Z6845 u28 28),(R (R Z2506 u104 104) u110 110),(R (R Z2506 u104 104) u110 110)⟩,⟨Z3521,Z7494,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3858,Z7698,(R u71 (R u65 Z125 65) 71)⟩,⟨Z958,(R (R Z5080 u84 84) u90 90),Z958,Z958⟩,⟨Z1744,(R (R Z5768 u42 42) u106 106),Z1744,Z1744⟩,⟨Z2706,(R (R Z7011 u40 40) u104 104),Z2706,Z2706⟩⟩,⟨⟨(R u7 Z337 7),Z4206,Z7829,(R u7 Z337 7)⟩,⟨Z1121,Z5227,Z1121,Z1121⟩,⟨Z1894,(R Z6410 u28 28),Z1894,Z1894⟩,⟨(R u57 Z3032 57),Z7179,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z598 76),Z4442,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1353,(R Z5391 u90 90),Z1353,Z1353⟩,⟨(R Z2267 u12 12),Z6772,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3355,(R Z7333 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R Z779 u12 12),(R Z4915 u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u127 Z1583 127),Z5564,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2576,Z6868,Z2576,Z2576⟩,⟨Z3589,(R (R (R Z7526 u28 28) u40 40) u104 104),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3645,Z7586,(R u65 Z19 65)⟩,⟨Z804,Z4952,Z804,Z804⟩,⟨Z1634,Z5648,Z1634,Z1634⟩,⟨Z2625,Z6902,Z2625,Z2625⟩⟩,⟨⟨Z247,Z3967,Z7732,Z247⟩,⟨(R Z996 u28 28),(R Z5123 u84 84),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1788,Z5833,Z1788,Z1788⟩,⟨(R Z2769 u125 125),Z7059,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4276 u42 42) u90 90) u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1163 71),(R (R Z5273 u42 42) u106 106),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1957,Z6646,Z1957,Z1957⟩,⟨Z3121,(R Z7228 u28 28),Z3121,Z3121⟩⟩,⟨⟨Z654,(R (R (R Z4556 u42 42) u106 106) u107 107),Z654,Z654⟩,⟨(R u76 Z1426 76),Z5456,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z6808 u28 28),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3427,Z7423,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z35,Z3763,Z7632,Z35⟩,⟨Z859,Z5010,Z859,Z859⟩,⟨Z1654,Z5689,Z1654,Z1654⟩,⟨Z2661,Z6937,Z2661,Z2661⟩⟩,⟨⟨Z296,Z4114,(R Z7764 u28 28),Z296⟩,⟨Z1067,(R (R (R Z5152 u42 42) u84 84) u106 106),Z1067,Z1067⟩,⟨Z1826,Z6086,Z1826,Z1826⟩,⟨(R u127 Z2869 127),Z7095,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z4330 u42 42) u106 106),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1203,(R Z5332 u90 90),Z1203,Z1203⟩,⟨(R u71 Z2018 71),Z6719,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u127 Z3256 127),Z7263,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z701 u110 110),(R Z4614 u107 107),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1484,Z5482,Z1484,Z1484⟩,⟨(R Z2449 u107 107),Z6825,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3493,(R (R Z7469 u40 40) u104 104),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3809,(R (R Z7680 u40 40) u104 104),(R u65 Z67 65)⟩,⟨(R Z915 u90 90),(R (R (R Z5063 u42 42) u84 84) u106 106),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u65 Z1701 65),Z5748,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u56 Z2678 56),Z6978,(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4162 u84 84),Z7801,(R u71 Z325 71)⟩,⟨Z1106,(R (R (R Z5198 u42 42) u90 90) u106 106),Z1106,Z1106⟩,⟨Z1859,(R (R Z6330 u40 40) u104 104),Z1859,Z1859⟩,⟨(R u121 Z2956 121),(R (R Z7147 u40 40) u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z586 76),Z4396,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u121 Z1276 121),(R Z5366 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2200,Z6752,Z2200,Z2200⟩,⟨Z3323,Z7295,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z739 71),Z4688,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1553,Z5534,Z1553,Z1553⟩,⟨(R u57 Z2518 57),Z6850,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3528,Z7500,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3862,(R (R Z7707 u40 40) u104 104),(R Z162 u12 12)⟩,⟨(R Z967 u84 84),(R (R Z5086 u84 84) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1757,(R (R Z5774 u42 42) u106 106),Z1757,Z1757⟩,⟨(R Z2716 u84 84),(R (R Z7022 u40 40) u104 104),(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4216 u42 42) u106 106),(R (R Z7836 u40 40) u104 104),(R u71 Z361 71)⟩,⟨Z1126,(R Z5238 u107 107),Z1126,Z1126⟩,⟨Z1900,Z6446,Z1900,Z1900⟩,⟨(R u121 Z3046 121),Z7200,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z621,(R (R Z4474 u42 42) u106 106),Z621,Z621⟩,⟨(R Z1364 u28 28),(R Z5413 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u76 Z2288 76),Z6780,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3375,(R (R Z7348 u40 40) u104 104),Z3375,Z3375⟩⟩,⟨⟨(R Z784 u12 12),Z4925,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u127 Z1588 127),Z5594,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2589,(R (R Z6875 u40 40) u104 104),Z2589,Z2589⟩,⟨Z3608,(R (R Z7534 u40 40) u104 104),Z3608,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3661,(R (R (R Z7592 u28 28) u40 40) u104 104),(R u65 Z23 65)⟩,⟨(R u1 Z817 1),Z4958,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1639,(R (R (R Z5663 u42 42) u106 106) u107 107),Z1639,Z1639⟩,⟨Z2635,Z6919,Z2635,Z2635⟩⟩,⟨⟨Z269,Z4064,(R Z7739 u28 28),Z269⟩,⟨Z1041,(R Z5133 u84 84),Z1041,Z1041⟩,⟨Z1792,Z5978,Z1792,Z1792⟩,⟨(R u126 Z2806 126),Z7068,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z436,(R Z4284 u90 90),Z436,Z436⟩,⟨(R u71 Z1171 71),Z5286,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z1972 u104 104) u110 110),(R (R Z6682 u40 40) u104 104),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u126 Z3204 126),Z7240,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u46 Z661 46),(R (R Z4564 u42 42) u106 106),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z5464 u42 42) u106 106) u107 107),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6812,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3443,Z7437,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3778,Z7636,(R u1 Z39 1)⟩,⟨Z877,(R (R Z5015 u42 42) u106 106),Z877,Z877⟩,⟨Z1658,Z5703,Z1658,Z1658⟩,⟨Z2665,Z6942,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4128 u84 84) u90 90),Z7772,(R u7 Z305 7)⟩,⟨Z1074,(R (R Z5159 u84 84) u107 107),Z1074,Z1074⟩,⟨Z1833,(R Z6130 u28 28),Z1833,Z1833⟩,⟨(R (R u56 (R Z2900 u54 54) 56) u64 64),Z7107,(R (R u56 (R Z2900 u54 54) 56) u64 64),(R (R u56 (R Z2900 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u76 Z525 76),Z4342,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5340 u90 90),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u71 Z2023 71),Z6725,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u127 (R Z3260 u125 125) 127),(R (R Z7273 u40 40) u104 104),(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨Z705,Z4634,Z705,Z705⟩,⟨(R Z1495 u125 125),Z5489,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u46 Z2467 46),Z6832,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3505,(R (R Z7479 u40 40) u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3828,(R Z7689 u28 28),(R u65 Z71 65)⟩,⟨Z922,(R Z5067 u84 84),Z922,Z922⟩,⟨Z1712,(R (R (R Z5756 u42 42) u106 106) u107 107),Z1712,Z1712⟩,⟨Z2682,Z6985,Z2682,Z2682⟩⟩,⟨⟨(R u71 Z329 71),(R Z4172 u84 84),Z7813,(R u71 Z329 71)⟩,⟨Z1110,(R Z5203 u90 90),Z1110,Z1110⟩,⟨(R Z1866 u104 104),Z6354,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u121 Z2963 121),(R (R Z7158 u40 40) u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z590 76),Z4404,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R Z1282 u90 90),(R (R (R Z5375 u42 42) u90 90) u106 106),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2210,(R (R Z6759 u40 40) u104 104),Z2210,Z2210⟩,⟨Z3327,(R (R Z7302 u40 40) u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u71 Z746 71),Z4716,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1559,(R (R Z5543 u42 42) u106 106),Z1559,Z1559⟩,⟨(R u121 Z2542 121),(R (R Z6858 u40 40) u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3550,Z7505,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3868,(R (R Z7713 u40 40) u104 104),(R u76 Z182 76)⟩,⟨Z973,(R (R (R Z5105 u42 42) u84 84) u106 106),Z973,Z973⟩,⟨(R Z1762 u106 106),(R (R Z5781 u42 42) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2735,(R (R Z7030 u40 40) u104 104),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z366 71),Z4232,(R (R Z7845 u40 40) u104 104),(R u71 Z366 71)⟩,⟨(R u7 Z1132 7),Z5247,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1908,Z6526,Z1908,Z1908⟩,⟨(R u121 Z3059 121),Z7204,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z629,Z4492,Z629,Z629⟩,⟨Z1373,Z5425,Z1373,Z1373⟩,⟨(R u46 Z2302 46),(R (R Z6788 u40 40) u104 104),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3384,(R (R Z7378 u40 40) u104 104),Z3384,Z3384⟩⟩,⟨⟨(R u76 Z790 76),Z4931,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u127 Z1592 127),Z5606,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2599,Z6883,Z2599,Z2599⟩,⟨Z3613,(R (R Z7547 u40 40) u104 104),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3619,Z7562,(R u1 Z6 1)⟩,⟨(R u76 Z797 76),(R Z4940 u90 90),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1600,(R (R Z5612 u42 42) u106 106),Z1600,Z1600⟩,⟨Z2610,(R Z6891 u28 28),Z2610,Z2610⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z3911 u90 90),Z7719,(R u7 (R u1 Z205 1) 7)⟩,⟨Z982,(R Z5115 u84 84),Z982,Z982⟩,⟨Z1768,(R Z5792 u107 107),Z1768,Z1768⟩,⟨Z2749,Z7044,Z2749,Z2749⟩⟩,⟨⟨(R u1 Z392 1),(R Z4258 u90 90),Z7852,(R u1 Z392 1)⟩,⟨(R u7 Z1143 7),(R (R Z5258 u42 42) u106 106),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1921,Z6586,Z1921,Z1921⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7216,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z644,(R (R Z4516 u42 42) u106 106),Z644,Z644⟩,⟨Z1387,Z5438,Z1387,Z1387⟩,⟨Z2336,Z6799,Z2336,Z2336⟩,⟨Z3412,Z7399,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3716,(R (R Z7613 u40 40) u104 104),(R u65 Z28 65)⟩,⟨(R u65 Z845 65),Z4971,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1644,(R (R Z5668 u42 42) u106 106),Z1644,Z1644⟩,⟨Z2649,Z6925,Z2649,Z2649⟩⟩,⟨⟨Z289,(R (R Z4082 u42 42) u106 106),(R (R (R Z7749 u28 28) u40 40) u104 104),Z289⟩,⟨Z1053,(R Z5141 u84 84),Z1053,Z1053⟩,⟨(R Z1815 u107 107),(R (R Z6010 u40 40) u104 104),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R Z2821 u120 120),Z7075,(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4296 u90 90),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1182,Z5301,Z1182,Z1182⟩,⟨(R u7 Z1990 7),Z6702,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u127 Z3243 127),(R Z7248 u28 28),(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩,⟨⟨Z679,(R (R Z4584 u42 42) u106 106),Z679,Z679⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5469 u42 42) u106 106),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2427 u63 63),Z6817,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3469,(R Z7451 u28 28),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3787,Z7656,(R u1 Z44 1)⟩,⟨Z887,Z5034,Z887,Z887⟩,⟨(R u1 Z1672 1),(R (R Z5712 u42 42) u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u56 Z2671 56),Z6955,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4144 u84 84),Z7783,(R u7 Z317 7)⟩,⟨Z1082,(R Z5168 u84 84),Z1082,Z1082⟩,⟨Z1846,Z6206,Z1846,Z1846⟩,⟨(R u57 Z2946 57),Z7121,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z579 76),Z4364,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1235,(R Z5346 u90 90),Z1235,Z1235⟩,⟨(R Z2105 u42 42),Z6734,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 (R u126 Z3294 126) 127),(R (R Z7285 u40 40) u104 104),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R u7 Z719 7),Z4654,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 Z1530 126),Z5521,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2502 u104 104) u110 110),(R Z6842 u28 28),(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,⟨Z3515,Z7489,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3835,(R Z7695 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z940,(R (R Z5077 u84 84) u90 90),Z940,Z940⟩,⟨(R Z1738 u42 42),(R (R Z5763 u42 42) u106 106),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2694,(R Z6997 u28 28),Z2694,Z2694⟩⟩,⟨⟨Z334,Z4194,(R (R Z7825 u40 40) u104 104),Z334⟩,⟨Z1116,Z5214,Z1116,Z1116⟩,⟨Z1871,Z6386,Z1871,Z1871⟩,⟨(R u57 Z3020 57),Z7168,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z4430 u42 42) u106 106),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5382 u90 90) u107 107),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2248,Z6768,Z2248,Z2248⟩,⟨Z3351,Z7320,Z3351,Z3351⟩⟩,⟨⟨Z768,(R Z4909 u84 84),Z768,Z768⟩,⟨Z1580,(R (R Z5549 u42 42) u106 106),Z1580,Z1580⟩,⟨(R u121 Z2551 121),Z6865,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3570,(R (R Z7517 u40 40) u104 104),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3641,Z7581,(R u1 Z15 1)⟩,⟨(R u76 Z801 76),(R Z4945 u90 90),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5619 u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2619,(R (R Z6896 u40 40) u104 104),Z2619,Z2619⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3927,(R (R Z7726 u40 40) u104 104),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z991 u28 28),(R Z5120 u84 84),(R Z991 u28 28),(R Z991 u28 28)⟩,⟨Z1779,Z5821,Z1779,Z1779⟩,⟨Z2764,Z7055,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z418 65),(R Z4270 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1149 7),(R (R Z5270 u42 42) u106 106),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u46 Z1929 46),(R (R Z6634 u40 40) u104 104),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨Z3118,Z7223,Z3118,Z3118⟩⟩,⟨⟨Z651,Z4540,Z651,Z651⟩,⟨Z1391,Z5450,Z1391,Z1391⟩,⟨(R (R Z2345 u110 110) u125 125),Z6805,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3422,Z7412,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3753,(R (R Z7625 u40 40) u104 104),(R u65 Z32 65)⟩,⟨(R u65 Z853 65),Z5000,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1651,Z5682,Z1651,Z1651⟩,⟨Z2658,Z6933,Z2658,Z2658⟩⟩,⟨⟨Z293,Z4100,(R (R (R Z7760 u28 28) u40 40) u104 104),Z293⟩,⟨Z1060,(R (R (R Z5149 u42 42) u84 84) u106 106),Z1060,Z1060⟩,⟨Z1820,Z6046,Z1820,Z1820⟩,⟨(R u127 Z2865 127),Z7082,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z512,Z4316,Z512,Z512⟩,⟨(R u56 Z1200 56),(R Z5321 u90 90),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u7 Z1996 7),Z6716,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u127 Z3247 127),(R Z7253 u28 28),(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨Z686,(R Z4595 u107 107),Z686,Z686⟩,⟨Z1476,(R Z5475 u107 107),Z1476,Z1476⟩,⟨(R u127 Z2437 127),Z6822,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3473,Z7464,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3803,Z7672,(R u65 Z64 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5060 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u65 Z1695 65),(R Z5723 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2675,Z6969,Z2675,Z2675⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4154 u84 84) u107 107),Z7792,(R u71 Z321 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5185 u84 84),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1853,Z6234,Z1853,Z1853⟩,⟨(R u121 Z2952 121),(R (R Z7140 u40 40) u104 104),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u76 Z583 76),(R (R Z4384 u42 42) u106 106),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u57 Z1245 57),(R Z5356 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2194,Z6749,Z2194,Z2194⟩,⟨Z3317,Z7292,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z725 7),Z4678,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u126 Z1542 126),Z5527,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2507,(R Z6846 u28 28),Z2507,Z2507⟩,⟨Z3522,(R (R Z7496 u40 40) u104 104),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3859,(R (R Z7700 u40 40) u104 104),(R u71 (R u65 Z126 65) 71)⟩,⟨Z961,(R (R Z5081 u84 84) u90 90),Z961,Z961⟩,⟨Z1750,(R (R Z5769 u42 42) u106 106),Z1750,Z1750⟩,⟨(R Z2713 u120 120),Z7014,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u7 Z339 7),Z4208,Z7830,(R u7 Z339 7)⟩,⟨Z1123,Z5229,Z1123,Z1123⟩,⟨Z1897,(R (R Z6430 u40 40) u104 104),Z1897,Z1897⟩,⟨(R u57 Z3033 57),(R (R Z7183 u40 40) u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z599,Z4452,Z599,Z599⟩,⟨Z1355,(R Z5395 u90 90),Z1355,Z1355⟩,⟨Z2285,Z6773,Z2285,Z2285⟩,⟨Z3357,Z7334,Z3357,Z3357⟩⟩,⟨⟨(R Z780 u12 12),(R Z4919 u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1584,(R (R Z5588 u42 42) u106 106),Z1584,Z1584⟩,⟨(R (R Z2581 u54 54) u58 58),(R (R Z6869 u40 40) u104 104),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3591,(R Z7527 u28 28),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3647,Z7587,(R u65 Z20 65)⟩,⟨Z808,Z4954,Z808,Z808⟩,⟨Z1635,(R (R Z5653 u42 42) u106 106),Z1635,Z1635⟩,⟨Z2629,Z6905,Z2629,Z2629⟩⟩,⟨⟨Z265,(R Z4052 u84 84),(R Z7734 u28 28),Z265⟩,⟨Z1023,(R Z5125 u84 84),Z1023,Z1023⟩,⟨Z1789,Z5848,Z1789,Z1789⟩,⟨(R Z2770 u125 125),Z7061,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4278 u90 90) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1165 71),(R (R Z5275 u42 42) u106 106),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1960,(R (R Z6654 u40 40) u104 104),Z1960,Z1960⟩,⟨(R u126 Z3200 126),(R (R Z7233 u40 40) u104 104),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u46 Z656 46),(R (R Z4558 u42 42) u106 106),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1427,Z5457,Z1427,Z1427⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6809,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3428,Z7430,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3764,(R Z7633 u28 28),(R u1 Z36 1)⟩,⟨Z864,(R (R (R Z5012 u42 42) u106 106) u107 107),Z864,Z864⟩,⟨Z1655,Z5693,Z1655,Z1655⟩,⟨Z2662,Z6939,Z2662,Z2662⟩⟩,⟨⟨Z297,Z4116,(R Z7765 u28 28),Z297⟩,⟨Z1070,(R (R (R Z5153 u42 42) u84 84) u106 106),Z1070,Z1070⟩,⟨Z1827,Z6106,Z1827,Z1827⟩,⟨(R Z2874 u120 120),Z7096,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4332 u42 42) u106 106),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1210,(R Z5333 u90 90),Z1210,Z1210⟩,⟨(R u71 Z2019 71),Z6720,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u127 Z3257 127),Z7264,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z702 u110 110),Z4626,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1485,Z5483,Z1485,Z1485⟩,⟨Z2454,Z6826,Z2454,Z2454⟩,⟨Z3498,Z7472,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3823,(R (R Z7681 u40 40) u104 104),(R u65 Z68 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5064 u84 84) u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u65 Z1703 65),(R (R (R Z5753 u42 42) u106 106) u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u56 Z2679 56),Z6981,(R u56 Z2679 56),(R u56 Z2679 56)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4166 u84 84),(R (R Z7808 u40 40) u104 104),(R u71 Z326 71)⟩,⟨Z1107,(R (R Z5199 u90 90) u107 107),Z1107,Z1107⟩,⟨Z1860,Z6334,Z1860,Z1860⟩,⟨(R u121 Z2957 121),Z7150,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z587 76),Z4398,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u121 Z1277 121),(R Z5371 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2204,Z6753,Z2204,Z2204⟩,⟨Z3324,(R Z7297 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R u71 Z740 71),Z4702,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1554,Z5535,Z1554,Z1554⟩,⟨(R u121 Z2535 121),(R (R Z6851 u40 40) u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3530,Z7501,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3863,Z7708,(R Z163 u12 12)⟩,⟨(R Z968 u84 84),(R (R (R Z5092 u42 42) u84 84) u106 106),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1759 u106 106),(R (R Z5775 u42 42) u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R Z7027 u40 40) u104 104),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z362 71),Z4222,Z7838,(R u71 Z362 71)⟩,⟨Z1127,Z5239,Z1127,Z1127⟩,⟨Z1902,Z6450,Z1902,Z1902⟩,⟨(R u121 Z3048 121),Z7201,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z623,(R Z4478 u107 107),Z623,Z623⟩,⟨(R Z1365 u28 28),Z5419,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2289 u106 106) u107 107),Z6782,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3376,Z7349,Z3376,Z3376⟩⟩,⟨⟨(R u76 Z785 76),Z4926,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u127 Z1589 127),(R (R Z5598 u42 42) u106 106),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2590,(R (R Z6876 u40 40) u104 104),Z2590,Z2590⟩,⟨Z3609,Z7535,Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3663,(R Z7593 u28 28),(R u65 Z24 65)⟩,⟨(R u1 Z823 1),Z4959,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1640,(R (R Z5664 u42 42) u106 106),Z1640,Z1640⟩,⟨Z2643,Z6920,Z2643,Z2643⟩⟩,⟨⟨Z270,Z4068,(R Z7740 u28 28),Z270⟩,⟨Z1044,(R Z5134 u84 84),Z1044,Z1044⟩,⟨Z1794,Z5986,Z1794,Z1794⟩,⟨(R u126 Z2807 126),Z7069,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z440,(R Z4286 u90 90),Z440,Z440⟩,⟨(R u71 Z1172 71),Z5287,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z1974 u104 104) u110 110),(R (R Z6686 u40 40) u104 104),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u126 Z3206 126),Z7241,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z663,(R (R Z4566 u42 42) u106 106),Z663,Z663⟩,⟨Z1447,(R (R Z5465 u42 42) u106 106),Z1447,Z1447⟩,⟨(R u46 (R Z2370 u42 42) 46),(R (R Z6813 u40 40) u104 104),(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩,⟨Z3445,(R (R Z7439 u40 40) u104 104),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3780,(R (R Z7638 u40 40) u104 104),(R u1 Z40 1)⟩,⟨Z879,(R (R Z5016 u42 42) u106 106),Z879,Z879⟩,⟨Z1659,(R (R (R Z5708 u42 42) u106 106) u107 107),Z1659,Z1659⟩,⟨Z2666,Z6947,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z306 7),(R Z4130 u84 84),(R (R Z7777 u40 40) u104 104),(R u7 Z306 7)⟩,⟨Z1075,(R (R Z5163 u84 84) u107 107),Z1075,Z1075⟩,⟨Z1834,Z6138,Z1834,Z1834⟩,⟨(R (R u56 (R (R Z2902 u40 40) u54 54) 56) u64 64),(R (R Z7113 u40 40) u104 104),(R (R u56 (R (R Z2902 u40 40) u54 54) 56) u64 64),(R (R u56 (R (R Z2902 u40 40) u54 54) 56) u64 64)⟩⟩,⟨⟨(R Z545 u107 107),Z4344,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z5342 u42 42) u90 90) u106 106),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2083,(R (R Z6726 u40 40) u104 104),Z2083,Z2083⟩,⟨(R u127 (R Z3261 u125 125) 127),Z7277,(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨(R u7 Z707 7),Z4636,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1496 u125 125),Z5494,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R Z2479 u40 40) u64 64),Z6833,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3506,(R (R Z7480 u40 40) u104 104),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z87,Z3829,(R Z7690 u28 28),Z87⟩,⟨Z926,(R Z5068 u84 84),Z926,Z926⟩,⟨Z1724,(R (R (R Z5757 u42 42) u106 106) u107 107),Z1724,Z1724⟩,⟨(R u56 Z2683 56),(R (R Z6987 u40 40) u104 104),(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4176 u84 84),(R (R Z7818 u40 40) u104 104),(R u71 Z330 71)⟩,⟨Z1112,(R Z5206 u90 90),Z1112,Z1112⟩,⟨(R Z1867 u104 104),Z6358,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R Z7163 u40 40) u104 104),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u76 Z591 76),Z4406,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R (R Z1309 u28 28) u30 30),(R (R (R Z5376 u42 42) u90 90) u106 106),(R (R Z1309 u28 28) u30 30),(R (R Z1309 u28 28) u30 30)⟩,⟨Z2212,Z6764,Z2212,Z2212⟩,⟨Z3333,Z7303,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z748 71),(R Z4904 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1565,(R (R Z5544 u42 42) u106 106),Z1565,Z1565⟩,⟨(R u121 Z2544 121),Z6859,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3563,Z7508,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3875,Z7714,(R u76 Z185 76)⟩,⟨Z974,(R Z5107 u84 84),Z974,Z974⟩,⟨(R Z1763 u106 106),(R (R Z5784 u42 42) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7032,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z368 71),Z4234,(R (R Z7846 u40 40) u104 104),(R u71 Z368 71)⟩,⟨(R u7 Z1135 7),(R (R Z5248 u42 42) u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1909,(R Z6538 u28 28),Z1909,Z1909⟩,⟨Z3071,Z7207,Z3071,Z3071⟩⟩,⟨⟨Z631,Z4494,Z631,Z631⟩,⟨Z1376,Z5426,Z1376,Z1376⟩,⟨(R u46 Z2304 46),Z6793,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3385,(R (R Z7383 u40 40) u104 104),Z3385,Z3385⟩⟩,⟨⟨(R u76 Z791 76),Z4932,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u127 Z1594 127),(R (R (R Z5608 u42 42) u106 106) u107 107),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2602,Z6884,Z2602,Z2602⟩,⟨Z3614,Z7550,Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3620,Z7566,(R u1 Z12 1)⟩,⟨Z798,(R (R (R Z4942 u42 42) u90 90) u106 106),Z798,Z798⟩,⟨Z1606,(R (R Z5613 u42 42) u106 106),Z1606,Z1606⟩,⟨Z2611,Z6892,Z2611,Z2611⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3915,(R (R Z7723 u40 40) u104 104),(R u7 (R u1 Z206 1) 7)⟩,⟨Z983,(R (R (R Z5117 u42 42) u84 84) u106 106),Z983,Z983⟩,⟨Z1770,(R Z5800 u107 107),Z1770,Z1770⟩,⟨Z2757,Z7045,Z2757,Z2757⟩⟩,⟨⟨(R u1 Z396 1),(R Z4260 u90 90),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u7 Z1145 7),Z5260,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1922,(R (R Z6610 u40 40) u104 104),Z1922,Z1922⟩,⟨Z3102,(R Z7217 u28 28),Z3102,Z3102⟩⟩,⟨⟨Z646,Z4522,Z646,Z646⟩,⟨Z1388,(R (R Z5444 u42 42) u106 106),Z1388,Z1388⟩,⟨Z2339,(R (R Z6801 u40 40) u104 104),Z2339,Z2339⟩,⟨Z3413,Z7400,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3725,(R (R Z7618 u40 40) u104 104),(R u65 Z29 65)⟩,⟨(R u65 Z847 65),Z4979,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1646,(R (R Z5670 u42 42) u106 106),Z1646,Z1646⟩,⟨Z2652,(R (R Z6927 u40 40) u104 104),Z2652,Z2652⟩⟩,⟨⟨Z290,(R (R Z4084 u42 42) u106 106),(R Z7752 u28 28),Z290⟩,⟨Z1054,(R Z5144 u84 84),Z1054,Z1054⟩,⟨(R Z1816 u107 107),Z6014,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2825,Z7076,Z2825,Z2825⟩⟩,⟨⟨(R u76 Z477 76),(R Z4306 u90 90),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1193,(R Z5315 u90 90),Z1193,Z1193⟩,⟨(R u7 Z1992 7),Z6713,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u127 Z3244 127),(R Z7249 u28 28),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨Z680,(R Z4590 u107 107),Z680,Z680⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5471 u42 42) u106 106),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2429,Z6818,Z2429,Z2429⟩,⟨Z3470,(R (R Z7456 u40 40) u104 104),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3789,(R (R Z7662 u40 40) u104 104),(R u1 Z45 1)⟩,⟨Z897,Z5045,Z897,Z897⟩,⟨(R u65 Z1689 65),(R (R Z5713 u42 42) u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u56 Z2672 56),Z6957,(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4148 u84 84),(R (R Z7787 u40 40) u104 104),(R u71 Z318 71)⟩,⟨Z1088,(R Z5170 u84 84),Z1088,Z1088⟩,⟨Z1847,Z6218,Z1847,Z1847⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7123 u40 40) u104 104),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u76 Z580 76),Z4374,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u57 Z1239 57),(R Z5350 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2126 121),Z6735,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3302 126),(R (R Z7286 u40 40) u104 104),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z720 7),Z4658,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 Z1535 126),(R (R Z5522 u42 42) u106 106),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2503 u110 110),(R (R (R Z6843 u28 28) u40 40) u104 104),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3517,Z7490,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3837,(R Z7696 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z943,(R (R (R (R Z5078 u42 42) u84 84) u90 90) u106 106),Z943,Z943⟩,⟨Z1739,(R (R Z5764 u42 42) u106 106),Z1739,Z1739⟩,⟨Z2695,(R Z6999 u28 28),Z2695,Z2695⟩⟩,⟨⟨(R u7 Z335 7),Z4198,(R (R Z7826 u40 40) u104 104),(R u7 Z335 7)⟩,⟨Z1118,Z5223,Z1118,Z1118⟩,⟨Z1879,Z6394,Z1879,Z1879⟩,⟨(R u57 Z3021 57),Z7173,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z4432 u42 42) u106 106),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1341,(R (R Z5385 u90 90) u107 107),Z1341,Z1341⟩,⟨Z2250,(R Z6769 u28 28),Z2250,Z2250⟩,⟨Z3352,(R (R Z7327 u40 40) u104 104),Z3352,Z3352⟩⟩,⟨⟨Z774,(R (R (R Z4911 u42 42) u84 84) u106 106),Z774,Z774⟩,⟨Z1581,(R Z5551 u107 107),Z1581,Z1581⟩,⟨Z2556,Z6866,Z2556,Z2556⟩,⟨Z3572,Z7518,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3642,(R (R Z7583 u40 40) u104 104),(R u1 Z16 1)⟩,⟨(R u76 Z802 76),(R Z4946 u90 90),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5625,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2620,Z6897,Z2620,Z2620⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z3939 u107 107),Z7728,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z992 u28 28),(R Z5121 u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1782,Z5826,Z1782,Z1782⟩,⟨(R Z2766 u125 125),Z7056,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4272 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1158 71),(R (R Z5271 u42 42) u106 106),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1931,Z6638,Z1931,Z1931⟩,⟨Z3119,Z7225,Z3119,Z3119⟩⟩,⟨⟨Z652,Z4548,Z652,Z652⟩,⟨Z1392,Z5452,Z1392,Z1392⟩,⟨(R (R Z2346 u110 110) u125 125),Z6806,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3424,(R (R Z7418 u40 40) u104 104),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3756,Z7627,(R u65 Z33 65)⟩,⟨(R u65 Z854 65),(R (R Z5002 u42 42) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1652,Z5683,Z1652,Z1652⟩,⟨Z2659,Z6934,Z2659,Z2659⟩⟩,⟨⟨Z294,Z4104,(R (R (R Z7761 u28 28) u40 40) u104 104),Z294⟩,⟨Z1062,(R (R (R Z5150 u42 42) u84 84) u106 106),Z1062,Z1062⟩,⟨Z1821,(R Z6062 u28 28),Z1821,Z1821⟩,⟨(R u127 Z2866 127),Z7084,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R Z514 u12 12),Z4322,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u56 Z1201 56),(R Z5328 u90 90),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨(R u7 Z1997 7),Z6717,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u127 Z3254 127),(R Z7255 u28 28),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z692,(R Z4598 u107 107),Z692,Z692⟩,⟨Z1478,(R Z5479 u107 107),Z1478,Z1478⟩,⟨(R u127 Z2441 127),Z6823,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3489,Z7466,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3805,(R (R Z7673 u40 40) u104 104),(R u65 Z65 65)⟩,⟨(R Z913 u84 84),(R Z5061 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u65 Z1698 65),Z5730,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2676,Z6971,Z2676,Z2676⟩⟩,⟨⟨(R u71 Z322 71),(R Z4158 u84 84),(R (R Z7798 u40 40) u104 104),(R u71 Z322 71)⟩,⟨Z1103,(R Z5194 u90 90),Z1103,Z1103⟩,⟨Z1854,Z6294,Z1854,Z1854⟩,⟨(R u121 Z2953 121),Z7141,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4388 u107 107),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u57 Z1248 57),(R (R (R Z5363 u42 42) u90 90) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2196,Z6750,Z2196,Z2196⟩,⟨Z3319,Z7293,Z3319,Z3319⟩⟩,⟨⟨Z728,Z4680,Z728,Z728⟩,⟨(R u126 Z1546 126),Z5528,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u57 Z2509 57),(R Z6847 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3524,Z7497,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3860,Z7701,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z964 u84 84),(R (R Z5082 u84 84) u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1751,(R (R Z5770 u42 42) u106 106),Z1751,Z1751⟩,⟨(R (R Z2714 u84 84) u120 120),(R (R Z7017 u40 40) u104 104),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z340 7),Z4210,Z7831,(R u7 Z340 7)⟩,⟨Z1124,Z5235,Z1124,Z1124⟩,⟨Z1898,Z6434,Z1898,Z1898⟩,⟨(R u57 Z3034 57),Z7193,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z609,Z4462,Z609,Z609⟩,⟨Z1358,(R Z5398 u90 90),Z1358,Z1358⟩,⟨(R u76 Z2286 76),(R (R Z6774 u40 40) u104 104),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3372,Z7339,Z3372,Z3372⟩⟩,⟨⟨(R Z781 u12 12),(R Z4921 u90 90),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1585,Z5590,Z1585,Z1585⟩,⟨(R (R Z2582 u54 54) u58 58),Z6871,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3593,(R Z7529 u28 28),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3651,(R Z7588 u28 28),(R u65 Z21 65)⟩,⟨Z811,Z4955,Z811,Z811⟩,⟨Z1637,Z5659,Z1637,Z1637⟩,⟨Z2632,(R (R Z6912 u40 40) u104 104),Z2632,Z2632⟩⟩,⟨⟨Z267,(R Z4058 u90 90),(R (R (R Z7736 u28 28) u40 40) u104 104),Z267⟩,⟨Z1032,(R (R (R Z5128 u42 42) u84 84) u106 106),Z1032,Z1032⟩,⟨Z1790,Z5855,Z1790,Z1790⟩,⟨(R Z2771 u125 125),(R (R Z7063 u40 40) u104 104),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4280 u90 90) u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1167 71),(R Z5277 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1969,(R (R Z6674 u40 40) u104 104),Z1969,Z1969⟩,⟨(R u126 Z3201 126),Z7234,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z657,(R (R Z4560 u42 42) u106 106),Z657,Z657⟩,⟨(R u76 Z1430 76),Z5459,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6810,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3430,Z7433,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3775,Z7634,(R u1 Z37 1)⟩,⟨Z873,(R (R Z5013 u42 42) u106 106),Z873,Z873⟩,⟨Z1656,Z5696,Z1656,Z1656⟩,⟨Z2663,Z6940,Z2663,Z2663⟩⟩,⟨⟨Z298,(R Z4124 u84 84),(R Z7768 u28 28),Z298⟩,⟨Z1072,(R (R (R Z5155 u42 42) u84 84) u106 106),Z1072,Z1072⟩,⟨Z1828,Z6114,Z1828,Z1828⟩,⟨(R u56 Z2885 56),Z7099,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨Z519,(R Z4334 u107 107),Z519,Z519⟩,⟨Z1222,(R Z5334 u90 90),Z1222,Z1222⟩,⟨(R u71 Z2021 71),Z6722,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u127 (R Z3258 u125 125) 127),(R (R Z7267 u40 40) u104 104),(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨(R Z703 u110 110),Z4628,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1487,Z5484,Z1487,Z1487⟩,⟨(R u46 Z2458 46),(R Z6829 u28 28),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3500,Z7473,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3826,Z7683,(R u65 Z69 65)⟩,⟨Z917,(R Z5065 u84 84),Z917,Z917⟩,⟨(R u65 Z1704 65),(R (R (R Z5754 u42 42) u106 106) u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2680,(R Z6982 u28 28),Z2680,Z2680⟩⟩,⟨⟨(R u71 Z327 71),(R Z4168 u84 84),(R (R Z7810 u40 40) u104 104),(R u71 Z327 71)⟩,⟨Z1108,(R Z5200 u90 90),Z1108,Z1108⟩,⟨Z1864,Z6342,Z1864,Z1864⟩,⟨(R u121 Z2961 121),(R (R Z7153 u40 40) u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z588 76),Z4400,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u121 Z1279 121),(R (R (R (R Z5373 u42 42) u90 90) u106 106) u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2207,Z6755,Z2207,Z2207⟩,⟨Z3325,Z7298,Z3325,Z3325⟩⟩,⟨⟨(R u71 Z742 71),Z4704,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1556,Z5540,Z1556,Z1556⟩,⟨(R u121 Z2538 121),Z6852,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3531,(R Z7502 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z164,Z3864,Z7710,Z164⟩,⟨Z969,(R Z5097 u84 84),Z969,Z969⟩,⟨(R Z1760 u106 106),(R (R Z5777 u42 42) u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R (R Z2718 u84 84) u120 120),(R (R Z7028 u40 40) u104 104),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z363 71),Z4226,(R (R Z7843 u40 40) u104 104),(R u71 Z363 71)⟩,⟨Z1128,Z5241,Z1128,Z1128⟩,⟨Z1903,(R (R Z6514 u40 40) u104 104),Z1903,Z1903⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7202,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z625,Z4486,Z625,Z625⟩,⟨Z1369,(R (R Z5421 u42 42) u106 106),Z1369,Z1369⟩,⟨Z2295,Z6786,Z2295,Z2295⟩,⟨Z3378,(R (R (R Z7357 u28 28) u40 40) u104 104),Z3378,Z3378⟩⟩,⟨⟨Z787,(R (R Z4927 u42 42) u106 106),Z787,Z787⟩,⟨Z1590,Z5600,Z1590,Z1590⟩,⟨Z2596,(R (R Z6877 u40 40) u104 104),Z2596,Z2596⟩,⟨Z3610,(R (R Z7541 u40 40) u104 104),Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3665,(R Z7595 u28 28),(R u65 Z25 65)⟩,⟨(R u1 Z825 1),Z4960,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1641,(R (R Z5665 u42 42) u106 106),Z1641,Z1641⟩,⟨Z2644,Z6921,Z2644,Z2644⟩⟩,⟨⟨Z271,Z4072,(R (R (R Z7743 u28 28) u40 40) u104 104),Z271⟩,⟨Z1046,(R Z5136 u84 84),Z1046,Z1046⟩,⟨Z1797,(R Z5990 u28 28),Z1797,Z1797⟩,⟨(R u126 Z2815 126),Z7070,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z446,(R Z4290 u90 90),Z446,Z446⟩,⟨(R u71 Z1174 71),Z5288,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z1975 u110 110),Z6690,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u126 Z3208 126),(R (R Z7243 u40 40) u104 104),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u46 Z665 46),(R (R Z4570 u42 42) u106 106),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1461,(R (R Z5466 u42 42) u106 106),Z1461,Z1461⟩,⟨Z2401,Z6814,Z2401,Z2401⟩,⟨Z3446,Z7443,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3783,Z7639,(R u1 Z41 1)⟩,⟨Z881,(R (R Z5017 u42 42) u106 106),Z881,Z881⟩,⟨(R u1 Z1663 1),(R (R Z5709 u42 42) u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u56 Z2667 56),Z6948,(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4132 u84 84),Z7778,(R u7 Z314 7)⟩,⟨Z1076,(R Z5165 u84 84),Z1076,Z1076⟩,⟨Z1838,(R (R Z6150 u40 40) u104 104),Z1838,Z1838⟩,⟨(R (R u56 (R (R Z2904 u40 40) u54 54) 56) u64 64),Z7117,(R (R u56 (R (R Z2904 u40 40) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u40 40) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u76 Z575 76),Z4346,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1232 u120 120),(R (R Z5343 u90 90) u107 107),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u57 Z2095 57),Z6729,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u127 (R Z3263 u125 125) 127),(R (R Z7278 u40 40) u104 104),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R u7 Z710 7),Z4642,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1497 u125 125),Z5509,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2486,(R (R Z6834 u40 40) u104 104),Z2486,Z2486⟩,⟨Z3509,(R (R Z7481 u40 40) u104 104),Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z88,Z3830,(R Z7691 u28 28),Z88⟩,⟨Z928,(R Z5071 u84 84),Z928,Z928⟩,⟨(R Z1734 u42 42),(R (R (R Z5759 u42 42) u106 106) u107 107),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u56 Z2684 56),Z6988,(R u56 Z2684 56),(R u56 Z2684 56)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4182 u84 84),Z7821,(R u71 Z331 71)⟩,⟨Z1113,Z5210,Z1113,Z1113⟩,⟨Z1868,(R Z6362 u28 28),Z1868,Z1868⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7164 u40 40) u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u76 Z592 76),Z4408,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z5377 u42 42) u90 90) u106 106),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2213,Z6765,Z2213,Z2213⟩,⟨Z3335,Z7308,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4905 u84 84) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1574,(R (R Z5545 u42 42) u106 106),Z1574,Z1574⟩,⟨(R u121 Z2547 121),Z6861,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3564,(R Z7512 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3881,Z7716,(R Z190 u84 84)⟩,⟨Z976,(R Z5108 u84 84),Z976,Z976⟩,⟨(R Z1764 u106 106),(R Z5789 u107 107),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7037,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R Z386 u104 104),Z4236,(R (R Z7847 u40 40) u104 104),(R Z386 u104 104)⟩,⟨(R u7 Z1137 7),Z5250,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1914,(R (R (R Z6550 u28 28) u40 40) u104 104),Z1914,Z1914⟩,⟨(R (R Z3092 u58 58) u64 64),Z7208,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z632,Z4496,Z632,Z632⟩,⟨Z1378,Z5431,Z1378,Z1378⟩,⟨Z2310,Z6794,Z2310,Z2310⟩,⟨Z3386,(R (R Z7388 u40 40) u104 104),Z3386,Z3386⟩⟩,⟨⟨Z794,(R Z4937 u90 90),Z794,Z794⟩,⟨(R u127 Z1595 127),(R (R Z5609 u42 42) u106 106),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2605,Z6887,Z2605,Z2605⟩,⟨Z3615,(R (R Z7552 u40 40) u104 104),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3632,(R Z7578 u28 28),(R u1 Z13 1)⟩,⟨Z799,(R (R Z4943 u90 90) u107 107),Z799,Z799⟩,⟨Z1614,(R (R Z5615 u42 42) u106 106),Z1614,Z1614⟩,⟨Z2612,Z6894,Z2612,Z2612⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3919,(R (R Z7724 u40 40) u104 104),(R u7 (R u1 Z207 1) 7)⟩,⟨Z986,(R (R Z5118 u84 84) u107 107),Z986,Z986⟩,⟨Z1771,(R Z5802 u107 107),Z1771,Z1771⟩,⟨Z2758,(R (R Z7048 u40 40) u104 104),Z2758,Z2758⟩⟩,⟨⟨(R u1 Z398 1),(R Z4266 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1146 7),(R (R (R Z5268 u42 42) u106 106) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1923,Z6614,Z1923,Z1923⟩,⟨Z3115,Z7220,Z3115,Z3115⟩⟩,⟨⟨Z647,Z4524,Z647,Z647⟩,⟨Z1389,Z5446,Z1389,Z1389⟩,⟨(R (R Z2342 u110 110) u125 125),Z6802,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3415,(R (R Z7406 u40 40) u104 104),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3742,(R (R Z7623 u40 40) u104 104),(R u65 Z30 65)⟩,⟨(R u65 Z849 65),(R (R Z4981 u42 42) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1649,(R Z5673 u107 107),Z1649,Z1649⟩,⟨Z2655,Z6928,Z2655,Z2655⟩⟩,⟨⟨Z291,Z4090,(R (R (R Z7754 u28 28) u40 40) u104 104),Z291⟩,⟨Z1056,(R Z5146 u84 84),Z1056,Z1056⟩,⟨(R Z1817 u107 107),Z6022,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u56 Z2826 56),(R (R Z7077 u40 40) u104 104),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4308 u90 90),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u56 Z1195 56),(R (R (R Z5317 u42 42) u90 90) u106 106),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u7 Z1993 7),Z6714,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u127 Z3245 127),(R Z7250 u28 28),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨Z683,(R Z4592 u107 107),Z683,Z683⟩,⟨Z1474,(R Z5473 u107 107),Z1474,Z1474⟩,⟨(R u127 Z2430 127),(R Z6819 u28 28),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3471,Z7457,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3800,(R (R Z7668 u40 40) u104 104),(R u65 Z62 65)⟩,⟨Z909,(R (R Z5057 u84 84) u90 90),Z909,Z909⟩,⟨(R u65 Z1692 65),(R (R Z5715 u42 42) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u56 Z2673 56),Z6959,(R u56 Z2673 56),(R u56 Z2673 56)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4150 u42 42) u84 84) u106 106),(R (R Z7789 u40 40) u104 104),(R u71 Z319 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5178 u84 84),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1848,Z6222,Z1848,Z1848⟩,⟨(R u121 Z2949 121),Z7127,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u76 Z581 76),Z4378,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u57 Z1242 57),(R (R (R Z5353 u42 42) u90 90) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2128 121),Z6737,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3303 126),Z7287,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z722 7),Z4666,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 Z1536 126),Z5524,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2504 u104 104) u110 110),(R Z6844 u28 28),(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨Z3519,(R Z7491 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3854,Z7697,(R u71 (R u65 Z115 65) 71)⟩,⟨Z954,(R (R (R Z5079 u84 84) u90 90) u107 107),Z954,Z954⟩,⟨Z1741,(R (R Z5766 u42 42) u106 106),Z1741,Z1741⟩,⟨Z2700,(R (R Z7004 u40 40) u104 104),Z2700,Z2700⟩⟩,⟨⟨(R u7 Z336 7),Z4200,Z7828,(R u7 Z336 7)⟩,⟨Z1119,(R (R Z5225 u42 42) u106 106),Z1119,Z1119⟩,⟨Z1893,Z6406,Z1893,Z1893⟩,⟨(R u57 Z3022 57),Z7176,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z597 76),(R Z4434 u107 107),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1352,(R Z5390 u90 90),Z1352,Z1352⟩,⟨Z2259,Z6770,Z2259,Z2259⟩,⟨Z3353,Z7332,Z3353,Z3353⟩⟩,⟨⟨Z778,(R (R Z4912 u84 84) u107 107),Z778,Z778⟩,⟨Z1582,Z5559,Z1582,Z1582⟩,⟨Z2560,Z6867,Z2560,Z2560⟩,⟨Z3579,Z7520,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3644,Z7584,(R u1 Z18 1)⟩,⟨(R u76 Z803 76),(R Z4947 u90 90),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1633,Z5630,Z1633,Z1633⟩,⟨Z2623,Z6901,Z2623,Z2623⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3966,Z7729,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z994 u28 28),(R Z5122 u84 84),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z1787,Z5830,Z1787,Z1787⟩,⟨(R Z2767 u125 125),(R Z7058 u28 28),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4274 u42 42) u90 90) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1161 71),(R (R Z5272 u42 42) u106 106),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1956,Z6642,Z1956,Z1956⟩,⟨Z3120,Z7227,Z3120,Z3120⟩⟩,⟨⟨Z653,(R (R (R Z4554 u42 42) u106 106) u107 107),Z653,Z653⟩,⟨Z1393,(R (R Z5454 u42 42) u106 106),Z1393,Z1393⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6807,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3425,Z7419,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3762,Z7628,(R u65 Z34 65)⟩,⟨(R u65 Z856 65),(R Z5003 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1653,Z5685,Z1653,Z1653⟩,⟨Z2660,(R Z6936 u28 28),Z2660,Z2660⟩⟩,⟨⟨Z295,Z4108,(R (R (R Z7762 u28 28) u40 40) u104 104),Z295⟩,⟨Z1064,(R (R (R Z5151 u42 42) u84 84) u106 106),Z1064,Z1064⟩,⟨Z1822,(R (R Z6082 u40 40) u104 104),Z1822,Z1822⟩,⟨(R u127 Z2868 127),(R (R Z7090 u40 40) u104 104),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R Z515 u12 12),Z4326,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u56 Z1202 56),(R (R (R Z5330 u42 42) u90 90) u106 106),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u71 Z2016 71),Z6718,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u127 Z3255 127),(R (R Z7260 u40 40) u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z700 u110 110),(R Z4602 u107 107),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1481,Z5481,Z1481,Z1481⟩,⟨(R u127 Z2443 127),(R (R Z6824 u40 40) u104 104),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3491,Z7467,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3806,(R (R Z7678 u40 40) u104 104),(R u65 Z66 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5062 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u65 Z1700 65),Z5736,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u56 Z2677 56),Z6973,(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4160 u84 84),Z7799,(R u71 Z324 71)⟩,⟨Z1105,(R Z5195 u90 90),Z1105,Z1105⟩,⟨Z1858,(R Z6310 u28 28),Z1858,Z1858⟩,⟨(R u121 Z2955 121),Z7144,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z585 76),Z4394,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u121 Z1274 121),(R Z5365 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2198,Z6751,Z2198,Z2198⟩,⟨Z3321,Z7294,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z733 71),Z4686,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1547 u90 90),(R (R Z5532 u42 42) u106 106),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u57 Z2512 57),Z6849,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3527,Z7499,Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z141,Z3861,Z7706,Z141⟩,⟨(R Z966 u84 84),(R (R Z5083 u84 84) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1754,(R (R Z5772 u42 42) u106 106),Z1754,Z1754⟩,⟨(R (R Z2715 u84 84) u120 120),Z7021,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4214 u42 42) u106 106),(R (R Z7835 u40 40) u104 104),(R u7 Z342 7)⟩,⟨Z1125,(R (R Z5237 u42 42) u106 106),Z1125,Z1125⟩,⟨Z1899,Z6442,Z1899,Z1899⟩,⟨(R u127 (R u121 Z3045 121) 127),(R (R Z7197 u40 40) u104 104),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z620,Z4464,Z620,Z620⟩,⟨(R Z1363 u28 28),(R Z5406 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u76 Z2287 76),Z6779,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3373,Z7345,Z3373,Z3373⟩⟩,⟨⟨(R Z783 u12 12),Z4922,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u127 Z1586 127),Z5591,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R (R Z2586 u54 54) u58 58),(R (R Z6874 u40 40) u104 104),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3594,Z7532,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3656,(R Z7590 u28 28),(R u65 Z22 65)⟩,⟨(R u1 Z814 1),(R (R Z4956 u42 42) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1638,Z5661,Z1638,Z1638⟩,⟨Z2634,Z6918,Z2634,Z2634⟩⟩,⟨⟨Z268,(R Z4060 u90 90),(R Z7737 u28 28),Z268⟩,⟨Z1038,(R Z5132 u84 84),Z1038,Z1038⟩,⟨Z1791,Z5974,Z1791,Z1791⟩,⟨(R u126 Z2803 126),Z7064,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4282 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1169 71),Z5285,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z1971 u104 104) u110 110),(R (R Z6678 u40 40) u104 104),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u126 Z3203 126),Z7237,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u46 Z659 46),(R (R Z4562 u42 42) u106 106),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u76 Z1439 76),Z5462,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6811,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3441,Z7435,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3776,Z7635,(R u1 Z38 1)⟩,⟨Z875,(R (R Z5014 u42 42) u106 106),Z875,Z875⟩,⟨Z1657,Z5700,Z1657,Z1657⟩,⟨Z2664,(R (R Z6941 u40 40) u104 104),Z2664,Z2664⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4126 u84 84) u90 90),(R (R Z7771 u40 40) u104 104),(R u7 Z304 7)⟩,⟨Z1073,(R (R Z5157 u84 84) u107 107),Z1073,Z1073⟩,⟨Z1832,Z6126,Z1832,Z1832⟩,⟨(R (R u56 (R (R Z2899 u40 40) u54 54) 56) u64 64),(R (R Z7102 u40 40) u104 104),(R (R u56 (R (R Z2899 u40 40) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u40 40) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u76 Z522 76),Z4338,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1229 u84 84),(R Z5338 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u71 Z2022 71),Z6724,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u127 (R Z3259 u125 125) 127),Z7270,(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨(R Z704 u110 110),Z4630,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1490,Z5486,Z1490,Z1490⟩,⟨Z2461,Z6830,Z2461,Z2461⟩,⟨Z3501,(R (R Z7474 u40 40) u104 104),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3827,Z7684,(R u65 Z70 65)⟩,⟨Z919,(R Z5066 u84 84),Z919,Z919⟩,⟨Z1706,(R (R (R Z5755 u42 42) u106 106) u107 107),Z1706,Z1706⟩,⟨Z2681,Z6983,Z2681,Z2681⟩⟩,⟨⟨(R u71 Z328 71),(R Z4170 u84 84),(R (R Z7811 u40 40) u104 104),(R u71 Z328 71)⟩,⟨Z1109,(R Z5202 u90 90),Z1109,Z1109⟩,⟨(R Z1865 u104 104),Z6350,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u121 Z2962 121),Z7157,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z589 76),Z4402,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u121 Z1280 121),(R (R (R Z5374 u42 42) u90 90) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2209,Z6757,Z2209,Z2209⟩,⟨Z3326,Z7300,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z745 71),Z4714,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1558,(R (R (R Z5542 u42 42) u106 106) u107 107),Z1558,Z1558⟩,⟨(R u121 Z2541 121),Z6856,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3534,Z7503,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3866,Z7711,(R Z166 u12 12)⟩,⟨Z971,(R Z5103 u84 84),Z971,Z971⟩,⟨Z1761,(R (R Z5779 u42 42) u106 106),Z1761,Z1761⟩,⟨Z2719,(R (R Z7029 u40 40) u104 104),Z2719,Z2719⟩⟩,⟨⟨(R u71 Z365 71),Z4230,(R (R Z7844 u40 40) u104 104),(R u71 Z365 71)⟩,⟨Z1129,Z5245,Z1129,Z1129⟩,⟨Z1905,Z6518,Z1905,Z1905⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7203,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z628,Z4490,Z628,Z628⟩,⟨Z1372,Z5423,Z1372,Z1372⟩,⟨(R u46 Z2300 46),Z6787,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3382,Z7366,Z3382,Z3382⟩⟩,⟨⟨Z788,Z4929,Z788,Z788⟩,⟨Z1591,Z5601,Z1591,Z1591⟩,⟨Z2598,Z6879,Z2598,Z2598⟩,⟨Z3611,Z7544,Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3670,Z7603,(R u65 Z26 65)⟩,⟨(R u65 Z840 65),Z4961,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1642,(R (R Z5666 u42 42) u106 106),Z1642,Z1642⟩,⟨Z2645,(R Z6922 u28 28),Z2645,Z2645⟩⟩,⟨⟨Z287,Z4076,(R Z7744 u28 28),Z287⟩,⟨Z1050,(R (R (R Z5138 u42 42) u84 84) u106 106),Z1050,Z1050⟩,⟨(R Z1813 u107 107),Z5998,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u126 Z2816 126),(R Z7072 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4292 u90 90),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u71 Z1175 71),Z5290,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z1976 u104 104) u110 110),Z6694,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),Z7246,(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨(R u46 Z667 46),(R (R Z4576 u42 42) u106 106),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5467 u42 42) u106 106),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2402,Z6815,Z2402,Z2402⟩,⟨Z3447,(R Z7446 u28 28),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3784,(R Z7643 u28 28),(R u1 Z42 1)⟩,⟨Z882,(R (R Z5019 u42 42) u106 106),Z882,Z882⟩,⟨(R u1 Z1666 1),(R (R Z5710 u42 42) u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2668,Z6950,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z315 7),(R Z4136 u84 84),Z7780,(R u7 Z315 7)⟩,⟨Z1077,(R Z5166 u84 84),Z1077,Z1077⟩,⟨(R Z1841 u40 40),Z6162,(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨(R u57 Z2939 57),Z7119,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z577 76),Z4350,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5344 u90 90),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u57 Z2097 57),Z6732,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R (R Z7283 u40 40) u104 104),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R u7 Z713 7),Z4644,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1498 u125 125),(R (R Z5511 u42 42) u106 106),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2487,Z6835,Z2487,Z2487⟩,⟨Z3510,(R (R Z7482 u40 40) u104 104),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3832,(R (R (R Z7692 u28 28) u40 40) u104 104),(R u7 (R u1 Z89 1) 7)⟩,⟨Z935,(R (R Z5075 u84 84) u90 90),Z935,Z935⟩,⟨Z1735,(R (R Z5761 u42 42) u106 106),Z1735,Z1735⟩,⟨(R u56 Z2685 56),Z6991,(R u56 Z2685 56),(R u56 Z2685 56)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4184 u84 84),(R (R Z7823 u40 40) u104 104),(R u71 Z332 71)⟩,⟨Z1114,(R (R Z5212 u42 42) u106 106),Z1114,Z1114⟩,⟨(R Z1869 u104 104),Z6374,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7165 u40 40) u104 104),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u76 Z593 76),Z4416,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z5378 u42 42) u90 90) u106 106),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2242,Z6766,Z2242,Z2242⟩,⟨Z3339,Z7309,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z751 71),(R Z4906 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1578 u63 63),(R (R Z5546 u42 42) u106 106),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u121 Z2548 121),Z6863,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3566,Z7513,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z194,Z3899,Z7717,Z194⟩,⟨Z977,(R Z5109 u84 84),Z977,Z977⟩,⟨Z1765,(R Z5790 u107 107),Z1765,Z1765⟩,⟨(R (R Z2744 u54 54) u61 61),Z7038,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z387,Z4248,(R (R Z7848 u40 40) u104 104),Z387⟩,⟨(R u7 Z1139 7),Z5251,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1919,(R Z6554 u28 28),Z1919,Z1919⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z7210 u40 40) u104 104),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z635,Z4506,Z635,Z635⟩,⟨Z1381,(R (R Z5433 u42 42) u106 106),Z1381,Z1381⟩,⟨Z2332,Z6795,Z2332,Z2332⟩,⟨Z3388,(R (R Z7390 u40 40) u104 104),Z3388,Z3388⟩⟩,⟨⟨(R u76 Z795 76),(R Z4938 u90 90),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u127 Z1597 127),(R (R Z5610 u42 42) u106 106),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2607,Z6888,Z2607,Z2607⟩,⟨Z3616,(R (R Z7557 u40 40) u104 104),Z3616,Z3616⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34323 ok34323)
