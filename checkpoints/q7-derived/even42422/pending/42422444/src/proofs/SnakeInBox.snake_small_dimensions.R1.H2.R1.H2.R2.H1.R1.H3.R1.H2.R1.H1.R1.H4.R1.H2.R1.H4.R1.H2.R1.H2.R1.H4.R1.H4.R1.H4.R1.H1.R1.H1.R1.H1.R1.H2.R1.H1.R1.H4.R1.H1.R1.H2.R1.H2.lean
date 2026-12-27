import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s37509 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359067) (lf 90117) (lf 90117)) (node (lf 88255274378863047984037892) (lf 1008892084880834588) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535388921869) (lf 1144034160575987788) (lf 44535388921869) (lf 44535388921869)) (node (lf 136355080093896) (lf 7453340366678639755276) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 80999653353768227677749252) (lf 109960223064088) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1062946280693907596) (lf 139646432870440) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12544308438262509879364) (lf 9371999954911015813216) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 974947) (lf 7674593214670058078230) (lf 974947) (lf 974947))) (node (node (lf 945840594210685075) (lf 1026930675263766600) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 1392794) (lf 1116987273641558060) (lf 1392794) (lf 1392794)) (node (lf 14832853205) (lf 134702523744288) (lf 14832853205) (lf 14832853205)) (node (lf 17249018081) (lf 828755800930730020) (lf 17249018081) (lf 17249018081))) (node (node (lf 1302559) (lf 426008) (lf 1302559) (lf 1302559)) (node (lf 55531042021381) (lf 15704342580) (lf 55531042021381) (lf 55531042021381)) (node (lf 59930430971973) (lf 1103509465343000646) (lf 59930430971973) (lf 59930430971973)) (node (lf 3227943) (lf 8191246178216592326704) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1204359) (lf 3375461) (lf 1204359) (lf 1204359)) (node (lf 11745419427) (lf 981870486714155036) (lf 11745419427) (lf 11745419427)) (node (lf 7449731147) (lf 16643981388) (lf 7449731147) (lf 7449731147)) (node (lf 131407411962059) (lf 828747003763834900) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 385035) (lf 85765396856843) (lf 385035) (lf 385035)) (node (lf 12819243183) (lf 622632) (lf 12819243183) (lf 12819243183)) (node (lf 1826967) (lf 139654620758136) (lf 1826967) (lf 1826967)) (node (lf 958549) (lf 828752501724708890) (lf 958549) (lf 958549))) (node (node (lf 1237015) (lf 14227767307) (lf 1237015) (lf 1237015)) (node (lf 1564847) (lf 123156845821996) (lf 1564847) (lf 1564847)) (node (lf 140202833862875) (lf 1103490771363348516) (lf 140202833862875) (lf 140202833862875)) (node (lf 3178761) (lf 8560226089090658467876) (lf 3178761) (lf 3178761))) (node (node (lf 12819095707) (lf 123151745384472) (lf 12819095707) (lf 12819095707)) (node (lf 1468216364308684866) (lf 8412697187890150195264) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 128108474179749) (lf 6493920523659648335884) (lf 128108474179749) (lf 128108474179749)) (node (lf 3211569) (lf 999913478834339920) (lf 3211569) (lf 3211569)))) (node (node (node (lf 2483134469) (lf 3309935) (lf 2483134469) (lf 2483134469)) (node (lf 10994736874783114616842) (lf 119857237147676) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 44535523156041) (lf 8634112170965712289876) (lf 44535523156041) (lf 44535523156041)) (node (lf 15906726117) (lf 8781388850795878055956) (lf 15906726117) (lf 15906726117))) (node (node (lf 1433759) (lf 126453166161960) (lf 1433759) (lf 1433759)) (node (lf 11215908654132681342992) (lf 15301640232) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16711950537) (lf 909804098797781004) (lf 16711950537) (lf 16711950537)) (node (lf 16712016057) (lf 7674755346455666966554) (lf 16712016057) (lf 16712016057))) (node (node (lf 10404368998033136959498) (lf 15704342539) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 141300197744817) (lf 12885426228) (lf 141300197744817) (lf 141300197744817)) (node (lf 12986944728738600452128) (lf 1103503965637296166) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3326223) (lf 7305766428382346068006) (lf 3326223) (lf 3326223))) (node (node (lf 106113677910173) (lf 1144037459110920216) (lf 106113677910173) (lf 106113677910173)) (node (lf 5436416071) (lf 1117002666804346952) (lf 5436416071) (lf 5436416071)) (node (lf 131407277777063) (lf 7305604284502109274124) (lf 131407277777063) (lf 131407277777063)) (node (lf 3506497) (lf 8191291226307494019142) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1188972293469110276) (lf 3441021) (lf 1188972293469110276) (lf 1188972293469110276)) (node (lf 11068262641749675245580) (lf 94561490010152) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1008921229322158224) (lf 125358956118106) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 131407411994799) (lf 8191246162823429537812) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 11879456909) (lf 116553870114827) (lf 11879456909) (lf 11879456909)) (node (lf 1387172460461588500) (lf 1026915279751774252) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 999920078253867210) (lf 1103509461987557396) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 2089087) (lf 909828290536620064) (lf 2089087) (lf 2089087))) (node (node (lf 10478164980977407000588) (lf 109955994943512) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 14161584323) (lf 14227767348) (lf 14161584323) (lf 14161584323)) (node (lf 9445746397716005126304) (lf 134704134553680) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3375389) (lf 999900283755282474) (lf 3375389) (lf 3375389))) (node (node (lf 2886000675) (lf 1053928081825529884) (lf 2886000675) (lf 2886000675)) (node (lf 1044949476249747652) (lf 9150639012831959007304) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 66527500754985) (lf 6494019602851450667020) (lf 66527500754985) (lf 66527500754985)) (lf 3342667)))) (node (node (node (node (lf 155659) (lf 3490139) (lf 155659) (lf 155659)) (node (lf 125355869642914) (lf 1116978477548339228) (lf 125355869642914) (lf 125355869642914)) (node (lf 59928820162629) (lf 1117015860944044108) (lf 59928820162629) (lf 59928820162629)) (node (lf 59930564976683) (lf 7674737324360576057356) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 95118293082253) (lf 116553869885451) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288719403) (lf 1053947873035026472) (lf 3288719403) (lf 3288719403)) (node (lf 12544308438262509764628) (lf 128658162139236) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1007699) (lf 936849887629803542) (lf 1007699) (lf 1007699))) (node (node (lf 46732801155093) (lf 13422911560) (lf 46732801155093) (lf 46732801155093)) (node (lf 1432179870104141854) (lf 8486457131592242069548) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 14832803997) (lf 1103490771094913056) (lf 14832803997) (lf 14832803997)) (node (lf 3162371) (lf 828759099465662500) (lf 3162371) (lf 3162371))) (node (node (lf 6375612447) (lf 1053947873035026456) (lf 6375612447) (lf 6375612447)) (node (lf 125907571876035) (lf 17046683700) (lf 125907571876035) (lf 125907571876035)) (node (lf 107598678076773038304280644) (lf 1071967769841221706) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3457321) (lf 909831590682116158) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1335435) (lf 3506533) (lf 1335435) (lf 1335435)) (node (lf 26940786663461) (lf 10469605404) (lf 26940786663461) (lf 26940786663461)) (node (lf 14027448523) (lf 8412697198885266473044) (lf 14027448523) (lf 14027448523)) (node (lf 1071986469458690250) (lf 6493974571253223391252) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 9961593105864873607178) (lf 981870486713761803) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 16040452267) (lf 1026937269984591912) (lf 16040452267) (lf 16040452267)) (node (lf 14161600663) (lf 1103463281961631756) (lf 14161600663) (lf 14161600663)) (node (lf 2007253) (lf 7453250302382673575962) (lf 2007253) (lf 2007253))) (node (node (lf 152834129723415) (lf 14630469643) (lf 152834129723415) (lf 152834129723415)) (node (lf 17114325151) (lf 125355869110316) (lf 17114325151) (lf 17114325151)) (node (lf 140202833862815) (lf 1103503965503078436) (lf 140202833862815) (lf 140202833862815)) (node (lf 3293449) (lf 7453250308979743342630) (lf 3293449) (lf 3293449))) (node (node (lf 14966841503) (lf 139646433067032) (lf 14966841503) (lf 14966841503)) (node (lf 1468229558850871362) (lf 123158187999296) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 9003056068993060733092) (lf 7305577262904345001996) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3424565) (lf 7305793463174249873470) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11074117765) (lf 3375481) (lf 11074117765) (lf 11074117765)) (node (lf 129204227498147) (lf 123155772080156) (lf 129204227498147) (lf 129204227498147)) (node (lf 53331750395921) (lf 9150639019429028773972) (lf 53331750395921) (lf 53331750395921)) (node (lf 1957999) (lf 828755799856988180) (lf 1957999) (lf 1957999))) (node (node (lf 1187857) (lf 136348502523944) (lf 1187857) (lf 1187857)) (node (lf 106114751766673) (lf 15435874344) (lf 106114751766673) (lf 106114751766673)) (node (lf 104576584825608357357961290) (lf 1103464382010146836) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1007707) (lf 7305649331493499338784) (lf 1007707) (lf 1007707))) (node (node (lf 120407060603027) (lf 17046683659) (lf 120407060603027) (lf 120407060603027)) (node (lf 141300197695649) (lf 1144024264971190324) (lf 141300197695649) (lf 141300197695649)) (node (lf 17248821471) (lf 1103509463463952426) (lf 17248821471) (lf 17248821471)) (node (lf 3211543) (lf 8191246172719034187814) (lf 3211543) (lf 3211543))) (node (node (lf 123705863938193) (lf 15435874328) (lf 123705863938193) (lf 123705863938193)) (node (lf 7047094345) (lf 119860189937736) (lf 7047094345) (lf 7047094345)) (node (lf 127008828350631) (lf 7305631306099873546252) (lf 127008828350631) (lf 127008828350631)) (node (lf 3195205) (lf 8781695123058330501190) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1188989886728962064) (lf 3359103) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 97318390292645) (lf 954857684640038952) (lf 97318390292645) (lf 97318390292645)) (node (lf 5704933395) (lf 128657491050586) (lf 5704933395) (lf 5704933395)) (node (lf 140203773452463) (lf 8560289130689348747284) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14027202705) (lf 1138740) (lf 14027202705) (lf 14027202705)) (node (lf 12819161239) (lf 1144008871808237612) (lf 12819161239) (lf 12819161239)) (node (lf 1810525) (lf 1103472078725873686) (lf 1810525) (lf 1810525)) (node (lf 14093884496544902398014) (lf 7305793446681575456800) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 121506840682651) (lf 327704) (lf 121506840682651) (lf 121506840682651)) (node (lf 15235342531) (lf 14630469684) (lf 15235342531) (lf 15235342531)) (node (lf 7181492323) (lf 134706147819630) (lf 7181492323) (lf 7181492323)) (node (lf 3490077) (lf 7674737340853250474026) (lf 3490077) (lf 3490077))) (node (node (lf 11476983971) (lf 774704902915325980) (lf 11476983971) (lf 11476983971)) (node (lf 99739700883462732043010058) (lf 1008922871206674508) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 57731139051561) (lf 7674611223571009454092) (lf 57731139051561) (lf 57731139051561)) (lf 3178833)))) (node (node (node (node (lf 548883) (lf 3277151) (lf 548883) (lf 548883)) (node (lf 125355869642884) (lf 8633941003393546321948) (lf 125355869642884) (lf 125355869642884)) (node (lf 100344827939107644646129676) (lf 1117018059967332428) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 109412288176133265261412394) (lf 8191264172823892541452) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 774698310208405636) (lf 123151744958475) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3154468903) (lf 1008916274136809512) (lf 3154468903) (lf 3154468903)) (node (lf 14832804037) (lf 139653278580836) (lf 14832804037) (lf 14832804037)) (node (lf 679987) (lf 7674728322658879438870) (lf 679987) (lf 679987))) (node (node (lf 83418980732527781374738436) (lf 125353386082380) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12953575599) (lf 8265123224305089069100) (lf 12953575599) (lf 12953575599)) (node (lf 69825498701855) (lf 1103509462792863776) (lf 69825498701855) (lf 69825498701855)) (node (lf 3252619) (lf 8781442902787499622436) (lf 3252619) (lf 3252619))) (node (node (lf 4228112407) (lf 954873077803057176) (lf 4228112407) (lf 4228112407)) (node (lf 125908377182341) (lf 954868679756578880) (lf 125908377182341) (lf 125908377182341)) (node (lf 107598678076773038304034852) (lf 1103509466953613406) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3309867) (lf 1044942878038360132) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597603) (lf 3391851) (lf 1597603) (lf 1597603)) (node (lf 3288670245) (lf 8265096193911231774748) (lf 3288670245) (lf 3288670245)) (node (lf 13893198023) (lf 9371927890719907987540) (lf 13893198023) (lf 13893198023)) (node (lf 1071985919098699946) (lf 7453205263087864905748) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1433745) (lf 94560953106443) (lf 1433745) (lf 1433745)) (node (lf 1450033) (lf 1144030862041055272) (lf 1450033) (lf 1450033)) (node (lf 1745097) (lf 1103473177566429196) (lf 1745097) (lf 1745097)) (node (lf 2039929) (lf 909828290133966874) (lf 2039929) (lf 2039929))) (node (node (lf 18143619768341) (lf 1053965465221333003) (lf 18143619768341) (lf 18143619768341)) (node (lf 175926223028272) (lf 128654404042796) (lf 175926223028272) (lf 175926223028272)) (node (lf 17114587343) (lf 1103478676869480486) (lf 17114587343) (lf 17114587343)) (node (lf 3244301) (lf 855785095410728998) (lf 3244301) (lf 3244301))) (node (node (lf 35736342732825) (lf 14227767320) (lf 35736342732825) (lf 35736342732825)) (node (lf 15503777987) (lf 9371972915721065496640) (lf 15503777987) (lf 15503777987)) (node (lf 61029942616135) (lf 8559955859918876213260) (lf 61029942616135) (lf 61029942616135)) (node (lf 3162431) (lf 8560181070686570725444) (lf 3162431) (lf 3162431)))) (node (node (node (lf 13221798021) (lf 3473785) (lf 13221798021) (lf 13221798021)) (node (lf 15771984035) (lf 125354795368476) (lf 15771984035) (lf 15771984035)) (node (lf 12396644407632502292496) (lf 9372062998708729348180) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 69826438324271) (lf 891813891221798932) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 5435957261) (lf 94563100622859) (lf 5435957261) (lf 5435957261)) (node (lf 864788446912544912) (lf 16643981352) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 104576584825607806998102042) (lf 1103473178103300116) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1711434936395595868) (lf 7674593220167616217120) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 8043492070650799079562) (lf 1026906483658555416) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1153027620231053472) (lf 125351037075508) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 141302345490593) (lf 1103490772168654896) (lf 141302345490593) (lf 141302345490593)) (node (lf 3326231) (lf 8560289140584953397286) (lf 3326231) (lf 3326231))) (node (node (lf 1008894837821505680) (lf 16643981336) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 128106595147973) (lf 9371954905720602493000) (lf 128106595147973) (lf 128106595147973)) (node (lf 1044962122311188646) (lf 8560027917512914272268) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3227975) (lf 8781695128555888640080) (lf 3227975) (lf 3227975)))) (node (node (node (lf 352267) (lf 3506559) (lf 352267) (lf 352267)) (node (lf 130303739125925) (lf 11543085096) (lf 130303739125925) (lf 130303739125925)) (node (lf 14295916691) (lf 139652607492186) (lf 14295916691) (lf 14295916691)) (node (lf 1144045712696787118) (lf 7231844335302459260950) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 1812111379) (lf 981890277923356683) (lf 1812111379) (lf 1812111379)) (node (lf 12349390998) (lf 109962706092076) (lf 12349390998) (lf 12349390998)) (node (lf 6241869853) (lf 1103486372377247766) (lf 6241869853) (lf 6241869853)) (node (lf 140754603065566) (lf 8560226086891635212320) (lf 140754603065566) (lf 140754603065566))) (node (node (lf 88521223348365) (lf 981879282806915096) (lf 88521223348365) (lf 88521223348365)) (node (lf 42336097181763) (lf 15033172020) (lf 42336097181763) (lf 42336097181763)) (node (lf 15369789603) (lf 1103509464806129726) (lf 15369789603) (lf 15369789603)) (node (lf 3244321) (lf 891813893100847152) (lf 3244321) (lf 3244321))) (node (node (lf 1351717) (lf 8486276978811053899804) (lf 1351717) (lf 1351717)) (node (lf 129207314800843) (lf 14227767372) (lf 129207314800843) (lf 129207314800843)) (node (lf 136904835916005) (lf 7453277316283856453644) (lf 136904835916005) (lf 136904835916005)) (lf 3293521)))) (node (node (node (node (lf 1138821) (lf 3408225) (lf 1138821) (lf 1138821)) (node (lf 10847144907794660253730) (lf 8265042150715703230492) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 6376005711) (lf 1144040757645852748) (lf 6376005711) (lf 6376005711)) (node (lf 131407546245291) (lf 6493929535256949604372) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 253969) (lf 1138712) (lf 253969) (lf 253969)) (node (lf 7449468967) (lf 116553870311464) (lf 7449468967) (lf 7449468967)) (node (lf 1827027) (lf 9372063008604333998182) (lf 1827027) (lf 1827027)) (node (lf 16376414418) (lf 8560226081394077073430) (lf 16376414418) (lf 16376414418))) (node (node (lf 954848892909928580) (lf 139646433067019) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953575583) (lf 9150566939844758159404) (lf 12953575583) (lf 12953575583)) (node (lf 12913288357932668928030) (lf 1103478676735262756) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3416479) (lf 7305793448880598712356) (lf 3416479) (lf 3416479))) (node (node (lf 10805829783) (lf 13422362648) (lf 10805829783) (lf 10805829783)) (node (lf 8412670170696942895236) (lf 1116998268757835840) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 130307497681061) (lf 5903624713299868942348) (lf 130307497681061) (lf 130307497681061)) (node (lf 3457325) (lf 1044943977549987910) (lf 3457325) (lf 3457325)))) (node (node (node (lf 172037) (lf 3539307) (lf 172037) (lf 172037)) (node (lf 10920940892388331929636) (lf 9150539909450900865052) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 16040714439) (lf 9371954912317672259668) (lf 16040714439) (lf 16040714439)) (node (lf 7315742765) (lf 6125057704176870785044) (lf 7315742765) (lf 7315742765))) (node (node (lf 1695883) (lf 5100601355) (lf 1695883) (lf 1695883)) (node (lf 35737416605737) (lf 15033172008) (lf 35737416605737) (lf 35737416605737)) (node (lf 2040009) (lf 792710508485935116) (lf 2040009) (lf 2040009)) (node (lf 206716307144808) (lf 7305793443383040573466) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 1261025489527685140) (lf 15301640203) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 106115691389105) (lf 139649520484396) (lf 106115691389105) (lf 106115691389105)) (node (lf 53332689952801) (lf 1103486373450989606) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211535) (lf 936849888703545382) (lf 3211535) (lf 3211535))) (node (node (lf 87045020344130017658339344) (lf 14630469656) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 44535120453701) (lf 139650862661696) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407277777123) (lf 7453160222693544607756) (lf 131407277777123) (lf 131407277777123)) (node (lf 3350935) (lf 8560226106682844512324) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1630343) (lf 3219847) (lf 1630343) (lf 1630343)) (node (lf 26941055131661) (lf 9371999917527620468764) (lf 26941055131661) (lf 26941055131661)) (node (lf 123159329751240) (lf 9150593986731289870426) (lf 123159329751240) (lf 123159329751240)) (node (lf 13503584176538449985582) (lf 7674728321559367811092) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 3288604689) (lf 11543085067) (lf 3288604689) (lf 3288604689)) (node (lf 3557187603) (lf 94563100688428) (lf 3557187603) (lf 3557187603)) (node (lf 122610245066955) (lf 1103490770289606676) (lf 122610245066955) (lf 122610245066955)) (node (lf 2007277) (lf 7453250305681208459296) (lf 2007277) (lf 2007277))) (node (node (lf 15944730714125) (lf 1144000075715018776) (lf 15944730714125) (lf 15944730714125)) (node (lf 5033730115) (lf 981901273039798324) (lf 5033730115) (lf 5033730115)) (node (lf 17248821457) (lf 1103512762401538096) (lf 17248821457) (lf 17248821457)) (node (lf 3244315) (lf 8560081977201117233194) (lf 3244315) (lf 3244315))) (node (node (lf 1008911880453062800) (lf 900805692213231644) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 14027399365) (lf 9150611991234194735176) (lf 14027399365) (lf 14027399365)) (node (lf 66527500755045) (lf 7453232280287582666764) (lf 66527500755045) (lf 66527500755045)) (lf 3457353))) (node (node (node (lf 1400971) (lf 9060319243) (lf 1400971) (lf 1400971)) (node (lf 130304007577741) (lf 5100699688) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698569923) (lf 126458870415456) (lf 14698569923) (lf 14698569923)) (node (lf 1007733) (lf 7305649325995941199894) (lf 1007733) (lf 1007733))) (node (node (lf 14161191059) (lf 109960223096904) (lf 14161191059) (lf 14161191059)) (node (lf 12819194011) (lf 1008900880974053420) (lf 12819194011) (lf 12819194011)) (node (lf 6241820749) (lf 1103509462121775126) (lf 6241820749) (lf 6241820749)) (node (lf 140203706269886) (lf 7674593222366639472676) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 990879889489084564) (lf 1116987273641295896) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 46734412161093) (lf 1117018059967332404) (lf 46734412161093) (lf 46734412161093)) (node (lf 15772442819) (lf 1103503967650562116) (lf 15772442819) (lf 15772442819)) (node (lf 3227941) (lf 7305766433879904206896) (lf 3227941) (lf 3227941))) (node (node (lf 55528894308389) (lf 900805692213329948) (lf 55528894308389) (lf 55528894308389)) (node (lf 1053962173398212746) (lf 1026940568519524428) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1117020816129425608) (lf 891813890684928012) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3424597))))) (node (node (node (node (node (lf 155653) (lf 3391835) (lf 155653) (lf 155653)) (node (lf 125905692565667) (lf 1026906483658752028) (lf 125905692565667) (lf 125905692565667)) (node (lf 51132458688581) (lf 1026943867054456908) (lf 51132458688581) (lf 51132458688581)) (node (lf 136355080077512) (lf 7305793435686459179020) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 81000833945388945089052676) (lf 9060319256) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1062944631225090188) (lf 105558217064488) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12544308438262509879316) (lf 136354475212896) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 974931) (lf 7305703369191469744150) (lf 974931) (lf 974931))) (node (node (lf 1220629) (lf 1035937874518523976) (lf 1220629) (lf 1220629)) (node (lf 12752076954) (lf 1144008871808434220) (lf 12752076954) (lf 12752076954)) (node (lf 14832853149) (lf 101165808181280) (lf 14832853149) (lf 14832853149)) (node (lf 17249018049) (lf 7453250307880231714852) (lf 17249018049) (lf 17249018049))) (node (node (lf 2214846491) (lf 136347495333912) (lf 2214846491) (lf 2214846491)) (node (lf 97926090784102505085681668) (lf 1117021358502264884) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 59930430971941) (lf 1103512763877933126) (lf 59930430971941) (lf 59930430971941)) (node (lf 3260711) (lf 8560181059691454447664) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1335431) (lf 3391845) (lf 1335431) (lf 1335431)) (node (lf 15503515811) (lf 1008892084881031196) (lf 15503515811) (lf 15503515811)) (node (lf 6375989319) (lf 17046683724) (lf 6375989319) (lf 6375989319)) (node (lf 131407411962027) (lf 7453178241490100633620) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 385055) (lf 864776894657298443) (lf 385055) (lf 385055)) (node (lf 16040468655) (lf 136347495530536) (lf 16040468655) (lf 16040468655)) (node (lf 1630359) (lf 134701181263908) (lf 1630359) (lf 1630359)) (node (lf 958517) (lf 7453223280784909303834) (lf 958517) (lf 958517))) (node (node (lf 1252017190694215698) (lf 1144030862041055243) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 1564831) (lf 9150593961442522431532) (lf 1564831) (lf 1564831)) (node (lf 123710025195679) (lf 1103492970386636836) (lf 123710025195679) (lf 123710025195679)) (node (lf 3211529) (lf 8560289139485441769508) (lf 3211529) (lf 3211529))) (node (node (lf 14966579355) (lf 125351037075480) (lf 14966579355) (lf 14966579355)) (node (lf 12027736546106405347394) (lf 8634058116775067467840) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 130307497435301) (lf 828743704692031500) (lf 130307497435301) (lf 130307497435301)) (node (lf 3244337) (lf 1044949475108126800) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630618117) (lf 3342703) (lf 4630618117) (lf 4630618117)) (node (lf 10994736874783047434250) (lf 9150566931048665137180) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 53331750412365) (lf 126458065109076) (lf 53331750412365) (lf 53331750412365)) (node (lf 15906726061) (lf 828753600833699860) (lf 15906726061) (lf 15906726061))) (node (node (lf 1695903) (lf 128652189450280) (lf 1695903) (lf 1695903)) (node (lf 11215908654132681310224) (lf 1117018059967332392) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 136354475966664) (lf 936825696159399948) (lf 136354475966664) (lf 136354475966664)) (node (lf 1153058410180968632) (lf 8560226083593100328986) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 10671595675) (lf 1144042956669141003) (lf 10671595675) (lf 10671595675)) (node (lf 141300197744801) (lf 1144019866924613684) (lf 141300197744801) (lf 141300197744801)) (node (lf 1585320401323032608) (lf 1103509463195516966) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3195157) (lf 7305793449980110340134) (lf 3195157) (lf 3195157))) (node (node (lf 123705863954589) (lf 1053967664244621336) (lf 123705863954589) (lf 123705863954589)) (node (lf 7047028807) (lf 1144024264971223112) (lf 7047028807) (lf 7047028807)) (node (lf 128108608413863) (lf 7453178237092054122508) (lf 128108608413863) (lf 128108608413863)) (node (lf 3522881) (lf 8560226107782356140102) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1188989885655154692) (lf 3473789) (lf 1188989885655154692) (lf 1188989885655154692)) (node (lf 11068532859376786292772) (lf 864785690750451752) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 123159329702032) (lf 9371972930014716657754) (lf 123159329702032) (lf 123159329702032)) (node (lf 140203773485263) (lf 8560181044298291658772) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 14026940557) (lf 119852807651339) (lf 14026940557) (lf 14026940557)) (node (lf 12819308711) (lf 1053936877918650412) (lf 12819308711) (lf 12819308711)) (node (lf 999920078253867162) (lf 1044916485665652756) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 69826438225983) (lf 936849888300892192) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10478164982626875768844) (lf 123151745089560) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 15235326147) (lf 1117009263874179124) (lf 15235326147) (lf 15235326147)) (node (lf 1859683) (lf 114361558327376) (lf 1859683) (lf 1859683)) (node (lf 3391773) (lf 1044936280029069354) (lf 3391773) (lf 3391773))) (node (node (lf 11208532131) (lf 10469310492) (lf 11208532131) (lf 11208532131)) (node (lf 1663051) (lf 136352864600136) (lf 1663051) (lf 1663051)) (node (lf 57731273269289) (lf 828755799320117260) (lf 57731273269289) (lf 57731273269289)) (lf 3391821)))) (node (node (node (node (lf 286731) (lf 3539291) (lf 286731) (lf 286731)) (node (lf 1026915284114751620) (lf 1144000075715215388) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388872717) (lf 1144037459110920268) (lf 44535388872717) (lf 44535388872717)) (node (lf 61030076604459) (lf 8560181039900245147660) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 95118293049477) (lf 119855827861528) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288719399) (lf 12885426216) (lf 3288719399) (lf 3288719399)) (node (lf 14295916741) (lf 9150639028225121796196) (lf 14295916741) (lf 14295916741)) (node (lf 1007667) (lf 1044936278686892054) (lf 1007667) (lf 1007667))) (node (node (lf 46732801187861) (lf 116553870311435) (lf 46732801187861) (lf 46732801187861)) (node (lf 11732696719620923834398) (lf 8634031084182186917932) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 1008927827197329564) (lf 1103496268653133856) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3187075) (lf 7305703376888051138596) (lf 3187075) (lf 3187075))) (node (node (lf 2080595991) (lf 12885426200) (lf 2080595991) (lf 2080595991)) (node (lf 125908377182403) (lf 1144050653250650164) (lf 125908377182403) (lf 125908377182403)) (node (lf 107598678076773038304280612) (lf 1103512764146368586) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3162411) (lf 891820490707484740) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597579) (lf 3539301) (lf 1597579) (lf 1597579)) (node (lf 2751782949) (lf 1116978477548535836) (lf 2751782949) (lf 2751782949)) (node (lf 14027448519) (lf 8634058127770183745620) (lf 14027448519) (lf 14027448519)) (node (lf 1071986469458690218) (lf 828750302298767380) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1187979) (lf 1008892084880637963) (lf 1187979) (lf 1187979)) (node (lf 12819226791) (lf 1053958868151468072) (lf 12819226791) (lf 12819226791)) (node (lf 14966907031) (lf 666609718919331852) (lf 14966907031) (lf 14966907031)) (node (lf 8523817079) (lf 7674611231267590848538) (lf 8523817079) (lf 8523817079))) (node (node (lf 152834129715218) (lf 14630871130) (lf 152834129715218) (lf 152834129715218)) (node (lf 17114325151) (lf 9150611975841031946284) (lf 17114325151) (lf 17114325151)) (node (lf 14967070927) (lf 1103509463061299236) (lf 14967070927) (lf 14967070927)) (node (lf 3326217) (lf 828759099599880230) (lf 3326217) (lf 3326217))) (node (node (lf 8191210140627843104918) (lf 981901273039798296) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13893181639) (lf 9371954901322555981888) (lf 13893181639) (lf 13893181639)) (node (lf 9003074083391570215076) (lf 7453151215494289850380) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3473717) (lf 7674737351848366751806) (lf 3473717) (lf 3473717)))) (node (node (node (lf 13221601413) (lf 3408249) (lf 13221601413) (lf 13221601413)) (node (lf 15772000427) (lf 9150593952646429409308) (lf 15772000427) (lf 15772000427)) (node (lf 53331750363153) (lf 9371999948313946046548) (lf 53331750363153) (lf 53331750363153)) (node (lf 69826438324327) (lf 7453250299084138692628) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 139277) (lf 139646432772107) (lf 139277) (lf 139277)) (node (lf 864788446912544912) (lf 1144040757645852712) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 104576584825608357357961242) (lf 1103469879568367636) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1007725) (lf 8560027928508030550048) (lf 1007725) (lf 1007725))) (node (node (lf 14698127515) (lf 85764591550488) (lf 14698127515) (lf 14698127515)) (node (lf 141300197630113) (lf 116553870311476) (lf 141300197630113) (lf 141300197630113)) (node (lf 15101321377) (lf 134702523875376) (lf 15101321377) (lf 15101321377)) (node (lf 3227927) (lf 8560181054193896308774) (lf 3227927) (lf 3227927))) (node (node (lf 123708011454621) (lf 1144040757645852696) (lf 123708011454621) (lf 123708011454621)) (node (lf 12101532530700077023300) (lf 9371927884122838220872) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 131407143297191) (lf 7453205258689818394636) (lf 131407143297191) (lf 131407143297191)) (node (lf 3227973) (lf 8191291228506517274698) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1138699) (lf 3383707) (lf 1138699) (lf 1138699)) (node (lf 97318390292621) (lf 1008900880973791272) (lf 97318390292621) (lf 97318390292621)) (node (lf 1745107) (lf 9150639022727563657306) (lf 1745107) (lf 1745107)) (node (lf 1144045712696983758) (lf 7305604289999667413014) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 936845490254913676) (lf 139646432870411) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 104465954029718) (lf 8412580083304722071596) (lf 104465954029718) (lf 104465954029718)) (node (lf 6510321755) (lf 1103473178237517846) (lf 6510321755) (lf 6510321755)) (node (lf 14093884496544365527102) (lf 7674728328156437577760) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 86322065875085) (lf 94561490010136) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161633475) (lf 1117012562409111604) (lf 14161633475) (lf 14161633475)) (node (lf 15504023779) (lf 1103489673596534846) (lf 15504023779) (lf 15504023779)) (node (lf 3522845) (lf 7674755355251759988778) (lf 3522845) (lf 3522845))) (node (node (lf 15235080355) (lf 7822194192156302082076) (lf 15235080355) (lf 15235080355)) (node (lf 99740291179273090748661770) (lf 1026937269984591948) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 66527500509225) (lf 8191120057635816423436) (lf 66527500509225) (lf 66527500509225)) (lf 3211601)))) (node (node (node (node (lf 548899) (lf 3318163) (lf 548899) (lf 548899)) (node (lf 1368103) (lf 105563585773596) (lf 1368103) (lf 1368103)) (node (lf 1695823) (lf 1144039658134208588) (lf 1695823) (lf 1695823)) (node (lf 109412288167125515646877738) (lf 8560199054298754662412) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 774704907479523466) (lf 128649974185995) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 4228243499) (lf 1026930672914726952) (lf 4228243499) (lf 4228243499)) (node (lf 14832803989) (lf 128658296356966) (lf 14832803989) (lf 14832803989)) (node (lf 2007267) (lf 7674737329858134196246) (lf 2007267) (lf 2007267))) (node (node (lf 117108525670547) (lf 125351037075467) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953575583) (lf 8412697176895033917484) (lf 12953575583) (lf 12953575583)) (node (lf 69825364451407) (lf 1103512761327796256) (lf 69825364451407) (lf 69825364451407)) (node (lf 3260675) (lf 891813892295540772) (lf 3260675) (lf 3260675))) (node (node (lf 6375596055) (lf 1008916274136809496) (lf 6375596055) (lf 6375596055)) (node (lf 1026937276696404162) (lf 1026926274868248640) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 128108474425541) (lf 1103512766159634536) (lf 128108474425541) (lf 128108474425541)) (node (lf 3375405) (lf 1071964475802632260) (lf 3375405) (lf 3375405)))) (node (node (node (lf 7158066364012550996100) (lf 3441003) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727649128485) (lf 8412670146501176623132) (lf 57727649128485) (lf 57727649128485)) (node (lf 14966972619) (lf 8412724220483030745172) (lf 14966972619) (lf 14966972619)) (node (lf 1941613) (lf 7674566191972782178324) (lf 1941613) (lf 1941613))) (node (node (lf 1695889) (lf 3489988619) (lf 1695889) (lf 1695889)) (node (lf 26941189365801) (lf 14630469672) (lf 26941189365801) (lf 26941189365801)) (node (lf 2040021) (lf 1103475376589717516) (lf 2040021) (lf 2040021)) (node (lf 1693419988264583272) (lf 936849887898239002) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1677910037) (lf 15033171979) (lf 1677910037) (lf 1677910037)) (node (lf 175926223028256) (lf 9150638997438796218412) (lf 175926223028256) (lf 175926223028256)) (node (lf 17114587295) (lf 101166210785318) (lf 17114587295) (lf 17114587295)) (node (lf 3293453) (lf 882806693175001126) (lf 3293453) (lf 3293453))) (node (node (lf 53328528777241) (lf 1117009263874179096) (lf 53328528777241) (lf 53328528777241)) (node (lf 15503843527) (lf 9371981922920320254016) (lf 15503843527) (lf 15503843527)) (node (lf 61029942616103) (lf 8781316788803793485836) (lf 61029942616103) (lf 61029942616103)) (node (lf 3244351) (lf 7674755369545411149892) (lf 3244351) (lf 3244351)))) (node (node (node (lf 882795696851353733) (lf 3506553) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 8633859947400709554314) (lf 126454307012636) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12396644407632502259728) (lf 8412724223781565628506) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 69826438291535) (lf 936849887495585812) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 270353) (lf 954857684640038923) (lf 270353) (lf 270353)) (node (lf 105564995960976) (lf 17046683688) (lf 105564995960976) (lf 105564995960976)) (node (lf 122610379350171) (lf 1103478675661520916) (lf 122610379350171) (lf 122610379350171)) (node (lf 2105589) (lf 8560036935707285307424) (lf 2105589) (lf 2105589))) (node (node (lf 1286173) (lf 1053928081825431576) (lf 1286173) (lf 1286173)) (node (lf 1153027619828400288) (lf 622644) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 15101305041) (lf 1103492971191943216) (lf 15101305041) (lf 15101305041)) (node (lf 3408153) (lf 8781695105466144456742) (lf 3408153) (lf 3408153))) (node (node (lf 1008911880453079196) (lf 17046683672) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 14027399367) (lf 8486529204579442917448) (lf 14027399367) (lf 14027399367)) (node (lf 1071984270166769830) (lf 6272640659568023879692) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3260743))) (node (node (node (lf 614411) (lf 3539327) (lf 614411) (lf 614411)) (node (lf 130303739125901) (lf 1116987273641295912) (lf 130303739125901) (lf 130303739125901)) (node (lf 1794259) (lf 9372063002007264231514) (lf 1794259) (lf 1794259)) (node (lf 1144045712428351662) (lf 7305631311597431685142) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1812127763) (lf 1008911878707740736) (lf 1812127763) (lf 1812127763)) (node (lf 12752044182) (lf 9371846803936382615596) (lf 12752044182) (lf 12752044182)) (node (lf 6510321749) (lf 1103489670912180246) (lf 6510321749) (lf 6510321749)) (node (lf 140754603065534) (lf 6494001601647080685604) (lf 140754603065534) (lf 140754603065534))) (node (node (lf 121506840682637) (lf 1008900880973791256) (lf 121506840682637) (lf 121506840682637)) (node (lf 46734143692867) (lf 1144037459110920244) (lf 46734143692867) (lf 46734143692867)) (node (lf 15772475619) (lf 1103490773510832196) (lf 15772475619) (lf 15772475619)) (node (lf 3277089) (lf 909828291610361904) (lf 3277089) (lf 3277089))) (node (node (lf 29139809902627) (lf 94568469331996) (lf 29139809902627) (lf 29139809902627)) (node (lf 129207314768067) (lf 1117009263874179148) (lf 129207314768067) (lf 129207314768067)) (node (lf 128108608659657) (lf 7674638245168773726220) (lf 128108608659657) (lf 128108608659657)) (lf 3342673)))) (node (node (node (node (lf 1204357) (lf 3440993) (lf 1204357) (lf 1204357)) (node (lf 1324114368224616482) (lf 8633977032190565351452) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 7449747535) (lf 15704342604) (lf 7449747535) (lf 7449747535)) (node (lf 130307900334283) (lf 7305586274501646270484) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 385041) (lf 136348502523928) (lf 385041) (lf 385041)) (node (lf 7449600047) (lf 123151745384488) (lf 7449600047) (lf 7449600047)) (node (lf 1728711) (lf 136355146301546) (lf 1728711) (lf 1728711)) (node (lf 2007157) (lf 828750302701420570) (lf 2007157) (lf 2007157))) (node (node (lf 116558702747794) (lf 981901273039798283) (lf 116558702747794) (lf 116558702747794)) (node (lf 17114341567) (lf 9371927868729675431980) (lf 17114341567) (lf 17114341567)) (node (lf 12913288357382577569822) (lf 134702523777060) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3449251) (lf 7674728330355460833316) (lf 3449251) (lf 3449251))) (node (node (lf 12819112095) (lf 1117002666804314136) (lf 12819112095) (lf 12819112095)) (node (lf 1026937276495052932) (lf 1144019866924712000) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 125909316706469) (lf 6051198665889813790732) (lf 125909316706469) (lf 125909316706469)) (node (lf 3506477) (lf 1071965575314260038) (lf 3506477) (lf 3506477)))) (node (node (node (lf 303109) (lf 3162479) (lf 303109) (lf 303109)) (node (lf 1400875) (lf 9371900838335818137628) (lf 1400875) (lf 1400875)) (node (lf 16040845519) (lf 8634103163766457532500) (lf 16040845519) (lf 16040845519)) (node (lf 7315693645) (lf 7305649324896429572116) (lf 7315693645) (lf 7315693645))) (node (node (lf 1302663) (lf 123154362794024) (lf 1302663) (lf 1302663)) (node (lf 35737416605713) (lf 1117015860944044072) (lf 35737416605713) (lf 35737416605713)) (node (lf 15101239497) (lf 134702523580428) (lf 15101239497) (lf 15101239497)) (node (lf 17249018089) (lf 7674728324857902694426) (lf 17249018089) (lf 17249018089))) (node (node (lf 1269787) (lf 1144039658134208523) (lf 1269787) (lf 1269787)) (node (lf 106115691389089) (lf 105558217064500) (lf 106115691389089) (lf 106115691389089)) (node (lf 53332555735073) (lf 1103489671985922086) (lf 53332555735073) (lf 53332555735073)) (node (lf 3244303) (lf 999900283486847014) (lf 3244303) (lf 3244303))) (node (node (lf 87046200935750735069642768) (lf 1026943867054456856) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 57729259987013) (lf 1008916274136842312) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108608643271) (lf 7674521151578461880332) (lf 128108608643271) (lf 128108608643271)) (node (lf 3375425) (lf 8560289157077627813956) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4899151889) (lf 3375485) (lf 4899151889) (lf 4899151889)) (node (lf 24741897609229) (lf 136349911810076) (lf 24741897609229) (lf 24741897609229)) (node (lf 1008921229322158224) (lf 9371954915616207143002) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 13503584176538181550126) (lf 8191237155624174780436) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 5436088337) (lf 105557411659787) (lf 5436088337) (lf 5436088337)) (node (lf 1387172460461703204) (lf 954857684640104492) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 122610245066907) (lf 1103492969312894996) (lf 122610245066907) (lf 122610245066907)) (node (lf 2007261) (lf 7305703374689027883040) (lf 2007261) (lf 2007261))) (node (node (lf 18143888187405) (lf 94560953106456) (lf 18143888187405) (lf 18143888187405)) (node (lf 5033746499) (lf 1026937269984591924) (lf 5033746499) (lf 5033746499)) (node (lf 15101206689) (lf 134702926594110) (lf 15101206689) (lf 15101206689)) (node (lf 3277083) (lf 891813892698193962) (lf 3277083) (lf 3277083))) (node (node (lf 1335331) (lf 85767007567900) (lf 1335331) (lf 1335331)) (node (lf 128107132035269) (lf 126457259802696) (lf 128107132035269) (lf 128107132035269)) (node (lf 57731273498697) (lf 7674593209172499939340) (lf 57731273498697) (lf 57731273498697)) (lf 3162443))) (node (node (node (lf 1663115) (lf 85770966892568) (lf 1663115) (lf 1663115)) (node (lf 130303739076749) (lf 123151745187880) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698569875) (lf 9371981940512506298464) (lf 14698569875) (lf 14698569875)) (node (lf 958563) (lf 7674584207470803320854) (lf 958563) (lf 958563))) (node (node (lf 10403111059) (lf 109960491532360) (lf 10403111059) (lf 10403111059)) (node (lf 1556650) (lf 1026915279751970860) (lf 1556650) (lf 1556650)) (node (lf 6241820701) (lf 1103512760656707606) (lf 6241820701) (lf 6241820701)) (node (lf 17249067257) (lf 8191102056431446442020) (lf 17249067257) (lf 17249067257))) (node (node (lf 990879889489084556) (lf 109955995041816) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 55530505183301) (lf 1144039658134208564) (lf 55530505183301) (lf 55530505183301)) (node (lf 15772442787) (lf 1103509465208782916) (lf 15772442787) (lf 15772442787)) (node (lf 3309861) (lf 7305793455477668479024) (lf 3309861) (lf 3309861))) (node (node (lf 55528894341157) (lf 85767007666204) (lf 55528894341157) (lf 55528894341157)) (node (lf 1053962173196812426) (lf 1053962166686400588) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 136355080093924) (lf 909828289194442764) (lf 136355080093924) (lf 136355080093924)) (lf 3473749))))) (node (node (node (node (node (lf 286725) (lf 3440987) (lf 286725) (lf 286725)) (node (lf 125905692565637) (lf 1053928081825628188) (lf 125905692565637) (lf 125905692565637)) (node (lf 42336231399437) (lf 1053965465221333068) (lf 42336231399437) (lf 42336231399437)) (node (lf 1925227) (lf 7674728317161321299980) (lf 1925227) (lf 1925227))) (node (node (lf 81000834017446539126980612) (lf 5100470283) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1062946280693858444) (lf 1008911876090232872) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12544308434414017740820) (lf 139653010145376) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 974899) (lf 7674638250666331865110) (lf 974899) (lf 974899))) (node (node (lf 29139004497941) (lf 13422878792) (lf 29139004497941) (lf 29139004497941)) (node (lf 1564735) (lf 8043735273822407524396) (lf 1564735) (lf 1564735)) (node (lf 15101305045) (lf 1103486373048336416) (lf 15101305045) (lf 15101305045)) (node (lf 17248821441) (lf 8191120070829955956772) (lf 17248821441) (lf 17248821441))) (node (node (lf 2214846487) (lf 139646432870424) (lf 2214846487) (lf 2214846487)) (node (lf 97926681079912863791333380) (lf 1144042956669141044) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731139018789) (lf 1103496271471706186) (lf 57731139018789) (lf 57731139018789)) (node (lf 3309863) (lf 8781695110963702595632) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597575) (lf 3424613) (lf 1597575) (lf 1597575)) (node (lf 15503581351) (lf 1026906483658948636) (lf 15503581351) (lf 15503581351)) (node (lf 7449731143) (lf 1144050653250650188) (lf 7449731143) (lf 7449731143)) (node (lf 131407411765419) (lf 6125039689778361270292) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 647199) (lf 85767007469579) (lf 647199) (lf 647199)) (node (lf 11745452199) (lf 981901273039798312) (lf 11745452199) (lf 11745452199)) (node (lf 14967005383) (lf 134705744666728) (lf 14967005383) (lf 14967005383)) (node (lf 2040053) (lf 828753601236353050) (lf 2040053) (lf 2040053))) (node (node (lf 1252017190694215698) (lf 1008926169741606923) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 2089151) (lf 9371954890327439704108) (lf 2089151) (lf 2089151)) (node (lf 17114603743) (lf 909817292937314340) (lf 17114603743) (lf 17114603743)) (node (lf 3227913) (lf 8781695104366632828964) (lf 3227913) (lf 3227913))) (node (node (lf 12819095703) (lf 128649974611992) (lf 12819095703) (lf 12819095703)) (node (lf 1468229558448218178) (lf 119859653066816) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 9003074085041039229124) (lf 7010429357724455305228) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3309873) (lf 1044957171689521246) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4630683653) (lf 3482023) (lf 4630683653) (lf 4630683653)) (node (lf 11745468587) (lf 8412724189696705167388) (lf 11745468587) (lf 11745468587)) (node (lf 53331750395977) (lf 9150621005030519259220) (lf 53331750395977) (lf 53331750395977)) (node (lf 15906676909) (lf 7305658332095684329492) (lf 15906676909) (lf 15906676909))) (node (node (lf 1695919) (lf 327691) (lf 1695919) (lf 1695919)) (node (lf 11215908654132547092496) (lf 1144039658134208552) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1794139) (lf 1103509461450686476) (lf 1794139) (lf 1794139)) (node (lf 1040507) (lf 6125057710773940551712) (lf 1040507) (lf 1040507))) (node (node (lf 120407194837147) (lf 16643981323) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115288670369) (lf 1026930672914726964) (lf 106115288670369) (lf 106115288670369)) (node (lf 123710025212113) (lf 1103512761730449446) (lf 123710025212113) (lf 123710025212113)) (node (lf 3227925) (lf 7674728331454972461094) (lf 3227925) (lf 3227925))) (node (node (lf 123708011454623) (lf 15301640216) (lf 123708011454623) (lf 123708011454623)) (node (lf 5436416069) (lf 116561655005256) (lf 5436416069) (lf 5436416069)) (node (lf 131407143526599) (lf 6272613637970259607564) (lf 131407143526599) (lf 131407143526599)) (node (lf 3547567) (lf 8781587036667273412678) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1188989886728896516) (lf 3506557) (lf 1188989886728896516) (lf 1188989886728896516)) (node (lf 11068532857727317475340) (lf 900814488306286632) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1728595) (lf 126458467762266) (lf 1728595) (lf 1728595)) (node (lf 140203773485231) (lf 7674755343157132083220) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 11879587985) (lf 125351036878859) (lf 11879587985) (lf 11879587985)) (node (lf 12819308695) (lf 11543150636) (lf 12819308695) (lf 12819308695)) (node (lf 999920078253801626) (lf 1103512760522489876) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 14093884496544902529118) (lf 1044936279357980704) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 88521223397525) (lf 125351036780568) (lf 88521223397525) (lf 88521223397525)) (node (lf 13624729795) (lf 1144030862041055284) (lf 13624729795) (lf 13624729795)) (node (lf 6913040483) (lf 134705074077790) (lf 6913040483) (lf 6913040483)) (node (lf 3440925) (lf 1071957877793341482) (lf 3440925) (lf 3440925))) (node (node (lf 11476967587) (lf 1116978477548240924) (lf 11476967587) (lf 11476967587)) (node (lf 58829979623499) (lf 139651399532616) (lf 58829979623499) (lf 58829979623499)) (node (lf 66527500738633) (lf 7305676342096147333132) (lf 66527500738633) (lf 66527500738633)) (lf 3457357)))) (node (node (node (node (lf 548875) (lf 3162463) (lf 548875) (lf 548875)) (node (lf 125355399856260) (lf 864776895462899740) (lf 125355399856260) (lf 125355399856260)) (node (lf 100344827939109294114947140) (lf 1053967664244621388) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 109412288176133265261609034) (lf 8781541968785162420236) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 6346382602072256233604) (lf 119852807421963) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228259887) (lf 109956263641128) (lf 4228259887) (lf 4228259887)) (node (lf 14295916693) (lf 9371999957110039068772) (lf 14295916693) (lf 14295916693)) (node (lf 811091) (lf 7305766419586253045782) (lf 811091) (lf 811091))) (node (node (lf 46732801122309) (lf 119852807847947) (lf 46732801122309) (lf 46732801122309)) (node (lf 1432213954964602910) (lf 116559775957036) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 1826911) (lf 936836691678330912) (lf 1826911) (lf 1826911)) (node (lf 3195139) (lf 7453277329477995986980) (lf 3195139) (lf 3195139))) (node (node (lf 4228112411) (lf 1144019866924613656) (lf 4228112411) (lf 4228112411)) (node (lf 125908377215173) (lf 8633977051981774651456) (lf 125908377215173) (lf 125908377215173)) (node (lf 107598678058756990325784612) (lf 1103509466014089296) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3195179) (lf 909834889216999492) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1335443) (lf 3309929) (lf 1335443) (lf 1335443)) (node (lf 3288670247) (lf 1144000075715411996) (lf 3288670247) (lf 3288670247)) (node (lf 14966989007) (lf 119860995244116) (lf 14966989007) (lf 14966989007)) (node (lf 1071986469458493610) (lf 7231844334202947633172) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1187975) (lf 1026906483658555403) (lf 1187975) (lf 1187975)) (node (lf 16040452263) (lf 14227767336) (lf 16040452263) (lf 16040452263)) (node (lf 122059885166742) (lf 1103464381473275916) (lf 122059885166742) (lf 122059885166742)) (node (lf 8121147495) (lf 7453277323980437848090) (lf 8121147495) (lf 8121147495))) (node (node (lf 1237139) (lf 1144034160575987723) (lf 1237139) (lf 1237139)) (node (lf 1581121) (lf 9371972904725949218860) (lf 1581121) (lf 1581121)) (node (lf 17114587355) (lf 1103512761596231716) (lf 17114587355) (lf 17114587355)) (node (lf 3178765) (lf 7305703377987562766374) (lf 3178765) (lf 3178765))) (node (node (lf 1318945) (lf 1026937269984591896) (lf 1318945) (lf 1318945)) (node (lf 127007486189767) (lf 8634103152771341254720) (lf 127007486189767) (lf 127007486189767)) (node (lf 9003074085041038983332) (lf 7674512144379207122956) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3506485) (lf 8560181067388035842110) (lf 3506485) (lf 3506485)))) (node (node (node (lf 11074183301) (lf 3424633) (lf 11074183301) (lf 11074183301)) (node (lf 129204361715875) (lf 9371954881531346681884) (lf 129204361715875) (lf 129204361715875)) (node (lf 101553310987325458780586000) (lf 136353669906516) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 61030076833839) (lf 7674638249566820237332) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 2214731789) (lf 94561490010123) (lf 2214731789) (lf 2214731789)) (node (lf 105564995961004) (lf 15704342568) (lf 105564995961004) (lf 105564995961004)) (node (lf 104576584825608357357895706) (lf 720657312494387220) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1007709) (lf 828753601639006240) (lf 1007709) (lf 1007709))) (node (node (lf 14698143899) (lf 954848888546885656) (lf 14698143899) (lf 14698143899)) (node (lf 1153027620231119024) (lf 119852807847988) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 141302345490641) (lf 1103486374122078256) (lf 141302345490641) (lf 141302345490641)) (node (lf 3277079) (lf 8560226090190170095654) (lf 3277079) (lf 3277079))) (node (node (lf 123708011454609) (lf 15704342552) (lf 123708011454609) (lf 123708011454609)) (node (lf 114912455614661) (lf 8634085142770878251080) (lf 114912455614661) (lf 114912455614661)) (node (lf 1071984270166999238) (lf 6125057699778824273932) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3162439) (lf 8560226109981379395658) (lf 3162439) (lf 3162439)))) (node (node (node (lf 106507) (lf 3408255) (lf 106507) (lf 106507)) (node (lf 130304007577771) (lf 1026915279751708712) (lf 130304007577771) (lf 130304007577771)) (node (lf 14698586323) (lf 9371999951612480929882) (lf 14698586323) (lf 14698586323)) (node (lf 1144045712696983726) (lf 7453178242589612261398) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1204243) (lf 900825487650652224) (lf 1204243) (lf 1204243)) (node (lf 12752191654) (lf 105564659515436) (lf 12752191654) (lf 12752191654)) (node (lf 6241869909) (lf 1103478675795738646) (lf 6241869909) (lf 6241869909)) (node (lf 141304358756543) (lf 7674737335355692335136) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 121506572230805) (lf 864785690750451736) (lf 121506572230805) (lf 121506572230805)) (node (lf 15235375299) (lf 1144034160575987764) (lf 15235375299) (lf 15235375299)) (node (lf 15772459235) (lf 1103490773108179006) (lf 15772459235) (lf 15772459235)) (node (lf 3178785) (lf 8191264189316566958122) (lf 3178785) (lf 3178785))) (node (node (lf 15235113123) (lf 8043555121041219354652) (lf 15235113123) (lf 15235113123)) (node (lf 99740291233317385788735498) (lf 1035944469373550668) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13282128667113555558440) (lf 8560054939110678544396) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3244369)))) (node (node (node (node (lf 9518817198302440800260) (lf 3342687) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 56628003282983) (lf 9371810766343270563868) (lf 56628003282983) (lf 56628003282983)) (node (lf 5436465227) (lf 15435874380) (lf 5436465227) (lf 5436465227)) (node (lf 109412288176132714901618730) (lf 8781559983183671934988) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 774704907278172292) (lf 1105944) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7449468971) (lf 13422362664) (lf 7449468971) (lf 7449468971)) (node (lf 14295802005) (lf 136354877866086) (lf 14295802005) (lf 14295802005)) (node (lf 2007251) (lf 8191246163922941165590) (lf 2007251) (lf 2007251))) (node (node (lf 117108525670533) (lf 1105996) (lf 117108525670533) (lf 117108525670533)) (node (lf 17114341567) (lf 8634058105779951190060) (lf 17114341567) (lf 17114341567)) (node (lf 69825364451359) (lf 1103473179177041956) (lf 69825364451359) (lf 69825364451359)) (node (lf 3318163) (lf 936849888569327652) (lf 3318163) (lf 3318163))) (node (node (lf 6375858207) (lf 1026930672914726936) (lf 6375858207) (lf 6375858207)) (node (lf 954873085387358340) (lf 1053947873035124800) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 128108474425509) (lf 5534689831825006821388) (lf 128108474425509) (lf 128108474425509)) (node (lf 3391789) (lf 936857586492899398) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1089541) (lf 3457387) (lf 1089541) (lf 1089541)) (node (lf 7046766629) (lf 8634031075386093895708) (lf 7046766629) (lf 7046766629)) (node (lf 16040714443) (lf 123159530176596) (lf 16040714443) (lf 16040714443)) (node (lf 7315742821) (lf 8560009907512451268628) (lf 7315742821) (lf 7315742821))) (node (node (lf 1302667) (lf 109960223064104) (lf 1302667) (lf 1302667)) (node (lf 35737416622125) (lf 1026943867054456872) (lf 35737416622125) (lf 35737416622125)) (node (lf 1843401) (lf 765688910721662988) (lf 1843401) (lf 1843401)) (node (lf 1693419988264583272) (lf 1044936278955327514) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 2214797335) (lf 1117015861950873696) (lf 2214797335) (lf 2214797335)) (node (lf 1441187619047604256) (lf 9371999926323713490988) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 9371954918371161129118) (lf 134702523793446) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3326221) (lf 891813892429758502) (lf 3326221) (lf 3326221))) (node (node (lf 53330676293661) (lf 1144030862041055256) (lf 53330676293661) (lf 53330676293661)) (node (lf 8486430125394151096454) (lf 128655746220096) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 57731273252903) (lf 6272568601973985820684) (lf 57731273252903) (lf 57731273252903)) (node (lf 3277119) (lf 8560199085085080240196) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1237127) (lf 3539321) (lf 1237127) (lf 1237127)) (node (lf 1417261) (lf 128653330300956) (lf 1417261) (lf 1417261)) (node (lf 123709085573321) (lf 8634085152666482901082) (lf 123709085573321) (lf 123709085573321)) (node (lf 69826438291503) (lf 1044936278552674324) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 401425) (lf 981879282806915083) (lf 401425) (lf 401425)) (node (lf 105564995944592) (lf 1144050653250650152) (lf 105564995944592) (lf 105564995944592)) (node (lf 121510733439131) (lf 134702523645972) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105581) (lf 828755800662294560) (lf 2105581) (lf 2105581))) (node (node (lf 18143888236565) (lf 10469212184) (lf 18143888236565) (lf 18143888236565)) (node (lf 1597507) (lf 136347495530548) (lf 1597507) (lf 1597507)) (node (lf 15101304993) (lf 1103496269726875696) (lf 15101304993) (lf 15101304993)) (node (lf 3162395) (lf 828759099868315690) (lf 3162395) (lf 3162395))) (node (node (lf 8265006124671624773776) (lf 1144050653250650136) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 128107132035271) (lf 8634103157169387765832) (lf 128107132035271) (lf 128107132035271)) (node (lf 1071983720075411622) (lf 828753600296828940) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3293511))) (node (node (node (lf 1155211) (lf 9059893259) (lf 1155211) (lf 1155211)) (node (lf 97318390243469) (lf 1144008871808172072) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728707) (lf 8634103170363527299168) (lf 1728707) (lf 1728707)) (node (lf 9372022478413690945710) (lf 7674566193072293806102) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10134659219) (lf 12885426187) (lf 10134659219) (lf 10134659219)) (node (lf 16711688377) (lf 954857684640301100) (lf 16711688377) (lf 16711688377)) (node (lf 6510321741) (lf 1103490770423824406) (lf 6510321741) (lf 6510321741)) (node (lf 140754602934462) (lf 828753601907441700) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 121506572181645) (lf 1026915279751708696) (lf 121506572181645) (lf 121506572181645)) (node (lf 55530505150531) (lf 1053967664244621364) (lf 55530505150531) (lf 55530505150531)) (node (lf 15504007363) (lf 1103492972534120516) (lf 15504007363) (lf 15504007363)) (node (lf 3326241) (lf 936849889374634032) (lf 3326241) (lf 3326241))) (node (node (lf 29140078370853) (lf 9150359765465805717532) (lf 29140078370853) (lf 29140078370853)) (node (lf 981897982089117834) (lf 1144030862041055308) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 136904835915977) (lf 8560081960708442816524) (lf 136904835915977) (lf 136904835915977)) (lf 3375445)))) (node (node (node (node (lf 1335429) (lf 3490145) (lf 1335429) (lf 1335429)) (node (lf 1324114368627277863) (lf 109961632350236) (lf 1324114368627277863) (lf 1324114368627277863)) (node (lf 5302214727) (lf 1117021358502264908) (lf 5302214727) (lf 5302214727)) (node (lf 130307900334251) (lf 7674521155976508391444) (lf 130307900334251) (lf 130307900334251))) (node (node (lf 647185) (lf 139647037456408) (lf 647185) (lf 647185)) (node (lf 11879702699) (lf 125351037075496) (lf 11879702699) (lf 11879702699)) (node (lf 1728663) (lf 139653681234026) (lf 1728663) (lf 1728663)) (node (lf 991349) (lf 7305631313796454940698) (lf 991349) (lf 991349))) (node (node (lf 116558232961156) (lf 1008922871206674443) (lf 116558232961156) (lf 116558232961156)) (node (lf 140200686117039) (lf 8412724198492798189612) (lf 140200686117039) (lf 140200686117039)) (node (lf 15101321435) (lf 1103486373316771876) (lf 15101321435) (lf 15101321435)) (node (lf 3514795) (lf 7674737337554715590692) (lf 3514795) (lf 3514795))) (node (node (lf 14966595743) (lf 1144024264971190296) (lf 14966595743) (lf 14966595743)) (node (lf 1026937276696404100) (lf 8412670166292385923136) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 130307766132933) (lf 6124985642184786214924) (lf 130307766132933) (lf 130307766132933)) (node (lf 3522861) (lf 936859785516154954) (lf 3522861) (lf 3522861)))) (node (node (node (lf 565253) (lf 3244399) (lf 565253) (lf 565253)) (node (lf 10994466657705893576714) (lf 8265123215508996046876) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 8781650092566125297862) (lf 125358553464916) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7315693613) (lf 7674584206371291693076) (lf 7315693613) (lf 7315693613))) (node (node (lf 1433735) (lf 123151745089547) (lf 1433735) (lf 1433735)) (node (lf 91880723694654925561987088) (lf 1035953265466703912) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 16711950549) (lf 1103486371706159116) (lf 16711950549) (lf 16711950549)) (node (lf 141303956185273) (lf 8560172040397571784730) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10404098780955983101962) (lf 15435874315) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 141300197744825) (lf 981890277923356724) (lf 141300197744825) (lf 141300197744825)) (node (lf 1585320401457348688) (lf 1103490771497566246) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3260687) (lf 1044936279760633894) (lf 3260687) (lf 3260687))) (node (node (lf 87046201075363972919820304) (lf 1053965465221333016) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 4899528773) (lf 1026930672914759752) (lf 4899528773) (lf 4899528773)) (node (lf 128108608643239) (lf 6272586616372495335436) (lf 128108608643239) (lf 128108608643239)) (node (lf 3408193) (lf 7674755370644922777670) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4899282961) (lf 3391869) (lf 4899282961) (lf 4899282961)) (node (lf 26941055082509) (lf 139648446742556) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912791167120) (lf 8486529214475047567450) (lf 114912791167120) (lf 114912791167120)) (node (lf 140203773485287) (lf 8560172037099036901396) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 5436219409) (lf 109960223064116) (lf 5436219409) (lf 5436219409)) (node (lf 1387172460461703188) (lf 981879282806980652) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 122610245001371) (lf 1103496267847827476) (lf 122610245001371) (lf 122610245001371)) (node (lf 1941725) (lf 882806692772347936) (lf 1941725) (lf 1941725))) (node (node (lf 10478164982626875818004) (lf 3489988632) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 13356277955) (lf 1035944469373550644) (lf 13356277955) (lf 13356277955)) (node (lf 17248821409) (lf 134703329247300) (lf 17248821409) (lf 17248821409)) (node (lf 3293467) (lf 909828291207708714) (lf 3293467) (lf 3293467))) (node (node (lf 2617548835) (lf 954848888546983964) (lf 2617548835) (lf 2617548835)) (node (lf 15638012101) (lf 9371981927318366765128) (lf 15638012101) (lf 15638012101)) (node (lf 57731273498665) (lf 8560036924712169029644) (lf 57731273498665) (lf 57731273498665)) (lf 3195211))) (node (node (node (lf 1155085) (lf 9060024344) (lf 1155085) (lf 1155085)) (node (lf 792728653582860428) (lf 426024) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1744981) (lf 128657893703776) (lf 1744981) (lf 1744981)) (node (lf 958547) (lf 828753600967917590) (lf 958547) (lf 958547))) (node (node (lf 14161207443) (lf 954873081225707592) (lf 14161207443) (lf 14161207443)) (node (lf 1556634) (lf 1053936877918847020) (lf 1556634) (lf 1556634)) (node (lf 6241755165) (lf 1103472079396962336) (lf 6241755165) (lf 6241755165)) (node (lf 17249067233) (lf 8560036937906308562980) (lf 17249067233) (lf 17249067233))) (node (node (lf 990878240020267148) (lf 125351036878872) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 55531042054213) (lf 15435874356) (lf 55531042054213) (lf 55531042054213)) (node (lf 8634112179769926238370) (lf 1103512763743715396) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3162407) (lf 7674728336952530599984) (lf 3162407) (lf 3162407))) (node (node (lf 55528894275589) (lf 954848888547082268) (lf 55528894275589) (lf 55528894275589)) (node (lf 8634058124478159274122) (lf 14630469708) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 128108541542600) (lf 936849886958714892) (lf 128108541542600) (lf 128108541542600)) (lf 3490133))))) (node (node (node (node (node (lf 548869) (lf 3473755) (lf 548869) (lf 548869)) (node (lf 94569074278532) (lf 10469408796) (lf 94569074278532) (lf 94569074278532)) (node (lf 51132727140421) (lf 15033172044) (lf 51132727140421) (lf 51132727140421)) (node (lf 61030211084331) (lf 7453376395475658784780) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 86321394720901) (lf 116557292929048) (lf 86321394720901) (lf 86321394720901)) (node (lf 1433647) (lf 1026926274868150312) (lf 1433647) (lf 1433647)) (node (lf 102762974726246480931749908) (lf 126459138850916) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1007715) (lf 891813891356016662) (lf 1007715) (lf 1007715))) (node (node (lf 46731190542357) (lf 13422362635) (lf 46731190542357) (lf 46731190542357)) (node (lf 69823350956063) (lf 8412670155297269645356) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101304989) (lf 1103489671583268896) (lf 15101304989) (lf 15101304989)) (node (lf 1157564758855778496) (lf 8560054952304818077732) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 4228128799) (lf 981890277923356696) (lf 4228128799) (lf 4228128799)) (node (lf 97926681115943860034904068) (lf 16643981364) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 59930162274341) (lf 1103509465611436106) (lf 59930162274341) (lf 59930162274341)) (node (lf 3326247) (lf 891817192172601406) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1204363) (lf 3457381) (lf 1204363) (lf 1204363)) (node (lf 1035923583015338118) (lf 1053928081825824796) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449862223) (lf 8265123246295321624660) (lf 7449862223) (lf 7449862223)) (node (lf 129207851638955) (lf 6272613642368306118676) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 647215) (lf 954848888546885643) (lf 647215) (lf 647215)) (node (lf 12819226795) (lf 1008922871206674472) (lf 12819226795) (lf 12819226795)) (node (lf 14967005335) (lf 666609718516678668) (lf 14967005335) (lf 14967005335)) (node (lf 2007269) (lf 7453232287984164061210) (lf 2007269) (lf 2007269))) (node (node (lf 152833727062034) (lf 1026940568519524363) (lf 152833727062034) (lf 152833727062034)) (node (lf 17114325167) (lf 8634103141776224976940) (lf 17114325167) (lf 17114325167)) (node (lf 140202833862863) (lf 1103496268921569316) (lf 140202833862863) (lf 140202833862863)) (node (lf 3260681) (lf 828755801064947750) (lf 3260681) (lf 3260681))) (node (node (lf 14966579351) (lf 622616) (lf 14966579351) (lf 14966579351)) (node (lf 1468229558850879559) (lf 8634085138372831739968) (lf 1468229558850879559) (lf 1468229558850879559)) (node (lf 9003074085041039229092) (lf 7231790286609372577804) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3391797) (lf 1071984267011932264) (lf 3391797) (lf 3391797)))) (node (node (node (lf 10000375941) (lf 3252619) (lf 10000375941) (lf 10000375941)) (node (lf 11611234467) (lf 8634085118581622439964) (lf 11611234467) (lf 11611234467)) (node (lf 44535388905489) (lf 128657088397396) (lf 44535388905489) (lf 44535388905489)) (node (lf 130307833233580) (lf 7674593213570546450452) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 7600842271574581133446) (lf 1138728) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 106114751783085) (lf 1053968763756265512) (lf 106114751783085) (lf 106114751783085)) (node (lf 52232909840411) (lf 1103512759985618956) (lf 52232909840411) (lf 52232909840411)) (node (lf 1007723) (lf 6272631663363885400096) (lf 1007723) (lf 1007723))) (node (node (lf 10537361555) (lf 16644137080) (lf 10537361555) (lf 10537361555)) (node (lf 141300197695665) (lf 13422362676) (lf 141300197695665) (lf 141300197695665)) (node (lf 15101321425) (lf 1103478677137915946) (lf 15101321425) (lf 15101321425)) (node (lf 3162391) (lf 7674737338654227218470) (lf 3162391) (lf 3162391))) (node (node (lf 106113677893777) (lf 1144039658134208536) (lf 106113677893777) (lf 106113677893777)) (node (lf 7047028805) (lf 9150539933640156676168) (lf 7047028805) (lf 7047028805)) (node (lf 131407143526567) (lf 828750301761896460) (lf 131407143526567) (lf 131407143526567)) (node (lf 3178821) (lf 8560289158177139441734) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1188989886728962052) (lf 3539325) (lf 1188989886728962052) (lf 1188989886728962052)) (node (lf 11068532859376786243596) (lf 94563100622888) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 6107603027) (lf 9371981937213971415130) (lf 6107603027) (lf 6107603027)) (node (lf 140203773452495) (lf 8560226080294565445652) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14027071633) (lf 425995) (lf 14027071633) (lf 14027071633)) (node (lf 12416508055) (lf 1116987273641361452) (lf 12416508055) (lf 12416508055)) (node (lf 990912328639266970) (lf 1103469879702585366) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 14093884496544902529086) (lf 7305766425083811184672) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 88521223397517) (lf 128649974317080) (lf 88521223397517) (lf 88521223397517)) (node (lf 14161600707) (lf 1053962166686400564) (lf 14161600707) (lf 14161600707)) (node (lf 7181475939) (lf 134705745166440) (lf 7181475939) (lf 7181475939)) (node (lf 3473693) (lf 7305793452179133595690) (lf 3473693) (lf 3473693))) (node (node (lf 15235063971) (lf 7379472334386467536924) (lf 15235063971) (lf 15235063971)) (node (lf 58829979639883) (lf 981901273039798348) (lf 58829979639883) (lf 58829979639883)) (node (lf 66527500738601) (lf 7453250294686092181516) (lf 66527500738601) (lf 66527500738601)) (lf 3490125)))) (node (node (node (node (lf 286739) (lf 3244383) (lf 286739) (lf 286739)) (node (lf 1026915284114751620) (lf 7822284264148849655836) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 100344827939109294114947084) (lf 15301640268) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 109412288176133265261609002) (lf 7674755338759085572108) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 702640716170477700) (lf 123154362794008) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7449485359) (lf 954873077803057192) (lf 7449485359) (lf 7449485359)) (node (lf 117112149942421) (lf 136354743648356) (lf 117112149942421) (lf 117112149942421)) (node (lf 811059) (lf 7305793441184017317910) (lf 811059) (lf 811059))) (node (node (lf 83417800140907063963435012) (lf 123151745384459) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1581247) (lf 9371900847131911159852) (lf 1581247) (lf 1581247)) (node (lf 69825498701915) (lf 1103503965234642976) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227907) (lf 8560081973902582349860) (lf 3227907) (lf 3227907))) (node (node (lf 6375596059) (lf 109956263641112) (lf 6375596059) (lf 6375596059)) (node (lf 125907571875973) (lf 109964048269376) (lf 125907571875973) (lf 125907571875973)) (node (lf 107598678076771388835266596) (lf 1103512764549021776) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3244331) (lf 936856486981271620) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597587) (lf 3359083) (lf 1597587) (lf 1597587)) (node (lf 7046766631) (lf 8043735265026314502172) (lf 7046766631) (lf 7046766631)) (node (lf 16040730831) (lf 9150566961834990714964) (lf 16040730831) (lf 16040730831)) (node (lf 1062978719843958954) (lf 7305631310497920057364) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1302673) (lf 10469212171) (lf 1302673) (lf 1302673)) (node (lf 16040583343) (lf 1117009263874179112) (lf 16040583343) (lf 16040583343)) (node (lf 1843413) (lf 1103472078054785036) (lf 1843413) (lf 1843413)) (node (lf 8523800679) (lf 891813891624452122) (lf 8523800679) (lf 8523800679))) (node (node (lf 1302679) (lf 1026943867054456843) (lf 1302679) (lf 1302679)) (node (lf 35738356162593) (lf 126455380754476) (lf 35738356162593) (lf 35738356162593)) (node (lf 14967070879) (lf 1103475378334548006) (lf 14967070879) (lf 14967070879)) (node (lf 3195149) (lf 8560081975002093977638) (lf 3195149) (lf 3195149))) (node (node (lf 53328528793625) (lf 1053958868151468056) (lf 53328528793625) (lf 53328528793625)) (node (lf 15503794375) (lf 125357211287616) (lf 15503794375) (lf 15503794375)) (node (lf 1892455) (lf 8191020978444014092300) (lf 1892455) (lf 1892455)) (node (lf 3522869) (lf 7674737355146901635140) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13221666949) (lf 3449251) (lf 13221666949) (lf 13221666949)) (node (lf 15772016811) (lf 8634103132980131954716) (lf 15772016811) (lf 15772016811)) (node (lf 12396576851988690042896) (lf 139652204838996) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 69826438324303) (lf 882806691967041556) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 3288473613) (lf 900814488306286603) (lf 3288473613) (lf 3288473613)) (node (lf 97318457409680) (lf 1117021358502264872) (lf 97318457409680) (lf 97318457409680)) (node (lf 104576584816600607743361050) (lf 1103472078591655956) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 893021) (lf 7305658338692754096160) (lf 893021) (lf 893021))) (node (node (lf 14698111123) (lf 981870486713761816) (lf 14698111123) (lf 14698111123)) (node (lf 1153027620231119008) (lf 123151745384500) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 123710025113761) (lf 1103489672657010736) (lf 123710025113761) (lf 123710025113761)) (node (lf 3293463) (lf 8781587019075087368230) (lf 3293463) (lf 3293463))) (node (node (lf 864779649745649808) (lf 1144042956669141016) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 13490512069) (lf 123158724870216) (lf 13490512069) (lf 13490512069)) (node (lf 1071984270166999206) (lf 6272631652368769122316) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3211591) (lf 8560289163674697580624) (lf 3211591) (lf 3211591)))) (node (node (node (lf 221195) (lf 3441023) (lf 221195) (lf 221195)) (node (lf 95119232770189) (lf 1053936877918584872) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916739) (lf 136354072559706) (lf 14295916739) (lf 14295916739)) (node (lf 1076488969238724782) (lf 6493974572352735019030) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1543675923) (lf 954868679756480523) (lf 1543675923) (lf 1543675923)) (node (lf 12752191638) (lf 900814488574951468) (lf 12752191638) (lf 12752191638)) (node (lf 6241869901) (lf 134702523662358) (lf 6241869901) (lf 6241869901)) (node (lf 140203773386943) (lf 8560181050895361425440) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 121506572230797) (lf 94563100622872) (lf 121506572230797) (lf 121506572230797)) (node (lf 1613893) (lf 1026943867054456884) (lf 1613893) (lf 1613893)) (node (lf 15369789635) (lf 1103496270666399806) (lf 15369789635) (lf 15369789635)) (node (lf 3211553) (lf 882806693846089776) (lf 3211553) (lf 3211553))) (node (node (lf 1017906985415508131) (lf 8264916049926136627228) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 129206509461699) (lf 1053958868151468108) (lf 129206509461699) (lf 129206509461699)) (node (lf 13282196222757367775272) (lf 7305703363693911605260) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3260753)))) (node (node (node (node (lf 1106053) (lf 3375457) (lf 1106053) (lf 1106053)) (node (lf 1324083581899038754) (lf 900805692481929244) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 5436465223) (lf 1117019159478976588) (lf 5436465223) (lf 5436465223)) (node (lf 131407546245347) (lf 8781695091172493295628) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 139275) (lf 196619) (lf 139275) (lf 139275)) (node (lf 4228243495) (lf 1117002666804314152) (lf 4228243495) (lf 4228243495)) (node (lf 9003002017000365523092) (lf 139653412798566) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1859795) (lf 8560181045397803286550) (lf 1859795) (lf 1859795))) (node (node (lf 85771907383428) (lf 622603) (lf 85771907383428) (lf 85771907383428)) (node (lf 12953575599) (lf 119858310889516) (lf 12953575599) (lf 12953575599)) (node (lf 12913153249393756454942) (lf 1103475378200330276) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3350935) (lf 1044936279626416164) (lf 3350935) (lf 3350935))) (node (node (lf 10805829787) (lf 1053952271081603096) (lf 10805829787) (lf 10805829787)) (node (lf 1026930679425286276) (lf 12885524544) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 130307497681093) (lf 5682263784414951669772) (lf 130307497681093) (lf 130307497681093)) (node (lf 3440941) (lf 999907981276201030) (lf 3440941) (lf 3440941)))) (node (node (node (lf 106501) (lf 3506539) (lf 106501) (lf 106501)) (node (lf 7046832169) (lf 116558702215196) (lf 7046832169) (lf 7046832169)) (node (lf 14966972615) (lf 9150593983432754987092) (lf 14966972615) (lf 14966972615)) (node (lf 7315742797) (lf 8781370836397368541204) (lf 7315742797) (lf 7315742797))) (node (node (lf 1433739) (lf 9060319272) (lf 1433739) (lf 1433739)) (node (lf 35737416622121) (lf 1053965465221333032) (lf 35737416622121) (lf 35737416622121)) (node (lf 2040033) (lf 1103478675124649996) (lf 2040033) (lf 2040033)) (node (lf 206716307161204) (lf 7674701303260138422298) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 2214797333) (lf 1144037459110920203) (lf 2214797333) (lf 2214797333)) (node (lf 175926222913568) (lf 136350985551916) (lf 175926222913568) (lf 175926222913568)) (node (lf 1843297) (lf 101166210834470) (lf 1843297) (lf 1843297)) (node (lf 3162383) (lf 909828290939273254) (lf 3162383) (lf 3162383))) (node (node (lf 53330676293657) (lf 1053962166686400536) (lf 53330676293657) (lf 53330676293657)) (node (lf 1646665) (lf 136352327729216) (lf 1646665) (lf 1646665)) (node (lf 61029808136231) (lf 7305586270103599759372) (lf 61029808136231) (lf 61029808136231)) (node (lf 3309887) (lf 8191291225207982391364) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1368199) (lf 3187075) (lf 1368199) (lf 1368199)) (node (lf 26941055131685) (lf 9150638988642703196188) (lf 26941055131685) (lf 26941055131685)) (node (lf 123709085524113) (lf 123159932829786) (lf 123709085524113) (lf 123709085524113)) (node (lf 13503516619794991923246) (lf 7305793440084505690132) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 663569) (lf 1008900880973791243) (lf 663569) (lf 663569)) (node (lf 3557187619) (lf 864785690750517292) (lf 3557187619) (lf 3557187619)) (node (lf 121510733373595) (lf 1103486372243030036) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105565) (lf 7305676353091263610912) (lf 2105565) (lf 2105565))) (node (node (lf 18143888236557) (lf 1116978477548142616) (lf 18143888236557) (lf 18143888236557)) (node (lf 4765294659) (lf 139646433067060) (lf 4765294659) (lf 4765294659)) (node (lf 123709890896033) (lf 1103509463866605616) (lf 123709890896033) (lf 123709890896033)) (node (lf 3195163) (lf 7305703380186586021930) (lf 3195163) (lf 3195163))) (node (node (lf 1008911880453079184) (lf 864776894657396764) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15638012103) (lf 125357748158536) (lf 15638012103) (lf 15638012103)) (node (lf 1908841) (lf 7305658327697637818380) (lf 1908841) (lf 1908841)) (lf 3342663))) (node (node (node (lf 1269899) (lf 9060024331) (lf 1269899) (lf 1269899)) (node (lf 130304007577765) (lf 105557411659816) (lf 130304007577765) (lf 130304007577765)) (node (lf 1728659) (lf 125359358771296) (lf 1728659) (lf 1728659)) (node (lf 974965) (lf 8560009908611962896406) (lf 974965) (lf 974965))) (node (node (lf 10403094675) (lf 1144019866924613643) (lf 10403094675) (lf 10403094675)) (node (lf 16644571321) (lf 981879282807177260) (lf 16644571321) (lf 16644571321)) (node (lf 6510321693) (lf 1103496267982045206) (lf 6510321693) (lf 6510321693)) (node (lf 1153061708313116862) (lf 7305658340891777351716) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 720662262378037388) (lf 11543085080) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 55531042021443) (lf 15301640244) (lf 55531042021443) (lf 55531042021443)) (node (lf 15504007331) (lf 1103496271069052996) (lf 15504007331) (lf 15504007331)) (node (lf 3195173) (lf 1044936280431722544) (lf 3195173) (lf 3195173))) (node (node (lf 55528357437477) (lf 9371720694350722990108) (lf 55528357437477) (lf 55528357437477)) (node (lf 1053955576127045770) (lf 1008926169741606988) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 136904835899593) (lf 882806691430170636) (lf 136904835899593) (lf 136904835899593)) (lf 3391829)))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 1597573) (lf 1597573)) (node (lf 1324114368627269666) (lf 954848888547278876) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 6375989323) (lf 1144042956669141068) (lf 6375989323) (lf 6375989323)) (node (lf 130307900137643) (lf 8559964871516177481748) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 253963) (lf 774704900767711243) (lf 253963) (lf 253963)) (node (lf 11879702695) (lf 128649974612008) (lf 11879702695) (lf 11879702695)) (node (lf 1827015) (lf 9372063010803357253738) (lf 1827015) (lf 1827015)) (node (lf 958565) (lf 6272631660065350516762) (lf 958565) (lf 958565))) (node (node (lf 116558702747780) (lf 1026937269984591883) (lf 116558702747780) (lf 116558702747780)) (node (lf 140200686117023) (lf 8634085127377715462188) (lf 140200686117023) (lf 140200686117023)) (node (lf 123710025195727) (lf 1103489671851704356) (lf 123710025195727) (lf 123710025195727)) (node (lf 3383707) (lf 8560181053094384680996) (lf 3383707) (lf 3383707))) (node (node (lf 10671579287) (lf 116553870311448) (lf 10671579287) (lf 10671579287)) (node (lf 1630279) (lf 116561118134336) (lf 1630279) (lf 1630279)) (node (lf 130307766132901) (lf 6272559594774731063308) (lf 130307766132901) (lf 130307766132901)) (node (lf 3178801) (lf 1044946176573243466) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1409392645) (lf 3285391) (lf 1409392645) (lf 1409392645)) (node (lf 90068884478223274941366282) (lf 8634058096983858167836) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1712209) (lf 9150611997831264501844) (lf 1712209) (lf 1712209)) (node (lf 7315497005) (lf 8560027921910960783380) (lf 7315497005) (lf 7315497005))) (node (node (lf 1695879) (lf 125351036780555) (lf 1695879) (lf 1695879)) (node (lf 11215841098488869093392) (lf 1053967664244621352) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16711852233) (lf 1103490769752735756) (lf 16711852233) (lf 16711852233)) (node (lf 17249018041) (lf 7674737332057157451802) (lf 17249018041) (lf 17249018041))) (node (node (lf 85232590831888008332066826) (lf 15436177510) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115691323553) (lf 1026926274868150324) (lf 106115691323553) (lf 106115691323553)) (node (lf 1585320401457348640) (lf 1103496269055787046) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3293455) (lf 1071957877524906022) (lf 3293455) (lf 3293455))) (node (node (lf 87046201075363972919787536) (lf 15033171992) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 57729796874311) (lf 13422395464) (lf 57729796874311) (lf 57729796874311)) (node (lf 131407277777095) (lf 828747003226963980) (lf 131407277777095) (lf 131407277777095)) (node (lf 3440961) (lf 8191264204709729747014) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4899282969) (lf 3416479) (lf 4899282969) (lf 4899282969)) (node (lf 59926672416805) (lf 9372062967922403770396) (lf 59926672416805) (lf 59926672416805)) (node (lf 123159329751184) (lf 8634103167064992415834) (lf 123159329751184) (lf 123159329751184)) (node (lf 131407411994831) (lf 7674737328758622568468) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10805715085) (lf 5100699659) (lf 10805715085) (lf 10805715085)) (node (lf 11363716796102272647188) (lf 1008900880973856812) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 120410684874907) (lf 1103503964429336596) (lf 120410684874907) (lf 120410684874907)) (node (lf 140753864851676) (lf 891813892027105312) (lf 140753864851676) (lf 140753864851676))) (node (node (lf 10478164982626875817996) (lf 105557411561496) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 13624713411) (lf 1053958868151468084) (lf 13624713411) (lf 13624713411)) (node (lf 141302345375905) (lf 134703463465030) (lf 141302345375905) (lf 141302345375905)) (node (lf 3326235) (lf 936849888971980842) (lf 3326235) (lf 3326235))) (node (node (lf 2885984291) (lf 1008892084880736284) (lf 2885984291) (lf 2885984291)) (node (lf 15638077641) (lf 128656283091016) (lf 15638077641) (lf 15638077641)) (node (lf 66527500755017) (lf 8781397853597086302220) (lf 66527500755017) (lf 66527500755017)) (lf 3244363))) (node (node (node (lf 42334217805837) (lf 2684551179) (lf 42334217805837) (lf 42334217805837)) (node (lf 1062946280693907620) (lf 136347495333928) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 51132995510293) (lf 9150639026026098540640) (lf 51132995510293) (lf 51132995510293)) (node (lf 1007735) (lf 7305658333195195957270) (lf 1007735) (lf 1007735))) (node (node (lf 14161240211) (lf 1008916276754251848) (lf 14161240211) (lf 14161240211)) (node (lf 12752076954) (lf 11543347244) (lf 12752076954) (lf 12752076954)) (node (lf 15101305051) (lf 1103473178908606496) (lf 15101305051) (lf 15101305051)) (node (lf 17249067201) (lf 8781397866791225835556) (lf 17249067201) (lf 17249067201))) (node (node (lf 990879889489035404) (lf 128649974415384) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 55531042086981) (lf 1117019159478976564) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876069) (lf 1103496271203270726) (lf 1876069) (lf 1876069)) (node (lf 3211559) (lf 7674737344151785357360) (lf 3211559) (lf 3211559))) (node (node (lf 88253503491431971867082756) (lf 981870486713958428) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 44535388921925) (lf 1117012562409111628) (lf 44535388921925) (lf 44535388921925)) (node (lf 1117020816129425608) (lf 1044936278015803404) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3539285))))))
set_option maxRecDepth 524288 in
private def p37509 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa7406343f980f60fe239bc0a90e6e215c3908065000a08428a0c0a90e6e1cec42b88470e421f4489fc063227b001c1d043fd80f60ff289dcac9159a192c569513980ae0a7c0635137878a1132896c18d00de44b289ac0b3226703141675131887644be1568670a25b03cc843512b81521cec42387d1212d446688c83fca25300dc042473f81521cfc40988410cb5449e05982d2a24b1c943c7510581aa10748825123882a0d6c890c3c10745447e06a84230b6a4412889d113015144763f4844ea2370f041d35119804a031a88bc2af0ce144561548670a2271cec888c72500c943fe06180af21fd443e2ad84608e831d04054451b8dc6146a886c1350249442e05780c1059d442630583ec9feb14e47fa51078e4a1fb2882c23707861c42091c1350245440e39b80a8a203095415f42118422086287fc55b07a6118287ec22b0076018287dc7250f4543e609a80d3045a0a2c3c250f7807a0f1c03150f5865e0b0a879c53908a5419e0c080af01821b8c185832d05a51e1684988130f0a085c007800520cd424e394874f21251df63be821ca1e304d409450ef8dc60c2a3dac83f0f6943b612a82caa1d71d2c3ac50e990261e423e5c8470f95439e0f282808faf1ee43eb50e586720b4a38bc7170151438e024826f21c3079410347398e7202a2839c0a920e604f27fac0a908a63fd439b50df940a0cda86ec0e10595436e19c82f2a1b30b8c1a850b7809a42da86bc7250e6108f6038823ca1ab08e43c48850a1831a7486050d385720cda091c0d3030a06e4091874b0ee1431e07090c6a1a3039416950cf8fe61ee439a50cd81c209d416550cb81ca432614f82d2a14b01d407082752149281642687be92ff26bc4bf8b5f020e28124d7c9af020a042451a49af935e042c4a950c784ea0b3a35ac6b5218b1b44425885f10b91e2642287888d6f1a7423384ed0d6d1c7638e87fca187118c29f50c18d561ad2401c85f100542fe1ea845c909b213c42650bd8e7e02a23fbc85f0fed1c6638c86d0a0a3037c82850bb885e19c2434c86b10d2410285cc42f018d42de0f18206a16b02cc3385071815241c43c6478b90ae1e2a859c32d058542c60f085b7043d1e064238780a15f1dc4392c8470e4942a611690a8a15b04d40dc50ab81ce156c0eb508f8f1a423c15f50a980720182397c8590e5d1c7e82a82be8dd31c7c37450a78d3a1c7c82050a580920232844c07103c2426411f877f210721643c6477da1121e0238bc73710ae1cb238ac7d701521c5c3a0470b8efa1e1438587150e421f5484150a38e7602a2388c0a90e6e1cec38587110e421f44841d08300c942861ab909f81520e8c39d909d908e1f4284dc78510261f5284cc1e10431425e2db909586b60ea2849c0610006048a848c081057a1cbc847c8590f41423603d8429018d422e84580a88e97211c3a5508b8e964226423873aa10f02a439d90858e221d2c09547a58e2a1e92841c007074542060248206a0a301d40b890508e8f215c3a3507f83f22b92829c0610152414c390475b907e1d6a831d0630ef941f60c58122a0f70aac178507990ae1df23abc8590ead1f3642b87cca0ef02a439d90758e221f441d050738eae41c642c8738a0df1db40dd506d81e641ae054873b20d31c443a581248e9b1d3441f8782a0cf048c03090658e8e418e42b8720a0c31dbc3a1c8590e85417e38a8784a0bb21b4418c85f1061416e07082ce84231e1405487150e7d0826104801d042141660f08216a0af0af482ac0a90f3e414e42b8736a0a3011c046504f80ae0aac0f18226a09b1aac3738fdd0d65412e00f8031040d412635790478dce1c7e434871f10b7216c368504583d61a6235bc4830ffa1adc38ec71d10a5410e27b81b30a7d41063559006a07f212c3d3c85f0f4d1c6e426871b0f7e0cc2818c2b10661150636885412062217281ed005006540ee0f290398092082a81bc1b7066540d629e90338fee40c642f8818a00f1b1437447a985ba1b4480387a8a05f1a7435b47f9909e1fe2400c80110d61d82816c0e706a51fd63fa902b90d62002814c84f0f51409e0f682a904a540961528252903714f4231c84d109e206a22cc4590166118a811c01b005e0e52810c1e50601407e17e8301203b01e40f282a704a5155e1b28556a03701ec218836507f9406607a8116a02f30842ec8c148f63215c3d850158dfe1b7a809c0b301860742808c7d3201f20fc3a6500d876a16ec34c500b817202fc01950098da22094803c84f10c140160f38698a00710ec0635001882a1142406c8571019076607a811883a7076405781d29fff10b42304ffd81ca0b427fdc0e51ff30d141694ff7889a1f347fac8570fd1157e15186728aaf01ec21883f48a9b157c2ab86de8a8b15342a286de9fe301ec1af8ff09fe710ac02c83cd06ba0ed27f8c42907e93f4e368833110ba217c3de471990c21c6c3d4885d0e32212c7e94fef89de1b241f2863709921b44400886b10b51846364863707ca18427f6c69d0d6a162c7f5c84b1047217c4114fe98d9213bc31f8fe784c63f963688799108a218a7f1c6c909de0f942674fe189d6132a22bc45508ae031a7efc69d0d561b142e885d50bae192435a86e71fbb21247edc86b10d13f6607f81509faf1a742f586b888e311bc23880329fab1a747e9c6b70d0a0b6a359c69d0d65) (ReplayFast.packedGroup 6 0x49291dc5a107ba0e5a91cc47309fe1474270523781a2010c2058084a3af19048eb508f84ae423a91ac2cf018a1172919c6bf0dbd48c60cc833f03ad48be1ef9108a45b03a4167514b807601927e5c57b22953efe7df841908463ef27dfcfcb082e3efa915c5c50d3148a62be8698a44f03940b89225808e023a911c5090dbd0d9e1b483670d3148863eb83a0a0e701c41499072a0e301c41499070a43f418c10c521d8ab6116290dc2a10672481290cc363072915360b9854d242f0d2c36f454d8a9a0b4c90ac0c508bd484e21583b4a4230474284817aa41f09e4048520d88ce1322905c781042d48260ee90fd240f418c10b51d5a3aa086a902c0e905a5480e1e883b4a4031c848ffc419103d47f62d08602a3f71bf429286f4a3f300dc1e2840b00c647de86b8082a3eb1cac3f98452a0df1d1c83751f38ada16928f8c4eb0e2547be15182cea2bf01548af51ed867e47ae15090d0a3d30a5485141d58a9e07528f3c6ff0de547960c6813ca3c70ce415082d2a3c30c4c06350038352400a8efc6730ce215cc31751dd86ae0e828edc643050545ee0d2805522f547660dd80830e5e1dba8e7c43b239d400e1579002a3af15b431751d5a1360e9a8e9c7450e61474685781baa39f1bbc8d951cd8816020a709ce070b6a384a8e5d00504190056092900f00294726215845aa38f1b0430151c584f61b7a0bac0e302ea023a19ec33d05ed470e2d78600a3830cf436f518da31a1c828dfc35d072946f610791bb80620e5a8dcc81f0e821c843eb913d00c946de40f906ea36b207c88e51b3855e19ca8d8c54708c146be8108206a35b204c32c51ab8046081a8d4c25501211e3606a828900e2096401b878ca34f401410751a580ca468e8319058a3430d741da519f8aba1b7a8cec3570745466e21c80c6a3330d741e88398a32f1fa42265195a012163a8c9c02d041d46462d08398a31f14dc261518d8e8e21628c5c0e3012146261ae8398a30f43a411f51858c860a02847c28903be423c11f51838da246063e1833286c70d8c1b08698a2ff012413d8090a2b7063c40f515380c2419483e514d8dfa149437851498e4244de3a38124a25b13bc41d512990c6207429e5091819e010412e9090a243039c22d511f8f06403c095510d826a41f2884c6c10c011e8602381710f41441610e9103a1360e8a848c06d21211c5e03687168dd31b14374500d80b2403287cc0dd22a543d60399104a1e70a2c88f50a7883a453284ac0d7226d422620c90f2a09b0a3487a4fe180e64422435c0732291146e213851a90cf0a5c8964865883e425242fc6c5214d217602c915a90b306148864857830a43e2427c4172241211e0369128908b0a448444843809a081a420c6c52099185636386148c271b1c309460f8d8e183a306c6c70c19134636484d0899b1b2426644c98d9213222c6c69f0b19163e34f858e827b01bc09e408580da021211fc071047d04fe037813e828301bc0a0408180da02021f5c07307d50fa603983e8810701b404142df8d460b7a16ec6a305b90b8635182e0890b1a8424244898d421222243c6a1090d120e350848285b71a8c16d424380e2090a1f6c07307d91b9636286e4899f1b2426744cb8d92132a41fc6c91fc11ae634e86b889031a8424046e78d8a1b9a375c6c50dd5090603882408b231a7c2c845898d3e16222c5c69f0b15209642788249077217c42e47e390be1f8a3cac85f0f291d8e42f87628e1f211c3874779908e1de23a2c8470e89207e42b91028e13215c38447db90ae20ea3e2c8570fb51f0e3e287c28f5f1f143d7479d8f8a1e723b5c7c50ed5207640f881c9013207c40447fd903e1ff23f3c81f0fcd1da640f8768906b211441a47e5908a1f923ecc8450fb1209e4228826905f21ac41747b98f72210a40ac7b910291fce3dc87f29027204c420482d902620b23bdc8130ef5204641f88108ee720fc3b9470d90b21c323e4c8590f911dde42c87768da3219c368486390ca1b4242ec85d0da1218643186d08e27218436840158e260052387c70f00291c3638680148e131c2400a507d81e641f28bcc18322f1409e03c9026a04b01e481243f580f60fd204ac0750129024603a80908b4f1a9c2d343f780f60fda1fdc07b07f5089e02b822684a701e412943b580b20ed2046c0750119024e03a80928b4b1a9c2d245ad8d4e16b22d4c6a70b5116ae35385aa892f1aa424b46c38d4a1b0a7ecc0771fb1054603b8150a2fb1bf436f517b855e42e28bcc06f01e2055409e514b8af200ca3ccc8450f3142a606a90a88f43037c047c075011d1e4614680d9065e0af23c6c23f0f1a1e4442c88130f421ccc15e8081065a452a8bbc5a1072d45d60ce854b03a145ce29a917188e6139a8b7c0e708b945b684987b790261eda8b5c6d706991f863dc87e08eab215c3aa516980da033c12e80410101459e141916581c20b4a8b1c077034645628b0c1f91fd9457e0cc80c68e7b078c10640a981521cf441f88110a2d41c68388242a2bb1cf4054515b81d210ac063515981d2455e21680c68e2f1c5c042515585460b4a8a9c3c1089d454619781b895971b8c56547d180e2421a39dc0a90e76211c3e8911aa29f1f34390514d80e61c54891514b82a6073a8a4c35b22111df63be80a8a0b30a4482c514781d2450a8a2c7cf0fbb21643ee514380f2)) (q (ReplayFast.packedGroup 6 0x14241ca540780b2015c1e1822f1e8d501605e80ad05a5500e18a8350a803140c36f4e2580ae38d41178e24a7ff015c02a832505e53be61178ef8a7fb08b41158f08a7f708b443e53f980aa3a2409a8ee2a7ef016402b93f58ad617429f9c05904563c4a9f8c017004608329f7c0bf015a118289fc7270fa60f0489f53ed8c4a189c2e6525d830e49729f5d06502514fa61458210a7cf1c2c10c53e583ba4f8e14c8218a223113488887eca7c31f2c3ef53dfa0160ed29eec43907694f6e2e1933aa7b3030c05981d6a7af197c2b985cca7ab0a9413682cea7a70d7c1fa53d1851e033c85153cf898e05029e6c19321794f2e23a836d0d314f2626e8556a78f0a4410f53c5809e12541cd53c3832204aa9e0c2190f0e1ee432b53bf872201342d553bd864a47ea9ddc4350c420db41fb53b9a77213bc2768bf0a77330b427c8bfca76f20d44034951a76e4ee44a8810914654ee6082810b13594ede4be8a03020e2d6a9dac057044e00a406353b39096208c2c453b19002057a9d7c46b0d314e9631d93a4a5970df496584850d1a1a442c7937b05b94b2e3fd87ff104e1ebc96553ad8d1e0b7a9d5c5670b114ea6341868526dd4e9e2838560a6c70c6c9b153a586f617942c453a383364c029d0c6dd02f605e40238090a71b15ac9c644c989d6143c264539f87120e3c019539d8c7a07dc15c8266a737012c04a53999e660ef479a53979e4e3cdc3058f3ea72b15ac9c9c3af0ba14e4638186c2a71f1c4c81482daa43f487c032538d8be616929c5c1f70b214e2603d80770a0613929c3d3050a7d4e163fe8480a70701d4013801900ee04740be53818c921b9a710ce2b1c42055c6d1537f85ba1ebc42a902ea6fb01d403c828104fa19149ab537b904e1eaa9bcc4ff03a14dde2b3858aa6eb0f94306536980f601dc2809368a6e7119c241537187ca184a9b7c48326db0b749b5c7af0ffd484603a8027003201dc9088176a6d311b42735367803200a41035365806e01829b1c6ff0de94d862dc8698a6bf01d400c80790052405492d8282a6bb21844138588a6b70a0405b80ab05a5499e20e9266a6b315ac34c5357803200a41065355a532183a9a9c277059d4d4628784ca8e3b1c74241534f816e02ac16752a7a54e1c4a9a6d2c909014d2e34e86b31096208c41d86870b154d2615281e9044d4d1e8a490f6a68b0a7c99d534380960242547caa915320dec54750498d8a18e43259048a68307b434c533f8d3207b4180533d80e20a2485e533b83c6089a99cc41d06b60ea48a283eca66f03a422f470983ba1c22901c35d24054cd607283450595425e2109096a66716dc1d3533180e6107c40f532f846e3cf2996c297032a428a0ffc22b03ba07fa995c6af0dcd4ca607293278336031a992c0e5264706740635321853a0b3a98fc42b08b94c761a2833b1ef14c6e2f28bdaa633177c2ec8bd690d321a442449119fd61aca480c5670b1d23e648088f906fa2442480c37f06f2240298bc40107fe369a925d24b07414c561fa8630a62710e4378531181ce037c6d6530f882e0f04931d263074d171624f83690de217141da508f8c16423a986c0370802020a985c4c707d14c26026811ca60f441c2274fef88ce3fba982c81d10c54c0e06b841520d54c0603c82a7018d4bfe7f88daaa5fb03bc0798d96a5f71c343915125a24a08f297cc25903c208f297bc05125eb168410652f380a200ca978c6fd0de14bbe2ba8698a5db02cc05886ef0ce14bae21285b107454b3621892cca11706148458128a5d3183c973c30525cb08ec17d52e38d021b92970c4af096a0e5296fc27905ab038404842cd85aa02c416652dda0521efa96dc30f05f5144e289864f0dc94b665c392d794fa179c5bb52d59fb61b92969c5650b154b4638186de823f1aac35b411b823e006c08d52cf81c6117a966c36507694b2e16f868f0b1d0e76351886087270e4c00f839ca5931ff443152c78a1e13ac29f52c58c6a4a22961c7f7104616243468480a58313e41bf8410a57f11b424b52bd829605f295dc861106a184a95cc6970b4e1694028836107294ade1258300a56b143427152b38ada18a2958c1cb069d4abe18282fca557140c95552ad8ed2218a955c14b09c54aa628784cca54f1fe424152a58d5640ba951c5710ade00ca93fc4f724fd4a8623684e0a53f052c94ec47309c549de2769276838707240e180c6a537042c0b05299906a218294bc30506654a56125862aa5271b4433f902ea52314b437a528f84960bea946c7e5100d4a2e0f28252a51301cc038927aa50f1bd4942c6f305f60aa421d866ea50721344195281a18a40ba93fc06f00da06d40af527d900a2134817527b8ace184a93cc7050dbd49de23384cea4eb1f5484e905f2146002c10c527380e6108440f527180ea037c063526f8036081a936c04b011d49ae026820c83ab039c0ea52698e5e1f3a933c35b078649961d19263a29e01928abc19d01ce455a432c865202204aa930c7470e59497e0ad8080a4bb0a341978308a4b71a9c1065259807a035411b83c700c9495e2b98628a4ab0a34929c32f24a342f43db83088e2f033c20280430e2d493e283817ea49b00f41de83a32497453c0314e079c2a16dc70352498a56491e23984e0a48b136c7ec5243816602c48d985730ce149062d88656a47f1274270523d8322) (q (ReplayFast.packedGroup 6 0x11a41e28e2f103614341db80bf00b2015401286c11c0a222c7498f7f1cae064c06a822d0f1a21dc30185af27d2190420f83f71f7d395e36e86d50a1a016402a856128ad221e12e80848f1b02fc05e80bb015a01640128017004617e4320864508ba0fdc337825301223ef47e28f690f1a3822234ce2f28a2206c1db805900aa3e2c72b8d731d1e064c4438faf01ae10641e48fb10d823ae42348ee90aaa157436f8f1900b2015c7a18e051ef608b414590512386086278cc05900ae3d0c01181e103ba3d9c78c945584e2210a828c05900ae3d0c145878120be428c99e806d1ece380c13990508f1b182c3c6446980b23ebc20c80551d1e04d42344eb980b23ebc20c80d700aa3a3c75c8e470a7204d44474eb980b2015c7a180551d1e02ec05681d703a20cec0b28eb8910f0edc05f80ad08c20164a288e2f00ae3d0c02a8e8f0ab63ba409a8887045e21f244dc56b0b49221ea288e2f00b20154747855b1dd204d421f8f8b1f620f2c36087d91136121642886b888d3064c29b84b7095e226c44386b910961fdc242846908ce0494a29c517102a1d42481c05900aa12b424689029c5f0f041de9451076e38bc05f80ad08ba3962717c81b0a1a51541e083bd28a20edc02c805528a63e3c3608e2f28af130c24684aca8a702fc0569452a8ab0f0c1e083bd28a20edc05f80ad1cba3ee4a29ce2f08b5514600b83b7004a0e54245881b0a1a016402a84aca89f3814a26d40528970d1c36f544990aa1ae2a23c167011d511602c80550d2e12b2a21c3b7111551063d782e0a7df156c9f7503f8d6640fc16e543f81aa08b4145943d903e41ac390800300c150ee1a29204a8730784108509985224262904c22b241150de158822d1ded50d60c88784a86721a4860543184ba1c7aa16c025002e1aa435383989cd3008400b8e68a6e702f405682ce9cd31aa408e4e6382960bf2730c4ed26e5222e05f80ad08b9206e4458e2f1035396e01280170729391e77483c11dd538be25789029c3708ac78a489d8d0a0b72445c88b1037206ca16488b9c8e016472d8e5f07920f1402c80551c3639842a58e2f026a398c72886c1113612bc44385250a3a227444590c109da212c3fb84889cb701647238e610a8e4642723c3b7017e02b41e083c31c8e399c8d88e689c8f206c1db8e5b27de391aa17c22d1175391e1de83c11c8e3962a16c88f00be22ea723ce471d3a38f2723c0571c8e08ac45d4e5b876e0ef41e08025002e50b49708e5aa85b12bc01280170a8e0e5472c481b8a6e206aa13c7d3213a403c851942580120492836c5670c6a162a7bec56b0b4d3d1630186010ad616aa702c0bd015a180c32282ce903723741db888100ae0154a12881b20da509ca1783bd1c0a4fbc7a2942d1d213816440906d017e02f405d80ad00ae11847758f451ff623240e8817104563df4196815328623812a17c0bf017a02ec056805900ae50bc2308f471dda08ac7fd88c903a205c47bf832d02a63824a18c28b212150be05f80ad00b2015c02a84611e8e3a4ca16c22b026a21f2a13c81b076e2204a1284c309261aa4a1388dd017e02b402c805700aa008ca1683bd285e49ac17b859f0dbe0d1c1a484611e8e3a4c77688571efd50be05f80ad00b2118478e542d90360edc440906d11ba02fc056942d10360edc44084c30d52509c011926b0b2a4ebaa16c4611e3550ae14b8784a84f206c46e83b7284e50ac1e38881017e02b402c906d08c23ebaa15c3b7017e02b402c84611f85509e46e83b7017e02b41de83c3284e11847dc542790360edc440906c903723741db80bf015a206ca1383c308c2399aa14c7a705c1509e46e83b7017e02b402c9426903723741db80bf015a016440d942788c2397a40dc8dd076e0ef49f78e591036220430148c9817602b40eb481b80ae391c2eb88810b4238f411588c9116e1ae427a881aa84b23741db80bf015a50942308e52a84b23741db8881017e02b402c84c3092a1184a11cf9527e30ef47c75191876e4fba7d4c025002e464274ec5a127e122d60ad88b49b83370474e81591b9137060ad81551b813ae67d488671d7150862ce86dea83f016402a941d9ce604cc717541b90ee207aa0ac6ab0dc9474e38a83a8a0db12542614e2586b60fa248ac18b20d923f642588f98f4e0b6a46ec445122922d604191d30221220644086c1112b015c02a82f09103505447c8895097212cc05d80ad03ae506c0108017023a02ec05681d7110223f446e8e2511694996009800524c938960848e24a837016402a83c907823a5c09a8eeea8330e143e48722a71718f49c55417878a3a3aa0ac05700aa4e44360830f05d5504e1e083c51f15503639087cd074149a69348082a817191480a539185ea4e429fcc6450dbd49361ab924c9def016402b8ef704623cb296ad37b05b5447e87d82be9de304cc44a48f9912a12e447c4ed1a23e087a481c021002e047247cc4b327f24b5436093ef05ea016402b8025002e0e54a058ef11dda3bac768940d0b6a23f448193f711f1502e02c8055026a502c44053f9817612cc0568021002e075c9f782f527f2047472953f980aa04cc74452d5817e02b423093f8902f4b5440b54118662503e3e1887291ff140c0a5817891db1e9c16e488191fe22040db88ec9c3b04d409b8e1ca81b3bac1e38ef0a8173a4c1e18e98a813) (ReplayFast.packedGroup 6 0x41aa184c55d0dbe396c2ce84bd0c050bae1a186de83ff0614046c0ef0249016e2ac85530dbd008e1db80bf015a0164046805b0046504c0ff402380b2016c04683b7017e02b40118f99079207fe8878f94804711a402a805900b63a1c09980571e6a02341db801700464fbc7ca80d703fe1c8487e92f51e2507fe02d805500b23a1c1db808d27de3e5406b81ff0a963e5c0c9841905d615742aa8d5f06123dc419f87090dbd0c2602c80571e6a08b4145941a85d7015402b82ea83ff016c02c83b7011a01549f78f950bae015c44088dd126a07fc184830505d50c2602c8f71035a3e1c19f88f3066a281435c41ff80b2016c1db808d27de3e5446e8057285e3cd202dc3b70e8a11a4046837100b201549f7878d1d3a3ae4220813300b63a4c7418e7906123a340ff8db71c8a1d740b380f11cd507fe02a805900ae04cc73f8039015a01b412e887b02a604148ba81ff1d2a1de420c932c90f70774145887924161cc23aec05500b2015c73f828b015a005c722887b0eba1e948d482be90f7015402c815302ce47947354309a85a009400b833b061216741cb487984ba0202220c469011a0dc41db80590e8a4fbc3c68e9d1d7200e402a887901ae0184390874708824fec74180ef247a4c74464854b1f0221d60c9812488830edc02c93ef0f1a3a741b8803900ae015473f8f2d01de015402c80571cfe035c43a8eb900c21c843a3887b1e820a340c8881f0882220a43dc05500b2015c73f833b1192152c09281931e9121e604683b700b24fbc1b880571e8e4fec7bf478d86e2016402b878d026603bc43a8879067623242a5887b07923d1c7bf8fc12152064c8a4487b8266016402b8f4b1f863e0c7e3828b01ae42a40c9920090f31e3402c805710f23d2c7e18f831f5a0a2c06b822d286921e602c80570792501c7a38f7f1f560a2c06a94348f1b016402a8e9307923a5a3c2c5090f191d1604684690e8a3bc402c8055282e3a4a3a2c3b727dd1cce39983c5078e3f0a399cfaf07923ec2384c0bd015a009400b82d10c8a0e5a1b8c34528090c264648555233d048e1e38d72811b11a402c805702463b7c767808d1db60c249b9827904ea3b2411580ad002e023c02c8d09076e02fca2688b70a0e116c45d84451dd90c2602c80551ce603bc02b8ecf0206507c01c83b7004a005c6e4806d01960c2438487310102020c12a8e571d9243f40ee87230e1a1d0c1b881111dd211f41ca4709861201646e480cb00aa39cc07780571d9e040ca0f8039076e1c943a2874b00c243f4088923d045e3b2423e8ee71dde3ea490d8ee9078a3bb2184c0591b92032c02a8e7301de015c7678103283e00e405e80ad1b821ccc7738191052e48f43c2874f04561edc7648309065a0b2c12a82690e123b5a399c0bd015a016419c82f91dae43b4384c05700b23b3c0f08291019601b41db8025002e08f43c790e90e4a1c3c399806121fa211c1178ec906e23bbc8bb8ee8811b11a402c8055024639cc07780571d9e040ca0f90a905161c843c58747247a3b9c384808d1b92370417c92f91dad0236234812300b21c240a98103283e015c76790a90e521e94145822d01aa02b400b910101191c2602c80551ce603bc081941f00ae3b3c85487210e461d0c39780d500720edc088847d1cb63ba41bc8373010638bc6e48ed721c63b2443c8708824711a401c83b700b2015c02a8137288637bc091887b0146061473f8e931d060f14854822d1d1e1c8439190790e86396c23e8111001e085a43dc469026e016402b805510f63d1c7498f7f01de3c6243dc469026e034c01c83b700b2015c02a83c5079223740dd87710e4a1d140308eb910fa42a473f8f4310f63d2a43ec05900aa3dec7c18e8310f73ea4077847d0221048e6f780d308d200e402c8103017a02b402b805510f6380c46e81231abe3cd4743888f030a21f4283924f27e645fc93c90cc82470edc2348def1c060f141e4887b0246016402a8025002e33d47478e970d825024a274e039bde510c234805900aa3a4c091c0ef280a0cb4091487b9bde11a409b887a9bdf510c234813701a602b402c805700aa005c0a9815b02aa37bc7a38e931c123afc0c2808d04aa380c852826b1e3a3da487e81dd05224492701c05500b23a4c02b8f471efe3bdc11687849bdf11a40ad815300b202b402a80171bde023c6db4def82a611a40ad8059015a015c00b8def011e375a6f7c46901de054c1e283c902b604dc02c83b71c8a37e47018e0b197e1b04785944f1bde3c668c690a89e17009400b849107293bde02c828b052e0a447bc82f91ead223ea218469026e01647ca88dd111d3ae6a1b80591dee08ac7854e6981de41a272bc017235539160568017011d38160ad8e049c5f01c40f0870c9c0b03340414903804a005c2828394916b056c8ec488b807e033445a481b8d2e125a3c6c46b092d11a640d850d00b2015c717846912063912234ce2f0f1a11a444585590aa601647028cd90dbd381673486de91174644234c469078a38bc40d850d00b2240c72f487d826a4744030478d88d20f1471783b700b2008c43e8e050f1a07840ee888b1ed2515478e4e0580b2222c72f487d88d20f14a2883b7017e02b402c845d28451e3623483c7078a38bc1db805900aa1e3474b8fc327de3bbc09a80bd015a016443e822d04563e0c9a98f1e8f1b)))) (q (q (ReplayFast.packedGroup 6 0x49f49205329833e03ec0a8531da05e41ce42587a70fee41ca98dc691090523f647e86b8a633212c35c489d90761c4c4259029113a1aca987c43527960ff2982c1b502c54be608582e0913717c444d52f5a592121a968c13b255d4aee81482e0a567192c5ed52a98c96310a94fc10b02122562944c6a52795497ea14884aa483119c264523b806648c623b86988feb119c93b87f50901486e0858a3ea41f11dc09684ac82031a5c0968100a41704b4900c477020147e606e91b4a2c3179c8b051e5820e1ada8e8c01f041947360cb8350a3870b2414251ab8d4a4b428d4c0c103ad467e23186b890d321a481746158ad2192c30a519183ca16aa8c6c2050b55339652d810b1899337e81482dc99af337c66b86e319c945de34e86a116c545060cb80c6a27f1b1c95d51258d8a20ec42590c0a2230a7416950f990961aca875c10b219b12249b582e0a18b1a7c83450b1836a0572854c3df07a6174a853c1b5176d422631a8c3ca0d31b1c31a9068a0e7120c838c69105b941a62b392baa0a31b14826c6ab250140e686286b8a04f1b143638b84a04b035c888502180a248ea7f0c18d20e53f1e0c6907091e710d447943098bb20c2243cc0d910f121ee066887a9f83035c89f4fbf80da4f427dec0dd05853ec606b930e90cb064c432430d85260c327d6c42524813eae20d90f89f53035c8534e5b8c6a396a704c43f1c1119b60cb866c916f190c45b488781ca48c2020c041110d3e5e0c793ce9f171aa49d74f87884a4cca7c1c5d926353e0606891cc9eff03a498f4f7b85424ca27bcc03f24bd3da627592a89ecf03448fc4f57852608f27a5c0db21113d2606c904c9e8710847f0486b883a21aa28dc1950a353d0614a90b09e27140c7894ecf8a023b3a49ac415126922ee0d188ba8e13068c3844e05807e3812796c2a31ff5240631a89009e0b140c94f41d5833a0752754c0e3241d211e06588469d3f1bfc75f4d258c824aca45ac5bd116933060d1924482eb011c0ba4cb58c46409a48ec6fb0de5231627584f512191e6e30f82730f273c2c78f809082bf239c351863300e601b403888c50c86190446c893903f609943ce891d02be3304368415f923a2314320893911ce245c03680730c6601c432188d903f609943cd87e708220dec483837f12421e4c815860500de32d47548f0302be01242868095099a052c4944cb5923a2314320893911ce01b4039863300e2190c46c81fb04ca1e74351825120723494368491d918a190449c88e700da18cc038864311b207ec132879d0d46187c48e8cb50da12476462861f0c8224e4473891700da01cc31980710c8623640fd82650f361f9c208837b120e0dfc490879320561814037815f0a1a133449484dd1d3e408481c415f80e601b4319891700e22364132879b0fce103c3b4879d0d4612ec48e815f1e1a24a436486d082bf01bc0368071115e02540af80490a723c1278fc01d003e094c06283f69e3b16dc73d4f198d1a133a789c14b09c93c360a583009e1702c4059825300620fda462c941118a239a77bc43b0552031a778c22b045a3c32462c6a31de21b1c31988d910c201b4038879904ca07d44624ef18d8e18cc322893925324a22777c2f906a13ba636288609dcf1b14364892c9db707ec132491d922e1b74319807300da01c449886430c82235c49781fb04ca1e5c3c9879b205240ac3f3841106de0dfc48e8edb092e040c1704edb80de01cc232846d099e249276bc1cb274d3b3e0a58dc09d931a8c94c4ebf86361bca75cc5dd03ee18f49694e9d805a006c1064e97a2820004006924a9d2b207c749c00d07413a461fa91d69d1f499410d4e8d8ada19042d34e87826a50aa742c0d51cf53a0e83280629d030d5c1d2479184ae1e4273fc435055218943374e7ba4ca4f9a73cc43b03521bbc29a4e7383c24f1a735c6fd0de926ae27689aa9cb70dfc4804e579cae322431d8c1a9caf18dc31a8c0e935713ec27c8a20929b26ac278894c9c8b27144d3837f136138261e087329c0715ac2e64def860209a480f4a8d86fe0df45464bd397b24c645e94dc983ca082a6e0c46d09c536ee34c83631b6f15dc019493586b20ffc1f449038b7e4f72479c62507ed23760f49024917710cc26e85348cdb05a49bc81508cd719ac062866c916f092c13f48b58d261a5c447d045053e089a441d0eb02811dde3bb877e91030d5c20b923720ea1cc23bcc1d124f2073a234c63b0b110c26356856527661aca012c5b727c5008e440889500460c242348055076e02fc0568025002e0ef41e083c3111e116c4418e751d320e541cb877909225082234c309110222540118469076e0ef4447813701a60f0c1e0803900aa02fc0568057004a005c22d88831d023a641ca83970d8212442bf85a1289e39ec742822b03ba43f4391872f0eee21e410091a91b7521e60ad8878911f0154a168cf28613510c1db80231102220c4818055112a11a408183c107863a6436083091cea38744408023078601541e08e99076e220ca168895111e513c742488f9102015401183c100ae4fec7404309920650b4184488380aa0ef41e08e9091033bc4234487d89da119c240487b807e22d23c6d079042d1de61a488c88ebb512c17b4745a60a150a384c4dd02a1156634a84ac866b061419a45538e9e11063db925c86e3126434c433581b2) (ReplayFast.packedGroup 6 0x1b7c2cb8f8aa88b10cc21a94e4a81354d4a044b678d921b1c5b35409aa4611ac7c5951d281201dc66f54098a1211ac24b8115022615c42b79409201602ec29a9444aaa353ac5a98b691702547c5c4554faa720bf40cd8178a0b70bec1a8829d20b5553653e85eb168d552e2f08b7caa931a7481c554789ea13ac5a65545862a0bf2aa1c07700f20bfa9fbc0bd27ee19baaa0c0ab016a075c908553f8066051c66f530380e64c0aa9ec57103dd1ea635187a8aa770c541a7553982f205f406f81d6aa6f1b243638c6a97471b243638ba2a527215494948fd8d72213447e868b0e2554d619282fb2a6a094c2b88f8aaa6b0c9417d952f055212849bc5533853a094aa98c2a90de554be19294cb05e554b69bc83252a570bec65a8698a0c3044483081baaa4f4de419282fb0552549aa94c85b20563f8aa93c6f505f61b548c85525864a0bbaa91c46d0296547466f552186be0fdaa8fc3e5297d547635385710d31546e64e8639167153aea7586370c722bfa838d071099554662228bdeaa2f15a432592e9265554562759478aa27544c31b86391601544e599863f1839522611d9488aa2353aca87c63717f954360e38350a79f119434893cea823504437354098a121a5c2b8856f2812125aa85c1f505b54f7e2b8856b27bd542631c8b20aa0f438c96d55058ad63e2aa81c1a905f952fe27586c710b640ac43088350a1e3da4264813b0d1a1a0c30986e9047652fa9e7d3cf092d54068028206a5774aec3cb54ff8d4653d2636c6c50d9231b2a7ec103035a05e2a7dc13b29f30c9417e54f7864a0beaa48c6c9292153d641d87bd066d53ce0da8163a9b2058a71bc1d31c6d53c62eb85a8a9df13cc2758c2aa9db53640b0546da5b60c3ca3654eb983618fc59854e989ee13d451354e783664e1aa72c6fb0de14dfe64485e517bd316e62d867f0d164dfaa71d0c111f33fb4425868f11f14b5634292d4a9c3202431d8862a9bf497c35c54dd83660572a6dcb350c7a3232a6cc6a30eca1dac81486d10d160b72858c4f7216152f60fa94bc97f313d42758bf8a9af07ec0fc8a6aa9ab535427784eb1811535662c84f517fd534e81493aca9a3143c37254cf8aee1a62a66c1fb03f229ca521ca4318b213c45254a4389d613dc52150c3836e430aa65c8dd05f5337e18082fd054e094a62dc69d19bd300662d84eb09ea3002a64c69d2501316e60584ef18b5531e222853ca98b08b479c54c3980613bc62954c1847644fa35ac69d0d6952fe18282fea97b1aaca0b50c3a18640baa5dc04f072d52e62f28fec99bf50b4389868519bd52de81781f124bd306635586ad18312ad60fa8ab4a96b1a1447e54b383ee29eaa42c63529092bcea3c8fd50d7207ec2f28af2a9630c8417d4a45948a13d427b8a24a95f13f44ef4a45980613f452254ada95a302c27e8a4ca95b13d427b8a2c940352b45a784fd140152b627a84f713f552ae280846d10df01440268496900b143c402886f1ed252a69689040a0bb192ca32905d2655529e61884ef17e952963528698a323464412954a38d4620ea38dc71b0d65244631a891127555286a32905d0dc94e1631e883a90534e144144a6383f607e4531549f89da13e45fc549d89da51e2a4cc109090546462b891908e3352643508c6d170a2cd464f86c90c7a07ec38c549b8f5e5232a4cc4ed09e63152a4bc4ed09f230023dfc8250f7d525631c8862a92704ec11d83008dcb192c35786e4a923119c9a6548f86fe4b0aa46c68505b5522e27684f909e62fda720c4ed09e6316a71dc109263938e671c8e410b6e38eaa44c13b05fd521e0168252a84307eca1054858c722baaa41c4fb28c126160838984a9031a4c2e6538f8d464e3a9b6d36d091151fe96d830f05ea51b2a3ec1f914e951ee17a82eca5074a0c3065297835a4a5a818c305206151e636286ab285951de2f38ab0a8eb06dc3a254738f86434aa38c4df0d314d36350934ca8df40bc42588230f4e240423f82e0a8c7052ca31546d91ba0bb2a35c07d02c551a617082dd0d221a1424385850d655136356944c96131b1c57a8b090c6e519aa20d4410da1519e430883528c92bee31a8afaa8cb15a4325860ca8c7138c34a86de981b0c3c17e4afd981a18f431d8afc981b2c9c31f8c0c95f718e431b8afaa8c3042c98e4a31a8c2518c50f84f51461518e27b84fd17d1518627c84f309f6288aa2fc049011d517651c84fd17e5283e5c884fd141d516e0da9182905720a441587af0ffa516c16f531da7524c72a2dc691090d516631b86351821515e1b6857ca8ab07e4969545188520fdaa27c07d050951362ec86b2a8871eb43d787fd0da21a2424354378c760c22a1ac3250de950be8388486a85b1a8c94052c9a59212228c0c36508620fda439d18110e550ae0a88300a8530c8c17d542385f606840a854218d8e159c31a941fa012162a55ec5eb0bbe2af2a0dc1b5036226eaa0bd25f205d50260898032a80f17945a353fb836a254a9f9c833104a4eaa9f7c69d0d3e2de29f3c6fb0de94f8e7a285aca7a300bc00f811ca79f040c16e53c7835a0cca9d7c6a50e021b7a86fd0df205d1ade08486b6a4f718d493d53a78d220b6a9bcc3250df14dce073817aa6d71bfc37853338ffa20a233ed3330cf619f43099353a76e133a999c85b227e40ac78c527d86da0d7c2d252418d56)) (q (ReplayFast.packedGroup 6 0x564e81b92dd05b9564637d891d2b1f10ec37a5535aa6a337aac6d277276e18328cdc059233532163528c848feb0dfc1f287f4ab170f94206558986fa524257ec14b2a9d2bee57d8afca0130dfc43e93330b21396e36386a12012396aac3c17902f655de023811c847b55dc11e55858d4e52562398698a7ef1b1ca4a4fdda05e3f7437346e58186116a11ed3f70dca08f45b88b8117d22d845b494eb16a61fec25c8b46ab070aa48f355818d3a4142a39c1b728e61b42ab0c43307f1554e23a8698a97f0f8c93b53a1a056132a8c8c01d005a0472824c6c90d8e2fea372c23d28fe1b92584c04b02f9268622294748dcb1b9411e86a719091b96372814b047a140c9fb955327425292372cb092b02464458489a10d461b9411e501fa73e1692372d3f7203e04ec63694eb17d2216c41786e518e231948248b168dcb31b4a758863101220ec4369561297e143c9a883e50dca2fb28c8cb091342464411e54fd890653f49c35581847a12e42b594a527ee4ae436a86c309361744abdc8dd2af30b8c17d5191a7ee1a8ca75901f027653bc63688631012311c634935119392c268c88b08aac356046274b09a7ee2fa4ab0823d0be217dc4d086a32af61b1ca75886310122c24abc9581984655ac6385579aaf22c3a584c6c710c6202458495812b052c26abc8b0915ea0f94582558389e64d4458b55818d8e13cc42d882f10c62024824935118c955e662786c710b620bc8248c42aac355848c8c14b2aa64fdc11e85f7294a464466f847b0b3a007408e9578aac308f42fb94eb13421a8c9fb8c472ac255ee09d957aaa6b0074a9a557ba7ee464466f86dd003a337ca9ac02d2a69558663684f310c6202464e84f326a231a24d0c23d0d4e32144d05465871e16a29d0c47b19be0074a9a4c858df60c94a9794f7286a247465a84a70d31268611e947f190a54244d086a3047a1b1463e94652b0220ec38987bd0ff255ec782850317522c84ab093a1035a434c55c557ba7ee55ec61a501faaa6407c66f85a9003a00c425c8394aaf7315c60384b92af62f3aa32c6c52a1208f42f895811076216c436882f28ca3c1428686e518f1519662b8c0718f20f94a325581a7ee55feabf8c349343052c62a813b0d464fdca848be90e26218c3fc880918fa30d462b84671fc6120c08489a0a743540c0bd93a101660c043c99172aaff13e4603423daaee08f2abec6c50d8e327aabbc14b19be11cca8e557388660fda8c8c30105fa0a9c8c8529389ea2fc211ec23d25262da2a93d05116d94a4e11e93f722ee4a4c5b893f72a4e2d82ab7c56b25d14a4e11e93f722ee55445b84c67a0a22e12605c9d10f1f0424730423d847a1e3c63749a996660bf418290070d0a319c16d478f8f1e119c9fb8be90d4654dca8988630ffa524424181031816549c1b786a32a264fdc5f4953710c620244d4957298cf07d45674c0b8f1e4fdc5f486a32a6e544c43187fd08ce120c081949106de2024641956f135304ecabc478fa7ee313211ec9a91815077e0ef870f0f1e08f2605cc0b2a221a8c9fb8be918ce0c94a7b823b25261ebc63486c710b61c4c940882f109a1a0434186850d72183c9a682db0bae19241b781f10de61b542d64c67aa221a8c6368c6729e31a0c9404c67aa221a8c6368713109a40a49a6836f2aee55f434286ad18ce15aca78557d98da50b2abbc6a32a224142a45c1e52a65302e9fb8c2c9353522c60586a327ee2fa4a9389a8a9e31ae4a7882daaacf15ac2d455278d924fdc5f494f9027653ac431949110120dbcaba850d2a4d26a64d494eb08ce1b24351886329221ff4404836f0906040c084957902764d447f189ce935353ac23386c90d46218ca4887fd10120dbc2418103021255e409d93511351302e6058c7d2a12119c36486a327ee2fa44318809180e53ec7f152e9875e173289fc50d0de9302e9fb8be90d921a8ca848863101231f42338c0b07ca3f8c09d8301047644fc340868f19be00743518713109a1acc3d485d7020655dcab04c0ba8f2302a824d0490c9615a4974548ba91655f49fb95590d922fa4a7c94f7027608ecab38c46aafb522c9fb955917d255fc35186c910c620241f29581027655f47f155818d460c0411d942d0d0244faabfc6a320a2312aa45d3f717e12fa6a458be88ff7119c1f28379088a120420687e50ff553c60f894f0aafb1a0ca16557b86f221f2abcd553203e337c2d5801d2aef1b74ab8557588ce20faab9cc09281231647f18c7eaae305e40be80df012155be9a89277184a0f9464f556d861e0bb2ab5c4671fc546468c882532ad30074018839498ab1b243638c54aacf0f9433e556588ca4d625f4cbe92ac713d42758be697d32fa42778c26aac3554c80f85a6a6b31a9c9ac524187ca4902636c6c718d9557e94987af05b61a2c3429280a6a3119c9a85509aa12301431f8b1e91fb53ac35188fcaabb1a2c16d555b8a5a3c12aaccc470c722c32615c6c90d8e30aaaabcab90bd62f3aaaac4ed18ad554e2b88cdeaa7f13cc2768c58aa6b0474aa754e585720cc2a04cc5908ce30da3fac4ed0fe94fde259940907220e2c28494e508d65474a9a86a70dfe0c549b186df0de614c42ce93f72a8654faa9ad54127fe54faa91c4332a415396a048391071611aca728c0d061e4b6c03b88dd2a3a0bcc02a953ea9cb502428486a70e0e) (q (ReplayFast.packedGroup 6 0x158ca888b1b03f612c45e594b90bca52d24bcc46b0d524cfc0a5869f15ba18f438c95472a4d1c66354871892e31e7415d86e90a8225e44b8863d0d561a7c82894ef09e6159c8b08aa492f31a7c56e95a10c7a549a4b8cb15160a18d42799478920313d457b483f8d3e07ec41287128f3b098c235879d09d61b242848abf170e0f9c34f8713299a2096412902905c20b6c081868f2b52125a3cecabf0a8231ba39ac32518711c66a97846b094254b2374c26305762afc3748c6d175a1cd438c86350f3a2e8c5c4479d9636302c5b6478f8bce29d239acbad0d3a2c3c6258b6528ee5082374c2630d3a0aec11e8c4f09e61ba459a94db28fe2e12374c2630576313c279814b060208ec281869d0d8e18d438990690ff20f8c2738f1308ca1434a7e4263930e2afc6418abf04c62cda2a0c14b19be052c01885031e0a11cc1f4c52b07ee139a131c6e925c613cc55f83e70d3e0aecabe86eb0f1e098c635885b20564d4409d8c0c84c72afc1f3878f2afa054c96d823b170e25c40fd869f09e62184413890107020ddc1be885b105e40ac36887af0f3a159c834860f1db6098c32780cf01061cb439a87550f8a1fcc1f4844f0a1e4d442a0917905c11e3e279869f2afa2e2c63987130ff21e3c4ea46eb82963032374d2e309e62afc1f3869f057655f441f86e915ce25e458c46e9957e0f9c34f82bb2afa4b8c279885b20561b443d7883b10da20fc3748c9f170631ac2879351027626a2374c69f157e0aecabe83e725c613cc42d882f205620ec436883f1942545c4b88bff16aa305c37593510dd25084324813b11ba175c2e781ed19bd25c6279869f2a3e396c0fd8b6a907f052c281953487cf18f431a8b32857720fc11e82bb163a2c8c6198b6f18ea18e4363869d2ab6314c2768467064a53e4a7b813b047626ec4b886810d6d0aee5858b23107e08f415d84f307ce2b8498e810912e90f9e591823d107e0aec279955b07ce2dd498e810913850f9eacc84f30d3a18e441d885b109620bc19294f92a5e53dc61c813b05ce08ec94086b90d021a0c35685d70c1e25c43248c5d0df212ac2e942bb8576556cad142bb960e30ec31c86c7173a247c34e93f70e2620ec40e884d0f7a556c61494f929ee04ec11d867d07ca0f9c4d68b5b036e51d481b82bb056a14fc35c8195079246d2591c83f130f08f44b9cabf191d20fe59189872ab620fc62a869f186e2c7c56f8b110c6a13b4431883b0e261ff4425902928d204244b94c37907e2c8c4c3955b2aaa2dc4605c69f0c7a51fa591c83f1869261eaad883f18aa2afc61b8c59281254fc1928abf18fe2c8c2b386350d3e53e4a7b813b047625c69fb885b101220bc265947d0c1d20feaad823d107e302c4c3959d09e62b9498e810912e22bec5d1c4f30d3e557c41d94910b0a4c6259ec0dd089d261e41f8c0b09e61a7c31e83251616261ca3f955b29f253dc09d823b20b62e024c3c63d09e6556c34f8ba3130e2d0438987f90f1e262a4c3c63d167a261c0848c5a981720fc279955b0d3e2afca9b8c0b15ce2ccc58c863512f31c4c3fc878f12f1302e55f955b2a6e20fc279869f0c7a522438987f918162e1aa44cabf2ab631ba9ffc7c50e59416e31e84f30d3e1b1c9fb885b101220bcacb86490df214349c39575036e26e2242c82709092d7e29886f0907f556c41f92e296174d8c29883150dfe1bccaa28143028e01dc96d93ff2a5e560c65a84a704a6031c34c801d038e1b6c08e905b02fd20fe1928b0d2ac630ac585869f29f253dc09d823b10b620bc41f86492b2e2d7ca3fc1fb2abd20fe34f886310121be4286883f18594fce9f99596907f53c441f547d8a1a192437c537781ba0a3c38f52e3957e3132585c63d0c6a2c2a8c9c23b04c53fae3598feb26ed4466a8680c69c8308ec3094b21a666240255fcabf047a31dc55f8b2118f932160fd94b29873532c1764b21957e569c2598b2118ae2dc461a81fb09da1a7c363863510c2209c480837d09722f3a618ce4118712ec603d9118957f51fc55f4b2783f62c9a5d6c4f309d630c25d0c04d23252c9ea3e8ae8957f321411e95a718da2bec9718bf9174231846488c0f175a2dd459386a310b640ac374823b157e07d415c8fe8975b547c3518b7697432eb45d88b931742547c3518b3ea5c708f457d8c852b4e31b434f94ff2b5a5224971951f09d61a7c636885b20561b443ce8b312aa21ba411d95a515994b8e28784eb16a64b8c4d35489990a08f457d95a7291156b611e8c8529fe1a7c57d8bb9172e547c5da55a583f60ae413154ffab4e321411e8afb18da5692374c50f09d60bec180830502761ba4341883ea5c71a8cad64b5b96b626b40db94fe8dd7143c350883b0dd621b497155ad836e4e1aad2cb1716d207ec4dc869f09665694ad68c2ca9131a7c6368c71167232742758861104e2e240fd89010966313c1be84b917c94c6e08487130f521fe498d46eb8a1e13ac41d885b10da40ac41786eb26a2183c1829488ab5f13ccad6c109288156ae41195a986de163a40bc8170a7d565e2b3860e938f2ec44e38b2d18c6565c56252bb83f64aec13255a78d4a052c239933fa67e337aad2c4f32ac5568e27984eb1851568627984eb16b125760fb895cab3f12cc616559d8d921b1c58a559ba8e62a52accc6c90d8e317aacbc4eb28e5565636486c718d1) (ReplayFast.packedGroup 6 0x18d4acb4ed78e0a3b5a9d5c6352755010606780409eff0f547bf4f79819a3de28dac4ff23692d6e2818b5aa4a3191492853ef8d464fba833c29b20cd49560c392548a9b038c2a6509b8b6e425c84d821ca20716dc8818024a8eb0f1401e8062a8df1e0c3938061000a0862925c1351f820f0480788590022000c925491580de24529c2c69f27094b2635092c8a8d30b2416380c6a89313bc389542da0462f42a10c04f0729501e07390b8a7fb091417f53f7869a0c7e1519324863b0c7c18e80c6a76f06d427b853ea74f326c31b8c20a74b4b6c187826906a1470e04491c2a743012c0278176a16b02c485a533f80ee01ec27352e3825a0bc25c1c07700ea02ac05a8b82970b140c5c252d58b5a169c2b78394a52713b4a4852818eae1c8a937c1cb249d49262338486970b2e1427392490346031a631c50918c600ca928c5710406169a8fdc0b1235147860bf817b01ee4c228dec033028e0bf28dac51d253936ee2358dbaa2ef0e2c2378496a24b01dc03c83009fbb01ec7ee50c38a6a22eca81506985ee0bb25adc14916b5416e8b984e4a0a30a74151862a8dcb02bc3724c558ada169c62a904d80a216927c0c0431f013fae016926e9fbb0d7c0194db78d3a449264fc009103d08fe305823e98ff0dac1fa4c758d4645da635c2ab044d0fa6281847b02920fa42818b8509c60fdc0a4900a98cf05142714c638226051caa74abb80763ec254bca97157611145514c5f8072018a62ec63f04cd268627a89a097ff2ffc9fe8ef498b30ae41304c558ada18bc87085a698a7012c8c54c3b893a1a625ffc23117fd30de156822698631aac7ee4c27836e305e27a8c16973b2e74a9c4c17888a150a3fdc6370ff5302e7bb822d1e792ffe9fe8f2a97a3013c08e4bcb825e12b25e0c507275d2eb607c8698974708dc1178f2a973b06740bc4b858a0613825c1c1d702ed2deeabf84f325252dd6044817a96b711ec2714b3384963c34590c56d0c86092c315862f086a1a9c1fa836b16412c8e25a86009643092ca7b92ef23660bea58fc31123c12c663218b138a0e49e2588d497294d2c3e8b08aac9617119c276879c9603159c9d24af783f6538a579c14b09cd0f9e1f384af04792b8e0999208938f271c5804ae18ace1832562c5db19292afe2779182952317942f38a9492e3007408e924e8a8313b427c8bfa87cf0f9c11e8afb0a822afc636897115222b145c08c9d293a31a2548cb390d562a42562c69f158a07ecaaf84ed28de2b763558c70958b2e245b486ab09da1ad425a940692e308f46278c47161a2d8435581fb12e23faa55fd3bd04792a465728b1709da50b24b8c5e5096a2f12480c6c50d8e312a266c37f09990f9e48083e7047a26ec62684b512e231ac5f084ed2b1125c611e89bb096a25c24eac31523f5271e0fb8aa293771474782497198de2f8c1be897112e72cdc0fd8b8692e32c8443e4901896e08f2402c7af274d1e769d0885a8e331f743f5453d8a7a13b42778bf28a7b30bc27c8bfe8a270ca40a182fc899b0df45e042bb86f617a49c54263864e54c417d423d84c60aec11e8c768577098c11e84cd057613ac2a08c5e857708f413184cd157e322c34e82bb191a2bec82842bb8e3208f455f8263099a322c15d8c3b191a1aac2a08c5f08ce25ca266c263047a15045fc823d12021e7457d8541099a098c96d87191f1607b41298287065a1b1c4b889bb0d56143c817884910a621347ed881d100a401c289853f0a7a01cc0c380db24a126ee34e8b7b165a2b14368928103ea526a4b8c69d20a2318a480c263047a26ec4b8479d84c608f43ce89c712022fe24e3c263047a26ee2a095a28f3b1e742668263047a25c448089bb290a18e45968b1312ea1aac28790c293771b1c34e904d0d3a271a4b8c79d099a098c11e854112e218e45838b2d1626119c35589738a1e27524b8c6c70d3a413434e8b7b165a557c0fa8ac48f3b1c6415d44cd847a098c4b944cb8c1a4edc2664263899631f4265879d29ae098c4b88567047a2bec54886850d560b6c4dd87af0bca5122548d1611fda17942588a90954f1b1c277952894df4b542c549bb8e3212c45e849a98d3225e62ba8db692e3132c55f8c8284c71e742658971163e07ec31e82630576320435594e30bce2ada4b8c5410ace18d4131879d099625e43559161154e18d4363869f250213b44b849798a82098c15d879d09962c946188c0a92e3309c58881fb28dd2406354846d02964cfa3cec4cb16e11ba602891bc899725e4480879d047a26a43748afb12e2143c35584eb205e132c346916114dd25c6275869f12e11ba64d48979120213ac36486e908d6142441f8719166920fe31e883e935325e4480879d137626a24eac4cb205d26ee31a951493531ba431a8979120213ac364879d0d3e26a43899029109a12c457949a98e321ba24c3c4670997212c42488031fb652a42654979920213ac364879d0d3e25e4571863d130e1c648268b84930f0aec63349798c6a240427586c90f3a1a7c82689790e322e22434c6ab10d125e631a89010f3a1a7c37484eb20a11216242858a92e318f482849018f3a1a7c4b886a90a1211ac99f814b12f21c6463689870d5626a458a863512024a024d4c6ab0c7a3e2c2b181fb08d6505c8178103109656ac24b498792e211ac354933f02961c643ce89791f16))))) (q (q (q (ReplayFast.packedGroup 6 0x16c41df8417001a0e9c3ea909d105a204c3f690a30bde196caa88b3d08a60c1c28884f510bd1e8e2d883bf082e1e8c84e83a6acc312846d7565f8b6e0d5c21283a8acbb09d4629565b87a2240ab2cc08902fd4b76a7292dd2a153b5629c8ed49d3718f431d8b029c433a6c710565789361a62252c4a5208942b606990ac936b26144da4c678a06319a732d6571cca10146d6565788160ffc6d5565586ae4baab29c74b03fd594636d86d30d4a1aa42b084c28e7b1a9c39e564f80a20e6ab26c6a505ee32eab24c04b0d4e1aa4b24564b87fe553c30587eb0fba0faab24c35f0735553e1ff954e97871b8c5e15647853208bc39b56458d4a0bdc66a4d459a8a16cc2da8d829a8b35142d88d3ca53f433c227505ba6924d141414efd85ee0bba762c0110741302e5428f1704563cf2542c22f046a3bd24ebcba31815261694f89851415252e4af894a92c708bc762495f92be06dc0d989d692bf2a140d889de9297258c4af81b512953bce29a905b018d2a1e7798efc94ef29dc5318a86ac8718fc132564188ce2a9e31b8aa6ac7f0f342d2563d820a316a8bec50722f953d634e94f4ac7701d403c9184a0b702e405a807b00ee416ab1cc07500f21b54141545b89ee516ab1bd1df0c591cce2eb83c30e6558d62eb93909de708bc11b82351de558ce3989631a13a538ab17c07900ee0c94181562d80ee0c02b15c157037558a603b8302abcb15ccaf2525f8bce07e492f90c0ac4f1b1c31b84fd1075589613582a10602068406356238d9e578e2f395e29ddf3bbc14056218ada00bc125929523ae0c0421a814f07e9587e03c807b23ad463632283912319587612588b72c370a0c070808eac3314b4378561789ee20ea9d5c37f27555856b0a8d8cac0358045b155f987820f14afc8d80ac2b0f046c0560186fe2d52a6bc1532c012dbe31d88f8963b035c06a8d54824f03bc093421b83ba08ac10d4adf94f62dbc0fb8ade956b535c55a8b1cac271a3c16d56118d4e1a942fd560f8d4e1a943015119a8d24462b06d14f29c5582e071960988521172af4c63d2bd1581e12592daabf335ec02895f8ac0b004c10c5603a29e019a3e3c7cd0f8d580606894e3080249a2affc0e5050957f606b9474abf70794a9a55f98d4e1aa48c455f79472042450455f5987a176462155f381c205faaf8c3af2bdf1a9c35295b4a0ab037482a535389960f94308868d26a5132e31b83e509de132aaf6d363063e3a7aaf5c19d26c54fde18a959127ce247437f93f6a8fb3304a9553f7a7ee51f2911c6a9244557a60fd88f8a5874b0c87c55e7848e0c02af2c65d0b9946ee00e91baabc707e447c55e18c8a412aaefc65d1d3d577632285a6863f10ec18f55db8a661bd2aecc43b0866495aa81c1a32a0554562398c7e9e5f1a9ca8a864526853bf677e822d04563c3a77ecefd04623cba19ec6bf0679293606a82371499575e06a828922b94246197828d212157560f1926a95ef1aac31e8af6aba71aa428086dea82b143ca0a55d182b600fc06680810c7e3812830c0ef030a4182ae7c4ff0a0e05429f0c35907d64f841c255c98092462aa38d471060156de0268117029e0bf288bc43b222d3a6eae48e9b2b6d57362848496ab9701e41549406ab93056cadb55c7852e0872882c5b5052e441278ec4251e39506601e8359080a5064ae2c0cb00c9570e0c380db0e81563e335958f0cdd570637f831d0de956fe1bd8468ab7b1a8427d883aab6f371c0aa8dbe9d37056474d55b5ab6e56d456855bb958629fc0fd8a72ab7307d40fb8b78ab6f56dc56085d9159156de2f085e7190d56d664785dd192917a62f48c8eab2f00ecacb55b3846e01a2ad8c03b00c551be116946eab5b411411355ab806e0202ad4c4ef1481569e079813e849b1984126862aab4710cc26e93d2ab431314acec43327a542be0c28135215d56662628150a1f743ec15e559784620182ac4c35b083a0e8aac1c03700c555fe05780c308b954862149520aaeb450c96d420f8b36083a82ac28f20aa3ef2ab1c41b04ba4dda5d5c0710512095c82b4a4d85120b0a50ac56b0be2169a4e0d275074626360068013042125664ac8bab131a06cc50a495992b229340d889c092b306dc0da8958aaab0a8c893855eaaa318e432b54a9aa7e139c27195230b5129be32094a891f323e43408a6e91f323e4359511f81aa447c032554f882a113a107c051041d551e1118206a6971a7c9a586810cfe507aa9fc69709c6139c1b69572aa7710cc1fa553987e6138281cc69d09fa40e2a9ac0511fb954c602a82fd01f600caa97c5b70b663e62742c28b1d0954b656695298c6e2a82a93c63b1839547e1278245047954560b986dea9ff05ac0a854fd8b86480aa78c03901e20554069813f2502018aa77c1930119538e20e835b0741536e0788183027d532e07d8708a973064c09554b58c4a4452a59c0e30852023c00f83f49c3304dc09a8e18a95315b43154dc18a02370289fc305227d529e06a8064a93b15cc94a549789e64c72a48c4f510752bf62818afca20710940ee9102a15f034c0dc90af00c552261de8fb8a5f74bec032471d8e3a1acaa42c05700aa0bca40dc645103616aa94ac643252951fe2e58c3690f300fc43c4fc1882e3f027dec28f1f790c360c6830c83ff04c40ff547d8dfe54ea570c63515c12bce2818af2a8ef) (ReplayFast.packedGroup 6 0xc0e3a4875121061f5c18181db03c607a46cd8d9f1eae095412b93351b410c0e113947f0b5e17046d48db108460f0c1d340bb9b32066c6d2819d1b5e065c6cb80b5284e36cc83e842705361d3cb5087b701aa419a05acd990336065c0f4830280bb01740698135017636cca1381e303d2366c6cf803b00c21c8439487470f4a11046d280b50f22424a220c18108813fe697e8124817704d47d68ff90076366c19180ba9ff304d402e80d303023fe4030800922913fe6186805d0302034c8a990531b2e0a6c0d08da480bb598c060805d061a04d402f8db31b324d1c0cb819d03c64cec97e8daf28fe16bc6d494b908464bfa220c12503424bf202ec1810182017499d82272692366c9a38d9f046259f46d98071052a36846ca8da32c0a0b8c90284411b5a3664b4280d7032e4bf4835405d9ff236c40c085af0b82170c6d98da9084a01746ca81a5033e069c0cc8da51b2e36bc6cc829b0dc601bc069873e80bb3fe46d885c11b66170c6d4842500b958166d182311b420d1419c84411b3101766d48db30b5e060409487510fae0e9c1d4805d001a0044835943b85365a527fcc0af018208dc6d18da105ce0b8c6ca80b51ff23662a13c0c1044e17046d8947f1b5216bc0c083c3284e36bc21196471b2a5a441d35427834e06a40ce8d95016a36629a3cd9b046a08c4849cdb12126368297fc7510fae0e9a186d2ff061a366297fc1351b2a368cb3c8fad026a36542518da901a606040d28da50536067c6cb806f21461e0484e92ff1f0e0ea402f9604a5ff16dc886430d9f5a03040cc8197033636546cb8da5061a368c6ce886701aa035c6d0943b1b5944362518da8a0cf419c6d0430d826a36646d180af01820c3406a910c861b066c6d2829b033a36bc3718427032e365c037818122ba1d043da87b90cb616bc9a4830d1b3d476e1ef910ea21b3fe46d04441816a36c40698da5018232a405d8d9b046236848498db3053611046d485c3044e4d246cf84a500e236bc213908aa127030c05780c10b8247bc337934923b511060c0829b084a509c8458071035700346cf83a90b5e4d2205dc0b51b62034c06081e327b64cec6d485af0b8236cc212924d25ee369a05ac0d31b4a060405d80b5195206ac6d98441212608d46cd81e3268a5a942d785c71b521a641e196a31b5e068c6cb92fd221a4d1c3a8900f1b4e1f5c39392f300c611ec003884f074636b420e92fea127034c0c090931b3600ecb438060a12706ac6d980d31b4a5a946d483c32d4601a46d7872103461d1c64fd10d1b2d11060698da50302368411b8441212506ae0698da503025a7c0d58d97034636bc3718c9f22da3682b53d5971b35327e06981ab1b2e068c6d784272d3e36940c080bb016a32a4b5382351b36078cb5193451b52172434c80ff25e6369c87b9347193e1c82b53cda51b5e034c0c090930f6e419a8b6c0d3065e08dc8b6830aad4b03042e5933aad47034c0c080af01820f0c2118e97051a0a4c6d08d9f2d3b09a416741abad3e06ac6d484252d4106ae0d68121027606ac65484a501e65a7cb50841b084236b46d5969d030202ec65493471b4e01447f98fdd0b9248c2b50c0f300de0604835569f85360c8c6d2569d9b3600ec11a9152ad370a641178413086e10ac218865b1b5e36b46d583c901ae0efc2888452ad33035c8895697a24a5a4cb4ad4391b495a4e146829b1b4236cc074842f22713a3e1e1822f0b6a3a3a88dc5af22355a463e9900f02515a3e9a2967d1b355a3620a835907d54c561db83c7076a0d746d3501b9b66106c06e85af050e128c6ca8191043e36741528d9f267a204c32d86e3194d087e0c88ed12146421c3c0800f043d3b46004800b1da13ffe15590411b390ec66d980c50162106c2128427084236b46d48daf1b560ec41d78fff0ae64c5428e84609fff0ebc80d851d1ffd5a2e0c281870bd95a261448257057d12ae0748dad082e10642558da8a0c7418c0325687a0ca43c2b42cca9082e10646d484a51b5d3fd620c8ff4ad070f042a38dacad03061c146881eacff01c414990a2a28f0a2c1488da1228e367ab3ec22b2cf7368cb3cc2e71b394bce1b192f2acef015c654959700c2366c01a81e3007a00cc1b18da6aceb368411880dd051e4d2415f82571b3d59ce98883c1046200ecb3456718672368ab37cca903d6595ab36d0d12cd70d146d1566981ae0192b33c0dd08a520f68208d9d01ba20f484e8813084a56742d793492676367c155933d1b4a59960c896639b2a591e1738da2ab3b0f04aa8c425074d50e61718da2a78301c4a1c521f89423652820c0dd053208b47dec3c11e393eb62128427195736a4653c49f1b5d217e038806f105b367c17c8d968bdf16cc2f796468f47195c30283f6895712ac6d745ef8002002c90f43bf80e6105439b4229882e0efc41e909d07460d5400983570452369a1dfc28f01ba105c32b865b0c0a1b841df83a3213a1fb422985371176365c0c6818b0bdb36941748d94877f0d54ab94229860e36c414784172b3a55cc26e86051b2e40840c6818b1b3636946ca82e91b3a16dc11493c0860f1e8c18382371f790c1e11b87a30b620efc14780dd082e329c65582bf10be0e8c3ea909d105a204c3f685ed0bde3eb432d9551167a114c27a938510b621b441792c521460c1c288904090bf0a3c06e87a3057e)) (q (ReplayFast.packedGroup 6 0x39cc074885d0e76450c1d8522b994e035c0179085076a16bc23b8f971b2a03f40768ca9032610648438ed1223737bc6ce5085a10a403c39393471b3a446c6d083cf07ae48ac6d35361a9fa36c288dc02d00ba39cc14f911aa68f421480787270e9e417c1db80fd262e4d1c6d0809d1ce54d1e1db80fd25fe08bc99ac3d71b614bfe97f8064a62f08b479692ff800a085a842cf971b2a42140c98ca6a10b3e5c6ca80ed025539ce7cb8d9501fa03b401792ff053e0a8414e8d9d1b4a367c0c88071210a428c06b8dad07a60ed42d793c30e9b1d3473952ff9f2e365407e80ed005e0084013805d1952031c42e80c901ca36b46cc8135030a0494835900f00de00043938d9700c603fc1db83c9201a36c288dd11b1b66172c11352ed886e10c46d784c71b55499e07e923d81da421a915d2591b613e5e7cb91eb9b4a0b946d151d58042009c02e80c901ae031c2178dac9f2f03ec9574def8b921a623afc02d044d03f607e875f287636ca3f0c12b2022538a3afc28701fa00b46548477044e1c3e2e3869881fb026c14380ed005e0084013805d1b3a0a6414b828b052236cc6d28da11b3e1c3c7bd80c71b320be46cb875f1bde366c976866f007608ac6d787e101fa11ec6ca83fd026a36ac87e92811f2d1f862d7809b19521a6491593611b5236c493393bb1b551d7e6ce82911b3e00bc013802100360a646d9802d1952188c91d470f9b3a0a646d984351b5610e46d4835b087636bc1488d9f0516368414b8da5014e028407682f91b2e131c7cb87590ebe1f841f686051bde366c0ee803b0e1d451e14c8db300ba10bc8a351c7832a0b946d24ff583123fd23dcc5b3053208bc10c87870fe61ee4b4d516d8bf656d46d8511b883610942108dad1b5236ac03d885ca20b0a8c06382d308764d8a85cc6e11b32061406480ab1b420ab402e813501d6368c1718da52d260cbc8b6830b1b621ecc2e0872526765a9a850c1910e4a035cb3f8d9f0e421f340048011103e0a5c6ce93490b5e172c4278da8a0cf064409a8ff92d0e035c654806307820f246d48db1116a595a7fcc19101ae00040038003007604946cd87510e964d143eb85af109e36a42e58db31f8f106c14d90a293830a744e04f2d845a529a741d66d1b31327e4338556922b035c21f8dab1cca10542264867898a145a39dc2a321711cde39b8195031236946cc967123d51cde1e080d7084a0a54038915d103e1d0480787210fae1cdc39d85b71b3a4d146cd803b00ca5a3c6ca8ec529711cee0388295084a035c39d473781ae1d043eb911a861b0ee48504241853e0b3c12a82d308660c0c6d591230f9e420c1868d9f052a182c120430d886636ac89187d70e560f0406b82691b3600ec18780651b4a59f414d8d9503223ea211fc295047d0c0e2d783031b3a0a7c16982cf20b619142fd82f51b450c0e2d7841701ae01742db8db308760a8c337855f239e18143708da5042a450c0638d9f00ee07847e38d96842b0a5c02a8d950322368c79694051b320cb409a830b0f661ed43a5942522b9069e82f8e7280bb08541db83031b5a035c0d38da900ba367406183c50792369c6d89203093e16bc2df84a31b5e36cc6ca9093061a0a6410f89151b4a06846cb4215860636b410a84191b5e069c2f7c49f1b5108562f78d99060636b406b821500de00040048d97033e06846ca8da5026a3a0c91e4215860636b406b821500ba36740c088671b6208bc7fc873690cf069c6d488671b6616fc6d183d72211219e1818dad01ae069c6d4805d1b3a0604186829921461c94031800320d6419a2f7c3031b5a035c10a805d1b3a06040cc8197033636546cb92fd1b4a01bc14b873720d608b46d1830d1b423cb46d942158b5e069c6d483031b5a01746ce8181018608542f783b5259a0d541ae8dab1b4e01cc98b803d2146444c3e5822f070a368c6d8857f238d085602e8d9d052e085464f45ef8b5e069c6d4805d1b3a06041eb83cf1b62369c11785ef007a36cc889807100e6367c73f8daa834f01746ce88671b2a06946d282970302067c6cb806f060636b40cc8d9901b6069c6d783c1082e457440890a3213a14e406180c1220a14628a9c3b923b944161d38f870dc216bc3398db290cf0c0c6d688671b3243fe06d84172495219e1818dad082e01746ce81970336365c6d280d710cd424e2118da9084e107c6d98dab06ca240a181c3031b620f7cabf4f57a21e36624e0c26924590c0e02e8d9d060627040698d99033636947ab90ff1b513d5e11785b50786441400991d493830c0c02e8d9d045e06047ab8da90b6a0f0c4e08ff9852e327e6d28ff9193e41940345067894636527fcc19b034a366409a8d949eaf0f4cabf45ef845e0a642f7430380ba367411780c3015e0c0c743c3b708b90c0e04e8e871b5e108c6d483030e42107c6d5836500ca00d401e83d31b4e4b843724e8780ba36740c081a7035206746ca8e871b490c0e83c80a700ba367418185af04390c0e3a3809d00ba36740c083031b4a3d5c6d781a7033a3654743ce871b313d5e20f8dab07a64b3264fc181034a06847fc8d9488830354acb4303833606940d08d99193e365202ed64700b902eeb3780b58b86089a02ec0b51b663654186805d017502d66ca80c1016a509c09a8d991b46065c0ce819b25fa36bc6d28303297102d605a805d1b29) (q (ReplayFast.packedGroup 6 0x449402e82a308ee031a747c22f046a36749a28d9a88ef0174892812b1b5a10d46d584391b52448c3eb872b0faa417c20983c901ae0a8c7478d9d2172591c0318d951b463fec23b50b9804232a401e803b1b4e366c84bc1e325e5424e19f8d98a11f36846cd908b853a5a72843c5c1269141de20b83b92339419e6d48d9d0516035c8208db3086a36ac1e094e30faa1f5c82f872b25fd3e5e0c48d98995736cc21a8dab087636bc1e0835b00e6035c20981e91b3e0a242f690768467368406a8439086236cc6d5822703c607a46cd8d9f0466423a2f6c193032a17b23e8c0d705560a941568da51b3e36cc0c880711f8d1ece02e8f9722711ec66d187b11b420a4c0388fff01a60b9c3e88d951b5a422c074805d0826449489c47b1852608ec0388fff2d16034c02b802105621ecc11b82311b62366c92981e308261ec484380631956369c0289066a10f104c02b8021006a00f46d390679fba53f46d5841d1b511ec639087b124b932ae1db83bd212632aa3d9cda128723694b148fff01aa008492e87b30e4a59da7ffc1352cc53e5e0728d9901d2220e6d6886b9b461f4617382e31b2a419c6d245b98ada16aa0d5c86b0fa236846d8842f1b4621944418d9d045a0a2c6cc80d519523e5c2d785bf0b7236a41ef86c10c0606ac73d83bd1b4e16846cd81dd043241e43909597026a30ec6ca41ab835636bc013921e9f2f36c49178da2910702c42e0867305ce42e46ca486b885e36c402e88830fa236841458db110d6368c4328d9901aa10bc1ef86c108c218042a385af0b7e36bc6d481ab03122632435c42f00ba21ac1168d9c91073674435c2ad0b824ed2432c0e7085e476a42cc35d2cb51f466d8842f01d21d7e1ef845c8e9f0ba49028da5065a43ba3a6d66b1b311cee0698d9901aa368406b8dad00ba368c1a290aa894b59bc11343fd8c860a121d8c7cd29c5087e0c493308357108c6d483d5212504ae074873a804f366409a812b004e368404e80a700ae367405e80ad082632a49048d9b059e09dc2a2845e8257449402e812b05464562013c057004d04ae6cc8da101fa104c02e80c710ae367485c85471b3203f4052841300ba14d40d584c525fa04ac6cb41ab995222ec6d5841d1b52172c25282268257220c42c40fd855a009e42b8d9c804332a401783b11b5248046cb80ff0042104c2128423083a36cc6d78dab09ba0ff43108698804348046cb8f971b2a03f40768021004e01740d58daf0256087c6d992750876031c3a68dad2622458c6cc8da1026a0cd23a6c74d0e9e36623a6c3b11b521d7c6ce83c1004e008410f8db3035636bc18f8da10fa23a142d78f971b2a03f4095874d24ea46e40c891cf1b491f4610f8db30ebe36740d58daf0042009c3a78d99063e08b46d0474f825606ac6d7874d076236a47cb924b1b29087e0d58daf02561d349008d97076236a47cb8d950042087c6d091631b5a1d3c9258d988e9f04ac0d58daf043e36847cb8d950ebe36743a680fd076236a42db9424843f0ec46d4875f1b3a16dc0d58daf02561d347cb8d9501fa0084013822d131a06146cc9157208236b2095c75f1b3a0ec46d48f971b2a03f4432812b0fa236cc2db821f1b4a0a841538da11b3e08b47ff90991b5a1e1c3eb90972cbe36ac7f88da682571d7c6ce83b11b523e5c6ca80ed013203546d082a3053a04ac6d98d9f0e9e16dc0d347d19f2e365407e80ed055e0aa46d28d9f03221f42432c1ab1b5e48046cb8f971b2a03f407684dd1b5601cc432886b1b660abc6d28191210d21ae43292011b2e06ac6d784dd1b5613143af8d9d076236a47cb8d9501fa16dc10f93391b4a182c1538d9e90cb06ac6d78f971b2a03b404c80d51b420a8c14e812b1b66367c3a487dd2402365c1d88da9098a13744358daa8ebf1d7c14f8da101aa3e5c6ca82ab1b4a06441528d9f00e2499a3afc865076236a47cb8d9501da0f043af85af074e1f4c80793c32d2921960d58daf0e9a3e5c6ca8021004e36b48ab8d99030a04d40d58daf2402365c1d88da91f2e365407e80ed20d63a5c03983bd1b56369c26e8ff08e9b0084013805d0192035c063842d1b5906ae3a68d9d03560aac7cb8d95032648046cb80fd01da219484380711ce5219601688650b5e089a0d5cda5076236a40768f971b2a52e43a887d70e961d346ce819301fa4754843967f035547569008d9701fe32a406a8da1053e56b42d788648e9b48f46d083b11b5247546d985b70e9a3e5c6ca819301fa03b44328ed1210d1d367cb8d9501da0a746cf874d2971509610f8da51b460ce486851d5a47a36847cb8d95032603f407682a323aa421c93ad2011b2e00bc93a53478b6e08b44c6523d81aa3e5c6ca8193076236a49008d9701fa00bc116898d0b6e36cc91e927580e201cc6cf8dab086a18940a783fca47b3e5c6ca80fd032648f24c6d275131a0ea2900cf9702764802915d1231b5521961d88da91f2e36540768021004e017406480d7018e36b421684291b5e21946d5511b8b9642167d68db29ce70be46cf4477826a36621d8cf971b2a03f407683b1082610dc218842b1b5e36ac6d6819300e6035c84343b1876236849158dad005e421423b83b51f2e3654076849f1b5e064c095900f1ce604d46cc9311221d39ce06a85af01fa32a4a37911a876348ac6d6802f210a0ed4010802700ba) (ReplayFast.packedGroup 6 0x36cc14780bd041608c46cd8da3107a0b8c173865b0cae36946ca86050dc61a640c88daf1f5236ac21984d91761082e06a83b1006a001c01e803b109e369c6cd87d50b42078c3d29101041502f639087cd2b3900ae05d8da9004a0ac402e933b1b3600ec11883b10e521e94b3a822719564ed2012cda1017a36c4012802b1b3a0a7c05d42118c16090a015c02b1b4636848f182fa817f471c0c98d94805700ac115908e805702fc6d680d71b42009402c802b00ba368c1209143047e104c21b84310872366c6d78dab1b66077403993e50532417c18182108483368c05f8dad01ae36840128059005602f46d8805d1b3e01c4148909920be090413b80c7082610dc85e8daf0607471c9e68d9484ef367c03d88c11b5616ec2df86311b66182c461423fa116368205fcda1017a36c47bf8025817a36c4012875f017d08561ed845c817f00946d4802b00ba36b405f8dab047e367c03c91432272367410a80551b2a09dc7d48297094909de0c28191060508fe11f823b25b508fe05f8dab1b5236b411f90c91b3908fe11d802b22461f3c84181e122aa36cc17d823f054243b205fcdad004a02fc10a82d304830a8417d421580ba50148a140bf804a017403d91391b3a36a420b80d7017e36cc15180c70482367ca5a86e1062a08546d24241847610f46d140bf882e035c14c83b30456366c6d18345067236646d281872116367cb3f87811e8100966d480c5004a0b4c8998413005602f41208d9d2cd6366406980bf1b5a11dc6d9843b086a09dc6d78dab213a01cc99684a5ace2369223bc299076608ac6cd8da304d210f619c82fa817f59ac6cc80d30826031405f80b900ba06ac8ac8429228e36cc6d78dab031201cc89543b381ae3ef213bc1ab086a48ac6d64241817a00ac20980c51b6209046d68e8301a6008402e8fff249a369c1ed84592b9e3032120c0c52cda08064358d98804b031401282cf018a0804169826d04ee367c6cd822b1b3a368c7fd83391b321ec46d24201818a0b4c65483b2804b00ac6d48ca9040236b401291ef22aa10d46d591230fae1cac1d8803b1b3609dc1d94025882636a401582011b5a035c1e0870b24ca03146548db3004a36741208dab086636bc39b8d9f27aa0b4c1d9d44b1b4509062098da9005608046d683c101ae49943858db3004a367405e8db107c6090421e4201817a00ac20980c5017e02e46d8805d035648148ac84291b660b3c6d78dab040200f401d8da71b360f6c2d082772356180a100c255240a0ecc6ce82011b3627046cf860b108908069f2877704010ece1ad920507521f4c80787b50bda0ecc6ca90f10e990ece2f6874f05d20a6c6d2420186b609549f281dd22061dfc10083b7210615fc301823f235609b46cf43b1878259a2181d0931b4900ae1d88d9d017a36c401591551b6616dc6d483b30056444418143bfa3ea59a2181c0bd1b6200ac8aa8db3076236742db8da90b5e0c0c9668dab1b3e0c2c6d39203018a0b4a185c60b087e108401e83c51cca4f842bf85fc80570ec46ce85af017a36c401591ef059e36cc062829d0b6e367c6d492031b4e0c0c1da92cd06aa36ac18583b39efe36b2185c42101ae0f14b254303817a4cd2015c0bd1b6200ac18183d71b510c0e01583b7017a0ec46ce82c7076636b406b82550b5e36c42db8417060636cc6d7830b22da0efc6cf8e7f04d236ac6cd822b0076583403243bf9b5e035c038829103c259c46d293e7032a19ac85e8605230d0c2e6d68417076e035c12a80bd1b6215fc1858d9b0b4209a46d38d9f06ae01c4b388da520ea4cb2015c0bd0762367416383b31b5a09542d78db10c0217f42bf802b1b5216dc1e083031b660c2c6cd82692ce24f9c2af866b086a475a185c22b03ba00ecb3482010ef61ca2015c0bd0b5e0ec46ce83b31b5a0174966802b086e0c2c21c8db2861736bc6d5841500e6035c19682992ce236943718195217a1edc185402b80b200ac06343b38b5e36c402e81ab1b6616dc6d4842b10ba0f54015c02b07690ec62d780bd1b620a7c9a29349076236b416782830c8a0f7c2fe43b18b5e02f46d893491b3e01741d88db3077e36a439b83031b5d0ec614f93b50172015c8f7910520b6190c33540bda24a02f42d78e8f076636743d993450e76366c01d83bf1b5216c41e18db300ca10d439083b11b550efe14f84a4876702f4892805d0b6616d46d98da90546466a10dc21b0076418a05ecda30766521405e90e487674494010805d195211dc1d9822f046a3a3c6ce8d9b1b4644e414f81e305c6104c39d92f31b4e0f1c1df8da9249a3ffc7fd8d98877f369c6d28db3086e10c421583ad1b5e1be47328bc2876711dc6d991250bae01743dc83b31b3a174c1df9143018e367c39d82a100e242646d28781093e3eb49968dae87671ee4892805d2272104c1d98da922c636b4214842d2d2e36ac6d78073078617b439d8710a2c70f0c89280211952035c8b18d9b03c64bcc6d39077007a1f5c39596688f7344943dc8d9d0f660a7c9a28d9b0e76458c2528da8a2c70f0c01d841324c51ee623b8db300ba0a641df91431b3e1cec84c90790e421ee46d4842521711ee698a8065007a369c1ae83cf07690efe14c912500ba0314209873b217236a442e8437086236b46d78dab07920efc3dc818f032a07846cb8e731b4942e61e18e7a88ef)))) (q (q (ReplayFast.packedGroup 6 0x367c1488e9703125982009d67b0fd21c84009822f045636c46cd8da30016003c0728d9901d236b40598ca90946127425086c1187636a48028daf0b2a0f0497b85391b4e24548b6836d0ae60fda009c00b001e03946cc80e91b5a128c2508da91b5e105c0c48025052e47aa007d10d1b42591c6ce828b045a00ac39087cd20f2003c02c81d50432004c1d2405980561c843e6800f1b42591c6ce828b045a41e46d684170742004c10b400f80561c846d096471b3a0a2c1e08dad03aa12840078dae80573684b238d9d2cc20a2c116800b084600940c48d9926220f041d89317000e48843c34025801603244c681d51b5a0f048dc80010761003e21187cd001603241d383a9078200349888f97103d002e00580bb1b5202fc0d5400b842a36b407e802500563674145822d01aa003c6d3803d078a08a4889872100161e32007c1e11b3e01e410a8dad01fa02ec6d48059004a00ac6ce828b01aa01741ae800f214601cc6d584312602031c6d282a91b66406c05d8da900e636ac218802b1b3a480c49e85b31b61003e0f08d9f00f208546d680bb1b520164012805d0466003c1da9301018e3694154901a801f1e0401280d501fa00ac6ce828b017636a42188dab00e61ce43ab822d03c2367c1088da505f2085c6cb800f25da0502108c0250056367414580d501fa02ec6d484311b5601cc3a08815045a10dc6d793310f3e10e46d982c3065a1b8c7a485191b3214dc9ec41e1842a36b407e80bb1b5200940158d9d051608b406a807103c24f0499e90a30b5e43a439282291b4e0d7411992cd27ba36ac1088db2846700940158d9d045a08546d687250452369c05d83cf1b5108a601e83c52cd1085610a80bb263e36a210ac0bb07a636a2105c4a30357127c6ca81931b5d03f605f8d95082602ec6d48059004a01747d68db3035636bc20c841f1b5a36ac1e9908d01fa3d5a0d5c0bb0bdd02fe88680bb8176029405f40bb817636b401280d500563674145822d03aa42e40d58db31cf60ef46d38db1213636ac214821483ab16dc10540bf817e0154114841d084636ac0ea8dae845302ec6d6802500563674145822d01aa26349a3820b8b6a06ac6d941d5817636b4216805d211a07541db968308b5075605d8dad004a00ac6ce828b045a035478e8db303560aa42da8d9f21321e1c83c87d70e420e940038f2c817f02ec6d6802500563674145822d01aa36546d180bf0b5e07546d981ab224a0f0c85c84231b5e009c2a7820b1b4a400c19d88c8841708b4ae3878320f2403c39093c300063cb20eac0250056367414580d503a902fe012802b1b3a0a2c06a80bf1b6607562129346817f365405d8dad004a00ac6ce828b045a06ac21785b5078624f474290f521e636ac6d780270a9e39fc6cf909920f21c8492c8da707b2116a05dc39f004a00ac6ce828b045a035402e904120ce0f0420b8db31cf616bc05d8d9f00f20aa406380551b2a02fc43b91b8817f06446d28193239e36ba05ec4d302a102ee0158d9d03c2105c1e0802500563674145822d042e1e1c83c87211e5a001c910402b804a03540158287055a0a941558db31b3e369403880bd1b5a106c05f8da907820c1c1058db11b36078c41e80bb0b5e196c32b86e30c1636bc6d592f704520c346d340bb804a00ac1568db3017a36b405f8da9060e36c405d91091b4502fe05d80bd1b5a00ac1528d9f055a36cc06280bf29fa170c6d392cd061636aa05fc0bb004a02f46d68db1046e0f2454a40bb80560ab46d98025017a36b41528d9f00e20aac6d28287016e03541db820b1b3602fc1db841b01aa02ec0f18057004200d401e80331b4e0e2410640bf804a08dc6d883d71b5202fc6d38da300560ab46d983b7017a36b420d835705ce365483a87d0817b00ac01280bd03aa08dc1ef8db083ab0a1c1568db3054a367c1558da503aa031406a805d046608fc3cf8f490586366419690aa847f01c406a805d0f161f143ed881f2d0219640ca818d1b321b846d78d970a9e14d412188bb098a004c7a18daa84670ab484241d581aa0edc03886050c1636aca908da7007a019439087290f4a0afc7a482c304aa368c6cc832d05ce36540c8881f084e36bc2a7823d03a9082e01d823100ca1ca43d29688817f08c46cd81e325ed02f601582a51b3e0aac6d280c50f623d5a05dd665222500ae02b802501aa01740158dad211a36ac03980bd1b5202ec20e835b046e08c40d58d9b1b4636cc99d82e305ce0a3c2d78da51b2a06448e940bd805636b402b805d085602f205dc02b1b5a015c02e80bb1b5e10b405ed125018d02ee0158dad004a02ec1e181ab1b6617b4147835b083a01cc06a90a3213a0ea414780d524e61e7c390805d0b5e4cec6cd9597017a3ffc6cc40bd851e42cc85540bb883a01cc0158dad00ae009406a80bb035636cc14785ed0e22444c2d7803b2676366a05dc02500ba4494063842f1b6616c414790f5017e368a015c057004a0ac402e802b1b62449411b83c9018e02ec1198da9060e36cc21d84351b5e36ac2f696630fc2538c00187d70e560ec205dcdb10792009411b80bb1b520eb454a40bb8b5e104c1e48025046e035402e83071b6610ec21a865f1b5e36ac89187d5213a1e943f696671e9614dc6cc81d7065a29341628d9f04aa2372015c02500ba32a405d8da9082e00ac2d785c10b7a) (q (ReplayFast.packedGroup 6 0x1b4441387af0ef51dfe31e81fb10461e9c3bdd6130b151dde2b18681270218aa3afc6a32b5d1cee27986a326351cde27a94c68e170f7c22c40178e6e05ec0a5814702fe39e43858017095e0472385d1cf0e161bbc39d86d924860dc239dc73702f6052c21d817f05f21cec2b98f8b0e9a18ba3a7c18503751d369e883f48e771bbc88b47378a06141c73c470b835210ec80193012c591bc609b94f08a4f149c33386f0863f1bfc1a7834d063e1bca32cc6590e162a7238ac04f27a20e62388c0d1006e49a4891470b951e19641bc8a928cb32a34547465781be024a305c4fb21d502763e787230742027403145ef88520fd22f6c41f261517961d88417281916360bd804702f1154e026804902f9146638986870b1112ae07b8150894b03dc0cb815088ef143c40b4437886a4f4a012c025086e179455e4437958a323a148c1f905220b821d9d655084a1c521d6d2a30b510e96321824b05050db641187a7275a162a186c30d1ea608ac792430d845e08d477f430b861608d44b1830d0a723be2186c22f1df50c2e1858ecb1e4614e4790430b861608ac76985391ea10c2e1158f4c860f303496d830f01f64d24179430386fe11a2161c6871fd90afe2b585f328c90a469bd858c8483090456e424389f6090a13bc8dd05e5090e08392a684834ef462b423f805e007c08b42338466041c0848a06846728dc0828b60843301ec219932280bb01746fa8dd104ae37b210bca5b020a2e1a10acbfd0c763182108cc370c55082e38292b084031a94381939128f60bbc1a688b5187507a62bc955283ab015c84b41418c8a16aa07ec64104a24e7c8f940eb8c86092c31740bf8d921a8458540bb8832065440f40ad855e4c9a053c0f729fd02960ad909080bb01747ac825b1e1d017612e82591e0d016636b817e804f036c8ff402597a63e0c5f1400f80963f72005c66b0ce610d4317400581c209ac9904003800a01646ce9695001603a46d680591b3a009c0078d95004a366409a8003014e028c064829b1ff236cc0308721214244da02ccda3001e36540128d99026a002c06480591b3643f439087470006028c094405980060a5c6d2828b1b420ce414880591b3d009e00180271b3a0a2c14b8291045636846d28d9f1b36368c19c8058804f00946cc8003001602ac02e94391b4a0a34b4988831b41009600580e5000b3684001828d1b4a0a2c002402187ae240a001c003004a3674010800f1b2a002c6d6931101d2366442b8da0804b02940078d95001603240128d9b004236b498880e91b32368409a93eb2b2d00860108da90832329a012c00b016200846d481e32236089a010c00f1b2a002c20b8425084636b49888db3004e36ba001c02500060016a1c8d9c800700146cd81dd0006481c0028d9b03ba00ec001800f1b2a002c06480b300c2019409a8d992622039411483b1079236846d38da91b62082c90185af1da24fa2002c003001e365400580ad004202ec09a8d99262202fc39082291b4e00143c3905f0fae03ac03880731b3e57ec6d540eb8016003c6ca81351b324c4406493cd1b5e127c6d483c1227a0ec2002c0030016003c6ca80bb026a366498880bf0e4208a46d38051042e08a46d3800b015a02ac01081db000a00cc1d8835d1b5102fe012800f1b2a000c00580c920f2217c40f818b20b220b205dc003004a003c6ca885f0176062c6cb80bf0e4241e482c8e72817f002c0078d95030a366498881931b5e032403483c10bdd02ee05d8da1001e50fc6ca40bb8006009442f800f1b2a002c0728d99030a0324a1e4003804a003c6ca800b019208b4117822b1b4236c46cd80e901ca36b46cc8135030a217c40f87210176000c83540bb8016032405980ad01560084654947500c6369c1e085a100a236a48cc8dbb240500960078d951b4a064400580c9015a00840128d9d01fa01c403980091b3e36ac0f481411b4e54d46cd80bb1b5a4c440748d991b4204d40d540bb804201c46cf81e900e636ac00580ad2a6a366c0048001001e365421f80bb1b4203ac05f87210e8e4f0a05fc2310016032405980652ce602fa0d5c12520ca565a0a0c0fd001200040078d950322002c06481411b4203a40728dad1b320f1409a914900c5050607e806f1b2e01cc6d580711b3e00240078d950322002c0a093111b3204d42a9812482830ac400580c9016632a421f83c501d605043e681d50e521cac3d287f3035636c411b966705860afc29b832d04aa074c7858afd0c4e078663f8698835707a400580b1269202d40d541d5801602c41149259046236c49a48d9b27b606aa0a0c00b016632a439092591b624d242de869909be31fa07ec00f1b2a064400580c90162207c8518721213a050405d80fd1b42369c1149259046236c46cd93db267606ae6d485af20ed050600580c91b5a4c440748d9924aa368207ec00f1b2a064400580c9103e1c8405980ad01560084654843f0176368407590971b3600ec1189673222602fe6d483c926c102ee00580e504010096007821305e5004e25c82f6801f002c064800f01d203946d68d9900261f3405d80251ffe368c6ce82e5094636946d48187052e0f0474a4025ac8e00946ce40bb801612ac007405984d20b32015c5390a31009688680130f9a002c00780e51b3203a46d680c90782105c7c394e3074e36cc6d585af1cfe) (ReplayFast.packedGroup 6 0x40ee8b1846d0a02466424b839706be14b47324bd59f961a6233cc6c717aa458c23685012332125c1b786cd0d9619e4425884d104643cc28c4bcd802611b4280849726d21aa48bb83912a3a00cc34c814f2a7d2e368b686cd0d8e1a2c5c68997179a40ec5c05199896646627e5c0131f954666081916308da1aa42968e652332466c8cec5730d31466e36686c70d962e0462d8be0a33314b49bc8e7f29ed465e32e949ca30f14849785185864e1994379516d8d92456c5e451638d922f228adc52d26c5455629693e6a07740ec16e51538c861b7a8a4c0131e1a4aac12390e4835703540d5511181ca44428a3c35707051c7633f86890e39015e31d913880ab18dc9ba40138026015c02a9145861e0bca8a1d00f1f812416321862a912b0ef477640238a024afa009c8950046004c4825141882e0e8289fc4c507e944f63229222a2731b24a2451338c8a2f02898c09900c52a4e31d8a92a25706240dd511b892a2f425bac1c716e9445e872910d84a20c02584c04f16111e1e18a95430f0d382670494891f8544269a482ec9b5b36b416e868b0d224bd2881c0ff2ae1440636790cca1fb15bc825838b0b5543d62b881e30b4d2b7e2008846956b2ad456f50f3a6fe326a82ac07722812a4620d90548bd317a45488bd70bd62b022f4cbe30bd22b423e3c40b00860ee41ab90770f8e0e126e1c06d00e6370a26cc4d9086631fa849c53921252ce659c82b91771196e20d828f0cb543c615c8b36a19f1054200844d219e0212877c07100da01cc6f350ed86ae427a875d5532475427e212909ea1d31a64872c47b08f200ca864ca550c6e28a2861c41b08a53e1e2b68f87102d42f60758435252942e6024820ca16713d4a5750ad9ce64a0403050ab879e4b32853c54708b142863718948a137092c8c250998d4613ec08594409eaf3d5c51484f7180d3bde03c8ef6a12f01bc8ad5093882a036c10f9196964f0c5417d4a81964e2a040fb81f915d142467d3952f1e79423ea2e84fb09f228aa4aac23312aa042c4c0461b8d2e186c2735085883647e2841c4ff0a3e139283dc5732cad018601c80d3026e0182831c3bd20c5419e1668f74a0cb01c414490a290bf217c6505063a3ba00f4b014de580e201b46f24e259c4a4514a71505f8dfe500a821d0b109ee4ab2820c63d0c762bfa2edc5db0aca56fa81ec6af0a1e401a81dc7a71fb9407e1ae8f070769227634e889ca0370bdc71548ed866e437c3de868511d9402632e92569fff1ab42f086b29ff717cc7be4ff9988e18dc5f84fdd90321ef40db8fdd206d3fb63008e8c9fcb15ac0a04fdda27e14fa7dec74703fd3eb621a83f4940b0ccc50290c09f2f089c9a4829f04f926d631b8b52930b26144da8a3b020a2d927c3c66124ad3e0e928901e87ab0f54b1f4f7f80a216848cc4f59a0f60bba4d9c0cb26c90576278815d0eca1d84814902b20e1260e98e810912a921ae27d810b29b221aa4abc4fb2b01041e4ab95f7020e04145b149579366255c0858982842f085c4e84f5789ea13f45244f5389ee5522121c10509f6090c34887a89cef38d40998e769ea328b4a418bf48a871b3c40e83c90a853d265d7863517692e9e4e28635139926f6259860285270a5c1498f26931326245d38a47036226f27a1c9bf131606d44aa4f419906429c52d4f23a7761382787ca5116ee30f4a308c8e9e1704ec95a4f078a624c4a633c18318cd230631d88c090ef039c43b4b0b832a2c2a378c1830de13bfe0c290ac9df701c4aeb4ef981aa56ca59ec41b16790fa601683e887cf15fc1f34edb89f64a6a769c22d265d389620e8e249b370f4c6cd4ed187fe5a3256ec3c915b93b2e20b91529d7314dc1204e9784de40ea74ac199215509362bb824c841f079c1074e8f8196560a742c0372b893a0e21492ce9cf710d4a5a4e7382aa536a293c6fd0a4d399628092a0894b05942524e5b8c8247ca6fac0e324d919f6364867c91030ee44404dbb8866430a6d9c6a32abd36c620d93769b5f18ec72d4dad8d42510a6d5c29921350fa600d83e89b5318ec8044da78c7a3b6a6d2c63d2575368e31a93f29b4315bc9ef47fb89da1fea6cfc4ed26a1367628194629b3710ac8b74d99a8a602326cbc0df24d9365634e86a316d532ae1e691c89953037ca234ca7809a40f2633c0cd2c552f4e12c95aa9787064485e41e980aa01e40f280f5009a00cc15381e925152ec6025835f072d2e16067943096170a6c8774add807608d4b3440bd834603dc0b680bc86830d0436f4ac585521894945473f832a1b8c39f4abda8263e524c4c989036606dc5084989a7f62622549c4f506fe4b0a547d19f20852a362868ece949b15fc2fd49c1844e4d142b885a6931b1ad4359868727651efe75c87bf21a5258e2b593f52262173248ac22303dd232641185630b11230e8f08284918313e4a4742438d42090a45ac1070e39220e35393f890ef10bc056486b821613ec0ae485f992a192c64d4857970a0fc406388458a5e319a41ec07f09fa3f94133482d8d4a545434c48178c5e18a43f0c2a90ce51c5624a87148fb703940eb47d184a207ba3dcc04f092a408c08e47b789ee539a155c2ef05e20aacad647b39d9a04d473e47b18aca0c0a3c6c6a1254d1e2e8228c368f0f0c5418fc31f26c516e632085b88f0707e43bd4781882e113a3bdc6a310c2))) (q (ReplayFast.packedGroup 6 0xf841ea91db0d4e4bb425182aaa62b00bc00f904b0c8a4b0a97ec3d526924bf2989c227053e09fa988d58129924c2e3568c96a4bb175c8ed8e8d07aa4d24353930b18d600b42b892510d3250a4239925ca6170f54980d34905f54bfe8929163025a0bba97ec6b125b60bda93ad2ff155931e693a85e1188613cc63c52f5a5ea0f541ec85dea45b0a7c91652f587aa476c2eb92fd03c64bd28c2c5e113922df4621918518f14bfe53e946113c54bf62d4857125eb089c90ac0b12429177e2ef8a950bc22f6a2efc5eb0bbe2b221ead1db07aa4bd44b1d1250bae0ebc9fa822307c2458c9678963241d4bde24f8962a4031a9c89285d70b4a1b7490052f5a3b615ac979cf8b25e31ac426152ed89520bba93ad275155943665f48db2a16b15ac1c8924a87ab476c2b591250bae4bc486c864508b23e0c1ea845f1c064b3c85a50d98bae476c978845925da190422f90b52add40b622f80e7266e436481652f1885610bc701502da66e40b422f52ed88b215ac2eb8f7d0b4a0f541c7954727e94b3e353856d246108469a48210a58744942eb9163237a169295fc6a7224a175c2b68e5b24623e0c34c838f18aa4384a8a84350c554aee31b8b80a56b06d460b448b89161a62958d45f05014ab61c891bca54f0bc417790f518d514a619585290de94a8e08191f4a54318dc1f29466a537042c3c651f5a3ea398a94bc4ff0dbd4a5627e8bea895b11ac2564c3389f230ca422c47310890d3e0e0834ea5031a5c270527589e613e454d5273815e02cc29a4277861e08f413b5271a13a59fa933c30f04ef303496d932904ed498e0498052a4bb08f4a1552558d5211b434c525396ae13d45b9524b8d5211c434c524389c21b6c34c4f519ea22d5a91ed3c507c148ee0238284a45f0c8419180c68f1f1e3c596522b84fe42e41405221ac4e44e451745c98d2e1724256521f8d2e12a42e85201994e125a8ffc4fb1c75476e35891db096a17a28edc6b123b6179c2f48ab909622ab496c918512d147e61828e63179121ce43986e6a3eb4a5c47f51f3a6c610ec74f51db8d6217a425a91da907b18fc41e51ef861e0d3a8edd1db18ed47ae11185d09e0b143c7828c60a3b71ac45bb91db0bd1478e21d9118a3b727148c284b1187919a63348667018d46162798e3aa2cf13d42798beaa08f1b1482350618d8a1b1c646500d820a2712787c6b11e1d3ed623a89a895df0c143bb49e793ce13f45774f8d97be159c77bd161152937de09890608cc31c140e583508cbf197c33080c6977b197c9eb843124ad2eee99482f2964f1a7c9ae4a9386ce403250cc31526c651f474f448da762133a221ca930966110c2468a1d09fa2efa246c48d08862f8c50e8b472c7a266250bd58f0de52086410882f28ed265e4cb84fd09ee2eea4cbca1909ea285a323c65d0df112364cb8fb51779110e22183152a862a4c28486a90dfe1b7c6fb8647164e3bdc0bf8113022a12345ea4ef7862a550c37f81c703824d8c8c28ebd8a62031a593cebd164e417a75ec1c70f424d0c3c24df788862a4c28486a90dfe1b7c6fb905f04da53da6fbc443062a071c0e0936323ce367677b94f6968b07d40fb8b448e3f1c7c6ce840107fe37da6cecf8d081637ea38fcdfd1f3a10147c74443952612cc549844317ae2e3c4cc8af11d7a12bc5e7871f09ea2efa38fc69f1b3911262b98f8a88872e3c12a8a9317ae2f8c4cc8b47095e2f3c0db869f120e19e47da8bbf2bc613d4a7a91830e8a4e1c14684490886065438f5117a2ce09fa532c25d14c92c9e0028b268027004c88b4ef780263bda82ac01320a943a600990e8a1cb004c872478780261e1a875c01321d5329e0098ca69f07004c7c151d580264fda42bc01310ad21de0098876863f004c18f40fd802603f21d6c01307590866009821892f3004c4bc49a9802626a2846c0132119003e009800ea3a7004c97951c9802654d2095c013025544160099104815b004c05651c78026589288cc013223146f600992a29de7004c77951b9802655d28d5c0132bd9467e00995c0a337004cae55199802651a218ec013063945de0099406a2db004c8de4c638026318a58fc013163d458e009939ea2b3004c9d1515780264c9287cc01326013dee0098f7aa1e7004c93841c38026070a821c01322ad400e0099002a077004c8ac40c78026031a22bc01308ad00ce009803288e3004c2384be18276410a549cbc50cf22a4c5eb8fb517c12a4e25b8a929f770c94a7b86191239263e1bf898e95274ef45eb8a9317c53ed631d8bbe9d9f18d45ef4ebd8c7a2bc26cec6792b352f865e789990e762d1a549cbbf179e17a44144683a69a1a0ca64482989f20dfc54986810d0620a42344bd9918243e25e6c6352a912f1e4609318971b3eec7da84c71d79265e31d8bd68d9b0e449df8496812b02549cd80490b7119e63628be50cf21b1c5ef4679a2c614b45c691630df6265c33c8bc5168e1b343458689143a042c9b744cd978e13345ec4b8d971a19e42614b9d80264394a9c8032971b458c50dc6fd0a4250d24cbcf131b3a187c7864679a2c611b42809199092e265c1c886790a5a39947c5862126f1265e81d867922c646645e646798d8e265c8b191990a0245b45c084af0cf21bec5c681051436052c5ce8ece8cf31b1c33f8be10cf240ba81dd16308da1aa481d856d0d31) (q (ReplayFast.packedGroup 6 0x77e9628ae124f60a540ef53258d6218024ffc9fb09de27fa858c60124a13c2e9db8f0b21614c8e25086f4a6430f94208531da2c6050298dc6b910aa1f0c86981f5026e537a242c5670c6a07e42425319926649fc45753178362284a98ac3df0c050fa61f4814b2b0d476e1198e2a95af045408991bc94c71b1caa4495594c629dc0fb8ad68467255411989b095db18e45764ebd8a663af2783c637134d292609d90b09443476c5104a13942606dc52445c59e0e17128a4c6a32c4d430e9c4914881bb03748614bd381962f4a161c67f058500ae20c802aa5870edc96153138be655ba247c5f3272903e624780f8a57b140c95e461b8dba186a1f4c02f07d114a637e85289b8701bc6e1531185f251f297fc6c726a9080617a82008a331a7c28c52fd8d8a460a23bc4eb08ed42161479084a38f01d48e3485788e6215a4e0c29f138117961e085e481fb01e407e42c38d960b0a388c4010e214bde06c9680804f0624013402b831200aa10dc22b04354b0e1e495f8a57f190cb0e4f2f81be3cba958c4ef26a53c7614c8f1c98ab190462a529b8c7a56926d7c4f91b5d2d362788b4c8e3b0f54aa4871d18552fe65fc94c2a52b013c1cd499f86fa0dec4cf52758d320d8c937c48f28412e160368b84939f15d4aa948b58d121b1c4808a59116a273a194c3292bb5498e9318a3f09de289a931c4f109fa2fea897d4e9225e13f46024531a3ce14c418e525d862a285a881c6dd0d322eb488142d592824b1449c4149829246d213ac27505a93b5e1ec8ed6a113422462350dfa05e437c42582b10ec651ac1425247848e07ba900cbfd0c6e31a25f3c4f117cd476e2758a2293fb476c4fe84f913f5476e27d84fd169542ce8598a3509f2289a859c4fb09fa2fba64bcc97216542eeab79395055a42ea8c2c4fd14a1459e8a79588a1672fc427e8a36986756dc0114c29828e00ca601d49f17d613bc6144a33a2b228ca592d1671866300a519d29514652c0e0a78cde95372c0c27a8b2494772a6c51d84f914592a6e27d84fd17e9283e50784fb09f228324edd0b3153613dc4ed515989f613e4512473f884e1cfa646c639191944bea748a4693bb277427d927482fb051c8b6817d060205e4044855d06864f648ac452189fe148286cd2b104fd40b627d810b26d92a365468ab29efb3df4ad48a289efb13f42788bfc9e470f241e18f9498f3012c937468398f21a0a701c4fb2535325e27d84f9145131e6344848096fb072c11e448b8d4e166c24545218d2e1484791918692af4d249894667936a2e022efc049009a05fa1ead1db07aa255c2ef866692af11ac35391250ad6533c918895692c700cc8de955287ab177c1ea8667aa9629f21eac9630bbe0f548ed86a70d6244942eb856b075e12d49188e0327ea5794333822322c6559c9c683e10daa1b7432295c9205a117c98a90b7015e039c1fb91e10ce20bdc0a88e21140d258eaa685df8bbe12c42ef84b512c631e48c28aad1c7625a24b1c5df07aa476c35391250bae15ac1d784b524624fd4af2822322c6559c9c683e103e24c5431986dd28a219c486c45eb992618dc60a45df8bbe476c35391250ad648c42f5846b299e255e85a856b0bae559c2d295e1240117ae1ea85eb12ae0424a4b93bd2aad17ae55685eb1789255e4b485eb133119c629692468bc3191493c4455939a18e44bb43d587aa12bc1ea91db12ae178422a8c4316fa325c33886330c8a305459784f903ea36ca338c6ab0bc22df48ed85d71392042435b948324ba505c6328a530d2e15b40f884ff029652a222ac9570bd60f548ed86710c8219144b18455168d258e2f583d523b63df422ac5d7075e258c70193f508aa44ba7becbc513322f945788109297919c64ab91db0bd60f547be8671168d3df68ed85d70ad6255c2f583d524c619c62eb8f7d075e258c70193f508aa0ab495f8670a4c72f144cc8be502121aac92ed4b70b4d255e4ab85df096a0f524abc3d5096a498c1ea86b124ba0bdc96186330dba255c0e5950723c14b0e93191db0ad61a9c2eb85a500a24ae49778394a4bb55348ed856b0bae4b0c92e85a4a587498c8ed856b0d4e4b0a97ac36125dd4b0e89280510bae1a6496192ed844643aa961d21f05e1498e8ed9263057e4b0a953d56707b24a9a961c56b0d4e44942eb83af21d6088c9fa40f981f22f42953cf7d0dba1b5474692f70ac14976319925c92af2b4c556895713c5277654c84fd13b949d627c89daa4c7476c2eb8f7d0c66553492ecaa115a62ab427c94789f0700c498a4d038c8a3e0a1eac3d50bbe12c468183d50bbe476c92e8641257d49761ea91851a0649741ea926307aa177c8ed91250bae49d49288205262a54c4179527587aa49d2931c305254d340e2eb91db1d1a49741ea86b11a060bdc931830506722a1c95352639a061ac417b91db0bae0f542ef8e8d24ba4b6c931838f258608f493a85e114a62df4a418c42a587175c3229251060e4b0a93acc7924e9498e2eb8e8d224a16a42d6856f0ae21914179823d04a654c408d80b124c54a9e569913b1861340e1ea85d723b63a342ef925d18f2302c681838f254e49d611e9274a54f191492892c3025a4a9a681d1db0bae0f5474685ad05da18cc322823d061e252c0e98d032621497697e83d524ba078c63591db0bbe4bfc1ea925d03c631ac97a85df0bae) (ReplayFast.packedGroup 6 0x39941d68645050a0504045945920450eb69fb83ad1ccb0d4c2b586a71cca191413f828502824df4025902323df091c9255023a5ea0e5278fc6a70b2d399635393f706a615ac2cb4561893215822cbd49524cd0d4e1a9859728b2165c9fb83ad875a08f22cbc6b11cca19142cb82849ccb4fdca3693f706a62eee187912525b630349fa8bbb029e3e2c8de82f31e3e12847324c798c024f8c02592d486a70d4c9784597a5b6091c3228307224a0c3c353895718964fa402593e286a70d4c1d6c30f0cc10d4e35883530b2e046c3228705061e44941a886570c02014c18383ac8b2f0d4c99285ac86a71a9c811835317a231e490c43538e0a1a9c2cb864528c20d4a2cbd56927ee1a9c8f78597292a4f5434c51efa0461a9c8f786a728c34a5c9fa9460a7ef15b47c585b91d1a0f749fb92f09fdb1ac47f653f7a7ee51962b68f8a86a70a146cb8352a3df1c1493c8c0d23de0714ae7546386360c7a9fbc6410d4e1c1436f92970b722c4c74686b1061e303499494631ff64fdaa31c56d0b723a34320860120464d6417995cf0b82030ca8a8628a8c30c3c5dd8c0ca8bf524453c54598c8a14243539458a8bb1bfc9114389871e0e248b65459a44658e440d838b072205f4123827f06820beaa29d51918f905f62848033092a05f2a27d4492a5a1ad2a24cab909ea2a82a23c63f1b6d510e9d48b6922722d4a40dc50902822b5c40d52019ff221f4900543f8c6e3272a1ec6450d4e2c4a9d4cae50c7e2d4a8c3c10b20e74ea483986b2a0131a24aa445278a4e1974804918727a550ee7ab9548936b26d4aa454398be6559aa18d4130b7150ae2578ab8a84f191414250138dfe0c541a890132bd643ca5fbd04917ee20eaa12c69d107636dca0fc6c7183d25be4b7810515b1505e2578706a8274afca03c04b0749265e33c89972a9150160d180c6a6c31ae442587f70d074edc4ee868326c1500e24093bf1b6e313a9fdc5b927f33a3435893f787ba1802110d3490442445a625cbbb05f9122635c884b0fee20c424492a91ff2183c4208c4aa7eb4d24abc45a98c0216a29f9d4ad13954a5e3829296a08354cc21e4a6da08229b29c2c6ab0d8a430435a884b14da4e1431d8a6694db29b431f8a9c9b33064c6cc537381124dca9f8c73307c2110a9f5d4f7064a01649ef84a72a5543c68788ad083d707ac8de80b7044d4fa68de90e8894f0bb425382f283df07bc34c4ef19de23a9a0f7c1ef08e14f9690a9204a6474c8c17953df80b205dc17c86f2a7bb4b349ee862ca7b709b43304a7393ca2a8c03f8a72a1e343c45db4821904241b29eaccdf1dbe3f6205ec2fd017a1bd2914d00524514f362a99570a78b199433180c684eb012413a53bf97e218fc5864ee5a77e2b024a5c94b1dc94f0e31d8bf0a7831a5c31453bf8c762a829dbca710c7e2a829cfc3f51a4946ee5f38b36a32b516464d4f999f320ef47c84beb8562513a266cbeb09993a6e34f91949cdf4e7c6104c4590c621843fe88270b1e1a342b28487188938661f2867c98f746ec1b1857c983318ac316857907e9129e25382e50de92f9e31f8c2097bb4afc02383a49767386471481331cdd26fe4df8998935742cc4d5884b109a2f9a1d8c03b0761272e34e8db70d6a1ab460c89cb17662f744d08c7a98273a6c6094b0587aa552251bc9ab146d27ae4f584fb09e22c124f5c9eb09da27b29dac63b0da14e56a2c95269827304c31f8b2c98e71b143648c729c8f337c76f84aa912b391c1e288949dbf0304129942893234e5459b498f9322263c4ca46178af63f2c30b80791ee13b7676f8edca763052c281847907e6139a954cc4f2552311a9d1cc3f191d188e05880b30ce5185e3358fcb0c46185c05b93a2960f2c1c31d863d15e930fe31d8c209823586c13f4beba762304461f4b07960e18fc5f553b3abea3132608c37906fa30429d8c37b06fa2fca9d6c9a70c76271276fc3bd1dbd2fde27884f717ed2d7e34f941e929f198c5af4631886218c24a6c94d09f613b44a753a38af23dc48058672a73f0dfc626539ba0822ca431f8c0ea72b18f46474dab9fa23d347e68dab1f854e4625482f0a6b701ec03a871f11f53f269ad8fc8a71325e42ea4e77893e46047324c5d80fe31722ddc5bb2cad387e73b8137026a387a7dad2311f6a00ca1ccc02f07314dfe55c8445154126fe9bf89bea70301441cb5355a6aa2f7a9bfc445134d4dee2829278a6ef5a6488980cb1bf93e6e9bb85b30b6a3e6a9bbcf350b623cfa9bacf3507823ce2005c00b0c554dbe22c8732a6db3dc42af800b0af2402a7b8c62b0c5a01ec7e54dc78196034c6e34f6f9ee20ef47b75365816203040e853619b6e2ac2704c26929151cce3998e08a46b03a491a535b87823f42910d22107920f147c84f239e464d6a55ecabd28264fc29adcfa307823e629aad2b317c94d4e2228c20a6a3039c22f5347854619ba7d3cf9b1e7e16d47d3534598d60bc299ecf1504563ce2910cfa3078e3e3a51bcc2d09e228da841c50311053f5e8de8f8a947b13d427784fd14792f9e9108be7143d2d364f584fd15e92bce0a5850715e6420c87281c3838616324ffc9ff09fa2d32511c4f109de288a5a4c4431691118e60b84631fad4cd603c807526b54cc63468486a65f0de433c532d8a06052ca9f532780f201d414152218c6e4882570cff91075)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x430442586c50d3a10349cd84af103510362068a9c96031bac5fc4a25a73636dc3758c02881b430442587a70d561b1451986b5160e18fc5a88a2503ea4be21e5c4f50e6e11141bd8b010a1e103499c83ca955329b436290c110962a745308af714f929865338a6114d213e4a514a9d953a2aa427c938497ef4e2c5b0837f16a52b1e1bf8b6094f7578c6db8adb09f22b62510d62313f9283ea2f8a7a93d7276c9c2498389ea4e124a6cdb72bc6280240dca4510751a0e15783508ce301dc03d84e489032e040fc8ac68447014ca828222875b15ac0a0918d23de416a111c0530ad6088c0a086451ff657741a983d50d4e4d6490c927500960e941418285048a444416980af075a53e4a4a832526b23f6402c93df0b82129a1d6c4652432012c1b78481257a4e84927813b0759120635c884b0fee325c2408ff912025522293cabd26b5088e02995050d620d4c17b80530a4e17cc74687350445149e02982230d620d4c17b87350c8216e429384c289134dfc54a422380a612247fd82bf0be650e41a986b107aa0b3417b8f171eee1b741b785f30ad61ae442583cf0fee174411882230d064e0c76b448987aa014c244881b0d4e15aca4a93b889130d4c02986411ff616e41b786b107aa122433886a7285a253427492190dbe012c383855d00b125361a980530b720dbc2b583d50d4e4d842448671292a283c4fe894d263627aa40dd4eb220619c635c884b0fee4024a01448986de1b3c9df86b910961fdcab2848080a719c41a9898317ee305c029838d2a82206a029c3530d62014c080c2f71cc9014e60b91250ce22ccc358835313060f54353870721062fa46368101028240b409691bd01163c7c02941019306305c33883530d621c1c8418be9224a2ccc5fb83d506de2884016814707120c04182823b07ba57742b1848902060402686c1f51e11305e4c18c170b72343260bc9830ce24fe411e4bf7930619c41a986b11eae305caa0881b07221a9c30095dd17ee46f260bcf570c8a1ac49f186711eae19147f68c1713060d4c353832529ee0d8c90c951f2842022c50b8285222201627abcfed1306343611e8670990304b41554c178d6219c44c18c811fda142460b823c99031ac44c1835307aa19c47f68707047a420c5f486b910961fdc63686452a9248041b793e293074ef44c14c178c8a1a9c89286df10360e441c590b102f9260e2578982844308844ab4a218c8a0e3c8b191bd0442491a4c1c4b51305265e06890ce9307260c32286b127c60d4c32286710a0e1a9c1b192192842022c141828502fe091486849838ce226ec9fd83d518da53ac9dc954892b318fc5fe46719306256433889cb095e0f5460b8a21130612c41ea898306a6305c4e584af132d19c6280852d0ce23e2c9dd9378932f265c0e98459225e2624aa494531a192886824869d0d725524510884a982f260c25883d50d72214c40e86cf0c66260c4e584af06a653ac33385eb182e1ab48648c07172e269c0da810521bd272eb0f85b9259e41ca4cbc6c7287525664c184b1220a0d4c81383d51306256435887070d72212c4cb8f572849265e35c88491fb618cc2f595d31846306c3258c07282a2ff24acd10506a6409c1ea86b910a6207460b89971396256464093f293971b147ab89ca982f18dc5ef8c7d1312305a882c4af130532063638c1719012fde096902c94432fdc510502d85ee4412813c56d1f16260a58dc6c916353996192910929ed260e1ea90271cca260a813d431204d39963678e64a04f4fec1ea94eb1307260c51895490cfe1a2c3638b81135e40fa4c1cc970e3a12d450d898293571a7435c89ab0e3b1c74aa486c90d8e2d9c90d8c2a930736dcaa4867f0d161b1c8138901130640b452c5103aa9219fc4c1c6b310961ad4a12932f1201165e63695488a4b18a426c86f886a74fdc1a98597130615ac2f995dd0a4a08f276bc6a72206458a292d4390be6072c76b8525254d2b5e34b8ad72b99260e1878982a3731bfc50b4983a372499c322859706a61a9c89292db181a091c4c19235000a0e24a25816d00a5499e1a985972372191413f937d050a022c91ac24722da0e242b78140a373165c1a993f7096a08f2882c697055522d642585a98d664304985459786a612c41a993f70d4e16a42b585f32bba165a2d4d3f70b523a7c8f9866f05524b6a2d4d10527ee0f5445a85a89307442496d48b594623fe43339483130516a645a867f0b51441625a8352a16b042c86448b5992e16a46db88b4a0e70e447eb5023a3e630340a191b89777275411e435397760d4ca2c8bbb20464fdc11e505b922a42d2811c4af06a53c7e08195491ff241cc33343538d622eec1a9943d09850eb65bd86b910961fdc4018481188e2fc47f18c2c86a72eec9fb823d06a62eec91a83ad0ad61a9c0e585070e0a158434c4c79aa664b6a5ddc353177615ac63c864505920504936828300f2408c78f8e9f26c6540c88250238c8a0a0c03c856b231a47ba78fcc790c8a4fdc1ea86a70d62130c64b929718da5524732cff90cce461c4c14c79977615ac9fb8f1e97770d4c3588c791776191416493e30c0249b41c895dd050601e418391bc97774fdca3693f7177631e61a986a70d620eb43228c7920b60c3c6259297098516a664b9548875b0d4c9fb86b125b654ccab485710b510d4e35383530ad6) (ReplayFast.packedGroup 6 0x29e2184c99f13f506861d292bf256e4a3c45b82c9003606840a895cf217a147c1f89280848307f41ea82bb04461aac6db90c10c7a21543e18241061212ec536881b15b112ee9479031116d100e08582e10b0e50ba184cb911676042c92f8a8284830aec50689e9251e22dc18282b10e3507f618481fd064a18ec25d84f509fa165c1208a012bc6277a120c4ef09ea18ec1ea86fd0a423ae4379926304821acc324856708064a0a2cbc3d514f6165c50095e913dd165e2908f7c817b1b5c05e44bb83fa088c31d83d5131a0dec22184b1061307f418484fd09de13e45188a1b145d0c2618483d50c7657a4af181fd064a26341bf8a69251e2aac3638b04861327f431d83d5158e26320fec63b07aa165c27a84fd09de179c33f95e903fa0c2425d8241141e2322120d26304822442464c3d514b2430442588c924a912ee53d89ed13e20dd62b9925483fb0f5431d88f903fa57a427e84f506de0dec1ba840313ba29ec25d94ad147a44bc35590c10046212c0818831207e0b640ef44bb897628724eec9ef0976279a33fc4fd0c760f545058a0113fe430442588230cfe16242b192548cff0dec25d89f88bcf28844ee459787aa0aec11185e70cfe0f5431d889d131a040c1b78023155229ec2cb4aa9931a0dbc44e8103004657a46db8b1b2a9119fe31d8db714162d0c4c6836f06f62d24aa486c90cfe2db4359850108da008c42588530976040c3b1881d1e162dca2f3c3d50bce0f5431d8db72bc626341bf8ab0941f244435584af29591486354846d0a421a622f3c63b13fa36dc507898c8bb7179c56c8aa90bb5263634e898d0d0219fc9ae49a3a5762d424cfd5e913d126564d189ad06f226524c7c99f131d2aa631e863b15b12a765a684f909f627a244ec89d0cfe1a2c81f4a6b8afe4e52511c6a52aa51f462bd87d0863f190418f49158aee245250cc4eb1445261e27689868e7f1b1c95044f18be642ea246c4f109190eee14d873e87670eec1d9498381b63fd2338ca19181910363388b9c863f03147c342c981c2471a15dc2bb13060f54206831f14d60b248114a6b9d3e19745dd431f85763a7c4c182a323e60f542069347063e190c53591ab038243cc03c828294d70b2474f82a326c6484475e431f8576260c18d934f063e1bfc18d93f52645260e15d86ff06360f5420693631d3e0d44a8681c11b39253e37f894e881b0aec206898314c347cc9b18e9f06361bfcb03912525b63034a81824519824664809958f050a1b64387915b1895254631d8b52881b088c206898327362544af189a5abd229c24a8ca0114fa4e6c4a8498393aa0aea4a8cae50bb707dc9a5440d8576088c9b18e9f06364b6c60693110d52046c4a88ce10942421c179436d8cba453215dc3d506da0aec2ed83e92bc62b4a1f4c63b18450db615d822319210aee4d2840d2182212c41185db0576088c5308e5706da0fa455486ab0d8a260c2b39161289d260e8608853103a21443ec884b0fc6208c63e83cb09622f7a1f4cc0f2182214c40e8c7714d61cdc2588bd686db088c15d840d14c2395c4d290c11096208c2ed83e906da430442586ab0d8a25344c18567161d0fa65308223181e4304429881d187a32245928c7714d6490429f8c61035a140c1f44a6b8a1a3c1463b4a618c860e948e1807501164a3c58f89eba17a3f2c0a392b6934b103415d8a61081a430442588230bb60aec11189eb1cae29ac54e836d954207e4836836d134a04245f74a9d8bb6103415d8507039627ac1f48a6b0446395c860884d10961b1454e4aa9954207e48368c1a953b253434e95e322722a92535c223057610344f58e570396141c35586c507d2300c35a49eb96321a4c4f5494d89f22a72206c40d0576088c4a68a6a94f7092c95f941317ba006c0119423256d29ae20686ab0d8a088c52286b50576088c535494d94d6253253ac0eb217a0fd24a6cdb7129a276a535d6071cad10362ed82bb044629d4354840d1cae29ac53d95e3154129eeaf18db709fa278a535cc0f0d5210348c28a6a94eb176c1118a7b14ea08cc92f4a9d8c76528a53dc22314661aac36286b5275a38ec61e4a759dca299a535c6ab0d8a395c35a4a67abc627746db4a618e0a488c512c30f27b64b6a507c37f16c927ae32191c3116e0e9485e91c7251d176e2ed8b88930731f460d8829188d176e11186b125b22d4c4c185db13d64304429881d10a21f6442587e310462dc41e58a609307176c5a984af0d56260a4f5cb7110522d824c1cbd916c1176e1118b76881b190c9bd42bb8446103415d85db18260f54af495e314e9176e5c482bb881a0f5411186ab144a0aec57b939b0bb6299c8b085631f15176e11184af07aa2bdc2ed898314d5176e11185db27360f54860884b104607e41b6859102060dbc3c245db895e0f5457b89eb0bb627a44b7925e8bb70f5431d894c857728942068ae50bb62d4c31e83d52182212c362869d141e0f54860884b10460aec530c4b1168d176e2068a2516a629f457283d52182212c41182bb09762d1a1e5c63b0bb60f2a512c3d52182212c362840d0446289457b8a7b14da298253dc3d515ee4e6c53d4a25944a0f5455490c11096208c5fb4a2587aa1aac56c8bd915b5206e31d8b0724be042c4f4440d844632441ea82230d8a1aac206939b0d6a2c0411184af07aa2892206cb2907aa)) (q (ReplayFast.packedGroup 6 0x2f7c6d78bbe8e7f08041d68bd7168e2a540fc899909662f1408482e10f561e645c78af125ca4a6a1d6c999168e0eb45f284b7179e08045c781b70e7e0c1481b87bb1fb62dcc2b5856d17b64d54995473f896e2f3c1008b8f036e1cfc1d68be509662f140848a311792398c08d81d31c551da644187688e7f1cfc2b5899905ea2e3c5a384b7179e06dc5b9473f968e0bd45af87bd179e2e3c1d68be5152a2bc415c81f517b61abc3518679177e20f450e8bc10c822f7c9aa873f23f250423dec2f5171e2a5457881f5133206dc59d87bd0f4e2bdc1704b5f96be12dc5e74b5f85ea2e3c4cc81b70d822d7a5b9c3ad17ca1a947c59495178a2f240848a3096bf1914352890924a22d7c2b689fe96bf191492883ad17ca2f6c17a8b8f152a1a94484866b26aa4fd44ff830d0ade2c9409682f3060a0ccca07932a95ef04245af4ad98b722ccca0943ad875a2d1a524cac7268d1e1e9478a168ed3190411e43ad8ed22e3c9de83ac8ed30bd43c343ad93322f3c37d83250de6110c5b68bc5075a041450e94f7227a32d47c543ad8df6110c54a8b6d178a0eb40db82e10f5a1e9c3b487bd15b22bdca7c8a4914390eb61928443121207c40fa8af113860eb49434b6d89e604247ee8b498f4e1fdc5a44b5f89662f125a8c10917892d3e17a946295ef1bec89e41a1968e2d3c5df8bd708862f9457b8af10c860f5435586b310923f6c5a881a1251d2d4631d8ef6969f110c5f286ab17ae2d1c7678f8c88071fdc3d395bd09f6100a5a6c1f105752d2616e869129312bde1ea8af696874b9c7f34a7994f22eba59fcb1705722aca59dcad915292c96102820300652c7e069806896370ab438795ac95d701cc20e90a2949b102c1dcc3b9149929de06c825d22d206c415e4a4d8e621f2c84e835720ee0e142d78a4c92ab255453b8b3f03ea2baa509ca1303664c5c5d44b198be25772587c3d50d561ad239fc4ef0e7d2c1e35181f528811c6635194408a8b1f1c38c893484f7572413d8544960309a41044af988163fdc83b4af5819e4192577cbad26111f1e20a83ff212907de83b87cf0e5e48dc0fb87c68f030ee43c04aed8e8e1f342118ec510e92b6e8e293cc92db2b6c576896c8ce74f6431191a90ce52bb615c897695b70ae44c54ad9a1a62bc2563c0c5224d03063ed80c121a10e6600d839895634f2c1fa4aaba7b24482554cedf02a2337a54ece33026639d254cce51077a393a42ec42f0ce5175642e85d495073cd42118f3a94f32b0415c8b2894db091ca9e4915848e245252cca5922c529a69a48c6b05f5299e35386970ade298e640803294b304b49718f59044d293e322820507224f8a522c6450ae2080c2d54a3d8d2e46342384a338a1e40d47304a31a58e40cc7304a2f992a32846378c210e7e326a510c56d0015283e2b492fe941b11b435494ab2a01282e028803294074ab456b421183c60842500caed176927fe2d285a700a243aa4fdc6a10d462d824fcc5ff181527c6828936c8b2320ac2c849ef95aa177464c49ed94ae042c624475f83f61d7a4b5c2b915c925764ae907f14e125760fb81fb14f918c62b9865f018e18c42ea495b92ba256c0fc896a919325cc61f869f11923114626837f202d0806187820093d34f2c1fd434f82262f5218cc319069d279e4e18263064a285a4efcc2506fe31424eecc8326a62f8a4edd3411821270e192928e91931a7c430882725a623245bf495d83f62572464c69f119125562bf895485a30b447fe95f2935701e403a82809347091c17d437b86fa0dec5c8499f864a0bb24c6c333173d25be06691d8881b140c5ad840c91931c4ca698b5e903711c45ea471d8dfe0c54289826326c6478c379471b994e19fe01891d08bcf07c418287770b15004e0a58503255616340094487890e45b22edc2090575165e6ee85b71c15161e358857f25b114868f28980897707c425d448784a20bea184c315251d090650c8c5709ee29020d0c24b15dd058e0d081630446303a0b1c1a1044614840b183d504820c242578a45113a121c08285870d8e270a2c3c521061212bc11183d503422914aa444878342088c52283d514c6293a184c1630b0d09060b181a10446280c4d18b810d8e0f5481c41638a42176c2cb824114f60c240d08223148a121c2f381631651179e24381a10446506a0b1c07f201a058a120c2410a41176e25785208b2f088c0d08b768b0f088c72b45218342088c5198f0e890f06841118a5086130aec11181a1175d077e1f181de83fb0dfc24341a1834207f429085870b2e578c18489db07aa263444e836f0206008c824954886130f540fe85210b2e57a42c381a114f60c2457c84f712de22722cbc1fd16a5161e1118e570342090611182408a4312bc0d0424194f64e6a0d0c1fd07aa068451882410b0e14843638bcc8a431484513458793f62e045a786c70c6a3d4a290d48317dd09060d08a3103fa0f5411182411ea20c94947852084830684518824083430f540d085870b2e1b3c51d8a1b1355165e2c381a103fa0f5411185970bb64ef451645db9cae578c44e810b1531165e1ea8b571702286c31a871c8b0f06840fe83d50b0e1b3c53389fc8b0f430442587f70f4e36dc31a8b8117de100c51341a187aa161c4fe95e903422a722c3c1fd07aa088c0d08521a7360c2429095e9113a042c57a45218bb6) (q (ReplayFast.packedGroup 6 0x1b7c37f944b24f20c3c179811d18760c3c96d825101f229a41799607040215b465a95b50bf6082426b84b113ba11642518a871b55047618792db04a203e453482f30616525423986270942138207cd60701f2047435385da823b581c07c815d029a0c2c2ed96070ae64b6c1289125181a0c3c3208d2518aa1b7c2e082f32ada4ca41a48fb50bbe0aea07cc2012bbe0534639857306164b6c12891252c0e303408e86d30e0a1a640e58103094a03e410c816b2376535412791e10b72135c96c81e10e31093e08a847084333e2c08d41cb981a15cc08e86d30d32057436a92570e0a0804aef814d18e6581c18781cb2652290c17985c118aa4fbc4c887130ff23e2c5218465020e120c62641cb981a15cc369815d0daa495c18592db04a244940a1865f038e05fc04390ea823b05742b9830b25b6581c10081cb0bae31542f4811d0dbe1864974411d8402581c0ae81cb0bae315496c81e10bd20edc104830f181a13240a685730616449496d832d0db21aa468d92570cbe086407b811b094a04749c9815319fa00d417390af19d108663548ccf020e54340e3800502fd0786a6683ac83970c3c6069607099205740a6857325b60944892820103964ca40a884ab1fb20bcc00d869924961b6408392570b8233820e5c30f181a581c2b9830b25b6093c1288201028e078433081cb000a0b3c074924f095e210c5e885b9096a158426686031af61a620f0d5df0402581c0a6830b25b6078430c86df24461a9c26b41e1abbe08040ae814d0ae6581c6928f8b09ad05760a695df06164b6c12791252c0e303418782010c3e39ec0f082cf02ba1b7c26483510d521a9c06384a5043208245de82bb0bae0e2433084d68cdb5364a6e415d829a15cc3698699181a19b4aef870507c604ec100873f19422e1c10b8a5b13a231bc64181b30a1e057239fc4650ae60f547c5824104661ae442587f71006120c2678c2c8cdb30342b986d30d3203fc96d8251224a4f2c01995df049e581c0f0861f029a0c2c1008143018e42345de8f8b0bae155c73d866d0412438c8f085a126260d2435bcabd002519b638282bb09ae0afc26144d798e646ec5f48ad109aa135c3c18c8e89af2d545b18b6b1b522de226ac3ad2b72533457341e1a5b6187c0a68573061602cc26a86d303c1135696d8c0d061e1b7c35484d5016654340e380050e9a05fa26ac0b3015e054401783f487131a9c10486a9020e0e220a6d5df0ae64b6cb038c0d061e08043759255029e053473d870909be4d6434c820902c6041c08d8389999e335c54083ac829b11cc606814d0ae64954375830b25b6093c8929607061e080427093590d321b64369820924ae576432f811b07120d44002903b02c6041c6678cdb19ba000c1d68401138d0e2608d80e521e6058c0838ccf19a6000c1188a728617303418584d309aa135c1c4857324850e261c4960706161bac28084e9040217ecada82090236058c0838e3f19c623241d643898db6581c18586eb0ce2303426b814f09aa1b5c36e830f0ada4d6469288170c4644d4336835086170c3c60696070dae1b6c36e92db04a2449410086b702de2c4c911816d02d20d4489a830b0ada1b6c36e83892096081c1fa80510e7e29a49f588168e7f4e3426143898b720e24261430b8dae0c3c60686b702d20d4496d824f2c0e0b3c36e86db162644d499b922304020944104939b0576130c18585732bbe1a64639846518fe495c39f85c118760bca39fc20109d24e4c2e583e106de4d34626430b981a05b4104816902de1b6c1008a690bf64fac9398ad10616320a35bc30f181a581c36b84c90db605447ec919d060d132688591cc875b2b0cadc8b2a86a7323459640d9835243e2009c73f00262f9422183ad17c6088c0098be51332287406c8b8f075a2f8c0f8955b179253dc0f2823b29f2051c221869d121206841028af1152a0ae47f48bbe83431a9c4b140d980262f9422183ad17c6266450e835312121bfc35394f929ee098c0a381e523a61c749458e5b2bbe1802009c3ad17c606840098b8f075a2f8c860884d1332287434e86a7177e0364589863322721bac5e440d9977e0eb45f18999143a2f3c27a80d91666511c57840d9979e2efc0098b8f075a2f8c5ef84c901b22f22264c6372182212c41888030a1e0f94a1984c91ed20c14346813b1c820bfa06cc9990dd62872009c3ad17c6430442a87c316be2bdc00982231332287418282fd028e0bec35385071212079406c820512c503661828999143a0bec0f282fd028e1a9c48489630bbe06b459d401395ee266450e8b5f0a6e0eb45f190c110aa1f0c42587a70d56241c484884128662814198828f084e14340d6818901b246dc5a88bdf168e004c5e486b7095e2f125a8c3ad17c624249598a9529ca2bc45a39359044607c4101820505c211c45a84b738c9230c25afc3ad17c6430442a87c3179e2bdc5a38a95075a0cb43708707133228745f18b5f15e219148418bc90a1e488c4c38bc496bf0eb45f18999143a1a740fa82b929ca0c1473182fb177e2f2411d8fe895ef0eb40d08be293332d1c0a983ad17c6058c0f8873f13320414a6f47bd8da2526c35a473f875a0f545f1467989f6461a1d6c201177e12dc5e78999171e06dc27a83ad17ae18ec39f869f0cf2460a39fc305075a2f5c5a38a9503f212cc5e2873f251e) (ReplayFast.packedGroup 6 0x3cdc07080e71e7202c40f6835904de4a2c6e485a118a90d665ff83b11de907b61ad80e71e72106408e940c804f038479580e71e72106408e966701be3b340738f39083204743f687e9213a07b4749802683db038479580b31a6a0a3c1448f3f1e4e18949e583f683d33cec0f681e91e6e0d941ac8dd501c216ea1accf3b06b207b22ddc5bb1e550d660f48f370b7e3cac07283588b7f0d942ddc28f05123cfc4798f2686b307a479b80a301ce3ce420c83590e42203464f4359823a0d620f4c0e71e72106408e85bb0fda1fac39287cb0fba07a479580e101ca37541acca491d1d07a608e80e71e720a3414782891e623cfc79381e91baa0d64799885904510d6649a84c710f108a67698e8483d33c9c158811d01ce3ce469a80df1d9a08a479e89d71df22b7403087b31dea390c13781e884533cfc08e80e71e72175c42c8f33007a0ffc11483591da20e1411888208b7704740738f39019211342008dd501c2599c79541ed81ce3ce479d841903da375407080df1e5616ec76680e71e7204740648a490fda1fa439280270002018a2ddc11d01ce599c79c41ed81ce3ce479d8419023a032403684a31cfa064c0f644c9806e3cac03680e71e72106408e80c90802265c22682590fd23c9c84b80bb1d4a0be479841ed903e02a43f484c5089a10040f6411d81ce3ce408e83c91e7907b62ab8f36823b04740598d3503da3ccc2dd9202856b056c83781fe83db039c1e28f38823b4dd4073c0c901d2038c7958dd5006e07b415a844100c626cc77a83b71da6039c9cc85a10992180a073c11d1e7e03a479580e31baa07b415a89b31da600dc064806301ce3b3450983b708823bd405980b11a6a127c42c85bf12063cec79984a3259a19bc300835506d239f479b86050966101420f8aef07d6390c73487de856b07b408e8f3f01ce3b340718dd501d23cac21f80c9016602c439087230e4a1f1439786ef076e284c15a8e430e2e3cec4e38a771e660f1c79e85bf12064b3433783551e6e1814202841f07d529de24a8a1d86ba50824e3c3b700da3cd49cc8a830786125497b8af51e7a3cc479383ad1dea45a40ab887985f23a9238bc547093e3cd41e1870b1e791c265628f268ddf039c7668a130dde0f4c00942b58e4e1dcc391872f0e4234cc69b815b10f23de470295d1037606e45e98ef504aa13d415a8f27158a44a410f8f368ddf3cd439387730e421d1c0f6811d1e7e039c76680e31baa03a479580c90e2e10745418f370a8e128473e907d024a3a9407688bb0e121bbc0a991511e611c5e39087cd0e4a2bd479383a129c60d544798f3683db038c6ea803701ce3b340748f2b015634d43d981371c8603d425184a11e6a2a0c79d8189138e1c5c39087250f9a2bd48ee83a11e4e3ccc1aa8c3b03da013c01949c781ce3b343d981371c861ce625180f522364e6238bc0c900ca3b4c1ef8012823b038c6ea803701ce03244e3811d1e761c5c9cc873900c61e7e25087b28e731c5c79a8425023a3cec0748f2b051e038c6ea806d01ce3b340648721143a207c0c18ea48e2f047419ac49f1e7504764e380e91e560a3c32480e31baa00dc03680e71d9a032421381891f7e1ce440f909d0e4a1cbc3b6811d273229dc82983351c86056c7bc82b903710cd60738ecd0312038c6ea806d084e03240748f2b051e271c7998fbf0e4a192484e811d273229dc3cf80ab1a6a01342518e7d09360cd480280ed00660d9479b871704aa412a53bc0e71493128c3d9411d9d1e1ecc251811d1e692876391872f0e42271c79980e91e560a3c0718dd5006e01b40738ecd0192287497b881f1e62061473e8085080a3cdca65815317a6290a042c08504b2290e17c8f26943b10942108f3527923cda3cfc06d103e1e7c39c872f006e3cac5ff8ef514ee414a4e3c0e71d9a271c509c189030a281679d84a11cf9271e4e38f35084a03a4795828f0c92038c6ea803700da039c76680c91f7e1c94502905300c21ecc7218a0b825a446a502c3d901d23cac0558ed317fe16840288397005e4e242fe49c781d23cac14780e31baa00dc03680e71d9a03240558d3506ba127c251849b1e7639f43d984270312414c19a8bff01da4014505499999c21b7a4b1c685282113ce15c81f50d9e212c42a87950f4e13cc133490984963c32483ca4524a217dcab448c9840608149f4488b8b9e174421c911490f704dc90444f3aa160b8416c87c329ca434c09b8187111613cc43d482b861a2924543474d94263d0a39fc1b50f861dac19b8beb2609187682890d88c3339e46dd862c8bdb1b5c36a80892bfe59622c8c6a11b590b7e16f882b0f5a163c2b0c7fd2661135e35186c725fe1a3c3d444d58f4e200c83844c988b212f41c944ab81a646da238c10922024b2a1d6c5a107250e260fc90988693042c2c8430b89ba54ea167c359080a17b49ff8082843301c48f4420780a608f208ed1dd074e3e4c2db8f3281f3071c0634053823a4b6c12880f90616081c353856d0c821b7c3538a69224a303418783072ada0bcc34c8349033e0684a4a8fd90bbe014a103c11d2c0e176a08ec0f92c0e080408e86a72b6a17ec0f0c2091a56072e26a95ba82bb177c103411da5b6094407c8a69061e0bcc08e861d1875047618792db04a203e453482f3023a189c61d414d950e2b4208ed2db04a203e4534956d0616)))) (q (q (ReplayFast.packedGroup 6 0xefa058cf3529c60e9c79b84371f35010601080a91d9a0104041c7a11c8501060998084804301040104037806e013c21f835f06ba3cdc79a937529ae4062021d3570e35008621f80b11cfa008425193748043020c0a98dd5006e3cac0108ef517fe45a486b96688043020c0a98dd500423ccc01b8f2b01a201440218f3706be408411487230e5e2f4c0ab80808087020c0a98dd5006e100420a80428163020c0a98dd500423ccc01b8f2b01a202a476681331c86013c0b28ea5031602c479e89d7079259a4391872f22d22f4c0408ef502af3c9c12a90e0816312546ea80b11e5601b442c8f7f1e7e3bd45ff956281630f746ea843f1e6a4dd405894bb0bfa0d7c2d787111e6d02c67958dd50b42167477a8bff050a2992041c0211e66020c79e83dd0162039602f8012816302a4766802722ea3cec20c80831e7a00847998f2b1baa01b421f80e526ea216479f828f016236c45c282551dea168437440e5806e0344b3489d90e521cac3d287f3089e039422940838106039e1e4801281cb14dc03f81d3065a0b12041c3b71e5600847998dd500da10fc0548ecd004e2e8c01b96690e5645d41e787f31506599c29b81d10302066c9bb828d1e61010e068929f010500861e28021008302a476691ed05d900866ea8f2b00821f2c7958dd500821c94114909d0816008447d8ecb07ae3cd2020c40b0e621f7c3f6884700822cf412a82591dea3cfc79381e5158a0aa41298f370c0a5a32010cf2b0816010c036909d0e4a3a141148bff01ca390c0738ecb1e6a128c69a8e7d023a421479f802106aa11d41c2857f0e3504760c9833481cf390c01780f501ee39f4752818b210a3cfc0108ecb1e6903960998e7d1d96128c79a40a9835a1ecc25181ad0f6602a407281a505f9039605481ad0f3e2a0c79a81371c861ecc07a80d31a6a127461d80e51baa01d402389a9237a55dc88d84b109663ccc9cc803d23ba1f5c39580650e3627e2072cea515063cd479d818901a6055c01b80f500de009c88d87391e66477416787cf213a039479b40a9835a1e7c5418f3b031204dc72187b301a6009c03b82ed023a375403680e702a606cc99482f9098a48bc79380a90a2e0a544088f3f0fde45ec21a8f3926ea3cdc200844c823b05ac91240e79e6a03d401b80e71e6e446c39c8f3329c6101493440e780da067c07a802722361ce479991dd0f9e4274072c72f21463e04143908d1e7102c60c98085894639f2015c49f010a3cd2013c0e51baa039c79c802b1e6a105c013811d016602bc05880ab05663b342a591571e560ec40f484d90b7e3ccc1ee84c90b423cdc2218535098a38922ddc5bb0e6116fe0738f3901921e043f685bba13a3b2a26ccf2b1dea0d6486b804089930d7c81043b1815602cc01380b100563cd407282b31d9a455c7958dd5023a039c79c840108163cdc799835f07621c94114902106b10ec601380e51baa039c79c84011e6e102c799835f06163a94a9184d9015602cc058802b1e6a0acc76691571e56105c69a84a10d3239f4310818b1f7e3cfa159c0e7010a3ce20f6cea52b463cda072c0e71e72009c0158f3501be3b34042c4a121fe39f2015c49f004f039c79c80b3015e02c469a8f3b0832009c29c8ecd21e603946ea8f2b00563cd404281e907ae126c54941e9823a039c79c80c9260e08a2042c02700563cd405780b10166039c79c8f3b0a723b348798dd51a6a10042058f371e66460483d90aa805702bc05880b301ce3ce479d85391d9a43cc6ea803701ca3cac08e802b1e6e021420581ed1e663cfc1af93d3051e0fdc0f4911f1da640845ff41e99e72102c7998f2b04aa097412c807f1dea3c9c02881e51b9210342d089d713c502160158f37015e02c405980e71e7214e476690f31baa01b40728f2b08320474042825504ba096477a8f27158a4a2c79f8605051e42147d58511235a1fc2042c0af016202cc0738f390a723b348798dd501ca3cac20c811d108e1cc484e872504520d6476583a71e6616bc2d083dd0bf900ae0738f390a723b340728f2b015e02c405990f31baa106408e835b005658cc56f402b81ce3ce4200811d019202c412a825d04b23bd4793928b0c0a0fac3e2911c804f039c79c8f3b083204740f48f35004e37540428ecd01ca3cac01b802b1e6e1004264899705664092015c03701ca3cac01580e71e72106408e80c903da113481287eb17fe1cbc423825504b21c220f6c0e71e7202cc69a840b27763ccca4a93d2810b06240738f390832047406480b3010a1fb4407844d0802102c79b8f3310ce4f4a042c1ad023a039c79c909d0e4a3a3c3d981371c8603d4765911b1e6500ae79f80851e560394766811d01ce3ce40f68f4b0fda1fa41d8880d0caa00aa1d8c11d213a55420f6cecd00da039c79c811d1305021603680e71e72106408e80c9016634d4158828f01ba1fb43f587e90e4a1cbc40f80bb212e0d640c98f311d4a132473e80371e6e03ec042840b1e66545480291c8804f07a479a8f3b023a039c79c80e101be3cac76680271e6e01cc0f68f3f051e260a0f6cf3706b6037c76680e11e56039c79c8f3b023a19241d881ed1e650ec620c803d0f8e0ffc81287ed0fd6424c11b82310f961f74144838510423b420f6cf3706b6037c766818901c23cac0738f390832047406481ed1e4e41d483241ed8096) (ReplayFast.packedGroup 6 0x1c9403183b7263e4e6202dc0371baa05c4766816b1d4a060c02381530056009c08c80f30a6e008469a80d303761dc43b98725024a3bd42208f2b1d52016a092cc531a6a5974137827b1e563c9c5418efa823300dc6ea81711d9a05ac752818302a600ac29b80211e72036c0dd87750fe6046479a841726ea114a08cc0371baa05c4766816b1d4a060c01585370042054c79c80db03761dc43928507004e046458f95b11dea45fc9d7827513ae0f448fe411986ba0edc051c495284100de0518f33006e3a9407ac0f7223501a606580211d1e01a43938f3b0ee644aa079c3cd263d00de01b8ecd01463ccc01585370042319c3b887251d1e0edc3dc403781463ccc02781530056059475280f31cfa156c79c803725c103ce010818b01e6153c79d907d0e921d5cad384c5098e3fc479b40f381e6062c01091371e72032c396930d1e6e0d7c97040a3819600ac0518e7d06de054c29b8021004e3d9c79c855b1d9a1d3c3b887251d1e43dc9cc8f3d085642fa051c02b02a614dc01084a11e763d9c79c855b1d9a06240dd87710e4a1ce474740999d1e032c8fb402b8056028c0e78f330056055c1db81251e6e026407a83df1e7a05d408c8047009a07646ea4175839e3ccc01e8f3702ae0edc010815302ea375474780cb080a47da0bac09909423cec79b802b004205d40b58ea509ca131c4dc40998056055c1ef8e7d01323cda0eccef518161614a0c4099839e3ccc0158157076e00841e98f35083a0104a7190631baa1f4c4eb8c0b201e026485241cf80560f640ab409982d60262034c0db00423a3c39187270e5e1dcc9868c6703d9001e79e839f004242743928e8f00c601a46ea800713ae302c4278f9b0546431a015cf39039e08a401081d91e6657f439387731d9a036c0a98f671baa05ac7528183037614e40158f3a83b33b340ec8a0b1cf907660ab83cf21fe3cd20e7cf3902ae0edc0928021004e073c799804f079e3cd413c91750232076479d80ed1cfa450c43a42799e72035c79a802102a605c40b28dd51d4a3a3c39087230eaa1cbc9868f372236282c0768e7d03162bb409f95a11e75073e092811b0042054c0b881ce8453049408d415782ae3ccc22c81a51e71073e7b38dd4834b0f14009418d950647720b9c9bf1e71055e0b981250732055c79a80211a6a2eb42c9859b1e7a302c1e1896082e704945e84157943a049625881571e7204942598172824b055c79c84951e660f1423e8021132600f4afe87210e461d1c3e4914707060e1c79a80110afe110c24f899d09463cec28881251cf905ce24a8f33020600842038409078a25ec62d899a82af12c422c40a9a9c63cd2051c0270852117a04cd07d1d4901061ad841d281a3a3a010c0411baa032c03680211e7202a476680270ab602640e891750302066c79880a3076e0f7c1e983d91e7a3cd45418f3306ae0e8484e87d721461cac14682931d0a3cac8458a84814702a4766802700423ce42ad80990dca074204cc0a91d9a008479c855b08b2008479c83d91e660f4c79a835707be3cf489283b701523b342ad80411baa032c0368027014608a47428f2b150a03048f68099211607047988ea5052604ac0b28f3f1c860ecc09981951409028e0108f39004e1c843e692eb1e7e10bc22f4099a24a3cd40208dd5019601b40108f3901523b3406091ed03823cc4095818d1e7e3e6c14d909e81071e1426140418106008479c845901523b3402081711c8604cc73e80211e723a542508f3b1b36066403a83df1e7a0264095833f069609d479f86f71f3642a47988c0b159502660108f3901523b3402081711c86366c79a83d91e660d5c1ef8f3d076e04cc73e84a11506059c75282a9033200e403780f100ea3cac4eb80d525f6444c932828722ee3e6a041c0a91d9a00842ad8f388083008479c80a91d9a009c020855b03a101060548ecd0332020c73e40218082055c0548ecd004e00842aa81d0804301040ab802101523b340cd8199056639f40e9813322d6489c721404182ae00840548ecd0cae009c0ab80a91d9a05cc15981cf034a02640518705065a34d401080411e6a09543bc91c504f23cac5ff90fb06b10ace0548ecd033239f40ab81331c8607a6257811a834b055c01080a91d9a195c69a802701523b34010815702e6071406b8705065a010479a8417238a1de477a827304f206920b9c0a91d9a009c0ab81d1033239f401080838266020a0abc0411e6a105c010843f01523b340138d3502a605c40b381731c863a94078937501ae04cc01c8e7d0332055c0eb82a903d23ccc1ab84a11e760acc79883a100de1f3c84e875721463f1c09f82871e7e131c87984351e6d0ace0b9803905d6221c1a1849d0bca275c5ff80490b3e47148d342a9831e128479d41e9865a035c0378d3503d20bac90b8f311e563f841468f272d32275c5ff85a11d2d07a6025802722fe3bd49a192df04e606967958bff17563c9a0abc02101523b3406b81671d4a05cc0208f35082e009c69a854b0aba3cec36f818f02ae3ccc025917f25be02441ac8f2b04e61c948328f2682af00840548ecd02ce3a940b88e430a963cec2ae85370072010421f93751e6a055c0d28f37098e15120d2c0a91d9a00840b98d350dbe035c0b88e4302ce3a94078815300823cd420b879b15b63c9c5ff8fe123da3cc20abc0d7082e)) (q (ReplayFast.packedGroup 6 0xea430293970c9a41ac06a80cb1e5637541359532802300ac7218e7d001e3cdc79a841d004200447999399008a477401bc7d30fae403c39591310119004673e80111e72001c76683d9243900460078f37000e3b34013840107fe3754799804b1b2e4d0c65481531d4a035c0c5802b1c8603bc79a80071d9a003c79b80110e921d2c3ab8aeb027e0a1c2638f3b033a43cc21d8f3f051e0a54795826b1e4d00460c5802b1c86008404640078042009c008818900ee3ce401f80db0a72375401b8f3324da054c0dd87710162004403b8f390a72036c01f8dd5006e3ccc013809b24da054c0258091000e01d40d6800f1e6e00ac721835d00b60e5c23e8509110605e40548e7d007237da054c0fb02fa2c94536409b813639f405484a3016301dc79a9375001e3cdc1ad909d00ee450479c40a980ee004479c853901b6003c79b87ed2001026e0158e43002201dc79c853901b6003c79b841f08a2594c3f6403780ee004479c8539001e3cdc0108036800f004403b8f390a72003c79b8021000e00dc7994007800e0f3c79a4007876e026c0038f328137003c79b835b002201dc79c853901b6107c1ff844d0fda42748a04007876e01dc01f8dd500223ce429c80db0312008401383dd000e1dc405881ba80ef01dc04d8f35273202a204dc09b001e3cdc008841f031201cc034900f01a64572054c09b002206240078f3701a658c4575409b813600ac72180771e6601140078f37004202a473e84a31e6a4e6404c40a98056390c0ff900f0e4e1d2c3b8809b050e00ac72180771e66011400881890042009c031806127320edc21584610a6e04940df4077802206240158e43004203cc03b8e7d03fe1d2c80787710e4e02a4143809b03720cb408c806080ef04f475280770153003c79b80a9076e03cc008841f031201cc01084ab0a6e116203bc19f00ee009c14380c7085e3cfc14d829514863cc209ec0d30056390c079800f1e6e004420f818900e6008426390ad1ce61d6c3aa915d0eda0a1c0dc8125865a046615b92051e5502a608c8ea500ee04940cf800f1e6e00440158e430042009c01c80d300c61c843e6821f050e031c21580a8824b00ac72180211cfa00e406980631f7a1c8208cc011001e3cdc0158e43098e1bc2079c02b1c86054c0ad8df51ba902c60a9926c80233cec24f801126ea3cec05880bb804e10b48d8401180223cea01fc02b1c86056c01f4011893e3cd40078f370056004472140b1893e3cd40078f370056390c1db80118942538c0588e7c801f003c05d8334801f003c6ea80111d9a00ac721815b023200fa05dc0111d9a06240078dd50056390c0ad803f08520334010802707a6128c73e82b50a6e116a058d01103fd003e00780111d9a04641e9960a8023009c008800f9e72003c799802101621c84afe40b1801e3ccc3e687471d9602ec79a40118852156c22f400f801e00446ea4099ac1a018a01fcf3901a200ac721803f004202c479b8401261a026439893750e9602ee24f80691e7502c60088f391e6600847b340ad8b763e02034c02b1c86008425180f2801f01ec013934324da012c00783cf259a127c2ab91810c8610341268856801f012c1af802125c2003cb058172801f3cd4025802724da4d0c1af802b1c8600841db83d907ba12c479c8f3d073600e406b841724a2018c007872101da1f340ab80b11cfa12845ad401186be01ec010802700da02ec1db83cf07b20f7479a8f391e7a035c74784170e421f341d083a700223e6c0ab84351cfa128479d80691d9a02b48af40bb8056390c01080bb024a127c2518f3b1cfa064c046900f0e4e3a3a05dc0bb1e7210a408c916f1d9902ee06881551e6a105c0158e43007e0d7c0108fc100c61d6c39087cd074200440ab8e7d09423cec0348ecd01763a940c78159027901a60158e4302b614e403440bb86be3cd40aa80d1004200ac721803f00c6105c39087cd074200440ab8e7d033e128479d849d00da01ec0138165086a031c056c0ad050e02ec79841659e6a105c010802b1c8600fc06880630e421f341d3806d1e7e3e6c79e81651e620a6c05d4165804200ac721803f01a2018c39587f30e4a34d48f686991e56164c06e8fbf088614444ce415780423f04807907d10ea3a941858f3a82ab10fc9ba4125893e3cec09283b70862009c2ab84c502aa582479c41558056390c01080270832128c73e8d99089614e422281551d9a37540b3926c82ab01b40158e430042009c077819320d60234143874920aa1cbc7028ecc824b127c1db92cd06be009c2ab91b51b824a74655839507261b7479c8051142a088c4ee411982323cd40158e4301a6049439087270f9a1dcc0aa815302b63754a598df509ba3ccc9cc818c82ab10a4013845f004214dc2a381bb03123cea092c0d30056390c01c84290042009c7438062823300ac72180211d4a03c40aa81830072034c09287710ede1c943ab8063027e04649cc412581a600ac72180391d4a060c0aa84290042009c0dd853708b60edc03187250056390c3ac9178823313147f840f3a9de39f202dc401072a012c6ea4037abfa441c3e3402b805607a401585370042054c01b8dd502e205ac7668ea50306016c79980f31e72036c0dd87710e4a57f2079c05b1e6600dc6ea81711d9a05ac75281830056054c29b8021004e00f406981bb0ee2) (q (ReplayFast.packedGroup 6 0x93674e815080ab15a402a42298c6e4dc210fc6fb13cd0876192952b248a53e210cc6d705a107b6353940a83d3330434c41db81b62b620eccb3915a5020e04181d283a3156c55541cf92da25a20dfc6c11ca506ee2d3803e8373165c70b418f9b020ef46bd418d85ee4d120c5c1051495060e029817d85ee267a0bac2f7004105ce23692b882e3042c2c84165a09a169a0adcdd1045637720acc0b7017219d20abc4fd02ab18fc389414da0964384748413f86260d4209ed04b07e904960168b02823b3e6c848405b92b6016a08cc4a1247d043e0e58f1681f7197ca4e40f389be3f62070c84d0d7102c6aed9118815303845b480b101522d840798b8101f62ccc503810f17121aac290410f81f603cc4e18b8081f7038434e809b109a510a079c0a907aa2d840708b6909da1b244da40f18d4e1782070c0e117021b1c33383d501522d845a984f92a910386058856d2b09036e2b680eb04060814b1083f3006502ee122831105fd02c65bb92d701522d8435c884b11822d4a054c0a9095e2dc45a980b1140e29f423181b3130102c61ea80b116ee02ec065c4af28ca08f205dc0bb01622ddc11184af0d5223a41018205147a318c2b78698817702c45bb84af01962e2405d8b33095e2d4c5b884f501622ddc0658b89275236da065c5090dfe1da4a2e40bb8d8a2d4c2578b7109ea199c58740b181620f542578b7116a61ae4425885110a6208c3f187d9103a12c45a38737079614349b18b8881632d4c2578b71168226042c386b910a6207461380a98962004a04ecb8107aa244204dc3d50d71026602380f702d6045a048c6970b36125a042c08b050101de0f88a1480d3080c033c2050341018e20b8af880b725d44be81f512c900fe104803f16522ddc17b8062807f019c02d895d007e2b949cd88f8807f016c033806912ba08241668077168225ac01f407780b6019caf44069934a29f2033c3d500b5018e1668a791a1a2b0202dc2cd21e208240e5803f85ee3c22010c03f091e00e425c86a7076e4b8c003912500d200841ea8f83192a16d4042806314fe016c6f18df920b201dc83c80330e4200d402680670962000c0848aae810b00fc9718039224a123c0108f83164a079452c8e5b203a0bb202dc021007e001c25c848f07aa32542da85b325c600e48928f83164a1a9c1db805b1eca3d6c1d5807714b2396c9a3866b1eaa518c8784077a7224012010c069007e001c1db8063004237fc02d8f6280d300fc01c912525c61a9c02491bd18760bc2010c063007e123c01c9125000e15fc1db81e521c629646ff8e5b1f223a1470494190e423ddc7cf9079051608748c08e7f0041018e01f92e30072275c03180fd1c11018e03180390d4e01a40f38c3a80d3449401f92e3091e00e4034820514ce340a034c03f13ae4b6c1664063807e0bc202dd1a31d0900fe89286a7007e15ac01c81e324620ebc8b18e5b07c230eca9284f0807f00e482793008073088c25c8ad10072123c15f86a70ad644949764039807e088c25c803900c612c429e40399d1a1a9c239805b007219ac186888f00d100e6239852d010a0b3401c807726d50216543878b00d1016e746864910be586429686d50df2169c02d857118d62a1a031c03f04463a3425c80850c92217c0318e8d0972088c042885f0c9200fc54380910de60b8c18d90f11eee08d478440919d1a12e4111885f224a1b5437f85ad21ea0bdc52c40859d1a02145438069055a30dc335866f21ea10ec36a9434810b088c74684b9007e0b3489a93471d3e12c44fd8a2e80d301a411b82311e4901de37f82ad0636563a034cf85046a3c42031ce9f0599016e16689c123ce0ce4605403f8972088c8928e8d24a25774322856b12ae00fc02d827f01c22b4460580390c92217c01b82f68073302c186882b0cd60a8c01c405b84d6053201fc64524a257742b5895704463a34a138283053a2b44605803f0c92217c02086ff05ed010619286f2807f302c186882b0cd600e61a3925c806f14c49b5402b9e9a3f442db8fc2804f3d3c2da8fc4804354bc7d34011a28a0bda007cc6918fa143c64e4007800e0edc008800f1e6e00841e983cf1e723ccc06b95fd0e561fccaa74007806e3cec0158f330022001c7668021004e01a480787272bfa3ce4215910e806f127c008402b8056390c00880071d9a003c79b80730042009c01b88591e7e108401c8f3901ae127c2518f3b1cfa01a407781930e921d2c9818fc704321cbc143828f1e623c9c795833f059609541358adf1ba900e60088027263d00de00880071d9a00dc6cd8f38806f004404280211e7a0f240158e430072035c03187210e8e004408e808c8023001c766803700223cd41e18f3d0ab61c2a008c02b1c8600e401b801102a6003c79b8f3506b6001c7668073004234d402094e3013a37543eb874302ce1cac752806718be03c406a870d021e3cac0f9854d1dea01247544037a6ea3ce406b800f1e6e3cd4a7187d70e5600ac721802118bd004679a800f1e6e00ac721802100223ce49ba803901ae0262008c0071d9a156c0038ecd0022066401381d0802339f479a800f1e6e00ac72180210072004401b94e2802300ac7218039002239f4077800f1e6e3cd41ad841d000e3b340398021076e4dd41e18f3d10ca3cfc05d8f3b032621d400a87490ea2076c3ee87d707d6) (ReplayFast.packedGroup 6 0x19142598a4f023a298c0789334823b1aa42359359055604b47c585710ade191425980430c02293c53181eb1b420f2c9af893f02b204721e7c57d245200744ed43cd9e821d12041c5e901050f2636e820d264d0efe3158fad0c5d020e4ee8fa28087190c2358f8b089215ec2bc8043095e12c40419125256e270c125928f28524f741d88033077e483a1d8c01b00a252acae68150810712cc02984490c8611ac3549327010600b45ea4083896612c40298043095e3e2c224846b280e5734041816300263d04321857907624f7422c8894876315b41d843418e66004a11fc2bb13ba11647908f4d0456047a021cf8b0ada15ec224864308d61aa41e4823f096212bc2598493079a512c1a0804312ae0bb21e6c5790ada15ec32183cb009a011c08a82830763074c2ff83b0879700ccaa08116847f11ac354963b17aa045411f43c9889212cc354846b1f16124c016812d0ada15ec32183c905e657544ab43c9a3820aaa1dfc64308d61aa489292b7049618640a5814f00462f540288a7a87630bdc9a480251816252a11fc6432c7608fc653923b022d0dc67e4801284eb3c8c009421da6b200b20c6c21d0de500b6096802d031a3bf201cd62f06e20c6c37f803904ea16e4a1c83b086e300e413a94390b7212e417b83251872191411082ec84eb0c9425883710ada15ac25c82750dfe0ec6942936284eb15b40f883b1059631d45bd823d03a6046c13a9513020e0b843d786d10d8e2624666427587aa0ecc13a889d0d8e25fa1d9d5591c7611521d8c56b0ae2081417b8a6686e30ec49b186a706e10ec625c86a705ee0eae61d82ee807312e41d583dd00710e3e4d1823c86170e3c35383af0be615ac1858fb487571a9c2d185a10b3627fc34c81e300420bdc37f831b094d00de4a7919f006e199475e43a983820d421d0ccd50dbd0e7e52692368733078c85c415b82b608d41178dcc872f153c9a842df89f207e431d837f05bd0e5674e9308870f00b40898e46870b0b745c04383951227840da8ab686c339c40998e2c86b30df4238434b8f5e584a1a3c1090b210bd62b689051442188c30e42b78c6e1b1c27783e50c22362494c42a982160a460fc82e1052215843d6429383ae260212fc5f104f5075e0fc811e8367141c44141b180ee0aa208fc0df00ee080415440df80ee2a2c0d8896880ef01dc0eb86fb0d4a047ca2480df020629f4192955b29ee53e448e81b3047605b432486df09ae3eec56641d780ee047ca2480df020629f456883d52ab606cc44e407795a601dc0eb8ad11dca047ca24958083af2b4c03b8ee515821b1408f94491542037c0818a7d0d46080454587a910c61a443fe81fd03ae2ab203bcad30d8a047ca2480df020629f43518077276e08f42b6883b0e26212c81492a505c22b440f894a51d1a16e41b085f724dd01de5998acd2a52191456986c5023e512406f810314fa1a8c587886110b61c4c56888351fb640a4a8b82e100ee2b220ebc11f1572037c4b481b714fa040c0eb8305206e564c3dd87c10d0a3f6c40e9007258e2a320ebc0df020629f408f8ab91cc60bf4559813b09d6143c96384d51031037e55080df03ae11ac2598f8b09625734568856300260f5435c884b104656fc560848b0445075e06f82b712d106c64f1829314f9037e08f8b7b14fa037c5688aad03622a2ca4189e30d460f5435c8855109a1f0c8fa8ab30d921c4c0d9cee52a524edc5908acc836329f406f8ad1155a520c4f183d50d72212c40186eb181a014c559813b159a55ac55040df89722ab408f8ab900261a945bd8a7d12d2042406f81b703662a2c4f1870304be2b4c0d88ab326fe28ca0d8c6c503ae29f206fc969155a29f408f8ab90362037a12fcaad14fa047c55c81b18df62db454588c7169d037e08f8ab9155a29f44b4810915a628c455981b116f6037c10081d281bf1b143528a7d108a037c38181d7a80218cc12f40df823e075c06f92bc836325a45568a7d0212047c55c8e2b068e2b4c5188ab305ea2a2c47f81b0868f1bec53e8aad0212047c55c8b6d1c560bd454541dbac3e076a0fec4f903f907ae2b581ea852b13bc14a43438d524dea19ac05328d9024e0718092861b13b4906430b8aee47aa175c56b16310b462769248859702a45c342958c6e562a143c5730c2d09de0298276823f25a453e811f13c60a1c5458293820a06c208fc293095e2ab44b493bd15a60b2c08f82948597042453e42bf8972004a143c28705260afc27c8aa0857f0f5415f8db713aa2b4a154c2a912d10b161bc8012857f54a45669607276d097e351883b10964a941008ad0836306c425b82a88363278c0d8832d05522ae40e984f7056e2ab408d8e2b199a1b041218e350c6612e400985430f5a1f0417082dd066e07c412f869114e2120c39f87fe856f12cc154425f89ee097412f94f28553278c5688a7d020a0f541548a8b03620adc55c84f70d722274a6f88ed10aa18cc12f81f10e7e29c215bcad1056e212c86093bd15a50ade53e8ad10f4e0ace17081f102c50aa656889e314fa0aa455682b315a64a944258763181a04eca1582b5820a13dca6e42b395a2278c1548aad07aa4d8c2868a8f28550aa64f18a7d23fe2b4214ac9bb15650a4e25b8ad0850f12bc556427b8ad609e6353864524a205947da40db81b62c8213ac69d0f7909ae8928c2919bd))))) (q (q (q (ReplayFast.packedGroup 6 0x18dc05f436980de01cc03680710dc638542178e0f0a72243c49284091261050e0a0806d00e6370c0388de705f238040a1824b03520da20b6cdc30d4a01bc039806d00e21bec9f3891d096614343248b7b02be1b7c0b48dcb023a223444292b111250476039806d026212846dc403183520504352807300da01c40188de71b860be412582450286380408e816d06d21bec4e78a1686d301b403980711bce445429a8e15214238420b6c031023a05046e1816d00e601b40d484a51b9601c46f382f91c02050c123824b0d4a01ac8b6811516f6057c36f88c30df64f9488a85351c1e385470885390dc624da08ec1411b8605b4039806d035212940388de705f2051c1228247049601acac8811d22da04545bd815f158e230a08ec06d00e601ac00f8a2312f20da449e866b1c0e089c6ec40318352050401883d1074a2ccc1f7804d023900c61fc83a500622ccc93541a98282140c0a5890902f64f642598b7b00d64af40a58dc302be4f44ab98503029605ec95e8b5b26120a147bd82fc828306a40a094f8879f3b9c5bd806f00e624b448c89230d4249dc815885b0c6e18ec4a18b33127506a60a081a900de01cc499894912523da44038809106a21c417e8301256e0c1413782d5207a0bac49e41a9828224cc48b84b9002611149578503079e0224045806f00e601c47608eab1d6e0a9c861843303523bca1e7ce8322e105060a58401079e1bec36a808b00e6050c0a382870282143429a843b096624cc48b840d1292250449489210c6e1feca508013127a17d4974440d80d625e48de893d1cae252403994a112810a1e14380ea828310041e786fb12661a944a48929028e022c035806f00e601c47b4850f100e3db441a826f05f2091c16a916d237a0d8c0a044098c6e19f2200c401079e1bec45d86d5011610245ad83f1050e20b2204c031011601ac0a39289006503ee044808b1212050c0a3824b116e03ec018828713e110060a583d1a5120fea1e7c16702d605bc352915311061b7c13983d108022ec41e795cd004611bc1fd440188b201cc0388ed91ed6057c29d893287a312fc1e7cb7b02bd0f3625b8944879749dc4008eda86e308044a241b9927a01b403881b90796374c6eb8e7f0b62377a0dcc93d06e201b40388ded1cfe06e21e5c06d0b6616d470686251bc90dc6039806d1c26376219ec4f709ea2292188c1f511790c1e0db92c6859f1ac401f42ab8d620f54af482ca84fb0c449b2835080f301e403d80b7017258da124ce1d153908fe383913c83d700640f54099a1ce0a12018c031013107ae014961f0791079e17082ca8133190c2bd8098823b190c10681e7013309241df4083abce00ca008c4b10d5211ac02180910022020c04c411980220244021846b0d52026633f92288107004404884b3008611ac3548083013200d42578051009a52ac02495cd13d2046422c860300261ccc251914482330bdc0e982f109424ca471086030bd204747c8409988d61aa404891cb0021020e23586a925de0044048938108d6010c04886a91f1616f404c85050232020a08ecdff1f4a3e7c75a8dc7059d0266354801108d64014048886f0419004625881eb023a026400884af012212cc11f82bb1f1617a44ee827d08b20b9c7d1427d8b92429c7338e990266274211fc11d03d6024425984af0bd208fa0f5c11d012212cc00884af08b20bdc2f48e551f4626fc0998e8b094609d20acc12d24160be41794099812212cc2ff8011095e0244259804308d61aa401284591f16026463d844326aa57343358fd102c6277204cc0110122010c23586a91f1631ecae684970e661b741b383ce810711641a040118022024423586a901064bbca5d84af08b204741a04083812212cc00885f9002612bc38a936e80231aa42358043012200447c58119010609cc04c830082330d9c8228def0af9020e23580430966024400886331f1612bc354836709461b542e28e7701060bc417981190aee4d041da827d018a02cc21e82d282334fbc636830f0796044c0b1824113ba0f34641408398da1aa41b3801d022a15f49f78163048237bc4ee8c8305e60c3c1e64011812212cc021846b0d52020c08c801d003e3e2c2be81591bde004417841598232011c1428283048a013c0419327096612b4a81903b1e8a0d0208cd327012212cc021846b0d5212547c5811902b24114019857d01ee16f46f785e905fa0b8c0f5415981060bcc17886a909260cf436f41199f16020c35480310aea124c36f811905560bc208ccf8b0aea00c44ab4083892a056408e8119095e0244259816308b2020a08ccf8b0122010c23586a905ce0b9462582fb0a0204649a084a32796515c47985d282b30474257812d264e0244259804308d61aa408a84a3135205620f5cf9900250566012845927e21ccc335935506e104764de8091896204743229327012204b48398158812319147c5811d012215c4235935903d6124444182ab92ae0cf417941eb89620474322815989664f8a08ecf8b0b3612bc2ca8205096202442b7857108d64d6425982f7060e2c948058da10156116c1a0409189623e2c2b7857108d64d6425986a9055604b40488505023a293c531411d8c8a006405580b9264e368422d859b0a4d0246354846b26b20aac0968f8b0c8a047424b8091264e41ca08ec6a908d64d647c585710ade) (ReplayFast.packedGroup 6 0x1b40f880a111aa233476d82e12546227a06dc07300de200c053927701b6038600480010446058c484892681b70384004806b01b62392070c0a700e601bc40192770ec600240368edb01c2249c48488ac81c3002403580da814f1e54004800100d6247c11181f10142036c46940a180da01c4b2140978fc6016c004800107aa025c47089232bd2270c469409780020f543f1805b0c7621543e18009008201b403880971b6e13f4453890923ea234c0818da511c1025e000863b109a1a7489c891a809f13bc2674009801200041ea8941258a0384419400992820024000804f106621349528948809f0004004804f127a01bc039893912924a94425880326b211cc49492772a0a2482027c07300e218544a44009812e24f4027884b106201cc03889410ad2002204bc04f109624e419294f926b21194401806f00e6025c28684db09a224a204fc2471479025e9ac806b10061d8c735809f047a0e3c51e8096813f4c64020409780de01cc036892111ce49dc76d89291cc622ba027c09b00010106000809b11ea212c4188041009d016e039806d0c764b02027c05305a9010642588310f4e014c4738941001a07c4039807105b61a3c004c0090c25003611180008007092c17a400186e223d4001800111b1000e00188e703ea047a001c8e700060ae408f400380b601b403882610f2e40a41708105112d00064a284b3079a0034000837100de01cc036800311c6236c4508b7111c2119c0da848c80070f344a280030df60034352800106e201cc038804f03a6046c04b8c3511de22240da81051c4e38c4125930f0081025e04b892511e22db4446409780de01cc03683ca809f0f34006800106e201bc03988a31152229c93b880b0ed64c62001c003079a24ca001c05b06e200344a2806f00e601b4001892d11ee06d424684670966248a001c06f00e6000c93f876120563da4494800d801a25244a2832522a900361b888f5009e0034362805b09ee49fc3b58917010e076c49c40878d3e4ed202dc001115d013e00686430d8a251400081db0062243c497863b115613f434f806f00e601b443086d10fca1dac208816106de0dfc0818023186900c627f93ae801b000c4a0800d122e2514018800100e601c4457893309fa13fc8628883127100c63808932801b1b14000833d122e22bc31b807300e249fc3b3876b106a0502004c637122d000e1b888f4800325141b884b70d4a0024018823d0006189c00082f907561a9400484b3028600c411e80030c4e000417c8b7b02be2ac43528c3b0d820bcc5de93f48013000c00082f909662dec0af88f500621a94039806d001237ec700800d1b9605a4919400d80e601b404340098006000417c84b316f6057c027951f11ea00c4352807302de059c36f82190d7e3e24770832f1ee500060278003012e0284037807305fa00047118dc31d620b8c17290e31d4e39b45718ea28003013c0a186a5000205dc9ec8ab08003016c35293cb028600c411e800304a201ac019804b0092155c2f785b900120034000806f1d423abc55e8eb3097217945a288ce80b7013c0a3920a809f00c411e800304a21a94035804f049e04541a7404f806208f400182510286013c421951f11ea1a94039806d00b6370c17c84a51c02372c043c32f059a37c202dc10300de01cc0b5957721ba3ab47518bad046215b40bf404f806208f400182510d4a01ac037806d2796189c5d68033008e013c6df82f90755013e018823d0006094403586a52796189c5d68033009e050c004c6a52796155c2f786c109720d02001c143006208f4352830128520bec08e82e30006029c87786c11562155c9eb81b8800700c40a1823d0006412c10486410ada0efa001c2fb0062050c08e82e30602051c11e86a500d61f440018fcb006607bc9e58b7b02be18ba001c2fb0062050c08e82e505c650a4a588301047a1a94004809f00da01c404380031b6a373c02d87db1bc204cc0d5405ba1de01b400180711b8a2ac4098843514de016a043c097014201ac039807102de059c02580870b72031c318893d02b6392c76c8f2910f63c0a0adc6a50aae10d40ad88c502be48ca0adc071156a224476381371c71047618094f7047a1a94039806d00e23d746f193cb1b7605ac0b38f6102b63c040b6804b0bde16e408e892f190a235a0b6c0711e0201b46f1918b023a235c1888b7082b701c4724806d1bc601248c5811d16e212cc44881091869050e0a58031047a1a940a186fb2802186c0af925516f5050e0a58031047a23d43528e6302da0c0418282e304a22bf44218143116222cc45e887f1172232c35181b70c7e13d497e41438d4a01bc039806d02861af4a0082cd0c3e3bc20a1ca870286056a0bfc06d00e222c44598da5117d05b6035806f00e601b42818e6302960c8c1908eb11b7e0c041f890f304a2189c2c690e882870a7486e41418c2619ec368411d9daa3d7a018c1a90d4a04740189445156100c608e803103520504352806d00e2050c0b683691bd62ac40a0806d000601c421493d91bd205fc6e285390a1230d4448810916e10da617c824b02ee4f641fc416d8352047494783d0828701bc03680712ac222ec1258dbc823b05040368031000606a4037807300e2379c6e182f9049638040b6814327b205fc6e584e90a120f3c1b48e11023a223444288891126)) (q (ReplayFast.packedGroup 6 0x1a0a013c0270b6616c47a340698d9247c2010c0311096026c43680970c8a53e417e8301060a08ec034802102a213a45bd93af211d008617e809729f20c04018884b01361914010935880d300c4034935906020bf4a7c884b0136025c3228021804217c462640218ad6222c95c82e3004101a6180823b05fa0c14a7c80311096026c436809700d22dec0a8cff92552313c373932b0cee1a0497f8c4080d344cc9548c9526563142018c0970c8a1a9c132815100d208ec15b94f905fa0c14018932d292900c648082c9036a00c47fc92a918ea0bd441d8c31147506d65cf8b7b186a06d431b883b0cf60b7a0dacbed17ea287c357864b036a21ca164c901170242cc18542b780d208ec0a88265012e19140a582b704460b242b182d512020bd40188b7b186a0b945c08a350d463fe4b0b42e592023fe416fc8311076183c3518b5d0c962d9216ac2b7044605440a58265012e087c17a42c9ab0a054215bc151029e01a4123912500cd01a60a891250602053c03482fb0c8a0aa613f8283158e0b220a8c64505aa006c10282a928520c04141808b02a10aa616a820504460994401809705521a3415b94f9043e04ec5f98c491fc630ba15bc23b05aa08141118097003e0fec13282e50cd64aa416f913317e6312415b8c2e85bf3fe461582ea855308ec16a82050446025c615883105520be435182e522662dec57042d585be449416a91bd0ac6025c615883105ca051c180823b055244cc5bd82f906171a8c57042f996962e041148b5885cb025c615864505ea3fe417593af09d20b9217acbf3189231d4b138a3885d72dec172c9fb10750b7e89282d5237a0994358802c85ab025c89286a705aa088c10190ea85ab09944188803224a1914353869905aa1a8c1728bf318921b1c16f8c2f08f6439423c88c9048e020c0a58c1085cb4494353890721d50b7e31b912c85ab1a9c34c846516c62d2c5ae8b81120e15a48748b591fc6524c1144265a24a0864132825f16c5099610c856b0c8a1a9c3518265040a0bac7f28ad91ff63fe45f98c4924ea012c363962705060a1441d8a39048a43449278b7a84cb09942b591250d4e3ed2154cbf3189208a4617421984ca15ac89286a7043243aa14ec7a90d221e32133c16521c105061328a3c82631ac4098814084cb080c48a41c5981a49e438280ff2b9e071477742619ff219e4864425b8cba19042b583250a4a4d6212cc09b10960f5434e883b1b6e1b24638424f82aa308a10cc2050445083e185938c83fb1b3c19b833104ce061c4b741efa9563f5a00ac6ff26c6551418a915b047a098c2998151290e0bea000c0010029076e00091b683ab000487641d18002427a0dcc001077506ae0008bc2835300048294199800242120bfc0012b8505be0008a9082db0004889416b80021d020b3c00122b90586000881e82bf0004851415b80021df20a1c00120ad00862f9802082830bb418283d50ad60cd416681410be63ddc2e78b7303b105061789359243e088c0098335059a0bb418282f126b215ac2d084a91fbe07647b74131866a583c2e182cd002604c40a181408263180c11181308287170cb0783351fd64d9c85b81d515322af40e7813703a23b720a0d367028104c60098b37066a04c416541419fd607547b74131a1e200fc35382cd128e06c40fa81311e1232547f581e30ad6474cb2b8f6e826316bc2f186011eed04761bf81f90c760b7c34786910b1e4ccc0fe411384022e946388b690df626e425b8c5716da567a070c2a9023d029e59f8ba480e731c403982bf18dd01ce03980a70025036ea418c2c814f2da41ea93bd00a631a45598039090a3182050cc2d29062902039c07300260b3c11181f1064a2c5c5fe8ba50c7e00e475c902f10961e5459f919305f501ce0098073277a0f546308c5717fa20a40088c2c80e74ef401c4071a77a081c338406f82122d22036c06d04b609746a3406d9a2e096468c406b8332466a02dcba12611015e2518eec809f0f540834041970207e46454023885a5012006c5dd28a900265aa8a0900fe2b9a000c0010012212c04d4009804600340048001009e07c402089c3254a010c491404f804600343d380090002270c952902f291a23aa020c07300de200c93b80230fc60024000816301c2016c05340238046010446c88e703f624e2020c0230f2a01b4038804104ca18f449c40238f2a000411181f10045010600687a700023f544664023808201b403888d918b2047a006c8e7001a200c3d3879500de01cc03680710262050402b81f105c20b6c08186910046013c050826501b62432027c06f00e6234402788d480af05040988001001a213440187a70f2a1a7403680710446058c28493cf00d604746d388d100ae2352035c00900d6008c0a593b1022a044c8868032828304c4000800d109a1e54004869d00da01c41b78141044624e46d388d10c7650dc89c893d06ea23520a0c20f1f1504c6008800c823b01bc0398913009e249a04bc1db1641003604b800d1215036e36784ce801b025c006807300de200c93b8763001201b448688df1db6242445240a792122432006c0a7001a23440f8879500820004358806d00e2098415c81b0814f24e43ca804100da01c44688da7273a22ca04bc8550f86000404b80a701b604741118938823b01cc037880324ee1e9c3ca87630082) (q (ReplayFast.packedGroup 6 0x16bc06685c10b8604a409580e901a20ce40af8d091a26339c682829b0322583c1db83dd07be341c68580d703a9057e35286a901a604dc09a8cc919ea33ec678811b084a0a6c0c3815302be058484e876d074e06f41db918e81a30344677412b819a1a9c352860305d202e4173800b019a170c6af85c11ad2356c19685af076e55443e987b5161612846b24129819a175c10980b905621a944e88b4d13a2047c86a809a81d30d1419f82ee819b084c05c832d05621a9c35286a9019a0ce41a282e701d235c46888cf9030e04d44e88981023e04a404d874b10a21dc43c4823903f23bfca4189ac81d31a9405c80cd07aa0b9c1a2800b0d4e1a4c2f483af25d2156421d80e9041248b40e58cfd19d2349c87f8d2081d3449405c95032331033600580b90db61a9c34986d30d4a1aa436c8d67224a0f5496c85e9189a0ebc97489d102120e8408d93d1063204ac91e40c3826a332a05cc6a501720a8414f90688173434400586a70d4a00fc902916504aa02e42d786a50d520edc1d782f72c9a34046b08d5f082e220487f83a71aba33bc3e7812d0e5e2f447bc96448173180c2f481d6801b03a400680b908b90036349812b0ba9002e35386a50bf61a9c35295b503ba359c1a28d11067235c40c386a5001a325434986d30db2078416381eb0186576c0e6855f0016205c6c99349000a350c66285b7019a36041b281ed0ca632820f6c29b018605ac40a83f5098a14bc28d8d9083d7077400681e11ace0ce489286d3233200a494781cc83c31a9c35281e083bb1a9c35295b503af0bdc6b341cd8d4a19ac42f8d9281a304d4680400d801a57bc0688ca50d5202c435285a910960b2c621894d1829034600686a7190d003635386a52b6a1a4c35480b1001a1b64828800b039a39ec6c993491a8616dc6c092cd07a61aa40588e7b1b260a646c683b7000a331406881dd03ae34aa0eec6a71601075e0ee822b240e452a0e6c6a70d5202c40e686ad0d261b6400690510c0a205c6c386290826217421c8d8d1b020d6c0eb86b30f9e212c3ee87f707da3b4443e8c3c83af3604b0a94e2839b1a4c35480b1001a1b64828800b039a1aa4352944d10961764165877f03ae2c320e6c5d90d5a2f642ec86a9016222d42ec86d90d261aa40589051001607340ebc2691a561a940eb82ca839b176435282cb0efe2bfa006c6a901621a9c1ea866b1b264aa40068e091a5607340f5809b1096208c3d881ed170207e489d41ed8c96308a0f5cc890c9632420e6c6a7190e0f547048d2b0d5202c43358d932552026c4258823039a1202006c6a901620f543358d932552003464986a7190e1aa405892a907aa026c4258823039b4eac60a400d87aa352435480b10d4e1a940e6864b0c0e32445c4809b1096208c00681b0839b0f5465286a71702322404d884b129a306a0e3c63d0ebd0676044808b251e27ac917418d895e02c20b8c4fb02e1038637e8325286a14a40c640cf819e097415e4041833a311c2bf81c7088601045bd963506fa2e0407089e1135e0a42070c0e1170101062bf844306fa02c452b8b81159e010430541c7970202c425c89ed188e2b3c5c0811d18390676623819d0162326a0cec6fb170206745238a1116da254a0cec19d03a626244bf811b199a2e040e3860b0b0242620e3c1f90b06090c4b3419d833a15fc0589195033a2e042bf86fb1e9231f45b68ba6833b2e045bd819d038e07e4aae8782838f2e044f0838329f621aa0cecb810d3e1eac3d79029104e1b4428c868706fe162c0fc8a9e83170c1483441518c8215b435893fb0c02099a087c83b0d961b1c6d98b8081631ac49de80190162040608d82f703a61d348ed40b18162006435889c3007e02c4a7b93bd2a3e0c9400c86b10446096c99d906881634ef411e80190d6202c410c810081634ef45bd809b10961fdcaad810f07aa02c4aa4410f8d921a243638c2b16ce52644db40b18d620b2c5d38e3b211102662839382804f417c00ac9d5004e026400880148133080400c89d1062a009c0d686ff0dc2005494893632a6e143404c81070a1607b48ca84c3076e01cc5bd80b116e2292c61a94091c0502c663a853f10321fdc73087b71471026601383152a861c7400a4071823e26fc02ed4c51ee9009e37f80270cba3afa01bc18b16e100ae364879c804f009c100802b006e56d418a80190dfe0d346b3805d22a607ac8d5405d8412043a01bc201004e17ea015c201004e17ec19d91e70cc64d8c1cb86650cc64d8c0ce90f3068a009c015820926ae19fc74e8643013200cc028815080571994331820126c6067487980272b6a0d1400c83fd224a072c9e28dd1038e29cc59b8a8726920172013d61f004e15b4320830923aa0c543608e8d02ca438417d4027806e01c422c856d0c82006437f8c9513ba180474685a50422407c013866300560044261402b8ada19040b28e8d0d4e52540a64027804e00aa038c039006f587c0e68036803301c400c86ff0636098c10c878680e30064353807080531bd421d86f280334ef412682a3056e02c4014801907924e0a058c24d26c602c40e08e9f038e0a8c8f986b10cd217ec15d845f0cfe593c0a8c49f27e102c615b824d1d3e0c6c8f986ff2422054405842b7840e0932151c24d04cb0044103424da6c614cc8ad8163049a30320daca51015219e461e41518546) (ReplayFast.packedGroup 6 0x3ea46bc881306aa35d421987a280db002c58e8d8f1aee0a3c0ea8d6105c60b9c6b7819119ed018e00586d900b60a14b2480631a4e361401d916700d5018e0318d2d1b1600ec0358065a29e448a031c28f023e08c46918d1b1f520b8c1738d1d032233a2027c00d0b5e005c0058d571aaa170c2e080d71aa235641e0804f196e352c17182e71a9a33b414d819103aa3ea40318d4e809f002c6ab8d55009e346435386a50db201f4142803f0576072a027c00b0d4e1a9402d873d073208246a78035196e09541cf400d802e002c353804f1aaa019402d83991a9e003465b40658016013c3528d19046a06c2031d6491aa5016e028873c809f08dc011400d88160f5400640238d4a06c200bc0230d4e1a942f4912500b6002c36c83d3009e005c032842f055a018c14280e30102031a031c3d3009e005c03180230bae1a4c34a806d11ba4fb4921808d0d4e1a9413b803e811b0f4c0278065055a008c89285d700b6002c34986d30d4a1b642ad8457027e06ea040c695179501b61e9804f00ca0ab42178649224a016c36d86d90102477c046806d01c6024c741918b018e156c00f858d028a17ba046c0230d4e02343c78c31014b0c1417d408d8d4a2cda040c065085e005c1e98023224a016c00586a70da61a9435480b10dea21dc01f81cb065a0c7468c8d2119fa345c69480c901c60a2411b81890846050c036c00b00da32dc6578257196501961e980230bae1a9c34986a500c9005e1e980230bae1a9c34986a5002e01962e695b4802f0f4c02782ad002d018eaf78022809f008c2eb86a70d261a94031401780b6008c00b842d224a410ca8186a500161b4c1a88023224a175c02d86930db2031c07182850375005e89286a50d52400c43b84a101c6005c02781630236332406189d08047016c005802300ca0edc1e983d907be034c6bd8d571a56360403587210f9a3a048ee85af084610946c891cf1b2501ae11894a680cb016c00586a70d4a1aa43018d571a5608c403286591af5019635386a90725008e03285af00161a4c0358081076e0f4c1ec83df0ba23604a408d7b1aae0ab41ab823101aa452c39087290f9a1e941d195890846361c6c8807b2086008c6884081ac1e359c00586d30d4a02041a882f681031a94354855b098501ae02d86a70d4a4c54695406580b61b4c04096111a5600ec6b8800b1aae156c1a88d11065e02346c0806b00c902363548b9f0d4e3fcc1e98d7b00260de41bd8b9281031b4c04086f500b6116490a83b710ba58440058d571a5635c46c88d9301aa08c401d828d032a109c0b64081a24a10b41cb961100b634ac6b8808101a6344424f80648047002c6ab8d71065e0a343c880cf1a92331415280e300460bf2032c1870016355c146823101aa3604068806502da1ca4212841d0f4a364c6c387911cfe3522040c6a70d4a3fcc04083db0bf1020602d8d2b1ae2360403590430a9e4852035c03b0016355c118828d0db61a9c36986a90db234440c3806b083a361cb24835f198a4a54052899880d7002c6ab80d5017206a202dc13500d6175c09586a70d260204093805b011a1744aea82e719910236af7806a80b701ac040808d076e016a093d1250bae002c35386930da61a9435495b5009e52042e8842f05c6089417b950d0752031a02dc00b00b6048c6a7405b82421a9435483d513a204cc093805b0235049e00586a70d4a336466992590e421f3474085af2b69016e1ea91250bae1b6c35386930d4a1aa4aea930900b6174417980f726e632546a2842f23660abc19580c6810301acaf8808c80d702341e9808d076e04ac36d86d30db2056c6bd8d81007a0d5c0408999024e33e4173806a81db48ac104406b8016355c06a8d810d2617446a1822d1e3a364c03591a51a9101ae21786a50d521f8403580b11a2204dc4e840818016355c06a86a70d52575402d811b1a864c2412a81531e5a03b43918e2f0e5e3524040826f1989049e0058d5701aa04cc62f87210e8e049a0adc3df011b004cb0780d12c1e002c35386d90856057c6ab80d5041219fc1da85af093e128c6c88cf9032602342e58d43045a056c20f8d872c1623cc140415b8516056a046c1930016355c06a86db0d261b4c36c8d930b9e0a3c21380cd02ce266480781330119057e35386a50bd104d602886a70d5219fc1cd412b8d4e1a9409593151acd04ae0058d4b024708dc08f40e9955e0dfc55140d3807a00ec68f40d1831e0f0c09140cd809a1cf205cc6db0da61b646888137026a26645058cf880c71744ada400d8d4a3082005c0b9001616bc35386a50d520334068812d001a0bb41a280e90946128430183b707ba0f7c09580d300c6086c01d8d3d1a8234ec69f8fb1084649340fb8137196255dc668412b99fe34246828d0f1a16341c14b81950846035c74087d702d5018e07486a70172033400682ed0d4a002c06884a30c060f7c1ee83b709420d142d786d300c64e941044129910232f2031cd151a52348468e8d1f1a4e108c14b80631d0103a606680d100161a4c25185d080c71f5c0bf400d81a2033400586930946174405c833f062e034409780cd00161284031800d2ca1018e05c833901a212846b284a31abe0cfc68080d3019a001c18b800b0b5e0edc1ee83df043635746b08d1b0a72431c0318cba81a3033405c90db05e1033605c832d0016)))) (q (q (ReplayFast.packedGroup 6 0x86400c884b1092310c62788311fb63fe4a8b4141861e1bac6194137a962445a099c645026504d66448091188d04ce10182472a7a4b6c110412ba24a05049ac4129a27200d2093ca1b0069002e005950081c3002c070411380160712086c00b103503b600581e881c7002c3ae40df80162c6a06ec00b2801036e00593ca81af002c8be40d580162c4a069c00b21d1034600590ea819f002c6f740cd80161c3a064c00b28e1030e00595ac8173002caa940ad80165252053c00b175902860059278813f002c1b3408d80160d8a043c00b20290206005900480ef002c36f405f80161a6201ec14b006b00f41008ba5006a2da2027c64304964a3c0ce85e7050500d6027808104aa00d402f8537010e1a8c4dc80770d8a071c31e808d089208f2046c5370d8a2deca398aa4810f02044dc804f00be06dc63287bf065a037a02fc04f010226e401e81fb18ae021c616835900bd02060468c5713722c5c008807701021b1461682150e75024e0ce83a4811b12dc01e4087897a00f2040c57f009d01de089803c809f00f425b8c61007a0afc01a804f162e2ff403b8637166631a203bc03d18ae2ff408986c50d4626844dc404f807a318403b85f7009e004a03bcc611256020403b8c7104aa0cb401a80a7023e08f4320856d1cb63154746816506be43842438a6f060a19244b192dc810301dc63886c5007a00d408f8bc10c6601cc25e93b880ef00f4370811280e707d415c86a316863f4a01ec03d18d231bc039809b10961a743638bfd0c6e20ec00893b880e72da401e8035047a2c5c01a807303ea01da039cc6f00e600f404d884b0f4e2e9458b82e10a6e565434e9511107621543e18795006a054c2578c2d0212043427c80a703f900f60408c61006a2ccc58b8073007e15b432080a718de026c4258795044607c482583bf007a464a040cb6900e615fc63780df042a578a039c05318de01cc04d884b10460f5415d81f120da31a2039c05318c201cc002803480e700d45998c6f003231c41ea8c6917fa18dc860884b106221247ed951718ca002c637822312560814101856b1f6901b631d86c51d360d2c043406b8be609ea002c30f047a082c3308b7d25b630348208005028e12bc4b8405b8ada19048eb83bf06be0fbc00f814d0b7100d601a805b18dd00d65b48035014101962bf82ce80bf13040094035895e00d202dc4b7006b013c0098035097231ba027c11f00be26e201ac0350dc201cc04d8853103a013c5d28c5714824ad45fe4035806a090410a8258806b1ac402d8097009e1c1c44184e918e200d4634405b96d231c452080db18ae1b1404d884b0d3a585ca329510809f016c302804f040231bc031c16325b607947f58aa880b7014c027820118de006463886c5013621346ca8b15147e055c5fd404f80b60044027405b840202a4637404f84020284637403d92b22c5a01dc6352a2d00d61ea950f1b6d008e00594f7013e1a6200bc56d15ae15bc2b8839104d500360ff92611c09002e35281b1004600ec0068017007a00d400586a70cfe16bc35286a9163a08dc1168d3f1a86001c6978603009e0e5417b8cd1026e04cc67f8ceb07ba0f5c19d84a11a7634f469c8d41082e41dc0ca9270809f16bc0278d3b2bfa1c843e69077075e34f2027c6a70d52593a01ac02300161a9c006803b002e1a946aa8d471a6208bc6ab8603006a0f746a740358b5e002c1d78d5120ee069c3ea4023801a005c00586a70d4a013c10481e521c6095492d803500a2008c02d8d551a6232dc6a7822f246e102c1e28d570772004c1eb8d5080b7008c02781e524b6014401a86a704120954871800d002e1a9411b822d1a7e32c469d8d43246e102c30183b907ae34f2027c6a5001a06c401ec03d046208b468a403d801634641158d308077003400586a70d4a17ecada8d571a8608b40d8400d80161a9c35286d9001a17ecada93491aae00ec01e8d2b04fe08c4538403d80161a9c36c81e301d900ee35382550412002c6ab8d2b04ae3522006c00d007a019401d804f002e018c02d4065802e1a9c35283b70c065852031c6a7041216bc03185c11b1a360469582311575018e009869307ba173202dc6a50d4e00f401d803f065a0824027800d0b5e005c03185c10c06016c1db806d1afd018eb0a83e10025016e069800b002e2c742d786a70d261a942e68603076e016c6c18d7d1a5a41dc8a7806a80b71a6c147841b023e08c46908ca31a3e41dc92681d50faa42743d288130fda0b0432d8b3d01ba18fc2038511035e4e1a01ec04f001a005c35385c30b9636346c9811f0462359c69592c300b60e6417182e71af633146b8803d19f100ee027800d002e1a9c352803b1afe36042e086031b060edc08f82311abe348402d839905c60b9c6b98cbf1ada33d401ec40b0322066201dc04f001a16bc00b800b0db200f42e08d8d2c2a004c1f0805b050a34acb24803b00d601946c3403d84aa013c2d780170d4e1a4c35285cd0c060edc031806d010235f401e90770f9e1f5c397872b246e01ac66383991a59020620b800b002e2c7402785af0db61a9c36986a50db20b2c08f82310102346c6ae8399019a493465d808d0741020612a84170d4e0b8c173808119d233cc1cc80cd249a32b4664808d820a02b2040c6a7010234746b58399025102061478417032206e40d581d103aa) (q (ReplayFast.packedGroup 6 0x1ac4b0f8641259e083c010836d04463e2c05c805f164a4ae4098805305ed008600786412c3e083c2b992f2803f376c1168df2801f007c03480210046003a010c0210062007c008823c8063008403480910062058c010936900d23fac0f7403180420464031800e804715ac10c80ad04ed008601081630d6208cc04d884b0f4e07c40f3402180d2007c007823d25b630348928247028e019c111400f8d62008c00f80690e0e00840078645044607c404d884b0d3a043c2748076801f008400f806900461ac41658707013621247ed803b043200c4007806508fa0f5413040658c6e420c2f58c23180e534401a400f993a520c52a9083006a003c4c340218d62007c03282cb00425564a41823d13e618e452a402180ca280400f95090042026c429881d013200d4183845480cb0f54010801f1b6e2dec04c823d0481008600f802300d20764a8d809b10961a7411181f1021e088c0f88a9b24a6300406e8c22803f01a404e821900d2008c358802109fe0274322809b1096088c00f8c23096a18040b9933f193a2e248a4806514b9027600f8023004201a411181f10d62308c069809d03b20b2c06ec09b10961e5462e88550f861e9c1708103177247d452e40d3804601a400f80211846026c4258223166a2ba48a4809313ed027635882cb0136212c3d3802100d2088c0f8801f00460b8438284af015a26142cc80dc804301a4010801f004602445888c23003e008ca1f82588043008c00f809b109a546c01a869d2272308a00fc021013a007c01a86b1095e034c276815b07660b2a069c3d52ab228dc6db401f813a058c034801f0b2a02b200fc0d300d21ac4089801f00a205d406986b1002648e417b94512441044e010806926ce3fac8de80ac81a702741ea90c110961e9c05482b301a613a404e80690466058c7be80a10b460502069c02107aa53ac6db4021813a0f54860884b0f4e01a43228021044607c4050834309d2044c0698db682270f547fc8db6804301a401d8021015202741ea8219026629a4358948314aa294c325818b1081034e35881e7216a0b2a04ec0690d62088c04e86450286080c1029335043200b40d0409d81520f54860884d023e1a74a75809d006a034c89c8afe81a700d4a7583d52182213435586c50d3a1ad489c84f3000a2e5a04ec0690126088a04cc06901222834111406980d2026401d8a5080d3044c04e80690046034a089c06907aa027457d8db6813b13dc04e803b095e31da069c09b109a00ec830869d06a61c4a04ec3d50076027406981131b6e0532089c09900764562069c03b187902760348afa81330f5401d8099013a4304425880301a6044c60686eb027600d463b8d9f0061044e002809881a7050c002409d804600ec64840998d6200fc034c0230076324472b83d50076303c6db84f90061008e05880230d620064008803e804702c400880b10046058c0f88069141a00d40c683d516e2286447e40238162006435883252c5e0bf40a38a0300460bdc39a40698162004400c86b1007e026c42680b10d3a088ca758a0d00d1024e281814b009d019632281490a3a3c4c5928b2324f9013e2a991ae8077059c1ea803b178e013c01d80930d8a0194321809b10923f6c425880310460f54947824b256e0c1409d8c310eee192431683e324ee00d4484816303e2162c4a884031451024e02780b100ca190c04e803b013621543e1884b10060f541f48093256e04ec04c95bd145a242404294bf0069026603284bb0585013e058803b009e0264362941e813300ec08984ed006a026c42588230afe395c1ea80b1013a034c2c4847f16f613a4032858b03e2058c1bb8381009e20c43d380990252019404d88550f86212c418814b1cc60c0418283210476091c4348af30a1a0f8c861927b0b1a4f1c5ca412984aa307c5ab814b1cc60b74180832105b2091c0ef8af2822715fc72b8b0481a7013c2bf8e57013621543e1884b0f4e1a1c3478567183e2e54ade8a27161e15048fa81030709013e04d884b10460f5418186810d0e013a04ec03b07aa2f1c03282bb013a09c496d409d81620f5404d884b104600ec029857f1cae200c03281f1058641b42c58c1f0ac6303496d805f027609bc7048113180a367c01a86eb144e42645c04093816200ec1ea8bc71735013e04d884b06fe253404e403b97e24f0c058809b10aa1f0c4248fdb109620c4411884d07aa019434e815f009e311c627906d007607c462189150252449428186eb0296398c99680d3173e0c149e3858c809f019489293c30162026c4248fdb1096200c41183d50c86014c95b8093009e242409d808503e22c4401a83e31e32162a0afc16303e20f54161809b10961a7431d8b6f02bd059e008806480d301a401a40658556019404d884b10460f544ae906d00a62cc20b2c4e10069058637e86f282bf27f441d415b88fa02c426284ed04b1055e08a95cc829b02c46484145989a326c3fa8c2081d307c415d8c8f2c0207e407441438e0a141c5128076810b051c125828701d618b404285732aa904d609d823b0cf900c601080111879008609a80910286008425b8c4d013600c44254021826a02440a186c7224a051412f8c35173e310c10f8c4f0cd64aa435789b1036e11dc0a68035029600820a6c11b046638da0a2cb7b189a0f547fc9548828702441008c4d0136) (ReplayFast.packedGroup 6 0x3bca050c2c5061a4a3414a404fa5b63034599801f0042013c064406787ca05d403394a0809f08ec09d80cc804f039408f40158c8a009c0438195002a4d8a013c64501ae0b2c599802101420054013804f286a53dc9bc8513047602c40b58fe50cd23fec095808d284217b2058c64901721a8c507801e8157078c7ce404f8c8a035c027951f2961013e102820301420054013804f00eb15ac068404f8406089c0be40278c8a02ac05b89ab26c60b4a00ac64501ae05fcaa08015004e143416586a31666007c06480299fde00ea013c17f0c8a035c599922307220e2c376838f18c5005659980750dfe0c5401380152a8600a43799199268e013c7f240758c8a02c403a808901ae3af4a8f832705f502c60648b33038a191406b82f70c8a1c7c22c938d1cc9028601e94f880f7065401e8065001e00d403d869706d619140418b25161216aa032c03d032a06f2020c03b25b256d40b9816d00820424050803f00ca465c04e94f880cb2dec01d817302820324032837f0d8a4b22050c17300a60274606404182e600ec0b692d92b6a02a408080a12bbe010407e86c704850286029811301fa090a04ec13b000600f2027c313034604fc70482fe8087010c0c880a10c66049c0028053181a044c01e816301620274583804e8087010c029801e808706440508633000a1b1c606813b03ce010c16581f50031010e0a981630086059ca7641e78596054c0f2c1630e3105de0bb8994800b12bc00284b7020d00160a18004838b10cc0e2410589960322069c0d3020a02b20f1cfa1098e3aca0f0c1d52839077e0b981f9059507460e8811e83af075c7d140b989d613bc05c4165831e05920eec40f0962026a009c447002507661de801283af0f0400941d58786004a0e8c5e3002507361e3801283970dcc00941c7898a142a0e2c4c507f100d62718034837b139401a41bb89ce00d20dcc3f1006906de26f8034836b0fcc01a41b18a3e00d20d7c523006906ae2698034835314ac01a41a78a5e00d20d0c51d0069053e0a78034833b11e401a419988f600d20cac5030069064e2808034832313fc01a418f88e600d2018c9c3006100160298004831b1a8cb0b418b80a631e2092c125070d06269de8a60830f01d40ce4183809a0ec20bfd1250e3905de2bf898e82eb15a41f2958d25a24172066c4ef1c3100263518009198501a606680b9015a2f84a7c82fd256e044c182806882c705d4257816282eb00ec27d80a882c7026427b80a8823b14b401a409b888a004a034c0cd0172516c056406581360244032811d00d105868c180cc828b0374069873b0171016e032809102c6016c0b080690c760d22074c173104203a46d14003800605120b9c003191d00de00180368013000c004416d800627420b5c003192905a60018a9682cf000c5394163800627ba0b0c00313bd057e001897282bb000c672415b80062f9a0aac00313b905460018e6e829b000c266414b800629aa0a4c0032375050600193a2827b000c4c84133800643c2098c0031e81041e00181068253000c10b41198006217a089c0032af9043e001951281fb000c8ca40eb80062eda06ec00317e5034e0018b54819b000c5cc40c98006308205cc003181102c600189e4815b000c51540a98006296a04ec00313e9026e0018ad48133000c641409380063282048c003184901a60018c5080cb000c5c5405b8006297a027c0031411010e0018a7e8077000c6264031864a058429486fd14360bf41318c4b1fb2033450b4023a7fa031a010c003274d007e0018c9a8033000c59b400f96b600d2001c00f000612c4058400f801e000c00c80210d62270c01f815129ed000e001800f0046088c00f86410a0e01dc599809300b609442ae815c803f00c400f80348063003c011822300062ccc049401f8136212c3fb801f1cc213143588003001e008c599864100a61c1c03b922309d24efc12c401f809e008400780230136212c3fb80310c82010c111856d04220edc302811f007601a443e83e3008a475c692831f102e438c42e841327c210141ff801e809f040c0328003001e1b240118b330446013c2748509277e2c12032c0650d62000c0078023166619040b48077040e1c1a032c0650006051c36484c5001e010c01182231666016c12880fd02ba175c2748509277e5522032c00f0046088c0018b33221a0192034c103098a000c00780231666088c01083d50b52212c4019277027601a402d809121c605da048cb33209619cc9ec939e80d3000c00780231666081a032d08102ed00c600780230446000c59991350ada19040498021027a205a011c00f0062190c0114031801e00840018031224a014c03240678a1e30d2021c0030042003c02991250086190c032c9090496067484d9555158e3062021c00f0062000c010800f0c822ccc0a88a2114de0abc17d40038042003c03380431386000a021c00f00ce010c03240038c86000a033c0a90046019c08f81f50136212c3d382e100d20b6c345884d07aa1a740488c97049e36dc0aa93bf021628a2048d465001d01a600786410ada00849fd82110d62060a033c16303e2008408f8b2f13e63ffc42587a705c204144bb406587aa00ec0da406380be42f40758c7f01d6092c06440318d62014c01f4021801e15cc05680b914ea0084011c6b10bb600fa010c00f0ae6))) (q (ReplayFast.packedGroup 6 0x5b4004838d004d0026004801d00560044235800b0dba125c0928116801700542358011003a002c25893e280570054008846b0016272a004c009095e099200ec01508d60e440ab84b1095e00541c8801d00120044235803f0daa1b5c43793e280130054008802d095e05b401b804d008e0454258800901ca05a2004c131072216e400f86c7021e058c22c8009005500de00a802d072211ac25795cd0262074c258816d08b200dc775824903b2015a016c01508d600b425780552b9a2e0c10e907280ab00b425784b103a604c402a40378262074c0b6901b01a6026c01b405588b205540948e32805b00542359359005a0152033cf8f03b23e5202ac015022e0044065403fa5b6014c0c5827d04a500ae3a28098802b12cc008817308d6006400a80930d8a015400a8093095e0264008801902e61a7c09e84e90a12064c05480c91dd201fc3f281dd07ca007c01f82ca802b53e42578099002204f40b9846b02760b2c0af802b032620940b68765056a0054054402b82e60044033815f027612bc04c8019027a11ac27586c9059600ac41f850d0dae50d2033c13b095e0264008813d02e6024c033850f09d60b2c0af802a80cf024c3628011003205cc235819300ab0b2c41f801502c500fe06486a30032014c01f811f059a04cc32081f5002602a404a807f197220f2027c0150c82004a01cc03101c1008e0a080210ada018c0a44017858a4a4a009c02502b6004c01d86a1002e13b4364802305fa0c140078c0d01d604cc7e94023802600ec0128039009e008c165404f80a603aa01cc13b003e005c009803b08ce1a840274013802a003c0098c0d002e035411e856d028e4494284846b0d9a43f4019402b8d921a8c36888050055004e9118013282d005601c8053002900ce01982511ee218bc21a913e8073003c1f38172805344fcb1b4025801e0062011c01709da1b240ad8073023d005e01e9125032a01dc01280230052443400b803903320bf41808033054e070a01cc1950a9200d2014c1950052063c0dd4029804a065403b800f005200d42a8817b0f260c02014c025004606741fb4023832a06c40114025832a01dc009800f047a00a401281b900ca06ec21d93c08053547c1804025832a003c11e8017221a00940bc858d00660c040cc81bb0c4e029a012c707038203e200bc19d036a06ea00ac00f007d004e00780d7047a004c224800f01ae53dc8928013047a0944a7c8147021a00f408a86c9224a003c2588f8b0ac6005c3c28173027a00941b780b9164d004e06b80130072130a009c0d7001e0c94009823d0c8e0b2c0b9800f29f200f43648c7516f60524430882702da051400a837f007500560b581730aca11a41a393b28027003ca7c803d0276052428680bf0075003e0098173001e0054a7c94f7027600f411d80290dae1424a1a850d00cd00a60098173001e0054a7c813b007a53dc11d802900ee015432493790a1a00440334029801e53e401e813b064a004c0b980150ace1b54014943480cf18d405f80cd01b9015600786fd002605cc00a86350ace1a7c01e80b925fd00a6379850d0c92041200ac00f1386007a007c0150286141c892800f028e0154033801f00520c840c3909b21a2177c7e5806280cf004c0b9800f002a00f409d869f095e0324b20803a80ab0054257928f002605cc04e800e809f2a9c06440298c86449407d83a4801f0bf400a84af060a003c36480150286004c0b9869f028200a40d6804f00aa037455f8b9e80ab00540098141001e1b240a181730d3e0dfc2768160809f00540a1802902da06b40098305001e05cc18092b70476007c2b3804f106620e43fc87c300aa0b4401d4055859604244c64029802a141c0bd8179020600a403e80130282003c0b981870602007c11d8567009e20cc41b87f90fce0b4406e84ef2641013e11480c88053005400984b50299003e00a8507001e008e0c78034801f0054283800f02f60bf40e48028801f005489285070116022400781b1009e06bc011404f802a141c892808b001e0224014400f801e00d40ce8082805300540d880d900a900560148195007a00540148195007a1c1c03b82fd009e00a40ca803d00aa09cc0bd819b00ce01949ec917280cf036c9ec83f680ab00f4180404f805200f495b402980524adc0098173003e159c0a580b900521a7c06483e529820c02014c099002605cc064802901261b14275869f29c100a6064813b01263da401483e3003e190c029808480530f947b4956b002230d200ac0bb16ea063c058803480272ccc0108015009e449403d8013047e024c00f802902d6046403380c88053032400f803b07ca01ac0aa80a10a1e0262009c07b009e449416586a31666007c363802102a614dc02a8091019213bc36888630f861f9c05286510c9e03ac257806b007600a416286e30a2a0d1c14a83330026076a052c015012502461658645019213bc1f286a30d8e44e4431885b20522024417860d0c221a34347823b1fc60b6c09d81f105520bfa02ac07b002a0b2c599801f004205ac08c80910d8e01542778ec8812315a435180b7047612bc0528090816f4bfc27684af01b90246351809101ba1abc276904680f700540279125007a065403d88830e0e06bc0d8855102f6022406382450601013e00a8143009e00f40ca807b01762dd4058c1a70352) (q (ReplayFast.packedGroup 6 0x1400b400d8012009444c80030236009c00682331c6a001413d81d11391004604b80038012000c012898113a626c44e28293134e391427c806c801f06540c7803d0376036c014400b8c82396c746856d18aa02340288feb00be00cc0db91ae800300440004003805a000c34b800b064a4c8a001c3250006126402f400b80020b8c06f802e800f001c11982550236047c15c801d004e00840068e28800f008c003800501c9001e00e8027023608cc003825500620014000802b16f601bc3a981390242004471a80e7039a078400d800b219a126c1ae921326b2007a000c01d000a116400089bf01ca1222005c009000a002c3dc80050002004400780130069003e00080050022003c005849b019e00549ac8394801f002c0028037013e028c000800b000a00dc008849f013e126c1da80c501860024966811b00ca003c07b9309002b005400c811e806f00040088013006a12549e880010022004c05180348027073400940359f7207547d7401f803e2552018c01f12bd000e9f38002805f2474001402d8df6000a015c01f173d009e00f81d28047007c4c54021803e0b32008c6c10005003600f874c80170014001800d0016073472c400b8bae002c0918e4d002200840288e3d046a047a010c0092311004600f80110ad6449413c82cc8023000c25c801f1cce00440e68e59158e468200cc22b046a3d32006c1bf1ccd001e00f8b408003000c25c801f0006000400384b703a5001e001801f00020094003800d003217c400e802323f60304522822700e100660038f8f001200940bb400d9f1e07347d14007803e000408f800d1f4608dc1178f752196001a006c003003e002400086bb001a0e4c1d6859d1e5e06cc06082848003000c25b8001004200647294001800600040048021004e0164361811f001a0e4c1d695690be2386c7cb8006804f0004004804b004e46fc13a4027800600241d6800d072655a42f8859d023e255c99e400d804a008a000c15300122dec77180211ca600944c08d631f1e011403381cd0946127c7d18e891f4203bc0c281ff0e92403c3ee87430e4e044403082c503960034000802d1bfa0b5c0f992cd1e2a4e3c7ce90e3083e3d7c30483ea8043002400180270042009401586c30daa126c0178f8f113605da017d3590e2900ae00180271f46008424f92cd0d861b5c0e681651f1e03d40554027803e00840138f8f023e00248c8802d0056031405980b505a60172016c003004a17c40bb402b876a00249e840219f2a008435b8027a2361c542c980a6804b00140134023803e073c833401f8402000a00ec4b70005006e0e683608033002411940159e42073478d401383b23f0a007c00f0026039c0e68fb3098e3aea009c0e7039a3eda007cb8d034a0052002c4b90007002408f801d059600ec06484f90d42008c00180930d8a1b443d7800f003207d41708107000a081a007c01b0025000e00989c300060024007801f004a041ca7b823b064a003c165802302c6135c324811d0df1009616586a3001e007c3638023004a00b41f2802b00d100b6007802302c653e409a94f6804b003c018402183aa075a00ec0030037006c007803900120402001c2550402009460692db061e014c01a8009000609c4017808726c63a7c37f8329017a06ac07695990b8e0562001c009040209540128c0d031200840b6811b0006566400e819f005a00dc25a85e90c06387a01bc201224a000c01a92db02da091c2b5931d004d00b612a8201004a062401092db005a09b41878c0d000656640cf82ef01c600240e3402d981a095410080250312449401080032b32067c0c0801d00a6002401a811b02da0b2c00f92db04760c3c19683510e0a2ecc261806b006e00b4020870b03be03a40b7824880070954100802500a6002401a81890042303409d80ff26b2000a01bc16d06a21c140208e1e8007000c0b9403584020c3c96d8255004a303401a93490012046c0ac82f3033e566201ac201061e4b6c122805323720082017c01b25b6091c892802f00ea0832017c1f1001e0b2c102802d81fa041c08981e48043006c0108191005900a60dd95730069008600d82cb001e058c04986c500a6007c0548099005e05cc010839d031a20d44369517005205aa017c2cb001e02a400f86c50c6a002401d8389023d00a60c79358803700fc00d909b049652c41d281f1256e50a4321803702e6003c0b182d3158e58dc079808100be15ccada82cb0086016c0a086c50ef5006e01f92b7049652c43218079001e011c00d802f029e023c0598028808f092c32180631f96012409b4043815e060c106403f806e03f408981730d3e003c0b1871320521fe4165800902ba00ec0a8942e806f0b2c004800f0d46058c04b801f022600ec01b883b10b621b4417800f0152024c84c81712a2e07c41b78fe502d500de04b8020805b004c0788005001e002408d84b5072605342f486031cb9004e1658009007600b4009804f047a1b7401f84ed006e05b201fc18f034200f401a40378212013c00f86c700420a72016c2cb02c600240168053181a0cd4187957b027605b408382f3025a04bcacc80430152043c3368098805b0b2c09480190152047c09981f505c21eac3cc8c5d019100ae06e810b015900760cb9598802b3b0c7e784c71f990046733800b83aa397a004c4b3002a) (ReplayFast.packedGroup 1 0x200740048003004a22640028977000e002c11e4005801200944d88011139a00344d38f07001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37509 : (runProg 6 (evenMask 217) (s37509,get4 s37509 0) p37509).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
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
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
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
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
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
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6669 := (m.poolC false [36, 54] [57] 0 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h4 h28 h30 h56 h64 h76 h84 h90 h91 h93 h94 h102 h107 h108 h120
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u29 := (R u93 Z1447 93)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u89 := (R u121 (R u93 (R u91 Z1274 91) 93) 121)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s37509 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3733,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z887,(R Z4945 u90 90),Z887,Z887⟩,⟨Z1928,(R Z5731 u102 102),Z1928,Z1928⟩,⟨(R (R Z2717 u84 84) u120 120),Z7003,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨Z268,(R Z4002 u76 76),Z268,Z268⟩,⟨(R Z1126 u94 94),(R (R Z5087 u84 84) u90 90),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2157 u44 44),Z5849,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u57 Z2939 57),Z7222,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z436 u89 89),Z4490,(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R Z5266 u102 102),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,⟨(R u126 Z2380 126),(R Z6310 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R u126 Z3302 126),(R Z7502 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z705,(R (R (R (R Z4796 u56 56) u76 76) u90 90) u120 120),Z705,Z705⟩,⟨Z1732,(R (R (R Z5412 u56 56) u90 90) u120 120),Z1732,Z1732⟩,⟨Z2572,Z6646,Z2572,Z2572⟩,⟨Z3501,Z7715,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3775,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z954 91),(R Z5004 u102 102),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u7 Z1993 7),(R (R (R Z5750 u56 56) u102 102) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2757,(R Z7058 u28 28),Z2757,Z2757⟩⟩,⟨⟨(R u7 Z309 7),(R Z4059 u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1163 71),(R (R (R (R Z5145 u56 56) u84 84) u102 102) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u108 (R u107 Z2222 107) 108),(R (R Z5872 u56 56) u120 120),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7310 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z493,(R (R Z4579 u56 56) u120 120),Z493,Z493⟩,⟨(R u93 (R u91 Z1590 91) 93),(R (R Z5295 u56 56) u120 120),(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨Z2430,Z6374,Z2430,Z2430⟩,⟨Z3351,Z7559,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4852 u76 76) u102 102),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1787 u3 3) u43 43),Z5626,(R (R Z1787 u3 3) u43 43),(R (R Z1787 u3 3) u43 43)⟩,⟨Z2602,Z6890,Z2602,Z2602⟩,⟨Z3546,(R Z7760 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3824,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1047 u29 29),(R (R Z5033 u56 56) u120 120),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨Z2031,Z5779,Z2031,Z2031⟩,⟨(R u126 Z2803 126),Z7094,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4172 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1206 u56 56),(R (R (R Z5180 u56 56) u84 84) u120 120),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u108 Z2285 108),Z6079,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u108 Z3117 108),Z7383,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R Z625 u29 29),(R (R Z4711 u56 56) u120 120),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1641,(R (R (R Z5349 u56 56) u90 90) u120 120),Z1641,Z1641⟩,⟨(R Z2478 u64 64),Z6438,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3390,Z7598,Z3390,Z3390⟩⟩,⟨⟨Z787,(R Z4888 u76 76),Z787,Z787⟩,⟨(R u4 Z1825 4),(R Z5661 u102 102),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2646,Z6925,Z2646,Z2646⟩,⟨Z3618,Z7824,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u4 (R Z162 u3 3) 4),Z3876,(R u4 (R Z162 u3 3) 4),(R u4 (R Z162 u3 3) 4)⟩,⟨(R Z1097 u30 30),(R (R Z5057 u84 84) u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z2081 u120 120),(R (R Z5825 u56 56) u120 120),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z2864,Z7155,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z363 71),(R Z4275 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5202 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2342 u125 125),Z6162,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3211,(R Z7447 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z4756 u76 76) u84 84),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u65 Z1694 65),(R (R (R Z5379 u56 56) u90 90) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2504,(R Z6550 u28 28),Z2504,Z2504⟩,⟨Z3451,(R Z7649 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R u1 Z823 1),(R Z4917 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1867 u68 68),Z5703,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2675,Z6971,Z2675,Z2675⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3739,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4950 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1936,(R Z5736 u102 102),Z1936,Z1936⟩,⟨Z2729,Z7017,Z2729,Z2729⟩⟩,⟨⟨Z287,(R Z4011 u76 76),Z287,Z287⟩,⟨(R u7 Z1132 7),(R Z5123 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2162 u44 44),(R (R Z5857 u56 56) u120 120),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u57 Z2943 57),(R Z7252 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z456,(R (R Z4504 u56 56) u120 120),Z456,Z456⟩,⟨(R (R Z1574 u27 27) u29 29),Z5272,(R (R Z1574 u27 27) u29 29),(R (R Z1574 u27 27) u29 29)⟩,⟨(R u126 Z2393 126),Z6322,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3317,(R Z7512 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z714 7),(R Z4834 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1741,(R (R (R Z5416 u56 56) u90 90) u120 120),Z1741,Z1741⟩,⟨Z2581,Z6669,Z2581,Z2581⟩,⟨Z3512,(R Z7735 u28 28),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3782,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z971,(R (R (R Z5009 u56 56) u102 102) u120 120),Z971,Z971⟩,⟨(R u71 Z2007 71),Z5762,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2766 u125 125),Z7071,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),Z4091,(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨(R u71 Z1171 71),(R Z5151 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 Z2230 107),Z6030,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7337,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R (R Z518 u3 3) u27 27) u43 43),(R (R Z4639 u56 56) u120 120),(R (R (R Z518 u3 3) u27 27) u43 43),(R (R (R Z518 u3 3) u27 27) u43 43)⟩,⟨(R u93 Z1595 93),(R (R Z5300 u56 56) u120 120),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2437,Z6390,Z2437,Z2437⟩,⟨Z3357,Z7572,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4858 u76 76) u102 102),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1791 u3 3) u43 43),(R (R Z5635 u56 56) u120 120),(R (R Z1791 u3 3) u43 43),(R (R Z1791 u3 3) u43 43)⟩,⟨Z2610,Z6894,Z2610,Z2610⟩,⟨Z3566,Z7769,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3858,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1056,(R (R Z5039 u56 56) u120 120),Z1056,Z1056⟩,⟨Z2045,Z5784,Z2045,Z2045⟩,⟨Z2825,(R Z7108 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z334,(R Z4182 u84 84),Z334,Z334⟩,⟨Z1222,(R (R (R Z5184 u56 56) u84 84) u120 120),Z1222,Z1222⟩,⟨Z2316,Z6102,Z2316,Z2316⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7404,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z632,(R (R Z4727 u56 56) u120 120),Z632,Z632⟩,⟨Z1651,(R Z5362 u90 90),Z1651,Z1651⟩,⟨(R u108 Z2486 108),Z6486,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3424,Z7615,Z3424,Z3424⟩⟩,⟨⟨Z799,(R (R (R Z4895 u56 56) u76 76) u120 120),Z799,Z799⟩,⟨(R u4 Z1837 4),(R (R Z5684 u56 56) u120 120),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2655,Z6939,Z2655,Z2655⟩,⟨Z3633,Z7832,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 (R Z166 u3 3) 4),Z3880,(R u4 (R Z166 u3 3) 4),(R u4 (R Z166 u3 3) 4)⟩,⟨Z1103,(R Z5063 u84 84),Z1103,Z1103⟩,⟨(R u57 Z2093 57),(R (R Z5832 u56 56) u120 120),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2869,Z7170,Z2869,Z2869⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4304 u56 56) u90 90) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u91 Z1384 91),(R Z5207 u90 90),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2348,Z6178,Z2348,Z2348⟩,⟨(R Z3234 u64 64),Z7461,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z682,(R (R (R (R Z4765 u56 56) u76 76) u84 84) u120 120),Z682,Z682⟩,⟨(R u65 Z1701 65),(R (R (R Z5394 u56 56) u90 90) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2518 57),(R Z6566 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3456,Z7668,Z3456,Z3456⟩⟩,⟨⟨(R u65 Z849 65),(R Z4926 u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1893,(R Z5710 u102 102),Z1893,Z1893⟩,⟨Z2682,Z6977,Z2682,Z2682⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3754,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z4987,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1949,(R Z5741 u102 102),Z1949,Z1949⟩,⟨Z2743,Z7024,Z2743,Z2743⟩⟩,⟨⟨(R Z296 u102 102),(R Z4023 u76 76),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u7 Z1141 7),(R Z5131 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 Z2173 108),(R (R Z5861 u56 56) u120 120),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u57 Z2947 57),Z7267,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z462,(R Z4530 u102 102),Z462,Z462⟩,⟨(R u93 Z1581 93),Z5285,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2411,Z6342,Z2411,Z2411⟩,⟨Z3322,Z7521,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z722 7),(R Z4839 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1758,(R Z5598 u102 102),Z1758,Z1758⟩,⟨Z2586,Z6702,Z2586,Z2586⟩,⟨Z3524,(R Z7746 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3803,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z982 4),Z5014,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u71 Z2016 71),Z5767,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2771 u125 125),Z7076,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4123 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1182,(R Z5156 u84 84),Z1182,Z1182⟩,⟨(R u108 (R u107 Z2270 107) 108),Z6050,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3071,(R Z7356 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z547,Z4659,Z547,Z547⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5307 u56 56) u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2444 107),Z6406,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3375,(R Z7588 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z770,(R (R (R Z4865 u56 56) u76 76) u120 120),Z770,Z770⟩,⟨(R u107 Z1805 107),Z5642,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2619,Z6899,Z2619,Z2619⟩,⟨Z3606,Z7801,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3862,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1067 93),(R (R Z5044 u56 56) u120 120),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R Z2054 u56 56),Z5788,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z2840,(R Z7130 u28 28),Z2840,Z2840⟩⟩,⟨⟨(R u7 Z338 7),(R Z4211 u102 102),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1232 u120 120),(R (R (R Z5190 u56 56) u84 84) u120 120),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2321,Z6118,Z2321,Z2321⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7418,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z647,(R Z4745 u76 76),Z647,Z647⟩,⟨(R Z1656 u94 94),(R (R Z5367 u90 90) u102 102),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2490,Z6506,Z2490,Z2490⟩,⟨Z3430,Z7630,Z3430,Z3430⟩⟩,⟨⟨(R Z806 u76 76),(R (R (R Z4901 u56 56) u76 76) u120 120),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1847,Z5692,Z1847,Z1847⟩,⟨(R Z2663 u123 123),Z6957,(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨Z3645,Z7848,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3885,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1109,(R (R (R Z5070 u56 56) u84 84) u120 120),Z1109,Z1109⟩,⟨(R u121 Z2119 121),(R (R Z5836 u56 56) u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z2875 u120 120),Z7194,(R Z2875 u120 120),(R Z2875 u120 120)⟩⟩,⟨⟨(R u1 Z392 1),Z4439,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R u91 (R Z1391 u89 89) 91) u123 123),(R (R Z5255 u56 56) u120 120),(R (R u91 (R Z1391 u89 89) 91) u123 123),(R (R u91 (R Z1391 u89 89) 91) u123 123)⟩,⟨(R u62 Z2358 62),Z6198,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R (R Z3258 u123 123) u125 125),Z7481,(R (R Z3258 u123 123) u125 125),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨Z689,(R Z4776 u76 76),Z689,Z689⟩,⟨Z1713,(R (R (R Z5400 u56 56) u90 90) u120 120),Z1713,Z1713⟩,⟨(R u121 Z2542 121),Z6594,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3471,(R Z7690 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z864,Z4932,Z864,Z864⟩,⟨Z1911,(R (R (R Z5714 u56 56) u102 102) u120 120),Z1911,Z1911⟩,⟨Z2694,Z6986,Z2694,Z2694⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3759,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z940 u3 3),Z4995,(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u7 Z1986 7),(R Z5746 u102 102),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2749,Z7042,Z2749,Z2749⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4040 u56 56) u76 76) u120 120),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1148 7),(R (R Z5138 u84 84) u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 (R u107 Z2216 107) 108),Z5868,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R (R (R u121 (R Z2964 u89 89) 121) u123 123) u125 125),Z7285,(R (R (R u121 (R Z2964 u89 89) 121) u123 123) u125 125),(R (R (R u121 (R Z2964 u89 89) 121) u123 123) u125 125)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4551 u102 102),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u91 Z1585 91),Z5290,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2426 u43 43),Z6358,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3331,Z7539,Z3331,Z3331⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4846 u56 56) u76 76) u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1762,(R Z5606 u102 102),Z1762,Z1762⟩,⟨Z2593,Z6886,Z2593,Z2593⟩,⟨Z3531,(R Z7752 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3809,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z992 u28 28),Z5019,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u71 Z2022 71),Z5773,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 Z2781 62),Z7082,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4147 u84 84) u102 102),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1193,(R (R (R Z5175 u56 56) u84 84) u120 120),Z1193,Z1193⟩,⟨(R u108 (R u107 Z2276 107) 108),Z6059,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z7370,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z4683 u56 56) u120 120),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1637,(R (R Z5311 u56 56) u120 120),Z1637,Z1637⟩,⟨Z2463,Z6414,Z2463,Z2463⟩,⟨Z3384,(R Z7592 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z779,(R (R (R Z4880 u56 56) u76 76) u120 120),Z779,Z779⟩,⟨Z1819,(R (R Z5651 u56 56) u120 120),Z1819,Z1819⟩,⟨Z2640,Z6911,Z2640,Z2640⟩,⟨Z3613,Z7810,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3868,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1079,Z5053,Z1079,Z1079⟩,⟨(R (R Z2077 u102 102) u120 120),Z5821,(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,⟨(R Z2849 u56 56),Z7147,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4243 u56 56) u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1245 57),(R (R Z5197 u90 90) u102 102),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2332,Z6142,Z2332,Z2332⟩,⟨(R u126 Z3204 126),Z7428,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z657,(R Z4750 u76 76),Z657,Z657⟩,⟨(R u1 Z1666 1),(R Z5374 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u108 Z2497 108),Z6530,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3445,Z7641,Z3445,Z3445⟩⟩,⟨⟨(R Z810 u76 76),(R Z4909 u84 84),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u108 Z1855 108),Z5696,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2668,Z6965,Z2668,Z2668⟩,Z3656⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z3931 u102 102),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1118,(R (R (R Z5077 u84 84) u90 90) u102 102),Z1118,Z1118⟩,⟨(R u121 Z2126 121),(R (R Z5844 u56 56) u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2934 57),Z7208,(R u57 Z2934 57),(R u57 Z2934 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4470 u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u93 Z1487 93),(R Z5261 u102 102),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u62 Z2365 62),Z6226,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨(R (R Z3263 u123 123) u125 125),Z7496,(R (R Z3263 u123 123) u125 125),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨(R Z701 u94 94),(R Z4782 u76 76),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1723,(R Z5406 u90 90),Z1723,Z1723⟩,⟨(R u121 Z2550 121),Z6618,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3491,Z7698,Z3491,Z3491⟩⟩,⟨⟨Z879,(R Z4940 u90 90),Z879,Z879⟩,⟨(R Z1921 u102 102),(R Z5726 u102 102),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R Z2713 u120 120),(R Z6994 u28 28),(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3735,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z897,(R Z4946 u90 90),Z897,Z897⟩,⟨Z1929,(R Z5732 u102 102),Z1929,Z1929⟩,⟨(R (R Z2718 u84 84) u120 120),Z7009,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨Z269,(R (R Z4006 u76 76) u102 102),Z269,Z269⟩,⟨(R Z1127 u94 94),(R (R Z5116 u84 84) u102 102),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2159 u44 44),(R (R Z5850 u56 56) u120 120),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u57 Z2940 57),Z7241,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z440,Z4494,Z440,Z440⟩,⟨(R (R u93 (R Z1499 u89 89) 93) u125 125),(R Z5267 u102 102),(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R u93 (R Z1499 u89 89) 93) u125 125)⟩,⟨(R u126 Z2384 126),(R Z6311 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u126 Z3303 126),Z7506,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4797 u76 76) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1734,(R Z5413 u90 90),Z1734,Z1734⟩,⟨Z2573,Z6650,Z2573,Z2573⟩,⟨Z3503,Z7716,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3776,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z958 91),(R Z5005 u102 102),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u7 Z1995 7),(R (R (R Z5751 u56 56) u102 102) u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2758,Z7062,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z314 7),Z4071,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1165 71),(R (R Z5146 u84 84) u102 102),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u108 (R u107 Z2224 107) 108),Z5899,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7314,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R (R Z514 u3 3) u27 27),Z4587,(R (R Z514 u3 3) u27 27),(R (R Z514 u3 3) u27 27)⟩,⟨(R u93 (R u91 Z1591 91) 93),Z5296,(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨Z2431,Z6378,Z2431,Z2431⟩,⟨Z3352,Z7564,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4853 u76 76) u102 102),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1788 u3 3),Z5628,(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2605,(R Z6891 u28 28),Z2605,Z2605⟩,⟨Z3547,(R Z7761 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3825,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1049 u29 29),Z5034,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2032,(R (R Z5780 u56 56) u120 120),Z2032,Z2032⟩,⟨(R u126 Z2807 126),(R Z7097 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4176 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1207 u56 56),(R Z5181 u84 84),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u108 (R Z2294 u76 76) 108),Z6081,(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨(R Z3119 u123 123),Z7390,(R Z3119 u123 123),(R Z3119 u123 123)⟩⟩,⟨⟨(R u93 Z628 93),Z4719,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1642,(R Z5351 u90 90),Z1642,Z1642⟩,⟨(R (R Z2480 u44 44) u64 64),Z6442,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3413,Z7605,Z3413,Z3413⟩⟩,⟨⟨Z788,(R Z4890 u76 76),Z788,Z788⟩,⟨(R u4 Z1828 4),(R Z5662 u102 102),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2649,Z6926,Z2649,Z2649⟩,⟨Z3619,Z7825,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u4 (R Z163 u3 3) 4),Z3877,(R u4 (R Z163 u3 3) 4),(R u4 (R Z163 u3 3) 4)⟩,⟨(R Z1098 u30 30),(R Z5060 u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R (R Z2082 u102 102) u120 120),Z5827,(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨Z2865,Z7156,Z2865,Z2865⟩⟩,⟨⟨(R u71 Z364 71),(R Z4283 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u91 Z1372 91),(R Z5204 u90 90),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2344 u125 125),Z6163,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3231,(R Z7448 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R Z678 u30 30),(R (R Z4761 u76 76) u84 84),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u65 Z1695 65),(R Z5380 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2507,(R Z6551 u28 28),Z2507,Z2507⟩,⟨Z3452,(R Z7650 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4918 u56 56) u84 84) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1871,(R (R Z5705 u56 56) u120 120),Z1871,Z1871⟩,⟨Z2676,(R Z6972 u28 28),Z2676,Z2676⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3741,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z913 u84 84),(R Z4951 u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1937,(R Z5737 u102 102),Z1937,Z1937⟩,⟨Z2735,Z7020,Z2735,Z2735⟩⟩,⟨⟨Z290,(R Z4018 u76 76),Z290,Z290⟩,⟨(R u7 Z1135 7),(R (R (R Z5124 u56 56) u84 84) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u108 Z2164 108),Z5858,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u57 Z2944 57),(R Z7255 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z459,(R Z4515 u102 102),Z459,Z459⟩,⟨(R Z1578 u27 27),Z5273,(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R Z2396 u102 102),Z6330,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3318,Z7515,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4835 u56 56) u76 76) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1746,(R Z5417 u90 90),Z1746,Z1746⟩,⟨Z2582,Z6670,Z2582,Z2582⟩,⟨Z3517,(R Z7741 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3783,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z973 4),(R Z5010 u102 102),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u71 Z2010 71),Z5764,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2767 u125 125),(R Z7072 u28 28),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z318 71),Z4095,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1172 71),(R Z5153 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 Z2233 107),Z6031,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u57 Z3019 57),Z7338,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R (R Z519 u3 3) u27 27) u43 43),(R (R Z4640 u56 56) u120 120),(R (R (R Z519 u3 3) u27 27) u43 43),(R (R (R Z519 u3 3) u27 27) u43 43)⟩,⟨(R u91 Z1598 91),Z5301,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u107 Z2438 107),Z6394,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3359,(R Z7578 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z754,(R Z4860 u76 76),Z754,Z754⟩,⟨(R u107 Z1796 107),Z5637,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2611,Z6895,Z2611,Z2611⟩,⟨Z3568,Z7777,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3859,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1058 93),Z5040,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z2048,Z5785,Z2048,Z2048⟩,⟨Z2836,Z7112,Z2836,Z2836⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R Z4187 u84 84),(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨(R Z1229 u84 84),(R Z5186 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2318,Z6110,Z2318,Z2318⟩,⟨(R u62 Z3181 62),Z7409,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u93 Z635 93),(R (R Z4733 u76 76) u84 84),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1652,(R (R Z5363 u90 90) u102 102),Z1652,Z1652⟩,⟨(R u108 Z2487 108),(R Z6494 u28 28),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3425,Z7616,Z3425,Z3425⟩⟩,⟨⟨Z800,(R Z4897 u76 76),Z800,Z800⟩,⟨(R Z1839 u44 44),Z5686,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2658,Z6940,Z2658,Z2658⟩,⟨Z3635,Z7834,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z194,Z3881,Z194,Z194⟩,⟨Z1105,(R Z5066 u84 84),Z1105,Z1105⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5833,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R Z2872 u120 120),Z7181,(R Z2872 u120 120),(R Z2872 u120 120)⟩⟩,⟨⟨(R Z386 u68 68),(R Z4311 u90 90),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u91 (R Z1388 u89 89) 91),Z5241,(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩,⟨(R u62 Z2351 62),Z6182,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R Z3235 u64 64),Z7463,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z683,(R (R Z4768 u76 76) u90 90),Z683,Z683⟩,⟨(R u65 Z1703 65),(R Z5395 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2535 121),Z6570,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3458,Z7673,Z3458,Z3458⟩⟩,⟨⟨(R u65 Z853 65),Z4927,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1894,(R Z5711 u102 102),Z1894,Z1894⟩,⟨Z2686,Z6979,Z2686,Z2686⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3756,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z917,(R (R Z4988 u56 56) u120 120),Z917,Z917⟩,⟨Z1977,(R Z5742 u102 102),Z1977,Z1977⟩,⟨Z2744,Z7025,Z2744,Z2744⟩⟩,⟨⟨(R Z297 u102 102),(R Z4035 u76 76),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u7 Z1143 7),(R Z5132 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u108 Z2175 108),(R (R Z5863 u56 56) u120 120),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u121 Z2951 121),Z7273,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z473,(R Z4531 u102 102),Z473,Z473⟩,⟨(R u93 Z1582 93),Z5286,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2415,Z6346,Z2415,Z2415⟩,⟨Z3323,(R Z7524 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z723 7),(R Z4842 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1759 u102 102),(R Z5602 u102 102),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2589,Z6710,Z2589,Z2589⟩,⟨Z3527,(R Z7747 u28 28),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3805,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z983,Z5015,Z983,Z983⟩,⟨(R u71 Z2018 71),Z5768,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2772,Z7077,Z2772,Z2772⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4127 u84 84) u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1183,(R (R (R Z5169 u56 56) u84 84) u120 120),Z1183,Z1183⟩,⟨(R u108 (R u107 Z2271 107) 108),Z6054,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨(R (R Z3092 u44 44) u64 64),(R Z7357 u28 28),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4663 u56 56) u120 120),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5308,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2446 107),(R Z6409 u28 28),(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3378,(R Z7589 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z771,(R Z4866 u76 76),Z771,Z771⟩,⟨(R u107 Z1808 107),Z5646,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2620,Z6900,Z2620,Z2620⟩,⟨Z3609,Z7803,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3863,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1072,(R (R Z5048 u56 56) u120 120),Z1072,Z1072⟩,⟨(R Z2055 u56 56),Z5817,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z2842,(R Z7132 u28 28),Z2842,Z2842⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),Z4215,(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z5191 u56 56) u84 84) u120 120),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2325,Z6126,Z2325,Z2325⟩,⟨(R u126 Z3200 126),Z7421,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z652,(R Z4747 u76 76),Z652,Z652⟩,⟨(R Z1658 u94 94),(R (R (R (R Z5370 u56 56) u90 90) u102 102) u120 120),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u108 Z2491 108),Z6510,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3433,Z7632,Z3433,Z3433⟩⟩,⟨⟨(R Z807 u76 76),(R (R (R Z4902 u56 56) u76 76) u120 120),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u108 Z1849 108),Z5693,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R Z2664 u123 123),Z6959,(R Z2664 u123 123),(R Z2664 u123 123)⟩,Z3647⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3886,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1112,(R Z5071 u84 84),Z1112,Z1112⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5837,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R Z2876 u120 120),Z7195,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u1 Z398 1),Z4442,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z5257,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R u62 Z2360 62),Z6202,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R (R Z3259 u123 123) u125 125),Z7490,(R (R Z3259 u123 123) u125 125),(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨Z693,(R Z4777 u76 76),Z693,Z693⟩,⟨Z1714,(R Z5402 u90 90),Z1714,Z1714⟩,⟨(R u121 Z2544 121),Z6602,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3472,(R Z7691 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z866,(R (R Z4934 u56 56) u120 120),Z866,Z866⟩,⟨Z1914,(R Z5715 u102 102),Z1914,Z1914⟩,⟨Z2695,Z6987,Z2695,Z2695⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3760,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z941 u3 3) u27 27),Z4998,(R (R Z941 u3 3) u27 27),(R (R Z941 u3 3) u27 27)⟩,⟨(R u7 Z1987 7),(R (R (R Z5747 u56 56) u102 102) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2751,Z7046,Z2751,Z2751⟩⟩,⟨⟨(R u7 Z305 7),(R Z4042 u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1149 7),(R (R Z5141 u84 84) u102 102),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u108 (R u107 Z2217 107) 108),(R (R Z5869 u56 56) u120 120),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z2965,(R Z7297 u28 28),Z2965,Z2965⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4559,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u91 Z1586 91),Z5291,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2427 u43 43),(R Z6362 u28 28),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3333,Z7541,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z739 71),(R Z4847 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1763 u102 102),(R Z5607 u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2596,Z6887,Z2596,Z2596⟩,⟨Z3533,(R Z7753 u28 28),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3818,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1023,Z5020,Z1023,Z1023⟩,⟨(R u71 Z2023 71),Z5775,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 Z2789 62),Z7088,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4162 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1196,(R Z5176 u84 84),Z1196,Z1196⟩,⟨(R u108 Z2279 108),(R Z6062 u28 28),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u108 Z3114 108),Z7372,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z599,Z4691,Z599,Z599⟩,⟨Z1638,(R (R Z5341 u90 90) u102 102),Z1638,Z1638⟩,⟨Z2469,Z6418,Z2469,Z2469⟩,⟨Z3385,(R Z7594 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z780,(R Z4883 u76 76),Z780,Z780⟩,⟨Z1821,(R Z5656 u102 102),Z1821,Z1821⟩,⟨Z2642,Z6912,Z2642,Z2642⟩,⟨Z3614,Z7815,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u4 Z159 4),Z3873,(R u4 Z159 4),(R u4 Z159 4)⟩,⟨Z1082,(R (R Z5054 u56 56) u120 120),Z1082,Z1082⟩,⟨(R Z2078 u102 102),Z5822,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R Z2850 u56 56),Z7149,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4263 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5198 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2334,Z6146,Z2334,Z2334⟩,⟨(R u126 Z3205 126),Z7437,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z663,(R (R Z4751 u76 76) u84 84),Z663,Z663⟩,⟨(R u1 Z1672 1),(R Z5376 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u108 Z2498 108),(R Z6534 u28 28),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3446,(R Z7645 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z811,(R (R Z4910 u84 84) u102 102),Z811,Z811⟩,⟨Z1856,(R (R Z5699 u56 56) u120 120),Z1856,Z1856⟩,⟨Z2669,Z6966,Z2669,Z2669⟩,Z3661⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z3974 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1121,(R (R Z5081 u84 84) u90 90),Z1121,Z1121⟩,⟨(R u121 Z2128 121),Z5846,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2935 57),Z7210,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4472 u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R Z5262 u102 102),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,⟨(R u62 Z2367 62),Z6230,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R u126 Z3291 126),Z7498,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4787 u76 76) u90 90),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1724,(R Z5407 u90 90),Z1724,Z1724⟩,⟨(R u121 Z2551 121),Z6622,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3495,Z7705,Z3495,Z3495⟩⟩,⟨⟨Z882,(R (R Z4941 u90 90) u102 102),Z882,Z882⟩,⟨(R Z1922 u102 102),(R Z5728 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6995 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3737,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z909,(R Z4948 u90 90),Z909,Z909⟩,⟨Z1931,(R Z5734 u102 102),Z1931,Z1931⟩,⟨Z2719,Z7011,Z2719,Z2719⟩⟩,⟨⟨Z270,(R (R Z4007 u76 76) u102 102),Z270,Z270⟩,⟨(R Z1128 u94 94),(R Z5120 u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2160 u44 44),(R (R Z5851 u56 56) u120 120),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u57 Z2941 57),Z7243,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z452,(R (R Z4502 u56 56) u120 120),Z452,Z452⟩,⟨Z1553,Z5269,Z1553,Z1553⟩,⟨(R u126 Z2386 126),Z6314,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R u126 Z3306 126),Z7509,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4798 u76 76) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1735,(R Z5414 u90 90),Z1735,Z1735⟩,⟨Z2576,Z6654,Z2576,Z2576⟩,⟨Z3505,Z7732,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3778,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z961 91),(R Z5006 u102 102),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u7 Z1996 7),(R Z5752 u102 102),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2761,Z7069,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z315 7),(R Z4079 u102 102),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1167 71),(R Z5149 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 Z2226 107),Z5947,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7322 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R Z515 u3 3) u43 43),Z4623,(R (R Z515 u3 3) u43 43),(R (R Z515 u3 3) u43 43)⟩,⟨(R u93 (R u91 Z1592 91) 93),Z5297,(R u93 (R u91 Z1592 91) 93),(R u93 (R u91 Z1592 91) 93)⟩,⟨(R u107 Z2433 107),Z6379,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3353,Z7566,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4855 u76 76) u102 102),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1789 u3 3) u43 43),(R (R Z5629 u56 56) u120 120),(R (R Z1789 u3 3) u43 43),(R (R Z1789 u3 3) u43 43)⟩,⟨Z2607,Z6892,Z2607,Z2607⟩,⟨Z3550,(R Z7766 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3830,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1051 93),Z5036,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z2041,Z5781,Z2041,Z2041⟩,⟨(R u126 Z2816 126),Z7100,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4179 u56 56) u84 84) u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1208 u56 56),(R Z5182 u84 84),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨Z2295,Z6094,Z2295,Z2295⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7398,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z629,(R (R Z4723 u56 56) u120 120),Z629,Z629⟩,⟨Z1649,(R Z5357 u90 90),Z1649,Z1649⟩,⟨Z2482,Z6446,Z2482,Z2482⟩,⟨Z3415,Z7607,Z3415,Z3415⟩⟩,⟨⟨Z794,(R (R (R Z4891 u56 56) u76 76) u120 120),Z794,Z794⟩,⟨(R u4 Z1831 4),(R (R Z5669 u56 56) u120 120),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2651,Z6934,Z2651,Z2651⟩,⟨Z3620,Z7826,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),Z3878,(R u4 (R Z164 u3 3) 4),(R u4 (R Z164 u3 3) 4)⟩,⟨(R Z1101 u30 30),(R Z5061 u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2083,(R (R Z5829 u56 56) u120 120),Z2083,Z2083⟩,⟨Z2866,Z7158,Z2866,Z2866⟩⟩,⟨⟨(R u71 Z368 71),(R Z4291 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u91 Z1373 91),(R (R (R Z5205 u56 56) u90 90) u120 120),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2345 u125 125),Z6166,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R Z3232 u64 64),(R Z7451 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z679,(R (R Z4762 u76 76) u84 84),Z679,Z679⟩,⟨(R u65 Z1698 65),(R Z5381 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2509 57),(R Z6558 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3454,(R Z7651 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u65 Z843 65),(R Z4919 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1879,(R (R Z5706 u56 56) u120 120),Z1879,Z1879⟩,⟨Z2680,Z6975,Z2680,Z2680⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3750,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4980 u102 102),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1945,(R Z5739 u102 102),Z1945,Z1945⟩,⟨Z2740,Z7021,Z2740,Z2740⟩⟩,⟨⟨Z294,(R Z4019 u76 76),Z294,Z294⟩,⟨(R u7 Z1137 7),(R (R Z5127 u84 84) u102 102),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u108 Z2166 108),Z5859,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u57 Z2945 57),Z7258,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z460,(R Z4523 u102 102),Z460,Z460⟩,⟨(R (R Z1579 u27 27) u29 29),(R (R Z5274 u56 56) u120 120),(R (R Z1579 u27 27) u29 29),(R (R Z1579 u27 27) u29 29)⟩,⟨Z2401,Z6331,Z2401,Z2401⟩,⟨Z3319,Z7516,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z719 7),(R Z4837 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1752,Z5594,Z1752,Z1752⟩,⟨Z2584,Z6682,Z2584,Z2584⟩,⟨Z3519,(R Z7742 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3799,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z976 4),(R Z5011 u102 102),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u71 Z2012 71),(R (R Z5765 u56 56) u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2769 u125 125),Z7074,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z319 71),Z4099,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1174 71),(R (R (R Z5154 u56 56) u84 84) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R u107 Z2241 107) u123 123),Z6034,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨(R u57 Z3020 57),Z7347,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u107 (R u91 Z535 91) 107),Z4647,(R u107 (R u91 Z535 91) 107),(R u107 (R u91 Z535 91) 107)⟩,⟨Z1606,Z5302,Z1606,Z1606⟩,⟨(R u107 Z2439 107),Z6398,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3372,Z7581,Z3372,Z3372⟩⟩,⟨⟨Z758,(R Z4862 u76 76),Z758,Z758⟩,⟨Z1797,Z5639,Z1797,Z1797⟩,⟨Z2612,Z6896,Z2612,Z2612⟩,⟨Z3569,Z7780,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3860,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1062,Z5041,Z1062,Z1062⟩,⟨Z2052,(R (R Z5786 u56 56) u120 120),Z2052,Z2052⟩,⟨Z2838,Z7123,Z2838,Z2838⟩⟩,⟨⟨(R u7 Z336 7),(R Z4191 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z5187 u56 56) u84 84) u120 120),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2319,Z6111,Z2319,Z2319⟩,⟨(R u62 Z3182 62),(R Z7413 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u93 Z641 93),(R Z4741 u76 76),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R Z1654 u94 94),(R (R Z5365 u90 90) u102 102),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2488,Z6498,Z2488,Z2488⟩,⟨Z3427,Z7625,Z3427,Z3427⟩⟩,⟨⟨Z804,(R (R (R Z4898 u56 56) u76 76) u120 120),Z804,Z804⟩,⟨Z1845,Z5689,Z1845,Z1845⟩,⟨(R Z2660 u123 123),Z6946,(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3642,Z7835,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3882,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1106,(R Z5067 u84 84),Z1106,Z1106⟩,⟨(R u121 Z2115 121),Z5834,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z2873 u120 120),Z7182,(R Z2873 u120 120),(R Z2873 u120 120)⟩⟩,⟨⟨Z387,Z4422,Z387,Z387⟩,⟨(R (R u91 (R Z1389 u89 89) 91) u123 123),(R (R Z5244 u56 56) u120 120),(R (R u91 (R Z1389 u89 89) 91) u123 123),(R (R u91 (R Z1389 u89 89) 91) u123 123)⟩,⟨(R u62 Z2354 62),Z6190,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3247,Z7469,Z3247,Z3247⟩⟩,⟨⟨Z685,(R Z4771 u76 76),Z685,Z685⟩,⟨(R u65 Z1704 65),(R Z5396 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2538 121),Z6574,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3469,Z7675,Z3469,Z3469⟩⟩,⟨⟨(R u65 Z856 65),Z4929,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1897,(R Z5712 u102 102),Z1897,Z1897⟩,⟨(R Z2689 u56 56),Z6980,(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3757,(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨Z924,Z4990,Z924,Z924⟩,⟨(R u7 Z1981 7),(R (R (R Z5744 u56 56) u102 102) u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2745,Z7026,Z2745,Z2745⟩⟩,⟨⟨(R Z298 u102 102),(R (R (R Z4038 u56 56) u76 76) u120 120),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u7 Z1145 7),(R (R (R Z5135 u56 56) u84 84) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 Z2177 108),(R (R Z5866 u56 56) u120 120),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u121 Z2952 121),Z7275,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z484,(R (R (R Z4542 u56 56) u102 102) u120 120),Z484,Z484⟩,⟨(R u93 Z1583 93),Z5288,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2417,Z6350,Z2417,Z2417⟩,⟨Z3326,(R Z7526 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z725 7),(R Z4843 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1760 u102 102),(R Z5604 u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2590,Z6884,Z2590,Z2590⟩,⟨Z3528,(R Z7749 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z35,Z3806,Z35,Z35⟩,⟨(R u4 Z986 4),Z5017,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u71 Z2019 71),(R (R Z5771 u56 56) u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 Z2777 62),Z7080,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4142 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1184,(R Z5172 u84 84),Z1184,Z1184⟩,⟨(R u108 (R u107 Z2273 107) 108),Z6055,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7360 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u4 Z551 4),Z4666,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5309,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2451,(R Z6410 u28 28),Z2451,Z2451⟩,⟨Z3380,(R Z7590 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z774,(R Z4867 u76 76),Z774,Z774⟩,⟨Z1814,(R (R Z5647 u56 56) u120 120),Z1814,Z1814⟩,⟨Z2623,Z6905,Z2623,Z2623⟩,⟨Z3610,Z7806,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3864,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1076,(R (R Z5051 u56 56) u120 120),Z1076,Z1076⟩,⟨Z2061,Z5819,Z2061,Z2061⟩,⟨Z2843,(R Z7135 u28 28),Z2843,Z2843⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),Z4223,(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5192 u84 84),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2328,(R Z6130 u28 28),Z2328,Z2328⟩,⟨(R u126 Z3201 126),(R Z7424 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z653,(R (R (R Z4748 u56 56) u76 76) u120 120),Z653,Z653⟩,⟨Z1659,(R (R Z5371 u90 90) u102 102),Z1659,Z1659⟩,⟨(R u108 Z2493 108),Z6514,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3441,(R Z7633 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z808,(R Z4903 u76 76),Z808,Z808⟩,⟨Z1850,Z5694,Z1850,Z1850⟩,⟨(R Z2665 u123 123),(R Z6961 u28 28),(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3649⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z3895 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1114,(R Z5072 u84 84),Z1114,Z1114⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5839,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z2877,Z7197,Z2877,Z2877⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4459 u56 56) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1427 91),(R Z5258 u102 102),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u62 Z2362 62),Z6206,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R (R Z3260 u123 123) u125 125),(R Z7491 u28 28),(R (R Z3260 u123 123) u125 125),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨Z696,(R Z4778 u76 76),Z696,Z696⟩,⟨Z1718,(R Z5404 u90 90),Z1718,Z1718⟩,⟨(R u121 Z2547 121),Z6606,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3475,(R Z7692 u28 28),Z3475,Z3475⟩⟩,⟨⟨Z875,Z4935,Z875,Z875⟩,⟨(R Z1919 u102 102),(R Z5716 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2700,Z6990,Z2700,Z2700⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3762,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z942 u3 3) u27 27),(R (R Z4999 u56 56) u120 120),(R (R Z942 u3 3) u27 27),(R (R Z942 u3 3) u27 27)⟩,⟨(R u7 Z1990 7),(R Z5748 u102 102),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2752,Z7048,Z2752,Z2752⟩⟩,⟨⟨(R u7 Z306 7),(R Z4046 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1158 71),(R (R Z5142 u84 84) u102 102),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u108 (R u107 Z2219 107) 108),(R (R Z5870 u56 56) u120 120),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7300,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4563,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1588,Z5292,Z1588,Z1588⟩,⟨(R u107 Z2428 107),Z6366,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3337,Z7547,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z740 71),(R Z4848 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1764 u102 102),Z5611,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2598,Z6888,Z2598,Z2598⟩,⟨Z3534,(R Z7754 u28 28),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3821,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1044 u29 29),Z5029,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2024,(R (R Z5776 u56 56) u120 120),Z2024,Z2024⟩,⟨(R u62 Z2790 62),Z7090,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4163 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1203,(R Z5178 u84 84),Z1203,Z1203⟩,⟨(R u108 Z2280 108),Z6066,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3115,Z7375,Z3115,Z3115⟩⟩,⟨⟨(R Z620 u29 29),(R (R Z4699 u56 56) u120 120),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1639,(R Z5344 u90 90),Z1639,Z1639⟩,⟨(R (R Z2475 u44 44) u64 64),Z6422,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3386,(R Z7595 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z782,(R Z4885 u76 76),Z782,Z782⟩,⟨(R u4 Z1822 4),(R Z5657 u102 102),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2643,Z6920,Z2643,Z2643⟩,⟨Z3615,Z7818,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u4 Z160 4),Z3874,(R u4 Z160 4),(R u4 Z160 4)⟩,⟨Z1088,(R (R Z5055 u56 56) u120 120),Z1088,Z1088⟩,⟨(R (R Z2079 u102 102) u120 120),Z5823,(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,⟨Z2862,Z7150,Z2862,Z2862⟩⟩,⟨⟨(R u7 Z344 7),(R Z4266 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5200 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2336,Z6150,Z2336,Z2336⟩,⟨(R u126 Z3207 126),(R Z7445 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z675 u30 30),(R (R (R Z4752 u76 76) u84 84) u90 90),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u65 Z1689 65),(R Z5377 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u108 Z2499 108),(R Z6538 u28 28),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3447,(R Z7646 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u1 Z814 1),(R Z4911 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u108 Z1858 108),Z5701,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2670,Z6969,Z2670,Z2670⟩,Z3663⟩⟩,⟨⟨⟨Z247,(R (R Z3978 u76 76) u84 84),Z247,Z247⟩,⟨(R Z1123 u94 94),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2136,(R (R Z5847 u56 56) u120 120),Z2136,Z2136⟩,⟨(R u57 Z2936 57),(R Z7217 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4474,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R Z5264 u102 102),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,⟨(R u62 Z2368 62),Z6294,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨(R u126 Z3293 126),Z7499,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4793 u76 76) u90 90),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1726,(R (R (R Z5409 u56 56) u90 90) u120 120),Z1726,Z1726⟩,⟨Z2556,Z6626,Z2556,Z2556⟩,⟨Z3498,Z7707,Z3498,Z3498⟩⟩,⟨⟨Z884,(R Z4942 u90 90),Z884,Z884⟩,⟨Z1923,(R (R (R Z5729 u56 56) u102 102) u120 120),Z1923,Z1923⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6996 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3738,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z4949 u56 56) u90 90) u120 120),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1935,(R (R (R Z5735 u56 56) u102 102) u120 120),Z1935,Z1935⟩,⟨Z2723,Z7016,Z2723,Z2723⟩⟩,⟨⟨Z284,(R Z4010 u76 76),Z284,Z284⟩,⟨Z1129,(R Z5121 u84 84),Z1129,Z1129⟩,⟨Z2161,(R (R Z5854 u56 56) u120 120),Z2161,Z2161⟩,⟨(R u57 Z2942 57),(R Z7250 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z453,(R (R Z4503 u56 56) u120 120),Z453,Z453⟩,⟨Z1563,Z5271,Z1563,Z1563⟩,⟨(R u126 Z2390 126),Z6318,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R Z3315 u120 120),Z7510,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4830 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1738,(R (R (R Z5415 u56 56) u90 90) u120 120),Z1738,Z1738⟩,⟨Z2579,Z6666,Z2579,Z2579⟩,⟨Z3506,(R Z7734 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3780,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z966 u84 84),(R Z5008 u102 102),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1997 7),Z5761,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2764,Z7070,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z316 7),Z4083,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1169 71),(R Z5150 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 Z2228 107),Z6029,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7326,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R (R Z517 u3 3) u27 27) u43 43),Z4627,(R (R (R Z517 u3 3) u27 27) u43 43),(R (R (R Z517 u3 3) u27 27) u43 43)⟩,⟨(R u93 Z1594 93),Z5299,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2435,Z6382,Z2435,Z2435⟩,⟨Z3355,(R Z7568 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R (R Z4856 u56 56) u76 76) u102 102) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1790 u3 3) u43 43),Z5634,(R (R Z1790 u3 3) u43 43),(R (R Z1790 u3 3) u43 43)⟩,⟨Z2608,Z6893,Z2608,Z2608⟩,⟨Z3564,(R Z7768 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3854,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1054 93),Z5038,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2043,(R (R Z5783 u56 56) u120 120),Z2043,Z2043⟩,⟨(R (R Z2821 u102 102) u120 120),Z7102,(R (R Z2821 u102 102) u120 120),(R (R Z2821 u102 102) u120 120)⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4180 u56 56) u84 84) u120 120),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1210,(R Z5183 u84 84),Z1210,Z1210⟩,⟨Z2310,Z6098,Z2310,Z2310⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7399,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u93 Z631 93),(R (R Z4724 u56 56) u120 120),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1650,(R (R (R Z5360 u56 56) u90 90) u120 120),Z1650,Z1650⟩,⟨(R u108 Z2485 108),Z6450,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3422,Z7613,Z3422,Z3422⟩⟩,⟨⟨Z798,(R Z4893 u76 76),Z798,Z798⟩,⟨(R u4 Z1834 4),Z5670,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2652,(R Z6936 u28 28),Z2652,Z2652⟩,⟨Z3632,Z7830,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u4 (R Z165 u3 3) 4),Z3879,(R u4 (R Z165 u3 3) 4),(R u4 (R Z165 u3 3) 4)⟩,⟨(R Z1102 u30 30),(R (R Z5062 u84 84) u102 102),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u57 Z2089 57),Z5831,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2868,Z7165,Z2868,Z2868⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R Z4303 u56 56) u90 90) u120 120),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u91 Z1375 91),(R Z5206 u90 90),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2346 u125 125),Z6174,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨(R Z3233 u64 64),Z7454,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z680,(R (R Z4764 u76 76) u84 84),Z680,Z680⟩,⟨(R u65 Z1700 65),(R Z5393 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2512 57),(R Z6562 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3455,Z7660,Z3455,Z3455⟩⟩,⟨⟨(R u65 Z847 65),Z4925,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1885,(R Z5709 u102 102),Z1885,Z1885⟩,⟨Z2681,Z6976,Z2681,Z2681⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3753,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z915 u90 90),Z4981,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1948,(R (R (R Z5740 u56 56) u102 102) u120 120),Z1948,Z1948⟩,⟨Z2741,Z7022,Z2741,Z2741⟩⟩,⟨⟨(R Z295 u102 102),(R Z4022 u76 76),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u7 Z1139 7),(R Z5128 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2171,(R (R Z5860 u56 56) u120 120),Z2171,Z2171⟩,⟨(R u57 Z2946 57),Z7265,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z461,(R Z4527 u102 102),Z461,Z461⟩,⟨(R u93 (R u91 Z1580 91) 93),Z5276,(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨Z2404,Z6338,Z2404,Z2404⟩,⟨Z3321,Z7520,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4838 u76 76) u102 102),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1754,(R (R Z5595 u56 56) u120 120),Z1754,Z1754⟩,⟨Z2585,Z6686,Z2585,Z2585⟩,⟨Z3521,(R Z7743 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3801,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z980 4),Z5013,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u71 Z2013 71),Z5766,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2770 u125 125),Z7075,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4111 u56 56) u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1175 71),(R Z5155 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 (R u107 Z2269 107) 108),Z6046,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨(R u57 Z3029 57),(R Z7355 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u107 (R u91 Z538 91) 107),Z4651,(R u107 (R u91 Z538 91) 107),(R u107 (R u91 Z538 91) 107)⟩,⟨Z1614,(R (R Z5304 u56 56) u120 120),Z1614,Z1614⟩,⟨(R u107 Z2440 107),Z6402,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3373,Z7586,Z3373,Z3373⟩⟩,⟨⟨Z765,(R Z4864 u76 76),Z765,Z765⟩,⟨(R u107 Z1799 107),(R (R Z5640 u56 56) u120 120),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2613,Z6898,Z2613,Z2613⟩,⟨Z3570,Z7798,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3861,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1064 93),Z5043,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R Z2053 u56 56),(R (R Z5787 u56 56) u120 120),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z2839,(R Z7129 u28 28),Z2839,Z2839⟩⟩,⟨⟨(R u7 Z337 7),Z4207,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5188 u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2320,Z6114,Z2320,Z2320⟩,⟨(R u62 Z3191 62),Z7416,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u93 Z644 93),(R Z4743 u76 76),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R Z1655 u94 94),(R (R Z5366 u90 90) u102 102),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2489,Z6502,Z2489,Z2489⟩,⟨Z3428,Z7626,Z3428,Z3428⟩⟩,⟨⟨(R Z805 u76 76),(R Z4900 u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u108 Z1846 108),(R (R Z5690 u56 56) u120 120),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R Z2661 u123 123),Z6947,(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3644,Z7846,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3883,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1108,(R Z5069 u84 84),Z1108,Z1108⟩,⟨(R u121 Z2117 121),(R (R Z5835 u56 56) u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z2874 u120 120),Z7191,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u1 Z389 1),Z4431,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R u91 (R Z1390 u89 89) 91) u123 123),(R Z5247 u102 102),(R (R u91 (R Z1390 u89 89) 91) u123 123),(R (R u91 (R Z1390 u89 89) 91) u123 123)⟩,⟨(R u62 Z2356 62),(R Z6194 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3257,Z7472,Z3257,Z3257⟩⟩,⟨⟨Z687,(R (R Z4773 u76 76) u102 102),Z687,Z687⟩,⟨Z1712,(R Z5397 u90 90),Z1712,Z1712⟩,⟨(R u121 Z2541 121),Z6582,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3470,(R Z7689 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R Z859 u89 89),Z4930,(R Z859 u89 89),(R Z859 u89 89)⟩,⟨Z1909,(R Z5713 u102 102),Z1909,Z1909⟩,⟨(R Z2691 u56 56),Z6985,(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3758,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z938 u3 3) u27 27),(R Z4991 u102 102),(R (R Z938 u3 3) u27 27),(R (R Z938 u3 3) u27 27)⟩,⟨(R u7 Z1984 7),(R Z5745 u102 102),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2746,Z7036,Z2746,Z2746⟩⟩,⟨⟨(R u7 Z302 7),(R (R (R Z4039 u56 56) u76 76) u120 120),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1146 7),(R Z5136 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2187,(R (R Z5867 u56 56) u120 120),Z2187,Z2187⟩,⟨(R u121 Z2961 121),Z7276,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z4543 u56 56) u102 102) u120 120),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u91 Z1584 91),(R (R Z5289 u56 56) u120 120),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2423 u43 43),Z6354,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3328,(R Z7529 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z733 71),(R Z4845 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1761 u102 102),(R (R (R Z5605 u56 56) u102 102) u120 120),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2592,Z6885,Z2592,Z2592⟩,⟨Z3530,(R Z7751 u28 28),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3808,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z989 4),(R (R Z5018 u56 56) u120 120),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u71 Z2021 71),Z5772,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 Z2780 62),Z7081,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4146 u84 84) u102 102),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1187,(R Z5174 u84 84),Z1187,Z1187⟩,⟨(R u108 (R u107 Z2274 107) 108),Z6058,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z7365,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u4 Z557 4),Z4671,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5310 u56 56) u120 120),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2454,(R Z6411 u28 28),Z2454,Z2454⟩,⟨Z3382,(R Z7591 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z777,(R Z4879 u76 76),Z777,Z777⟩,⟨Z1818,(R (R Z5650 u56 56) u120 120),Z1818,Z1818⟩,⟨Z2632,Z6910,Z2632,Z2632⟩,⟨Z3611,Z7809,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3866,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1077,Z5052,Z1077,Z1077⟩,⟨Z2074,(R (R Z5820 u56 56) u120 120),Z2074,Z2074⟩,⟨(R Z2848 u56 56),Z7145,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),Z4227,(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨(R u57 Z1244 57),(R Z5195 u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2330,Z6134,Z2330,Z2330⟩,⟨(R u126 Z3202 126),Z7427,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z654,(R Z4749 u76 76),Z654,Z654⟩,⟨(R u1 Z1663 1),(R (R Z5372 u90 90) u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2495,Z6526,Z2495,Z2495⟩,⟨Z3443,Z7636,Z3443,Z3443⟩⟩,⟨⟨(R Z809 u76 76),(R Z4908 u84 84),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u108 Z1852 108),(R (R Z5695 u56 56) u120 120),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2666,Z6964,Z2666,Z2666⟩,Z3651⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z3903 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1115,(R (R Z5075 u84 84) u90 90),Z1115,Z1115⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R Z5840 u56 56) u120 120),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u57 Z2933 57),Z7200,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4467,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5260 u102 102),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u62 Z2364 62),Z6214,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R Z3261 u125 125),Z7494,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R Z699 u94 94),(R (R (R Z4781 u56 56) u76 76) u120 120),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1720,(R (R (R Z5405 u56 56) u90 90) u120 120),Z1720,Z1720⟩,⟨(R u121 Z2548 121),Z6610,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3489,(R Z7695 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z877,Z4936,Z877,Z877⟩,⟨(R Z1920 u102 102),(R Z5725 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2706,(R Z6993 u28 28),Z2706,Z2706⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3763,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z943 u3 3) u27 27),(R Z5002 u102 102),(R (R Z943 u3 3) u27 27),(R (R Z943 u3 3) u27 27)⟩,⟨(R u7 Z1992 7),(R Z5749 u102 102),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2755,Z7051,Z2755,Z2755⟩⟩,⟨⟨(R u7 Z308 7),Z4055,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1161 71),(R (R Z5144 u84 84) u102 102),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u108 (R u107 Z2220 107) 108),Z5871,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7308,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4567,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1589,Z5294,Z1589,Z1589⟩,⟨Z2429,Z6370,Z2429,Z2429⟩,⟨Z3341,Z7550,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4849 u76 76) u102 102),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1765,(R (R Z5614 u56 56) u120 120),Z1765,Z1765⟩,⟨Z2599,Z6889,Z2599,Z2599⟩,⟨Z3545,(R Z7757 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3823,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1046,Z5032,Z1046,Z1046⟩,⟨Z2030,Z5777,Z2030,Z2030⟩,⟨(R u62 Z2792 62),Z7093,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4167 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1205 u56 56),(R Z5179 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u108 Z2282 108),Z6074,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨(R u108 Z3116 108),Z7378,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z621,(R (R Z4700 u56 56) u120 120),Z621,Z621⟩,⟨Z1640,(R Z5346 u90 90),Z1640,Z1640⟩,⟨(R (R Z2477 u44 44) u64 64),Z6430,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3388,(R Z7596 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z783,(R (R (R Z4886 u56 56) u76 76) u120 120),Z783,Z783⟩,⟨Z1824,(R (R (R Z5660 u56 56) u102 102) u120 120),Z1824,Z1824⟩,⟨Z2645,(R Z6922 u28 28),Z2645,Z2645⟩,⟨Z3616,Z7820,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3875,(R u4 Z161 4),(R u4 Z161 4)⟩,⟨Z1089,Z5056,Z1089,Z1089⟩,⟨(R (R Z2080 u102 102) u120 120),Z5824,(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨Z2863,Z7153,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4271 u90 90) u102 102),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1312 u28 28),(R Z5201 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2339,Z6158,Z2339,Z2339⟩,⟨(R u126 (R (R Z3210 u94 94) u125 125) 126),(R Z7446 u28 28),(R u126 (R (R Z3210 u94 94) u125 125) 126),(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩⟩,⟨⟨(R Z676 u30 30),(R (R Z4755 u76 76) u84 84),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u65 Z1692 65),(R Z5378 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2500,(R Z6542 u28 28),Z2500,Z2500⟩,⟨Z3449,(R Z7647 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u1 Z817 1),(R Z4914 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u108 Z1861 108),(R (R Z5702 u56 56) u120 120),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2674,Z6970,Z2674,Z2674⟩,Z3665⟩⟩,⟨⟨⟨Z267,(R (R Z3979 u76 76) u84 84),Z267,Z267⟩,⟨(R Z1124 u94 94),(R (R Z5086 u84 84) u90 90),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2154,Z5848,Z2154,Z2154⟩,⟨(R u57 Z2938 57),Z7220,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4486,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R Z5265 u56 56) u102 102) u120 120),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u126 Z2377 126),Z6298,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u126 Z3294 126),Z7500,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z4795 u76 76) u90 90),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1729,(R Z5410 u90 90),Z1729,Z1729⟩,⟨Z2560,Z6634,Z2560,Z2560⟩,⟨Z3500,Z7713,Z3500,Z3500⟩⟩,⟨⟨Z885,(R Z4944 u90 90),Z885,Z885⟩,⟨Z1925,(R Z5730 u102 102),Z1925,Z1925⟩,⟨(R Z2716 u84 84),(R Z6999 u28 28),(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3715⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37509 ok37509)
