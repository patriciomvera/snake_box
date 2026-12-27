import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s26092 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 85764859985931) (lf 155653) (lf 155653)) (node (lf 55528894341157) (lf 1026922976333217844) (lf 55528894341157) (lf 55528894341157)) (node (lf 7449731147) (lf 828753600296828940) (lf 7449731147) (lf 7449731147)) (lf 1144045712696787118)) (node (node (lf 918820095354028164) (lf 14228217940) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 16040468655) (lf 1026922976333447226) (lf 16040468655) (lf 16040468655)) (node (lf 6510288981) (lf 7305658333195195957270) (lf 6510288981) (lf 6510288981)) (lf 2105565)) (node (node (lf 14295408787) (lf 1026906483659030556) (lf 14295408787) (lf 14295408787)) (node (lf 105015911211163) (lf 9150593983432754987092) (lf 105015911211163) (lf 105015911211163)) (node (lf 141302345490641) (lf 8560181050895361425440) (lf 141302345490641) (lf 141302345490641)) (lf 3326231)) (node (node (lf 8117414155484147122316) (lf 15301640232) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 55531042086981) (lf 1103509461450686476) (lf 55531042086981) (lf 55531042086981)) (node (lf 1908841) (lf 972878686393663536) (lf 1908841) (lf 1908841)) (lf 3490125))) (node (node (node (lf 1335431) (lf 123151745089547) (lf 1335431) (lf 1335431)) (node (lf 26940786663461) (lf 116554004594740) (lf 26940786663461) (lf 26940786663461)) (node (lf 6510223437) (lf 7305766414088694906892) (lf 6510223437) (lf 6510223437)) (lf 2007251)) (node (node (lf 1302663) (lf 15301959780) (lf 1302663) (lf 1302663)) (node (lf 105564995960976) (lf 112163071557696) (lf 105564995960976) (lf 105564995960976)) (node (lf 122060556353690) (lf 8781695096670051434518) (lf 122060556353690) (lf 122060556353690)) (lf 141304358887647)) (node (node (lf 14563860629) (lf 136349911810076) (lf 14563860629) (lf 14563860629)) (node (lf 11732696719620923932718) (lf 1053965465221333078) (lf 11732696719620923932718) (lf 11732696719620923932718)) (node (lf 7181475939) (lf 8560081973902582349860) (lf 7181475939) (lf 7181475939)) (lf 3309863)) (node (node (lf 10671579287) (lf 139646432870444) (lf 10671579287) (lf 10671579287)) (node (lf 860231) (lf 134701986119728) (lf 860231) (lf 860231)) (node (lf 16644907238) (lf 104465953226814) (lf 16644907238) (lf 16644907238)) (lf 3440993))) (node (node (node (lf 2483200005) (lf 1138732) (lf 2483200005) (lf 2483200005)) (node (lf 129205167022243) (lf 1053965465221333044) (lf 129205167022243) (lf 129205167022243)) (node (lf 1728659) (lf 7305631310497920057364) (lf 1728659) (lf 1728659)) (lf 2023543)) (node (node (lf 5436088337) (lf 10469310492) (lf 5436088337) (lf 5436088337)) (node (lf 12416606375) (lf 136352327729216) (lf 12416606375) (lf 12416606375)) (node (lf 15101305037) (lf 7453340374375221149722) (lf 15101305037) (lf 15101305037)) (lf 17248821441)) (node (node (lf 102815008792731) (lf 123151745187880) (lf 102815008792731) (lf 102815008792731)) (node (lf 9371810785588751483038) (lf 8634103170363527299168) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 107598678058756990325784612) (lf 8560081975002093977638) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3506485)) (node (node (lf 123705863954589) (lf 13690830892) (lf 123705863954589) (lf 123705863954589)) (node (lf 15772262603) (lf 5534689831825006821388) (lf 15772262603) (lf 15772262603)) (node (lf 131407411765419) (lf 936859785516154954) (lf 131407411765419) (lf 131407411765419)) (lf 3285391))) (node (node (node (lf 614411) (lf 12482723851) (lf 614411) (lf 614411)) (node (lf 11068532859376786292748) (lf 8265006138411358617658) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1098999269854716052) (lf 936830091722784788) (lf 1098999269854716052) (lf 1098999269854716052)) (lf 1693419988264583256)) (node (node (lf 14161191059) (lf 1144000075715215388) (lf 14161191059) (lf 14161191059)) (node (lf 1107989974287171734) (lf 125358016593996) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 140202833862863) (lf 792721499911225376) (lf 140202833862863) (lf 140202833862863)) (lf 3178765)) (node (node (lf 10478164980977407000588) (lf 1026932871938015272) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 9445602263833815416992) (lf 139653278580836) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 131407277777123) (lf 8191246172719034187814) (lf 131407277777123) (lf 131407277777123)) (lf 3506497)) (node (node (lf 2886000675) (lf 1035951066443415596) (lf 2886000675) (lf 2886000675)) (node (lf 130305886871693) (lf 8781316788803793485836) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906676941) (lf 936857579513495620) (lf 15906676941) (lf 15906676941)) (lf 3375485)))) (node (node (node (node (lf 548875) (lf 85767678558219) (lf 548875) (lf 548875)) (node (lf 125355399856260) (lf 954868679756480564) (lf 125355399856260) (lf 125355399856260)) (node (lf 14027448523) (lf 7453250294686092181516) (lf 14027448523) (lf 14027448523)) (lf 974947)) (node (node (lf 253963) (lf 125351037157387) (lf 253963) (lf 253963)) (node (lf 12819226791) (lf 123157785346106) (lf 12819226791) (lf 12819226791)) (node (lf 15101272277) (lf 101165136642070) (lf 15101272277) (lf 15101272277)) (lf 2007229)) (node (node (lf 14295408773) (lf 8412724189696705167388) (lf 14295408773) (lf 14295408773)) (node (lf 855787295844155546) (lf 125358553464916) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 123709890896033) (lf 6494001601647080685604) (lf 123709890896033) (lf 123709890896033)) (lf 3391773)) (node (node (lf 4228128799) (lf 15704342568) (lf 4228128799) (lf 4228128799)) (node (lf 5839118407) (lf 1103473179177041956) (lf 5839118407) (lf 5839118407)) (node (lf 8121032807) (lf 891809487940780080) (lf 8121032807) (lf 8121032807)) (lf 3473749))) (node (node (node (lf 1335443) (lf 136348502523944) (lf 1335443) (lf 1335443)) (node (lf 3288670245) (lf 1053958868151468084) (lf 3288670245) (lf 3288670245)) (node (lf 123159329751244) (lf 7969885229540465754124) (lf 123159329751244) (lf 123159329751244)) (lf 2023603)) (node (node (lf 1695903) (lf 15704612970) (lf 1695903) (lf 1695903)) (node (lf 3557187603) (lf 8634031095177303195712) (lf 3557187603) (lf 3557187603)) (node (lf 1810525) (lf 7453205266386399789082) (lf 1810525) (lf 1810525)) (lf 140204310257855)) (node (node (lf 12416458901) (lf 102258474057768) (lf 12416458901) (lf 12416458901)) (node (lf 140200686117051) (lf 1053967664244621398) (lf 140200686117051) (lf 140200686117051)) (node (lf 15369789635) (lf 909828290805055524) (lf 15369789635) (lf 15369789635)) (lf 3195179)) (node (node (lf 14966579351) (lf 1144016568389681196) (lf 14966579351) (lf 14966579351)) (node (lf 729169) (lf 134705745166440) (lf 729169) (lf 729169)) (node (lf 61030211084331) (lf 111063023042628) (lf 61030211084331) (lf 61030211084331)) (lf 3424613))) (node (node (node (lf 11074183301) (lf 116557561364532) (lf 11074183301) (lf 11074183301)) (node (lf 1053944578863022218) (lf 1035953265466703924) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 51133264076869) (lf 6493992585651732906004) (lf 51133264076869) (lf 51133264076869)) (lf 8523800679)) (node (node (lf 14026940557) (lf 85767678689308) (lf 14026940557) (lf 14026940557)) (node (lf 12416508055) (lf 8634031101774372962380) (lf 12416508055) (lf 12416508055)) (node (lf 14832738461) (lf 7969903251635556663322) (lf 14832738461) (lf 14832738461)) (lf 3227907)) (node (node (lf 12550643867) (lf 954865381221548072) (lf 12550643867) (lf 12550643867)) (node (lf 175926223028256) (lf 8634112177562782056544) (lf 175926223028256) (lf 175926223028256)) (node (lf 130307766132901) (lf 909828290939273254) (lf 130307766132901) (lf 130307766132901)) (lf 3440955)) (node (node (lf 12953329821) (lf 1026937269984591916) (lf 12953329821) (lf 12953329821)) (node (lf 8634004080183119200394) (lf 6124985642184786214924) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1071986469458493610) (lf 1044949475108126800) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3391859))) (node (node (node (lf 1663115) (lf 954875276826345483) (lf 1663115) (lf 1663115)) (node (lf 3288719399) (lf 8633995063081749282874) (lf 3288719399) (lf 3288719399)) (node (lf 52232641372183) (lf 8560181044298291658772) (lf 52232641372183) (lf 52232641372183)) (lf 9445854497302812360888)) (node (node (lf 12013756563) (lf 105563585773596) (lf 12013756563) (lf 12013756563)) (node (lf 2039993) (lf 128656551526476) (lf 2039993) (lf 2039993)) (node (lf 1144037465621381278) (lf 936849888300892192) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3162383)) (node (node (lf 86322065875085) (lf 1008922871206674472) (lf 86322065875085) (lf 86322065875085)) (node (lf 5033746499) (lf 9372063008604333998182) (lf 5033746499) (lf 5033746499)) (node (lf 131407277777095) (lf 8560262118987189125158) (lf 131407277777095) (lf 131407277777095)) (lf 3227975)) (node (node (lf 15235063971) (lf 1035953265466703916) (lf 15235063971) (lf 15235063971)) (node (lf 990906280989769868) (lf 675616914483101708) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 13503584176538181550126) (lf 972891874627551300) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3473789)))) (node (node (node (node (lf 9518817198302440800260) (lf 10469212171) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 1324083581899038754) (lf 1116998268757737524) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 13893198023) (lf 7305703363693911605260) (lf 13893198023) (lf 13893198023)) (lf 1007699)) (node (node (lf 1187979) (lf 136348502523990) (lf 1187979) (lf 1187979)) (node (lf 26941189365801) (lf 125356808634426) (lf 26941189365801) (lf 26941189365801)) (node (lf 14967087259) (lf 891795194289618966) (lf 14967087259) (lf 14967087259)) (lf 1153055660864929980)) (node (node (lf 152834129715218) (lf 8634103132980131954716) (lf 152834129715218) (lf 152834129715218)) (node (lf 12685107357) (lf 126458065109076) (lf 12685107357) (lf 12685107357)) (node (lf 9445746397716005191888) (lf 8560036937906308562980) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3178785)) (node (node (lf 6375596059) (lf 105557411659820) (lf 6375596059) (lf 6375596059)) (node (lf 113263053914246) (lf 1103509463061299236) (lf 113263053914246) (lf 113263053914246)) (node (lf 66527500738601) (lf 7674737344151785357360) (lf 66527500738601) (lf 66527500738601)) (lf 3408215))) (node (node (node (lf 1089541) (lf 112155286667275) (lf 1089541) (lf 1089541)) (node (lf 1400875) (lf 123151745466420) (lf 1400875) (lf 1400875)) (node (lf 123159329734800) (lf 675621312529612820) (lf 123159329734800) (lf 123159329734800)) (lf 1108019663920054450)) (node (node (lf 139277) (lf 17046790270) (lf 139277) (lf 139277)) (node (lf 1466515) (lf 8412724209487914467392) (lf 1466515) (lf 1466515)) (node (lf 6241820749) (lf 7453232287984164061210) (lf 6241820749) (lf 6241820749)) (lf 1153061708849987774)) (node (node (lf 101165808402580) (lf 123151745122344) (lf 101165808402580) (lf 101165808402580)) (node (lf 140200686117023) (lf 1144040757645852758) (lf 140200686117023) (lf 140200686117023)) (node (lf 15504007331) (lf 8560145024297365651492) (lf 15504007331) (lf 15504007331)) (lf 3506477)) (node (node (lf 53328528777233) (lf 1026926274868150316) (lf 53328528777233) (lf 53328528777233)) (node (lf 12175202411205714526218) (lf 134705744511044) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 109412288176133265261609002) (lf 127555697705028) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3359079))) (node (node (node (lf 1630343) (lf 1138740) (lf 1630343) (lf 1630343)) (node (lf 24741897609229) (lf 15435874356) (lf 24741897609229) (lf 24741897609229)) (node (lf 102762974726248130400632852) (lf 855785094202769428) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16712130791)) (node (node (lf 936845490254913676) (lf 10469343260) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 12819259543) (lf 13690912844) (lf 12819259543) (lf 12819259543)) (node (lf 53332690001951) (lf 6493992592248802672672) (lf 53332690001951) (lf 53332690001951)) (lf 3449251)) (node (node (lf 1286173) (lf 1116994970222805032) (lf 1286173) (lf 1286173)) (node (lf 106115557171377) (lf 136354475212896) (lf 106115557171377) (lf 106115557171377)) (node (lf 1099008066820260004) (lf 1044936279760633894) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3162431)) (node (node (lf 123708011454621) (lf 1144030862041055276) (lf 123708011454621) (lf 123708011454621)) (node (lf 42336231399437) (lf 7010429357724455305228) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315742821) (lf 1071975470918910040) (lf 7315742821) (lf 7315742821)) (lf 3408249))) (node (node (node (lf 81000833945388945089052676) (lf 13690830859) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4228243499) (lf 8265096210403906191418) (lf 4228243499) (lf 4228243499)) (node (lf 103367511432038939215052822) (lf 6272586621870053474326) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 1007723)) (node (node (lf 46731190509587) (lf 8633995046589074866204) (lf 46731190509587) (lf 46731190509587)) (node (lf 11585104751532957909034) (lf 139651667968076) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 53332689952801) (lf 891800691847757856) (lf 53332689952801) (lf 53332689952801)) (lf 3293455)) (node (node (lf 121506840682645) (lf 1144030862041055272) (lf 121506840682645) (lf 121506840682645)) (node (lf 14161633475) (lf 139654620758136) (lf 14161633475) (lf 14161633475)) (node (lf 131407143526567) (lf 891813892698193962) (lf 131407143526567) (lf 131407143526567)) (lf 3162443)) (node (node (lf 12013887651) (lf 1144039658134208556) (lf 12013887651) (lf 12013887651)) (node (lf 1062970472298815628) (lf 7305604284502109274124) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 131407411994799) (lf 7969930297422576746566) (lf 131407411994799) (lf 131407411994799)) (lf 3383707)))) (node (node (node (node (lf 1335429) (lf 105557411561483) (lf 1335429) (lf 1335429)) (node (lf 11745419427) (lf 1035940071326974004) (lf 11745419427) (lf 11745419427)) (node (lf 16040714439) (lf 909828289194442764) (lf 16040714439) (lf 16040714439)) (lf 679987)) (node (node (lf 1695889) (lf 15033524320) (lf 1695889) (lf 1695889)) (node (lf 105564995960976) (lf 9371999934020294885434) (lf 105564995960976) (lf 105564995960976)) (node (lf 14967005339) (lf 7674737329858134196246) (lf 14967005339) (lf 14967005339)) (lf 14093884496544902529086)) (node (node (lf 1237139) (lf 126454307012636) (lf 1237139) (lf 1237139)) (node (lf 69823350956091) (lf 136353669906516) (lf 69823350956091) (lf 69823350956091)) (node (lf 9445746397715736690848) (lf 828759099465662500) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3162407)) (node (node (lf 10805829787) (lf 123151745187884) (lf 10805829787) (lf 10805829787)) (node (lf 5436399685) (lf 1103509463195516966) (lf 5436399685) (lf 5436399685)) (node (lf 136355080093924) (lf 7969930285327948841008) (lf 136355080093924) (lf 136355080093924)) (lf 3318163))) (node (node (node (lf 565253) (lf 125353386082348) (lf 565253) (lf 565253)) (node (lf 90068884478223274941366282) (lf 704564) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1745107) (lf 7453178241490100633620) (lf 1745107) (lf 1745107)) (lf 958517)) (node (node (lf 270353) (lf 954848888546983964) (lf 270353) (lf 270353)) (node (lf 1387172460461703188) (lf 125357211287616) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1810645) (lf 7453277323980437848090) (lf 1810645) (lf 1810645)) (lf 17249067233)) (node (node (lf 118759605141652) (lf 139646432804904) (lf 118759605141652) (lf 118759605141652)) (node (lf 140200551866543) (lf 16643981398) (lf 140200551866543) (lf 140200551866543)) (node (lf 59930430971941) (lf 8781695104366632828964) (lf 59930430971941) (lf 59930430971941)) (lf 3375413)) (node (node (lf 10625756950164884652048) (lf 954875276826345516) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 13893214411) (lf 1103509466014089296) (lf 13893214411) (lf 13893214411)) (node (lf 131407546245291) (lf 972886383511928902) (lf 131407546245291) (lf 131407546245291)) (lf 3441003))) (node (node (node (lf 1138699) (lf 954865384912748602) (lf 1138699) (lf 1138699)) (node (lf 59926672416781) (lf 16643981364) (lf 59926672416781) (lf 59926672416781)) (node (lf 119311307530389) (lf 999900282278887444) (lf 119311307530389) (lf 119311307530389)) (lf 2023655)) (node (node (lf 1812127763) (lf 1008892084880834588) (lf 1812127763) (lf 1812127763)) (node (lf 855785096216887446) (lf 123158993305676) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 12913288357382309134366) (lf 828753601639006240) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3211529)) (node (node (lf 18143888187405) (lf 12885426216) (lf 18143888187405) (lf 18143888187405)) (node (lf 9445602264933595545776) (lf 128658162139236) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 61029808136231) (lf 972868784883269670) (lf 61029808136231) (lf 61029808136231)) (lf 3350935)) (node (node (lf 123708011454609) (lf 704556) (lf 123708011454609) (lf 123708011454609)) (node (lf 100344827939107644646129676) (lf 7674512144379207122956) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315693613) (lf 972881979022803006) (lf 7315693613) (lf 7315693613)) (lf 3506553))) (node (node (node (lf 112710479093893) (lf 1008922874092453972) (lf 112710479093893) (lf 112710479093893)) (node (lf 7449600047) (lf 116560715481146) (lf 7449600047) (lf 7449600047)) (node (lf 66526426882133) (lf 6272631657866327261206) (lf 66526426882133) (lf 66526426882133)) (lf 893021)) (node (node (lf 46732801122309) (lf 8412670146501176623132) (lf 46732801122309) (lf 46732801122309)) (node (lf 105016045559979) (lf 14227783764) (lf 105016045559979) (lf 105016045559979)) (node (lf 12986944727638820388896) (lf 1044923081460056096) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3162391)) (node (node (lf 6936696433977169445004) (lf 1026943867054456872) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 55531042021443) (lf 1103478675124649996) (lf 55531042021443) (lf 55531042021443)) (node (lf 9076870068535266394310) (lf 7969885246033140170794) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3293515)) (node (node (lf 29140078338083) (lf 1144042956669141036) (lf 29140078338083) (lf 29140078338083)) (node (lf 6376005711) (lf 7305631306099873546252) (lf 6376005711) (lf 6376005711)) (node (lf 140203773452463) (lf 8781623065464292442182) (lf 140203773452463) (lf 140203773452463)) (lf 3506559))))) (node (node (node (node (node (lf 286725) (lf 918820090991050763) (lf 286725) (lf 286725)) (node (lf 11074289796) (lf 1053944574500094004) (lf 11074289796) (lf 11074289796)) (node (lf 6375989319) (lf 747674508521160716) (lf 6375989319) (lf 6375989319)) (lf 1144045712428351662)) (node (node (lf 253969) (lf 1144030862041055243) (lf 253969) (lf 253969)) (node (lf 11745452199) (lf 12482953274) (lf 11745452199) (lf 11745452199)) (node (lf 66526963769429) (lf 6494019608349008805910) (lf 66526963769429) (lf 66526963769429)) (lf 2105533)) (node (node (lf 117108525670547) (lf 1035913683047989276) (lf 117108525670547) (lf 117108525670547)) (node (lf 102816351084699) (lf 9371954912317672259668) (lf 102816351084699) (lf 102816351084699)) (node (lf 123710025113761) (lf 7969930276531855818784) (lf 123710025113761) (lf 123710025113761)) (lf 3244315)) (node (node (lf 8117414157133615890572) (lf 1117018059967332392) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 55531042021381) (lf 1044912087619141644) (lf 55531042021381) (lf 55531042021381)) (node (lf 66527500755045) (lf 999900284157935664) (lf 66527500755045) (lf 66527500755045)) (lf 3375445))) (node (node (node (lf 1204363) (lf 1105960) (lf 1204363) (lf 1204363)) (node (lf 2751782949) (lf 1008922871206674484) (lf 2751782949) (lf 2751782949)) (node (lf 6510223377) (lf 891789696731480076) (lf 6510223377) (lf 6510223377)) (lf 2007219)) (node (node (lf 1433735) (lf 15435874315) (lf 1433735) (lf 1433735)) (node (lf 12886352016) (lf 954868679890862144) (lf 12886352016) (lf 12886352016)) (node (lf 122060556288154) (lf 6272613645666841002010) (lf 122060556288154) (lf 122060556288154)) (lf 141304358756543)) (node (node (lf 12416458903) (lf 139648446742556) (lf 12416458903) (lf 12416458903)) (node (lf 11732696719620923834398) (lf 15033172054) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 7181492323) (lf 8781442902787499622436) (lf 7181492323) (lf 7181492323)) (lf 3326247)) (node (node (lf 12819095707) (lf 918836583665713196) (lf 12819095707) (lf 12819095707)) (node (lf 663621) (lf 1103496269726875696) (lf 663621) (lf 663621)) (node (lf 16644907236) (lf 891817192172601406) (lf 16644907236) (lf 16644907236)) (lf 3490145))) (node (node (node (lf 4630683653) (lf 102263909990452) (lf 4630683653) (lf 4630683653)) (node (lf 837765199679471754) (lf 15033172020) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1744981) (lf 7453205263087864905748) (lf 1744981) (lf 1744981)) (lf 8523817079)) (node (node (lf 5436219409) (lf 837755296490553372) (lf 5436219409) (lf 5436219409)) (node (lf 12416606359) (lf 139650862661696) (lf 12416606359) (lf 12416606359)) (node (lf 15101304989) (lf 891797393312874522) (lf 15101304989) (lf 15101304989)) (lf 1157564758855778496)) (node (node (lf 10671595675) (lf 426024) (lf 10671595675) (lf 10671595675)) (node (lf 1581121) (lf 125359358771296) (lf 1581121) (lf 1581121)) (node (lf 107598678076771388835266596) (lf 8781442903887011250214) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3522869)) (node (node (lf 12953329823) (lf 1144026463994478636) (lf 12953329823) (lf 12953329823)) (node (lf 13893198019) (lf 5682263784414951669772) (lf 13893198019) (lf 13893198019)) (node (lf 129207851638955) (lf 972888582535184458) (lf 129207851638955) (lf 129207851638955)) (lf 3309935))) (node (node (node (lf 1155211) (lf 12483387450) (lf 1155211) (lf 1155211)) (node (lf 11068532857727317475340) (lf 105565599039546) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 52232775721031) (lf 999880487445495828) (lf 52232775721031) (lf 52232775721031)) (lf 1693419988130267224)) (node (node (lf 10403111059) (lf 8412553052910864777244) (lf 10403111059) (lf 10403111059)) (node (lf 1107989973884518550) (lf 9150611993433217990732) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 140202833862815) (lf 7305703374689027883040) (lf 140202833862815) (lf 140202833862815)) (lf 3195149)) (node (node (lf 10478164982626875768844) (lf 13690830888) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1597507) (lf 128658296356966) (lf 1597507) (lf 1597507)) (node (lf 128108608643271) (lf 8560181054193896308774) (lf 128108608643271) (lf 128108608643271)) (lf 3522881)) (node (node (lf 11208532131) (lf 1053965465221333036) (lf 11208532131) (lf 11208532131)) (node (lf 121510062301325) (lf 6051207673089068548108) (lf 121510062301325) (lf 121510062301325)) (node (lf 130307833233612) (lf 972886377069330500) (lf 130307833233612) (lf 130307833233612)) (lf 3391869)))) (node (node (node (node (lf 286739) (lf 1008892084880637963) (lf 286739) (lf 286739)) (node (lf 125355399856260) (lf 1008911876090232884) (lf 125355399856260) (lf 125355399856260)) (node (lf 14027448519) (lf 828759097855049740) (lf 14027448519) (lf 14027448519)) (lf 974931)) (node (node (lf 647199) (lf 1106006) (lf 647199) (lf 647199)) (node (lf 16040452263) (lf 9150593969139103825978) (lf 16040452263) (lf 16040452263)) (node (lf 16711885013) (lf 891813891356016662) (lf 16711885013) (lf 16711885013)) (lf 1941725)) (node (node (lf 117108525670533) (lf 8634085118581622439964) (lf 117108525670533) (lf 117108525670533)) (node (lf 846779546229620890) (lf 9150611997831264501844) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 141302345441489) (lf 828753601907441700) (lf 141302345441489) (lf 141302345441489)) (lf 3440925)) (node (node (lf 6375612447) (lf 1117021358502264872) (lf 6375612447) (lf 6375612447)) (node (lf 6912925767) (lf 1103478676735262756) (lf 6912925767) (lf 6912925767)) (node (lf 66527500754985) (lf 936845484885573680) (lf 66527500754985) (lf 66527500754985)) (lf 3490133))) (node (node (node (lf 1597587) (lf 139647037456424) (lf 1597587) (lf 1597587)) (node (lf 7046766629) (lf 14227767348) (lf 7046766629) (lf 7046766629)) (node (lf 114912791199888) (lf 8560181039900245147660) (lf 114912791199888) (lf 114912791199888)) (lf 1859795)) (node (node (lf 1695919) (lf 16643981323) (lf 1695919) (lf 1695919)) (node (lf 3959840787) (lf 116561118134336) (lf 3959840787) (lf 3959840787)) (node (lf 6510321749) (lf 7453223280784909303834) (lf 6510321749) (lf 6510321749)) (lf 140203773386943)) (node (node (lf 14563942549) (lf 105557411594280) (lf 14563942549) (lf 14563942549)) (node (lf 12953575583) (lf 15301640278) (lf 12953575583) (lf 12953575583)) (node (lf 15369789603) (lf 936849888569327652) (lf 15369789603) (lf 15369789603)) (lf 3391789)) (node (node (lf 14966841503) (lf 918839882200645676) (lf 14966841503) (lf 14966841503)) (node (lf 860241) (lf 130854232694894) (lf 860241) (lf 860241)) (node (lf 59930564976683) (lf 114361557975108) (lf 59930564976683) (lf 59930564976683)) (lf 3457381))) (node (node (node (lf 90169886736517) (lf 5771788299) (lf 90169886736517) (lf 90169886736517)) (node (lf 8633913991695749628042) (lf 15301640244) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 51133264076821) (lf 7305658332095684329492) (lf 51133264076821) (lf 51133264076821)) (lf 8523800663)) (node (node (lf 11879587985) (lf 1008892084880769052) (lf 11879587985) (lf 11879587985)) (node (lf 16577405095) (lf 116561923440716) (lf 16577405095) (lf 16577405095)) (node (lf 1826911) (lf 8191264180520473935898) (lf 1826911) (lf 1826911)) (lf 3252619)) (node (node (lf 12550660251) (lf 1008908577555300392) (lf 12550660251) (lf 12550660251)) (node (lf 175926222913568) (lf 126458870415456) (lf 175926222913568) (lf 175926222913568)) (node (lf 1099008067021611234) (lf 936849888703545382) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3473723)) (node (node (lf 15100813469) (lf 1035944469373550636) (lf 15100813469) (lf 15100813469)) (node (lf 1679437) (lf 6272559594774731063308) (lf 1679437) (lf 1679437)) (node (lf 1062978719843958954) (lf 1071971072872398928) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3506547))) (node (node (node (lf 1155085) (lf 112155958018059) (lf 1155085) (lf 1155085)) (node (lf 4228259887) (lf 112162668904506) (lf 4228259887) (lf 4228259887)) (node (lf 103367511432038939215151174) (lf 7969930269934786052116) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 9445854497302812229816)) (node (node (lf 14161240211) (lf 7822338307344378200092) (lf 14161240211) (lf 14161240211)) (node (lf 16711688377) (lf 9150639015030982262860) (lf 16711688377) (lf 16711688377)) (node (lf 1843297) (lf 972878685319921696) (lf 1843297) (lf 1843297)) (lf 3211535)) (node (node (lf 103914386186389) (lf 1026937269984591912) (lf 103914386186389) (lf 103914386186389)) (node (lf 13624729795) (lf 136355146301546) (lf 13624729795) (lf 13624729795)) (node (lf 131407277777063) (lf 828759099868315690) (lf 131407277777063) (lf 131407277777063)) (lf 3260743)) (node (node (lf 11476983971) (lf 1053967664244621356) (lf 11476983971) (lf 11476983971)) (node (lf 1062963875027697804) (lf 7453160222693544607756) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 110621361574202983892762670) (lf 999917870841004100) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3506557)))) (node (node (node (node (lf 1106053) (lf 10470121500) (lf 1106053) (lf 1106053)) (node (lf 10847144907794660253730) (lf 954875276826345524) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 14966972619) (lf 7453277316283856453644) (lf 14966972619) (lf 14966972619)) (lf 1007667)) (node (node (lf 1187975) (lf 139646433148939) (lf 1187975) (lf 1187975)) (node (lf 35737416605737) (lf 126456320278586) (lf 35737416605737) (lf 35737416605737)) (node (lf 14832787611) (lf 936831191234412566) (lf 14832787611) (lf 14832787611)) (lf 2089087)) (node (node (lf 1252047977422446610) (lf 125354795368476) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 12953559197) (lf 128657088397396) (lf 12953559197) (lf 12953559197)) (node (lf 8302034753247350751392) (lf 828755800930730020) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3211553)) (node (node (lf 4228112407) (lf 112155286732844) (lf 4228112407) (lf 4228112407)) (node (lf 126457193447558) (lf 1044925281758674980) (lf 126457193447558) (lf 126457193447558)) (node (lf 7047258153) (lf 7969885249331675054128) (lf 7047258153) (lf 7047258153)) (lf 3424599))) (node (node (node (lf 106501) (lf 116557292929068) (lf 106501) (lf 106501)) (node (lf 32438747504683) (lf 125351037157428) (lf 32438747504683) (lf 32438747504683)) (node (lf 1728595) (lf 7305586274501646270484) (lf 1728595) (lf 1728595)) (lf 991349)) (node (node (lf 2214731789) (lf 85764860084252) (lf 2214731789) (lf 2214731789)) (node (lf 12550824099) (lf 8634085138372831739968) (lf 12550824099) (lf 12550824099)) (node (lf 6241820701) (lf 6494019610548032061466) (lf 6241820701) (lf 6241820701)) (lf 1153061708313116862)) (node (node (lf 118757994446996) (lf 125351036813352) (lf 118757994446996) (lf 118757994446996)) (node (lf 12819325103) (lf 15704342614) (lf 12819325103) (lf 12819325103)) (node (lf 15772442819) (lf 7969885242734605287460) (lf 15772442819) (lf 15772442819)) (lf 3522861)) (node (node (lf 53330676293661) (lf 1053947873035026476) (lf 53330676293661) (lf 53330676293661)) (node (lf 99740291179273090748661770) (lf 1103500669249847366) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 109412288176133265261412394) (lf 130854232637508) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3457383))) (node (node (node (lf 335877) (lf 139646432870411) (lf 335877) (lf 335877)) (node (lf 59926403964965) (lf 15704342580) (lf 59926403964965) (lf 59926403964965)) (node (lf 102762974708232082422267924) (lf 101165002424340) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 2040055)) (node (node (lf 1204243) (lf 1144000075715149852) (lf 1204243) (lf 1204243)) (node (lf 12819161239) (lf 1117004865827684428) (lf 12819161239) (lf 12819161239)) (node (lf 69825498701855) (lf 7305649331493499338784) (lf 69825498701855) (lf 69825498701855)) (lf 3514795)) (node (node (lf 18143888236565) (lf 954868679756480552) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115288670369) (lf 139653010145376) (lf 106115288670369) (lf 106115288670369)) (node (lf 1099008067021611172) (lf 1071957877524906022) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3244351)) (node (node (lf 12953329809) (lf 123151745466412) (lf 12953329809) (lf 12953329809)) (node (lf 44535388872717) (lf 666609715228344332) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315742797) (lf 1071978769453793374) (lf 7315742797) (lf 7315742797)) (lf 3424633))) (node (node (node (lf 81000834017446539126980612) (lf 13691347020) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449468971) (lf 8412670162993851039802) (lf 7449468971) (lf 7449468971)) (node (lf 1777753) (lf 693636810550755350) (lf 1777753) (lf 1777753)) (lf 1007675)) (node (node (lf 46732801122323) (lf 112160655638556) (lf 46732801122323) (lf 46732801122323)) (node (lf 11585104751532957909018) (lf 1008922871206690900) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 53332555800609) (lf 936836688792551456) (lf 53332555800609) (lf 53332555800609)) (lf 3326223)) (node (node (lf 103914654638221) (lf 123151745466408) (lf 103914654638221) (lf 103914654638221)) (node (lf 15235375299) (lf 666609718516678668) (lf 15235375299) (lf 15235375299)) (node (lf 135805726941383) (lf 936849888971980842) (lf 135805726941383) (lf 135805726941383)) (lf 3195211)) (node (node (lf 15235113123) (lf 15435874348) (lf 15235113123) (lf 15235113123)) (node (lf 1695823) (lf 7453178237092054122508) (lf 1695823) (lf 1695823)) (node (lf 140203773485263) (lf 8560226107782356140102) (lf 140203773485263) (lf 140203773485263)) (lf 3408255)))) (node (node (node (node (lf 1597573) (lf 116553870016523) (lf 1597573) (lf 1597573)) (node (lf 15503515811) (lf 1053954470104891444) (lf 15503515811) (lf 15503515811)) (node (lf 16040845519) (lf 936849886958714892) (lf 16040845519) (lf 16040845519)) (lf 111830139851395718072385586)) (node (node (lf 1302667) (lf 1117015861950873696) (lf 1302667) (lf 1302667)) (node (lf 12886352046) (lf 136351925076026) (lf 12886352046) (lf 12886352046)) (node (lf 14966939803) (lf 7969885235038023893014) (lf 14966939803) (lf 14966939803)) (lf 14093884496544902398014)) (node (node (lf 1302679) (lf 128653330300956) (lf 1302679) (lf 1302679)) (node (lf 69823350956079) (lf 139652204838996) (lf 69823350956079) (lf 69823350956079)) (node (lf 9445746396616225063072) (lf 7010555471708161441828) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3211559)) (node (node (lf 10805829783) (lf 128649974415404) (lf 10805829783) (lf 10805829783)) (node (lf 581701) (lf 1103509463463952426) (lf 581701) (lf 581701)) (node (lf 136355080093924) (lf 8191327243009885143088) (lf 136355080093924) (lf 136355080093924)) (lf 3342687))) (node (node (node (lf 1409392645) (lf 125351036813323) (lf 1409392645) (lf 1409392645)) (node (lf 90068884532267569981440010) (lf 136347495612468) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14295916739) (lf 8781343814799604269076) (lf 14295916739) (lf 14295916739)) (lf 2040053)) (node (node (lf 401425) (lf 1008892084880736284) (lf 401425) (lf 401425)) (node (lf 11363716796102272647188) (lf 126456722931776) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1810637) (lf 101165405077530) (lf 1810637) (lf 1810637)) (lf 17249067201)) (node (node (lf 1269787) (lf 105557411659816) (lf 1269787) (lf 1269787)) (node (lf 140200551866527) (lf 17046683734) (lf 140200551866527) (lf 140200551866527)) (node (lf 59930162274341) (lf 828759099599880230) (lf 59930162274341) (lf 59930162274341)) (lf 3391797)) (node (node (lf 10625756967207516225552) (lf 1008918473160097836) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 129206509478091) (lf 1103509466550960216) (lf 129206509478091) (lf 129206509478091)) (node (lf 130307900137643) (lf 999907981276201030) (lf 130307900137643) (lf 130307900137643)) (lf 3457387))) (node (node (node (lf 106507) (lf 102260353220619) (lf 106507) (lf 106507)) (node (lf 59926403915789) (lf 17046683700) (lf 59926403915789) (lf 59926403915789)) (node (lf 1098999269854716114) (lf 1071957876316946452) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 2039929)) (node (node (lf 5570224147) (lf 1026906483658752028) (lf 5570224147) (lf 5570224147)) (node (lf 1107989974287270054) (lf 9150593979034708475980) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 15101321423) (lf 747685503637438496) (lf 15101321423) (lf 15101321423)) (lf 3227913)) (node (node (lf 51129237020685) (lf 1116998268757737512) (lf 51129237020685) (lf 51129237020685)) (node (lf 9445602264933595545760) (lf 9150639028225121796196) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 108203214782563847118798918) (lf 999890383050145830) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3375425)) (node (node (lf 8265006124671624773776) (lf 136347495612460) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 121510062301387) (lf 7969660049559096819724) (lf 121510062301387) (lf 121510062301387)) (node (lf 7315497005) (lf 999903577189679166) (lf 7315497005) (lf 7315497005)) (lf 3539321))) (node (node (node (lf 702640716170477700) (lf 1026937269984591883) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11879702699) (lf 9150539925943575281722) (lf 11879702699) (lf 11879702699)) (node (lf 6510288983) (lf 6493992586751244533782) (lf 6510288983) (lf 6510288983)) (lf 1711434936395595868)) (node (node (lf 10182836931262867980292) (lf 116558702215196) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 105016045559963) (lf 1117009263874195540) (lf 105016045559963) (lf 105016045559963)) (node (lf 123710025212113) (lf 7453376406470775062560) (lf 123710025212113) (lf 123710025212113)) (lf 3227927)) (node (node (lf 8117288054694580748428) (lf 1053965465221333032) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 5704884293) (lf 792710508485935116) (lf 5704884293) (lf 5704884293)) (node (lf 9076870068535266394278) (lf 101166881472560) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3342667)) (node (node (lf 29140078370853) (lf 16643981356) (lf 29140078370853) (lf 29140078370853)) (node (lf 7449747535) (lf 7453205258689818394636) (lf 7449747535) (lf 7449747535)) (node (lf 1144045712696983758) (lf 8781695123058330501190) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 3539327))))) (node (node (node (node (node (lf 155659) (lf 954848888546885643) (lf 155659) (lf 155659)) (node (lf 15302172834) (lf 12482723892) (lf 15302172834) (lf 15302172834)) (node (lf 7449731143) (lf 828755799320117260) (lf 7449731143) (lf 7449731143)) (lf 9372022478413690945710)) (node (node (lf 385041) (lf 123151745466379) (lf 385041) (lf 385041)) (node (lf 12819226795) (lf 8412724206189379584058) (lf 12819226795) (lf 12819226795)) (node (lf 8120901717) (lf 828759098526138390) (lf 8120901717) (lf 8120901717)) (lf 2007277)) (node (node (lf 10537312389) (lf 10469687324) (lf 10537312389) (lf 10537312389)) (node (lf 855787295844221098) (lf 8486529211176512684116) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 141302345490593) (lf 8560262115688654241824) (lf 141302345490593) (lf 141302345490593)) (lf 3277083)) (node (node (lf 1302559) (lf 1144039658134208552) (lf 1302559) (lf 1302559)) (node (lf 97926681115943859833552900) (lf 1103490770289606676) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047274597) (lf 1044936280431722544) (lf 7047274597) (lf 7047274597)) (lf 3391829))) (node (node (node (lf 1335435) (lf 327691) (lf 1335435) (lf 1335435)) (node (lf 3288670247) (lf 1026937269984591924) (lf 3288670247) (lf 3288670247)) (node (lf 123709085573325) (lf 7453376395475658784780) (lf 123709085573325) (lf 123709085573325)) (lf 2023651)) (node (node (lf 1695879) (lf 15704580202) (lf 1695879) (lf 1695879)) (node (lf 1466419) (lf 8265096213702441074752) (lf 1466419) (lf 1466419)) (node (lf 120960373571738) (lf 828750302701420570) (lf 120960373571738) (lf 120960373571738)) (lf 140204310388959)) (node (node (lf 14563942551) (lf 9372062967922403770396) (lf 14563942551) (lf 14563942551)) (node (lf 11732696719070832476190) (lf 1117015860944044118) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 15504023779) (lf 101166076166180) (lf 15504023779) (lf 15504023779)) (lf 3457321)) (node (node (lf 14966579355) (lf 1053944574500093996) (lf 14966579355) (lf 14966579355)) (node (lf 729157) (lf 1103509463866605616) (lf 729157) (lf 729157)) (node (lf 1925227) (lf 972881985465417790) (lf 1925227) (lf 1925227)) (lf 3514795))) (node (node (node (lf 10000375941) (lf 112155286732811) (lf 10000375941) (lf 10000375941)) (node (lf 1053937981793255562) (lf 1117015860944044084) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 48933972369429) (lf 8781370836397368541204) (lf 48933972369429) (lf 48933972369429)) (lf 8121147495)) (node (node (lf 10805715085) (lf 918820090991181852) (lf 10805715085) (lf 10805715085)) (node (lf 12819308711) (lf 8265096220299510841420) (lf 12819308711) (lf 12819308711)) (node (lf 14832804045) (lf 7453376403172240179226) (lf 14832804045) (lf 14832804045)) (lf 3162371)) (node (node (lf 102814874558611) (lf 136347495333928) (lf 102814874558611) (lf 102814874558611)) (node (lf 35738356162593) (lf 9150612004428334268512) (lf 35738356162593) (lf 35738356162593)) (node (lf 107598678076773038304034852) (lf 101166210383910) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3359035)) (node (node (lf 15100813471) (lf 116554004594732) (lf 15100813471) (lf 15100813471)) (node (lf 15772278987) (lf 5903624713299868942348) (lf 15772278987) (lf 15772278987)) (node (lf 1071986469458690250) (lf 972891881070067792) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3482023))) (node (node (node (lf 1269899) (lf 12885426187) (lf 1269899) (lf 1269899)) (node (lf 11068532859376786243596) (lf 9150449853951027707962) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 52232775720983) (lf 7674737328758622568468) (lf 52232775720983) (lf 52232775720983)) (lf 141303956185305)) (node (node (lf 12013723795) (lf 8633913981795782049820) (lf 12013723795) (lf 12013723795)) (node (lf 1581241) (lf 9371972922318135263308) (lf 1581241) (lf 1581241)) (node (lf 17114587343) (lf 101165807730720) (lf 17114587343) (lf 17114587343)) (lf 3244301)) (node (node (lf 88521223397517) (lf 1144026463994478632) (lf 88521223397517) (lf 88521223397517)) (node (lf 4765294659) (lf 136354877866086) (lf 4765294659) (lf 4765294659)) (node (lf 128108608643239) (lf 7969930279830390702118) (lf 128108608643239) (lf 128108608643239)) (lf 3547567)) (node (node (lf 11476967587) (lf 15033172012) (lf 11476967587) (lf 11476967587)) (node (lf 130306155323533) (lf 6272568601973985820684) (lf 130306155323533) (lf 130306155323533)) (node (lf 1957999) (lf 999907975236206660) (lf 1957999) (lf 1957999)) (lf 3416479)))) (node (node (node (node (lf 548883) (lf 1026906483658555403) (lf 548883) (lf 548883)) (node (lf 15302172804) (lf 1026926274868150324) (lf 15302172804) (lf 15302172804)) (node (lf 14966989007) (lf 7010555458514021908492) (lf 14966989007) (lf 14966989007)) (lf 974899)) (node (node (lf 647215) (lf 704523) (lf 647215) (lf 647215)) (node (lf 16040583343) (lf 9371954898024021098554) (lf 16040583343) (lf 16040583343)) (node (lf 16711950553) (lf 936849887629803542) (lf 16711950553) (lf 16711950553)) (lf 1941693)) (node (node (lf 954848892909928580) (lf 123155772080156) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 855786745484361882) (lf 9371972926716181774420) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 123709622460577) (lf 7305658340891777351716) (lf 123709622460577) (lf 123709622460577)) (lf 3490077)) (node (node (lf 2080595991) (lf 16643981352) (lf 2080595991) (lf 2080595991)) (node (lf 12027736550504854511682) (lf 792723702625468452) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7047274537) (lf 972874282441408560) (lf 7047274537) (lf 7047274537)) (lf 3539285))) (node (node (node (lf 1597603) (lf 3490021387) (lf 1597603) (lf 1597603)) (node (lf 7046832169) (lf 1117009263874179124) (lf 7046832169) (lf 7046832169)) (node (lf 1008921229322190992) (lf 8191264172823892541452) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 1859763)) (node (node (lf 7600842271574581133446) (lf 16644137080) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1532083) (lf 1008911876090413120) (lf 1532083) (lf 1532083)) (node (lf 6510321741) (lf 6272640667264605274138) (lf 6510321741) (lf 6510321741)) (lf 1153061708850118878)) (node (node (lf 14564139157) (lf 112155286667304) (lf 14564139157) (lf 14564139157)) (node (lf 17114341567) (lf 15435874390) (lf 17114341567) (lf 17114341567)) (node (lf 15772475619) (lf 1044936279626416164) (lf 15772475619) (lf 15772475619)) (lf 3440941)) (node (node (lf 1318945) (lf 954868679756480556) (lf 1318945) (lf 1318945)) (node (lf 860249) (lf 1103509464806129726) (lf 860249) (lf 860249)) (node (lf 61030076604459) (lf 118759604551748) (lf 61030076604459) (lf 61030076604459)) (lf 3506533))) (node (node (node (lf 1237127) (lf 9328836660) (lf 1237127) (lf 1237127)) (node (lf 26941055131685) (lf 1117018059967332404) (lf 26941055131685) (lf 26941055131685)) (node (lf 51132995510293) (lf 6494019607249497178132) (lf 51132995510293) (lf 51132995510293)) (lf 7986798679)) (node (node (lf 14027071633) (lf 1035913683047645212) (lf 14027071633) (lf 14027071633)) (node (lf 16577405079) (lf 9150539935839179931724) (lf 16577405079) (lf 16577405079)) (node (lf 53332690001999) (lf 8560199061995336056858) (lf 53332690001999) (lf 53332690001999)) (lf 3285391)) (node (node (lf 12550627475) (lf 1053944574500093992) (lf 12550627475) (lf 12550627475)) (node (lf 106115691389105) (lf 128657893703776) (lf 106115691389105) (lf 106115691389105)) (node (lf 9003074085041039229092) (lf 972878685722574886) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3506491)) (node (node (lf 106113677893777) (lf 1053958868151468076) (lf 106113677893777) (lf 106113677893777)) (node (lf 44535388921925) (lf 6493920523659648335884) (lf 44535388921925) (lf 44535388921925)) (node (lf 1071985919098699946) (lf 999917876880851032) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3252619))) (node (node (node (lf 42334217805837) (lf 112159514869836) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449485359) (lf 9371864826031473524794) (lf 7449485359) (lf 7449485359)) (node (lf 103367511432038939215151126) (lf 8560262109091584475156) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 9187586568371679461560)) (node (node (lf 7748434236364146507923) (lf 8265060165114212745244) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1531963) (lf 9371999943915899535436) (lf 1531963) (lf 1531963)) (node (lf 53332690051161) (lf 1044936279357980704) (lf 53332690051161) (lf 53332690051161)) (lf 3244303)) (node (node (lf 103914386186381) (lf 1053958868151468072) (lf 103914386186381) (lf 103914386186381)) (node (lf 14161600707) (lf 139653681234026) (lf 14161600707) (lf 14161600707)) (node (lf 128108608413863) (lf 7010555475006696325162) (lf 128108608413863) (lf 128108608413863)) (lf 3293511)) (node (node (lf 12013854883) (lf 15301640236) (lf 12013854883) (lf 12013854883)) (node (lf 8707854109071898132620) (lf 6272586616372495335436) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 140203773485287) (lf 1044953867785797700) (lf 140203773485287) (lf 140203773485287)) (lf 3539325)))) (node (node (node (node (lf 1138821) (lf 1144000075715018763) (lf 1138821) (lf 1138821)) (node (lf 1324114368627277863) (lf 1008918473160097844) (lf 1324114368627277863) (lf 1324114368627277863)) (node (lf 16040714443) (lf 101164465553420) (lf 16040714443) (lf 16040714443)) (lf 811091)) (node (node (lf 1302673) (lf 15033491552) (lf 1302673) (lf 1302673)) (node (lf 91880723694654925561987088) (lf 128655343566906) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14832722075) (lf 972859988790247446) (lf 14832722075) (lf 14832722075)) (lf 69826438225983)) (node (node (lf 152837887868951) (lf 9371972895929856196636) (lf 152837887868951) (lf 152837887868951)) (node (lf 105565801365660) (lf 9150639019429028773972) (lf 105565801365660) (lf 105565801365660)) (node (lf 9445746397716005191840) (lf 7010528450110397169700) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3244321)) (node (node (lf 6375596055) (lf 116553870114860) (lf 6375596055) (lf 6375596055)) (node (lf 126457663250566) (lf 1103478676869480486) (lf 126457663250566) (lf 126457663250566)) (node (lf 8121032745) (lf 8191246178216592326704) (lf 8121032745) (lf 8121032745)) (lf 3490135))) (node (node (node (lf 172037) (lf 116553870049291) (lf 172037) (lf 172037)) (node (lf 58827831877675) (lf 126450683002932) (lf 58827831877675) (lf 58827831877675)) (node (lf 5839167571) (lf 6272586620770541846548) (lf 5839167571) (lf 5839167571)) (lf 958565)) (node (node (lf 3288473613) (lf 837755296490520604) (lf 3288473613) (lf 3288473613)) (node (lf 12550824083) (lf 123158187999296) (lf 12550824083) (lf 12550824083)) (node (lf 6241755165) (lf 828755800259641370) (lf 6241755165) (lf 6241755165)) (lf 1148553160883421374)) (node (node (lf 118759605059732) (lf 360488) (lf 118759605059732) (lf 118759605059732)) (node (lf 12819325087) (lf 1117021358502264918) (lf 12819325087) (lf 12819325087)) (node (lf 15772442787) (lf 8560181053094384680996) (lf 15772442787) (lf 15772442787)) (lf 3211569)) (node (node (lf 53330676293649) (lf 12885426220) (lf 53330676293649) (lf 53330676293649)) (node (lf 12175328513094859710474) (lf 1103509465343000646) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 109412288167125515646877738) (lf 909835988728627270) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3359083))) (node (node (node (lf 335889) (lf 918836587893719098) (lf 335889) (lf 335889)) (node (lf 26941055082509) (lf 1117021358502264884) (lf 26941055082509) (lf 26941055082509)) (node (lf 102762974726246480931749908) (lf 891813891221798932) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 17114783975)) (node (node (lf 1543675923) (lf 918820090991247388) (lf 1543675923) (lf 1543675923)) (node (lf 16577454247) (lf 8412724216084984234060) (lf 16577454247) (lf 16577454247)) (node (lf 12913153249393488019486) (lf 8560027928508030550048) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3383707)) (node (node (lf 18143888236557) (lf 1026926274868150312) (lf 18143888236557) (lf 18143888236557)) (node (lf 141300197695665) (lf 9372063005305799114848) (lf 141300197695665) (lf 141300197695665)) (node (lf 1892455) (lf 891803990382641190) (lf 1892455) (lf 1892455)) (lf 3277119)) (node (node (lf 15100813457) (lf 125351037157420) (lf 15100813457) (lf 15100813457)) (node (lf 51132458639373) (lf 7305577262904345001996) (lf 51132458639373) (lf 51132458639373)) (node (lf 7315742765) (lf 1071984267011932264) (lf 7315742765) (lf 7315742765)) (lf 3449251))) (node (node (node (lf 112709673787525) (lf 116554004594699) (lf 112709673787525) (lf 112709673787525)) (node (lf 4228243495) (lf 8486457139288823463994) (lf 4228243495) (lf 4228243495)) (node (lf 53332287348821) (lf 720658408315027478) (lf 53332287348821) (lf 53332287348821)) (lf 1007725)) (node (node (lf 29139004465157) (lf 9371864809538799108124) (lf 29139004465157) (lf 29139004465157)) (node (lf 11585104751532957843482) (lf 1026937269984608340) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 12986944728738600517712) (lf 972865486348386336) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3195157)) (node (node (lf 121506840682637) (lf 128649974693928) (lf 121506840682637) (lf 121506840682637)) (node (lf 1017928978064261315) (lf 1103463281961631756) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 135805726941351) (lf 972878685991010346) (lf 135805726941351) (lf 135805726941351)) (lf 3244363)) (node (node (lf 8338730055520019054755) (lf 15704342572) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5436465227) (lf 6272613637970259607564) (lf 5436465227) (lf 5436465227)) (node (lf 140203773485231) (lf 8191327255104513048646) (lf 140203773485231) (lf 140203773485231)) (lf 3441023)))) (node (node (node (node (lf 1138823) (lf 9060401192) (lf 1138823) (lf 1138823)) (node (lf 15503581351) (lf 13690830900) (lf 15503581351) (lf 15503581351)) (node (lf 1712209) (lf 972878683977744396) (lf 1712209) (lf 1712209)) (lf 2023669)) (node (node (lf 1433739) (lf 1035953267949748324) (lf 1433739) (lf 1433739)) (node (lf 11879694480) (lf 139650460008506) (lf 11879694480) (lf 11879694480)) (node (lf 14161633435) (lf 8191246163922941165590) (lf 14161633435) (lf 14161633435)) (lf 14093884496544365527102)) (node (node (lf 10805764245) (lf 9150638988642703196188) (lf 10805764245) (lf 10805764245)) (node (lf 69823216705567) (lf 9372062998708729348180) (lf 69823216705567) (lf 69823216705567)) (node (lf 1859683) (lf 7305703376888051138596) (lf 1859683) (lf 1859683)) (lf 3227943)) (node (node (lf 12819112095) (lf 426028) (lf 12819112095) (lf 12819112095)) (node (lf 663623) (lf 101166881873968) (lf 663623) (lf 663623)) (node (lf 15638249700) (lf 8560262124484747264048) (lf 15638249700) (lf 15638249700)) (lf 3375457))) (node (node (node (lf 2483134469) (lf 128649974349835) (lf 2483134469) (lf 2483134469)) (node (lf 102816082649251) (lf 139646433148980) (lf 102816082649251) (lf 102816082649251)) (node (lf 14295916691) (lf 6272613642368306118676) (lf 14295916691) (lf 14295916691)) (lf 2007269)) (node (node (lf 663569) (lf 1026906483658653724) (lf 663569) (lf 663569)) (node (lf 1387172460461588500) (lf 128655746220096) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1810589) (lf 891813891624452122) (lf 1810589) (lf 1810589)) (lf 17249018081)) (node (node (lf 10404098780955983101962) (lf 112155286732840) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 17114325167) (lf 1144050653250650198) (lf 17114325167) (lf 17114325167)) (node (lf 107598678076773038304280644) (lf 7305703377987562766374) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3424565)) (node (node (lf 10805829789) (lf 1026932871938015276) (lf 10805829789) (lf 10805829789)) (node (lf 13758980291) (lf 1044953869060997208) (lf 13758980291) (lf 13758980291)) (node (lf 131407411962059) (lf 1044943977549987910) (lf 131407411962059) (lf 131407411962059)) (lf 3539307))) (node (node (node (lf 221195) (lf 102263910219834) (lf 221195) (lf 221195)) (node (lf 11068262641749675245580) (lf 1144050653250650164) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 9003002018649834406036) (lf 7305766418486741418004) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 13872496543863466164312)) (node (node (lf 10403094675) (lf 1035913683047710748) (lf 10403094675) (lf 10403094675)) (node (lf 1107989974287270038) (lf 9371954907919625748556) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 17114603743) (lf 7305658338692754096160) (lf 17114603743) (lf 17114603743)) (lf 3260681)) (node (node (lf 10478164982626875818004) (lf 954875276826345512) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 9445602264933595480224) (lf 9371999957110039068772) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 108203214782563847118798886) (lf 7674737338654227218470) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3408193)) (node (node (lf 2617548835) (lf 139646433148972) (lf 2617548835) (lf 2617548835)) (node (lf 130306155323595) (lf 8191020978444014092300) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906726117) (lf 7969885257028256448574) (lf 15906726117) (lf 15906726117)) (lf 3187075))) (node (node (node (lf 918813498284261508) (lf 14228185172) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11879702695) (lf 9371900854828492554298) (lf 11879702695) (lf 11879702695)) (node (lf 66526963769431) (lf 828753600967917590) (lf 66526963769431) (lf 66526963769431)) (lf 2105589)) (node (node (lf 10182981046450943836164) (lf 9371900838335818137628) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 105015911276715) (lf 8412724220483030745172) (lf 105015911276715) (lf 105015911276715)) (node (lf 123710025179345) (lf 7674737335355692335136) (lf 123710025179345) (lf 123710025179345)) (lf 3277079)) (node (node (lf 8117414157133615939732) (lf 15033172008) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 6778626117) (lf 1103490769752735756) (lf 6778626117) (lf 6778626117)) (node (lf 9076843046387410583718) (lf 891813893100847152) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3391821)) (node (node (lf 55528357437477) (lf 17046683692) (lf 55528357437477) (lf 55528357437477)) (node (lf 5302214727) (lf 828752500785184780) (lf 5302214727) (lf 5302214727)) (node (lf 1144045712696983726) (lf 8191327260602071187536) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 9060024331))))) (node (node (node (node (node (lf 286731) (lf 954848892238331932) (lf 286731) (lf 286731)) (node (lf 125355399856260) (lf 1116994970222805044) (lf 125355399856260) (lf 125355399856260)) (node (lf 7449862223) (lf 7010528436916257636364) (lf 7449862223) (lf 7449862223)) (lf 1007735)) (node (node (lf 647185) (lf 123154631229526) (lf 647185) (lf 647185)) (node (lf 16040452267) (lf 8486511182484352008250) (lf 16040452267) (lf 16040452267)) (node (lf 8120967257) (lf 792716002353086486) (lf 8120967257) (lf 8120967257)) (lf 2007261)) (node (node (lf 14295474325) (lf 1144000075715493916) (lf 14295474325) (lf 14295474325)) (node (lf 855787295844221082) (lf 8634103163766457532500) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 123709890961617) (lf 8781695102167609573408) (lf 123709890961617) (lf 123709890961617)) (lf 3326235)) (node (node (lf 2214846487) (lf 15435874344) (lf 2214846487) (lf 2214846487)) (node (lf 1630279) (lf 134700241289238) (lf 1630279) (lf 1630279)) (node (lf 57731273498665) (lf 1071957878195994672) (lf 57731273498665) (lf 57731273498665)) (lf 3424597))) (node (node (node (lf 1597579) (lf 1138728) (lf 1597579) (lf 1597579)) (node (lf 7046766631) (lf 1035944469373550644) (lf 7046766631) (lf 7046766631)) (node (lf 123709085556881) (lf 7674737324360576057356) (lf 123709085556881) (lf 123709085556881)) (lf 2023635)) (node (node (lf 1433759) (lf 15704342539) (lf 1433759) (lf 1433759)) (node (lf 3959857203) (lf 8412670166292385923136) (lf 3959857203) (lf 3959857203)) (node (lf 122059885199514) (lf 7305631313796454940698) (lf 122059885199514) (lf 122059885199514)) (lf 140204310388927)) (node (node (lf 14564139159) (lf 3490021416) (lf 14564139159) (lf 14564139159)) (node (lf 12953575611) (lf 1144037459110920278) (lf 12953575611) (lf 12953575611)) (node (lf 15772459235) (lf 891813892295540772) (lf 15772459235) (lf 15772459235)) (lf 3162411)) (node (node (lf 12819095703) (lf 12482723884) (lf 12819095703) (lf 12819095703)) (node (lf 860229) (lf 108864000188486) (lf 860229) (lf 860229)) (node (lf 61030211084387) (lf 108863999754308) (lf 61030211084387) (lf 61030211084387)) (lf 3391845))) (node (node (node (lf 11074117765) (lf 116553870114827) (lf 11074117765) (lf 11074117765)) (node (lf 1053944579064422538) (lf 1144037459110920244) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 46734814781461) (lf 6272631656766815633428) (lf 46734814781461) (lf 46734814781461)) (lf 8121147479)) (node (node (lf 11879456909) (lf 954848888547016732) (lf 11879456909) (lf 11879456909)) (node (lf 12819308695) (lf 8412670172889455689804) (lf 12819308695) (lf 12819308695)) (node (lf 14832803997) (lf 7969885237237047148570) (lf 14832803997) (lf 14832803997)) (lf 3195139)) (node (node (lf 10537361555) (lf 139646432870440) (lf 10537361555) (lf 10537361555)) (node (lf 175926223028272) (lf 9371972933313251541088) (lf 175926223028272) (lf 175926223028272)) (node (lf 128108474425509) (lf 891813892429758502) (lf 128108474425509) (lf 128108474425509)) (lf 3391803)) (node (node (lf 10805813393) (lf 1008922871206674476) (lf 10805813393) (lf 10805813393)) (node (lf 15772246211) (lf 6051198665889813790732) (lf 15772246211) (lf 15772246211)) (node (lf 1071986469458690218) (lf 999913478834339920) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3359091))) (node (node (node (lf 1400971) (lf 12886040640) (lf 1400971) (lf 1400971)) (node (lf 1433647) (lf 8412634134196832010298) (lf 1433647) (lf 1433647)) (node (lf 48934106488855) (lf 8191246162823429537812) (lf 48934106488855) (lf 48934106488855)) (lf 136904835801273)) (node (node (lf 14161207443) (lf 102265050841116) (lf 14161207443) (lf 14161207443)) (node (lf 16711688377) (lf 126457528238156) (lf 16711688377) (lf 16711688377)) (node (lf 17114587295) (lf 891813892027105312) (lf 17114587295) (lf 17114587295)) (lf 3326221)) (node (node (lf 103914654638235) (lf 116554004594728) (lf 103914654638235) (lf 103914654638235)) (node (lf 5033730115) (lf 139653412798566) (lf 5033730115) (lf 5033730115)) (node (lf 135805726957799) (lf 8191327237512327004198) (lf 135805726957799) (lf 135805726957799)) (lf 3227973)) (node (node (lf 12013838499) (lf 1144037459110920236) (lf 12013838499) (lf 12013838499)) (node (lf 1062970472298815690) (lf 6493929530858903093260) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 69826438324327) (lf 1044943972181000260) (lf 69826438324327) (lf 69826438324327)) (lf 3441021)))) (node (node (node (node (lf 548899) (lf 1053928081825431563) (lf 548899) (lf 548899)) (node (lf 1368103) (lf 12885426228) (lf 1368103) (lf 1368103)) (node (lf 16040730831) (lf 792710504794947596) (lf 16040730831) (lf 16040730831)) (lf 1007715)) (node (node (lf 9961593105864873607178) (lf 1138774) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 1450033) (lf 8634103149472806371386) (lf 1450033) (lf 1450033)) (node (lf 136354476007636) (lf 972878684648833046) (lf 136354476007636) (lf 136354476007636)) (lf 1810621)) (node (node (lf 1237015) (lf 8486529180390187106332) (lf 1237015) (lf 1237015)) (node (lf 12953559227) (lf 8634112170965712289876) (lf 12953559227) (lf 12953559227)) (node (lf 141302345375905) (lf 7969741127546529169444) (lf 141302345375905) (lf 141302345375905)) (lf 3522845)) (node (node (lf 4228112411) (lf 17046683688) (lf 4228112411) (lf 4228112411)) (node (lf 127007486173379) (lf 972867687720615972) (lf 127007486173379) (lf 127007486173379)) (node (lf 8121032805) (lf 999895880608284720) (lf 8121032805) (lf 8121032805)) (lf 3359063))) (node (node (node (lf 7158066364012550996100) (lf 102258474057739) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10920940892388331929636) (lf 1144030862041055284) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 123159329751184) (lf 8560262104693537964044) (lf 123159329751184) (lf 123159329751184)) (lf 1728691)) (node (node (lf 1187857) (lf 17046683659) (lf 1187857) (lf 1187857)) (node (lf 1466531) (lf 12885606464) (lf 1466531) (lf 1466531)) (node (lf 6510321693) (lf 828753601236353050) (lf 6510321693) (lf 6510321693)) (lf 1153061708850118846)) (node (node (lf 14564139169) (lf 116553870049320) (lf 14564139169) (lf 14564139169)) (node (lf 140200686117039) (lf 1117019159478976598) (lf 140200686117039) (lf 140200686117039)) (node (lf 15504007363) (lf 1071957877390688292) (lf 15504007363) (lf 15504007363)) (lf 3457325)) (node (node (lf 53330676293663) (lf 105558888153132) (lf 53330676293663) (lf 53330676293663)) (node (lf 1663051) (lf 134703462531140) (lf 1663051) (lf 1663051)) (node (lf 109412288176133265261609034) (lf 122058139484228) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3539301))) (node (node (node (lf 1368199) (lf 425995) (lf 1368199) (lf 1368199)) (node (lf 26941055131661) (lf 1144039658134208564) (lf 26941055131661) (lf 26941055131661)) (node (lf 102762974726248130400632900) (lf 7305703368091958116372) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 17114800375)) (node (node (lf 14027202705) (lf 1053928081825562652) (lf 14027202705) (lf 14027202705)) (node (lf 12819259559) (lf 9371900864724097204300) (lf 12819259559) (lf 12819259559)) (node (lf 69825498701911) (lf 6125057710773940551712) (lf 69825498701911) (lf 69825498701911)) (lf 3318163)) (node (node (lf 6862900449933387776138) (lf 12482723880) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115691323553) (lf 9371999954911015813216) (lf 106115691323553) (lf 106115691323553)) (node (lf 1099005867797004452) (lf 999900283486847014) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3522875)) (node (node (lf 123705863938193) (lf 14227767340) (lf 123705863938193) (lf 123705863938193)) (node (lf 44535388921869) (lf 828743704692031500) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941613) (lf 1044953873154637912) (lf 1941613) (lf 1941613)) (lf 3375481))) (node (node (node (lf 80999653353768227677749252) (lf 1008918473160097803) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3154468903) (lf 954865381355978810) (lf 3154468903) (lf 3154468903)) (node (lf 103367511405016791359471638) (lf 8781695095570539806740) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 1040507)) (node (node (lf 1220629) (lf 8412634117704157593628) (lf 1220629) (lf 1220629)) (node (lf 34638576050203) (lf 136353133035596) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690018337) (lf 7305766425083811184672) (lf 53332690018337) (lf 53332690018337)) (lf 3260687)) (node (node (lf 121506572230797) (lf 14227767336) (lf 121506572230797) (lf 121506572230797)) (node (lf 15235342531) (lf 9372063010803357253738) (lf 15235342531) (lf 15235342531)) (node (lf 131407143526599) (lf 101166478819370) (lf 131407143526599) (lf 131407143526599)) (lf 3342663)) (node (node (lf 15235080355) (lf 1117018059967332396) (lf 15235080355) (lf 15235080355)) (node (lf 1062970472097464460) (lf 828747003226963980) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 131407411994831) (lf 1071975465952673860) (lf 131407411994831) (lf 131407411994831)) (lf 3359103)))) (node (node (node (node (lf 1204357) (lf 3489988619) (lf 1204357) (lf 1204357)) (node (lf 1324114368627269666) (lf 1026932871938015284) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 14966972615) (lf 891813890684928012) (lf 14966972615) (lf 14966972615)) (lf 811059)) (node (node (lf 1433745) (lf 15033171979) (lf 1433745) (lf 1433745)) (node (lf 11215841098488869093392) (lf 9150639005135377612858) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14967005387) (lf 999881586957123606) (lf 14967005387) (lf 14967005387)) (lf 14093884496544902529118)) (node (node (lf 1252047977422446610) (lf 8634112140179386712092) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 1564735) (lf 9371999948313946046548) (lf 1564735) (lf 1564735)) (node (lf 9445746397716005126304) (lf 8560054952304818077732) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3277089)) (node (node (lf 6375858207) (lf 5771788332) (lf 6375858207) (lf 6375858207)) (node (lf 1035941177349128326) (lf 134702523793446) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136904835916005) (lf 8560181059691454447664) (lf 136904835916005) (lf 136904835916005)) (lf 3277151))) (node (node (node (lf 303109) (lf 5771722763) (lf 303109) (lf 303109)) (node (lf 90067113590792198824411146) (lf 128649974693940) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5839151123) (lf 828747003763834900) (lf 5839151123) (lf 5839151123)) (lf 958549)) (node (node (lf 5435957261) (lf 918820090991149084) (lf 5435957261) (lf 5435957261)) (node (lf 1387172460461703204) (lf 9371954901322555981888) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1843421) (lf 7453250302382673575962) (lf 1843421) (lf 1843421)) (lf 17249067257)) (node (node (lf 118759605141654) (lf 136347495268392) (lf 118759605141654) (lf 118759605141654)) (node (lf 17114325179) (lf 1144042956669141078) (lf 17114325179) (lf 17114325179)) (node (lf 1876069) (lf 8560262117887677497380) (lf 1876069) (lf 1876069)) (lf 3309873)) (node (node (lf 10625612834976808796176) (lf 1116998268757737516) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 12175328513094792527882) (lf 1103509465611436106) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 131407546245323) (lf 936857586492899398) (lf 131407546245323) (lf 131407546245323)) (lf 3391851))) (node (node (node (lf 145138219352068) (lf 954865381221548043) (lf 145138219352068) (lf 145138219352068)) (node (lf 59926672416805) (lf 1144042956669141044) (lf 59926672416805) (lf 59926672416805)) (node (lf 102762974726248130400518164) (lf 936849887495585812) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 2089207)) (node (node (lf 1812111379) (lf 954848888547082268) (lf 1812111379) (lf 1812111379)) (node (lf 16577454231) (lf 8634085144969901506636) (lf 16577454231) (lf 16577454231)) (node (lf 12913288357932668928030) (lf 6494001599448057430048) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3178761)) (node (node (lf 15944730714125) (lf 1053947873035026472) (lf 15944730714125) (lf 15944730714125)) (node (lf 7121298999747529801888) (lf 126459138850916) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 57731273252903) (lf 936839987327434790) (lf 57731273252903) (lf 57731273252903)) (lf 3309887)) (node (node (lf 15101075617) (lf 128649974693932) (lf 15101075617) (lf 15101075617)) (node (lf 100344827939109294114947140) (lf 7453151215494289850380) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315693645) (lf 891817184522174526) (lf 7315693645) (lf 7315693645)) (lf 3473785))) (node (node (node (lf 112710479126669) (lf 116557561380948) (lf 112710479126669) (lf 112710479126669)) (node (lf 7449468967) (lf 8634031091878768312378) (lf 7449468967) (lf 7449468967)) (node (lf 5973401685) (lf 7305631311597431685142) (lf 5973401685) (lf 5973401685)) (lf 1007709)) (node (node (lf 46732801187861) (lf 8265096193911231774748) (lf 46732801187861) (lf 46732801187861)) (node (lf 11585104749883086422042) (lf 1035944469373567060) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 12986944728738600517664) (lf 999887084515262496) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3227925)) (node (node (lf 103914386137229) (lf 704552) (lf 103914386137229) (lf 103914386137229)) (node (lf 5704818755) (lf 666609718919331852) (lf 5704818755) (lf 5704818755)) (node (lf 131407143297191) (lf 1071957877793341482) (lf 131407143297191) (lf 131407143297191)) (lf 3260747)) (node (node (lf 1351717) (lf 1117021358502264876) (lf 1351717) (lf 1351717)) (node (lf 5436465223) (lf 828750301761896460) (lf 5436465223) (lf 5436465223)) (node (lf 140203773452495) (lf 8560262136579375169606) (lf 140203773452495) (lf 140203773452495)) (lf 3473791)))) (node (node (node (node (lf 1204359) (lf 5771689995) (lf 1204359) (lf 1204359)) (node (lf 1035923583015338118) (lf 1144026463994478644) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6510223439) (lf 1071957875780075532) (lf 6510223439) (lf 6510223439)) (lf 2007267)) (node (node (lf 1695883) (lf 15301640203) (lf 1695883) (lf 1695883)) (node (lf 105564995960976) (lf 9372062984415078187066) (lf 105564995960976) (lf 105564995960976)) (node (lf 122060556353738) (lf 7969930271034297679894) (lf 122060556353738) (lf 122060556353738)) (lf 141304358953183)) (node (node (lf 12416376981) (lf 9371999917527620468764) (lf 12416376981) (lf 12416376981)) (node (lf 11732417495893935505438) (lf 1026943867054456918) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 6913040483) (lf 7969786163542802956324) (lf 6913040483) (lf 6913040483)) (lf 3260711)) (node (node (lf 14966595743) (lf 136347495333932) (lf 14966595743) (lf 14966595743)) (node (lf 729159) (lf 101166881923120) (lf 729159) (lf 729159)) (node (lf 136355080093924) (lf 8781695110963702595632) (lf 136355080093924) (lf 136355080093924)) (lf 3408225))) (node (node (node (lf 4630618117) (lf 360459) (lf 4630618117) (lf 4630618117)) (node (lf 129205167055019) (lf 1026943867054456884) (lf 129205167055019) (lf 129205167055019)) (node (lf 1728707) (lf 828750302298767380) (lf 1728707) (lf 1728707)) (lf 2007253)) (node (node (lf 3288604689) (lf 1053928081825529884) (lf 3288604689) (lf 3288604689)) (node (lf 12819308723) (lf 9150639008433912496192) (lf 12819308723) (lf 12819308723)) (node (lf 15101305045) (lf 909828290133966874) (lf 15101305045) (lf 15101305045)) (lf 17249018049)) (node (node (lf 10404224882845061103626) (lf 116553870114856) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 17114325151) (lf 8486529217773582450784) (lf 17114325151) (lf 17114325151)) (node (lf 107598678076773038304280612) (lf 7969786164642314584102) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3473717)) (node (node (lf 106113677910173) (lf 1053954470104891436) (lf 106113677910173) (lf 106113677910173)) (node (lf 129206375243971) (lf 1103512766159634536) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407411962027) (lf 1071965575314260038) (lf 131407411962027) (lf 131407411962027)) (lf 3260783))) (node (node (node (lf 352267) (lf 1053944576715079738) (lf 352267) (lf 352267)) (node (lf 11068532859376786292772) (lf 7822284280641524072506) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1098999269653364884) (lf 891794094777991188) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 1693419988264583272)) (node (node (lf 12013707411) (lf 10469408796) (lf 12013707411) (lf 12013707411)) (node (lf 1107986675349635222) (lf 8486529206778466173004) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 15101321375) (lf 7305676353091263610912) (lf 15101321375) (lf 15101321375)) (lf 3293449)) (node (node (lf 10478164982626875817996) (lf 1008918473160097832) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 9445602264933327044768) (lf 136354743648356) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 108203214755541699262988326) (lf 7969885243834116915238) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3440961)) (node (node (lf 3422855203) (lf 1026943867054456876) (lf 3422855203) (lf 3422855203)) (node (lf 114912724082829) (lf 8559955859918876213260) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906726093) (lf 8560262132181328658494) (lf 15906726093) (lf 15906726093)) (lf 3219847))) (node (node (node (lf 918820095555379338) (lf 14227767307) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 12819243183) (lf 1008908577555529786) (lf 12819243183) (lf 12819243183)) (node (lf 8120901719) (lf 747680006079299606) (lf 8120901719) (lf 8120901719)) (lf 2105581)) (node (node (lf 10537312403) (lf 1008892084881113116) (lf 10537312403) (lf 10537312403)) (node (lf 105015911276699) (lf 123159530176596) (lf 105015911276699) (lf 105015911276699)) (node (lf 123710025179297) (lf 7969885240535582031904) (lf 123710025179297) (lf 123710025179297)) (lf 3293463)) (node (node (lf 8117414157133615939724) (lf 1144037459110920232) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 6778691653) (lf 936825696562053132) (lf 6778691653) (lf 6778691653)) (node (lf 9076870067985174806694) (lf 936849889374634032) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3457357)) (node (node (lf 55528894308389) (lf 1144050653250650156) (lf 55528894308389) (lf 55528894308389)) (node (lf 6375989323) (lf 7010501415318493364236) (lf 6375989323) (lf 6375989323)) (node (lf 1076488969238724782) (lf 8781695132953935151192) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 112159246352395))))))
set_option maxRecDepth 524288 in
private def p26092 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x391a717c0cd1c5d0206031808080fb018c03e454d8c7a15321e4c0690791087e027821e8497019c125424380ce090a122c0670489091e03382469c37019c70d424980ce092222ec63f08b916e603385b880f7018c03d407f80c601fa2a5c63d0a95154e31e85528a9f18f42a745518c7a1542230c63f08c1116e31f845a88bf18fc22f46698c7619a2336c63b0cd919ae31d866a829f01940a7439380a20e4a1cac051072938ee1b58e3a9e771ae43484f398e2a06da79bc5e10d213bb67768056988714cc01747378e7e1cbe3e2872e82f702ec39b417982f61a3c0bc4bfb97f605540a98bd697f72fec0ab8c42852b09ac05f834505290e5e02883969e6b13fc0cf84e89d6b3ad43abc7990ead1c76340868f06b10d7e38e87cd0ea50d5e1af868306ad1dee3ac877a9e6703540884f3180ca0694795472983fe386211dc72904753cbe172835a9c3b019c70e46ef882e15fa047c6ef011d3cb6067840b01593cae0678f29881a02b2760cec100e53c9e14082a09e4b07241b04f23868a06da790c2250e413c7e02f81169e03034c7804f1d809e15b41ca4f1b879610aa770cee103753c0e1b48f029d2b09bc74a4f19819e3c5a3b9c7df0ee53c5e033827b0159136634a84d89e2b031c789c04f04fa02b2788c0991e1f02ac14e46f1811e1bc42f4c7990f8617a2786c09905413c2e14686009e130a1c3004f078a1a10ba379c6f3011d3c1604a80a705393c0e2d683b68eab023c37787c10eaa0c7a780c469022d1ba6374808e864b0bbc1924eff9d2e084a3e4c7e50f92186a77ec223006e015a77dc0b9044a09a43904ea3830a0254053869506460d0c15047219d6a1e6439082110016000c7514eb58dbe1bfc75a4ef98f821d52755c011011e3aac3634ef7815610ba3b3c7cd0ecd1dbe3ac876e9d833b040474ef5808e3bce0f282028dd71bac0474ef19dbe0d2a777c0c705313bb676281b69d9f01247674eeb84fe0d0211bc05f046d3b663198ed89dd30a4c1a54ee786320d1a772c7f30e8f1f943a34ee38172061c0db81111dc31bec38a4edf8fa61d7a76ec65f1db719ec3e887e50fc51c963e287248da71b4c3c54431886213da76cc6430cbd1f4e3ea87d29daf1bc404747858fca1e1276ac639054e0ae234dc64b099e1a6a769c2a7056d1fbe3f887ef1cfd3b4620780ac9d9f078c1014e91812a026c7484ec98c723b22766c0990c013b261538ec88e53023c75587288e4f1f743934ecb8f9a1c72762c7150db71f3436d4737844a3b1208bc08f0e6e045a764c2b71cda0bca3a2c7f10e893b1e31c82b71cfa197a762c03500ad1b8e3ef86e28dab1b5434d46ed8c661b5473f46cb811e1bb4365871d04293b0e38d87df0e513b0637487dd0dc10a5e05a8255052d3afe46688dd0402243a75ec6ed011d1da63e687689d7707841094eb986d211a41c64eb781b21b3275ac0570002044239ac6e30fbe1cd2759c069081202b2758c737011d1b36366808e8df71f3437d47378df61f3437646cd8d9a1bba367c6cf0e6d1be63ee86f89d5f07fc4ce4e9380ae1c160478e930dad1bf63e087048d9b1b3437e81109d5b063408847198fba1c62755c7df0dd53aa61a783409d4f1c440dc4ea58dfa1f0438f4ea38222015c750c6f90fba1b5a37ac7df0de90836033820c9d3f1b3c3904e9d8fe61ede3f287b69d3709fc74cc0c705393a5e390808f0d9e1bc2106c285048d0816102801904193a560f082109d271f743744e91808a01ea747c04f0512078c10f49dd8c8e2772746c6430d323a2e704865c9d13006c01682028dab1fbc36a87e18fc219ea705c6431c153a1e05483409d0b18fc262845a9cdb39b43a24e8383da07bc3184e598626132472c46d38da61f62740c07707e139fe321873c9ccb39943a24e7d8fa21cee3f2873a9cf719341c5846a9cf302ac2744e778ca618ec35f82e70cd539d63d186d30ec20d22739c1e9005d081e02382069ce31e143f2879e9cdf06cc1a4473d8cde1a6a368c73d06921b443af4e6d8fe21ce2735c2b91c7b19ec71e873c8cc318cc3304df988f60e2c6fc4e698e161e1e3ea87869ccf193c3574e658fe21f3a731c1d10a351e0e23587830f1f1fc43c74e61860e0c2415982449cbf1f5439e4e5d899201dc0e7817e9cb707cc14382449cb3073403b817e9c43187c7104e5786261a4272ac2850485394e14182449ca3177c727c4bb07820f9a218c7d30faa1e82214c429013210c2726c6b70cd1392e31b8477086a113a0f3c1e703ca0c2a724c3070616019c0f282850489391e0f282428ea31f743a8439180a20e42722c76b1c871f0437e4e41813e02940174e3f8cf61ea471ec7d50fcd07a60f381e90c6138ee0288411072138e620d80ac9c6f13041f64e358ca219b2719c0930142076a718c63b0c9e19aa717c5031c5b10342174e2b814e076a714c2810c05143e28785090d21389e28084fb0d21389633d83470fc61f943ae4e238c4238861898e1f89921a422dcc5b91c3b0a1c1234e1b83d6090a70cc6330cbe14fc70bc7d10f4f1f943d34e1584be384e33d872f0f8a1fa2708c4c10d21383e07080eb02f9383631986430cde15f42bf85810bca382e32f86991c131f3c703c7f10fdd38167028aff08f22c8a702c47d09062be221ec43b087a00ba701c6330cc2183415b4e018baa262232ec6330cb9) (q (ReplayFast.packedGroup 6 0x22a42ea8840a093164441347458ce61d12823c8a10ba222a2822c42f07d9410e0e4835aa083018c03284c3207f072c0bf503d8da6114281dc06300ca04840928178a0730274048829ca06f3ef43e350359fbe113a819c68f06c140c614181eb043d40be4b5837d12b940b6304861508d5096e31c873b0efa096c15e47458baa08d43f0874505e140ae0f881f30c6140a6341867d0566409e31881f3061540960f1821e8d8b0774362502388020da42ac838ca04301841ff86e8a03f068c180814ea03b192434c501b819640660ce80aca02f032c80ac19f0159404e6d683a31b89404620c83949c07102c215475f86921d743af873b0fa6380a3f7c7ef0f9d385e70b865e8a8714842a1500fa01202b4032830aa01b03340628bd8a0171e8c3f3500980ce0a1405650078bbe171a802c0d501b22f0a11bc24f03c208da801c6b90d5940062978fff8cb218c21afc35f06453f862088fe09d63061c75881149ffb0c5c11883049ff70d0417f8f548547031c03e429b8546025c14d4ff99cbe1d7a7fbc327055a0c127cac3171f293fd628f853e9fe710d423a84509fdf10d47f74ff18f461fe27f7c4750d3611443c387f49fdb1afc3484feb897e116a7f4c0dd029d3f9e21c845a9fcb0a1c7234fe38836180a216c0c908593f861b583969fbf1e2c3f34fdd897211827edc5d11f3d3f663c287a70a7a18542274fd789620e041ec4fd5829206027e9c4bb0c86149c1e0849f0b8a179426586969fa31f2c3da85b49f9f18ac2a54fcd899612827dfc4791f7e11427e5c5270b893f2618b83069f8f12ec1e0849e9f8b12f47e04fc38f0a133c3cf84f49f8305242504fbf8f161f643304fbd8f0e11427ddc6430cc13ee63e984510c1619827dbc52b0a5200ba7cbc4af1f2d3ed6241845101de060c1f881ad083a13e27d9c439093d3ec6313849e839f073c0e080ac9f5f03dc0b04fad8e66098a7d5c4791f393ea63da87ca9f4f0c5c1a44fa58cf6181c3304fa39db6197217bc2a705ed3e860f282449f3f018402f8f909f3b3b6c3304f9b9f261c2a7ccc6a9060d3e5e02e805b02bf06cc0af4f95835a0d6a7c9c7d30cc13e4629085b49f1f10542ff476d8eda1da474f8f8d9d7a001c1094f8b80c210043744f8980c603140564f87802e080a72cc4c91cb20c4c056806302fd3e1625d84a49f0701241044f29833e03347944e4588d21f7c72281129f0300ec059806f0faa1be4370406f82b201ba18fc26b068a0c7a7bfc52d0b891d5613583450ea93df626181829ef736346c983a51b1136361cd839f1b193de61408f77881e17fa28cc1a101c6053a289c5190d02144a7bac27f05393dce1a281891dd93dc60c981109e8b17747a24f6f829e03ac24f4f6d853a02ac2154f6b819e0a72621c53518853da620684e88adf15bc2b986309ecf195c356436f86de0db4318423b80be09c4177823a9ecb09fc1a68f5e9ec7102c1cb4f6188ca044a746c1dd1d1a3bf27afc0cf05413d7631e820486a30d443484f5b8bbe172a753c6f91d4d3d66293854a9eab0d041888f549eaf0a0414e4f55855a0c2a7a9c34d04fe0a827a8c27f03563caa71cc1ab1c713d3e29685ca9e9b06e403886e30e253d2e16b82d10c613d2620b83969c730a3471c4f47882e0e527a2c5270b953d0e37b86e49d8b3b140dc4f41882e0e4279fc03300ad3cce15382f09e5b3b4c73682f09e07102c1c84efb8ad20e5a764c1131d4a085a760c46902253ae63748ea69d4313f421741e783ce080a746c6d70e320842718c5df0d21382e3b183488fe3015c7508eac8fdb1adc71847eb8dae1be408847e98fce1e8c27a42e18f021f9a16cc2d90c520b823f2c05b1d811b5633786d48fc7018478144d9880e13623efc3ff1d711bb633786ec8fbb19bc70547d5830e3cca3e6c0511e591f160c381128f87061c77d47c18ce63b223ddc04904051ea63378e8c8b6719c42d945b58ce216d22d8c6710b6116be33885ae8a8318d42a045438c6a150a039c05b00e508e602f8238827b017409e413f80ba04fa037c05b00dd0ece03083b2876301841d843b580c20ed2038c05b00e10aee31c82ba857318e415c42bd8c720af2229c63708a5115e31b845688ab18dc22a44518c6e114215bc639056d0ede03083b68cbf18cc32f46978cde1a5a178c67305e10bde33982f685eb19cc17a42f38ce60bca331c6330cc5113e31b844e8d3319bc34c469d8cde1a722a2c6350a8914f631a853c8a7f18d429f47938faa1e4a3d2c7d50f511df63f287e28ee31f943be472b8fca1caa384c7e50e1100463e680108def1f3437b46e98fba1ba2362c7dd0d891d963ee87708ec71d943b1474f8eca1d3a3a1c7650e851cce3b287328e1f1d9438747a38f4a1e8a3cac7a50f291e2e3d2878a8f031e943c0470d8f4a1c323dac7c50f751ece3e287b28eff1f143bf47ab8f8a1eaa364c7f10d911ec63f887b48f371fc43d847598eb21e6a3ccc7990f851e5e3e087968e2f1f0438b46c78fbe1b1a33dc7ed0cf51f9e3f5867a8fc71f8c33d47cb8fd219ea3e3c7e70cf5186e3e5861a8d931f1c30d40118d920042363c6c700211b1636280109ddb02e47764f3d85de063c138831e9d5b03647564f1d88163c72769c6391da51a6e337869a9cb7019c72d4e5380ce394a72ac0671ca9393631d8e4c9c6b18ec71a4e4780ce) (ReplayFast.packedGroup 6 0x36326b0c1e11dfd34ce28181291b99318e8898dc48f77376c02887bb18c6340e1d283a91bc1318e02888919be20e8c6f1482984de3aea3ddcddb00a2318c44a8c611052140c67f80b9009e357c44880211a063bf43dd8d329a0701340288c9b0a0633fc0c380b9009e357c05186dd0e2e06ec1a18f5f0f86364a64fc2231d19318e1d288951bb620a428180a3012601446788c63053a3dea631c051009a324402787c31aa920ae14782251a1920a60288df5074a3792280c0a300a21b04414882b18c614046ca4c6380a243546c883a91b2520ae36080a3073a0e7c415850121aa3662415cd9b1bf920a60278829073a0e6c1cf882b1bd601342828501193e340a415cd670a023592414c051009e20a46b0850118c520a61348225223202ec02888290f86445a414c3ad1052064c39048298d7a1ae4415911510514466028804d193632741d485011931445e6fa850519fd44563f78ed8a22704a428d511182920ab4183510ba05a156a6edc89518c2376c885510f814a024c1ee842a9bb70e6c1d18051221e13f46ed510f80a204b4865510b912a3184028910b09fa04b48728daaa0cf419c76a510d99e20e746794ddb825a36ea6c7cddb1eca363a885c12d1b5d442621585e10b45439e6d584fd1b5d2256448889498cf183415c4c6380a2013c6af83a91ab931860288c6118c6439c6324c6380a23184633804d22124302630cc6321820e6c1ce8c6098c70e6c1ce8c6318c20134884c4fd0a0604ca883c0a5012610aa448c4eb112144163b587691c863af40028112a20714842e8853ea20314942a650ff8b46168487bc5250aa143d605180930539224687b8891025a43d287ec7730e3543ee13a8720993f1f0c64f489191220e7c1cd90f1014a024c2178de89123208c44890f1014a024c028842f1be143e639d82bca1ef43c4052809300a243dc2178c64a1ef43c41cd90c118c143d6052809300a243c421790caa1e3014487890e4a1e735c41278d7c9c67056471950f190460e7487890f3091e329e21c84b908bd2fc65f88ca702ae2fe25f8c15902a62fc2879c3a3075201446f150f187460ea41ce8051025a378a877c4c508bd43b63218696a1bf0f042e24891890e11ec44850cd9046123a862c369076142fe3ec87a321d541ae39d82b69e8741ac3314545840217642a24e3380e23d0c07e4823a19a38cc85f90df0cce028c0498051009e0e746a38823054243123cfc7850f3e43ae25584f69ce339c422b50df85d2437c726c64f1c99436618890d8a17f0bac85f50798bb241e273dc4351cf542fe8668051217e0e746dd50bf814a028485f50e9830e1ba285fd0bf09d1439e028839d0746317a872c39d0746369a841c65305ce420a871c435089d38ce73b865301460284027804d05d219ac09b82d905be1adc719834105fa3fea686c051009e34341148d3ca1c3418c15b4d9b9ebe366a6cacf5f1b29374e6dd85591ba5437e05180a1009e013416c865305be420c1568340a1bb0d1c86dc7630ff5436625e814902f9435e72f87a0a1ab028c04982a0a1a712f434850d1844a088c68c50cd85d24332867c5250af943360528093085e0144865cdb721930e6c6d550c780a2088c69350c580a2430e1128d7ca1830294049842ea17f013c026832d05b10c7e0c4831ea17b18ac31781f4a17712f40c150b99c820e5a85bc419072d42d629685cca16715b481250b18cae1aba70fc3111c3d42be1b98630a15b09bc10b4fe982d23fa2854c0490aa11ec63a5863083b3076421385168e9710542de83730791190635c86450c8e1904445888f165a12dc26e86b10d5a0c5c19e833f066e17942fb85ed150602b459987b10cf21d2c21c8af9096612c4854474b8c1a1824250849f02760ebc179874b0b5d1ec625b86470c661ec42e98ad1084e075428b47b18c1a181c304867b0fc21d3c3d882f30b5e04ec855c3af094542a65688905084e429e0e790949fef0c3c7fb50a5809e087c01280aca1471f443d3853ca1430c3c348509f8caa1ab284ec6450cb9426e30b82baa1330dfc84bc5210a79416e305860d20b542562618516a0a3195c1969050a127067480450918c8619727f7c4ab1fdd423e346868b02fe05f4022807c9fcb149c7a28fe50b8942361e083eea11717640fe829304c942262448fdc9e9f01a40338f4e9b7f36cc1cd8dbe9c7b18e471e50879a8a0e6c6a350858ca2420e35f8668a1031afc245866aa0ff1234335507d862e1aba83dc255180941e60fe8544a0ef0a741ac5075a01613da7efcfdf1fe541ce0eb8360a0e3075c1ad506f8f16113a836c4b11f3930fe2f28698986f30fc61b8155179d30d625b8c34a0d71f4439d8ed4a0d30ae4833c7430fb619827dcc0ef1f71419629f90638f561cfa82ec31300c6019482e506181de060282fce5f1da522762c5859111393036128824d181938f671e8ed29a371f4439d8ed297ff2ffc1278d1a987b148429f4c3580d2019426e84a297eb019c61a8bf502aa055c61e4bf5986a018c0338bcb02a62fd282ec4c303a205fa7dcc4ab0c66120c3f387c70f163ee282ac06900ca12e482a505b88a2416615c90578e861e3282ac4390949414e00a80250405414635d86b08ac31584318474b8f6a1d2a827c7cb0f5614f261ac06300ce01945f68ca302b230d27d4cfa90b614136339877ca097))) (q (q (ReplayFast.packedGroup 6 0x312a281d00b09f108de283823685f30be47234389830e02fc08b42378a161a42009c01302ce0e6c2818237025e013c66d90f500261b140b3839b06aa140c11b812f01aa02940498ce102f61b5c37c850f1d4233da009c6c502ce0e6c1aa8503046e029404986f5071210bc05c80d5014613ac27e8013030e03543e286fb0e2a06e40dd815906863d7c607401389d6061c05c809300261c9c3e2c50f1ee2363a37ac18701721b140b3839b06aa140c06a804f218213f437a87c50a1e356a3e2c4eb0172024c00987278df61c5462781b88deb140c27e84eb030e0d5406a8167009e300c6ad81591d4e143a1c4c187017203540bd822504d21b5c36d86f90e321f141c583891f191b161aa8167046e140c1cd839d0d8a0b9486a8d8a8d8b0e741cd86c5009e08946ab46c5817600d402b86d7073a0e6c097804f0ffa20746ab8cf3071209a4874450382ce0e7c1cd839d1bd20d54077804d02661b14281816707360e7c0278d591bd643d46998d8c8d8b0294049842f0a02059a11bc355046e059c1cd80a30126013c6a2817b053a35ea287c1951d8108de36b86f902ce0e741cd839f06aa01346d68dab1912035411b850d21ce339423487c4846f059c1cd839d218236aa0b3c0a50126014411b81670a1e43947838db68a1f0d54026816701de04d2284c1950221059e11b805106aa059c09786c682cf1b1402880ef014a028c049802118be3dec860850908c2059c5c2842b0bc2177c122888b0a1e20e4419837f08ee378a287c05110fa11dc6bc8c2882cf1b14028804f009a04bc7bd88950dea326c6af80d502f61b5c37c8f711bba430428781671d5a331a37ac051014a024c027804d074a32446aa80d502f61b5c37c842f00a201346488f711bae143c28181671bca330c0c88f608d8f340c44846c586a6435227dc1730d2111961d38bae846f0144232823721ea338a11bc35500a201342328c7701aa013c66e80a1003e05ec13486d70e4e1be47b88cef09f605443628bf917e2407c0a78cdf05da08da362c35508ca317427dc051009a31dc06a804f19ba05ec36b86d90dea1b8c05d803501fa13ec67e8cf106f60ddc03886c717f2337c77a8cd30d8a01843ff83df19f513ee028841d07464432232c051009a13ec6088c2308ca061c64c83a3192111961aa80b9006a0144027804d184e357464c8d9101aa05ec11282690dae35c437c84eb0f8a11946f887fd1841309e1aa80b900a2013c1d18c2703721c5436d8c2b02f63552615c0511b11309e2758c8a98470d546088c270746308c028804d1921309e60884fb06aa01440268c991847035486a83431dc530860c380d5017200d436b86d90dba1be437486f50e2e1f1407e81b9088613ac26690cc982313ec1aa809300a2004c0a88159182201ec6134c1186aa05441d1815900a2320461143ed89760fb2415c093002605b403d44fb89f6061c0268051031632741aa80ef218213f409944fb814a024c2178355017200d427d87150db6015c051809300a2004c010829d040620aa5bec507186120ae4158d0d1dfa347227dc4eb06aa02e405180a10126014400f81b9037605440ac834318ba2fc40a784fb05f630841a28299182113ee028835518ba12dc0ac8c1701de2df461183a5074e30a461584fd0cce13ea5bec04d00a22df4348850b0265322e27890f09903024c009807a98cb056463246c780be07843634c65816601c2381c0fd0dee1c0a0b3c0a1003e059c17d814e98bb024c0098c4f82a201ea625c1591e99310601d80b31c6530ce2a5889b8c56117a232c46508f611fc411889a9863142c3488b85814a024c1f2842a89f719fc3458d9b0a2d0d566408051009e0d5427d8d47025a312a27dcc3100720d5464084fb00a2322c6328d9909d61434620818b170a3154619801f002612240864c338172004c01081511ae2080c8634b858a0e0144026812d1866313c5c283511b69313e028804d1866317405c80a31ebe3c846274db58f86313a620c051188204b46734d99a182319661883a306aa32040288db7025a31926b8cec500ad322e61883a707460d546408c8b1b3201446328c690cce366a645cc3100720e8c1aa8c8109f60294051809300a2013401090cb1916443c62f8195085636d467383cb0bbe0f941ff80b9048a305c6b8826f0fca093c14e8d7c9b370294049910898c309540394c5f8a1a4302618c05106aa369c640812d18bd1d66292854a86ab0e6c27d8c8118c20d5226ac4d50eb21c021aac04d191204b4618435186aa0d42108c1dd042131760278051189609a413a8c4f18ba0d3486a4d99825a32026cac7430579318e1cf8c629b2736e41cd8dac99eb191c3304c81809a32041cd839f192a13ec6308c8189f60144027804d1b26357c67a8c809b2701440268d9319360e946484d9389f643d40288d9519ea364a6bcc24f1af136561348225017613ec0ca87209acf197c73e82b89acb02ec11282690dd2045c36b800100ad34ce2348225103933d6232888a98c70e946d34c6188d2222a5d9cbb31bc60eb46f34bb3874a0e9c6fb489597660e945d747bb87360e841cf8dec8a030e741cd839f1bd113ee44a8ddb0f760e741cd839f09f643d428044fb9bd613ec6f445018f760e7c1ce8c61112a376c2808c6318c222546ed87bb073e0e6c027804d1a6633d464a8d590f86) (ReplayFast.packedGroup 6 0x1f3a6c8c5230bce364257ecec515f9430683182bca15f19bc3218f909bc31e8c3ca878b0c963782856c4cf0da9378621a84cf1bc1428e18884bb02921284315862f213339242a8508d855a420632c82de9be307dc6f84d89899e362281ac49d0c61407e31b9034a03719843e887a70e76150c22682bc9fa70c440a48fd2a01701dc0e3817e9fe717f45f44fed8c9e1ab27dac6451f6902060238080989f12f41888c4e9fcb10d4228437186e242ba6cacd950cf52c7e1878d9a958b11e42418b1e8b5f148c2f385ae878717542e9899282532b1463b87810bfa31fc188814902fe0f0c72084a1030207c4313811d02520b7a7e9c4a11fa318843484c75861e0ab41938306958b00a40158c7491ef120c476c0f71cb523ae4768ac511d612b447b4ac5895e12d456248ed896212ac25988ec9a071eb43d787430f16340c15d4fcb8906396e82d8e5a920f190c32389069a07186422a4c459fb2340a61dcc3b188a05545f04fc1888205342504fbf88120f227dac5830cbd3eb60ff896c9f3f0cdc7cdc6570d61334e66984549f2318e47ce479f899e1e7c6404f8d899e41d2705c36b08220f223fdce7f1c161fea613cc270d613dee2e8877c9ee3192c36a4e3f9c7e14fa7b3c409085d3d866f186608a0719bc2814f4d8c863e4a790c6b719c53c6e87f8552992f191c64b4efd82760bda778c0ef05713b8e31d86bd0d213b6e77886609d8b11f457a4ec18ba23e4275dc1bd01591ad619b86b49d4f13243e887d90f0a1e8c7da4e1b8d72427a3e4c6710a4619143e48e1a8d6b195c35a4e6d9cda3cca732c3191db239947994e7d9daa39f476c4e8d8caa15fa6aec3730a952c866ae87f48fcb120c23c8b2086370c6c3f24e8b88f228e2733c1f70aa1396e3308cdb8fa21cec3c28cda9ca7415c2284e45819a10ba719cf9b02b933be1948cee9a6719bc6994e1b8fa2197a633c77d0f8e1f4472f8c670cbd37f60d9816299f733ec2284df981ee0af23acc5970eb137de19a82dc9beb246c07b8b129be3397c15e4ded8bce2d2a6f3c5e7162137962f38a509bc743e43e84de1889e11ac1cc84f49bbb381c34d47298b221ca26edc34b1dbe197a6afc4351abd375e00d82089b6b18743484cef8d7633ba6cdc63b1fd936663f786609b230e2c2ad4d8f86322a0a6c6c4cf09ed362e0f28550947b424432e86471479362634d8ff121d535e61bf8e4a9ae30e442bf40a3814600ba6afc0f718b7191c7df46c58d8a1a6a51bca570d3628da62cc7b50fee1a62628cc5118b61a5462c4d5d8fa63b626adc92101ee2c626acce5f0571355e3198637145935560cc80ac9a671df43e88ed89a1b19bc3be8d038fa2424267ec7d10cb933ee82b82bc99ef18d4663415d83660572679c1eb0506092a677c6b30d6219545b44ce38c9e1ac266fccdf123533860cc81da99bf17444894cdd8bce37e2663c6710ba2331a66dc45119a7186415c4cc78a423f42661c66f0c863e7264ecedb0cc5280e33986711405326e241847514753266337867114ad325e23e8f9c98c3292c2e88a52981b177c7e9423b831e08ea026c5830099142e059850a97ff30345ff4bb3832a3912192c271064900f601e8c608f771eec5d94c958d1a3f920c8c191027d324e2e89098992312ec8464c8b819e380a037c27f203500ee01d806e8fc70ff43f144d9832e13623eec6330fb9317e25e8c5e981f12e460747c587ea1f12632c03b18c9150e2e88542990f0bac8404c8189563fca5c3c6bb170d30c62ee8fca85f30a1417c4c298b7e396a5fcc6b71ccd2fc61418e1a901f16ec1f08780901b016c02f880f10022fc44064781986231dc03e43d99852177444f884f17f2016c03085cf00be20fc10082630e621e041be83d898ff0f2401683711f82092263bc019003631d612280ab079131ce345867f0d5a1acc31383010941317e0a484a298bb1a343458c4f82921284317830a9897017402f82f69863025c04c8245005a0f22614c8a71852213a615c41b050e02b2614c6390ce2173c41f87cb00b6017c397826303f62092613c6290609308e147835c984308041314c1183a24252607c1491039300e2cb8669058a15ea5fccbf90bc221c25fcc89f0b9e016c02f88710bbe229c41f8bf19f3e08047d687bc97d30ab416d4baf86521aba5c3c32d21612e1629385dd0a992df631782de852b093414a4b69882a0a1c2e085fe912b078485648918d721ac2445c049021921f643e8b590bae2ba243ec5d30ba22b8241cc4bf08b920ce32686470c962da2415c6590a4a15e240ec43909411ffe298802e8ffb190c74586968f8b0d9c1e683b08e4f15a485b45fd83d6394a2fdcf6706810d562ef8533077e17120bdc5fb015617f20b3c1c906261aec1ad40938bae14f2026c6450a3e428c32f40138126004c0b3804d073e0e6c64a40a58992060a049c0930026059c86087268127004c0b383550f8a0e6c0bd87fd006a13f428684eb009a02940498b7d18ea325c5f480b903163c6c62547fd809a2e1a0bdc39b09fa1434026817b0ffa062c64b47fd809a31d20bdc39b0a1a01340bd8c748e0b08941348e9282f70e6c27e804f009a02e43fe8c9718fe2fa420190f51056321c639826902f6017438247fd817200d42758c4b0796441a3e2c16700261c9e026839b073a324a37ac6970d8b3824330450b8076)) (q (ReplayFast.packedGroup 6 0x2b242ea89b893371a8c72491290aa2006434580c487870f0c50d899a818b05f40c080c500f93ffe31e85251ffd3e767d28743056e184c3068f9c937744ac2e985d5137544ae56b85db13c542a658985d5139d247626485e122551a8e316852b22510ad614983468147452c26485e10622052448e917f0d460c1c184862f0c5a0ad403384a5014601e48548180a2ff0c440a4891d22fa13242f0904509d145f604d914ca08b10341dc83e695f7018c0348091013e411200ec065003a45ba579caf30902121c57d4b25804207d411e80ac95e72bcc2428b2495e72bcc23f8b00a2f701940129128964b11dc5924afb88f62bea8bcc6330ef945de20984151f1d44d62639134a2eb104c2745171a2e2250a8b9c595128545c62c58a50993b18cc64e4a1b8bb6286a8b7c3070612019c8b5516d80ca019c184516b85660ad4017516980ca018c0c0469f86120c1c03386290d3d39ae31c8e6a9f4b1f6c7d24f918c2618347c8516787de4596064842ea26b10e489a502984f6091234fc6bb0652398418482870d5d028e0a4831122960ef434f86a32052028c7305163855a0cdc32b912d05c545861828c290c61457e35d83290d61457631e82b30a5618c28add15b0ba617544e1515b93f2176c576515996da17544fe513b898e44ea89ed13d0ba617544e0515796d617544fd4ef18866186477850dda1ba1a6288fc327223d45560fd82b6a2a717544f251518afa15ec8a7c4190721453605381ab1cc1452e31e85e11c3d1ff6267847d0ff93bc6778845ea29307a410147b18ca60ab418887b0a277122c89f40b7862202dc851c1490fc141a625e818102fa1e041dc8f889c1701a42088e0b20c3402c0564fc98c721f1c3e58e5f0e5e0aec131806b20c1309e07781ad02f91f861568337060d1e7e1568337060902de61384c9016e1e7c5ac8b4d162612ac188863916da19bc0a487e109422ccc703862f1f921a6a6fac6510992052462783bd077212842fe8f090c5635c2677c75d0695309e25e8129189d1e7e05b8e330f3e309c5a68cef114a44f44fa8df512362ba455e806d0366057c0b14cef8bc233bc58984ab123623dc5b5479f9c6602dc5a6879f0c722c4c452913d20d11e7e5a68e33016e12ec2f090a316262db489d8b6b163e246c6fa8abd03662ccc23a879ea2772c4c33c84831bea396a851cb4d016e38cc58984ab0c7241a66fa8b6d0cde1f1c3c38c8116653fce2928fed8b02153a719c4bd189e04a448ec5e121451ec618285fd2275134e2f08550816f10e425c8c0f094202dc5a687b116b2309c09d845f08b603bc48d84d3091612bc31c8b5b13ee2afc1008e328f6302dc5a68c27181e12e421c84a1027618fc7f9913d114a1ec47f6906912391ec635b864f19c63e3c17f87b09fe712e421c8c27181e128409d85e119de246c7f6cb6b09a7116c239845f01de134c55e49119fee0c9c7f940b7887212e422d80b712213f0612a82bc9223122c5b540b7981e12e421c80b7169a2d6422f845b1fda11cc077865b1222247a05bcc0f09723f0421c84a1027602dc89e8b4d114a41a289ecae90bb627d2452c4af095a23c205bc069077a2d3489e8679097210e422d847308be0f2c5b6891b016e178409688a4a27b12e421c891b1fdb12bc83448a5914a2af47fb81090242362c89e802e99df1d646774f8f8d6e3fb2677c6b70c9e338c35683391f1d309e1878cef0d76309a834c45f08b603bc239854296b32d642ec89f48a87150c303861320d1451e76c906b9c321f4430b906aa28b18348705143808a01ea8a0c0ef08e6378e6f18662a27f041c230512593f217645ae4e3382ba1c2c3878e5f0cf6184c15d44d3895e057471984d30e15057e31c870b0e1e397c33d861305710576257815c816f190c0d990af0cc21f443ed87090ec6057c1a58259016d244648888cf224a247289ec21906660b6289dc2e917d144e610081ff126144de72f909aa26b041c22f5133824e1182898c6590a6218c2897c20103fe24da524ca4f19ba2922896c5fd060943063158627218144ae03c83f0a2530c2c18382850489150e3198542a24f18cc7ce51258c8608047b050c1843615fa7d1c6331f45376e0d98dda9fcf10c43304d5989723f9a2a1cf910f8e134e3068d58863707ec4bc40f5a182150a05bc1b30c8619843e887d90fb61c243d1876302ba057c27b84f91cde03d41fc84d3016e0c6a832d06505792b5656a84ad095e23ba891c4b511752b5656a84b5121123668918a15096a2362891c4ad095e235246dca17096a236a890c4b908724076024845e99bb179c2d78e9d2039274631d82ad0ca618c24e5c9d1138e272c66e89c49b17362c122511f85ca2fa288ec6390ef9446e1008c72a2330ab41864e178ba2385c84b51178b5e3a7488651138bb21df2837d0970f5b41bc3d6492b840207fc4954e8189923a026c5c52b1b15441e3a19106a21f0e0480f510d8bce192434b510983fa3862883c60d056d43e623c8b2698ff2f542348bdc98e707ec4b54c5d8d16317463f841518e5309e1948c26a0b3416422b4d0381ee12cc6818542a1e307fc49c50e9866a4022873c4cf0d2d435632982e705b5156e1c5858908fe156a866c14b0676128431386b09ca710d4729455b8ab61982863c79b0f9d156e3eb87b30ab53e9e0d68fa69bbb0c1c33083171bba) (ReplayFast.packedGroup 6 0x13b42798699095642bc2e889d71366133c3af853922291a6627986430d8a2712279c47d09062712276c4bd0292190c18885d904021a6425587a508fa13cc27687fb15451e963af8aa90a421ca44a9475f8ebe309c7b046998402176425e81490c8619bc31a831116d21f1c3be86d50c2e1e943f984cb099e14fc34c84a30b061794705857f16591ed62638311066e458c32b81072266272a376ca5713ee1a4c3548311029212f48ba83070c4e18ac18b8333066a1bb44cb899508fa362461391888ddb0c440a4830b0bfa08c48948021060e0c5c25e85d90dda12ac7dc8a291442402c267900f0d3a0ee42f285e709461bbc51346ed8d2619bc31a877d0f961bb43f987b5099628dc8558ec093ef295c4fb4b25899641d2354c1490d521cca569c3370cae272a52bc1490d530c44183863f0872303c8ba86a90fed27fe2c8910893ef1ccc319833b01462c6c255848313ee27e4892844b14ad27de399833b1636120c255831102920c2c11884bd0c6619c42e887c7198e1e1c1d784a518be10cc26590988e6702dc0518b5f016e2d44399898b829231d2399c0b706763c2425589f70c6a2dbc188814913160c1c399831713fe1df43f9869b13b5262e19d862f22e91cce05b833b16de18d44fb8f09095619ec399814906220c2c1188ad314aa2afc62c898a95a70524188830b225200641838317016e27dc31a833b16de3c2425587c70f0e12f45b88b250252031426580ef1fde2b4c1c086d50c161152592c0b7067627dc188917b02920c1c1858231225200845b881f30bfa0c5c72484bd0c6a402c19a8b2507723e1462f84cb1c72105c34e90c10bce3dc459749f78bb217444fb4f09816e2c6274ec0a3168537d605b8b5e889708047ce44498eca1b8207ad01b0892112c07a4ded816e2d4201ac035044a3dca19dc311214502de05b80a3168602dc19d8b4c93970ab48968be8904701e4052433b897a05242e880b706220cec8ba88230c5618bc8bd8307061644a47248317046217f480589cb164a0ee462f84cb0836105c86089e10d3a2d4a4f0cded16a5272e0a4831122ea18bc18585fd04620c1c18b917b097a37d421f862b0c4e02dc2e880a9037a45344e5817f094601ac1d78ec10f7a1ccc61089e719ba278219dc4bd0c76028c18886b70d220cec2f14df5816e290a67bc20119ed004600884010eea0ec267bd0f113411a762d88e9d0d393166100829304bd2d665ac85d50ba227b25b4c2011f912b26083848b08b9292662c85b18a4216c24e5cf091ae102de56480b7104712f40a4831122ea189c3179129061600642fe80c5025245f4274809905d201f416f811d02fd1fde8139128816f12f40a48ac90622208c313862f061617f405b917d09d24114174919305be0494090817c816f0c440a48ac9104618bc8948439097a402c1838317061608c401084330146128c1d78df507722da4849817d02fe03bc03580b7232a1fdc52484811f791fde25e8149094603bc8ca8e3b075e1fdc4e584ab19ed272e76087bd0e66418461089ca8fef03bc25e8149094611cc3fb5195a2b217548548fef13b129263388a490c723ef425590369f7b2c3466e8b048fef0ebc2e88ec10fee1ee42558fbc816f02dc52947f7875e2c4c76087b50fee2c6c34d8cdd15ed04a625e81490252128a8bac4bd02920c447e284a522fa45d28c9c6270cfe4646174866aa15b2c3457a864b2159463e25589cea31326847f78996a0c328bc5148cdd144d208e0a483111f0a3f141dc917d09d10cee35b863b1c3e13241888149231a0cec31790611f0a3f14184806907c2132c273833902fe208c0e380aca1c3080461ed0e11879418615982fd23110cee264918d062245ec894830b060e0084142833b20c1463627283b90945462e1b78396a0df0e04837518997f20a1c1224e098cc2382434c4c038a4a300a8c3c6550d5d330e3198cc29f8726745078e4b8526250a351c4811f86392a051c0a315921a8a8c1c37b203d42662288c2720e93fb617486689c6714944cdc5e10a951a8e351899a9b1745d425246a38622052435185e1055a42624cdc0a305d20c440a48e3301460ab43298d8b0cfe460c335812b13352b2619b87b081472b2452c831102921f840514fb9895a12ac50940a39fda44d4188814901462b246ab84bd1c66132c64c913d14563ee464c8a2b0956120c83a5183862245f484790bf813213a27f6d13501462b245208671144628542588d57227a460a7dcc1ad1f7205f234fc3290d3d2b26188814915923fb43f080a3217d2dbe337867116dd42fe89a8b190622052425e82ad060e44a418b8019018a03bc5b88fef16713fb65648b509f23104c1e44d8b86160c1c1428d8a9593052418887e1159139861bd8e4a98ef12c456c4ac98622052435184bd014644d471984cb18ee44f47308317159244f48c286ed16353986188814922fa0c240338e791cc131de7f68ad909622d4c4dd8149097a0c4433786ed062e0c24183862f054a129463b8e6b01de0312564c483095618e47c88e5b1f4a03bc3a1817d035a42fc5644e33829212f471984a2a30b12b456551839f5628c28c0c1e520512b263318ac9056d45fe292854e93370c444cd4fab8c8e3eaa895c4cb0d613fb689a8afe8eff12041bd8421089e0f5c3bf8788959307dc7f64a1b9436176c2e989cc9437)))) (q (q (ReplayFast.packedGroup 6 0x324201dc0b30075338e35b8ce293c712f44f14a998cde2a62677c6530d7a0ba483f4c0384f23a8a3aac1890ea90fae3288c0287d30fac34583e88dbb1c7c36e80570006084a12dcf090cea096412d8cee9e131df43e3875d1cbe3f041a54ee58c6a444a39ec4f51fe21cf2720c6b9096e3902671c64f0d5a0a346714ecd8caa17e43574ec59ef21aca760c0f71da939862588e609d77122441c4e9d8772127a73fc281202d0cc6198832f0159390626e851689ef06cc25784f68fdf1fbc8484e0b812e3b32704cd99053937d6031806907dd37be0328069094937767f08f6307cd1a8e25586a2803b0c440328067013602747aa801c8aeb15d43184dd9862607447be4d818cb215f26b6c4ad0f692756017814522dd20ce41989d48fd3133c3f44d6b846a097a68ac1072111316e0fd8c5a953319cc3388a98960309347994adb80ca019c185477f86320ad21ebc3d7160212b456643d7895612c456d42e1884212ac3bf83d70c220b8260ecddd1bb1301e6b5907b1a252ffe6ba8d81049e3072581cda11b5e1a546d94aeb97fe35b460382551a292b765758b0309622b726f6c1ab060d25c625589709bd712ac27c4ddd9bd61a546f749e3828e278a6d2c4e90945366613d82810b8d36260148f869a1b18cc6864d578a521542697c0d50225281e503899e8da31b4415b4d299b0208946a64ceb8c72355a663c2db024e0b8a64bc289043d317618c834898b70ad47fc8ed2984712f46114c599b4a373434a8dd0984711040a38c23184f3e442524c23897a27fc25083c9028e3902607c14309412dbe32c8b290c612da62ed8264947b28f48688d0a96b70a4c12e4b3583f608ba598c1fb1da52cbe16f80e70c61295604b80950681281e503823514a92ca61578b288f9318cc3e44a3d845228f2594c2b1005d2c9e145821e964b190c70446f58c861bd2590c4ad084213e258ac4cb13fd0bd618c873d1dca0bd2575c4ab095a2b3a55bc4cb132d295e53e8ed3145d292631782da948336946c0834519d50bc618c82f0947b434469d4a37897a050c2524a2988422bc206fc0df01c218c2513c1c71d7528860ce834093ff12f424f49f79a363b6211dc1e10475278e22084a093ab191459849c58c6611e483649b3884228724cbcb2121d921f621f83c88ff70a0435747b988fe28e211ec20120c9070605b8473055a028c1888149038239741859129060e109401090e883830c440a4830b2252070411e87fa8f63121423f89c48a270f7434841c181460c448be81c10a251e96321864716751d7e100914689bf052425240b7816e137c05184c3227d14e66898d2f0b5a34a226fc0b70912028a05bc0b70897028c094c6c103a20c441938f2e81eb0c5c61140b7855a2d6409480a309860c440a480b7060e44a418584df062e07cc11885fd00d61d7c22580f51f761f4429c872b14a630844fa40f594b627f45b68b3b0402191c07a444b889642bc52986430a72292451e85e51bca160432c857a889718d452d844b13f91d7e5558b1b139e28ac10086430ebd1a763378671162d04a6156812889db27ec1008a5889bf028c2618311207d114e3958262825302dc229887d09da2c645b78129166a2bac21a84b10f4904a61888149061617f4118912903e600b418383171632028c26181290996136c1e484a50866189c5b8869d0bca179c5b28aef0af612c42c0906e88a71ec42294141862205048be445396d62c6405184c306220524183830b04620a143fd84df03823f1462f817d08660ebc0778ec10f721e1c1bf845292a707f44b747ff862205243ff83068f631ec43ffc333066a1fee188917b014605248948e5d004202b41dc84db18bd1fd61be859320f11e9658a910f15d513b618880a30986178c7714339884e109405640b781461ae4188917b0986052426e83072252433462f8fd30672008462e8e5d231a02b2051c4ed1d3a13b405b80a30f4a2d6c3ff87f509561fec58347ff88fa2ca23fac7f50ff70ab452b47f5855a1e9427680a3160e2ca421a833b16ba02dc5ad8311029212f418383171b12309c62d47a5855a0cec3d287fb14ae12ac27680a306221fd45868af50292190c6ee47fb94ae028c27687a50fea0cec1888149097a0c1c18b87fb0baa27244f889d51fde309c6c447fb862205248948021060e0cd41998317067645d4219830b097a028c27687a50fea18cc33887e7215a1e2c22880ef02fa41a40d68b2518bd1fd65628ec48f6b18cc64b47a5814637d4276c2ad09d91cce0838699898e117a276c4ed0d322d32394d1450a7d1a6639987a509da174429086990c861ca449887330d32190c3d282010ba2163c8a3469989da2d4c3da86988a5f14bc3ff473389da37b234cc7a509da1a644f182010bb21ccc19d8b4f0c86451c2c8897a8d33262c19d85210ba21ccc3d284ed06220524183830b062e08c434c87f50c861ca44b4847912e51fd687c8b028d3312f43fa86430d311fd64f38ab7164e0804323875e8f4b13b452084ed13321fd43fd86430f4a25023fdc4ed0676291a3fac4ed016e29123d2c5210ba227fa376c6431b3113b64c584ec8d8b1a6c7a687f48d5312ac51546998cc214e63e887cf0f6e381c7608e7f075e132c25144ed94ae27dc37686a90c861a4c1888149097a45d418391290616189c315831706660cd401082310bfa) (q (ReplayFast.packedGroup 6 0x2f3a5fac26904de2f3478c8bca859b103c35584fd09d10b0e5ed82c307522f62161cbdb16ea04e416682c3073e2f545f3c36f1e052f8e1118bcf05922f22575c05700722f4a52acbc1138b0b245e74955858a2f3a49dce3b17a9003e3798eff0ef6003c1db48b180be3582454c39b17a5228624d8bd6913b0e9c5e948999c0a2632447c7211781221e5e781270acf0e7c5ed43658ab20d94202838c8ac3159c2b048818bb2175c4e1487982a630da0dbc0b9036d21de43b8251049a2f9a43bcbe3049e31ea436c4bd181d219e26483e690c7017c85a485f808a043242ec85d1a5a088c6a8485d844e08ac6854859838a145242acda501592126074814e908734246884813927624ac4aa47b58bb6098a381c6531fd90bee17d8a548a870ba416c42998e0604f2105c601105505c60348063004600540338065041603bc0b89055021a434425e817f094a0c4431585cb209637d403480670b96213414c85430f6a204c42c847910b9204e1538e6b110211e4258886c8f6b204c424454385321ed442882991f9230e42a184b110ed1ed642c884310aa12c472d45ab8c8e271214fc1f71b2905c61058023002a05c482a810c82e3082c14c81cb02e222848a391950f69082e2d5820b20aa0a64450914710a2220443988a90962174c3da8c3511620a7c44747b590e622a42e9867120aa220425888990f6a223a426c6730ce2217a420c84108f2120c443484190ee11f443c429f88f242ba105c4bb1bea01940348f850c5e12ec04e809b0122005403380250cfe1a342f09169061621041058863109a075c61a8867053e22c41a0831915d5213604e809b012236940ed82e5065a41da409c47910991fce21a847908a116ae82a806300ca05e414c85ab113a1fcc440904700c601940bc8633013e027442888a9102603dc3388bf517f612cc61d45aba0aa018c0328179053218cc04f809d228e21444548813110219c45fa8bfb01ee12cc2d58c3b8b5a30ec3008c3511323f7c44748078bc241223f9d055113a411c14c863300d201947a78d1d0d16177c2f285ed094621cc45884cb0cde43b43f9877d096a12c4403489d913a0a6261cc8551f9221b25fdc06900c601945fd8c39195205645f94c3980d2018c0328bfb1871411e2e78f4f208d41262628df49e77130c79d48a19142412414c4da5813e026c03480651b4942d613886cc8533027c013839105313126128824f18912b6e1878ada9a3b01a403390b4853322b441391970122027414c822b045a00540128203074234728cbc58121053426113822d045634228cac5e11be9464e1568adaa31b16041748e4ca1e743cc60b4aeb80c6019c575518b89d212dc252518980ce019419b9118a2fb027c04d84e8a1f3195429690f89137131444d84d2a2f719c42e984b50ef945d6015843f1f0a458e770849ea2c319e4878c59121e1453625784ab11f1451e03380691e894516257877ca26744cc5dc513f851a171a89cc3a3176144ce1ce8bb4a25b049416e512b9e2615ea892c941147e07f44cc431ba2720c6c4ef51158c2e0ada83fc63d0c76168a1efc3df019241fa7ecc5d91fb1444e0e8851483bb07741348212a21f1b8c03851098cb20b8a181c3030932458283ec5e520f93f66100872899fb3f6467e50f98bda15e2878c1ff0e5139fe20d8e7ea1d317b47c750db8782317a622c37b0962175c2c78c449bdb106c2098f7e9a8306946f64d119a2208941118d209a2334441148d40a1a31a2c346817e8ebf190c2ec875ea15718fc25c86909ea33e3c7a88bf88f07438c21a87829e171e3c235458788363c2a0a9d0ab0b0e054a866c5e10aa542b606e80e1094142ae0ac8152842b09d410a4a498c4e2922851c17b0bfe106c3584d8f88160e52652c6bb06621ac25fbc63709661df25abcaaf1b1e2cea0a9cbf702a62fba2c3c1571949160e2c18587131925164c18945040224da526c1fb03fa29322c1cb571302160c4c34b578b1616445ab458796be161c5b245938b262d7a44ec89d104d41ee01b907a8597087c1658e829f07025c21541e983d23e0a84cd02b0485425e0d183011edd424e1cf83a118d942468158e54a0ff1024215507b8452015a83ac095015210aa837c48905ca04e2770c1a5029d2fb602f805d17d904460c38ee1022141b629285970a9941ae004800f1dfd38a61408f0d1c513fc62ee8ff0a0d3101c2f5506787823e12832c4b709ba1282830cb0d09122d1a394d0610c121ca2830d06b0cbd3e4607b84b31cb51b4e3698cf48eb319fc3ac46c588fa1b1234bc6450bce1a5a1b9c62b094212941b98f90a08b177c6cd41c383860cac1ab503f878e127a81ec7431da5409e31984b51a6510b61ef842ca03708fc05144fb8332053a0bac17509f53aa60ce8ea8a01f0b04165918aa017091c12181f30b893fc629385c6903b12e440e4fef9daa3f9e82b8c809f970c5c8954fc98c8e419a7e2c1490c5e0c1a7e0c4ab1f953ef686d8c5c9f3318a431381491f8a0c447cc4f87895a1df221bc0d5086e11b27bcc14906220c1a7b8c43508d53d8625584831fcd3d56316862505bd3d3633982a70d913bc639d8673054e1b243be84a91de13cbe81e865c9e1315dc5934325831e0c9226fc4bd09bd2b2625d918c898f131c56445b18ba216c2608c6c118213a8e2e89096807b02d401e4c918bbe) (ReplayFast.packedGroup 6 0x2bc05e80ad17b2102c206840917aa2f745eb85590d2a04442318bdb010e1efc3bb90690fc604f62d282451795021e05e8bd9081a2f7404386fd0f2e04f426b81b1024a2f12088d0230ed61362046cbe1011a038c5e1805d010a063c4e28bc902221bcc3bd8ed70f3200ac0dd8bdd05ae15645ea8fe11e062f5c1cb8bd885af1a5404290690b4a0b5a0ddc02b1e9204fe4438bd4822310142008d10811b2f84071802b0aaa0234312865505ae04442d2855517c22f0c0c7831700ba02140158017003e00a476b808f0f321bf438b85eb0d2a2f7409f84131bda1734346916f048504fe0c780d3003e008c00280ad09d213ac0ea813f178a0c640dd42d781c62f0c0c789c517920214014824517960b5c45882231b122f1a046cbe101c62f0c0c7805d01ce039404280d300522dd4318852d048a2f2c17782d7011a023a16bc02b02230fec2028bd91e062f52046c6fd027d02160888be1010a2dd415882d70882023216bc08504ce00a410f411184f22f444aa8084811b15c42ba408584ce00ac00b801f00462f2413b8be106462f64042811122d602342ff844116ea15bc0d2408d979209bc5e5827517a20444180808504ee2f840468bdd0882342a046cbc904de2f2c13b8be10b822f5c2d2827517a204441808bc305da0234069802b03221c1c3bd83b706d2453c5ea4111979209d45e8826f179600a472a4085803e2f241918bd904de2f2c1348bcd04ea2f4413b8be1010a099c0698029000a2dd420d8bdd06ca1ad4754834104960ac45e28343069a16fc2788b2f05ae04445e046b584ee2f8420a8bd708362f7400f832317b209bc5e5827517a2034c176830117860644383877b072f1f145e9436584ee2f841378bcb04ce00a42f98244864709dc5f08005081e2fd2166c6ad0c4a171214ac02d072509ce15790c1226107b61fd840508022f645ea8bd700d21f320f5c6570d5a1ad434086830306053a0e2c693178a061c0578091179a0a2c00280d1179e0b145e88ec9068a0b341918bdf0ea615ac36d81a7a04a0e5a000c18701a600048028c3b1dd906961ce8bd483432f440c98bc10312048c5e2419f86ca2f4a0cec2811da1066e13e829c83333a7c44a4005800a30da050c40303362f52002c0051792061444e8bdf01422f440ce81a303562f145e18bdd017201740cc8bd503362f3c7b28bcd17a609a411280391d25066e20383ff17c207ac5eb419981422f440d18bc300ba06ac5ee81a7178200145e48185014e100c2348d650331028644e8bdf000a2f240c280a9012a029c13a819f178206840d4819b17862f745e2805d017202845e681c503da1c440d241ed830a40843748bd7080e100c5f08bd503d70dac39341c586863d7a050c19f1782066c5e280b9000a2f240c280a9012a08941a280a1034b06ec275842e8143067c5e0819b178a02e40d08bc300ba06a45ee8005179209d40c287110e2e1ba436e84030aaa02845ea419f800a2f24053819f044a06620cfc0051792061405390fb017606667b58bcc81b340ac12540a187fe3f845eb4021817641ea002c9c5000900262b6821e800b2f040028bc5033a2f440cf8bdd03322f0c0048eff17c23ab420382790dfe03643ab80bb180500265e2819d17a206645e180090152029c050809b16e62ddc0f681e303d62f1c5e5830d05de0714513894b116a12bc0b1870f0cf6094c4944005801202e40028be11dfe078c0f58bc7179600dc02b86d70dbe1be4367802117a20a547e44021830a068c0109005022500167f68005006e3c645e34005801202e40c281a500ae00143f541a58012061405c87f11d262f0c13c81a317a100260c280a7001240948188bc7201e2f2c1148be317c2017c1398bcd17822f3c82382c51ebe06945ec8bc51a3a02f40cc90050d99002644e8bdf030a15542b5856d17c22f5420280091782069c0d081a903362f445e18bdd178a09e434a805d01721bc2004c89d17be15ac5f0856d17aa10140048bdd0356067c7845047979e08a45e68353069a3c260d28bc480132f542348be10aaa061408a87010ede0e3402a8009001a1b3413c8f4e9dff029c10f856b1e123bfc5ea500f978e08a47e4cfc917991dae3cb876a9fdb10142008bd51fbf38ec5eb4c0398062f320d2c89d17be02e45e880a916ea3c645e38229179a2f3c7e48be1034a2f542b6900e9f9302547ab41a5830a09e42028fc908d22f740d28bc3200a01743664fc9a20a3ac402f8f8580122f2c1c6855520613c6644e8bdf014e42cc75ac8a917a90e5e83d8bc6859b02e41a2822d1d6a0c8a06cc0d900ba061436640219e3207ac5e581e3178e00b40128021216e2f54234846717ba2f6c20d8e390d5606ac1cb8f35059a03427a7c95517a13b261358279179a2f84067840f1e25085e177813e8017064c0038ebd022e3b2c0058216800f00140038ec89e7b0d1437487111dae1d5c164831f1e7a2f041768bc30d9a06dc0698c3a993f061c64f4f198aee2f542b58eff87422f7a64fcbc103120b4c5e84397815e327c5e480971dfe2f541cb821e9dff033c6b0c39d17b10e5e0168099072d34761fa83f71a232f5c7f08bd4993f09bc64f4d0b83561aac2e0918a9a130e741cf8bd909fa2f6a63dc2ed187705440a74c39819e30de5ec8c0f87462f4a5fdc05f04e23af2161cbfb0586048c5e74bfb824e))) (q (q (ReplayFast.packedGroup 6 0x2f2413e856d01cd02f60118bd9179a3ad40288005022602f41fd83f517c22f5c1408069015902f609e80e9179609bc02f802317b202f45e68111022d04f65e78bcd1ea60682089cf0f1799008e5e68005113a2f7c75a840b02262f24011829a822709f42b690a48047227475a840b004a2f8400280511e2e2f2c0118c8b0796044408983dd17ae2f4c20085ad06ce0ecc3ba8ecb1129044e5ba8351179d04460cd8bc90aaa22745ef8f57053a2f84055855917aa2f4c2ce8fe107462f6464580230bc20fba075ce83043d03a65e6827b0539039e00480e587562f7a004c295001102860508bce81a70eac0698bde814302845e6827d04e2017c64f80b9009e00141648c0f17822f640728eb110c640140328f310f9a31fa072c0cf04fa00141f981ed1e26007c5f040a184e2017c64f80b9000a0a3c000822d179e2f7c79e8bd3073602845ea8bdd01a715b47a34001993e2f3405d800512aa2f441a280d3179e0b245e08aeb00021faa069c0bb05da0c7c3a986db15d502361648138810f2f040c9888e810b149c2a8402597be00942b48eb4804b2f7c5e780250b42199c5ed4083819a103c7834025874a2f4a011c42b098210ba007c0cf0339002e5e2800f001643d45e6400f803e001400782811e55007e0038025002a009c034817117ae2f7c1fe8bd50ad242e2005c04f0015003e5e28bcd001e0fcc00280ad0f862f240e2801f09fa180c2bb856b21262f5200fc3f3000a13a2007c28b00171f0c5e4400781ca2f540888bc3000e100c1fe88a117b9001e0888bc3001e2f0404280d3003e008c002800717ba0234005808317c2053420d80ad010e2f648068f31178a0e245e6408781ca0692041c00717ba002c0888bc301ca2f5400f8083179a3cc46b0408381ca2f540748bc90ab2001c5ee800b010e02340078bc1010a007c0118225027e061c09e8bc4801702340748bc901ca2f540078bc1010a020c0738be10ab2002c5e8827f050a2f345e5822510521c8c3b7819e810702340748bc901ca2f540078bc101a6020c05d8bcd050209ec0898be117961bfc2ac819881cf02340078bc1010a034c146828717a22f2c0c98f1e811b03a45e4800717ba03945ea808d0176021c5e6828104f62f845e58559112a43f4075408d81ca2f540078bc108ce2f6c0038bdd02222f0c00f8023011a061c0c98bc517a2039c09ecf291ac1039e27f809701563cd4197814719c102360038bdd02222f0c046800f01ce2f0208bce97112903a60038bdd01d20a0c5e5828b17c2017c042827d179a02ec0078bc105122f440c986f30ef603ae0888bc301ca2f5424d87e317ad03a60078bc1000e2f74043808501a603a436681931e9d03a60038bdd02222f0c046c0611141021e00f8023000a02bc05e80ad081a2f62003c0071792021c144800f178206540728bd508d204445e180eb01d202140698b75011a045c02f806117962f5c1808cf30b860b54318408d80520232043c007179200a404380bb179a09f4046c13d0aaa087a043cbd1010e03945ea80d3001e2f0428786fb000e2f240ca846902222f0c0748085022e2fec5e58283029a2f8416e86570d2a224a043c0e517aa034c0078bc10a1e1c043b786fb000e2f240ca8469010a021c08b8bfb1f09021e0888bc301d62dd405d8bcd04fa0b2c2aa813c800f06445e680e517aa02345f08559010e003c5e0819508d20214069813d000e045a043c0e517aa003c5e080d304f62f2c043850e811b06445e6800f178206540728bd508d202140698281011a045c0a6c111178600a402f8061179605345eb41918176003c5e0819501ca2f542348111178602140148225027e15645f0819100be01845e58bd7050e05362e0814d049506460078bc1010a06540728f0117a904fe3b6906b071904f60728bd5001e2f04069801f0046001405780bd015a2f64206840917ba2ecc5eb41118276003c158844101d9039e06980850d990396072841717ba003c5e083f3032a102c5ec80bd01a602142088bd700c21b32072c02b0721021e7528894801f003c055802b072204fa007c00f17a20b1c5e7400f81c62f0c02e808501a600a40c78087011a044437e800f07e6106420d84150de62f545ee8bd70ef606441b482ef027a0eda007c1110dfa021c04680e31786063c4e28bc900ba039c0728085005200145ba81bb0aaa15bc2b08bd517be089c10b8bcb048a08ec2d285c117ba2f5c201800e842f063c0698216847709142e085ed231506ee08886fd010e02340718bc3031e27145e480e701ca034c015802903760b5c5eb823b048a085c5e542d78056021c85b8bd5011a038c5e1805d010a063c07280e703761bcc3bd81111df200a41b482d7048a18145e5869306490b5e2d283b6847716942e0823b179506ee0dd8bdd080642dc5ea41bb96ea42dc5ea82d707fa2f5a088c087011a038c5e1818f00ba039c072808516ea023c08883f707ea2f545eb856f1fc1044601580e501ce021c0718bc3031e017404289c5179202340478023003e00141f981bb17ba1c7c0148b7517b23cac5e6822502222f541fe8bd705ae15544148bcb0b82091216bc5ff0c0616f4352863082232dd408841bb96ea100c5ea81118ade42da046c01f0046001405780bd015a103c5ec408781c62f0c0c789c517920214069801f004600a40028be1011a) (ReplayFast.packedGroup 6 0x415c15d46ed86321bb23b7c5270d1a152a3b6c91314962c244768b5e8ed704ec7e640d98c52188c31780d88ed3458c25247578202042401744d9819a13623aac365014515be23b856e8e7b192c8734727877a45d2391c5d51ad51c860eb906e802f00a400b41c18a6e070205bc537016d1c7e2598fae87fb0ff486245a58c3e1692388c0cf022913fe36084fe8e0f033c79345878d56161a216c0631e29070e204842c804f0b940e14015804e0052365c65b0d95076626081d885871ae4161470189723eca37fc05b17d90b8631b82e08dfb18dc7d546f986222752378c5d118791ba631c8f9c8dbf18cc7d2455b8c8e156a36ec0bf0ea9005e00b8c228d9f1754870401d8bb2308200ac01500391b2e32188328d8f0abc89846b5896623da352c4bd1fa5076636081d889ab1354697469f809239ca307c27d202d181614385c11f4117ae3138b7c8a03140436345bfa1ca36da2d2c6250c5a06da2bac4ad0702120c67e4571899e1cf221bc48b232110c6187869e85631aec15840fb80121542060c43119e9010e21a8647090612ac3308f610fa21f3c3ec87850f1e1e8c3f990e308da10dc27a8043030e03ec06086f71e7115be2558de084770c4c11d41f5843607d22b3c7a70a3a14f22b0c4c31cc5157e29284d28a8312c48c1450f8c6634ca27fc4c322251366207800689af3b7c62e4467890a3112231c597210510667da87d11de21f3a1fdcd77183e093c6c343f996ca179c5b543f7897617841de83ee822b103c2174057816200cc02b86d70df20654234811487eb062c0c487ee876f01b425a8e1304c9031618884bd029203121dac5db22890ece2e585c5050e180a141c28310ee2f921cfcd8911150e5e12081f4871b0c440a4912887130b7416f828901d50dae3278c8686d318dc81b42b185621ac21b2c5df1c3d0d663198edc86a30ca4158915e810b177404243238c721f2c33d87ab0e860c8a192c5d904021e9c39d8323a22a14fa177c51d0c1230fc2e342d7811218ac83342d59a363eea165c47d19e90b2618c869a8373061c0dc40878a4e02242f080851922079402380868587195427085f70d590b06326878f0f36442a158c6bb06b60d6473f86ae852b1934816855e8497092c1348960850701ac43b8c7904aa320a13dc06b049e301a138c36f072109a61bd902e84970dfc81742458d82428211dc2e52085085e32a86b0842708a47b941ed87fe0ec20e2c17f008a05f20c0c049008e06020ddc7c70c1e14f20dbc36f0725069e2ef90de832307fc0c882bc834b120c7d141a19afe0e8c6bd419f833e08a41118cd6833f33441128cce833b3edc2a7419b8f4e1cec84d853e8333046c1568df6832f183c70c4191a0c615020a6c4bf0a3504fe3038c9c827b01a42099014822f19fc346835882270c3c1ad41118c4e18bc16e40e9964e171a073c4170115039612e80d38e6e0ada05ec5dd1eb1028621a83810962113a045c1ab09d102261e08f5a810f01ec04b80c91ca20912028c5df01450096340867f07ce0fbc011c0c900f5002e03c83ee801318b431282da800f0a3480c400582f6180c20a85ca80070eec2ef8f7e800300040018bc904d209d45e68bd1179e0d3414d400380020024048800512aa2f447648c368003000c0038bd501160b0c5e08009015e02640008bc900160fec1fa8be117ae0dac39082271df62f7a005c2c3178200245ec900d019e2f143e18bcc800300240058bc700462f6480680cf178a2f3411480008047001c5ea83f901a62f72005c009012e001c5ea81e3043e15dc7f68be0800f0b0c5e0800907ee10142018bd9201a2f840058bdc8007001c00189551791000e0118051000600241618bc1030e2f14607900c800700945e6802305862f0400480af01323af47498d651d96000c109838b0aaa0e545ea405185862f0400480af01121c82012c02305862f0400480af01962f140c387208047008c004400797a200945e48bd3000e01745e1806117ae017c5e58b75074e2f7c8188bcf0aca19641609034800f0b0c5e08193001202bc3748ebd0e221bec60782c31782064c00480af000e00145ec900d019e2f145e68ead068a1d545e18c7b036d00961618bc117a2064c00480af21f6008e1128c391799007e23e84831545002661b8009113a0092004c8a917aa03940438bd717c222a45ea840b000a014405e80a120122f2c2d680091792007c011822510521c6c3b9842b07960ed205ec08717ae018405e88a917aa03962aa8d8e817b007c0118009179209a411280bb0d9502865e8819703122f747178bc4810f22a449d401f91522f5400f8be108023f7a00fc0a117ba008c0048bc904d202ec11282c3010e2f444548bd500a2007c71c40a1804600245e4826901760894161808717a222a45ea8051000a0fe420383ff17b22f845eb828d1d65013e27e8e2c801330dc004889d17bd00260048f1d17a90026004828317960a245e880a1178a2f3c09785668013013c002800917b23acc5eb80e5017a2f52072c00917b2013c002840b015a009c0b88bdf0ada3d8a05ec00917b202f45ee840d1a1210ba05ec02307420e7c0128bdb17c202f40c58195178a04945e040bd84da0ff403080bb1d7a1da405e87df14a902f613680bb1f161b5c2aa81a6801303940d2856d0011008e5e6889d17be3ad40118bd9017a)) (q (ReplayFast.packedGroup 6 0x1eea09acaa50b02163c09985dd0416026432c85251d124544767865b091e2bcc10d8203008e45cc055829d1f4207dc2f085cf1056105c09a82c50dd22b741d38c1c826b196c2478af3026a0b4c62c8bff13f9082e744820a955b16546c0896e954b3fcc2c7420b8a4a19648a88391043a082a099caa50b1d0236767808d02652a9629285810a950456705811494e31d5c75d40e9a06203a2195c2e50656046c16c4a6f94de11f4538401f803e2ab423c8aa4937726ec2418a1a964306cc59041db813202a40ed44e38cae0cfc27186b096033eec3ed87630fa21d1c18c82d516023b9a70cc0ef178134be27b8fcb1cdd2f066978bc09c27175c7c34df7896e1a426f6c4b5158d2a3e3398a8e81d704440754de1a01617220a6c48903ae05326ccc5fd223d360625584b112bd025604a90be9aef18fc21c8630943f287c2568a469ad7127c343863092d304bc09282de92cf259c23e89689acb0cf40564d6186660cd40564d5f898a116c262843b0eae11821f6c65922a210ec7f5407589760fb424f80750fa935561d787009a8704145944d33835602b23d2c6410f4934be7d390d88087133c0214d1d8ce63b920b3c2e502cd001e0ea8006876f176c1db4bd9896e2f62089c3270225346e2598d5e9a233b4c7fc8ee69a17086c6c04cad865a32b2592c31916493426337867116b92a3e3388a8e99fb046401742bb886a03dc15d84508deb133c23e86f492132c244848cfd168524268a684b3121133f632d84830ed933de345845a99c308c41774cd78d8241ca2f8c5ef0be202b2619cc331efd3346815824886070ca4187865720a22e1c1818ff690b3138c42c44198a3e191431984188b6308d42d84ccf89ba4142659c32d170e0b940078356995b195c17282b0994b428c3574ca38caa0d4264fc5ed06aa0e4487c4c8b812e38aa641cf7506b531fe35d834f10ed0f3e63f8c83079e0f3460a4c839b520f4c60c4c7f983637041e88daa98f70cb41ae4955867a255226cc64f09b23e3a607c3c1181d31e62f68e1c8fe318ac31787f092e731c40e780ad01923df203fc0c700fd004e009897291db004c4764aeb80262baa4a3c013128d1f5600987d486a3004c1a844d980261362458c01311611a7e009869e90ef004c43b460f8026183a3abc0130ead0ac600982b0833b004c0ce413d802604f2638c013214d14be009852e98cf004c759400f8026003a003c013000d2dbe0098b6e98bb004c7db485580262152627c0131ea10cc600983308df3004c37c4a278026289a19cc01306712ca60098b289893004c8b54c45802645ba621c013201101be009806e987f004c7c441cf8026073a61ec0131cb102b600980ac805f004c017443d802610f22ddc4dd0b7530ee35c84dd1f3d30e626e8fc6986f40f43d7487d89ba419443e84a2986738ec2bf4c2b9f622f523d6cf6f0945182e80f860b224d15d6009865505863292049c4b1070215d4304860b0f5a024a611c31309924112610c0a7012a0a740134c0f8bbe1f7a601c52d0bda17325fec3111f8a137a5fdcd991ddd2fd67e7849e97e7106c2744bed8622434a5f2c4bb0782022484b84a297c716842a646a580261f5481f802e8b7b12dc26e862b0c4a127c2de8bd48b77317c35285bb189d2f861888fd497bf18c45eec01318852f6e21c84891fd52f6600984dd186a13645ea4bd783aa39025eac4dd20052f4e25d8e3097a317b484f4bcf89760f042ef8fc70946388c220814e82cf0cb40b3451589ba1ae428a44f99cea13e25e6c0cf1e252f2e30386111e5d2f2621a8368978f1b048384bc59b7235342ac8dd0836306c43664bc38446350a5e0c3112221030623e80c096fb1ae48c345758bae15d2369c4790da612cc5be4511897e14425d9c1a70c563f1a5bec47921c52dde120830a96eb447c28c4351861e0ca48b6835096e717142e5828721312cbe14280d893a7108453549c78bc2131461944378ca610da279c4f313a611e44e34735814a132439a431b86364492575c0651aa9164e2c9858f8b1e16544c045938b262632551c24d17f92a7e02d806117e5295602e8eb693c327f41498ac293ab0a4c4fd49c5897e11824b9c43d08bd255635c8ecc928f18c43eac441087e00ba38ac479090625ca37dc7150df61f52070c0e111151f1629387c50765136635c88910a2a136428846b3911615422fdc4ad224509be04a809709ba17ec35942398cde19cc54f41e183c209bc11c44d588d2135249dc639096603dc6ca492993c22d3247bcbf1041a0b6a059c0b311e612bc56c48ed80ce30aa17fc1a305fe212245ac095015210ba458c5330a6a1d5a454cd1b0cb9228667b8947113b07f40ff89a0911f31240004887896e136c25148778d5e39fc3584863853635fa419c0cf085d0fe61fc8b708f3b17642eb89c085830b043ce84f49053195c26e88908fe70cf476647f184e215fa3f5ce850c56134a39ac68d07e10a5e135803d0e6a0a5a3f1c63318cd1f7e2f68f7e8f9b19142c5865e8f9700ac00d810c8f8b17c47bf47c382220a242f547bf81623cfa059c4ad096a2432039c0b300e51e6e31683888de30a9c0ff86f08f332c6c2558b528f2f32cc6518cad0f8631c2347c68f0d1a1544042837289af135c7dd47778eee29e23b9c77314a51dde47380f714091dce47280f714ed1d2e3a5849e8577) (ReplayFast.packedGroup 6 0x13742de8c3917ca38e2542c4ab1509298654484ab14f1297e53084ab14bd2b9657285db13e13cae7f08f470e012ece26585e5176522de45b8c9c9e5308dc27e83dd093d3c2678489fa9c8b31742a841db83b63912793cf6707dd3c4e7898ce49e3f052425e83c7887e0f1c2524f1d9bce12ac4944de79636379c5894ebb8c5e3aea571c0970132180a563cac70bae17644dc4acd959a2b8c5854ac79392176c5634f198bbe3d6c68f85c495c70dec1bf8ae2959b0df41bf8acc9e2f1af43354f158ada16fa789c39b19cd38fe31a8e3e8b8f15ac2e34f0f95b2120c565424384863b5a6c5cd8b09411e763ce89ed0bb62b82784c5d916bd2e0e03180690122027c5c148339e2220ca780c0b31f453bfe067840d08552da60368b689df725f421089629df301dc2174ef1881610ba5aec33116b93bbe2ef8ede9ddb38ec8088c309dbf13141f74edd98c6364a6a3cd47073a352a76bc0050b8d382671d8569186134fe0658e089a3f0a1c1214d0f9a1e088c1128d1e9a1f34fc1148d0e9da335f41cd8d7a9d93102c4194ec585a204c275ec0cf1ed916fe2df90e5219135ce6e58dc10b5a35ca75dc62d06e93ade7a390111f1d3ad625b887c9d67165c8424eb188422bba756d0c70cbd3aa646384b513713a9e0e781c494cf299c25a88e29d4b138c32b84b7187613745ea87ad082a0f2443e802b029d2f5e32b8bd4962b138c161895506722f5c056452fa00214bc5b749d78cf216bc88683af162911f6323847d1f45042628e8e668203201c44d84d30202042462e49bf937e273473089d69d3f233c07b89cc8377197c3e887d30f4e06ea28ac4b70a29185630a84549b0310d46c04e9788fe2be273fc65b0b4139d62588af0933317544ce476b9f2223ca27bc995095626620aec4f70ed60572739c65505fe18c270dc4dd1c3539be33886331ef5398e2f090ff2199309e21c8c271039396614989d89caf16846e74e3d8216040c62e4e398c4e2242715c4af193926463388c9c925724ac40981fd1321387e2ea89b48b13176c258837b0b111f2621a87c88ba7174c4624c71986a31c2700c63922f5216635c88588c5318e47a640938906024a0cbc607032d0bfe31482fe8ac31b042b0414d8d8205325f0c4bd17c11c9e25d8726802f00ac00b44e38d72138a597c52913352a7e02e8a9e85fb0bf45974ded887643ba12dc63904b536062558ea6901b19c47d441bb8c6a06ea382c0bb0e09069625581a485c30dec170421399be203201bc037042509a61e58268832f19d40cb427b851e09ea6aac6731c7915362f0854c9a83189c3f842ff8c5e0bfc8324bbd977a32725a7c07900952c5e5a784ab162d2d1e58684ab168d33de54c8c9c970710bc1f44b3780ee029256bc6710d3a11e459b490b811a3272452c8a5121612d456b4a698ce619c42fb8b8311ca01b45344c77895625e2638c4dd05861ae470d85f918e1307632a8bd897ff1aec1948216942703bc65348d79426235c25888d4942712cc25a8a128dfb1bf451c48bd917a12d44b04b5d9d8a0d7257ec4b512252b3e23e8a38958b2b1447d84af15fd2b1625584b312191f963f28b129563290c2418a2a954f2b442e98b328b1f163c56584b511f5288e0a58a23094618bc6a04a23829612924a6c6730ce2253250aca730962299a4f3cab109562a9a47ccb5d11f1257e5628afc91f337b447c48fd938612b44f348f59f72288c2588a14916f22dc47e84b111e922de25984b5159d17ee2fd895f095e22da5aec4b3096223ba56fc5d516b9242e452890a917322e42598bfe921f243c25a8ade8b2b12dc2ca4aa5896603dc82c45958c4a16524d2c4cb1aa90bfe26e82ff11211d2e54284ad14cd182e3398671152916262c4860a8b1f12cc25888f28b131844227413388fe121457a408d8b02163c04685890a4a2a9409986571d1245447678ca68bef19cc33889a48b2b18ac26e874b17a9075685b8f490d590236046858882e31ddc15e40d192de162c588408d954a023410181e302e2163c6c48c5d1d1204cc32b858122a102362c4858f0b022a9405e8133011a0cdc0fb85250a96266c2e781d50b2a11cc06845958cae2f62068c133154a07dc04683370b1e160405e85251336152c2e781d505861a343458049008e0cf40b880d10b2a30720eac6331c0a075450181350efa1f4467a8a38811b02342c4420b8cae0b9416d41d59c0a04d43744183808e01240c140d1944e060a046d1730b1e149455281f70266195c0b885810a9619fc34686b10d5e3b346568d891d120a6c2fb9151043600bc023820b09c602b40ea80d109fa0232105c58f1c0a082a552caa50b112d8e32b8ca50d5e0a2c1714aad96c6174c573419d8206042c0ce4461940a296c5928a0e87db130c1f6438d855a0e321f6c6c11cad04d609a918515fd04d62558c76826716242c78133026a122429284bf0b023fcc1f68ecf08c104ce2ca85890b1e2ab40994c1da2e625bc4aecf91118122e64ae84b511712ffe25888b6955b17842e79173155a2b76242896e955b258c4c7896f096242ba09ac1350b1127ce2a785530c5633da4b3c97d095625ba415ce0112691eee5b185d513e516262ca8589130d1c5638a8966841716042a5899b0b9e2ab43744135954a16042c785250cb23a248a8821b0406448455285811d12196c2478135229e))))) (q (q (q (ReplayFast.packedGroup 6 0x1ab47bb909486572f5c4148e41067a3dda0a2c13f1a2a0caa076c311055a051407f81191c1e03b2195c027011a1b2c32f87d70f66021489e8e9706562a645928c9d09622b445788ae91b222b9a195c0850cb604fc261814906e63b92020cc39065601042588a1d1cca2a82020c6630fa21d1c39d8041145504fe2c4845d011a16bc042813f0ac2229428dc60b193904fe2ad8657027e462415684391aee4574294851a88bb11742ad45d3909a32722d7c0852279156e2ad858988e6356409f45618ce23e122adc56115e2158409f8085011a198c3e887b70f9e381c2ad8ae915ce1a5c4d285ae8ab715840428aad15d2148c2f3855b154d1586042808d0cc61f44319856116da45ec49145618d96021432d808d0cc61f5c3d98561198612d448d89051b2224622b0c5cf1e35146e3ab8ca68a2303bc84444ff8ce619c453b4353886a18a209fc085011a04fc475913d06a6181c30986710cbe294c3e88d670e763a7c8aa89751182346c4b6413f827e11760428ea486a70d643238645146a240c7c38af6869f196c2478af3011a009c1a788eb0cae198c64e86df0fa21f643388b8f0ec61e143d18a53137e07ec4bd89571a5e22fa1a7c8eb1376286c1e1866319b61f442e987850baa1624478413f810a023489e813f0d96197c3e8858f0c661df42878ad6827f021489e808d0253163c0944137993a181c09b4129827e04a209bc65d0fa23e8c576837b0d3904a67d18d0d0ce2326434e8cdb123d04760558e8681f718ac71e869880ff18ac3cd40278cb601fc0138af3016711cc6ac402780fe009c196893f023a3a5a013c07f08e6009c059812901f63812094c5611dfe13fa059c085026e02cc0138f050252149432c8b7508b904a603f84730166196c09441378166009c08ec4bf0d8201fc23990391d7a3c44288851b0c1e0d3c1a982d91492047441c40b39d2e01fa013c0b3004e01fc23980fb85ca041c0e48138804f021403f80b3004e2f6c32d80fb026e149432c845d887212e44248d76826f196c23981298b4227ca07dc2e5055a272c21c8ffe816701fc32d80b31a7e2bca059c65b00fe2bcc32d807f016611cc172894103ae04dc28c868e81670c3c4a08af280ff02cc0b3807e816701fc89a807f010a44f404680b3014604d467b40b381f601fc75e81291822132c360808d04760c5c3f780b3065739d458d407f81f601fc81c865b195a1a3478d407f80fe02145ba913d011a2a647c2832b1b1603ea195c08500fe2dd454c913d011a1c72059c085153244f404687a51f4501fe07d808508ba021407d807f1b16023489e80b317c63fdc81485fd005a0cac78884e907921c0222ec6bb065a195c5c38281214501fe042913d01f6117403f808d0cb61684534871d8b1e327222ec0fb010a196c7fb90290a563b9207dc0fb0626196c1728f1b0cfe3c9207dc0fb1c3a335c1968b8705ca1c741ab8117220215ac16c8a49024a047422e4cd781f602340428b751532335c89e8f8499af196c66b8f1a9c3b03ec29282e51c3a0cb408b85509c3b03ec0428b75227a023454c8f3519ae43dc07d41f5855e07d2668c6590bfa091c70e8cd101561fc25bac659055a0c9c7fb8c750bfa2dd488440fb8cb603ec33f8f1a81f703ec2a9c31305ca3c920cecee50c56067434c40fb85ca02142a986bb065a195c5c38ca5022e0a2c07d45538aa62f6c365865b010a44f4172808d13962a647804be395321b2c7d1455385ca196c2a9848f011a395a4e5c30f064e272c08b862517c5154e66b8e7f0aa534fe189894099af1a344a0c2e519ad24fe0eb82e506ad086610c8ed685ef1964156832718ea2fa4318856b093a1712158c32d0cae0ac214ccd3f0e39063e4a081a5127d035e256850e80833d0c76982f71e66010406b818f05313e964be84ad12c53e764ce85db1439336e07b905b19b619727c4c6111939174e2e988ce9f0f03dc3f14f85816632721dac633011a198c3e883b511b23274338808514a50ed633a8a4311be26741da8a1c9b173af40a64aed8c661df4686867115d921264248d8a9463121c23f8a309efb39fc5c243b38782069c1d9840f07cd3dee2c7850e9eeb113c7b28d0d16353dce588838b15f12c965928aaa9dcb16842a749a3934612d446149338c8619bc76c83590fa224cc77285d7125924ce49985db12c13d8e7b189a69edf463c4f24931926212ac497480d901a26327b6c67314f13d5e7ab8c9c9ed731744a34f678bda3fc2761c33f1ac93a5627e833911230cf444841e19d2a3b0c0f04c338a5a30ca4eac8c51cc22322406c9d5158117d62fa85f301591d163a2907d10190a8e02382a29ecb2b2c2ed89ce9ec7176c5354f599eb22602197c6bb065e3b32739c4390b2a39ca7b0ce090b451a861e084bb20ce128c31586a1034d3d7e31585c49eb3175c4b14f57811a19cc3388bcb14ed3d4e49a85db12c513560ca84d4992b0f0464a4f518152053a79ccf3913f53d3e61a8bd7162a17b47524f4d867238da7a4cce30bfd29060458a409e7f172c2e285f51c8d2a5e3398671152d3cf670e820d0d5d3ce62ed8aee90db139c4364c47911e311a79ac8eb19392b9620a87ac910322045724e97890a3a5a798c6091c7d3cbe20d83b29c73008c1f34b259636379c5928a7894ff08c416b4a6f94de11e42418a7e987329ac2588a7897cb) (q (ReplayFast.packedGroup 6 0x16be2ef83bb081e219a21ec43d17bd16561aa9007048200ba2c8c105104515d603b8c908acf0f0426f453d89920f040d390db14462fca29dc4c90782050c251442589e20c6a0ecd05d03a21b041898c1103b215d42128b5c89c300b46eb4419840a035a1dac8df096628aa1cbc7a917661fba1beccdf169a1ad4589434f8bb2267209fc1ff117d04de0d38fc70bca2ada099c017027e2b841a78017027e04dc56a8a4b011a15c40778ca7026504de00b813f15fa005c09f808d09d60d3c2878397076a191c1ac8673083215c468d80ef06fa195c046813f002e30ec2c8813686fb143c1be90611fb910665278c3b14010ed60468a330ae203bc07b908915e90e5e046850f1202245432383590ce630ec471438185660e5a099c65b02661db209bc13714010df62878b0d0b5e293a179c4e30cae17d435690b109c235920ddc38108a904fe0dd82f3069e04fc87885fb0b2904fe09f8a1c869f005c3ce42f397b606ee04681bb11ae3f642c441bb827e023400b879d03760bcc7ec857101ee26e2179c34f127906ee34788d4828b03dc15e853b19a504fe0a2813f0bae1a7425684b5076a236487888ba828b051409f81bb187623aa0ddc1bb011a175c7ec90f10d3106ee46b85d7011a0bcc0dd413f828a0ab42eb808d0d3a12d409f853d1fb20df4026860f009a023420c808d123e245c76c86590fa2159c6bb460f855a233432c852d1aed14f625a85d7011a238476c87d10f4e0df4026853d0c1e147432c8d76827f04fc45c469d811a175c1be81ba8b2b02343524419920e385a1dac6570b210e36732831919c105162eb808d083243c41c68657028a0ed446c85918b2a0bfc6bb43b58bae43c41da41458bae04fc0a281bb03fa0e044ca438d8bae43c41c688e1113a12d40a244198bae023400b89431fb21ca42c8869d0c7e1b2c20c86df095a12d44658e731d7d1b7e2eb86a48d9702347ec85d713461a9650985708d3b02347ec85d70b121a660dd8381125d164604685d71fb216443398699096a22ca34ccfd90a1e27741ac45919186409c4d4438d8bae409c46f434f8b22264c1a7838c8c1308c417841bb8c6606ec3048607209d1a3e7ec88c48c1f286425a88dc8b5f03dc2b845899d5212c425988c48ae31f8c30386131acd0e5e29a83968ac312e4613455b8cee2f2a26bc5dd09ad07d629881f48a5310ec7424075812201d2105c32d04150c0e1818c74857712cc15d404180821a920c6c18d14a909be35c826e89af02ac3e2419b8c9615c206bc0d70d760cb4046823b0335119e2ff90a3082a106c31389fe88bb191c4bb434f8bae28720cdc017069e066c3ce845d21e2117e7ec893488bb23644a1879d076b26741c6c1fd02890d3e06b801703360cac4c080170f3a2b545258a911aaa07ec4f6432b861e464c656419b999e035a0cbc5ed16f904de4718a73150211e466d412985ca044a06bc01701ae04a409b8881011a3f648788938828b065c7988358826f296c094c0d7002e04a409b879d011a1d7c49a8ed90fa207fc509819a826f035c50e8943133a023476c87d10f4e1fd2094c08d1db21f4433780d7002e04a43af81371eb20e3209bc08d0ebe1e740a24129825202341da8ed90fa21e9c19541299326119c4ca40d7802e2d8404680170cde190c76c87d10e76035c4f6845d0f3a292c1ac8129026e2cc42ad4129802e04a40468ed90fa21cec22f834e88bb27b432c808d1db21f4439d86430cde11743ce8359117a236c8aa8b31054a299c6bb8ff70a5a366222ec45d069d035e0468ed90fa21cec321866f002e27b426b85290f3a04a409b80d716620d642adc98b0e95035e50b80d7147d14a600b89ed09ae0234321866f0cb6167c3ce8359117a236c48781fb1e5634d41c58b2a89af023476c87d10e76005c1a7845d08bf1e74287898b142a2cc450b84b11449117676c87d10e76190c33788f906b22b1c2ed8a1711de07ec6fc43b59eb219bc76c87d1069e0e343af8942871b24b4493892f096244721a7c96112d612c4499432ba0f228ac1c08a1c85e70e045154145a1e2143c4ca84b1132504fe8b088d6826f25e44b084ad126504a6083872081672e441118b988083019403484a2804f0c4c8694017802e02cc09f8525002e023433187d10e76196421c84b917b635dc22f8733054a03bc15c83b4802f3a5c09f8085004e04a4292808d0c7a1544345868d0082198c3e88747067633440fa8137026a005c32c863d0396255427182c3208231c4414887d015a30e40648317217604ec1798105054a3daa09bc027027e04a404285250aa20234020833b026e44f41958c9d0dd205142fb4137804e04fc09480850a4a154433f868d011a010419d913d12aa138c161904109ba25cc0778f56808304dc1c681350cc61f4439d845d02a213ac33187db0ec630e4020805f069e135c18c8ee70dda0fd405f87dd04da101c75c438d8cb218f415680a3071a05247ff81cb0436423c0cec0991c161fc209bd13d026e067222ecb1b096228744b28a6d1662270a1a7cabd046a26d20cec6630fa21e147c48f7482533a5c046813f010a14942a8867f02523d3c1a74129a27a04a20a2c1fb129904fe32d85a1028a04fc82a819c828b3df40a2913d0cb602342d08af30cb6123c09a8bbc865723d41e18a031939051609f8145010a072c19543738d72) (ReplayFast.packedGroup 6 0x25aa147cb4109562c1a08bcac91879034e56284a90626034c6cd88bc81a722f409a8f6f04022b142f885df14c20a9c3a9823501a60c5c79640d381a60a3c1738116922f2d242558b0e91ab29d42558a8690bb252c255894881a70a9c7b7820101a61c8a424c72320be1cb23f7c2010cf23fd43d787431da629823a9cb1309562d3234eca8514e518d658584ab1689185653d84ab151517c634c80a2892b06a47b44449961212ac5a142a9a2aa0af41548763056a3ba40c48c410956142a206ca090956282a190c4771cf50c166ad8a5884771b0411d42f78482070215dc78b0c290a6631c904c817302e475c41ed86ce0f440f6844900e108fe2068d32842318d446a40018002311a0e9cc5d133502ce02080a280eb0734056404180ea044c02085a101790106020808d00ea044c2cd820501660b9469640b3861e0a64020820501ae044c03a859b016638c435d81d30c4e18943f741d380ea0c3c7fb8241055a0c1488f40b38082035c046830f1fee09041568075060a0c9c5d68b9904ea074c3a98ecb016608420e9c08d064e2eb430f862105da0d0c09b83208297052c4a241838306080a020cff7047e0ab456d832705ca308417b849500820d5c0e983c5015901064c58ff7047e0ab456d82f7064e0c3c1208075060a0b94004828f18ea32b45e384950936044c16c80e305320ecc02085f103ee448467589170cde0aec52e45f1931a21742a8859a85ef0b9419382f6892b0c9c1878ff704820ab403a830505ca00245248adb195a0a6434e849e8297260c526912f133d01d629686591fee08fc1568adb18ea052c03a83c5093a02b4318867d092901d67fb823f064e0b9403a82f78cfe045c24a829c80eb044c187832705ca2f1c32c82ad0a5a35dc56d8ff7048226fc63a814b131612643108f7f05ee17c405e81d3040a0d5c0078075026621224dfcc7502961964156852d15b618c4342867d1efe17c424ac1d302510a6663a82ad0922124c24a82990cb214b46b54299861e1a04193868b1fee0904156830505ca04a400482989307260c52689ee93772b7c4f849b99cc6005a4d8c3130c7a1aec46c49a58356310a4d1c4d3002d265633d910706b1264e7368ed48227194c35f82e7022639da495c651125525fe32782e706a123ae17388ea85933ef41644145896605124bdc2930e6d25e67fe8e148a9b153400b473783f61c8c39b8b308ddb0a243764975924e2ae2284c8b31655035606a8508844f089c11682251ac5089e6cb82271a79204e6ae8fbe8e971d2c4098a0d03f626c24a9c9c918e62892123c0a3048d1a961d3895283b313740ec468f8d1e2402304c4bb0bbe0eca177c6170c120bba2ddc6b90b75159e18884bd0bbe0f042b390db144618843158e270d49135e7a284d71c8d25c671d8d8f07cd25b636089418c7a25024b2c53b179d14f631c8d94843315a480840e9a06208640744513810e14f42d743db87b6144a1b7c9cf05262aaa0eac36f03a9145e1388be70a2d25864bb89579cb22aba4aac5ed1865254e1d08cf0929b02ac786437186e23efa4a0c5e11c2124fe3298f16927b305c1cd8c149273101c2028dba926731541cd8c528e231c44627471b8162443c38d4931819e3a02301c40f0c0524be34090328ddf106c377492d811a1f72495c5970cd1249e4c0829313d9145e20b85168f0712cc3c14925836637aa48fcf491f1d0c168188c970609012e0258550922f27ec49083b715dd243e32b890e922b3d1c7f0839306da127a433cfe11b1e219a487cbd90e3a3902483c78f08dd240e0fb808492031784293808508eb0f0479f42bb88ea0aea478c8f10a56266a47cc21b0fa923d623d85db08421fa2478cb2f0eae271a477c56f0ff20b22475c3130561238e080801691bb10e446e48e18bca069c78e48dd8c7e44848a441a78a4e069a46dce1f1579171e2968bf10b8d23662648f368097012c62e48d78c6e18e451548d58c6e18e451248cb8536164c2d18d20918b18d470948bd96a212ac58c4475931608e215dc66f0c262d5459e8b1d124a11d415d460f8bb2183a36ac4cf0c9619bc7c68f950da91aa63548a4291772ad42558aaa91730a4c4ce44f78a6e0c6c2558953126207fc27b48b391663abc49a48b383fa08044a1488f9e4e10a212ac5d9126903ae329863b01d60b62000c001111e095462648a58cfe1a341b0489d96a212b45774881812e177c5f2807707823d32089c2ad064e44b40894591862607242c847e98cde1fa2424c429091e21222d7cc910b5e3be47284023808e008a43ece3b07dd1a8e21086a2909b291464d8a2c90932b3457987f51bd11b2e32b86ca9073122c73b47f59d622d423f8c4c51c723b7a3f7c5df1f8e0f0434e460f8cde183a3f1c3c11ca2324478c80190045183e100860e84170abc32b8e83041511f65218a0508fa28e23e2c3c11e311ea61dd8de08c1f18d4307479b92e225fa23ec67308f91db652384ab145d1d7e55484ab15651d2e29b892a8e53379452947218cb22ca466382dd043633f238ec4e30cae3a52376c0ab051a35c236fc75721dd1b2e19b8be88d4b177c71b85c51eb601dc47641478c562f740a390668d3b3cbc2e246998d1e14f618885670c5614f2347c5df09920c443478fd10acd1a3e0a486a08c1f1f1c89b8e3e8b5f177c05583bb0b5e37822fdc4e51d39))) (q (q (ReplayFast.packedGroup 6 0x27b44c08a4b03f6232a08bc11f022e081414d88b3026a04e44da85a3119634b40aa8d3708fe27620aac12f19aa210c1a282c51a6104e608b811f026a22cc1028139141e22e44654139822e047c7ec413588be250a08fc08d022f2034102814b119504268a98b4c803f007c2648df507de0ef408484e7093602b40bf81790d06195c3f9833d0d5e0a2c08b811f020a2ca45b141179a860b6a084c4c9003e37d408484a102fe189c34186b10d5a0a3419f80ac821313241f88df5028602b432b8115111d007e2648df5035a04243108627087203f408b801f099237d431086b702ea289c1f7849719c5045e648817502ca1a8207ec115039d007e07e85f1003d042632b8135099237d443680ad022a045c35b8108826b32440b29066821317c407e8733035a007e675800b0212007c54b880d0cf61d8c1a5895b142229944db8737157d007e005808d003e146a084cb5922ae20ac46d90a9011a007c33187d10f9e1f6c39d876306963ba44ab88b9134e191c21a862902123b4a08bc86d099237d4056813502e6045c71783f0803f2264154801f09e61f944bd8a6e826b02b446c90d30c76188c19e86af1d9a17d42cd85831752048c5b14117867a1ac208ac4dd112103f60e486bb01fa132471185fb062631ec2648df506261aec6da89310d760a7419887fa81fb26c435d86850bbe076407e87550c4e18ac3178f3d040a04e47828f11207204d43138c7f04fa2f342168115022d04e635d8313039231ea08ac1150e6904d685e8591128d04567f4849d07d103f62648def062632b2058c6bb175d01ce346867f19062292027c097050244aa019c1831a96013c6a2803319b204541d28f071a99013e6a290870816097a019cd4504be07f409a850702ee00cc265849f210e10fc7814033809e06b4019404f9a9e01cc6a38d4f022a013a039c115031e105c750400d801a03f201fc0bf1e4500ce09c8d4500660e946a640339a8a0454132803f180200cc058805b210e0e8c6a5850d09fa102c66c8d4f031605dc6a483ff06ce0f440aa8caf00ca07b43ba877b0db61b9c03986f283db0ec46a440738f7e01cc1338291015a3c1469d415582aa07b20bbce3b210d00fe08a91431a8a097c6a2803f180205dc1328115172e0e948438d4d081610ac1f28236807f35140588265074a35341478c7d007e054427581150746352c2868cd903721c4c3718071210e0f2c701428f874a0a3a154cab110990a3e0908d4c826b04d46a642659a8a07f412fc3a31a9507f608a8ef1210d07363b283b0822b04540c7cd4b03070e8c6a24115822a354c8438d4504320e9c6a84115a10e04d46a681151a9e13f46a280cf1a7609b40648c0101323d1c1c88e3b012a15541b18d490d2610041e883b10bd21de208ac0cd19b2062c0648c01080e02bc0678d3b04da421c08a8e891e0504d61d28d44822b016c0198a3d1d25034631d86b70ea9002e08a8135158a17c400580d10f362c5c15481cc81a32b1409a85f114c2259c00580d104be09940c140d192ce002c7b782a905cd002e4b38799031e03442c0828f026a177c0058f6f0cf222ec224877f063207f43ae875b0f4e1d1c70382ef0a7d0a3e09a83c100163dbc0d38f450bca08c445d82930efe0c643ae90dd0e8e1834178418f826a0a3c56240d1958a04d42f88a6112ce063c15483d71ede0a4c05e80d10f32344435443d79ede2c5c173c31918b6294a154c2650d51097e005875e839b2a342558a7c822b0454046918d1179045608a86a9039a18f409a8ac5117a1adc3aa8a610552259c293813500163dbc33c81fb16621cfc39780890462097c14988ba8553259c3a9826580163dbc4bd88ba839b3dbc33c81cd0d52099431a83d7040230dc7fa4265889218ec56281350d6e1d543f78f6e839b1aa409a8f6f158a0734100826516ca18ec35b82a9054e3b4c39f872f05ce1b3c48b42e797a63244035816d14fe0072154cac5026a17c446a4265826a2b14132828f8be22982132cf6f054e1b3c09a8c0f0ea5073609a800b1ede2b144f3876d0be2303c34e828f12f60b9a08ac11512cd063e00588ba822b045435441838016103208ac1350796002c7b78ac502a207ec08a85f114be3b4c3a187db003e198a08ac1fb0cf20a4c069865f0f9a18348aa873f0e4a1cbc59a825f04ca2254019871a81a70a4c0fd86790fa21f6c395873b05520992005c00b0269034627b831b0956254a005c00b01a602343fe8ac51ede17c433b867901a221743cd8643031e3f644fb8c7712a5034600580d3011a1ff456285f10c2a3b643e8873b0b161aa2005c8e101a21ff42548ac500160ee42f884d70a4a18f432c80d30cb60c4c2478e3b022a09cc2bf8203030608740c081cd15d5045608a850080172b142f884d71d12178431e8659095236940058b2904060f9c08a8be704e5135e1e084d691c3157c06848d98c7a23623fec16715891db659f84ab160915d635d85df078215d44b28e211c4617142e58a3711d9034606889668c2b2d1c8b0876c8b173dbc33c90f116621a72068c0d101a611248b086a881a32b142f88a61158a26c43cc80d31ede03445a5858b1db21f4439d8b310d51034656289b10f32238406984ab01a21ff457c40d381a61aa21ebcac507ae17c430a40d381a622f4562863d06261afc46c813481a7034c22442e798ee) (ReplayFast.packedGroup 6 0x1a442be8549002e05964068ed0822b05dc667811681c323e42f540cb8196033c720400782ee2f5c0038e410306137407080a720ea17fc29d816481c3195c0038e410306045426e86b901c22f5c25b8f9f0f5a16dc26e86b91f3e333c18a81731bed03864148bd709ba30d407080071c82060c66786b90d4e0a3408a89730b421dbc08b418389ba12dc204840f185503860d2818f000e333c28a81a7087212340708182834f06942de818f05fe069c31d864f0c61069e25b8bd7034a137424f85b7031e001c66785bd0a2a42b424486b3022d06960038e41034a145461a871c834b063c0038e41034a2f542078114834b390428a84dd096e189c24f81a51f7d045608a85ff17a9069624487ca831f001c28a8e41199e137435c84b7031e189c30e864f1f32127c832840902d63ca46da81a5034e09bc21541a7800e390425b84dd0c4e127c20486b90d4e3e0c23341a5999e177408b418f800e12dc26e811517aa063c24f906502d60dcc7f085b71e763b8c31e85830b32064e5da839b1761063e3178007022a137428a8ccf06e633bc096812105be40940c1c085022d05de25b84dd186a123426c400790522f5c26e86b91f3e138c61a84b703962b9400341738c7a045a0b2cbe50bfd0576680839b19f10556744914e8297204c5fa41478bb61f1a0a1cd61223104de450898513e207ec52740fb829634b2061c4b319b502de4cd880701f501e619781548087023432f401180f20044529867100860f0c04680c1145628742588ab1193901e60088a530ce2010c1e1808d018228ac50e84b10a1e0d643208a5a8023004452d866f018228ac0218a1d09623e7437e401180221ae426e8bd10c8203045158043143a12c47ce8079140a19cc8b8835880f3010c00880c1145628742dd88df14720dec369401180221774021801703ee030450e8851156201e47ce899d016e3d143ef823103ca294432280c30faa137c46f806d04c63e4c39640c3933a010c7ce8011002e07dc50e8049008e02345f0909d11be1f440368452816f010c7ce80c1148628ac50e83af05c101e65218043147228143398a1d1f3a35b2021c0110086028403c80430a260042050c68f010d01e60088043034e149c044828710a201e45f2890f0be6073a03cc04300f21ee400881a70bca11842b3808680f3004402185270976178431e824507da1f8a021c0c114563a2c0608043009a0ed45298671011a266464e404d855a1ffa021ca530182010c1da899914a619c44854043947228145298011133a08d406a808d0cc61f443db87470e5619c42f0863d018228ac32381a514860fb4507804d075e010a026c5b50b66185c2f282f117ae296a021c99d097617841f7806b1c960982008c0c1145618cc4278a4b147211e421a864719ea1f443e787a70f0a1edc050808d009a010c5298c61028619c4290910307060de4364899d016e077c50282350b620aac00885b48087030c521804d0086283c5258a39018228ac23c8cf50fa21e140508a1d011a21442b38a0501e2296c03c84e311020bca078c319072d030e0268a4b14720304515847919ea1f443c280a1143a023427584ab028e1a64061404d949628e40608a2b08f233d43e88785076a35e2021c04314720304515847919ea1f443c2804d1486320400587d90f461f3c3c78647086a213c46f80f105ca04dc52d84cf0dea1b146c68f7108da09e42028193036104de060804d0016292c046865706a2030e1a7847c808703045158a3908f2292c67a87d10f0a01345218c810686028450e815101861a64021857514b501365258a39018228ac23c8cf50fa21e140508a1d011a191c3608ccf14b635e41bf8679076a01340a18a510a5a177c7118136828f030451584830956294c63089908183023406081470266237c50e8bdb148612b47ce899d010201b4518842908422dfc64e4147811a030450e8bdb148612b47ce847d17b6030450e8a43095a3e74287833b14b5050e529808d1c2d030621c87330182051c52540c1818205745218acf011a198c3e78e070286059452d843918190596347814382ba290c567808d0cc61f44395885101f6134c0fb899d14a603540518a050286296c4d88fc30e45057668a80c18182021c06a4147869e030646f863f028e296c0608a0f011a333c181847d095e290a0a3c14717b6290a0a3c8df095e2b3c66141439a2a214407d84d303ee267431f808d1db21f3c70387d10f6e1cac52980a3140a143c11a826300d610e489083f713ae2dbc52840c38f4e02345298ea3089a26740e08d1d140903060608a43018606b424485148187195c3dc80c11486190403c86610fb61d8c1a4831709ba1ac2060c8df095e06cc51c8079059603043ed84cb0ec60d2418b8f9a80f31a0435c86bb1486283c03c8acf011a198c3e887d90e121e8c06188df0872284c0ae40c3a26a01e606186b9156228ac0058a430d0619fc3198851011a0cec3318a050fa219cc3be80d507821a8451c81431b0201dc03c85f5028e171206ac99914a5030e35c8ab11456002c35d8a0f1486213c46f81b31472191c16584350da6030476d87d10f9e1f643ed84cd09a21e143c787a30ec611444928349018609ac0478e43073203520aac5250bba3d9c723855081ab035423741398c8a3ab42ae4135844a361a08fc3191259045e102811712ea)) (q (ReplayFast.packedGroup 6 0x3c44be88c1036612bc05780ef104e02f445889351ea6095412d898102c6134c6f8870a817b03c44be8943015e03bc07c896f1f82263431d806b0b9e3d4c12a84bb130202f429385970d660ecc32780de80d72564078897d01f2230405780ef128612bc0af81b302c601ac4c4867104b624d2035c94301f2230405780ef01e225f44ac81b3095e057c0b1893501f201ac460806d1922258a07cc0f902fa0cec4a740f9820e263c0d28f59130219bc0788fa512c602bc07789430c7239ac3f386190f1605dc07c41a5931e19bc078817d129e041c7d280af01de250c31c8f5301461f1c72f8903057905f607881071f4a02bc07789430ce60a9c7a98e6a820f03c44be8943015e03bc0be810712de06944a741a792de06967f7897682fb03c42f840f9820e25ba06bc89b022d02be65380f10016250c057898d12de035c4ac897d0d6a230438a808d0cc61f6c3b18bc1131a023433187d11286253c14c8943131a023433187d10e76253c76981f7022e021441540f38cb2171c4aa40d7928602bc4c680f112fa25bc35a88c10e2a002c189808d0cc61f4439d87471316253c14c8ed303ee072406b84c9126a05f41298efc815f25bc4a180f112fa25dc057895901e6230407b8c810f1a1d0c0898ec1129d03ce05789590d7e25bc4bb84350c7603c400589430c7225f4079898f0cde192c0c1856f12c61fe461187550e7a26244a787e7054e169c30d40f3815e256441388ea815f25bc4bb843501e225f4240800b1286069446080af035a06bc0da90d9129e19cc0d380f312c63d4c2a040f383ee25dc078897d12de23bc4c786b70c9e250c1a18fef01f203cc339800b034a230431c8935053622cc0fc89810bc241b44c38867071606c43f3825705d235f20d8c93512860a9c4b780f112fa12040058639104a1e2c3ca90e306420ddc26680850aa23aac4c4882b0a3a08cc3a241a7929e25bc078800b12863b4c6aa87410f1639844b185af105502be078897d128625bc0058977034a2304240863b0362263c35b81a703720c5c79080af0996253c87590d71da506e64a180f112fa13e43688efb054e03444a741a792de03c44be8943001625dc0d288c10362263c240882703ee069c3ae87610f0a1e8c7308d7921d637ac4b18981099610742f0891d13c639120d8c0f112fa25dc1648183129e17c44b141a7928603c44be8349062e0d2c31d800b12de18e435b8f21015e132c4a790eb0ce61e8c3f38257126906960d980f7034a32043c687630e1e1d0c1a583491bfa0a5c15e41a5890212bc590837b1ce1067e0018c9e831f18846a0404d82ca013201fc189007d060e1bd86a282ef12c40dd407f8c4a01fa0b9c041122105ae2988d0a82cb159c34c4159900e23c20a6c01114b1000e2f78002827718f47b541159ec2168203fc61f00fd03c607888c1096e33bc4c689771286346c4b784390912116a078ccef131a34544b784850002263c04680e10fa2250c3d3878512ee39844b180f11312324c4c085e1011a24d44b7811512b203843e7814d0276381c3218e7d16020e342228628829b04544ac8935009a2b74580894e81e304544ac80f10277159c4a741158276250c08a8d1512dd04ee677898d128604544b7848912ee11fc09d81330202168c2c9814b85ca373a09dc97708fe250c0eb86c103ee04ec4c782d50252253a09dc943022a25bc0a68489097e075c41388591965045608a8cef131904562218add12ba110c56e87a512ee04ec08a86c10626023432e87d10b56258c4a08981064a24d209dc13b04aa260209dc4b70b9e1b0431e90a10d2220ac7a98527192a134a08ac66f199e263a07ec633132903860468ed881630cb486a40798bda195405880788197177c72780c9192102be1888bed17fa05245f0880f0611022615e87430fb6117432f40579ab24504653404b8a4e022477a8c90806b27844c7401f98da36746b48c2f1bbe34140ac8034801f315c3338c6a800f2dc418c8ac0800300047a780068003007c00384dd0d72085c1618655186a03f400082bf1d8900060038c3518e2307438e8001000e31c400f8e1b0bf2137435c8bd1042e0b0c32a8c351d6a0dc40d1868912e500060038655186a0b0c07e84dd02ee1ae466784b7093e188428b8117000e307426e817718e2386c2fc8c350d72085c25b84a303462f4400f8655058603f486c80ad041a0ce44b9868d019202bc66789e3001e054418b847309d6052c2c0856b0096049c00081f700ae198c3ed876300221904454894f134e0ad45314057986a001c161801f0d72137410b84b70946195407e90d9027605dc18b8a590f822a6a000c01713f60004141898d033e1bec0dc404b8b02012c0fb81650022190476888a9129e269c1498a62803f05dc0038e1b0bf2137435c8217183a0b0c32a8ccf186a12dc8568115003e1c04251849f034618bc05680cb00ae04b4090810501c1015e292863d0d66217c445812b025a04842f0813322fe145c406856b1b0632146be8c0b147a015a00fc007022a149431e84b709ba42b435c8bd1183a195409584891c82007c17f86b307ba0dc200fc4dd0d72001c5e88c1d025639041ef81150c7a0b0c32a816b06e21784213801e82d7001c70d8ccf183a04ac72084b7022a1ae438384dd186a38ec09685250c7a05dc10b86550c5e41940b58b15059e) (ReplayFast.packedGroup 6 0x17c41f8b5b0179004e4278747189621840b2873b005a004c028816502660c440f98059194e052478f810b020631245bb802e8027059439d8013005b07dc50982bc802705940f98013078207cc7778045194d004e02c873b02ca097c0f985df0c7e004c016802b08760d541df853306ea10f43f8857310cd004e02c873b02ca097c26281f301ae0174120801304be017402c81f304821d5a02ec61700b2099402e81d50dfe037409c802e80bb07cc02c805d00c2017c65b8f5b01ba2f720eac1f300b20eec09c802f0206037403d8e91061a025c0ea42658c2e131402c80130273014404681f300b200a41c0853503ea165410788a30bca04e206bc21300a2059439d83430cb60ae407780d684bf18bc15282b901de43ba0b2c25f003a09940fb826702ca09760fb872b0426014432d805b00be0974149808884cf1cac109805b00be20d412e829310350076395821300b6227c00e88352116206a00ec89f0e56084c02d805f02ca0074845881682cb20c4416805d0e8e1c240f9805b18961c7c41781651001099604281f284bf1f6c3b180510796097c1328267002e227a133c05d0e8e1cec39587090426016c0fb8261105a312c38f82bd105e3864400426587961cac028887b002e07dc41a826180b6017c3da425f8ee2096c028808d108e3f6441a4217855a1e7c18686830932085a12ac5250c7a195c05585f9043a09c474641f383e61f443958254842701440b4821310c9096e030805b0bae3f5a109c2130fa21cac0208255909e229c41f80510cb6016c02f85d504c608860fd8088842721843e887471896004402841f380a205a604681b50cc501460288865107e05a4427818383f602ba0b4c84f02d205d614980ae82d305a4455805d00b6017c12e87310e1a3e5c38f8175086e21fa0b4c169102105d635e889682d322ac0288cef02d2028c31d865305d20ab4188805900ba018402d84bd1ef2052419a8333197e2fbc18583c5187e09042e181c5128d05a60b4805d00be05d4457886510c20bd4325888c82eb05a444b88af099e22320b4c64f0d6e05d48bb816903063c847c78ce303e60cfc0ea41f38b823cf20eac059015a017402f86ff196a30fc06382c7058a1e5a0c1c16902ea017402f818305d232d20c1c6b70c9e18ec79e85c117f2125c848416982ea1adc327863b02d23cf42e08f8f17f21264848416984261adc31d816d02de05a40c141758d6e18ec12a817502da05bc34883d92276002a0bac25b0d6e193c31d805d00c2017c65b8f3d21220a140ba8de107b210e4005417580c2017402f8cb704b639540f28cab03e607c45f88cb10d6e193c79e82550c761aac2dc8c79199605d45fd8ca91972088465f81d5199213bc41041d591461adc327863b00ba01840ea8667198a155c666425b84aa1adc327863b00ba018402f8bf904b632dc6608bf11e7a347c2dc8c29196207940ba8bfb195632a465c8221068a206212dcf2104aa1adc31d816d02de126434883d9098e002a12ac6b70c9e18ec030805b00be302454f8f3d04aa3c845fc84990b7230a45b942558d6e193c02d806100be302479e8a9f0c76395484881f1093230b48748c1903aa0b1c612829b17d611a46098957103d084e02d805f05d230120c1c691194e002c1ec416183f6206a028c051115603462468e7680a3017402d80d1115618ec35f8e7702c20144521848b110a002c57f83d9163e009c25d880b10de1c7c7348e6080a3058435f863b0426014458f80270976095440a880303062022028c05102c1095625e84b91009084e18786bf095e0f6458f90ab0976084c31c8255110621a443a88f5106909562578e7708e6017402d80f70e3e1c2c3c3845719020dec435421390a6211c4228183109501461ec884f095e12b4438805104250586430884f18960a9c3a48e5f107e455441240d1912e22ac42780d102c22044257825484af15ac59342559022193c02e805b190e25fc12a8c4b054e1d243a68e5f0e1a1c7c8aa881a84ab193c643805d00b6215c07b871f1cd20952109c5e10bbe084a0b0c63b0d760c4c86983d906d6002a068c16107b212b4257880104ae1ef43a78c4b1062034441742578d1a1a2c41889b1208a20ec7ed883c82c318ec35d802710220dac257805d00b6096c0b082570e15096e07b887e84af1e1c72f8e7708e60ae430c84511069095632782eb06a2215c0ec885a84a714dc11bc65b022d08ce05587a8837302340dc41b18362290a104d01d0411081e64e8613040d05f60be8a42846335f46d1834519cd081e15b801083c7078c103420d9c763c0c1f441fd812e3bda0fcc1fb03fe27b20f6c1ff03f626f20efc5490b39076623b8fe4839f0f243b4406f80de21da0ddc0ef057a05320dccfd9002106d62398d591d2d06c676a8a88835f15a47a08f8e83433b445f381a0834f2e7471241a592d2076c78a41918452349a0beced3151105de23d87e882c71834021415f81ee05760ff82bd03220aec3a041078fd6005a07cca3d015d03c6352815c817b02240358977126a250c07c88c101e225f4257863906d6122c643898f0c4e3a1447a8962815f01ac0448113129e02bc077894301e225f441c81a6811324d44a180f9118203c44be84af015e03bc4c68fc112de02342b88fd91ea6260408081f7011101ae035882b00d619d407c894312b2)))) (q (q (q (ReplayFast.packedGroup 6 0x1e74339818c8127005c5448a6b011a024c548419780022bfc7b681690fa21cec32d814d14f23b4c0fb801715962314584418d82d21f44005917882c318cc000800b02d21f440518161031a2d643be418d8bee06e454741618002028c3058001014618cc32d800b02d21f440a6877d215204540c6816113ea05a43e787bb0a4603144ec418d82d21f4439d865b0002028c0a6811502eb2cc40574173804e08da0b8c7b10186233419088c882cb273c4ec8d1b11a104e63e881688217420c2b58b8680bf301c02f8aa3181503ee10280fa8213042424190a8820f11646ac40fd8d62106c35740cb811a019e489801101862c22013c1670656009c20c872720a2139c000808d170e019c065863f0872082c36f40cb80020234033800b01fa032c2fa40fd836a2d640b28c9c80cf0194033905510820b5c0058b590ba502867ce8ed31ec5009e07e80010cb6123c05081390d7618f40858027020e0ca485086570d621244218403b807623942ea88c280770a9c01d91550baa22fa01dc1b50076232446387c91199041e32d81070b410596339867109fe1dcc2ad41638baa246a050c0a10109039632d800d0b41028600080fd0d7618f40858027027207dc70285810142004433187d10e7618f4769830311cd028609c8581000203f40fb80a11c0a002c00880c31eca039209cc00101fa196c579808d0295042e00080fd0016173c2f08017011a06d42a48bbc808b12e421c8e891b1201147a8856081fb238c89084390c7a195c8a440c58c9a0d4a047c101091d01ee04680e480c30804030404b9cd618641b4403f831209ac01f8717011d00ee46780c3139900360b487d10e760044085813902c203f4006801703ee0af4077803b0622052406284bd030100ee0b487d10e76005c0fb82b70c261f4c04686330b1e051c47980c31595003632c810b0c7a149415686310bc200ec2f085250aa2042c719800d0bc218f42928659055a18c4829804b0976013403d8947008e21f41f783b9093a058c2fe86050afd058e32c814322320b140ce41618216149432c82ad1aee058203dc6590032086c0f2819d00f60fc41f78409093a050a0b0c1610022042c09c808d009a273c06188d082c3004432c810b02aa04e40b487db0ec61f443c2873b011a005c0fb8161057a03bc0b186e91eca030c5e089d482c72f042c44161935626b473089ae82b744f4072403b866e095410b855100963e82006c65b001a00ea0aac2e502e504e62398525002205a43e8873b1d2e268c0fb82bd01de11fc24389c51645042e08585e10a4a00440b487d10e7604e47338ed28273269c09c80110cb6088209cc011020e042c07e813914f205a43e8873b0016010c189896c82730044085865b1cc6012c04680e5022b269c2ea8a94821700440b487d10e76042c00b81f71da629aa085c01102d21f4439d801703ee3b4c07e878514f23984541410781fa00440b487d10e76041c00b81f70205041e2f085251cce03f400881690fa21cec081ced302e103f600885250cb205a43e8873b134607dc15b82a51aed010e2588ed3129e0adc30680431da6298c76980d3134d039607e86070c263b1a05cce050bb6053405c806b0baa02346f186630fa21cec15b860d01ca03dc1b78aff1bb62aaa072c1170142246a05ccf651e1e1daa009c013017103860098eb881bb004c38240d780261b3205ec0130de5023e009808e816b004c375405b93a62a2201dc5250cb200ec2a690cf02aa15ea01dc9b90cb205cc14d82ad05b60c5c8408fff0a4a00ec70680351da100ee2a482ad0c7a0234138811517ce38ec0da90130242049486c81f711ba06d433187d10e76123c443849307ce44f42c78206801b19640b9856d01ae168c14d803b001a3b4201dc5a31372035a018c78500b5003629b856b0ada087410d865905da16047678203126616fc6df8031008e24f405a8199017a3fc4618800d18ce033401d40bd8ada24f432c8173053617f4879856d0b7e24cc76e82ed017a00ee789813100760b4c3708da30ea20c7a05ec65902e60ab407040b5816a15b42b58dbf0b7e3b7432c8173055a0bb4202839b017a03747f88d6f05a6093c6448f811e26038628680a30349003612c80b51dba11cc05e8ba71b4e327422683d502b601c437286f70ece00341c240bd84da0ab417684050736037416983011912063405e40dd80263b7416e8da1024a1b7478940d7855a19640b9880d022e18f414d808901ae2d9432c81a081af15542c685a11b0902f665e839b197501862ec832280bf301c13d82511a3101765cf81a680b7113c47d405989a6166a028ce53036101167448d89039d00b67f382bc803b18e414f401380a2196c0a6801d00a2004c3e882130086191445181f3005a1d7402c8347062e065c022808d0cc611cc306805b00be03940fb81fb020e2084241881a80b3084c0ba802c808b00b402880130fa2010c323808d11123f64425402d80a2004c3e880430c8e20da00ec05100261f4407080450085004e39581f3005a01640098261003a09740424059805a016441a8161108d01660f981f7010a00b43b8801d04b6017441d402d805a016441f805d909e080444f4059805a1cac02d805f0026098c2ec889e805b1cac0f980510a4e268c0fb802c8027004c39d8051105a058c15b40458c8e224a016c21300b6) (ReplayFast.packedGroup 6 0x7c012801703ee196c5788045006200d40a680c182d21f443958b690fb61d8c39d8ed3057a03bc561892317822a72022c01f004a004c57881690fa21cec00b81f713f226847008ed311a606044d440318cb605340b487d10e76009400b81f70026007c0578ed322aa184c0da803103022a72018c013003e456c0128017011a22dc89080451de63fda009c031004a196c0098e630265004e01280e500620094275801f011a3a240da800d02f60e4c013839f01821ca46f380c3002644f47bd406593ea2cc454a403180620544009403180220234012801703ee27dc76c87d30cde18cc013818114d630e40a389a68027009432d8e63004a17841e584b709d6009c0468ed90f9e1e3c3e8873b003e02bc32d81f7036a003448a85a102f601941cf80c11bce1ca415b861900260a6c065869502e223a414980d31b2e0e6c01840cb819623a2009c4eb015e075c17280128197023476c87db0ec60ad446840c1932e37fc6ea8dfb18de100c09384d51941019600f8025001a05ec0fb84eb004e02340c081a103960a6c03289970fba367c6fd8d070316100c13580bf01c10196012800d011a3b643e8873b0c8619bc00f8de70e52010c4fb811506b1004e76c87d70e4a36f46ea8ced080a073c1fa8012804f009c02bc1e50049009e012801703ee009a012c1b901c6244c06580e3003e023405781b9040a009403280c113e2015c52740c1895e19e440e84cb0266131421c84a5077a0ebc04681290182015e0fd80568253415421c81b913d6277c88b81d513d1019600f808d00ca05a43e981b91a1218cc4dd87c680cb2d64287402581c6081409980cb00ca006c2948ded0e4e0ef4012812b025208da032c0cb087206d4046865b03ce01945388489027e167c0a5811683cf007c0dc8d09168606d40468b591c55032e07181b50372032a071c0af046e079c0468ed90fa21cec0dc844b01c6292c59889ec83cf007c0dc8b6081c706e45484027811a196c071401f804e196c08b8657003e079c46e801683cf079400f4181897a05240c0403b8cb600ea02cc0590a99079632d800d03bb16840ac4181862206040f341a7862613240d341b98372094c0b487d10e761e9c04688b3220627d402089a71da600420eac13f14e1073e1368277045d06de4ce80f7139d00ee006803a804300841ed41b3804206da0d3c0211c610696010852e834300841f6419d80423d2a0cbc0210d3d064e0108364830b00843aa417d80420e220b9c02104e10596010824482c30084139415b804207a20a2c0212121037e01080de828700843fb413f80421b1a09dc0210d2104be0108630824727f44ec89e5099e1a5a080c87d0816459207ece091dd9038e02b814c817742a43be40b99c8e3b5a05bc59d210502b662d80ae812707ec149863912f23892043c6e3016901ee080813280d7195c1a8404f84ea0d7c10a40218c7a0814010863b0112013c11482251711013e0278b8b04462e52010c04f0c7a18ec010859b0b0640c45d2806b1eba2e44114893480d718f4102804f174a2e441268b9a807b05340fc80ae804301ac01e8021226615ac31e861f0c3a18ec2d1857880d700f4010856d017100f6010804f0d0e18f4342803d174601ec0f18ba107e201ac5bc407b809e00f431d8b8b04560222035c3d3011a01aa01ec22d00f50086010863d0c76164a010c0931eba013c343863d0c7618fc34285a3174a2e4411480bb010e2ec412582691b1e37d401085550816013c5d286d70db21c6437181dd007a2e645c082890aee03241ef8bbf015a2edc13681851f15024e049907f1752013c31e86890cfa18ec09780b6812741fc0498bba816f0d7408b404f816e038c83f840b1b1e033c81c861f0c3a0a74782804e81c741fc31e863b0b2602e689c8bb8816f41fc0434093875a0e945d8408783260e84232407b8c760222035c63b15dd019e4d98a428077168405b401f8002002c03d808d02d21f4439d8785003e00ec033806b14a603dc0a2857080d7000400f81690fa2002c73740678002024c00f807b0016019c338817d027e294a033c0010126007c29b807b02d205cc3e8403b8002024c00f853700f605a43e8800b02e619c40be8fad14a5007e0468067003e00ec0438010807705a43ed87630002009c555801f15fe06cc1a5836f00d5007e049801111f60004049807b02d21f4439d808d032e002c31981b51cb603bc00f816500761df200fc0270cae0004049807b053606d431e808d032e0cdc156918902463e7c35780fd194a2d8c04b8c8b05160a1c0a186cb0932038c093915d0c6202e409d8547008e007a091c07b055a0cdc32b8001011a002c33f86810d061f843cf8ad30bfa331c17180e30236048c05c81f71f423bd40ad828707de126c0f540b9804e0a6c0da8d0f015d021e0da80c280f705840498001001602140fb801100f602e40438f64817305a43e8873b010a07dc008802701260af407b80010016196c03d80b911a106662d0854a832f00340b0418d8efa05f633a867100f6294a0b9c00b0cb618cc3be85d106fa05320b2c6730c2619c450187730571019e000808d0126019a0b0c001012624240dc81650021019e4af806681430acc5bb409386760584049890102e5024e0cb81690fa21cec000809303ee05f4241800b014207dc37480108127065c00080170126)) (q (ReplayFast.packedGroup 6 0x53400380270006009402b8065007e00342ef8109009a0dfc6814065804a04a40468003029a10d40398ed50e821e2c1bf8454804b000c0a686c100e60c4c01281d1034e005c084803f009a08d442480f51325012e057814d004e01642588637018201b4021866f0cf61d0c003801703f62cc415e803f024601cc05940078182001c0138057029a012c0268671002e060c49d404b822e001c0728057004e04a406089031276012c04e8af2800f001c021806d002a019401f401581360052032c0070086053400080c11aaa05340c18016800f05340328693004e0304044803f000e00fc0568016811319bc00b801506220ab404d805909620222000c0010015030606980cb003e173c051c3c11862149c2e582870976154472783ef1c8e0054011402583260092040c175002d01b604084eb00da19cc0698059029a049c31c87c70f0e028c013808d15e60dec87140a3810213ac0a6806d024e034c33982a7142639aa040c001008901b601f8059065601b4000804080db028c14d8017029a02bc02b863903f60edc03680811719028e19580c08083010405140758132025c048831300ea2cda0b0c2e902c205a46de839b1b6105a638186810cfe0ba467781011b920e8c6d8416182c20ba41d383ab1b55058638186810cfe33bc17483a102020e9c6d34101820210a20a4cda10736368a0a1c8f703e209220a0cd890abd03b601e85930b4634b2063c43f093d028631c801700b212d4069809d0a7a0edc03980c0813b19bc000804280db01b414d80c116f60eda020c0410bba0052020c1170166045c050809b00820272050c1a1022d02762f18014813719fc2ef802481273a240094089812602ba00ac149067612f404480910136027404f801503422152044c311097a04ec0b88161011202841e380c70c5e1104183830b005e0a1475340c7862212f41e380a1094214140e280ed005d022618880890c5618b43128142811305c40b08311097a04ec0a08c5f094a1414317817f060e0c2c72489a5018e161c2fe81a1067605a405f80c101122f0c691414182e205840d08311097a04ec19d818109420504282817f038a0634185816b1892025c1de807c831b0c443c08e5d077a310c622418182e20584188862f087e0c2c724912907920bdc2a8800282c30c4425e833b09b6128462f862f075e0f142088415060e013400f9129062e058408f8cdd008505c618884bd02760cec051818102e20f1462f84a508363d7a0c0c31120360c2c184862d227d05c625e80a3078e0c440508171038a1be4624802f0616278c04a89a482e31b0c03ac1bf00e905ae188830b061206ac7fd416986220524317830b060e0a1405185fd0002136c300818e8097012c3088cfa82c7160c08f800300e6032c28f816282cb11dc5e44163802e08f40a640738a2201cc068812280e703bc6ec823b0626074426186c100e60d342a9407386c204ec0638072828f16340574029878212ec78c84a5093e00a477041398be60f1427282cc8267177c119412f888604a40d0800a825304cc09781390252415421c813f0912357a09cc133025e07740948001023e12a40a38915017e05ec09c814b871602320a3c12f20aa329c4588608827316642c18dfa8267016425a8056825f009c25980568253015c25780448077339c3338cfe806300c411a803a8007000c5af40fb800603ea003c003000d049e001889c8247000c182411f80062d9208ac003140d042600184ec81cb000c6ad40e380061fd2069c0031e71032e0018f088187000c11c40c18006203205fc00307f102ee00188ac811b000c59c407b800628ea032c003158101660018aee80af000c490404d80062daa022c00316a1010e0018b70807f000c54d403b8006254201ac00313b500c60018936804f000c58c4025800607048a58b5e803f000c8ab4017800627ea009c5e11aad0046156812e801302fc01f40038022000c0b487d10e76002405781b90cb6045c4f6804116622a42001c0090a4e1774001865b0331003626081648007000c15782ad001214b43e2800d0025000e00680030027196c20c811680070024001865902e614b4006865b022e168c020816b0f8900260138025001a004c01880171fee40c41938025015e0b9400482d9036a007c8c08357024a34a200fc65b00b204ca009c013036a00d2009c1690fa2004c005801f153218cc05d4035815e05a43e8803100220234061873b11ce2cc44684031802e007c0098025015e00344c58a9902d21f3c70387d10e76002c319801100ca1df42ea81230f75005e32d8013015e00c400b814d11b600d408490a91f2200ec08a80a302c6234201dc1690fb61d8c046877f023e39942d489f4806b005c02b913c802f023401880130a1e005c653800a802f009404680310a1e00d400b81f702d21f4439d865b037500d60098057001500c600981690fa21cec00f8025015e18cc8ac80350062032c3be81e5001500c68ac81690fa218cc00b81f7031a005c0fb88fd143e0304578401380620094022803b003e004c8ac85e10cb618cc0268e6303422a640fb81690fa21cec3be8a570086296a022c031004a196c022807b194e201c00680491b1216840e94045803e004c8ac80af0c6601140b487d10e761df4065c6130ce227e48aa8c98808b04e433b915912462fdc58d40318026) (ReplayFast.packedGroup 6 0x2c20e801d1cee11cc1ab8205062e019403581370636066c2844065914a24bc080403d80ca102c7648fe1125e229401e40658006194c001807500ca22d4214801d005e1afc334859d0bc2223c04b80cf15c601e40a1807b0aa218ac03f85191ed2128203dc357005e010c1cf8d891d1e24cc0a7803302a601b603688d080f3149c05c808480eb12ec214406da1e60fec2ac891880cb22d4214802f07c6070c0648e2d0f59007600180431c9a33bc0178e77003a01943e5812b035e01ea032c003003a3acc102806500da393473b847300f2003c03a8d2a80f3000c6778833000600747598205015e042c51e406b9a4e0e6c692401d80060194036804300d600bc00080af1d6e01e407780f7036e3dcc0fd8db71a4e3624011801d182e055c65e407980063adc6778e7700f204ac03dc07b106616fa03dc32d06ad01e60018eb7126501d6000804301ee446c0db4065800610740328eb70b7d01960018043083a0194210807500f200040358a790ce6273c726858119de002c7598061161101e6001800100da39342c0804319de002c0358e7708e603dc82d80790c2e186415282a708a22e1c05887890bca083c08587b30aba2a4a03cc003000201b407b80651cee11cc55282b906fe1d043c58c8109762cac75980930bc237742df4075800201b40218acb01ee01ac53580651fde2b42038c5cf01e62d62036c0031c9a1604021806b005e000403688e711f60a9c03889131d663adc48c80af071623440fd91551a4e1ce40ef8547018a369c291837b123611d447940718006010c47d8cef0016000473b847306fe438c3c487ab0a8a2342036c02f12090196001802f00ca33bc486406580060004677804300d62a2457f800b1cee11cc07b8ec100b31d043c58451086a2c8a029c13900790136324864b165900be0e4802e8097133c5a5402f805e0134214804a809b0344001404b815e000c18986bf06c2012c026805300aa00bc1518c1b02a216fc6d58e3b00b20f3c6e0821900e20d9c6e586e108020732026c00306261afc1b0802f00960a8c1ad827f02a239dc02c804d024242ea02cd0830005013600185bf1c761afc8598219006601347a38f4107d61382026c055074633946d48c891b6636bc200818704ee13c4070404b82ce000c021802f009a0c4c35f83611d7a3c441ad8e9b0002034404585bf009638ec12583cf03da0e8c695404d80063acc00183130d7e0d84788802f1d7a00c2017c0030d7e0c4c1ad836104fe308c06882470b221324788829d1e0a40e403a80ff11b2081484182b10b3a13a40fa802f077a031a025c2051a4a33946d584251b5d0006000804b009a0dec50e404b80060bac06880010852290c4d98daa8003000c0008c23062639dc23980430d7e0bac068800b1486059c52d80d51472235c36a4001809600045258463000501360218a2a8003010c515804d0002000c73b84731472237c528864d07164144265805787461e0a000c0430002000c67782eb1c9a160452190510996015c2f28b8680af000c73b8473147229441c582c0809b000c0218a3901a2002c5218a5114b6000c1c5864d009639dc239866f099e3dc43c8879311be292c5fb87a10bc2035427a841d1c9d012e00182eb00960344021800b1cee11cc51c8a2b086a0dfc22787890f5602bc83c899c8097000c2c08585210a2942022c503026d010e41c8002808310844f2403f8e22000a01ed167085100c61ca85be804f38b47a385be804b0e4c2df401f80061d64495401d8a3213ec098401789d2127a00ac0af03fe2a42003ccef0007000c00a8007029a005c02b81830141001e00180e3029a000c03680150c72009a001c00708721ccc09480030bc2001c051801f009a19c421c90ef01de3a142448003011e00740a64015a26a001a001c117000e0054012806d098a01040188003194610c45ff849908b604b465340318caa05042af8ca70126201c083819680070054012865500821aec79e804d040a00f42c985a31a2e00c4020804d004a00f40018593002a195435d8f3d040a168c68b81150de200fa020c02500da00540cf80790b4500960038bdb004900d6006813c804f034c0948043011a05dc0224025802a19640aa80af004a009c2f081270186173c0a686390cf61d0c01f8b31002d009e012868b000e0054013813f04120b9407640278872001a012c02501c6001c00a802505ca10a421c813f0972009c104803d1a55009e78d8025002a14942a582e501c610a400a85bf1c7638242b4804d1ae6016477a83ce804b001c2628afb004a001c00a855f0cb205040498439032e329a012c5a30b260b9407d4015804a005408f85a1028e009c5c2817b017e34e401a85a50a9d00d608f81470b4202bc6fd838b00f607ec01a4027823e051c2d080151d120e4c0138041015e052c039800718d23b3c6c582268083047c0a385a10852038c0a58df2804f05640034025802a001c0ee806c802b058c08f85830b36000c28f803d040a032c0a68b930a7e38fc3d781290e860104769803e801b029c73c40078176001c012830f001a32b4021400d8096009400a800d008a002c0138637018219bc3f3878b011a048c64040258182009c31b803f001a002c339814d0cf61d0c040400d80960094003814d004e1784006803f025e02340398ed50e821e2c0ec40258096))) (q (q (ReplayFast.packedGroup 6 0x77c007838701fa0e5410c81b31e8e363c05580a9055a007c0238065021e0484017804b00ce032c02d804d18a22c0c50d8aa71da6111c4838738801f001400181df00c2151c01685bf085222d40fe8833204a00640238121001e452c046843f004601b2007c0050b7e22d40fe902500f210a45c1800f00ca331c59483bd1d75011e03c8059016e0044032401980f20064002400f800a01e400d83930b7e07f4812800f00330494067400f80c2001400d83930b7e07f481280330c0622d47b4800308520f2c0ef8547005a43940248933008a011c00c801500160074036824300ca014c0a4818900ea01cc057800f16cd01ce039809680eb142c4948c1e80e705dc2678dd30f7501b601981fd0c060e4c03c914b17d212ec09d888f01460be443c806c80c3167400140598f8640942f54057965205f2029c17b0c6e379c5d5404b96a610a4514801e808710a425d807b0bbe0f0402940398852007c01c805f1381010603f800480130e6c6bd8daf08060022002c0bb000900f625e84a48077037c086403988420104068803b015e0a4c6bd400f806604d42ac90c2800b00e400780051b1e318a01cc00500ea00f433f868101a6007c0808c62806b06446be4005800a01d401e867f0d0200d401c801f0202364a01cc083015e0e74694856d1b7100d6419800f81a6007a002c093000a373404a800d01aa01846e880af00ae35d40078039006a370c02585ad16d9003e04980051b9a0254006806101aa374400780af00ae35d400f8043006a370c02c89290b5a01e401e84210cfe1a041f38ae880b3012c02bd0311a5100d60498095082600d4520404b8b92173433f86250079010e04980051b9a03546e8800f003e015c01d85e700b239442108072801f024c04a800d22fa3da411f81a9016d00160498005165a012c5b340058086373c00780af0126001404d8d28800b024c8188257051601e40f780050cfe00f2007c4cb0126374406d8db9178a003c62c85e7192e0b4c0f78079191e00f4234867f01d22cca007c093001d036e7f08079007a19fc34083951b5a370c049840b003e0f9c1e68ad915a2133c57840438b02010a06bcda11af60d1467240d5801a3f8a069c3a9074636b2068c37b08422bfa067c2df05b20ab405640cb8016032a021c0790085032e0338d5500b5031e2f0859c80070584001400180020472062c00112c1030e0d78002818300040ed40bf923e000a05dc93f000502e64958002816f03ac00140b39d6e000a058c001191502b60008a20814f000477540a380020bea050c0010e9502762a1800281370004714409780022d5a049c7ed0005023e7c78002811b2744001408b9c9a000a044cbf90005020e71a80028103000418a407f891a000a03dc6b7000501e6329800280eb1944001407380022a82032c0010681018600082a080b3000455e405780022aea028c59700050116000829a808719b4001403d8cd6000a01dc001156900e60008ac2805b1994001402985d2000a012c8b3124d007e8658001005a00cc00f83f3082e371c6d58039004a03744a68d7e804b00940ca818b0075007e014801f072a432a014c02909c20e442df403b991a0494674402d805200b4018c0031e2a0582016d025015600c2014c0af000234ac1148862804b37141d28daa803b000c23980f10cce00ec1cd8ce4802b122c001400f87162cea000c00305d602bc0018029002a00740008e7708e6010c08990830b020114028800f0846107c012802d1daa0ae453c8a93153a18341c584cf00ad00b60018015003a39dc23980430e7e1ce43a087b31c0e1e3c3c58c8116223dcc58d8a790c9a133c39e869b08d60a542388277063a036c06b4025800600b40148045022600f402180d1001639dc23980610e821e2c57c805908a1003e0018113007a420c0148e7708e600940074061800600a400081131daa2a0a02cc003002a000473b84730c322a941bd802518ae0e645688c550bc200be25d8970804b005401780430f960092028c0030226010c068800b1cee11cc57f805903610116001811300860344005802f1cee11cc0228aff00a223fa022c003022600bc4828043005e00044738fef11f500a601680610006010c0688015005e000473b8473022600a407b804500ea243448c81030c9610d41c584cf1e161ce2014c0030086034457f800b002a00bc00080450eee040c7b98d550e7242a47b2878f0a4e01d40018015005e39dc239804d099e11ac219802880c3000402181fb036e00bc468402d80ca0056001802f0002010c75990850b0202bc00a80d100162bfc4868b4306fe057a00ac00300c242142c08eb300e6010c275800b015e000400a8b2b06fe057200ac00300023fbc0168113002901ce001804309d6002c03090850b023acc00e800116362c2430789ce80c3000c84285811d66010c039800b005e000403a866f00f22c2403089ce80f319bc02180730016000407b891300c2234203ac01d005e00040218b1b01ee248a022c0430002241407b8af8807b000c73b803d0a1a03340178045085e10a420485e100ea008c25d83ee80eb000c73b850d085217840928eb300fe1542022c003008639dc01e850d001603340d6841d003a000431c8473040a10bc2148083081604cc5ac806b008a0c6a032c0b7000500f600180d11066000c01e8eb30086) (ReplayFast.packedGroup 5 0x284012805c801f000403d80b9040900360028015000201ec05c8211066e0c5c003800b0116004c02f8071014217dc71280c502ca273a004c0010116022410c80090b7e0004003807b00f207f40218ca480130014000808b01120864003807b0d26155405c856b00660b6409285bf003a052401f81890012005c02740098002022c044821904620e6c06b4003881e023a000c041015e003c0008003018202c401880188007003c002800300a20024006856d0039002600780050006014400a800100f200342b2856d001200ec2df8049106601ac017801a8013000c0078051001a15b40988009126500360198223001a005c00f83a30b7e0e442708d24802f00340198225106610a42178a3d019213841068ed0801b00cc1128f111af60e8c1cd801f081635f2004c055001e00241f98f110062003c001856d0ad60b4c02a805108520f2c6df8149031209e405e80b50ef61b8c632893d0072078c01a4009801e000c2b6856b05a6046c27485bf085210bc1e580c91b7e052449e8939031209e40438c6480030014001802d001a00040048017000a0484007800300a201e42df8e3b0ada039c2f5815b0046068c2534023801e423405380f8802f10a40fe88b5030a0192004c005001a0004090800f000601440a88079013a04442b6815b003a16fc0a4806b116a20cc7b48009006e35f2006c00f000a000c09281bd038e003404e81110ada08742df8e2f0852319c264849e801b00340028125001e000c028802d030a08140228023059e03e2006c00f0006014403c8429003e16fc77d856d0ac6006413f86ed09c228f2000c079026200341688017085216fc0b990d90001005e098800d05a60014168903b0232046c007800300a200b40c2820500ca00045a7828d031e0692006c131001a05e400b84290386125426484a2802f000c00785bf1c7615b4524803c801b04c408d800f000601e4023816f002e10a42df8e3b0ada158c524849f001a02543778854802f00140078003008e05bc016816d027604c481d811b10460f941f087210b7e0e3c21f8016808f003c0258045008d012e00281312076000c02884c9014a08143468b4f07de0ef4390404780060144214801f0b7e3bec2b682051479006e00d806a80730f2c1cd8c1507be0ff46d4401380f233cc16f82fd05b1004603c8f550bd60b640088144801f003c0098061015e07f40018429018e20cc51e821f0a561542017c39b045235f200dc2291af5004e001800f00f216fc1ca839303661674156801b013202ac0028015010a004c78880d900fa00e2011c07905be0b7414480ac801f01840fb8005002a01e423980030a8e)) (q (ReplayFast.packedGroup 3 0x2cc06185630ada0e3c05c802b06da067476184e1000a002c077800d00de04c2006c0010116000c059856d018601ec05c84e101f100160028015000e032474c8c3f147a007c0988efb00ee217a005c00100f6000c059808b0186002405c84e10ada00cc1b68563033a086471d80450022017c601800d147a344c29c81e0800716fc00180c9019a02640058001000e10a400483370116010c25d80bf001e031c1f7400f800201ec03c800500420ef424b849b010205e4082812100ad000e00585bf001200040038ec3004e000a005c0010012001c2df803f000201ec05c8007066e0c5c00280150016022c007806b00e2) (ReplayFast.packedGroup 1 0xa4003800100c601a4048809f170610bc1e7887280030004045807b00f2002419f833d0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26092 : (runProg 6 (evenMask 217) (s26092,get4 s26092 0) p26092).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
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
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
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
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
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
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h4 h28 h30 h36 h56 h64 h68 h76 h84 h86 h90 h91 h98 h107 h109 h120
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u27 := (R u91 Z1341 91)
  have u100 := (R u36 Z1818 36)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s26092 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4055 u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z882,(R Z5334 u90 90),Z882,Z882⟩,⟨(R u7 Z1993 7),(R Z6961 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R Z2875 u120 120)⟩,⟨⟨(R Z298 u86 86),(R (R Z4580 u56 56) u120 120),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u71 Z1165 71),(R Z5553 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u36 Z2253 36),Z7220,(R u36 Z2253 36),(R u36 Z2253 36)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u76 Z470 76),(R Z5023 u107 107),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1487,Z5772,Z1487,Z1487⟩,⟨Z2488,Z7472,Z2488,Z2488⟩,Z3430⟩,⟨⟨Z703,(R (R (R Z5180 u56 56) u84 84) u120 120),Z703,Z703⟩,⟨Z1729,Z6094,Z1729,Z1729⟩,⟨Z2666,(R Z7693 u28 28),Z2666,Z2666⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4163 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z971,(R (R Z5373 u90 90) u107 107),Z971,Z971⟩,⟨(R u36 Z2041 36),Z7002,(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u71 Z327 71),(R (R Z4684 u56 56) u120 120),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5605 u56 56) u120 120),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R u109 Z2344 109) u125 125),Z7292,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,Z3245⟩,⟨⟨(R u76 Z576 76),(R (R Z5054 u56 56) u120 120),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1575 u27 27),(R Z5798 u107 107),(R Z1575 u27 27),(R Z1575 u27 27)⟩,⟨(R u57 Z2512 57),Z7520,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3505⟩,⟨⟨(R u71 Z742 71),(R (R Z5207 u86 86) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u36 (R u4 Z1828 4) 36),(R Z6502 u98 98),(R u36 (R u4 Z1828 4) 36),(R u36 (R u4 Z1828 4) 36)⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R Z7733 u28 28) u98 98),(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4244 u56 56) u86 86) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1067,(R Z5399 u90 90),Z1067,Z1067⟩,⟨(R u121 (R u109 Z2128 109) 121),Z7075,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,Z3018⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4918 u56 56) u84 84) u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u91 Z1369 91),(R (R Z5650 u56 56) u120 120),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u126 Z2388 126),Z7364,(R u126 Z2388 126),(R u126 Z2388 126)⟩,(R u126 Z3306 126)⟩,⟨⟨Z628,(R (R Z5081 u84 84) u90 90),Z628,Z628⟩,⟨Z1603,Z5839,Z1603,Z1603⟩,⟨Z2584,Z7586,Z2584,Z2584⟩,Z3569⟩,⟨⟨Z788,(R (R (R Z5265 u56 56) u86 86) u120 120),Z788,Z788⟩,⟨(R u109 Z1905 109),Z6884,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2761,(R Z7754 u28 28),Z2761,Z2761⟩,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4411 u56 56) u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1100 u30 30),Z5514,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z2188 u98 98),(R Z7147 u98 98),(R Z2188 u98 98),(R Z2188 u98 98)⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R u65 Z422 65),(R Z4951 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1392 91),(R (R Z5740 u56 56) u120 120),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2435,(R Z7436 u98 98),Z2435,Z2435⟩,Z3372⟩,⟨⟨(R Z677 u30 30),(R Z5142 u84 84),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1658,(R (R Z5861 u56 56) u120 120),Z1658,Z1658⟩,⟨Z2640,Z7615,Z2640,Z2640⟩,Z3618⟩,⟨⟨(R u1 Z823 1),(R Z5293 u86 86),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1960,Z6900,Z1960,Z1960⟩,⟨(R u126 Z2815 126),(R Z7798 u98 98),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4087 u107 107),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5342 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u71 Z2007 71),Z6976,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 Z308 7),(R Z4599 u107 107),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1172 71),(R (R Z5569 u56 56) u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u76 Z2281 76),(R (R Z7249 u28 28) u98 98),(R u76 Z2281 76),(R u76 Z2281 76)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u76 Z481 76),Z5036,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1497 u125 125),(R (R Z5776 u56 56) u120 120),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2495,Z7490,Z2495,Z2495⟩,Z3452⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5187 u56 56) u84 84) u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u36 Z1770 36),Z6350,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u36 Z2674 36),(R Z7705 u98 98),(R u36 Z2674 36),(R u36 Z2674 36)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4182 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z982 4),(R Z5378 u90 90),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R (R Z2077 u100 100) u120 120),Z7018,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z331 71),(R (R Z4712 u56 56) u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1245 57),Z5613,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2348,Z7301,Z2348,Z2348⟩,Z3256⟩,⟨⟨(R u76 Z584 76),(R (R Z5059 u84 84) u86 86),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1583,(R Z5803 u107 107),Z1583,Z1583⟩,⟨(R u121 Z2541 121),(R Z7525 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3519⟩,⟨⟨(R u71 Z749 71),(R Z5234 u86 86),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u36 (R u4 Z1836 4) 36),(R Z6562 u28 28),(R u36 (R u4 Z1836 4) 36),(R u36 (R u4 Z1836 4) 36)⟩,⟨Z2723,(R (R Z7742 u28 28) u98 98),Z2723,Z2723⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4276 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1074 u86 86),(R Z5403 u90 90),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2147,Z7084,Z2147,Z2147⟩,(R u57 Z3029 57)⟩,⟨⟨(R u71 Z364 71),(R (R Z4928 u86 86) u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u91 Z1375 91),Z5713,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u126 Z2394 126),Z7384,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3321⟩,⟨⟨(R u109 Z635 109),(R Z5105 u84 84),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5843,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2599,(R Z7591 u28 28),Z2599,Z2599⟩,Z3593⟩,⟨⟨(R u76 Z796 76),(R Z5271 u86 86),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1920,Z6888,Z1920,Z1920⟩,⟨(R Z2769 u125 125),(R Z7761 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3835⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4515,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1135 7),Z5538,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2207,Z7156,Z2207,Z2207⟩,Z3119⟩,⟨⟨(R u65 Z430 65),(R (R Z4988 u56 56) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 (R u76 Z1430 76) 91),(R (R Z5747 u56 56) u120 120),(R u91 (R u76 Z1430 76) 91),(R u91 (R u76 Z1430 76) 91)⟩,⟨(R Z2452 u107 107),(R Z7448 u28 28),(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3382⟩,⟨⟨Z683,(R Z5150 u84 84),Z683,Z683⟩,⟨(R u1 Z1672 1),Z5868,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2645,Z7628,Z2645,Z2645⟩,Z3645⟩,⟨⟨(R u65 Z847 65),(R Z5298 u86 86),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1972 u98 98),(R Z6909 u98 98),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R Z2850 u56 56),(R Z7808 u98 98),(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R (R Z4111 u56 56) u120 120),(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨(R (R Z938 u3 3) u27 27),(R Z5350 u90 90),(R (R Z938 u3 3) u27 27),(R (R Z938 u3 3) u27 27)⟩,⟨(R u71 Z2016 71),Z6985,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z2943 57)⟩,⟨⟨(R u71 Z318 71),(R Z4614 u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1183,(R (R Z5574 u56 56) u120 120),Z1183,Z1183⟩,⟨(R u109 Z2325 109),(R Z7265 u98 98),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u126 (R Z3210 u125 125) 126)⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u27 27),Z5043,(R (R (R Z514 u3 3) u12 12) u27 27),(R (R (R Z514 u3 3) u12 12) u27 27)⟩,⟨(R u126 Z1536 126),(R (R Z5780 u56 56) u120 120),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2501,Z7499,Z2501,Z2501⟩,Z3469⟩,⟨⟨(R u7 Z720 7),(R (R Z5195 u86 86) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1813 u100 100) u107 107),Z6394,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2681,Z7713,Z2681,Z2681⟩,Z3718⟩⟩,⟨⟨⟨Z35,(R Z4211 u86 86),Z35,Z35⟩,⟨Z1023,(R (R Z5383 u90 90) u107 107),Z1023,Z1023⟩,⟨(R (R Z2082 u100 100) u120 120),(R Z7045 u98 98),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R (R Z4728 u56 56) u120 120),(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5632,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u62 Z2365 62),Z7326,(R u62 Z2365 62),(R u62 Z2365 62)⟩,(R Z3260 u125 125)⟩,⟨⟨(R u76 (R Z593 u68 68) 76),(R (R Z5066 u84 84) u86 86),(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨Z1589,(R Z5810 u107 107),Z1589,Z1589⟩,⟨(R u121 Z2548 121),Z7537,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3533⟩,⟨⟨Z773,(R Z5241 u86 86),Z773,Z773⟩,⟨(R Z1893 u45 45),(R Z6622 u98 98),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2741,(R (R Z7746 u28 28) u98 98),Z2741,Z2741⟩,Z3784⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4304 u56 56) u90 90) u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1082,(R (R (R Z5409 u56 56) u90 90) u120 120),Z1082,Z1082⟩,⟨Z2159,(R Z7128 u28 28),Z2159,Z2159⟩,(R u121 Z3046 121)⟩,⟨⟨(R Z386 u68 68),(R (R (R Z4934 u56 56) u86 86) u120 120),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u91 Z1379 91),(R (R (R Z5722 u56 56) u107 107) u120 120),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2408,Z7400,Z2408,Z2408⟩,Z3333⟩,⟨⟨Z652,(R Z5113 u84 84),Z652,Z652⟩,⟨Z1643,(R (R Z5850 u56 56) u120 120),Z1643,Z1643⟩,⟨(R Z2611 u98 98),(R Z7595 u28 28),(R Z2611 u98 98),(R Z2611 u98 98)⟩,Z3606⟩,⟨⟨Z800,(R Z5276 u86 86),Z800,Z800⟩,⟨Z1931,Z6892,Z1931,Z1931⟩,⟨(R u62 Z2777 62),(R Z7765 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3859⟩⟩,⟨⟨⟨Z269,(R (R Z4543 u56 56) u120 120),Z269,Z269⟩,⟨(R u7 Z1143 7),Z5544,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2214,Z7176,Z2214,Z2214⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨Z447,Z5008,Z447,Z447⟩,⟨(R Z1469 u30 30),(R (R Z5751 u56 56) u120 120),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2463,(R Z7461 u98 98),Z2463,Z2463⟩,Z3388⟩,⟨⟨Z691,(R Z5156 u84 84),Z691,Z691⟩,⟨(R u65 Z1703 65),(R (R Z5872 u56 56) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2652,(R Z7645 u28 28),Z2652,Z2652⟩,Z3661⟩,⟨⟨(R u65 Z854 65),(R Z5302 u86 86),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1976 u98 98),Z6925,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z2864,Z7823,Z2864,Z2864⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4139 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z954 91),(R Z5368 u90 90),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u71 Z2022 71),(R Z6995 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z322 71),(R (R Z4664 u56 56) u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1229 u84 84) u86 86),Z5583,(R (R Z1229 u84 84) u86 86),(R (R Z1229 u84 84) u86 86)⟩,⟨(R u109 Z2334 109),Z7273,(R u109 Z2334 109),(R u109 Z2334 109)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u91 (R u76 Z522 76) 91),(R (R Z5048 u56 56) u120 120),(R u91 (R u76 Z522 76) 91),(R u91 (R u76 Z522 76) 91)⟩,⟨Z1557,(R (R Z5786 u56 56) u120 120),Z1557,Z1557⟩,⟨Z2505,(R Z7512 u28 28),Z2505,Z2505⟩,Z3498⟩,⟨⟨(R u71 Z733 71),(R (R Z5201 u86 86) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u36 Z1819 36),Z6442,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R (R Z2713 u100 100) u120 120),Z7723,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,Z3756⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4230 u86 86),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1046,(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),Z1046,Z1046⟩,⟨(R u121 (R u109 Z2115 109) 121),Z7062,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R Z4911 u84 84),(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5640 u56 56) u120 120),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u126 (R u109 Z2380 109) 126),Z7347,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,(R u126 Z3293 126)⟩,⟨⟨(R u76 (R Z598 u68 68) 76),(R (R Z5072 u84 84) u86 86),(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,⟨Z1594,(R (R (R Z5814 u56 56) u107 107) u120 120),Z1594,Z1594⟩,⟨Z2573,Z7566,Z2573,Z2573⟩,Z3563⟩,⟨⟨(R Z780 u12 12),(R Z5258 u86 86),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u109 Z1899 109),Z6682,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨Z2749,(R Z7750 u28 28),Z2749,Z2749⟩,Z3805⟩⟩,⟨⟨⟨Z194,Z4384,Z194,Z194⟩,⟨Z1092,(R (R (R Z5415 u56 56) u90 90) u120 120),Z1092,Z1092⟩,⟨Z2166,(R Z7134 u28 28),Z2166,Z2166⟩,(R u121 (R u91 Z3059 91) 121)⟩,⟨⟨(R u1 Z398 1),(R Z4945 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1388 91),(R (R Z5735 u56 56) u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2427 u45 45),(R Z7413 u28 28),(R Z2427 u45 45),(R Z2427 u45 45)⟩,Z3352⟩,⟨⟨Z663,(R (R (R Z5124 u56 56) u84 84) u120 120),Z663,Z663⟩,⟨Z1654,(R (R Z5857 u56 56) u120 120),Z1654,Z1654⟩,⟨Z2632,(R Z7608 u98 98),Z2632,Z2632⟩,Z3613⟩,⟨⟨Z804,(R (R (R (R Z5282 u56 56) u86 86) u107 107) u120 120),Z804,Z804⟩,⟨Z1949,Z6896,Z1949,Z1949⟩,⟨(R u62 Z2790 62),(R Z7772 u98 98),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3863⟩⟩,⟨⟨⟨Z291,Z4564,Z291,Z291⟩,⟨(R u7 Z1149 7),(R (R Z5548 u56 56) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2245,Z7203,Z2245,Z2245⟩,(R u62 Z3191 62)⟩,⟨⟨Z460,Z5015,Z460,Z460⟩,⟨Z1475,(R (R (R Z5758 u56 56) u107 107) u120 120),Z1475,Z1475⟩,⟨(R Z2480 u64 64),(R Z7466 u98 98),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3422⟩,⟨⟨Z699,(R Z5172 u84 84),Z699,Z699⟩,⟨Z1720,Z6058,Z1720,Z1720⟩,⟨Z2660,Z7669,Z2660,Z2660⟩,Z3668⟩,⟨⟨Z869,(R Z5309 u86 86),Z869,Z869⟩,⟨(R u7 Z1986 7),Z6939,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2869,Z7829,Z2869,Z2869⟩,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4079,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R Z5336 u90 90),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨(R u7 Z1995 7),(R Z6963 u98 98),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R Z2876 u120 120)⟩,⟨⟨(R u7 Z304 7),Z4587,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1167 71),(R (R (R Z5556 u56 56) u107 107) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2254,Z7227,Z2254,Z2254⟩,(R u126 Z3203 126)⟩,⟨⟨Z473,(R Z5024 u107 107),Z473,Z473⟩,⟨Z1490,Z5773,Z1490,Z1490⟩,⟨Z2489,Z7479,Z2489,Z2489⟩,Z3445⟩,⟨⟨Z704,(R Z5181 u84 84),Z704,Z704⟩,⟨Z1732,Z6095,Z1732,Z1732⟩,⟨Z2668,(R Z7694 u28 28),Z2668,Z2668⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4178 u56 56) u84 84) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z973 4),(R Z5375 u90 90),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u36 Z2048 36),(R Z7009 u98 98),(R u36 Z2048 36),(R u36 Z2048 36)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u71 Z328 71),(R (R Z4699 u56 56) u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u120 120),(R Z5608 u107 107),(R (R (R Z1234 u84 84) u86 86) u120 120),(R (R (R Z1234 u84 84) u86 86) u120 120)⟩,⟨(R (R u109 Z2345 109) u125 125),Z7295,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,Z3247⟩,⟨⟨(R u76 Z578 76),(R (R Z5055 u56 56) u120 120),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R Z1578 u27 27),(R (R (R Z5799 u56 56) u107 107) u120 120),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R u57 Z2518 57),Z7521,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3506⟩,⟨⟨(R u71 Z745 71),(R Z5224 u86 86),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u36 (R u4 Z1831 4) 36),Z6514,(R u36 (R u4 Z1831 4) 36),(R u36 (R u4 Z1831 4) 36)⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),(R Z7734 u28 28),(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4260 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1070 u86 86),(R (R (R Z5400 u56 56) u90 90) u120 120),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2136,Z7076,Z2136,Z2136⟩,(R u57 Z3019 57)⟩,⟨⟨(R u7 Z344 7),(R Z4923 u86 86),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u91 Z1370 91),(R (R Z5651 u56 56) u120 120),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u126 Z2390 126),(R Z7370 u98 98),(R u126 Z2390 126),(R u126 Z2390 126)⟩,(R Z3315 u120 120)⟩,⟨⟨(R u109 Z629 109),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1606,(R (R Z5840 u56 56) u120 120),Z1606,Z1606⟩,⟨Z2585,Z7587,Z2585,Z2585⟩,Z3570⟩,⟨⟨(R u76 Z790 76),(R Z5267 u86 86),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u109 Z1908 109),Z6885,(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨Z2764,(R Z7755 u28 28),Z2764,Z2764⟩,Z3824⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4412 u56 56) u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1101 u30 30),(R (R Z5518 u56 56) u120 120),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2194,(R Z7149 u98 98),Z2194,Z2194⟩,(R (R Z3097 u28 28) u64 64)⟩,⟨⟨(R u65 Z424 65),Z4973,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1393 91),Z5741,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2437,Z7437,Z2437,Z2437⟩,Z3373⟩,⟨⟨(R Z678 u30 30),(R (R (R Z5145 u56 56) u84 84) u120 120),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1659,(R (R Z5863 u56 56) u120 120),Z1659,Z1659⟩,⟨Z2642,Z7616,Z2642,Z2642⟩,Z3619⟩,⟨⟨(R u65 Z840 65),(R Z5294 u86 86),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1965,Z6903,Z1965,Z1965⟩,⟨(R (R Z2821 u86 86) u120 120),(R Z7799 u98 98),(R (R Z2821 u86 86) u120 120),(R (R Z2821 u86 86) u120 120)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4095,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z915 u86 86) u90 90),(R Z5345 u90 90),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u71 Z2010 71),(R Z6982 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4610 u56 56) u107 107) u120 120),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1174 71),Z5570,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u76 Z2284 76),(R Z7250 u28 28),(R u76 Z2284 76),(R u76 Z2284 76)⟩,(R u126 Z3207 126)⟩,⟨⟨Z484,Z5038,Z484,Z484⟩,⟨(R Z1498 u125 125),Z5777,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2497,(R Z7491 u28 28),Z2497,Z2497⟩,Z3454⟩,⟨⟨(R u7 Z714 7),(R Z5188 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u36 Z1773 36),Z6358,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2675,(R Z7707 u98 98),Z2675,Z2675⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4186 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z986 4),(R (R (R Z5379 u56 56) u90 90) u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R (R Z2079 u100 100) u120 120),Z7020,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z332 71),(R (R Z4723 u56 56) u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1254 57),(R (R Z5614 u56 56) u120 120),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u62 Z2360 62),Z7314,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3257⟩,⟨⟨(R u76 Z585 76),(R (R Z5060 u84 84) u86 86),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u91 Z1585 91),(R (R (R Z5804 u56 56) u107 107) u120 120),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u121 Z2542 121),(R Z7526 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3528⟩,⟨⟨(R u71 Z751 71),(R Z5236 u86 86),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u36 (R u4 Z1837 4) 36),(R Z6565 u28 28),(R u36 (R u4 Z1837 4) 36),(R u36 (R u4 Z1837 4) 36)⟩,⟨Z2729,(R (R Z7743 u28 28) u98 98),Z2729,Z2729⟩,Z3780⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),(R (R Z4279 u90 90) u107 107),(R (R Z87 u68 68) u98 98),(R (R Z87 u68 68) u98 98)⟩,⟨Z1075,(R (R (R Z5405 u56 56) u90 90) u120 120),Z1075,Z1075⟩,⟨Z2149,Z7100,Z2149,Z2149⟩,(R u57 Z3030 57)⟩,⟨⟨(R u71 Z368 71),(R Z4930 u86 86),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u91 Z1376 91),(R (R Z5714 u56 56) u120 120),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2401,Z7385,Z2401,Z2401⟩,Z3322⟩,⟨⟨(R u109 Z641 109),(R Z5108 u84 84),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5844 u56 56) u120 120),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2607 u98 98),(R Z7592 u28 28),(R Z2607 u98 98),(R Z2607 u98 98)⟩,Z3594⟩,⟨⟨(R u76 Z797 76),(R Z5272 u86 86),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1924,Z6889,Z1924,Z1924⟩,⟨(R Z2770 u125 125),(R Z7762 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3840⟩⟩,⟨⟨⟨Z247,(R Z4519 u107 107),Z247,Z247⟩,⟨(R u7 Z1137 7),(R (R Z5539 u56 56) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2210,Z7163,Z2210,Z2210⟩,Z3120⟩,⟨⟨(R u65 Z431 65),Z5002,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u76 Z1439 76),Z5748,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2454,(R Z7449 u28 28),Z2454,Z2454⟩,Z3384⟩,⟨⟨Z684,(R Z5151 u84 84),Z684,Z684⟩,⟨(R u65 Z1698 65),(R (R Z5869 u56 56) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2646,(R Z7633 u28 28),Z2646,Z2646⟩,Z3647⟩,⟨⟨(R u65 Z849 65),(R Z5299 u86 86),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1973 u98 98),Z6911,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨Z2851,(R Z7812 u98 98),Z2851,Z2851⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4112 u56 56) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z940 u3 3),(R Z5363 u90 90),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u71 Z2018 71),Z6986,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z2944 57)⟩,⟨⟨(R u71 Z319 71),(R Z4619 u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1193,(R (R Z5578 u56 56) u120 120),Z1193,Z1193⟩,⟨(R u109 Z2328 109),(R Z7267 u98 98),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3211⟩,⟨⟨(R (R Z515 u3 3) u12 12),(R (R Z5044 u56 56) u120 120),(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,⟨(R u126 Z1542 126),(R (R Z5783 u56 56) u120 120),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2502,(R Z7502 u28 28),Z2502,Z2502⟩,Z3470⟩,⟨⟨(R u7 Z722 7),(R (R Z5197 u86 86) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1815 u100 100) u107 107),Z6395,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u36 Z2682 36),Z7714,(R u36 Z2682 36),(R u36 Z2682 36)⟩,Z3719⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4214 u86 86),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1025,(R (R Z5384 u90 90) u107 107),Z1025,Z1025⟩,⟨Z2083,Z7046,Z2083,Z2083⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u7 Z336 7),(R (R Z4904 u84 84) u86 86),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1279 121),Z5634,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u62 Z2367 62),Z7332,(R u62 Z2367 62),(R u62 Z2367 62)⟩,(R Z3261 u125 125)⟩,⟨⟨(R u76 (R Z594 u68 68) 76),(R (R Z5067 u84 84) u86 86),(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨(R u91 Z1590 91),(R (R (R Z5811 u56 56) u107 107) u120 120),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 Z2550 121),Z7548,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3534⟩,⟨⟨Z774,(R Z5243 u86 86),Z774,Z774⟩,⟨Z1894,Z6638,Z1894,Z1894⟩,⟨Z2743,(R (R Z7747 u28 28) u98 98),Z2743,Z2743⟩,Z3789⟩⟩,⟨⟨⟨(R u36 (R u4 Z157 4) 36),(R Z4311 u90 90),(R u36 (R u4 Z157 4) 36),(R u36 (R u4 Z157 4) 36)⟩,⟨Z1083,(R (R (R Z5412 u56 56) u90 90) u120 120),Z1083,Z1083⟩,⟨Z2160,(R (R Z7129 u28 28) u98 98),Z2160,Z2160⟩,(R u121 (R u91 Z3048 91) 121)⟩,⟨⟨Z387,(R Z4936 u86 86),Z387,Z387⟩,⟨(R u91 Z1384 91),(R Z5723 u107 107),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2411,Z7404,Z2411,Z2411⟩,Z3337⟩,⟨⟨Z653,(R Z5117 u84 84),Z653,Z653⟩,⟨Z1649,(R (R Z5851 u56 56) u120 120),Z1649,Z1649⟩,⟨(R Z2612 u98 98),(R Z7596 u28 28),(R Z2612 u98 98),(R Z2612 u98 98)⟩,Z3609⟩,⟨⟨(R u76 Z801 76),(R (R Z5278 u86 86) u107 107),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1937,(R Z6893 u98 98),Z1937,Z1937⟩,⟨(R u62 Z2780 62),(R Z7767 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3860⟩⟩,⟨⟨⟨Z270,(R (R Z4544 u56 56) u120 120),Z270,Z270⟩,⟨(R u7 Z1145 7),Z5545,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2242,(R Z7180 u98 98),Z2242,Z2242⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z450,(R (R Z5009 u56 56) u120 120),Z450,Z450⟩,⟨(R Z1470 u30 30),(R Z5754 u107 107),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2467,(R Z7463 u98 98),Z2467,Z2467⟩,Z3390⟩,⟨⟨Z692,(R (R Z5158 u84 84) u107 107),Z692,Z692⟩,⟨(R u65 Z1704 65),Z6029,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2656,(R Z7647 u28 28),Z2656,Z2656⟩,Z3663⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5304 u56 56) u86 86) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1977,Z6926,Z1977,Z1977⟩,⟨Z2865,Z7825,Z2865,Z2865⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4151 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z958 91),(R Z5369 u90 90),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u71 Z2023 71),(R Z6996 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u71 Z324 71),Z4666,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u120 120),(R (R Z5584 u56 56) u120 120),(R (R (R Z1230 u84 84) u86 86) u120 120),(R (R (R Z1230 u84 84) u86 86) u120 120)⟩,⟨(R u109 Z2336 109),Z7274,(R u109 Z2336 109),(R u109 Z2336 109)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u91 (R u76 Z525 76) 91),(R (R Z5051 u56 56) u120 120),(R u91 (R u76 Z525 76) 91),(R u91 (R u76 Z525 76) 91)⟩,⟨Z1562,(R (R Z5787 u56 56) u120 120),Z1562,Z1562⟩,⟨Z2506,Z7513,Z2506,Z2506⟩,Z3500⟩,⟨⟨(R u71 Z736 71),(R (R Z5204 u86 86) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u36 (R u4 Z1822 4) 36),Z6486,(R u36 (R u4 Z1822 4) 36),(R u36 (R u4 Z1822 4) 36)⟩,⟨(R (R Z2714 u84 84) u120 120),Z7727,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4231 u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1049,(R (R Z5388 u90 90) u107 107),Z1049,Z1049⟩,⟨(R u121 Z2117 121),Z7067,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R Z4914 u84 84),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨(R Z1312 u28 28),(R (R Z5644 u56 56) u120 120),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u126 (R u109 Z2382 109) 126),(R (R Z7354 u28 28) u98 98),(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,(R u126 Z3294 126)⟩,⟨⟨Z599,(R (R Z5075 u84 84) u90 90),Z599,Z599⟩,⟨Z1595,(R (R (R Z5815 u56 56) u107 107) u120 120),Z1595,Z1595⟩,⟨Z2579,(R Z7578 u28 28),Z2579,Z2579⟩,Z3564⟩,⟨⟨(R Z783 u12 12),(R Z5261 u86 86),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1900,Z6694,Z1900,Z1900⟩,⟨Z2755,(R Z7751 u28 28),Z2755,Z2755⟩,Z3806⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4387 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1095,(R (R (R Z5416 u56 56) u90 90) u120 120),Z1095,Z1095⟩,⟨(R Z2183 u98 98),(R Z7136 u28 28),(R Z2183 u98 98),(R Z2183 u98 98)⟩,Z3071⟩,⟨⟨(R u1 Z402 1),(R Z4946 u90 90),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u91 Z1389 91),Z5736,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u109 Z2429 109),(R Z7415 u98 98),(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3353⟩,⟨⟨Z670,(R Z5125 u84 84),Z670,Z670⟩,⟨Z1655,Z5858,Z1655,Z1655⟩,⟨Z2634,(R Z7609 u98 98),Z2634,Z2634⟩,Z3614⟩,⟨⟨Z808,(R (R Z5283 u86 86) u107 107),Z808,Z808⟩,⟨Z1952,Z6897,Z1952,Z1952⟩,⟨(R u62 Z2792 62),(R Z7773 u98 98),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3864⟩⟩,⟨⟨⟨(R Z294 u86 86),Z4567,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u71 Z1158 71),Z5549,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u36 Z2247 36),Z7204,(R u36 Z2247 36),(R u36 Z2247 36)⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,⟨⟨(R Z461 u12 12),(R (R Z5018 u56 56) u120 120),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1476,(R Z5759 u107 107),Z1476,Z1476⟩,⟨Z2482,Z7468,Z2482,Z2482⟩,Z3425⟩,⟨⟨Z700,(R Z5174 u84 84),Z700,Z700⟩,⟨(R u36 Z1723 36),Z6059,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2661,(R (R Z7689 u28 28) u98 98),Z2661,Z2661⟩,Z3670⟩,⟨⟨Z875,(R (R (R Z5310 u56 56) u86 86) u120 120),Z875,Z875⟩,⟨(R u7 Z1987 7),Z6940,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2872 u120 120),Z7832,(R Z2872 u120 120),(R Z2872 u120 120)⟩,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4083,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z5337 u56 56) u90 90) u120 120),(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨(R u7 Z1996 7),(R Z6972 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2877⟩,⟨⟨(R u7 Z305 7),(R Z4595 u107 107),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1169 71),Z5566,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u36 Z2256 36),(R Z7238 u28 28),(R u36 Z2256 36),(R u36 Z2256 36)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u76 Z477 76),(R (R (R Z5026 u56 56) u107 107) u120 120),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1495 u125 125),Z5774,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2490,Z7484,Z2490,Z2490⟩,Z3446⟩,⟨⟨Z705,(R Z5182 u84 84),Z705,Z705⟩,⟨Z1737,Z6142,Z1737,Z1737⟩,⟨(R u36 Z2669 36),(R Z7695 u28 28),(R u36 Z2669 36),(R u36 Z2669 36)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4179 u56 56) u84 84) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z976 4),(R Z5376 u90 90),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2058,Z7016,Z2058,Z2058⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z329 71),(R (R Z4710 u56 56) u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1235,Z5610,Z1235,Z1235⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z7297 u28 28),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3254⟩,⟨⟨(R u76 Z579 76),Z5056,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R Z1579 u27 27),(R Z5800 u107 107),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R u121 Z2535 121),(R (R Z7523 u28 28) u98 98),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3512⟩,⟨⟨(R u71 Z746 71),(R Z5231 u86 86),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u36 (R u4 Z1833 4) 36),Z6526,(R u36 (R u4 Z1833 4) 36),(R u36 (R u4 Z1833 4) 36)⟩,⟨Z2719,(R Z7737 u28 28),Z2719,Z2719⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4271 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1072 u86 86),(R Z5401 u90 90),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2140,Z7081,Z2140,Z2140⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z362 71),(R Z4926 u86 86),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u91 Z1372 91),Z5710,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u126 Z2391 126),Z7377,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3317⟩,⟨⟨Z631,(R (R Z5086 u84 84) u90 90),Z631,Z631⟩,⟨Z1614,Z5841,Z1614,Z1614⟩,⟨Z2586,(R (R Z7589 u28 28) u98 98),Z2586,Z2586⟩,Z3589⟩,⟨⟨(R u76 Z791 76),(R (R Z5268 u86 86) u107 107),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u109 Z1911 109),Z6886,(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨(R Z2766 u125 125),(R Z7759 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3830⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4459 u56 56) u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1102 u30 30),Z5519,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2196,Z7153,Z2196,Z2196⟩,Z3114⟩,⟨⟨(R u65 Z427 65),Z4975,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 (R u76 Z1426 76) 91),Z5742,(R u91 (R u76 Z1426 76) 91),(R u91 (R u76 Z1426 76) 91)⟩,⟨(R u109 Z2441 109),(R (R Z7445 u28 28) u98 98),(R u109 Z2441 109),(R u109 Z2441 109)⟩,Z3375⟩,⟨⟨Z680,(R Z5147 u84 84),Z680,Z680⟩,⟨(R u1 Z1663 1),(R (R Z5866 u56 56) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2643,Z7623,Z2643,Z2643⟩,Z3620⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5295 u56 56) u86 86) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1966,Z6905,Z1966,Z1966⟩,⟨Z2825,(R Z7800 u98 98),Z2825,Z2825⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4099,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R (R Z916 u84 84) u86 86) u90 90),(R Z5346 u90 90),(R (R (R Z916 u84 84) u86 86) u90 90),(R (R (R Z916 u84 84) u86 86) u90 90)⟩,⟨(R u71 Z2012 71),Z6983,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4611 u56 56) u107 107) u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1175 71),Z5571,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u76 Z2287 76),(R Z7252 u28 28),(R u76 Z2287 76),(R u76 Z2287 76)⟩,(R u126 Z3208 126)⟩,⟨⟨(R Z491 u90 90),(R (R Z5039 u56 56) u120 120),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1499 u125 125),Z5778,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2498,Z7494,Z2498,Z2498⟩,Z3456⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5190 u56 56) u84 84) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1791 u3 3),Z6359,(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R u36 Z2676 36),(R Z7708 u98 98),(R u36 Z2676 36),(R u36 Z2676 36)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4191 u86 86) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z989 4),(R Z5380 u90 90),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z2080 u120 120),Z7024,(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z333 71),(R (R Z4724 u56 56) u120 120),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5618 u107 107),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u62 Z2362 62),Z7320,(R u62 Z2362 62),(R u62 Z2362 62)⟩,(R Z3258 u125 125)⟩,⟨⟨(R u76 Z588 76),(R (R Z5062 u84 84) u86 86),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u91 Z1586 91),(R (R (R Z5808 u56 56) u107 107) u120 120),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u121 Z2544 121),(R Z7529 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3530⟩,⟨⟨Z758,(R Z5237 u86 86),Z758,Z758⟩,⟨(R u36 (R u4 Z1838 4) 36),Z6594,(R u36 (R u4 Z1838 4) 36),(R u36 (R u4 Z1838 4) 36)⟩,⟨Z2735,(R (R Z7744 u28 28) u98 98),Z2735,Z2735⟩,Z3782⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4280 u90 90) u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1077,(R Z5406 u90 90),Z1077,Z1077⟩,⟨Z2154,Z7107,Z2154,Z2154⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z369 71),(R Z4932 u86 86),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u91 Z1377 91),Z5715,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2406,Z7386,Z2406,Z2406⟩,Z3324⟩,⟨⟨(R u109 Z644 109),(R Z5111 u84 84),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1637,(R (R Z5847 u56 56) u120 120),Z1637,Z1637⟩,⟨Z2608,(R Z7593 u28 28),Z2608,Z2608⟩,Z3595⟩,⟨⟨Z798,(R Z5273 u86 86),Z798,Z798⟩,⟨Z1925,Z6890,Z1925,Z1925⟩,⟨(R Z2771 u125 125),(R Z7763 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3854⟩⟩,⟨⟨⟨Z267,(R Z4520 u107 107),Z267,Z267⟩,⟨(R u7 Z1139 7),Z5541,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2212,Z7168,Z2212,Z2212⟩,Z3121⟩,⟨⟨Z436,Z5005,Z436,Z436⟩,⟨Z1447,Z5749,Z1447,Z1447⟩,⟨Z2455,(R Z7451 u28 28),Z2455,Z2455⟩,Z3385⟩,⟨⟨Z686,(R Z5153 u84 84),Z686,Z686⟩,⟨(R u65 Z1700 65),(R (R Z5870 u56 56) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2649,Z7634,Z2649,Z2649⟩,Z3649⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5300 u56 56) u86 86) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1974,Z6920,Z1974,Z1974⟩,⟨Z2862,(R Z7813 u98 98),Z2862,Z2862⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4119,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z942 u3 3) u27 27),(R Z5366 u90 90),(R (R Z942 u3 3) u27 27),(R (R Z942 u3 3) u27 27)⟩,⟨(R u71 Z2019 71),(R (R Z6993 u28 28) u98 98),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z320 71),(R (R Z4662 u56 56) u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1203,(R (R Z5581 u56 56) u120 120),Z1203,Z1203⟩,⟨(R u109 Z2330 109),(R Z7268 u98 98),(R u109 Z2330 109),(R u109 Z2330 109)⟩,Z3231⟩,⟨⟨(R (R (R Z518 u3 3) u12 12) u27 27),Z5046,(R (R (R Z518 u3 3) u12 12) u27 27),(R (R (R Z518 u3 3) u12 12) u27 27)⟩,⟨(R (R Z1547 u86 86) u90 90),Z5784,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨Z2503,Z7503,Z2503,Z2503⟩,Z3471⟩,⟨⟨(R u7 Z723 7),(R (R Z5198 u86 86) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1816 u100 100) u107 107),Z6406,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u36 Z2686 36),Z7715,(R u36 Z2686 36),(R u36 Z2686 36)⟩,Z3722⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4215 u86 86),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1032,(R (R Z5385 u90 90) u107 107),Z1032,Z1032⟩,⟨(R u57 Z2086 57),Z7056,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u7 Z337 7),(R Z4907 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1280 121),(R (R Z5635 u56 56) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u62 Z2368 62),(R Z7333 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,(R Z3263 u125 125)⟩,⟨⟨(R u76 (R Z596 u68 68) 76),(R (R (R (R Z5070 u56 56) u84 84) u86 86) u120 120),(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨(R u91 Z1591 91),(R Z5812 u107 107),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u121 Z2551 121),Z7550,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3546⟩,⟨⟨Z778,(R (R (R Z5244 u56 56) u86 86) u120 120),Z778,Z778⟩,⟨(R Z1895 u45 45),Z6646,(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨Z2744,(R Z7748 u28 28),Z2744,Z2744⟩,Z3801⟩⟩,⟨⟨⟨(R u36 (R u4 Z160 4) 36),Z4380,(R u36 (R u4 Z160 4) 36),(R u36 (R u4 Z160 4) 36)⟩,⟨Z1088,(R Z5413 u90 90),Z1088,Z1088⟩,⟨Z2161,(R Z7130 u28 28),Z2161,Z2161⟩,(R u121 Z3055 121)⟩,⟨⟨(R u1 Z389 1),(R Z4941 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1385 91),Z5732,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2423 u45 45),Z7409,(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3341⟩,⟨⟨Z654,(R Z5121 u84 84),Z654,Z654⟩,⟨Z1650,Z5852,Z1650,Z1650⟩,⟨Z2613,(R Z7605 u98 98),Z2613,Z2613⟩,Z3610⟩,⟨⟨(R u76 Z802 76),(R (R Z5279 u86 86) u107 107),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1942,Z6894,Z1942,Z1942⟩,⟨(R u62 Z2781 62),(R Z7768 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3861⟩⟩,⟨⟨⟨Z286,(R Z4555 u107 107),Z286,Z286⟩,⟨(R u7 Z1146 7),Z5546,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2243,(R Z7194 u98 98),Z2243,Z2243⟩,(R u62 Z3181 62)⟩,⟨⟨Z457,Z5011,Z457,Z457⟩,⟨(R Z1471 u30 30),(R Z5755 u107 107),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2475 u64 64),(R Z7464 u98 98),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3413⟩,⟨⟨Z693,(R (R Z5161 u84 84) u107 107),Z693,Z693⟩,⟨(R Z1706 u98 98),Z6030,(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2657,(R Z7648 u28 28),Z2657,Z2657⟩,Z3665⟩,⟨⟨Z859,(R (R (R Z5307 u56 56) u86 86) u120 120),Z859,Z859⟩,⟨(R u7 Z1981 7),Z6934,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2866,Z7827,Z2866,Z2866⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4154 u84 84) u107 107),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u91 Z961 91),(R (R (R Z5370 u56 56) u90 90) u120 120),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z2030,(R Z6997 u28 28),Z2030,Z2030⟩,(R u121 Z2949 121)⟩,⟨⟨(R u71 Z325 71),Z4676,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R Z1231 u84 84) u86 86) u120 120),(R (R Z5585 u56 56) u120 120),(R (R (R Z1231 u84 84) u86 86) u120 120),(R (R (R Z1231 u84 84) u86 86) u120 120)⟩,⟨(R u109 Z2339 109),Z7275,(R u109 Z2339 109),(R u109 Z2339 109)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u76 Z573 76),Z5052,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1569,Z5788,Z1569,Z1569⟩,⟨Z2507,Z7515,Z2507,Z2507⟩,Z3501⟩,⟨⟨(R u71 Z739 71),(R (R (R (R Z5205 u56 56) u86 86) u90 90) u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u36 (R u4 Z1825 4) 36),(R Z6493 u28 28),(R u36 (R u4 Z1825 4) 36),(R u36 (R u4 Z1825 4) 36)⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),Z7728,(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4239 u86 86),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1060,(R (R Z5389 u90 90) u107 107),Z1060,Z1060⟩,⟨(R u121 Z2119 121),Z7070,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u7 (R u4 Z341 4) 7),(R Z4915 u84 84),(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5647 u56 56) u120 120),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u126 (R u109 Z2384 109) 126),(R Z7355 u28 28),(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,(R u126 Z3302 126)⟩,⟨⟨(R Z621 u45 45),(R (R Z5077 u84 84) u90 90),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u91 Z1597 91),(R Z5816 u107 107),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2581,Z7581,Z2581,Z2581⟩,Z3566⟩,⟨⟨(R u76 Z785 76),(R Z5262 u86 86),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u109 Z1902 109),Z6695,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨Z2757,(R Z7752 u28 28),Z2757,Z2757⟩,Z3809⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4388 u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1097 u30 30),(R Z5417 u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2185,Z7138,Z2185,Z2185⟩,(R Z3092 u64 64)⟩,⟨⟨(R u65 Z418 65),(R Z4947 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1390 91),Z5737,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u109 Z2430 109),Z7416,(R u109 Z2430 109),(R u109 Z2430 109)⟩,Z3355⟩,⟨⟨(R Z675 u30 30),(R Z5138 u84 84),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1656,Z5859,Z1656,Z1656⟩,⟨Z2635,Z7613,Z2635,Z2635⟩,Z3615⟩,⟨⟨(R u1 Z814 1),(R (R Z5284 u86 86) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1953,Z6898,Z1953,Z1953⟩,⟨(R u126 Z2803 126),Z7778,(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3866⟩⟩,⟨⟨⟨(R Z296 u86 86),(R (R Z4578 u56 56) u120 120),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u71 Z1161 71),Z5550,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2248,(R Z7217 u28 28),Z2248,Z2248⟩,(R u126 Z3200 126)⟩,⟨⟨(R Z462 u12 12),Z5020,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1484,Z5768,Z1484,Z1484⟩,⟨Z2485,Z7469,Z2485,Z2485⟩,Z3427⟩,⟨⟨Z701,(R (R (R Z5175 u56 56) u84 84) u120 120),Z701,Z701⟩,⟨(R u36 Z1724 36),Z6074,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2663,(R Z7690 u28 28),Z2663,Z2663⟩,Z3672⟩,⟨⟨Z877,(R (R (R Z5311 u56 56) u86 86) u120 120),Z877,Z877⟩,⟨(R u7 Z1990 7),(R Z6949 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2873 u120 120),Z7843,(R Z2873 u120 120),(R Z2873 u120 120)⟩,(R Z3903 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4084,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z913 u84 84) u86 86),(R Z5338 u90 90),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u7 Z1997 7),Z6973,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z2938 57)⟩,⟨⟨(R u7 Z306 7),(R Z4596 u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1171 71),Z5567,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u36 Z2259 36),(R Z7240 u98 98),(R u36 Z2259 36),(R u36 Z2259 36)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u76 Z479 76),(R Z5028 u107 107),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1496 u125 125),Z5775,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2491,Z7488,Z2491,Z2491⟩,Z3449⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5184 u56 56) u84 84) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1765,(R Z6202 u98 98),Z1765,Z1765⟩,⟨Z2670,(R Z7696 u28 28),Z2670,Z2670⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4180 u56 56) u84 84) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z980 4),(R Z5377 u90 90),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2071,Z7017,Z2071,Z2071⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z330 71),(R (R Z4711 u56 56) u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1242 57),Z5611,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R u109 Z2347 109) u125 125),Z7300,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3255⟩,⟨⟨(R u76 Z582 76),(R (R (R Z5057 u84 84) u86 86) u90 90),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u91 Z1580 91),(R Z5801 u107 107),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2538 121),(R Z7524 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3517⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5232 u56 56) u86 86) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u36 (R u4 Z1834 4) 36),(R Z6543 u28 28),(R u36 (R u4 Z1834 4) 36),(R u36 (R u4 Z1834 4) 36)⟩,⟨Z2720,(R (R Z7741 u28 28) u98 98),Z2720,Z2720⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4275 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1073 u86 86),(R Z5402 u90 90),(R Z1073 u86 86),(R Z1073 u86 86)⟩,⟨Z2145,Z7083,Z2145,Z2145⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z363 71),(R Z4927 u86 86),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u91 Z1373 91),Z5711,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u126 Z2393 126),Z7379,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3319⟩,⟨⟨(R u109 Z632 109),(R (R Z5087 u84 84) u90 90),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5842,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2590,(R Z7590 u28 28),Z2590,Z2590⟩,Z3591⟩,⟨⟨(R u76 Z795 76),(R Z5270 u86 86),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u109 Z1914 109),Z6887,(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨(R Z2767 u125 125),(R Z7760 u28 28),(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3833⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4460 u56 56) u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1129,Z5536,Z1129,Z1129⟩,⟨Z2198,Z7155,Z2198,Z2198⟩,Z3117⟩,⟨⟨(R u65 Z428 65),(R (R Z4976 u56 56) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1427 91),(R (R Z5744 u56 56) u120 120),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u109 Z2443 109),(R Z7446 u28 28),(R u109 Z2443 109),(R u109 Z2443 109)⟩,Z3380⟩,⟨⟨Z681,(R (R Z5148 u84 84) u107 107),Z681,Z681⟩,⟨(R u1 Z1666 1),(R (R Z5867 u56 56) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2644,Z7627,Z2644,Z2644⟩,Z3635⟩,⟨⟨(R u65 Z845 65),(R Z5297 u86 86),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1971 u98 98),Z6906,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨Z2836,(R Z7801 u98 98),Z2836,Z2836⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4107,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z917,(R (R (R Z5349 u56 56) u90 90) u120 120),Z917,Z917⟩,⟨(R u71 Z2013 71),(R Z6984 u98 98),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u57 Z2942 57)⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R (R (R Z4612 u56 56) u107 107) u120 120),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨Z1182,Z5573,Z1182,Z1182⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z7253 u28 28),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,(R u126 Z3209 126)⟩,⟨⟨Z493,Z5042,Z493,Z493⟩,⟨(R u126 Z1530 126),Z5779,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2500,Z7497,Z2500,Z2500⟩,Z3458⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5191 u56 56) u84 84) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1803,Z6387,Z1803,Z1803⟩,⟨(R u36 Z2680 36),(R Z7709 u98 98),(R u36 Z2680 36),(R u36 Z2680 36)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4199 u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z992 u28 28),(R Z5381 u90 90),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R (R Z2081 u100 100) u120 120),Z7032,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,(R u121 Z2963 121)⟩,⟨⟨Z334,(R (R Z4727 u56 56) u120 120),Z334,Z334⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R (R Z5622 u56 56) u107 107) u120 120),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u62 Z2364 62),(R Z7322 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,(R Z3259 u125 125)⟩,⟨⟨(R u76 Z591 76),(R (R Z5063 u84 84) u86 86),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1588,(R Z5809 u107 107),Z1588,Z1588⟩,⟨(R u121 Z2547 121),(R Z7530 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3531⟩,⟨⟨Z768,(R (R Z5238 u86 86) u107 107),Z768,Z768⟩,⟨Z1871,(R Z6602 u98 98),Z1871,Z1871⟩,⟨Z2740,(R (R Z7745 u28 28) u98 98),Z2740,Z2740⟩,Z3783⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4303 u56 56) u90 90) u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1079,(R Z5407 u90 90),Z1079,Z1079⟩,⟨Z2157,Z7121,Z2157,Z2157⟩,(R u121 Z3045 121)⟩,⟨⟨(R u71 Z370 71),(R Z4933 u86 86),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u91 Z1378 91),Z5716,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2407,Z7398,Z2407,Z2407⟩,Z3326⟩,⟨⟨Z646,(R (R (R Z5112 u56 56) u84 84) u120 120),Z646,Z646⟩,⟨Z1640,Z5849,Z1640,Z1640⟩,⟨(R Z2610 u98 98),(R Z7594 u28 28),(R Z2610 u98 98),(R Z2610 u98 98)⟩,Z3596⟩,⟨⟨Z799,(R (R (R Z5274 u56 56) u86 86) u120 120),Z799,Z799⟩,⟨Z1928,(R Z6891 u28 28),Z1928,Z1928⟩,⟨Z2772,(R Z7764 u28 28),Z2772,Z2772⟩,Z3858⟩⟩,⟨⟨⟨Z268,Z4527,Z268,Z268⟩,⟨(R u7 Z1141 7),(R Z5542 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2213,Z7172,Z2213,Z2213⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨Z440,Z5006,Z440,Z440⟩,⟨Z1461,(R (R Z5750 u56 56) u120 120),Z1461,Z1461⟩,⟨Z2461,Z7454,Z2461,Z2461⟩,Z3386⟩,⟨⟨Z687,(R (R (R Z5154 u56 56) u84 84) u120 120),Z687,Z687⟩,⟨(R u65 Z1701 65),Z5871,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2651,(R (R Z7644 u28 28) u98 98),Z2651,Z2651⟩,Z3651⟩,⟨⟨(R u65 Z853 65),(R Z5301 u86 86),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1975 u98 98),(R Z6922 u28 28),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2863,(R Z7814 u98 98),Z2863,Z2863⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4127 u84 84) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z943 u3 3) u27 27),(R Z5367 u90 90),(R (R Z943 u3 3) u27 27),(R (R Z943 u3 3) u27 27)⟩,⟨(R u71 Z2021 71),(R Z6994 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z321 71),(R (R Z4663 u56 56) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1205 u56 56),Z5582,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u109 Z2332 109),(R Z7269 u98 98),(R u109 Z2332 109),(R u109 Z2332 109)⟩,(R Z3232 u64 64)⟩,⟨⟨(R (R Z519 u3 3) u27 27),Z5047,(R (R Z519 u3 3) u27 27),(R (R Z519 u3 3) u27 27)⟩,⟨Z1553,Z5785,Z1553,Z1553⟩,⟨Z2504,Z7510,Z2504,Z2504⟩,Z3472⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5199 u86 86) u90 90) u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1817 u107 107),(R Z6410 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2694,Z7716,Z2694,Z2694⟩,Z3754⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4219 u86 86) u107 107),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1044,(R (R Z5386 u90 90) u107 107),Z1044,Z1044⟩,⟨(R u57 Z2099 57),(R Z7058 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u7 Z338 7),(R Z4910 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5637,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u126 (R u109 Z2377 109) 126),Z7337,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,(R u126 Z3291 126)⟩,⟨⟨(R u76 (R Z597 u68 68) 76),(R (R Z5071 u84 84) u86 86),(R u76 (R Z597 u68 68) 76),(R u76 (R Z597 u68 68) 76)⟩,⟨(R u91 Z1592 91),(R Z5813 u107 107),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2560,Z7562,Z2560,Z2560⟩,Z3550⟩,⟨⟨(R Z779 u12 12),(R Z5245 u86 86),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1897 u45 45),Z6666,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2748,(R Z7749 u28 28),Z2748,Z2748⟩,Z3803⟩⟩,⟨⟨⟨(R (R u4 (R Z162 u3 3) 4) u12 12),Z4383,(R (R u4 (R Z162 u3 3) 4) u12 12),(R (R u4 (R Z162 u3 3) 4) u12 12)⟩,⟨Z1089,(R Z5414 u90 90),Z1089,Z1089⟩,⟨Z2162,(R Z7132 u28 28),Z2162,Z2162⟩,(R u121 (R u91 Z3057 91) 121)⟩,⟨⟨(R u1 Z392 1),(R Z4942 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1386 91),Z5734,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R Z2425 u45 45),Z7412,(R Z2425 u45 45),(R Z2425 u45 45)⟩,Z3351⟩,⟨⟨Z657,(R Z5123 u84 84),Z657,Z657⟩,⟨Z1653,(R (R Z5854 u56 56) u120 120),Z1653,Z1653⟩,⟨Z2623,(R Z7607 u98 98),Z2623,Z2623⟩,Z3611⟩,⟨⟨(R u76 Z803 76),(R (R Z5281 u86 86) u107 107),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1945,Z6895,Z1945,Z1945⟩,⟨(R u62 Z2789 62),(R Z7769 u98 98),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3862⟩⟩,⟨⟨⟨Z288,(R Z4556 u107 107),Z288,Z288⟩,⟨(R u7 Z1148 7),Z5547,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u36 Z2244 36),Z7195,(R u36 Z2244 36),(R u36 Z2244 36)⟩,(R u62 Z3182 62)⟩,⟨⟨Z459,Z5014,Z459,Z459⟩,⟨(R Z1472 u30 30),(R Z5756 u107 107),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2477 u64 64),(R Z7465 u98 98),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3415⟩,⟨⟨Z695,(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),Z695,Z695⟩,⟨(R u36 Z1714 36),Z6031,(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨Z2658,(R Z7651 u28 28),Z2658,Z2658⟩,Z3666⟩,⟨⟨Z864,(R Z5308 u86 86),Z864,Z864⟩,⟨(R u7 Z1984 7),(R Z6936 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2868,Z7828,Z2868,Z2868⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4155 u84 84) u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z966 u84 84),(R Z5372 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u36 Z2035 36),(R Z7000 u28 28),(R u36 Z2035 36),(R u36 Z2035 36)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u71 Z326 71),(R (R Z4683 u56 56) u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1232 u86 86) u120 120),Z5586,(R (R Z1232 u86 86) u120 120),(R (R Z1232 u86 86) u120 120)⟩,⟨(R (R u109 Z2342 109) u125 125),Z7283,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,Z3243⟩,⟨⟨(R u76 Z575 76),Z5053,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1574 u27 27),(R Z5796 u107 107),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u57 Z2509 57),Z7518,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3503⟩,⟨⟨(R u71 Z740 71),(R (R Z5206 u86 86) u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u36 (R u4 Z1827 4) 36),(R Z6495 u28 28),(R u36 (R u4 Z1827 4) 36),(R u36 (R u4 Z1827 4) 36)⟩,⟨(R (R Z2716 u84 84) u100 100),Z7732,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4243 u56 56) u86 86) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1064,(R Z5397 u90 90),Z1064,Z1064⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z7072 u28 28),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u7 Z342 7),(R Z4917 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u91 Z1368 91),Z5648,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u126 Z2386 126),(R Z7356 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,(R u126 Z3303 126)⟩,⟨⟨(R Z625 u45 45),(R (R Z5078 u84 84) u90 90),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u91 Z1598 91),Z5838,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2582,Z7584,Z2582,Z2582⟩,Z3568⟩,⟨⟨Z787,(R Z5264 u86 86),Z787,Z787⟩,⟨Z1903,Z6710,Z1903,Z1903⟩,⟨Z2758,(R Z7753 u28 28),Z2758,Z2758⟩,Z3822⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4408,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1098 u30 30),Z5511,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2187 u98 98),(R Z7145 u98 98),(R Z2187 u98 98),(R Z2187 u98 98)⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4949 u56 56) u90 90) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1391 91),Z5738,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u109 Z2431 109),Z7427,(R u109 Z2431 109),(R u109 Z2431 109)⟩,Z3357⟩,⟨⟨(R Z676 u30 30),(R Z5141 u84 84),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1657,(R (R Z5860 u56 56) u120 120),Z1657,Z1657⟩,⟨Z2637,Z7614,Z2637,Z2637⟩,Z3616⟩,⟨⟨(R u1 Z819 1),(R Z5292 u86 86),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1954,Z6899,Z1954,Z1954⟩,⟨(R u126 Z2806 126),Z7792,(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z3868⟩⟩,⟨⟨⟨(R Z297 u86 86),(R (R Z4579 u56 56) u120 120),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u71 Z1163 71),(R Z5552 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u36 Z2250 36),(R Z7219 u98 98),(R u36 Z2250 36),(R u36 Z2250 36)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u76 Z467 76),(R Z5022 u107 107),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1485,(R (R Z5771 u56 56) u120 120),Z1485,Z1485⟩,⟨Z2487,Z7470,Z2487,Z2487⟩,Z3428⟩,⟨⟨Z702,(R Z5177 u84 84),Z702,Z702⟩,⟨(R u36 Z1726 36),Z6083,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2665,(R Z7692 u28 28),Z2665,Z2665⟩,Z3675⟩,⟨⟨Z879,(R Z5312 u86 86),Z879,Z879⟩,⟨(R u7 Z1992 7),Z6950,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2874 u120 120),Z7851,(R Z2874 u120 120),(R Z2874 u120 120)⟩,Z3931⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26092 ok26092)
