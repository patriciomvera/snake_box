import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s34363 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 94567328481320) (lf 90117) (lf 90117)) (node (lf 57727649128457) (lf 1026943867054456872) (lf 57727649128457) (lf 57727649128457)) (node (lf 13758980237) (lf 1103486371437723656) (lf 13758980237) (lf 13758980237)) (node (lf 16040911055) (lf 96762929217558) (lf 16040911055) (lf 16040911055))) (node (node (lf 106507) (lf 864793387331960843) (lf 106507) (lf 106507)) (node (lf 16040452263) (lf 954873077803057204) (lf 16040452263) (lf 16040452263)) (node (lf 12544308436063486623764) (lf 5682227753418909384712) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 69826438225983) (lf 909828290939273254) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14161240211) (lf 15436177510) (lf 14161240211) (lf 14161240211)) (node (lf 69823350956079) (lf 125356808634426) (lf 69823350956079) (lf 69823350956079)) (node (lf 69825498701915) (lf 792708307113869320) (lf 69825498701915) (lf 69825498701915)) (lf 3195179)) (node (node (lf 4228112411) (lf 9150539907251877609496) (lf 4228112411) (lf 4228112411)) (node (lf 954875284611940484) (lf 116561923440716) (lf 954875284611940484) (lf 954875284611940484)) (node (lf 61029808365607) (lf 855760900920426508) (lf 61029808365607) (lf 61029808365607)) (lf 3244383))) (node (node (node (lf 1204359) (lf 327687) (lf 1204359) (lf 1204359)) (node (lf 12550791339) (lf 7527109346167288709164) (lf 12550791339) (lf 12550791339)) (node (lf 7449731143) (lf 1103492969312894996) (lf 7449731143) (lf 7449731143)) (node (lf 679987) (lf 6493992588950267789338) (lf 679987) (lf 679987))) (node (node (lf 253969) (lf 954868679756480523) (lf 253969) (lf 253969)) (node (lf 3959857203) (lf 14227767348) (lf 3959857203) (lf 3959857203)) (node (lf 48933972287513) (lf 7010429355525432049672) (lf 48933972287513) (lf 48933972287513)) (node (lf 3162371) (lf 891813893100847152) (lf 3162371) (lf 3162371))) (node (node (lf 116558232961156) (lf 774702702281457688) (lf 116558232961156) (lf 116558232961156)) (node (lf 140200551866543) (lf 9150503900445091135552) (lf 140200551866543) (lf 140200551866543)) (node (lf 17114587355) (lf 999873890375893000) (lf 17114587355) (lf 17114587355)) (lf 3522869)) (node (node (lf 10625756967207314849808) (lf 139648178307096) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 15503843527) (lf 139651667968076) (lf 15503843527) (lf 15503843527)) (node (lf 1071983720075411622) (lf 6051225691885624573972) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3309935))) (node (node (node (lf 10000343173) (lf 1026915282369413164) (lf 10000343173) (lf 10000343173)) (node (lf 130304007577771) (lf 8412670155297269645356) (lf 130304007577771) (lf 130304007577771)) (node (lf 53331750363153) (lf 1103490771363348516) (lf 53331750363153) (lf 53331750363153)) (node (lf 8523817079) (lf 8560181047596826542106) (lf 8523817079) (lf 8523817079))) (node (node (lf 1302663) (lf 981896874993221643) (lf 1302663) (lf 1302663)) (node (lf 12819259559) (lf 16643981364) (lf 12819259559) (lf 12819259559)) (node (lf 122610379350171) (lf 1044909887320145928) (lf 122610379350171) (lf 122610379350171)) (node (lf 3195149) (lf 1044943977549987910) (lf 3195149) (lf 3195149))) (node (node (lf 48929945329673) (lf 1116976278525083672) (lf 48929945329673) (lf 48929945329673)) (node (lf 9445602264933595545776) (lf 125357211287616) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 140752589668560) (lf 8559955859918876213260) (lf 140752589668560) (lf 140752589668560)) (lf 3162439)) (node (node (lf 29140078370853) (lf 136347495333928) (lf 29140078370853) (lf 29140078370853)) (node (lf 128107132035271) (lf 136353669906516) (lf 128107132035271) (lf 128107132035271)) (node (lf 1117020816129425608) (lf 747678907909849108) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3391869))) (node (node (node (lf 1630343) (lf 119852807651339) (lf 1630343) (lf 1630343)) (node (lf 4228259887) (lf 139649520484396) (lf 4228259887) (lf 4228259887)) (node (lf 6107603027) (lf 1103492971191943216) (lf 6107603027) (lf 6107603027)) (node (lf 1007675) (lf 891813892295540772) (lf 1007675) (lf 1007675))) (node (node (lf 663569) (lf 1144034160575987723) (lf 663569) (lf 663569)) (node (lf 11585104749883086422042) (lf 8043699252721969889338) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6241869901) (lf 828753600028393480) (lf 6241869901) (lf 6241869901)) (node (lf 3391773) (lf 8560199086184591867974) (lf 3391773) (lf 3391773))) (node (node (lf 981886983952621706) (lf 9371810764144247308312) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 14295834819) (lf 119860189937736) (lf 14295834819) (lf 14295834819)) (node (lf 107598678076773038304280612) (lf 6493992581253686394892) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3293521)) (node (node (lf 88859811084653856798556166) (lf 1117002666804314152) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 120410282221763) (lf 9371981940512506298464) (lf 120410282221763) (lf 120410282221763)) (node (lf 7315693645) (lf 999880487445659668) (lf 7315693645) (lf 7315693645)) (lf 774702707851493400)))) (node (node (node (node (lf 155659) (lf 105562176487464) (lf 155659) (lf 155659)) (node (lf 10920940892388331913224) (lf 1117018059967332392) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 14832738445) (lf 1103509461182251016) (lf 14832738445) (lf 14832738445)) (node (lf 140203773452495) (lf 12348751894) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1155211) (lf 981886979388424203) (lf 1155211) (lf 1155211)) (node (lf 91880723694654925561987088) (lf 1144024264971190324) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14832803989) (lf 6493884492663606050824) (lf 14832803989) (lf 14832803989)) (node (lf 140203773386943) (lf 1044936279760633894) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 3556974613) (lf 16643981323) (lf 3556974613) (lf 3556974613)) (node (lf 11732696719620923834398) (lf 9372062984415078187066) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 12913153249393756454942) (lf 101164197281800) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3440941)) (node (node (lf 6375858207) (lf 9150566928849641881624) (lf 6375858207) (lf 6375858207)) (node (lf 1026937276964864132) (lf 8412697194487219961932) (lf 1026937276964864132) (lf 1026937276964864132)) (node (lf 128108608643271) (lf 8560181039900245147660) (lf 128108608643271) (lf 128108608643271)) (lf 3408225))) (node (node (node (lf 1335435) (lf 136348502523944) (lf 1335435) (lf 1335435)) (node (lf 26941055131685) (lf 7527136367765052981292) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966989007) (lf 1103509461987557396) (lf 14966989007) (lf 14966989007)) (node (lf 2007219) (lf 747682206444732442) (lf 2007219) (lf 2007219))) (node (node (lf 385055) (lf 1008911878976176192) (lf 385055) (lf 385055)) (node (lf 1532083) (lf 14630469684) (lf 1532083) (lf 1532083)) (node (lf 66526963769369) (lf 8191020976244990836744) (lf 66526963769369) (lf 66526963769369)) (node (lf 3318163) (lf 1071957878195994672) (lf 3318163) (lf 3318163))) (node (node (lf 1252013892092182534) (lf 7822194189957278826520) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 9371810785588751483038) (lf 9150539929242110165056) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 9371954918371161129118) (lf 5682263784414951669772) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3506491)) (node (node (lf 2886000675) (lf 954857684640038952) (lf 2886000675) (lf 2886000675)) (node (lf 57729796874311) (lf 9371927890719907987540) (lf 57729796874311) (lf 57729796874311)) (node (lf 66527500755017) (lf 7010456383720266088468) (lf 66527500755017) (lf 66527500755017)) (lf 3424627))) (node (node (node (lf 11074117765) (lf 11543085067) (lf 11074117765) (lf 11074117765)) (node (lf 103915728511141) (lf 8412697176895033917484) (lf 103915728511141) (lf 103915728511141)) (node (lf 123709085573325) (lf 1103509463061299236) (lf 123709085573325) (lf 123709085573325)) (node (lf 66528440295513) (lf 6494001601647080685604) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1695903) (lf 1026937269984591883) (lf 1695903) (lf 1695903)) (node (lf 12752191654) (lf 7527136375461634375738) (lf 12752191654) (lf 12752191654)) (node (lf 122610245066955) (lf 693629115311538184) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244303) (lf 1044949475108126800) (lf 3244303) (lf 3244303))) (node (node (lf 12349284500) (lf 7527109335172172431384) (lf 12349284500) (lf 12349284500)) (node (lf 1153027620096901296) (lf 139650862661696) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15504023779) (lf 792710503452557324) (lf 15504023779) (lf 15504023779)) (lf 3293511)) (node (node (lf 88255274378863047984037892) (lf 954865381221548072) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14027399305) (lf 8486511200076538052698) (lf 14027399305) (lf 14027399305)) (node (lf 15906660555) (lf 8560081965106489327636) (lf 15906660555) (lf 15906660555)) (lf 3506557))) (node (node (node (lf 79791760533807327459983364) (lf 123151745187851) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7449468971) (lf 1008908577555300404) (lf 7449468971) (lf 7449468971)) (node (lf 14698586323) (lf 1103512762401538096) (lf 14698586323) (lf 14698586323)) (node (lf 2105589) (lf 7674737337554715590692) (lf 2105589) (lf 2105589))) (node (node (lf 14026940557) (lf 15033171979) (lf 14026940557) (lf 14026940557)) (node (lf 102816351084699) (lf 8043735281518988918842) (lf 102816351084699) (lf 102816351084699)) (node (lf 794717) (lf 7674593206973476683784) (lf 794717) (lf 794717)) (node (lf 3244321) (lf 8781695123058330501190) (lf 3244321) (lf 3244321))) (node (node (lf 221197) (lf 109961363914776) (lf 221197) (lf 221197)) (node (lf 15369674947) (lf 9150593976835685220424) (lf 15369674947) (lf 15369674947)) (node (lf 15638241507) (lf 828753600296828940) (lf 15638241507) (lf 15638241507)) (lf 3424597)) (node (node (lf 15503515811) (lf 1026932871938015272) (lf 15503515811) (lf 15503515811)) (node (lf 14698504387) (lf 126459138850916) (lf 14698504387) (lf 14698504387)) (node (lf 1941709) (lf 891797393312530454) (lf 1941709) (lf 1941709)) (lf 837753102903230488)))) (node (node (node (node (lf 548883) (lf 112159246352424) (lf 548883) (lf 548883)) (node (lf 10994520702001000833034) (lf 17046683688) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 5436465227) (lf 1103490769752735756) (lf 5436465227) (lf 5436465227)) (node (lf 974947) (lf 1044939574134423574) (lf 974947) (lf 974947))) (node (node (lf 1155085) (lf 12482723851) (lf 1155085) (lf 1155085)) (node (lf 106114751783085) (lf 1026932871938015284) (lf 106114751783085) (lf 106114751783085)) (node (lf 1818834) (lf 630578720528236552) (lf 1818834) (lf 1818834)) (node (lf 140203706269886) (lf 8560181054193896308774) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 5704425477) (lf 774702701744554008) (lf 5704425477) (lf 5704425477)) (node (lf 12953575599) (lf 8412616123096857378880) (lf 12953575599) (lf 12953575599)) (node (lf 123710025195727) (lf 7674701293364533772296) (lf 123710025195727) (lf 123710025195727)) (lf 3211569)) (node (node (lf 122058542669978) (lf 9150593950447406153752) (lf 122058542669978) (lf 122058542669978)) (node (lf 12027736542807803314182) (lf 9150593979034708475980) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 128108608413863) (lf 1071933684510818316) (lf 128108608413863) (lf 128108608413863)) (lf 3391845))) (node (node (node (lf 1597603) (lf 94567060111404) (lf 1597603) (lf 1597603)) (node (lf 26941055082509) (lf 7822320301741961707564) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714443) (lf 134701985955862) (lf 16040714443) (lf 16040714443)) (node (lf 134155586912434) (lf 792718202718519322) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 1187979) (lf 1116998269764829248) (lf 1187979) (lf 1187979)) (node (lf 12550824083) (lf 15033172020) (lf 12550824083) (lf 12550824083)) (node (lf 1794139) (lf 747672307484508168) (lf 1794139) (lf 1794139)) (node (lf 3383707) (lf 8560181059691454447664) (lf 3383707) (lf 3383707))) (node (node (lf 1677910037) (lf 837753097467363352) (lf 1677910037) (lf 1677910037)) (node (lf 106115691421881) (lf 119859653066816) (lf 106115691421881) (lf 106115691421881)) (node (lf 6510338129) (lf 6493920523659648335884) (lf 6510338129) (lf 6510338129)) (lf 3244351)) (node (node (lf 15235063971) (lf 11543085096) (lf 15235063971) (lf 15235063971)) (node (lf 57729259986953) (lf 9371954912317672259668) (lf 57729259986953) (lf 57729259986953)) (node (lf 57731139051561) (lf 6125057704176870785044) (lf 57731139051561) (lf 57731139051561)) (lf 3424633))) (node (node (node (lf 1351813) (lf 1144008871808172043) (lf 1351813) (lf 1351813)) (node (lf 8707709976289488486564) (lf 123156845821996) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 123709085524113) (lf 1103492970520854566) (lf 123709085524113) (lf 123709085524113)) (node (lf 1693419988130267224) (lf 8560036937906308562980) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1140957193) (lf 1144030862041055243) (lf 1140957193) (lf 1140957193)) (node (lf 16711622809) (lf 8412580091001303466042) (lf 16711622809) (lf 16711622809)) (node (lf 999920078253867210) (lf 828752500516749320) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3162391) (lf 7674737351848366751806) (lf 3162391) (lf 3162391))) (node (node (lf 1269787) (lf 102264782405656) (lf 1269787) (lf 1269787)) (node (lf 1663171) (lf 8412634141893413404744) (lf 1663171) (lf 1663171)) (node (lf 1892579) (lf 6125012663782550487052) (lf 1892579) (lf 1892579)) (lf 3244363)) (node (node (lf 125355869642914) (lf 1116994970222805032) (lf 125355869642914) (lf 125355869642914)) (node (lf 1663051) (lf 126458467762266) (lf 1663051) (lf 1663051)) (node (lf 16040681643) (lf 8560145015501272629268) (lf 16040681643) (lf 16040681643)) (lf 3408255))) (node (node (node (lf 110511187370117) (lf 126453166161972) (lf 110511187370117) (lf 110511187370117)) (node (lf 11879702699) (lf 918839882200645684) (lf 11879702699) (lf 11879702699)) (node (lf 1728707) (lf 1103509465343000646) (lf 1728707) (lf 1728707)) (node (lf 2007277) (lf 1044925280483475492) (lf 2007277) (lf 2007277))) (node (node (lf 936845489248239752) (lf 15301927012) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 846779546229620890) (lf 9371900854828492554298) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15101305051) (lf 8781397851398063046664) (lf 15101305051) (lf 15101305051)) (node (lf 3211559) (lf 999913472794493008) (lf 3211559) (lf 3211559))) (node (node (lf 761869) (lf 8412634115505134338072) (lf 761869) (lf 761869)) (node (lf 15369674953) (lf 126457259802696) (lf 15369674953) (lf 15369674953)) (node (lf 130307766132901) (lf 8560036924712169029644) (lf 130307766132901) (lf 130307766132901)) (lf 3277145)) (node (node (lf 22542605918217) (lf 981901273039798312) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928551710733) (lf 136354877866086) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906480301) (lf 792723697592205334) (lf 15906480301) (lf 15906480301)) (lf 954846693215076376)))) (node (node (node (node (lf 1138821) (lf 123154362794024) (lf 1138821) (lf 1138821)) (node (lf 102815948431523) (lf 1008900880973856812) (lf 102815948431523) (lf 102815948431523)) (node (lf 5302214727) (lf 1103473178103300116) (lf 5302214727) (lf 5302214727)) (node (lf 1007699) (lf 1044943972181000214) (lf 1007699) (lf 1007699))) (node (node (lf 112711552835717) (lf 1144016569262653498) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318457409680) (lf 1144026463994478644) (lf 97318457409680) (lf 97318457409680)) (node (lf 53332287332425) (lf 6051198663690790535176) (lf 53332287332425) (lf 53332287332425)) (node (lf 17249018081) (lf 7305703380186586021930) (lf 17249018081) (lf 17249018081))) (node (node (lf 83572884127876) (lf 918817891967893528) (lf 83572884127876) (lf 83572884127876)) (node (lf 140200686117023) (lf 8043699256020504772672) (lf 140200686117023) (lf 140200686117023)) (node (lf 15101321375) (lf 8560181037701221892104) (lf 15101321375) (lf 15101321375)) (lf 3391797)) (node (node (lf 532497) (lf 9371972893730832941080) (lf 532497) (lf 532497)) (node (lf 13893181639) (lf 9371972922318135263308) (lf 13893181639) (lf 13893181639)) (node (lf 131407143297191) (lf 101165002047508) (lf 131407143297191) (lf 131407143297191)) (lf 3539301))) (node (node (node (lf 1409359877) (lf 900814492802809900) (lf 1409359877) (lf 1409359877)) (node (lf 11068532859376786243596) (lf 112161729380396) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 8781650092566125297862) (lf 1103509462390210586) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 958517) (lf 855768597501820954) (lf 958517) (lf 958517))) (node (node (lf 1695889) (lf 1008916276754251848) (lf 1695889) (lf 1695889)) (node (lf 1387172460461588500) (lf 1117018059967332404) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 104576584825608357357895706) (lf 891787497707847688) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3260681) (lf 1044931877553242160) (lf 3260681) (lf 3260681))) (node (node (lf 5972893719) (lf 981868287690702872) (lf 5972893719) (lf 5972893719)) (node (lf 141300197744817) (lf 8486511185782886891584) (lf 141300197744817) (lf 141300197744817)) (node (lf 141302345490641) (lf 7453151215494289850380) (lf 141302345490641) (lf 141302345490641)) (lf 3408193)) (node (node (lf 12013887651) (lf 112155286732840) (lf 12013887651) (lf 12013887651)) (node (lf 57730333745161) (lf 9371972926716181774420) (lf 57730333745161) (lf 57730333745161)) (node (lf 136904835915977) (lf 8560027921910960783380) (lf 136904835915977) (lf 136904835915977)) (lf 3539321))) (node (node (node (lf 319495) (lf 112155286732811) (lf 319495) (lf 319495)) (node (lf 8707709976289488437388) (lf 9371972904725949218860) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1008921229322190992) (lf 1103509463463952426) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 136905574121656) (lf 7305703376888051138596) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 139273) (lf 14630838362) (lf 139273) (lf 139273)) (node (lf 34638576050203) (lf 7822320309438543102010) (lf 34638576050203) (lf 34638576050203)) (node (lf 999919527894007962) (lf 738665111585325064) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3293463) (lf 8191291221909447508030) (lf 3293463) (lf 3293463))) (node (node (lf 120409073901723) (lf 8265006119719660945432) (lf 120409073901723) (lf 120409073901723)) (node (lf 14161600707) (lf 116561655005256) (lf 14161600707) (lf 14161600707)) (node (lf 1859747) (lf 7305604284502109274124) (lf 1859747) (lf 1859747)) (lf 3178833)) (node (node (lf 125355869642884) (lf 1008911876090232872) (lf 125355869642884) (lf 125355869642884)) (node (lf 12175256455500821782538) (lf 125359358771296) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 130857723052202) (lf 8560181044298291658772) (lf 130857723052202) (lf 130857723052202)) (lf 83571943604235))) (node (node (node (lf 900799099506311300) (lf 136348502523956) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11745452199) (lf 1026926274868150324) (lf 11745452199) (lf 11745452199)) (node (lf 1744981) (lf 1103509466953613406) (lf 1744981) (lf 1744981)) (node (lf 1941693) (lf 792724799788285990) (lf 1941693) (lf 1941693))) (node (node (lf 10403094675) (lf 1144039658134208523) (lf 10403094675) (lf 10403094675)) (node (lf 12953559213) (lf 9371927876426256826426) (lf 12953559213) (lf 12953559213)) (node (lf 15101305037) (lf 828759097586614280) (lf 15101305037) (lf 15101305037)) (lf 3326247)) (node (node (lf 253975) (lf 8043735262827291246616) (lf 253975) (lf 253975)) (node (lf 14295867525) (lf 9372062992111659581512) (lf 14295867525) (lf 14295867525)) (node (lf 1892455) (lf 936849886958714892) (lf 1892455) (lf 1892455)) (lf 3440987)) (node (node (lf 57727112241161) (lf 1144030862041055272) (lf 57727112241161) (lf 57727112241161)) (node (lf 14027432139) (lf 1103463281693196296) (lf 14027432139) (lf 14027432139)) (node (lf 1648378493358686254) (lf 101166210138134) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 10201653272))))) (node (node (node (node (node (lf 155653) (lf 3489988619) (lf 155653) (lf 155653)) (node (lf 10920940892388331929636) (lf 1035951066443415592) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 14832771277) (lf 1103490769484300296) (lf 14832771277) (lf 14832771277)) (node (lf 16040911023) (lf 1044931877552914454) (lf 16040911023) (lf 16040911023))) (node (node (lf 221195) (lf 864793392365174842) (lf 221195) (lf 221195)) (node (lf 16040583343) (lf 1008916274136809524) (lf 16040583343) (lf 16040583343)) (node (lf 12544308438262509879316) (lf 6051162634893771505672) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 14093884496544902529118) (lf 936849888703545382) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 945853788618653843) (lf 1117019160754192486) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 69823350956063) (lf 126456320278586) (lf 69823350956063) (lf 69823350956063)) (node (lf 69825498701855) (lf 8560081958509419560968) (lf 69825498701855) (lf 69825498701855)) (lf 3244331)) (node (node (lf 6375596059) (lf 9371900836136794882072) (lf 6375596059) (lf 6375596059)) (node (lf 1026932878649868420) (lf 9150539935839179931724) (lf 1026932878649868420) (lf 1026932878649868420)) (node (lf 61029808136231) (lf 8560145011103226118156) (lf 61029808136231) (lf 61029808136231)) (lf 3277151))) (node (node (node (lf 1335431) (lf 1105960) (lf 1335431) (lf 1335431)) (node (lf 12550758563) (lf 8043618180232095678508) (lf 12550758563) (lf 12550758563)) (node (lf 7449862223) (lf 1103496267847827476) (lf 7449862223) (lf 7449862223)) (node (lf 111830139851395718072385586) (lf 738675007189975066) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 385041) (lf 954868683447631936) (lf 385041) (lf 385041)) (node (lf 3557187619) (lf 1117009263874179124) (lf 3557187619) (lf 3557187619)) (node (lf 66526426865689) (lf 7305577260705321746440) (lf 66526426865689) (lf 66526426865689)) (node (lf 3187075) (lf 936849889374634032) (lf 3187075) (lf 3187075))) (node (node (lf 116558434312324) (lf 7084324427007554584600) (lf 116558434312324) (lf 116558434312324)) (node (lf 140200551866527) (lf 8043735284817523802176) (lf 140200551866527) (lf 140200551866527)) (node (lf 14967070879) (lf 1044909887320686600) (lf 14967070879) (lf 14967070879)) (lf 3359035)) (node (node (lf 1335331) (lf 94561490010152) (lf 1335331) (lf 1335331)) (node (lf 8486430125394151096454) (lf 8265123246295321624660) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1908841) (lf 6125012668180596998164) (lf 1908841) (lf 1908841)) (lf 3342703))) (node (node (node (lf 11074084997) (lf 1035922481355735084) (lf 11074084997) (lf 11074084997)) (node (lf 103915460059301) (lf 116559775957036) (lf 103915460059301) (lf 103915460059301)) (node (lf 101553310987325458780586000) (lf 1103492970386636836) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8121147495) (lf 909811793030365210) (lf 8121147495) (lf 8121147495))) (node (node (lf 1433735) (lf 13691314252) (lf 1433735) (lf 1433735)) (node (lf 104465954128038) (lf 17046683700) (lf 104465954128038) (lf 104465954128038)) (node (lf 121510733439179) (lf 6051225685288554807304) (lf 121510733439179) (lf 121510733439179)) (node (lf 3244301) (lf 936859785516154954) (lf 3244301) (lf 3244301))) (node (node (lf 5972893705) (lf 1143997876691959832) (lf 5972893705) (lf 5972893705)) (node (lf 1153027620231151800) (lf 126456722931776) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 140752589652176) (lf 8781316788803793485836) (lf 140752589652176) (lf 140752589652176)) (lf 3211591)) (node (node (lf 55528357437477) (lf 139646432870440) (lf 55528357437477) (lf 55528357437477)) (node (lf 114912455614601) (lf 139652204838996) (lf 114912455614601) (lf 114912455614601)) (node (lf 136355080093896) (lf 8560036929110215540756) (lf 136355080093896) (lf 136355080093896)) (lf 3416479))) (node (node (node (lf 1122313) (lf 119856096297012) (lf 1122313) (lf 1122313)) (node (lf 7449485359) (lf 9372062976718496792620) (lf 7449485359) (lf 7449485359)) (node (lf 5704933443) (lf 1103496269726875696) (lf 5704933443) (lf 5704933443)) (node (lf 1007725) (lf 936849888569327652) (lf 1007725) (lf 1007725))) (node (node (lf 5436219409) (lf 1026943867054456843) (lf 5436219409) (lf 5436219409)) (node (lf 105016045559963) (lf 8265060181606887161914) (lf 105016045559963) (lf 105016045559963)) (node (lf 761947) (lf 7010510420318724866056) (lf 761947) (lf 761947)) (node (lf 3490077) (lf 936857580050448454) (lf 3490077) (lf 3490077))) (node (node (lf 981886983751221386) (lf 7527172385566955733016) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 15369576643) (lf 8412724213885960978504) (lf 15369576643) (lf 15369576643)) (node (lf 13134604255219359170596) (lf 828752500785184780) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3342673)) (node (node (lf 10847144907794660253702) (lf 954875276826345512) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 13758980291) (lf 136354475212896) (lf 13758980291) (lf 13758980291)) (node (lf 7315693613) (lf 1044916484390453268) (lf 7315693613) (lf 7315693613)) (lf 774702708119928856)))) (node (node (node (node (lf 286731) (lf 105562444922920) (lf 286731) (lf 286731)) (node (lf 1400875) (lf 1144039658134208552) (lf 1400875) (lf 1400875)) (node (lf 15906480269) (lf 1103463281961631756) (lf 15906480269) (lf 15906480269)) (node (lf 140203773452463) (lf 127555697704982) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1269899) (lf 1008908580441292858) (lf 1269899) (lf 1269899)) (node (lf 11215841098488869093392) (lf 954875276826345524) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1098999269653364884) (lf 828739306377019400) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140754603065566) (lf 1071957877524906022) (lf 140754603065566) (lf 140754603065566))) (node (node (lf 5704458261) (lf 16644137080) (lf 5704458261) (lf 5704458261)) (node (lf 11732696719070832476190) (lf 7822320312737077985344) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 12913288357932668928030) (lf 1044936277747367944) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3457325)) (node (node (lf 12819095707) (lf 9371927857734559154200) (lf 12819095707) (lf 12819095707)) (node (lf 1630279) (lf 119860458373196) (lf 1630279) (lf 1630279)) (node (lf 128108608643239) (lf 909804096448970764) (lf 128108608643239) (lf 128108608643239)) (lf 3440993))) (node (node (node (lf 1597579) (lf 136348770959400) (lf 1597579) (lf 1597579)) (node (lf 26941055131661) (lf 8412580083304722071596) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040730831) (lf 1044916485665652756) (lf 16040730831) (lf 16040730831)) (node (lf 1859795) (lf 765696604954247194) (lf 1859795) (lf 1859795))) (node (node (lf 647199) (lf 1026926277485690944) (lf 647199) (lf 647199)) (node (lf 1466531) (lf 1117012562409111604) (lf 1466531) (lf 1466531)) (node (lf 66526426767385) (lf 8559955857719852957704) (lf 66526426767385) (lf 66526426767385)) (node (lf 3350935) (lf 7305766433879904206896) (lf 3350935) (lf 3350935))) (node (node (lf 1252017190694215686) (lf 8412490000317058220056) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 1581121) (lf 9371900858127027437632) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 6051198665889813790732) (lf 1843297) (lf 1843297)) (lf 3522875)) (node (node (lf 11208532131) (lf 981879282806915112) (lf 11208532131) (lf 11208532131)) (node (lf 44535120453641) (lf 8412724220483030745172) (lf 44535120453641) (lf 44535120453641)) (node (lf 66527500754985) (lf 7305604288900155785236) (lf 66527500754985) (lf 66527500754985)) (lf 3252619))) (node (node (node (lf 1155205) (lf 11543863340) (lf 1155205) (lf 1155205)) (node (lf 97318390243469) (lf 119858310889516) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709085573321) (lf 1103478676869480486) (lf 123709085573321) (lf 123709085573321)) (node (lf 13872496543863466164312) (lf 828753601907441700) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1695919) (lf 14228185172) (lf 1695919) (lf 1695919)) (node (lf 12752142502) (lf 7822284280641524072506) (lf 12752142502) (lf 12752142502)) (node (lf 122610245066907) (lf 6125057697579801018376) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260687) (lf 1071971072872398928) (lf 3260687) (lf 3260687))) (node (node (lf 101165338624136) (lf 7822257240352062128152) (lf 101165338624136) (lf 101165338624136)) (node (lf 1597507) (lf 9372062987713613070400) (lf 1597507) (lf 1597507)) (node (lf 1876195) (lf 76971719704588) (lf 1876195) (lf 1876195)) (lf 3342663)) (node (node (lf 125905692565667) (lf 981886979388424232) (lf 125905692565667) (lf 125905692565667)) (node (lf 15638012041) (lf 123159932829786) (lf 15638012041) (lf 15638012041)) (node (lf 15906463915) (lf 101165002588180) (lf 15906463915) (lf 15906463915)) (lf 3539325))) (node (node (node (lf 79791760605864921497911300) (lf 123154631229492) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 4228243495) (lf 1026922976333217844) (lf 4228243495) (lf 4228243495)) (node (lf 14295916739) (lf 134705745166440) (lf 14295916739) (lf 14295916739)) (node (lf 2105581) (lf 891802892078989348) (lf 2105581) (lf 2105581))) (node (node (lf 11879456905) (lf 1117015861950873696) (lf 11879456905) (lf 11879456905)) (node (lf 855787295844221098) (lf 8265096210403906191418) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 6241820749) (lf 747672310840082440) (lf 6241820749) (lf 6241820749)) (node (lf 3277089) (lf 8560226109981379395658) (lf 3277089) (lf 3277089))) (node (node (lf 1812111373) (lf 9150485864056349065240) (lf 1812111373) (lf 1812111373)) (node (lf 14295867593) (lf 9371954905720602493000) (lf 14295867593) (lf 14295867593)) (node (lf 128108474425509) (lf 7305658327697637818380) (lf 128108474425509) (lf 128108474425509)) (lf 3490133)) (node (node (lf 15503581351) (lf 13690830888) (lf 15503581351) (lf 15503581351)) (node (lf 8043708269824413548682) (lf 9371981942711529554020) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1941677) (lf 84668301131798) (lf 1941677) (lf 1941677)) (lf 864774700667502616)))) (node (node (node (node (lf 548899) (lf 116557292929064) (lf 548899) (lf 548899)) (node (lf 10994520702000933650442) (lf 864785690750517292) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 5436465223) (lf 1103492968776024076) (lf 5436465223) (lf 5436465223)) (node (lf 974931) (lf 936857579513495574) (lf 974931) (lf 974931))) (node (node (lf 5167751181) (lf 12483387450) (lf 5167751181) (lf 5167751181)) (node (lf 106114751766673) (lf 1035940071326974004) (lf 106114751766673) (lf 106114751766673)) (node (lf 1720518) (lf 8559919828922833928200) (lf 1720518) (lf 1720518)) (node (lf 17249067257) (lf 936839987864404006) (lf 17249067257) (lf 17249067257))) (node (node (lf 5704687637) (lf 83566373699608) (lf 5704687637) (lf 5704687637)) (node (lf 12953575583) (lf 109964048269376) (lf 12953575583) (lf 12953575583)) (node (lf 140202833862875) (lf 855758701897170952) (lf 140202833862875) (lf 140202833862875)) (lf 3244337)) (node (node (lf 794655) (lf 9371954879332323426328) (lf 794655) (lf 794655)) (node (lf 12027736546106405347334) (lf 9371954907919625748556) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 131407143526599) (lf 693635708220522516) (lf 131407143526599) (lf 131407143526599)) (lf 3424613))) (node (node (node (lf 7158066364012550996100) (lf 94561490010123) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926403915789) (lf 109962706092076) (lf 59926403915789) (lf 59926403915789)) (node (lf 14966972615) (lf 134705744510998) (lf 14966972615) (lf 14966972615)) (node (lf 991349) (lf 891813891624452122) (lf 991349) (lf 991349))) (node (node (lf 1187975) (lf 1116998270033264704) (lf 1187975) (lf 1187975)) (node (lf 1387172460461703204) (lf 1117015860944044084) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 52232909840411) (lf 792708304429301768) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178761) (lf 936845485422542896) (lf 3178761) (lf 3178761))) (node (node (lf 13745439023113) (lf 864774695634239512) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115691421873) (lf 9150566950839874437184) (lf 106115691421873) (lf 106115691421873)) (node (lf 6510288977) (lf 828743704692031500) (lf 6510288977) (lf 6510288977)) (lf 3277119)) (node (node (lf 11476983971) (lf 1116987273641295912) (lf 11476983971) (lf 11476983971)) (node (lf 57730333810761) (lf 8486529211176512684116) (lf 57730333810761) (lf 57730333810761)) (node (lf 66527500509225) (lf 6493992585651732906004) (lf 66527500509225) (lf 66527500509225)) (lf 3449251))) (node (node (node (lf 1105927) (lf 102258474123275) (lf 1105927) (lf 1105927)) (node (lf 8707655931444491223180) (lf 9371954890327439704108) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1008921229322191048) (lf 1103496269055787046) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 141303956185273) (lf 6494019616045590200356) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 139277) (lf 1008926169741606923) (lf 139277) (lf 139277)) (node (lf 136902151184537) (lf 105565599039546) (lf 136902151184537) (lf 136902151184537)) (node (lf 999920078253867162) (lf 7010501413119470108680) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3211543) (lf 891817185730150462) (lf 3211543) (lf 3211543))) (node (node (lf 6107389979) (lf 9371783742546483036184) (lf 6107389979) (lf 6107389979)) (node (lf 1728707) (lf 112163608428616) (lf 1728707) (lf 1728707)) (node (lf 15504007363) (lf 6272586616372495335436) (lf 15504007363) (lf 15504007363)) (lf 3391821)) (node (node (lf 1026915284114751620) (lf 1144016568389681192) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 50032947060803) (lf 136354072559706) (lf 50032947060803) (lf 50032947060803)) (node (lf 15235375275) (lf 7674737328758622568468) (lf 15235375275) (lf 15235375275)) (lf 3441023))) (node (node (node (lf 110511187435657) (lf 1105972) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879702695) (lf 954868679756480564) (lf 11879702695) (lf 11879702695)) (node (lf 1728659) (lf 1103509465611436106) (lf 1728659) (lf 1728659)) (node (lf 2007261) (lf 828755801064947750) (lf 2007261) (lf 2007261))) (node (node (lf 1204243) (lf 15301640203) (lf 1204243) (lf 1204243)) (node (lf 855786745484361882) (lf 8412697184591615311930) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14832853205) (lf 6494019600652427411464) (lf 14832853205) (lf 14832853205)) (node (lf 3227943) (lf 1044949469739286608) (lf 3227943) (lf 3227943))) (node (node (lf 1279072873453092876) (lf 112160387203096) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 14295834757) (lf 9371981927318366765128) (lf 14295834757) (lf 14295834757)) (node (lf 15638241445) (lf 765688908372852748) (lf 15638241445) (lf 15638241445)) (lf 3342681)) (node (node (lf 57727112241189) (lf 1008922871206674472) (lf 57727112241189) (lf 57727112241189)) (node (lf 100344827939109294114947084) (lf 139653412798566) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1957999) (lf 90165859352598) (lf 1957999) (lf 1957999)) (lf 981868290710913048)))) (node (node (node (node (lf 1204357) (lf 123151745089547) (lf 1204357) (lf 1204357)) (node (lf 11611234467) (lf 11543150636) (lf 11611234467) (lf 11611234467)) (node (lf 6375989323) (lf 1103478675661520916) (lf 6375989323) (lf 6375989323)) (node (lf 1007667) (lf 114355115524118) (lf 1007667) (lf 1007667))) (node (node (lf 774698310208405636) (lf 900825487650652224) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 105564995960976) (lf 981901273039798324) (lf 105564995960976) (lf 105564995960976)) (node (lf 66526963769429) (lf 6124985639985762959368) (lf 66526963769429) (lf 66526963769429)) (node (lf 17249018049) (lf 7674737340853250474026) (lf 17249018049) (lf 17249018049))) (node (node (lf 954846693886673028) (lf 1008889885857480728) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12819325103) (lf 8265060184905422045248) (lf 12819325103) (lf 12819325103)) (node (lf 140202833862863) (lf 909801897425715208) (lf 140202833862863) (lf 140202833862863)) (lf 3424565)) (node (node (lf 794641) (lf 126454038577176) (lf 794641) (lf 794641)) (node (lf 127007486189767) (lf 126457528238156) (lf 127007486189767) (lf 127007486189767)) (node (lf 1071984270166999238) (lf 855765297221779476) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3457383))) (node (node (node (lf 2483101701) (lf 954857684640038923) (lf 2483101701) (lf 2483101701)) (node (lf 97318390292645) (lf 9150503889449974857772) (lf 97318390292645) (lf 97318390292645)) (node (lf 1712209) (lf 1103473179177041956) (lf 1712209) (lf 1712209)) (node (lf 2040053) (lf 8560145018799807512602) (lf 2040053) (lf 2040053))) (node (node (lf 1302667) (lf 13422878792) (lf 1302667) (lf 1302667)) (node (lf 12819308723) (lf 1144039658134208564) (lf 12819308723) (lf 12819308723)) (node (lf 104576584816600607743361050) (lf 936823494652641288) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3293449) (lf 1071953475720118320) (lf 3293449) (lf 3293449))) (node (node (lf 48929945346057) (lf 1008889885857579032) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115557171377) (lf 123158187999296) (lf 106115557171377) (lf 106115557171377)) (node (lf 123709958095056) (lf 7674512144379207122956) (lf 123709958095056) (lf 123709958095056)) (lf 3440961)) (node (node (lf 15235113123) (lf 119852807651368) (lf 15235113123) (lf 15235113123)) (node (lf 14027399367) (lf 126458065109076) (lf 14027399367) (lf 14027399367)) (node (lf 136904835899593) (lf 6494001592850987663380) (lf 136904835899593) (lf 136904835899593)) (lf 3187075))) (node (node (node (lf 581639) (lf 116557292929076) (lf 581639) (lf 581639)) (node (lf 1433647) (lf 126455380754476) (lf 1433647) (lf 1433647)) (node (lf 1008921229322158224) (lf 134702523875376) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1153058410180968632) (lf 7453277329477995986980) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 3288473609) (lf 14630469643) (lf 3288473609) (lf 3288473609)) (node (lf 11585104751532957909034) (lf 8265042167208377647162) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1810525) (lf 8560027915313891016712) (lf 1810525) (lf 1810525)) (node (lf 3326231) (lf 999903577189843006) (lf 3326231) (lf 3326231))) (node (node (lf 120409073868947) (lf 8412580072309605793816) (lf 120409073868947) (lf 120409073868947)) (node (lf 15235342531) (lf 9150539933640156676168) (lf 15235342531) (lf 15235342531)) (node (lf 1876069) (lf 7674539165976971395084) (lf 1876069) (lf 1876069)) (lf 3211601)) (node (node (lf 1368103) (lf 1026926274868150312) (lf 1368103) (lf 1368103)) (node (lf 12175256455500754599946) (lf 9150612004428334268512) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 129757540335786) (lf 909808494495481876) (lf 129757540335786) (lf 129757540335786)) (lf 9060024331))) (node (node (node (lf 900803497552822404) (lf 136348770959412) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12819226795) (lf 12885426228) (lf 12819226795) (lf 12819226795)) (node (lf 48933972369429) (lf 1103512766159634536) (lf 48933972369429) (lf 48933972369429)) (node (lf 1810621) (lf 8560081975002093977638) (lf 1810621) (lf 1810621))) (node (node (lf 12013707411) (lf 1144039659006836836) (lf 12013707411) (lf 12013707411)) (node (lf 105565801365676) (lf 123157785346106) (lf 105565801365676) (lf 105565801365676)) (node (lf 14832804045) (lf 7010555456314998652936) (lf 14832804045) (lf 14832804045)) (lf 3408169)) (node (node (lf 516127) (lf 8265096191712208519192) (lf 516127) (lf 516127)) (node (lf 15369609349) (lf 8043735291414593568844) (lf 15369609349) (lf 15369609349)) (node (lf 61029942616135) (lf 101164465717260) (lf 61029942616135) (lf 61029942616135)) (lf 3490139)) (node (node (lf 26940786647049) (lf 1008926169741606952) (lf 26940786647049) (lf 26940786647049)) (node (lf 121510062301387) (lf 1103472077786349576) (lf 121510062301387) (lf 121510062301387)) (node (lf 13503584176538181550126) (lf 91265370996758) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 10200743947))))) (node (node (node (node (node (lf 286725) (lf 9328558120) (lf 286725) (lf 286725)) (node (lf 10920940888539839889416) (lf 15033172008) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 15906513101) (lf 1103492968507588616) (lf 15906513101) (lf 15906513101)) (node (lf 17114718415) (lf 108863999754262) (lf 17114718415) (lf 17114718415))) (node (node (lf 352267) (lf 900822189384204346) (lf 352267) (lf 352267)) (node (lf 1450033) (lf 13422362676) (lf 1450033) (lf 1450033)) (node (lf 12544308438262711230484) (lf 6124949611188743929864) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 14093884496544902529086) (lf 101166210547750) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1220629) (lf 1144040758518464614) (lf 1220629) (lf 1220629)) (node (lf 69823216705567) (lf 136351925076026) (lf 69823216705567) (lf 69823216705567)) (node (lf 69825364451407) (lf 891813890416492552) (lf 69825364451407) (lf 69825364451407)) (lf 3309867)) (node (node (lf 4228112407) (lf 8265123213309972791320) (lf 4228112407) (lf 4228112407)) (node (lf 1026937276696379524) (lf 9371900864724097204300) (lf 1026937276696379524) (lf 1026937276696379524)) (node (lf 108203214782563847118798918) (lf 7674737324360576057356) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3318163))) (node (node (node (lf 1597575) (lf 327691) (lf 1597575) (lf 1597575)) (node (lf 6862972516324592599178) (lf 102266124582956) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027448523) (lf 134700107235348) (lf 14027448523) (lf 14027448523)) (node (lf 2007267) (lf 828753601236353050) (lf 2007267) (lf 2007267))) (node (node (lf 647185) (lf 981890277923356683) (lf 647185) (lf 647185)) (node (lf 3557187603) (lf 1144030862041055284) (lf 3557187603) (lf 3557187603)) (node (lf 66526963769417) (lf 7674512142180183867400) (lf 66526963769417) (lf 66526963769417)) (node (lf 3195139) (lf 101166881636400) (lf 3195139) (lf 3195139))) (node (node (lf 10256524826167014998022) (lf 7379472332187444281368) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 17114325167) (lf 8265096213702441074752) (lf 17114325167) (lf 17114325167)) (node (lf 17114587343) (lf 1071931485487562760) (lf 17114587343) (lf 17114587343)) (lf 3391803)) (node (node (lf 2617548835) (lf 864785690750451752) (lf 2617548835) (lf 2617548835)) (node (lf 1646665) (lf 8412697198885266473044) (lf 1646665) (lf 1646665)) (node (lf 66527500755045) (lf 6272586620770541846548) (lf 66527500755045) (lf 66527500755045)) (lf 3482023))) (node (node (node (lf 1122437) (lf 1035922481624170540) (lf 1122437) (lf 1122437)) (node (lf 95119232770189) (lf 9150539918246993887276) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396644407632502292496) (lf 1103496268921569316) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 8523800679) (lf 1044919782925336602) (lf 8523800679) (lf 8523800679))) (node (node (lf 1695879) (lf 981901273039798283) (lf 1695879) (lf 1695879)) (node (lf 12752191666) (lf 1144050653250650164) (lf 12752191666) (lf 12752191666)) (node (lf 121510733439131) (lf 6125012661583527231496) (lf 121510733439131) (lf 121510733439131)) (node (lf 3162383) (lf 114361558040656) (lf 3162383) (lf 3162383))) (node (node (lf 101715094446217) (lf 7084387477402337886232) (lf 101715094446217) (lf 101715094446217)) (node (lf 1153027620231151792) (lf 9371981922920320254016) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1859683) (lf 738667307118805004) (lf 1859683) (lf 1859683)) (lf 3227975)) (node (node (lf 55528894308389) (lf 864793387331960872) (lf 55528894308389) (lf 55528894308389)) (node (lf 128106595147913) (lf 9372062998708729348180) (lf 128106595147913) (lf 128106595147913)) (node (lf 136355080077512) (lf 828759098391920660) (lf 136355080077512) (lf 136355080077512)) (lf 3441021))) (node (node (node (lf 40134926082057) (lf 123151745187847) (lf 40134926082057) (lf 40134926082057)) (node (lf 3154468903) (lf 918836583665713204) (lf 3154468903) (lf 3154468903)) (node (lf 5704933395) (lf 134701986283568) (lf 5704933395) (lf 5704933395)) (node (lf 893021) (lf 101166076330020) (lf 893021) (lf 893021))) (node (node (lf 9731940489) (lf 1026943869671735392) (lf 9731940489) (lf 9731940489)) (node (lf 105015911276699) (lf 112162668904506) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510321749) (lf 7305658325498614562824) (lf 6510321749) (lf 6510321749)) (node (lf 3522845) (lf 8560226107782356140102) (lf 3522845) (lf 3522845))) (node (node (lf 8043618172539877081226) (lf 7822320290746845429784) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 14295867587) (lf 8486511190180933402696) (lf 14295867587) (lf 14295867587)) (node (lf 13134604257418382426148) (lf 738667310608580620) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3375445)) (node (node (lf 10847144907794593103878) (lf 981896874993221672) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14698520779) (lf 139653010145376) (lf 14698520779) (lf 14698520779)) (node (lf 7315497005) (lf 1071938082557329428) (lf 7315497005) (lf 7315497005)) (lf 83571943833624)))) (node (node (node (node (lf 548875) (lf 109960223064104) (lf 548875) (lf 548875)) (node (lf 90067113590792198824411146) (lf 15435874344) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8707854109071898132620) (lf 1103472078054785036) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1144045712428351662) (lf 891817184522125334) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1400971) (lf 1026922978950807610) (lf 1400971) (lf 1400971)) (node (lf 11215908654132681342992) (lf 981896874993221684) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14967005383) (lf 7010393326728413020168) (lf 14967005383) (lf 14967005383)) (node (lf 140754603065534) (lf 7674737338654227218470) (lf 140754603065534) (lf 140754603065534))) (node (node (lf 46732801155093) (lf 17046757502) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953575611) (lf 8043681241621995257920) (lf 12953575611) (lf 12953575611)) (node (lf 12913288357382577569822) (lf 1071957875511640072) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3522861)) (node (node (lf 14966579355) (lf 8412724187497681911832) (lf 14966579355) (lf 14966579355)) (node (lf 12027628456416746422278) (lf 8412724216084984234060) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 131407277777095) (lf 999876089399148556) (lf 131407277777095) (lf 131407277777095)) (lf 3490145))) (node (node (node (lf 1335443) (lf 139646432772107) (lf 1335443) (lf 1335443)) (node (lf 59926672416811) (lf 105564659515436) (lf 59926672416811) (lf 59926672416811)) (node (lf 13893198023) (lf 1103512760522489876) (lf 13893198023) (lf 13893198023)) (node (lf 1859763) (lf 8560054946807259938842) (lf 1859763) (lf 1859763))) (node (node (lf 647215) (lf 1035933476740448320) (lf 647215) (lf 647215)) (node (lf 1466515) (lf 1026943867054456884) (lf 1466515) (lf 1466515)) (node (lf 12691792317210304249880) (lf 693629111150755848) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3449251) (lf 7453376415266868084784) (lf 3449251) (lf 3449251))) (node (node (lf 1252017190627065862) (lf 94568200896536) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 4362592305) (lf 8265123235300205346880) (lf 4362592305) (lf 4362592305)) (node (lf 53332690018385) (lf 6124985642184786214924) (lf 53332690018385) (lf 53332690018385)) (lf 3162431)) (node (node (lf 11476967587) (lf 1008900880973791272) (lf 11476967587) (lf 11476967587)) (node (lf 57730333745223) (lf 123159530176596) (lf 57730333745223) (lf 57730333745223)) (node (lf 66527500738633) (lf 7674539170375017906196) (lf 66527500738633) (lf 66527500738633)) (lf 3375481))) (node (node (node (lf 11074183301) (lf 1116987274648551468) (lf 11074183301) (lf 11074183301)) (node (lf 130304007577765) (lf 8412724198492798189612) (lf 130304007577765) (lf 130304007577765)) (node (lf 123709085556937) (lf 134702523793446) (lf 123709085556937) (lf 123709085556937)) (node (lf 1693419988264583272) (lf 7305658340891777351716) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 7600842271574581133446) (lf 14227767307) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12953526425) (lf 8043645209526441345082) (lf 12953526425) (lf 12953526425)) (node (lf 122610245001371) (lf 6272631650169745866760) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293455) (lf 127555697705048) (lf 3293455) (lf 3293455))) (node (node (lf 12349284488) (lf 8043618169236979400728) (lf 12349284488) (lf 12349284488)) (node (lf 5033746499) (lf 7822338331533634011208) (lf 5033746499) (lf 5033746499)) (node (lf 15369789635) (lf 1044912086343401484) (lf 15369789635) (lf 15369789635)) (lf 3162443)) (node (node (lf 125905692565637) (lf 1008908577555300392) (lf 125905692565637) (lf 125905692565637)) (node (lf 128107132035209) (lf 9150593986731289870426) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040878283) (lf 1044936278552674324) (lf 16040878283) (lf 16040878283)) (lf 3359103))) (node (node (node (lf 79791760605869319544422404) (lf 125351036878859) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 7449468967) (lf 12482723892) (lf 7449468967) (lf 7449468967)) (node (lf 14295916691) (lf 1103490773108179006) (lf 14295916691) (lf 14295916691)) (node (lf 2105565) (lf 936838888352776228) (lf 2105565) (lf 2105565))) (node (node (lf 14026940553) (lf 1117015862219309152) (lf 14026940553) (lf 14026940553)) (node (lf 855787295844221082) (lf 8412670162993851039802) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 761941) (lf 8191102041038283653128) (lf 761941) (lf 761941)) (node (lf 3309861) (lf 999910174259609674) (lf 3309861) (lf 3309861))) (node (node (lf 172045) (lf 7822338305145354944536) (lf 172045) (lf 172045)) (node (lf 15369609417) (lf 125357748158536) (lf 15369609417) (lf 15369609417)) (node (lf 15369789605) (lf 7453232280287582666764) (lf 15369789605) (lf 15369789605)) (lf 3539285)) (node (node (lf 1035923583015338118) (lf 1117004865827602472) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1679437) (lf 136354743648356) (lf 1679437) (lf 1679437)) (node (lf 15906676941) (lf 1044919782924828694) (lf 15906676941) (lf 15906676941)) (lf 900803497418096664)))) (node (node (node (node (lf 77978150488493595035746308) (lf 116553870016523) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 96218878664867) (lf 918828887084269612) (lf 96218878664867) (lf 96218878664867)) (node (lf 6376005711) (lf 1103509461450686476) (lf 6376005711) (lf 6376005711)) (node (lf 974899) (lf 108857557303318) (lf 974899) (lf 974899))) (node (node (lf 81000834017446539126980612) (lf 1116994971229945914) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 864788446912544912) (lf 13690830900) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1818822) (lf 666607513118081032) (lf 1818822) (lf 1818822)) (node (lf 17249067233) (lf 999890383050309670) (lf 17249067233) (lf 17249067233))) (node (node (lf 117108257235091) (lf 864774695634141208) (lf 117108257235091) (lf 117108257235091)) (node (lf 17114341567) (lf 9150485886046581620800) (lf 17114341567) (lf 17114341567)) (node (lf 15101321423) (lf 7674737322161552801800) (lf 15101321423) (lf 15101321423)) (lf 3309873)) (node (node (lf 532505) (lf 125354526933016) (lf 532505) (lf 532505)) (node (lf 12027736546106338197510) (lf 125358016593996) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407143526567) (lf 738671705165316116) (lf 131407143526567) (lf 131407143526567)) (lf 3457381))) (node (node (node (lf 1089541) (lf 837764097751072812) (lf 1089541) (lf 1089541)) (node (lf 11068262641749675245580) (lf 7822338316140471222316) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 16040714439) (lf 1103490770692259866) (lf 16040714439) (lf 16040714439)) (node (lf 958565) (lf 936849887898239002) (lf 958565) (lf 958565))) (node (node (lf 1302673) (lf 1144019866924613643) (lf 1302673) (lf 1302673)) (node (lf 1387172460461703188) (lf 1144037459110920244) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 104576584825608357357961290) (lf 101164196741128) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3211529) (lf 8560226095687728234544) (lf 3211529) (lf 3211529))) (node (node (lf 48929945346069) (lf 918817891967991832) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115691389105) (lf 9371927879724791709760) (lf 106115691389105) (lf 106115691389105)) (node (lf 12986944728738600517712) (lf 7010429357724455305228) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3309887)) (node (node (lf 12013854883) (lf 1144008871808172072) (lf 12013854883) (lf 12013854883)) (node (lf 48933703852041) (lf 125358553464916) (lf 48933703852041) (lf 48933703852041)) (node (lf 136904835916005) (lf 828752501322055700) (lf 136904835916005) (lf 136904835916005)) (lf 3473785))) (node (node (node (lf 73735) (lf 105557411659787) (lf 73735) (lf 73735)) (node (lf 8707709976289488486540) (lf 125355869110316) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8265082710607389065360) (lf 134701315194918) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 140754200461544) (lf 828759099465662500) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 3288473613) (lf 1008926172627337306) (lf 3288473613) (lf 3288473613)) (node (lf 136352328261784) (lf 9150449853951027707962) (lf 136352328261784) (lf 136352328261784)) (node (lf 999920078253801626) (lf 7305649318299359805448) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3227927) (lf 8560181067388035842110) (lf 3227927) (lf 3227927))) (node (node (lf 50031738740763) (lf 7527136356769936703512) (lf 50031738740763) (lf 50031738740763)) (node (lf 1859779) (lf 8265096218100487585864) (lf 1859779) (lf 1859779)) (node (lf 15504007331) (lf 828747003226963980) (lf 15504007331) (lf 15504007331)) (lf 3457357)) (node (node (lf 125355399856260) (lf 900825483422728232) (lf 125355399856260) (lf 125355399856260)) (node (lf 99739700883462732043010058) (lf 139652607492186) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 130857723248842) (lf 891794095985967124) (lf 130857723248842) (lf 130857723248842)) (lf 3506559))) (node (node (node (lf 684626317392527492) (lf 425995) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 12819243183) (lf 981890277923356724) (lf 12819243183) (lf 12819243183)) (node (lf 14698569923) (lf 1103509466014089296) (lf 14698569923) (lf 14698569923)) (node (lf 2007229) (lf 828759099599880230) (lf 2007229) (lf 2007229))) (node (node (lf 1543675923) (lf 15301959780) (lf 1543675923) (lf 1543675923)) (node (lf 12953559227) (lf 119859250413626) (lf 12953559227) (lf 12953559227)) (node (lf 14832853197) (lf 7010528434717234380808) (lf 14832853197) (lf 14832853197)) (node (lf 3260711) (lf 1044957166320730200) (lf 3260711) (lf 3260711))) (node (node (lf 1302559) (lf 9150503878454858579992) (lf 1302559) (lf 1302559)) (node (lf 15369576581) (lf 136352864600136) (lf 15369576581) (lf 15369576581)) (node (lf 15906676901) (lf 7305703363693911605260) (lf 15906676901) (lf 15906676901)) (lf 3359067)) (node (node (lf 26940786663433) (lf 1026937269984591912) (lf 26940786663433) (lf 26940786663433)) (node (lf 12249124504285601153036) (lf 139654620758136) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 69826438291535) (lf 1044925280483049494) (lf 69826438291535) (lf 69826438291535)) (lf 981868287690473483)))) (node (node (node (node (lf 1335429) (lf 125353654517800) (lf 1335429) (lf 1335429)) (node (lf 12550774955) (lf 1116987273641361452) (lf 12550774955) (lf 12550774955)) (node (lf 7449731147) (lf 792714906532446228) (lf 7449731147) (lf 7449731147)) (node (lf 811091) (lf 1044949469739221014) (lf 811091) (lf 811091))) (node (node (lf 918813498284261508) (lf 918839882200645643) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 105564995944592) (lf 1008922871206674484) (lf 105564995944592) (lf 105564995944592)) (node (lf 53332287332377) (lf 6493920521460625080328) (lf 53332287332377) (lf 53332287332377)) (node (lf 17248821441) (lf 8560181056392919564330) (lf 17248821441) (lf 17248821441))) (node (node (lf 116558434312338) (lf 1026904284635398168) (lf 116558434312338) (lf 116558434312338)) (node (lf 12819325087) (lf 8486421113790339317824) (lf 12819325087) (lf 12819325087)) (node (lf 140202833862815) (lf 936823495189987336) (lf 140202833862815) (lf 140202833862815)) (lf 3473717)) (node (node (lf 794689) (lf 9371981900930087698456) (lf 794689) (lf 794689)) (node (lf 15503794375) (lf 9371981929517390020684) (lf 15503794375) (lf 15503794375)) (node (lf 1071984270166999206) (lf 81369766215700) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3244399))) (node (node (node (lf 2483134469) (lf 1008900880973791243) (lf 2483134469) (lf 2483134469)) (node (lf 103915728511147) (lf 9371864818334892130348) (lf 103915728511147) (lf 103915728511147)) (node (lf 53331750412361) (lf 1103478676735262756) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007269) (lf 7453376403172240179226) (lf 2007269) (lf 2007269))) (node (node (lf 1433739) (lf 13422911560) (lf 1433739) (lf 1433739)) (node (lf 12416606375) (lf 15435874356) (lf 12416606375) (lf 12416606375)) (node (lf 104576584825607806998102042) (lf 74772696449032) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3326217) (lf 936857586492899398) (lf 3326217) (lf 3326217))) (node (node (lf 1677893641) (lf 1026904284635496472) (lf 1677893641) (lf 1677893641)) (node (lf 141300197695665) (lf 9150593972437638709312) (lf 141300197695665) (lf 141300197695665)) (node (lf 140752589668572) (lf 666609716570521612) (lf 140752589668572) (lf 140752589668572)) (lf 3522881)) (node (node (lf 8338730055520019054755) (lf 123151745187880) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15638012103) (lf 9150621005030519259220) (lf 15638012103) (lf 15638012103)) (node (lf 136355080093924) (lf 828753600833699860) (lf 136355080093924) (lf 136355080093924)) (lf 3219847))) (node (node (node (lf 1122439) (lf 116553870114827) (lf 1122439) (lf 1122439)) (node (lf 3288719403) (lf 9371981911925203976236) (lf 3288719403) (lf 3288719403)) (node (lf 1008921229187940496) (lf 1103486374122078256) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1040507) (lf 792723700276658212) (lf 1040507) (lf 1040507))) (node (node (lf 5435957257) (lf 14630871130) (lf 5435957257) (lf 5435957257)) (node (lf 11585104751532957909018) (lf 109963645616186) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6510321755) (lf 6272640657369000624136) (lf 6510321755) (lf 6510321755)) (node (lf 3195163) (lf 1044939574134636606) (lf 3195163) (lf 3195163))) (node (node (lf 837756402512576650) (lf 105563317338136) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 14161633475) (lf 9371900862525073948744) (lf 14161633475) (lf 14161633475)) (node (lf 59930162520101) (lf 693631314334793740) (lf 59930162520101) (lf 59930162520101)) (lf 3244369)) (node (node (lf 56628003282983) (lf 12885426216) (lf 56628003282983) (lf 56628003282983)) (node (lf 120410416455883) (lf 9371972933313251541088) (lf 120410416455883) (lf 120410416455883)) (node (lf 130857051963562) (lf 936830092259754004) (lf 130857051963562) (lf 130857051963562)) (lf 1105931))) (node (node (node (lf 900803498022609030) (lf 139646432870411) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 16040452267) (lf 1116998268757737524) (lf 16040452267) (lf 16040452267)) (node (lf 12544308438262711230546) (lf 5460866824533992112136) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1153055660864929980) (lf 855785095410728998) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 14161191059) (lf 15436144742) (lf 14161191059) (lf 14161191059)) (node (lf 1564735) (lf 9150593969139103825978) (lf 1564735) (lf 1564735)) (node (lf 1008927827197329612) (lf 7305703361494888349704) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 3457321)) (node (node (lf 778271) (lf 8412670144302153367576) (lf 778271) (lf 778271)) (node (lf 15369674885) (lf 8265096220299510841420) (lf 15369674885) (lf 15369674885)) (node (lf 61029942616103) (lf 1044936278015803404) (lf 61029942616103) (lf 61029942616103)) (lf 3539291)) (node (node (lf 57727649128485) (lf 1026940568519524392) (lf 57727649128485) (lf 57727649128485)) (node (lf 114912724082829) (lf 1103473177297993736) (lf 114912724082829) (lf 114912724082829)) (node (lf 13503584176538181550126) (lf 792726996127137814) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 10201686040))))) (node (node (node (node (node (lf 548869) (lf 102263909990440) (lf 548869) (lf 548869)) (node (lf 10920940892388331929608) (lf 15301640232) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 14027432077) (lf 134699301928968) (lf 14027432077) (lf 14027432077)) (node (lf 17114718383) (lf 114361557975062) (lf 17114718383) (lf 17114718383))) (node (node (lf 614411) (lf 954865381221548043) (lf 614411) (lf 614411)) (node (lf 35737416605737) (lf 1117002666804314164) (lf 35737416605737) (lf 35737416605737)) (node (lf 14295916693) (lf 6272523563778688778248) (lf 14295916693) (lf 14295916693)) (node (lf 14093884496544902398014) (lf 999900283486847014) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 5704425491) (lf 16644104312) (lf 5704425491) (lf 5704425491)) (node (lf 11732417495893935505438) (lf 139650460008506) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 69825364451359) (lf 936849886690279432) (lf 69825364451359) (lf 69825364451359)) (lf 3391789)) (node (node (lf 6375596055) (lf 119856968712216) (lf 6375596055) (lf 6375596055)) (node (lf 1026937276964814980) (lf 8265123241897275113548) (lf 1026937276964814980) (lf 1026937276964814980)) (node (lf 108203214755541699262988326) (lf 891789697939456012) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3342687))) (node (node (node (lf 1204363) (lf 1138728) (lf 1204363) (lf 1204363)) (node (lf 1417261) (lf 9150422824656682041388) (lf 1417261) (lf 1417261)) (node (lf 14027448519) (lf 1103503964429336596) (lf 14027448519) (lf 14027448519)) (node (lf 2007251) (lf 7305658335394219212826) (lf 2007251) (lf 2007251))) (node (node (lf 647179) (lf 1008911876090232843) (lf 647179) (lf 647179)) (node (lf 3959840803) (lf 1008926169741606964) (lf 3959840803) (lf 3959840803)) (node (lf 53332287234073) (lf 666607517547266056) (lf 53332287234073) (lf 53332287234073)) (node (lf 3252619) (lf 1044936280431722544) (lf 3252619) (lf 3252619))) (node (node (lf 10256524826167014998022) (lf 7527046284777389129752) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 17114325151) (lf 116561118134336) (lf 17114325151) (lf 17114325151)) (node (lf 17114587295) (lf 666609712141336588) (lf 17114587295) (lf 17114587295)) (lf 3440955)) (node (node (lf 2885984291) (lf 918828887084204072) (lf 2885984291) (lf 2885984291)) (node (lf 48933703852103) (lf 119860995244116) (lf 48933703852103) (lf 48933703852103)) (node (lf 57731273498665) (lf 828747003763834900) (lf 57731273498665) (lf 57731273498665)) (lf 3359091))) (node (node (node (lf 10000375941) (lf 11543830572) (lf 10000375941) (lf 10000375941)) (node (lf 103915460059277) (lf 9371900847131911159852) (lf 103915460059277) (lf 103915460059277)) (node (lf 12396644407632502259728) (lf 134701180977188) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2039929) (lf 1071941381092212762) (lf 2039929) (lf 2039929))) (node (node (lf 1433759) (lf 1008922873824018516) (lf 1433759) (lf 1433759)) (node (lf 12349489318) (lf 7379562422871689527354) (lf 12349489318) (lf 12349489318)) (node (lf 121510733373595) (lf 7305604282303086018568) (lf 121510733373595) (lf 121510733373595)) (node (lf 3211535) (lf 999913478834339920) (lf 3211535) (lf 3211535))) (node (node (lf 10268868744) (lf 7379535382582227583000) (lf 10268868744) (lf 10268868744)) (node (lf 1153027620231119024) (lf 136352327729216) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6913040483) (lf 765688905285681164) (lf 6913040483) (lf 6913040483)) (lf 3260743)) (node (node (lf 55528894341157) (lf 900822184887795752) (lf 55528894341157) (lf 55528894341157)) (node (lf 15638077641) (lf 8412724223781565628506) (lf 15638077641) (lf 15638077641)) (node (lf 16040960171) (lf 792714904183635988) (lf 16040960171) (lf 16040960171)) (lf 3473789))) (node (node (node (lf 79790579942186610048679940) (lf 123154362794036) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 4228243499) (lf 954865381221548084) (lf 4228243499) (lf 4228243499)) (node (lf 1745107) (lf 1103509463866605616) (lf 1745107) (lf 1745107)) (node (lf 1711434936395595868) (lf 1044936279626416164) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 11879456909) (lf 15033491552) (lf 11879456909) (lf 11879456909)) (node (lf 105015911211163) (lf 9150503897146556252218) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510321741) (lf 7453232278088559411208) (lf 6510321741) (lf 6510321741)) (node (lf 3178785) (lf 1044943972181147718) (lf 3178785) (lf 3178785))) (node (node (lf 221205) (lf 8265042148516679974936) (lf 221205) (lf 221205)) (node (lf 15369609411) (lf 123158724870216) (lf 15369609411) (lf 15369609411)) (node (lf 13134604257418583777316) (lf 8560027917512914272268) (lf 13134604257418583777316) (lf 13134604257418583777316)) (lf 3391829)) (node (node (lf 11745419427) (lf 1008918473160097832) (lf 11745419427) (lf 11745419427)) (node (lf 14698537163) (lf 9372063005305799114848) (lf 14698537163) (lf 14698537163)) (node (lf 1941733) (lf 855768595756695574) (lf 1941733) (lf 1941733)) (lf 83572212269080)))) (node (node (node (node (lf 286739) (lf 109960491499560) (lf 286739) (lf 286739)) (node (lf 10994466657705893576714) (lf 16643981352) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1695823) (lf 1103478675124649996) (lf 1695823) (lf 1695823)) (node (lf 1007735) (lf 104459510726678) (lf 1007735) (lf 1007735))) (node (node (lf 1663115) (lf 1035930178205564986) (lf 1663115) (lf 1663115)) (node (lf 11215908654132681310224) (lf 1008918473160097844) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14899888326) (lf 7305541231908302716936) (lf 14899888326) (lf 14899888326)) (node (lf 140754602934462) (lf 891803991590617126) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 3556941829) (lf 17046683659) (lf 3556941829) (lf 3556941829)) (node (lf 140200686117051) (lf 8265042170506912530496) (lf 140200686117051) (lf 140200686117051)) (node (lf 15101321435) (lf 7305766411889671651336) (lf 15101321435) (lf 15101321435)) (lf 3178801)) (node (node (lf 14966841503) (lf 123155503644696) (lf 14966841503) (lf 14966841503)) (node (lf 98531217785703672605851654) (lf 123158993305676) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407277777063) (lf 1044912086343942156) (lf 131407277777063) (lf 131407277777063)) (lf 3514795))) (node (node (node (lf 1597587) (lf 139647305891880) (lf 1597587) (lf 1597587)) (node (lf 24741897609229) (lf 9150449846254446313516) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972619) (lf 134701180551190) (lf 14966972619) (lf 14966972619)) (node (lf 1728691) (lf 7305703371390492999706) (lf 1728691) (lf 1728691))) (node (node (lf 81605370723245044590002182) (lf 12885426187) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12550824099) (lf 1035951066443415604) (lf 12550824099) (lf 12550824099)) (node (lf 12691900407449987383320) (lf 738665108095549448) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3514795) (lf 7674737344151785357360) (lf 3514795) (lf 3514795))) (node (node (lf 1253401) (lf 9150359763266782461976) (lf 1253401) (lf 1253401)) (node (lf 175926223028272) (lf 8412697187890150195264) (lf 175926223028272) (lf 175926223028272)) (node (lf 6510338137) (lf 6272559594774731063308) (lf 6510338137) (lf 6510338137)) (lf 3211583)) (node (node (lf 12013838499) (lf 1026915279751708712) (lf 12013838499) (lf 12013838499)) (node (lf 48933166964745) (lf 9150593983432754987092) (lf 48933166964745) (lf 48933166964745)) (node (lf 66527500738601) (lf 693635712381304852) (lf 66527500738601) (lf 66527500738601)) (lf 3408249))) (node (node (node (lf 1220741) (lf 1116987274916986924) (lf 1220741) (lf 1220741)) (node (lf 6936768500368374268044) (lf 8486511174787770613804) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 123709085556881) (lf 1103490771497566246) (lf 123709085556881) (lf 123709085556881)) (node (lf 1693419988264583256) (lf 747687704002871332) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1187857) (lf 1117009264881107028) (lf 1187857) (lf 1187857)) (node (lf 16711688377) (lf 8265006138411358617658) (lf 16711688377) (lf 16711688377)) (node (lf 120410684874907) (lf 6493992579054663139336) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326223) (lf 130854232637528) (lf 3326223) (lf 3326223))) (node (node (lf 101165338624136) (lf 8264979098121896673304) (lf 101165338624136) (lf 101165338624136)) (node (lf 1630403) (lf 8265060189303468556360) (lf 1630403) (lf 1630403)) (node (lf 15369789603) (lf 6051225687487578062860) (lf 15369789603) (lf 15369789603)) (lf 3195211)) (node (node (lf 94569074278532) (lf 12482723880) (lf 94569074278532) (lf 94569074278532)) (node (lf 1044949476249747592) (lf 125358956118106) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040878251) (lf 855765298966937620) (lf 16040878251) (lf 16040878251)) (lf 3383707))) (node (node (node (lf 79791760605869320014209030) (lf 125353654517812) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 7449600047) (lf 1144016568389681204) (lf 7449600047) (lf 7449600047)) (node (lf 1794259) (lf 1103509464806129726) (lf 1794259) (lf 1794259)) (node (lf 2105533) (lf 999889283538681892) (lf 2105533) (lf 2105533))) (node (node (lf 14027202705) (lf 1035953267949748324) (lf 14027202705) (lf 14027202705)) (node (lf 855787295844155546) (lf 116560715481146) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 761933) (lf 8560036922513145774088) (lf 761933) (lf 761933)) (node (lf 3162407) (lf 1044946171204403274) (lf 3162407) (lf 3162407))) (node (node (lf 761877) (lf 8265060162915189489688) (lf 761877) (lf 761877)) (node (lf 13758963845) (lf 9150611991234194735176) (lf 13758963845) (lf 13758963845)) (node (lf 15906709733) (lf 747674509863337996) (lf 15906709733) (lf 15906709733)) (lf 3178841)) (node (node (lf 26940786663461) (lf 1144026463994478632) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388921869) (lf 139653278580836) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906676909) (lf 765702099425329174) (lf 15906676909) (lf 15906676909)) (lf 954846692946640920)))) (node (node (node (node (lf 1106053) (lf 119852807553035) (lf 1106053) (lf 1106053)) (node (lf 11745468587) (lf 954857684640104492) (lf 11745468587) (lf 11745468587)) (node (lf 7449747535) (lf 1103472078591655956) (lf 7449747535) (lf 7449747535)) (node (lf 1007715) (lf 999907975236206614) (lf 1007715) (lf 1007715))) (node (node (lf 112711552868493) (lf 1116994971498381370) (lf 112711552868493) (lf 112711552868493)) (node (lf 105564995961004) (lf 1117004865827602484) (lf 105564995961004) (lf 105564995961004)) (node (lf 14899888326) (lf 5682263782215928414216) (lf 14899888326) (lf 14899888326)) (node (lf 17249067201) (lf 1044926379995103270) (lf 17249067201) (lf 17249067201))) (node (node (lf 117108257235077) (lf 900803493189976088) (lf 117108257235077) (lf 117108257235077)) (node (lf 140200686117039) (lf 7822338327135587500096) (lf 140200686117039) (lf 140200686117039)) (node (lf 17114603743) (lf 891787498916200456) (lf 17114603743) (lf 17114603743)) (lf 3375413)) (node (node (lf 794649) (lf 9150611964845915668504) (lf 794649) (lf 794649)) (node (lf 13490512067) (lf 9150611993433217990732) (lf 13490512067) (lf 13490512067)) (node (lf 127008828350631) (lf 747678904554274836) (lf 127008828350631) (lf 127008828350631)) (lf 3506533))) (node (node (node (lf 872488965) (lf 900814488306286603) (lf 872488965) (lf 872488965)) (node (lf 11068532857727317475340) (lf 8043699245025388494892) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 16040845519) (lf 84670247796762) (lf 16040845519) (lf 16040845519)) (node (lf 958549) (lf 101165405241370) (lf 958549) (lf 958549))) (node (node (lf 1433745) (lf 954873081225707592) (lf 1433745) (lf 1433745)) (node (lf 11363716796102272647188) (lf 15301640244) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 104576584825608357357961242) (lf 855758700152012808) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3227913) (lf 999895880608448560) (lf 3227913) (lf 3227913))) (node (node (lf 1677910025) (lf 954846689523826712) (lf 1677910025) (lf 1677910025)) (node (lf 141300197744825) (lf 8412724209487914467392) (lf 141300197744825) (lf 141300197744825)) (node (lf 123710025212113) (lf 7305577262904345001996) (lf 123710025212113) (lf 123710025212113)) (lf 3350935)) (node (node (lf 15235080355) (lf 105557411659816) (lf 15235080355) (lf 15235080355)) (node (lf 57729796874249) (lf 9150611997831264501844) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108608659657) (lf 7674584206371291693076) (lf 128108608659657) (lf 128108608659657)) (lf 3506553))) (node (node (node (lf 188423) (lf 105562444922932) (lf 188423) (lf 188423)) (node (lf 8707709974640019669132) (lf 9150611975841031946284) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 941365585509941392) (lf 1103509463195516966) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 140754200461496) (lf 7010555471708161441828) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 5435957261) (lf 1026940568519524363) (lf 5435957261) (lf 5435957261)) (node (lf 1531963) (lf 9371810782835944980538) (lf 1531963) (lf 1531963)) (node (lf 990912328639266970) (lf 7674584199774221926408) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3277079) (lf 936853182003937342) (lf 3277079) (lf 3277079))) (node (node (lf 85232590957989897410068490) (lf 7822284261949826400280) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 13624729795) (lf 8412670170690432434248) (lf 13624729795) (lf 13624729795)) (node (lf 1859779) (lf 7010456379322219577356) (lf 1859779) (lf 1859779)) (lf 3490125)) (node (node (lf 1026915284114751620) (lf 918839882200645672) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12175202411205714526218) (lf 8486529217773582450784) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 130857723248810) (lf 8191246162823429537812) (lf 130857723248810) (lf 130857723248810)) (lf 3539327))) (node (node (node (lf 7379382255801213173892) (lf 1138740) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 16040468655) (lf 1008911876090232884) (lf 16040468655) (lf 16040468655)) (node (lf 14698569875) (lf 134705744511064) (lf 14698569875) (lf 14698569875)) (node (lf 1941725) (lf 7305703377987562766374) (lf 1941725) (lf 1941725))) (node (node (lf 1812127763) (lf 1117018061242564708) (lf 1812127763) (lf 1812127763)) (node (lf 12685107373) (lf 9150566947541339553850) (lf 12685107373) (lf 12685107373)) (node (lf 15101305045) (lf 7305676339897124077576) (lf 15101305045) (lf 15101305045)) (lf 3309863)) (node (node (lf 253979) (lf 9371864807339775852568) (lf 253979) (lf 253979)) (node (lf 15369674957) (lf 139651399532616) (lf 15369674957) (lf 15369674957)) (node (lf 9003074085041039229092) (lf 792710506137124876) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3391835)) (node (node (lf 57727649128487) (lf 14227767336) (lf 57727649128487) (lf 57727649128487)) (node (lf 12249124504285802504204) (lf 1103458883646619656) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 69826438291503) (lf 792724797103849494) (lf 69826438291503) (lf 69826438291503)) (lf 1008889888475185176)))) (node (node (node (node (lf 1597573) (lf 126453166161960) (lf 1597573) (lf 1597573)) (node (lf 11745452195) (lf 1144008871808237612) (lf 11745452195) (lf 11745452195)) (node (lf 6375989319) (lf 1103486372243030036) (lf 6375989319) (lf 6375989319)) (node (lf 811059) (lf 127550328864790) (lf 811059) (lf 811059))) (node (node (lf 918828891447050372) (lf 918839886428602432) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1466419) (lf 1026937269984591924) (lf 1466419) (lf 1466419)) (node (lf 66526426865737) (lf 828743704423596040) (lf 66526426865737) (lf 66526426865737)) (node (lf 1157564758855778496) (lf 1044928579018358826) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 954846693886673028) (lf 10200875032) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 17114325179) (lf 112163071557696) (lf 17114325179) (lf 17114325179)) (node (lf 14967070927) (lf 8560226073697495678984) (lf 14967070927) (lf 14967070927)) (lf 3506485)) (node (node (lf 6510092313) (lf 136349643374616) (lf 6510092313) (lf 6510092313)) (node (lf 15503777987) (lf 136353133035596) (lf 15503777987) (lf 15503777987)) (node (lf 1044962122311188646) (lf 1044916484389912596) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3285391))) (node (node (node (lf 9463472261) (lf 1008900883859898412) (lf 9463472261) (lf 9463472261)) (node (lf 97318390292621) (lf 8043735273822407524396) (lf 97318390292621) (lf 97318390292621)) (node (lf 53331750395977) (lf 792723702625468452) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007253) (lf 7674737332057157451802) (lf 2007253) (lf 2007253))) (node (node (lf 1695883) (lf 954875276826345483) (lf 1695883) (lf 1695883)) (node (lf 12819308711) (lf 1144040757645852724) (lf 12819308711) (lf 12819308711)) (node (lf 122610379350219) (lf 999873890375352328) (lf 122610379350219) (lf 122610379350219)) (node (lf 3178765) (lf 108863999901766) (lf 3178765) (lf 3178765))) (node (node (lf 5972893717) (lf 10200973336) (lf 5972893717) (lf 5972893717)) (node (lf 869299194305118384) (lf 9371954901322555981888) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1153045214564942032) (lf 8191020978444014092300) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3547567)) (node (node (lf 1351717) (lf 426024) (lf 1351717) (lf 1351717)) (node (lf 13490512009) (lf 9371981933915436531796) (lf 13490512009) (lf 13490512009)) (node (lf 128108541542600) (lf 7674593213570546450452) (lf 128108541542600) (lf 128108541542600)) (lf 3375485))) (node (node (node (lf 1368199) (lf 116557561364532) (lf 1368199) (lf 1368199)) (node (lf 3288719399) (lf 136350985551916) (lf 3288719399) (lf 3288719399)) (node (lf 1728595) (lf 1103490772168654896) (lf 1728595) (lf 1728595)) (node (lf 1007707) (lf 8560081973902582349860) (lf 1007707) (lf 1007707))) (node (node (lf 401425) (lf 1117012563415990362) (lf 401425) (lf 401425)) (node (lf 11585104751532957843482) (lf 7822338323837052616762) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6241869909) (lf 6494001586253917896712) (lf 6241869909) (lf 6241869909)) (node (lf 3375389) (lf 909835982286176326) (lf 3375389) (lf 3375389))) (node (node (lf 981871590588432522) (lf 9150449835259330035736) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 13758963907) (lf 8265123239698251857992) (lf 13758963907) (lf 13758963907)) (node (lf 13134604257418583777378) (lf 6125057699778824273932) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 3260753)) (node (node (lf 10846892702916925472774) (lf 13422362664) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 13893214411) (lf 126458870415456) (lf 13893214411) (lf 13893214411)) (node (lf 1941613) (lf 8560226080294565445652) (lf 1941613) (lf 1941613)) (lf 83571943735320))) (node (node (node (lf 1138699) (lf 139647305891892) (lf 1138699) (lf 1138699)) (node (lf 12819226791) (lf 1144019866924613684) (lf 12819226791) (lf 12819226791)) (node (lf 102762974726248130400632852) (lf 630578716099051528) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2089087) (lf 891813892429758502) (lf 2089087) (lf 2089087))) (node (node (lf 12013756563) (lf 15435874315) (lf 12013756563) (lf 12013756563)) (node (lf 69823350956091) (lf 9371954898024021098554) (lf 69823350956091) (lf 69823350956091)) (node (lf 1826911) (lf 7674638242969750470664) (lf 1826911) (lf 1826911)) (lf 3162411)) (node (node (lf 2080595991) (lf 116558433779736) (lf 2080595991) (lf 2080595991)) (node (lf 1026937276964864194) (lf 8412670172889455689804) (lf 1026937276964864194) (lf 1026937276964864194)) (node (lf 57731273252903) (lf 7305766414088694906892) (lf 57731273252903) (lf 57731273252903)) (lf 3211615)) (node (node (lf 57727112224777) (lf 14630469672) (lf 57727112224777) (lf 57727112224777)) (node (lf 14832738507) (lf 1103478674856214536) (lf 14832738507) (lf 14832738507)) (node (lf 17114718439) (lf 1044928579017981974) (lf 17114718439) (lf 17114718439)) (lf 1116976279532273688))))))
set_option maxRecDepth 524288 in
private def p34363 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1aac81a50558af23c5a829c3ed08ad41461a683daa09f09947c3504d81de1d12825c7430e9f1ef43a74745811a09c406646c580aa02bc36287bb0d6601ac00281d88d9302bc36286c90f761eac359874500d2001c1c6504981ce411e02f82730199411605c904381960a6281fc0af0d921eac3a2903ea08307d437b4fc1815e1b243d587451f8140fe2c18394a07b00dc04a503b8a56142a81cc0b905351c0e35b8702a053036c20c9028a06b104402a834d206940de02a903587560e3a818d031015d40ce21a8496a0631b2435b806a8d9f1b3c057502f8d021432093c055026e049a816c0b5018e0a6278fc5311e3d40ae35b875ca05308041d88fc980aa3f22399c0af0d961e7c3998306a04f1b140575025844e0a2a811c2d9061507660ec81e0a04301540f8803b00cd407e16c8306a03b1adc389501b826e03640fa825f0ded4066196828ea02f14c42234f9182ea02d4063868106120cac14d46f780aa3ef43c286f703be003c0028f909f7b015435d86d91f79405602a81370255404e3cf87329f3702bc7cd81a0a02302d4063829a9f3f00540578f9f0d491c163c28704a01f06b412a474b8e6e1d2a806c33505353ebe7d780aea01706b40e746c78d8e02ba78fc0af088e3c7c3625009866a0b2a803c2bf0689401635b86c2841b0b64106500384ea0ca2800c08504193ffe7f582030dfa1ed27f5c6331fd53ff617f832e9ff71f44392c7c30e493fe636a86e89fef15cc0ea4ff381ce3fca7c9c2730535092e04480e704963e4a354c6a90ec53fd6294843309253fce12582989fe319347f7c6670f5e1f0c3e04fed8e3a1bf63d286fc8c9f18cc23084a309be193a357c6af0ed53fae320864c8eef1f0c3bb4fe989fe12423d8c7b30f611b3636680ae8ecf1f0c3b34f4f8c720a8415a46ff8dfe3d3c1444fe785420aca3e6c7cf0f9a3dca7f2c42b01991bbe07286ee9fc706ac0e74fd38c720a847e94fe180b21b2c37a80af0bea07927efc20f0e0302bc7cf87009fbb1eec37f4fdb8352160c0f24fd98f561bca7ebc6e90d6f1eac35b4fcf80b207d47e74fd580ae049a7dac0571f693f4e1598f6705b91c8e3e787229fa318e41598f710c991c46380871105153f3e01c80668d831ef436046b19f0a0a2a343c6b10d0d3f3631986b11ee51a9e05786c90d4e1bcc0f14fc38f7a1c027d8c0591f853ebe36287bb0d7d1bbe0448fae8d571d2c354c0af0d561b3a351c6ef0dee1a8c35486b30e923ec27e5c6c9015d3f2605786c50d921a8c35386b30e8a3ec67d8806a9f8f1eac3a24fc58dee1e143a44fc3835207827e0c5831f7f0d341ca4fbd80ce000c0924fbb80863ca2388c7bd0e213ee6047842501993ede7db80ae8dab1eac36a4fb78daa1eac3644fb5815e1b2435386d502593ece2148496851b0a3438ac6a90e293ec6003838e8da31eec3684faf807e026a7d6c1c514353e6602b8f989f57019c7c1c0af1f061aca7d4c3bb07053e2e02c8f8b015d3e367c686ee9f4f05fc0924fa58f761bba7d1c05d00e91b763de86dc8e831eec3a04fa1815e1b24353874507193e7e3de86c69f173e2c3664f9d815e3e6e7c186e69f3303dc7cbc0af1f2b1b2435386d5024d3e4e024809a8daf1b5c3cf86f49f2304940338f8f8da23e363dd86b29f17077c7c4c6a90ded076637b80af0d521b320e8c1d1003a07620b0c08b02c13e1e0d481de9f0b02bc3878f838f761b1203dc05d00f53e0632086851df6192a7bfc01f0062073a78ac0451e293df634286b18f9a1ac43dfc7bf0ccd059604581649dfb190477e4f7b81920ca27bcc2cd05560b127b3cf670e453dde0da81b70c613dd631d85b90ca9193e23f876b0c9e1abe35787b69ee719047b54f718f5e1c663e187188d5b1ec4356873b065d3dbe142832e8caf18ec34d82cf0cad3db679980329ed719743434f698f9a3d9e3e787169e6b0ad438dc6671e6a1c6a7b2c6330c9d1ea63d486228ed31ecc3b447758eea1f3c36f4f638ef61e3c3944f618f9e1dd27afc7b30e351e2e13d822488bb14d43d887b30f15114e22980b908b93d7600d802f07013d6e0d781ad05e13d660d6824304493d5e24681029eab017407580749e370d5c78d4f53960616ac4e74d159a2a34741d48d169a2b3d1c68f83ad1a293d4614586ef1e9f1eec3874f4d85ee0bc2396c7bb0e593d2e34b8f4985f219f27a3c3b3074e34627a2c7471e871e7c36b4f4180c210b479fc3a31e7b16243184f3b817e03140194f398c6a159c79bc6670f263cd63d987c49e6706bc0d886309e63297c17b8b049e5f10dc0664f2d89f21032795c62b092128be51782f715a93ca602e83cd00f1196e31d865a9e4f18ec32b4f258852116a791c05d01d601e2790c05d079601e278fc7bb0eb13c7613b860c9e37023c21683ea8a6f14e429b867c9e3310a422d80b50a513c3e04783511e1d3c5e213806107760d3c1d14f1580ba03b41e480789e27017421383c307453c4602e80ed079201da787c3f9084a0faa786c667065e1f043e187389e1706cc1124f098c6619342b087af0f231f0c3c84f078cce1c2c3d287c69e0b13e433e4f038c5e062c1624f0189ba12da225c44b08a2033277fc6330c8219742cf85a10b4617cc77ec64d0d0a3bee3d68ef98f9e1f3277bc10102bd11b631985b3094a1942235c46b08da00ca325c6330c95) (ReplayFast.packedGroup 6 0x3fbc3255133843a0baa898c2a105c144be7f78f64a25b1de4895c7b11ec944a623084baa24f01643a48fc71f123f2c00581e0a24b021c20e874ca247006c0e7512189ea135a88fc04b0139447602681d4a2370e3c88cd05900d5345602b8d151e8a04b288bc261065a0c1a88ac63d03a9444e2a885d48e6709841968732a2234164034510f807e0272886c51f221711bc268454189963bda29dc5410cda14ea884c0eb1e4301147905107830a3f52882c46f09e2143c26850c58bce4312881c15d02c20404268471184521c42880c0ef053143fe01d806aa0fb156483e45938b2618c21acc35b06b218c287ec74b0719419e042826705b2419a87dcf8d03c143e68308380a1ef109c1d150f588c212d2879c1a521424082878c0ef053543be1de83a286770cec33e50ed8d2a145c34750eb8bd2176a874c6050d15439e07590ad808242b27c5c265035202147c550e58daa04aa871c2770531438686a85d8a1bf1a5c34650dd89f619f286dc2a905e1436619a82750535435e0c78f2ea1ab1834869c5510bb543462f58256a19f01441c050cd8af20e8a865d061070943260f08013071d430621b90c0a18f097c2be85f89e5f0a0c79750c58a96176a861c6d703c5430634490aea17f0a8416d4f2981da3ca285ec03103a942ee39c832e88ab109c22a50b98af2170a85bc3370cf942d61a78380a1631d3436786b30e9642c2859c3b500dd42c6035800707193fe67fc8fd4a15f0a0c30650ad828a3e8a855c023039d15c62b881d6a15340bc03750a79e66075a852c43521470d3c1d150a18d663e940ef509f80863e8a84ec28304a710d4066424f84a619e4127509b839e06c42ed5099869e0ef41c250978bd219f284acf370ac9424e2b98384a123101c04e508f81fa18c2846c57303a1422e1a78384a11317ac12a46ff810a08a40d386fe8e2309740d38711041d41861aa905f86a618c282bc0671f1e3e9a828c6931e4d40f634a85170d1540de033902f8d6640a63688fd4a04f1bd47a1812ca0373f648275019826e3e9a397cfc30e5d405e36a812c9fc303dc09646ff84ba1bfa7d7c0811f5d076602c81d88d4f016435346878cba1a1a7edc26d1fc13cfe0308f3e9fa7021c8144fcd8832415a351c05b0d453d061ab8f408de70164379420d810a08327dfc415202d3e0613090189e8f021c8284f01884640ba77ec05b1fb5345620d8fbe8f9f19747e647cb8cba3bf23e4c5a31a2904960bc81248f8f018483047c380c2417a093c179024d1f060bc901a8f7b104c81b47bb810240f23d9c6611fa51ea602681ce8f4b19747c047a3876a3d1a035c05500d5019e02a806680db0154036406980aa01a2037c05500dd12f632f84bc8973197c25c44b58cbe12d22b1c6350ac5159631a856483bf01640ef409581020252107c085041d055e04181568723016c1c8438f80b60e3a1ebc08707ad0e3602d838c872b016c1ca439380b60e4a0f2c05903c9078602c81e083c701640f1412d80ae04b2094c057025104ae02b812a87ab021c1ea43d9810e0f6215bc639056d0ad631c82b4857318e415c44818c6e1202242c6370909120e31b848288ff18dc23f42b38c720aca109c08504250f6e04383da8c9b18cc32646838cba1a0a16dc66105b512ee32f84ba896f197c25b47a18cbe3c02170c66105c10b7e33082de85bb198416e46518c66194223ec63708f91a1632e86848423021410845678c6a159a2afc6350abd158631a85608f3f1ecc3d447938f661e4a3c7c7c30f811d4e3e187528e0f1f0c38346e18f861b823a6c7bb204d1a863dd86a08e7f1eec3a6473d8e7e1cf2395c73f0e551c8639f87208e1b1cfc38646e58e7e1b923c6c78f0f191dee3c7877a8ed71e3c3b547578f1e1d5a371c78f0dc51e6e3d2879a8eab1e943aa47958f4a1e52311c7cf0c451cde39b87a28f0f1cdc3c347738e6e1dca3b1c7370ec51e163c287a08ddb1e1437647838f3e1e0a3b8c79f0ee11bae3cf86ea802b1ef400a46678f96199a3e2c7c90ccd1f063e086668f4f1f1c33346a58f8a199a311c7a70c45005635280148d431a8400a508785b206041338306a09f01648274fa781ee015c7d3508581ca00fc7d14fe78c723f9a3c5c08d0f153d660468f58a107014479043eb811e0faa04fc089013d15de31e857683db017c0f64225811a0892785c08d1e15195631d8654891718fc24543a380c20e8a03bc05d00ed01f602e807c813b022404e409b8112026a03cc05d00f1196631d86589def022c77b415f8116057a0aec08b02b9058e0458162a103010c7914fbb81da3eea83fc6950cf91bfe37f820ea0fb155c019507b880e115a83cc71d0e171e943854fcf81b63f3a83bc5f104a141d613080df065a0a2280fc5291f0f11bc26b47ab9f7a1cd63c28734868f09ac02c8181203e0d1c7c343418cda19ec1a046f384d6060416c8f8706160d1e37987ab0e610cfe1a3866f067d3d560218f54824b03d4098812480eb017c075807504e641ba839c25720e3039c14d506f859a0a6a836c02f070d41ae1e18492a0d306ac0ea46cb873a124a057c0af0d961e7c3c18508a0cf1c041094f11808a3c42832c05d008601e2831c6cb015d41861e28078a0bf03bc21380cca0bb03bc21480cc9f5f3ebc04a505b84ee0a6a7cac055015e01547ca50598e821aca82bc055010e)) (q (ReplayFast.packedGroup 6 0x50c09c813f251a3252942d28f252604dc4048e1b03f24a1470f5293a51e030c059805d1a3a4a144048d2303ee0a6c6805287a516030c02e8017004607546cb928725224a4c68e880903de43c4680529383e22022948c05d1be604dc66c52878166365c00b802303aa030c02e8021250e4a44944811f05364a4c64c8135195d4a4e0fa81411b654a1e9449286a523030c059805d0042005c0f881ef2512047c14d8cb3026a32726cbc01700424a3c9468d96a51f017c02e8ceb026e37ea946d289023d4a1606280b32509365e02f805d251a32c40a08d96a51b017c02e813b026a326a945c2cf25014a2603088b988ce124a45bc8b70942127445c48b7918e129c45b52879032127440952858b76116a75bd0f11d6d4a0e2a8859ea503466c93fc0c501820184793869324fb14a493dc46f092549e60988cb4a4ef04dc09e8d98a04f409c0f248099032067c4044d0383de340a93ac8b90fda067c44d527383ee333a938c0c301660a6a937c30f24db0bd41a25223a442488a935cdc9193a07e46dd5269a3ae3d3a933c31f24cb0aa4165526380be01746708e7503f6392a930c1f503e2395292fc5490b3d49760fa8ea0a4b7005c01181d4a4b3160c67e5257818a02cc22d525580be0c5416452538d721d1c1d5838d000e01a22e9c5d10ba6166a88bc17b222d3c4e1ac8f12a4a33e3c095524f8d460782926c1a5249709b40f05249807e039403b52479e760e8a922c4350745490e2a885dca48316448d8523f84f2090414c523d880248ee1a883ea8997132c0b24fe182fe3f8291cc057030e1b3291bc0fb003a046291ac26503c948ce0c2812c87bb13d41ee910c9607039403c49018c8640f44808b0324630c7c8764b038bfe2c0a480d0ed207a0a0c321922f064e47d45e8922d05fa145c34a861502a60b7439387690a7a190c47e89010c2613dc5dd847d093e14ec2258b70a45f17fc81e522da3ee48ac8fac46f23e948ae27184ed174d45fe17a917ea44f489c914c109022625f2913c93d02162a7a912c05d028d488e3f781130fc94886085810910b5487e02f81ed0052033290ec7af0f22157a90dc2f50cf94866321864aa42f119c318520d8bc248327a4c69d1e9148562df8654a427187c15b51db8c2618548ed5211862a473a907c46f09a20e2424b520d8b5a157a905c6410c953d662a590c51eb217528b8c57700a245c2904c54b042e175a903c4dd0a0212d2902c36306ea00ca836c01b20d9480e2f181c3050e08e204fc04b013d4806047808d21a51c6e31c871aa3ff1a6c32a51fd8a920e742cf51fb8d4a3d7c15950fba1f601aa8fcc1c30acd3e7e1a68f9ea3ef119c8fac517092147ce2268542a3e31dac23e51ef8be61a128f6cda702d234ca8f5c7af0e323d3a7fccff9034147a615a91e78e421ee47b251e58112023412a824f0bde47128f1c56123c31e5438e51df82d234aa38dc71b1fcd47763d7886f8e323f9a40ec86f0382071c40e486f900a070c4374d539aa605a46a98089011a059c697514989ca18cc24d87c50d4a1dac8a451d588c211fa3f8c08f011613cc8ea47e7a3ba1f9c08987f0a3bb042c084885ea3b711fc8ecc2b523af1c843b651d588d2135a8e9c029039d474601b8066a39f1a5c34751cd8536093a8e5c2f90112006404680291e96445412b4da58f4e1e542af4d53811202340458d5302da36928e4c255017a02c414d51c78a9218c28e2c019005207528e1c6610f1d46de2d788269aaf022404591b71aad36a63908da8a383145c29e51bf85423cd28dec501096d46ee01b8069200a1eea6adc16d02ce356a8dcd16f08f936a63dc864c9aaf36a40b68d56a36f059c0b48d349b97372c71b816b1af546d613c81b303d906ee13991b0837306e40dd8630a367021412e86cca36306ac0f646a180b2069435050ef869e43ba8d7c08708361d328d6c26b03123f2a8d5c13b0255142e296850aa353062c173815ca34f109c22b51a584e208ec8d1c1ad04491f363e687aca34309ec066808b05e14446888838ca33f34f409d8d26a33b17742f483eaa337018424a5199886a1a2a88cd1190725465e026811e84f7023413d80cca32b17a42eb51939e1e34e28c8c0f501ee34a28c7c0571f2d1c0e38190009fef01447fb518d80a200ca8c5c6950d15462614982f90be2025c12a518784ba069c114820ea30b10842bd838ea307032c05c81ed003a01e21c4c42d07113ede0bc8fb702554606173878a853b139429a87890ece121214bc29d016e0a5a39dcf5f0e7545fe18682a905d545f6560917b937e16bc55b51798a8e15828bbc69b0cf9048e07c815c823b048c00d811ca2eb16ec32a4f5984fa3d62169c69b05a63c9a1c4c35707450dfe1bf801f071145ce025840122e30d441c0516f8ed61f128b6c4f308d2122a8b5c61f0abd45a63b387910abe187423e516789d60fd28b2c2ff05bd458e27a86410a960f9426885d50be613fc341516189ee457e233848aa20b0f94882515d8e4e456e7af8f4ea2b308747a651578a9617528aac2fd05d9454e27a83e509a145462a78032a29f140425c514d8c823d928a5c27b065145263d8847f0c263d928a3c54f0a9a00ca8a2c46909a1450e23784d2a2830bdc33e512989be44a289fc11302e544f639186dea27708742eb51398cce183c7b251378f7e0a8439182e0a26b) (ReplayFast.packedGroup 6 0x3a62231c17901ea04f406c80531f2d102e0b3813d01b20184059805f00a6005c61a84631c4e38cc6f4809d02f21024200840b1c7a0cf404384111c5e3f3c12f8f82997f0e9406280c3018202cc0308cc702f205dc0bd817d1c0a37a47068e17197e4a4c19882e30652144c22d4cbf9cda32fa663c3a5018a02cc663845a9ad707c472c4cc79afe331c7368cb9053a1ba435b8d6a9aeb005c8554d6b827a030c06080b300c2017c010816d08c635ac0ae8fcf05ea0bdc6ba4d7f8a5632e414e813d01b2030c06080b300c200840d0816d0656331c231815d1cda0bdc1718d7f065a35d614a8d749cdb0a74663816d074a37540308c110a6e466a663c0b3002e424265cc06100ba0a7468b92a9093201740308cb9026a04140608021028e059c3fb8cc71cda1252954c05d00c2041406080212552059c0af8cc6a55301848b6849509fe143c3f688c7918e12944674ee3804a005c27b8ee2a54f08c404a52a58ece120219ed27106770cf419d46a98d521112951c33524e11abe3578650a54318ac24b529f8e420ae214ec29d253713fc8cd52998c9a3dc415a528581b607d412f874d231e1acc0018066a4c71a7429e4e8f80c23a3c93183af07563b12931cebf076a3af292bc06100ba3bcc3e49257074e347a779c3af1de5495e030805d0f92348a779c3ab07623bca8f3c1a903b1159e8f085669f6309947d84dd5818a02cc6ea50f383e243ca29cc69d01860eac1d78eb70a7249c47594eb79d6e3bc2414c539105147563e68feaa07f008400b81189dc713e41c04e8f80c201746828d09074e341a736c50f02bd377609c817903410a766ee829c9bc317fc3464ddda512008400b81209baf009400b863f0c7a0e126eac40508ad374e26f91d49b7f479c7a74db783e2398a40cc8191cd936ae30a82b4994b018402f8e8f250a3a32651cca3076a0edc7734ca39dc60ee4772429d853a018402e8ca3194a374c1da8dd4994b018414e8dd7074a32fc0308025002e458428783812526101c6d581691a6d0a7665283b1075e378c652829d074a377492b83ab1b7e219c6db4dbf80be36fc40cc1f1103137761d28ca5075e0eac6f091610a1e377401280170702101c9498ca99a7a05a46d74ca580ba32a481f87ed194e0e9c9318ca4a07f0a7402e8ca9244a017481f83a7194a498c3fb84ab11d5498e02e83a5004a005c28791610702101c9499274a07f01746534ecd8e8e3f1c7a18fcb087b00247ea429d8a560a741d280c50166116c21e4d038a9215da677c62b092520466818cee887b10f43f6805d207e347214ec8110b4610f476683af053a42e632887b70f1a13a429a509384d61bda414c7c11c350a7676683af10220a7421e83a50fda0314059805f0046116c74990931cda07c441450938ae64472766c7ed207e10f41d28ecca07f129424c9289119d3b3606280b300c240fa408c43d074a0314059806110223b341dc903f88b63b8a766c3a5018a02cc030845b1dc920461d783b1087a0e9406280b308b63bca14ec43d074a0314059829d10220ec422d8dde9cd71c6415c4811887a0e9406280b300c2204214ec43d074a03140598061053a204622d8dd288bb13ec8af429d887a0e941d79257053a11743f685c488bb017c6df85a30fda0ddc2b98db703e220a4408865109ce117214ec3af074a495c02f8dbf11b236dc0f8829c9ab335641dc83af1d81356675f83b11d9932fe1d2925691b3009400b909290274984931429d853a204a433c57324b5118e0b681671ab110f623183b510ce10f23eec1371b391196320868288830f942ea443d88c60edc1da843d08820e940308025002e3b9c2329289070911960308e1502f2017c74785731cd6494481044638a6610f402e80611a2d10f621e84410fda0e9c1d483ab120e19443d787ad0ece3be494c929b11961394242847d0c261194231846111b21f7409890b90ff11f763ee805f00ba014c65f8cb10a4224347b5868302f609ac81f529d8d560e5285cc12f074a05e47ea86db0e9642e41ca529b887e230c94c87ed074a0ddc2e2529987520e9c1d5805d1a454a5e17f8f72a52b0d341ea4f9982fe3e62949c0c10042057a948c7af251b1c641595281838a3f9a8f5d1eb0ca149fe640927598fa325e0b48c96990305b40b38c80a237004c002911aa3f3178c8fc4d978d661d041c64d218bde3d2a42dc1d5101317bc33e47ed8cae216c6908d970fda4a0421d806100ba202493f83cf24e949fe3fc801700464a3c0f8929103aa16ec93a4d219b2e216c3f680c30166017c02e801700463484675927d0d26195432b92750b760a6c68081d519b207bc404c8090fbd365e42d87ed2502365c3fc805d197a008400b8131251a329a6cbc7f910cf01841d581371c29216e8cd82d124fd1fb64118657250210ec030805d002e008c43387ed10b60f3c94a85bb03aa4a4c6cb85330fed219e02e82d10299216e3f28867093a4a2442d52958876018402e83cf0b7623c2949c1c50166030c14d805d2526333c6f88e5502760b443fc529380ba07d46688caf05a204e43fc4e4d9c9a07ec73b528580c2017c02e83a7076a3392940d28105a24a12945c06109254a1e0f781f11a0122de8f082b28fdb1fb494488b6a50b4a143fc47ed8fee1fb494484990fdd49f606280c100c249f2942d28b00ba008400b9287250a))) (q (q (ReplayFast.packedGroup 6 0x4b2e349868e9137014c44d52c982a644c2963c0ed00f14b1631d86990cf94b0e2388032a5830c7c34852bf8d2e1a2a95ec11318594aee7b390bea57319848dfc639237d30b67a78f711fd51f4e61687d2a56f11cc01952b58936127c5b352b39eca458e3d787190ece458a948d2910ca1473e18791cea46b197491a4dab8f1e1a943d78f5f1b561932958c113057145be8b78482a55f0c7416252ad9cd61eba955c03305621f2623986308f471f243d152a988e6040a953c50123a94a8e02881d4a25b1904896529b8216193a949c01f03a9495e24d8484a2ef18ec8bb5253a2623d9c7f3524f8f9a3d92616c7b11fd5309e0898bc0983f309c60f86811859492e3198637154548d63c787af1fd53ede02b8fb6a42f19743c787af24152dbe24c849b16dd48263d7864aa383065c4ad51ad822612148eb82b8a33b06745a3516388fe455e31082b4a26f198489b514f8cba190489751119fde1942887c49909362a1a85cc5e922c5419e0c090669adb03746b6429d8b4a0a72855c0dd24a542462378490a0f7038c147504180b246b2285c4150a1534560c38d14a047099c8114fcd81ba3f326bfc0891afd231e2f588c69ff300f49534f598cf23d627e7c63f242d3efe07791a69f2f1a548e04f8189ba453a106c26704193d1e0708fbe9e5f037c7c04f0b88323d1a780c1891e013bf61348efc8f9718cc3e54cbf80a232fa61ac18d18693bd60c687ec90cf039c4334ef38bd64822778c0e90139049602b81248f8f03ac3e347bb81a21eea734c6971cd13bb62f391568997063426548798b1621e2771c6930ca93b7e34c8f26960700fc5814541831a150275bc6930d193abe13c8f0a9d5b19ac3454eab8b06382274dc083010a44c274cc4371d2b09f40664e8f8cba197c4704e8d838e08da737c2a9058539b6187868c9cd30c543464e4d8b4e070c2f191789c7f169c0e185e31c7b08148bc87910df538ce016801b03a91b263648001001a4442717c02d05e63ddc237815e9c4f152c2f385769c3746742eb4e17826e424a70ac62f058d384e0218fe29c1b08a483a4e09a236493a702c1a9246937ee2378521091d37a629091429baf1a543474dd5809a04826c6c4f70915361e2718978994715242cd47c999461f226c2c0eb05351e8e6518d1f0f46348a651cef31945132e08084ca9aff01740728f2e9adb0ed429984469ad71b5c0954d59834a09ac0ef4d1b81ca443a65fc23b0ae606b40e94cbb88d2134a091c18d024532e63189061196b15540194ca58b1a4912640c101099e059263fce4d03ea35aa61ac42f099a14a2475c5e90aae0f8c2ea48d9803e0462463c21d04a121e6312862b1eee09cc0f64867847e012c04d4829808a0f2c03b47df8bc2157a14ec6430a8e4874326424b8b06492a029c05f00a6092c14e8829075e37ec1d2805d0756386c65c8e0103ea04140a3813d0fbd20a602e83a5197a0e9c65d8c3502da31fa40cc4df08c211f2231c4df08c2118a3fbc6831df63d923f9c10522c11fb6266815e8fb305e43ec476582f23fe229cc081010e35b2231c76708f9014e1d287ed0496014c1d583af08c63b8c02f8e9325363bc42a1824b07560ebc414853888c71fb414e80530266092c1d780f5020a01740a3929b08c6458428787ef0fe6118426f847d0eca3d840b384b68d4305b40b38d5c88c70e9414e810508c630d4771926304960ec41d5829d00720ebc061805f1dea3a546c68eed1d6e02041a68fcf0d661a844338e6e8fdb4a6c3fb8053053a04cc082805d0fda051c3ff4813a5361fb23fbc3a5018a02cc22d805304960ec41d583af074a018492b849509fe4a2485c805f1d26236440c4053853a041402987f7074a009400b881325120e023fbc7f7053a0e9477188c710f2233e34c854290f304148b088cf022621e2463c05300ba0a7409a8105093e45840a387ee8fef0a743fb80529027018424a845d09fe1fb44638499093e23aa3fbc135020a0e94030805d028e125427f87f70a1e30d494988128fef1fdc3f684a50ffd204e02e8c8080a70a741258105074a01740298413083234742318d1a80a7329402e829d020a051c02988128fb3037c8c740538fb205e402e80f5074a014c65a8f9701c2034c68e8c35192132d602f805d19d6097c1358d012546344a652c1310539322e31782ca90270a7402e8813191604cc09a8d089917092c02e8cb5075e3822409ce8f053a017440983a5186a05b46454c35818a02cc83d481381b2092c1d883ab00be30d44098e831d9240844338e6290270a7401c8c3500ce0e946528cb910ce204a65ccdd51bae031406180b321e2115c22d829908063d22652c0611ab130d635986d1053a092c1d78053024a3822381c1871fa9118e012801707f23c3c8b68380881709246ba424b997e32e414e813d01b20304059806100be008400b816d02ce102c7468e131b0a38fc0bc809b02ba089c16b8463049608fc7348e9b20420694132870288c70184709805f1d1a3abc61a9040881732e403083b51c2a32fc652829d1972102c1da816d00c2118c6c34cc789ea1032231c0c10042057c65f8cb9053a02cc00b809d013617c42318e8f09ea0e946eb833c88c7118c059801708020272231cc3502f20ed409e80d900c2331c23184111dbd331e04390411d5930d6030802104be09ac1328eab2352) (ReplayFast.packedGroup 6 0x197c3308af89ed718547b55411841642fa41cc08b011a0bc23f1c7e31002019441c5217811e485aa07c18f05d9503617f82dca81702c405e8294a8134a149c65407a03e13529f4c0cb27d1501613882770bad500e1388224a7bf152c2bb805127bd4fa605c8294a73706bc9cd5123805a448a90bc35100652b6e90b8adb093e2baa90bc49b27d132f631992168fbb32f43ee8ca6a8033f54004874ca7ff126c4a54cbd826204f465e435d86ba0faa9fecd091d4a07d474253fb8be6175a925c63924954fe616382c527ef09fc0f653f5865a38c29f9c43307454c1e1f48eec9b9f021c20e9306826704cc6e753f1a50a18c29f7c03900d149862f2823899f333e466892611c954fb60e093eb850e08d29f4c4a515b14f9e0e08fe6a7cb063c24a53e3816e02d419453e187520edc68253df8a96176c8058576a50b0aac94253d180be030c9e84cf9a7be33e2942c2ad00652036029880c9df70a040f649659df625942548b549df7128c24d896696d3190477d47f78c821fda5adc059250925ae5b4896b16b62eba9efc1fb03de3382753cd0b1d4e07d474453d3a40a383e23993d296f313fc3e94b5d96f2383c5ae53dd8922125423883a2a26f2bc47f38aa4858718bc1614b158c7244da585cb0b162a2ca424c8b3c96172c2c24f849b161d2de65bc8bc509322f9a707c49f09362daa099c1331c1d4f6e17f82da826704cc6894cf99cea498467c46c980b61b229ecc04f023d423e07d908ea3c7478c73a81f919f14f5e7f382ff25754f568ee8feaa7a70ab431853d181820ca416453cf893e2a92559c64d1fd62aca8f1c1f7040233823e9c7d308c928c651984a1125924a60e391e2924b24a424f84a3124924a651884ab1251159e2b382b2a79b169455e5359838e4d629e5c2d5058d4f0e9e18a3aa79316b42d789dea78f19045ea53c5861e43b29e1c1c313d94f0652f81c715814b9628b92e4a77f1c1c11b53a1a74208e29dec6991ee911262278449019932d624d8bb4916f22dc2b045538aa632d29ddc621096d455623087af0f5a1ddc77c9155096d4ee624d8aa0a49f190492750a780a2429a9dbc3d109694ed62379120a76718b42cd53b19ec24df29d7c5250d154eb6254897ea75716942d78a02a3af475c2415393a7261c5a9d4c9e709c227ea988c1c726214e9e2d18654a6234c4450f53a58c261e829d1c2d11e4d4e8638687989227070c489539f8a4a0e6424a425380c2094a9cec5a31dc53fd67fa8490a73701440e753998b763b8a77dcf651df61a125adc4a716b54e5e13e90dea72b014c45d514f8c66453a9c9cf61096d4e461688658a5df0a7c977538f857e0baa9c6c46f0c614e2e2a49384a7130e741e7531989464c629c3c2cd05894e161ce859aa70712dc9c0c4ff0d1d4dfe2528b58a6fb11843d0537b803a00c41c051c78c7a471a8dec46123792da65b4896aa6f3126c24f84a312cd443e40c8aa896d312742508b6896bb2ec42528b5c96172c2c5924ab38c862afa543c287065d2a0e5e68461175d2a065408a87156612645514a819506443c2528a8095072a0c24f8a9c96171294585496b932225ac24c8980a4af139492b5377a6da0baa9bac6330f1d4dce4df85b315094dc63199110a6df022c04682ee9db314bc2998ed89db73b5c2988edaa6db0abc15880329e6b18e479a536b861e0d0a89cc7b922714da617585cf0c614d9e32091e8a6cb0dac22d53638b6a19629b0c29f05654d7e0e082b2a6bb0aa418f82eca6b70aa418f82eaa63b197c98e53599fd64d5e78487af0c3e4a3245bc615116d4d569568650a6a704148af5351a3c245e214ec5e305394b4e0e092d2a69f071c0e289aca69b1554318534b838e07144d9534989d2138c5e653438c564d0a98bd31701f20bc29a3c4e909c62a9a897c633225d4d1621f853493ab16b44ea534383d2168289ac63322694d0631682eaa5a71904969533f85523f3a99ed16d06a2013c1c1533b9eca06fc95642198432095a5cec6410c862e7299cc1c11401478e8f182b8a66f0aa418d82eaa66b13bc2748b90a66313a49985333820a45b2998c4ef17194cbe27484ef151d4cb62778a90a2ab3dcc0a89154a657138c2748ba28d5b1ab4326532985520bca8f8c5e30f1d1e5e8f88796a64f19ec0af82f0934b071c0e289a4a64b137c2758b88a647137c2758a8ca293044c8a453218e424c6a98fc05107094c7623091b8a63718541595319821a4aca98bc2a905e24b7c0af530389da4c0a98ac10b128547ee31c91faa62707044fa51d9a3b21212988c1c513694c3e27587a6a2a315dc1bd91509edf0bf47b7530da3c20ae2970c65d0c824b82985c2a9058d4c262678630a37318dc8dc530781ea1f62975c64325d54c1624d92e0a53f4a7c3335303a5fa2f72980c2f505520c3417652ff9e0e08da97ec49b25f7044c95952f989da13a42778b7ca5ef012404e52f589de2c5a979c49b2567476c95952f188de125a7b8cf710c954bbe0df82b2a5db11dc0ad84d2a5d7169432652e98e3e1c843b586670c32120a973c5e105394b9618f868ea5c7044c8abd15709054b8631c912ea1b7057c86d52df85524b7618e82eaa5b73d3496cc2eb0316057a96bcf370ac14b560ce819513194b4e9568f64a5a3045408152cf87f214ea895c7270c8244aa8bbc2f922ed4b3631986351571)) (q (ReplayFast.packedGroup 6 0xeaca7e8c70aa2b0eac6385513a79a2ada946d28d0c3e158aa88c3990925543e06e80db18c54d3e03486b30da204a299cc5c518d52ab62098392943326f455681c3143142f602890bd070929369a793391499543630f82b2aa1318f431d85bca0d70f042e24c2faa1204140a386730cd2189c6178f150a8641aca78c3bf092541ae31d863f02262a02617d50f185e543429994f10c4e124c8358b03188a5442835c3c5078631d2622c63d0c761712617d509025e53c48358c49185e049436d87732a260e941e684ad0a663112835d509025e53c43139517074a545461981250db61dcc256853320d631d2a8ac63d008607540d681d12a2a53d2a8bc63d008607540d681d10cea19c4581908104a91dbe3a0876eaa2b19d433883c50f8e2c0c12a5513960605b4606550f8ce619a42a1852b29e218f431d950f16061714a88c16d1829543ea84812f29e20e941e684ad0ede1b440928c32aa1304fca84550d8c7a18fc5d589f3038a2a72a85c0451f45542649f863f022625fa82cd05928b53fbe7f792eaa9bf178ca6f5507843a45faa7ec05129f954160d2950384be07825aac11316a954062008386a9ef0f3ca7b8bdb880e447a55cc63d0c762ae25dbc5190a792dbe5db8b6f17b553fe24f94fe96af2d8c5b78b56a9ff12945d554fd8c7a18fc84554fb8936128c4c754f1a9e218f431d811322f953e636594ae9573044c55c54f781d203941e754f58c4e124aa79c63d0c7652baa78c63d0c7e53c45da863b0c7e16bc5e054f18c7e27da7c2c0e31f0953be2ce85a1073a1712a76c5eb29d715442eb54e9838a4f529b4c2e90a824da2a73c5ff0bad53962768f34a9c74484a70c12309a1537e0e388b6a41345a490454dd8c620b042d054db82a61ecaa6cc04f22bd535e0e288b6a9ab17fc73454d38bde15daa0fd41f00655346293868ea99f10dc2179112a81f0634a074e7b8bfe1672728c46f06b92046728881119b5394672881f503e2397a728ce5103f639eaa66c2a30569407670081fb20394b4623482a902b64b429acc6410bc64d62a65c469290553262808464a98f13c40af54c58cee19ec12a54c388ce1242a60c04f22c14c2698482f085df17ac10e82ef05d618b407f8ef50bb53d4611880d51ea152fe07c80fd09a535560b68d549aa305b40b38d50a97b09ac0f14e2d810a020c7164eab88423aaaa5dc0d100d54e960bd80e10d9d1a0e2808ef91ec24e9434154b98d2e4dac34754b78c6e13b43c754b59a5a368e0b48da29aab059c6aa54afa96252bc50749c1941227040e389b2a96707040e18ab8a96352c450385a5141952c62d585af17d152be5f685a717e152462d88bec909f23dc42781c710f5380601d94909be708040374cb39966050c09b8e00996752bc6594caf995e050c6f954af82723402a56c3ed070532be66c8139195d50e60fa9438a9573ddc0f654a9859a0532a53cf3322395296301821f0bad528e0dc8224a207062c1739102a94310bc91d549f875e0ec46f1549d8366163c0f6549b8a1203cca4cc4b102bd0a26115825d0511525e0dc878aa03b407414454958c8e1712656ccad199204dc6f554938a923c5a6f3c17b1bcd52460fd8066a91f00dc0344cad828604e4656548d816a032422b548b89ee150a76dc01b1db552260c6815ca90f3d9c16e50238ada51f27c2c2631f0a408a37fcd311a561bfc6974edb805e0e0a76ccf150a85264e76c8eda83b303ac7c94013801a004c0ec496193262cfc0cb8960932706740ca8992a90b09dc81c8f1ca8af179ca2b45878b4a161aa41c3e522414d5e278851309a522de9ab8611116d4d5e9ab864ca903044ca3fc4ed256551f602881d6a8f70f442f9947984161762a3bc68b0a4251d621783eaa8e718bc24854718be61e92a37c313067d51b623790b8a8d711cc24954698c6613bc91a51118c6613bc888546780a2485aa32c6990ca9518e7b184b6a06301548185461811a02241278800a8bf1644877545d811a09e4066545b88320d341c65459830e04b21fec0e9084a0ff404e801f07d5515e2a585d6997713cc65d4df3826e37caa2ac2fd2701514e06d806aa8a3154489d544f89ca4bca9b3c2a126cd3da67b48f4ea89b0f442ea544b85420b72a15c4a928553f5e7eb8068a8931c9416e54478182008490d815c9e6f3cdc3ef4dfb80c237eaa22c4ed0909510e33082a10c45510667085831a0944ce17b9132a27717ac89d543f859650f63178492a157166477d507b882642aa811c26320f506060c09022a4171a5c905532b89da4caa6bfc18f1afd231e17b88c69ff303547fc4fbf87823efa8a1c4f12285505e2f7941695f3197457c52cd8c724b32a1dc69927453e461378f909c5f0abc717473382f61cca766c0571d993f167e281e2a8731bd435c8067000a0782a1bc0831f3150d60218f6ca3e318d48f8543385260a44066543189c21a92305c60b0d1950be0898f4ea85b013c1c0542b821247a29b5c319062e0332905c2f526d51f363e6920aa853011403d54278bae3abc2d054259992388c71c8e291bd607c484954238116023c26b542189264fcc248541fa50a1f22a0ec491283718bc162531d89be4c72a0cc18f0651505e2a781cb0aed4c8e7388d2303e23a5a8a1c50f228549e69918a9b09c22a2a93bd27724f2327aa0ac2a12819504e287853c95f3) (q (ReplayFast.packedGroup 6 0x1f28efc0dd00d546ee0718446a36f0e9c69e515d9cb634b4071879d1f8e1e14210805b205615e48da91b11a5e09fc8d990fb9a6a42ee0c28d26a0570eac21083929fdb0afc6994f9f869a34dc1df88449e9b02148f34ea783ee07bc0fa8d411a5631f472d8fbb1a75396e2c1842101c634f466183a71cb335143ae4e5781c609b40fa8e5387563aaa724c0df02fa3662710c1791a4d36662be81f704be366400581e10df21cdc2fc4d9984be01646a486cc923715f46cc891a9b8734fc6d0c1871a4d3666000800b21f5358604384110d893556693919f0ded354e131857b0752104c1c987491a931e142fc4d459f8e0e4a67dcc7d19ef0ebc69e4cf5a2ba512a679c3bd194925ae4b5896592ca4de425584a512f533c62f185e1147933b625184a91755339e6aa91ec99c712347bb4a63827e04e46cc45878a8e161a523cb2b167e126c5a5489994c6294c24d8a46845f0bdc44c422b845608bc1148d48845735141158df099bb2ca40898a7c99a722144c14cd1a50a0b12666c6d50249331631e90689987104c29983a7088d32ae00f83a2830302140c04ca99f860832647c1790255323606891ba990f012c31e863f190d32260278120990f0d44a80491b84da07e4362491581ba0ed4223902b00d124168da81bb04ad240e16a82c491ef463c76688f580220e32456c8ad1cce3a240f88d0a915b22b40fc81f319a122b672581ff19c122667a6818b05d5223e8f18ea6911b06342608160910b044c98a487190e2065c0ca89d890e3246c0ce89148fc714a43f180cc87ab49ac1ea8cab03ea370a408c0ff02b90f561ea81f719351e0640888850f0221c440888850f02333a445c9b7134a276a442c81103fa07fc0f98cde90e307dc66548578bca08da171c2e327c521160228078908303ac03e483987fe12fca50482f803a00c41c24077aa4a01da400c11329c91fa63508ca88fcf128c086947e80ef23d48db807712151f8e05f80bb011e022ca034077817e02f4047808d0b4601dc32a8ee30cd618342ec40778b464e4441780bb0b4601dc3f884671dc63fd203bc801016202f414d80768303099c8c740778032009c08d87e71aa6060401485a300ee073c3f491e487ab07e41008dba80ef006405880770112023412788410fc620e41ea48418112022c93a4181873a060241cc22f045636ca417c5a328ca242a415c2f51071207618a90ec900b17ac90046ab9ec612ea1fbc08f011a490a14ac09307ed06060c080bd0162242c400881d052a0a6c8f24295904e200405880bd052a07fc1008055011e022403f8019011a00a404581cf100a395472d8e211cb2358472981ed057e10641a683b101a215e46f88e57071e05fc13386aa903b19bc9d3480ba3be3682402c0bd016200640148295039e1e02400c5a323fd1e060fc820103fe39223bfc4191f3d1cbe7e3945a8d130aa441c465b811a022c1548f4c830354940c045b19fda3f9a286cc870a1a320c1148c888a1b08ac1178cce87ab02240468d2f1a5608a469841818302168c48580b100324e447d14181811a022c2868181063e4ca20c0c50d0b62323c32d857b0afe19fc05e808900320234014808b03da07546658cdd198a321467881a7045e0f5467181810e5e08321eac67f0d1232c41ea8cec8cb702f400c808d0052022c2d188ef1206223c8ff88ad03da207c0ea8871038a3f9c6618ccd19961c6416c81f7217514362d880bd0176168c286865b1206241444791ff065222b417f80bd003200a40f6881f03aa338c0f98cd28cb714342d88c8f0b4615fc32d85a7105602f405d802923fe0ca40f6882f100e202c671465b817a02ec01488f711f622348ff832911560bfc0f68ce28a1b16c464780bd00320234014808b05523d340eb850d0afe196c420881d03da332a32dcc8f0afe006401481d70b62169c05e802903da201440081c71995143600c8029011a022c1548f4d03ae45fc05e80b111de21c442281c703da207c14a927319950f560458cc502fe023c673834d083200ac00c84b30a1a1e043bf8fc70e9e0e341ea83a5295916c644288570b4616c4950859a8b63168c67992830b620afc05f80bd011e02342d190d50cd6196c48548858fe2023c015801901164ed41c3485799e6168c42b890a8b6333cc2d8890a91073f1c1c74857817e02eca3285288fd319bc32a45b18b4616c432d866b240116c6045808d2652168c8ff82d1191a2264405888d100e1fa444185b1110a4ef40cf888a9017006401481d5011a022c17f88ab10ae33d44054899803200a40ea808d011623ec44c882f10fe33d60e28cf6991b006401481d5011a02246468cf519a608bc9ce8cd3017a02c40fe829b19f54e7605e80b10536518267bccc305b23332679d39d1215321e6438ccd046233ca647c90b011202f40588019011a00a42d191ff03aa33548e68089191e023467b822f281620040fe8cfca2a317b48a8552f8b5e07149568feaaa5b13a42768aeaa24300bc23a912129121342a95c4e9164908fe17b823f04ea0bc40c580ccaa531994a6bc5af29ad549e27484e316590ac62a5802f043a0ac489d90c51e9a10c40ad83eaaa4b023404790c4aa47087417b88c72a43095c073809c85d30ba4318551f8a421a2aa8ec4e90f1d546e31e863f2132317aa8acc092a2a31d2a8cc431215d545e80287baa9fb) (ReplayFast.packedGroup 6 0x99435c8d2f20423e446954d599ab2349a7edc357194935668cf8175025601b4696826b02ea032406386d91e861cd47c48d5903e207d46958d31220243c411d832b1a5e0c2406c80850352381433f8fdb0af23c746a14d5980da34b40ba80c72126356482780db1a56464e6978d311f2308ec8804e1781b2385a396cd35233e1cb47c7806e9c2f467c8c98d39010e3e4469e806d1a5a07e470b8d3f077201bc35986b70da241043968d34a32701b469681f91f2205d48c983a51236350c4e6826523571744697491b83f209b448d5193819202d48724f9180da34b40fc8f90a1cb0fe422b50d18d663fde8cf806e9c2f01b46968175031e349c70b8d349f23029405689cd80da34b40ba8d548e5b05d40c589cd1a4d0e46131828e8147036c700406d814601b469b859b1f2101b603680c7240207b403a85971a6234cc6a18263072205d460582bf057a34d4318832d1e5e1c3c39683090d02123469f4f9180da350c69380751a62037c7c895309f2b16440f640a39a4e0e440ba80c718fa467c06c8d3d23563d0c35c806f00ce0ee41d7803b1a8234dc9208d2a80db0e44051806d0b3740dc69340a3816a0074051859b1f45028e63e8d27026e028a4e6d1911fa9166e0978d27072205d40a482bf1a6a166c900806d1a8601d41378d3101be0cb414790e50e25166e0a4812f1a4e323c36c8735092a0af415f8391139a06cc8da806d0aa23fdc2cd49cd831a34a469a8d2f05e60b64843819d0a3227321c8cd271f2a31f48cf83909f2b02d47fb8f94a06f04e469e4ff7816a3c827cacd4100ea34c40fe8d2b008641947d1812f1a7a0efc78a8d37295a34ea37fc4211a850e466938d33057e1bfa036c0c703da163c6a090ab1a6e15e40ba8d3d075a349c09586db1e861d2c35c83910726001c209806d1a76383678a8c7c814731f40ba81ab1a5600ec7fb80a31a6a062c693919101b240da051c1b31a5e0bf463e81ab1fee34ac01d80d900ce1aec38a8e0d1a623e546a080a31a4d3fde69581ff03f635047ca8d309f7b1b6c3a583928dff028c6a08c7d01b234d40638c0b0dfe34ac0fd8d311f2a350c1378f911a6e16440f691b51a5e338c0428d3f08463eda7cac0b5018e163c871829b236a0be48684f9182ea09bc2108ecd1f6e02140068d2f072a15e48da46ff81463504364c1ab1fed028e63e80d91a6a030405d8c0b0146350c37f8f9103fe34ac69981ab037654d415e85790b2a34dc31883b10d9234fc0c68d2920321b6c7a1874b0d7246340348477000e1ef41c78d3b0832464a7c8cc7d01b205d47c88d2b007651840334f918146350c63e80d91a6a54d469b83b10d9201bc69f86b3031a1b4480c8d288dff028c6a18c7d01b234d40ba80c9018e34c4130832d04021eac7de867f0e6a1c5488b907505ae089c757860d1a5e166416c8d370dfe34a4364818d1a7d028e63e80d91a6a05d40518f951a52063469f86811f221eac69855379c0234aa7c8cc7d01b23e54694818d1a7e34d406080bb18163e440ff8d2b1a6606ac36481bb057a34dc2cb8631020246327c8cd351a7e03640ba8fbd0e6a3e423d5c0d9065a08043d58308aa6b031c2cc91b08d9303640ba80b5018e0ec420f86c904c2099c6988d2f218f08ec14c4f95814631f48638d3708423e52863c1510322302c67180a318fa3e5420b841d1a7634e4a9a8357018201dc60580511e2e485c94285970f913e5607b808302ea3e52051cc7d014609a413782631a5e34d4698818b1a4e34a409b90c72a6b34ac01d81ff20ad431e18e91a4a13b018403b80cd04f6096c13f82751a5e34b469881a9213a078437c8737218d140e13681f9081e10cc213842d0bf634fc69d8d39076e03746b08503088d54ce03b95012a633fb469a550184c209bc6988d4301de10ac82354e5885e34fa03ac0eb008a3e8c03a8148a95b038464794a199861d8c36d506f81d641baa4ecf151a75430e861812aa3670e94851509d80ee15fc2be8d37213a350a6a4cd43082e038c2bc825b1a4e015c0c290271a5a09e46978d492365409e0c2805700163f2c7da8fd9001e0792005c0090016409a7f0c1e50dae3f8270dcd43019602dc20b8421084634ec69b8d3f073e0e742a88e1b0a1e116aa3fc32d0d9a1cd488b90871a4e0b5c6948137231e03cc0ae428b84ba08a414554619f1e405278fc4151e3d4ed603093b4a817165c31854079fda34b2a00c0731a7a04e448f53b5a76a0b9c2658c0b011a46a400d802f0aa24fc29dad3f3005e46a29d3c7471e8604aa9cec75d0eb21b54a005379878a16448c183a2a62b006404780b100ee34e46a08079079a34ec1e2872f1a6d4a8602e80eb01994a0e0bd82610e9949d669482d702b93e3604282671f95078e7c681e2a09b097c1328d31209a34ba8c6d061231949ce02f8c0b1c02019c695803503564184019472fa36e0384397875d198634f2935c25b04ba097c1318d2f1a5a52746a152439a6207ec0718263236a0a2c1148d2e836b06cc0d5824f1a76104c02d822701c2490c17c81b519530cd469941b5836634bc04281b5034600b469a82eb2176099c0ae86c7195234a2921c1b3035607641275201835634ac4d6801d23db0efc03c49ad836606fc05c80ed01d634c412783bf036634bc1148d3d1a7614cc0188c0b0746338c2c8853b1a8207f44d651e7879a))))) (q (q (q (ReplayFast.packedGroup 6 0x34cc06180b3081e302c8798d2b0532102c126833d0a6e0fec22c45cf9be601b42e7827720b937ce0008029003200ac04780771a72350420c8d370b1a0f0492346d780be1b5a2e7cc7d1a6237cc09b80a50156103c03680cd0f8234b48808d35065a1eac2e7852b0eca068469e860d00061ba42cc858f0d6e34dca4f88f48b9f0cb463e8df30156103c0368c0b0a5240dc69490150db21cd48438d2f0b9e4e34893c2bd1a6540de6059036a20331f43e09406a06f30d469c84191a6e166467181ec9be70a0436bc7c11a59004e2c18ea7224e004c1ca4001800251aa096d0351a7104a62138d3a800b03fc080940a8003349c81b80f30002103c219842d084e34fc69c8d3b030e021c0708fb48003006c09680051a7600049638c7c8003000469880df005e04b41d18579206e34f48cf81291e861ae4a1c8d2d0b2235041dc8df28003001469d802f025a0e8c010802700da000407787c31c2e1d1470d4005805e04b41d185791a4e40dc07086d71a7e34f44e68c7d232204a48cf83b51a621b647a191011f121ae46968069000a07924e6c1391399464669e903702521b647a1919f1f120ed435c9107202e34b236bc0e1005e04b41d1857908e6349c81b80f31816061c20a8fb50106002c6948d2d01fe502a096c3a5025a3d0c35c83bf18fa1b5c69691011a62467c883c0df1be6517c6a05101805a01b4000827322011b5e1df8c7d025a3d0c35c86d91f120e9481b90170dae34c405280008daf0e9481b86d703f20ef46a046d78dae01aa80bc1f51e161b5e00281de825b349c0bc812c8253349c079919f025104b669380f3025900066938057206e03cc017800104ee09cc13a82711a8634b469a8d2f030a021480b8fcb01c234ec36b83c11a8215f47028f8907861b6463e919f220d1b5e1d1857924661b5c70240019a4e40dc079802f0042009c0368c0b019a1f0c95080cf1a7631f409b81791faa463c7a1808300021ae4694806901fe04041d283b71e7e3502880cfdb1a8616640f650c3886610b469f84b31a71246e1dc8d3c8d8b1b1448d857920cf43bc6a0506380da07dc0fc8d31254231f281bd0372a620ab4605826f04ce350c69785cf0f913d160968f4528b5345668a8d26a09b165431850379a5a0994697826d1a86302c2e78e0ea04f09b46a1806d0856413239bc1b70366517c21685dc8a0715f413681f903c21be43b187370a053f962de94af1a813f6e20b8421083a34ec69b8d39011e1f0a3d5c67f02f2033c0588d31050201b4031813701e234cc15f8d352a020cb43d583091a821cc42c786b7236254da7ddc0f302ba464203ac1850d6e015c0708f8d1a5e1acc3a0800900221d3413582611a5a34c403a8c7d236a15e42cc87bd1a6d3e660c281371f22518407081dd83ba01a27c8c18500ae03840008007000600ec7ea8d2b0db61b540dd874b0af21ef469b85991a863d1e20b826f1f953c2e0fa94528a13142478d47c7886a01b413b92a1003201dc3e38d409d9b04e402c808702fa105429980e100da097c3678f99231e1e1ca4d8d288a1312c42844e1784ee3f92706c1ef03ee34ac7dd8d4091eb03640a180688bfb05f41d580e10842016c134808520c61b3c7a1874b1a4e23d4a2c43058af20e4a108c2730532089c2f9887908260e2c605842f087a34e481a87430e923f0c3a787851c1a385c69782691e163f342fe821105ae0c140aa8d351a52132ca6e4e1784e6089c2178d39206a1d0c7e18e0d0482533a706d1b503da34bc0d1872f84d2083a21ec579087a34b4139829b05320be448285ef0b7a0b3c699443d8e5e31f42bc841301c2016c03685831a8610dc13b8f1d218219fc69a843d0e8a0334697808b0352419c694443d84d6349c0c29271065604dc184873120261b5421e90628e5f01b498a872f1a7210bc82392a11a5a09dc2c18d429ad746d46964c8f9d9a0e324e6c34f08664fcc69e8d27139a34b42cc85911a86350403b8d59293a105c6474d5980da096c1318d58991f05e402b80e10a660ecc9ce8446939b349c24693f300ba302c78a8d3b139a03846478d410b1216346a1826d286e34a4022808b27e1323e4e68f151a7610cc03680770e06323c12d825f1ab34a846984c8fa7e615e469381790e5a34d40708f4d286e34bc9da8d28939b3c5469d8d2702f24fcc2bc80ad082e350c6528d410e06430a396cd6b29791c0e0f981f71a564204698406d8e0631f403683a5016a2112381c06d0e0634ec0eec3b51a7901b669e87031a7601b420a8d3f031e34d4693818d2322038429981390e5a1d92036c7031a7605d40368d350316063c69391911a7e40dc7ea86db0ec63d1a036c7031a7603840ee806d1a4d1cb605a80c706560cb414d8d3080db01b469687031a760384135902683bb15e46478d3703ba31f41df8c8f1a6e032485141dd939a01b4696826b03ba1cb24e6c579191e34dc0368d2d019243bc6a081f91399323e6938d3d0e0634ec07094a116b704e464747039c1a356469a818b1a4e46443818f43024d1c0e70b8d411ab234d40c78d3f233e062c06c83c70e0634dc7c88d29010601b4696805902ea1ae48108d2b16b6418a7c8c4230836350c7ed8d3896b701b469680c704ca097c8c947039ab234d40c58d29010603640c78d3f1a4e46448cf806d1a5a05d4063841f0e062d6c7cc8f431a62) (ReplayFast.packedGroup 6 0x16c2238f1f0ebe09743758d3103420cac9f4430b810a029c69b805b0016350406780eb01da34c469d825d045207f420986b0814f07846a1830b0e061e0c69580a71a5a26b477d40a783c2350c3e380a71a611e0e381800b1a8207846a187c71a620c2c05b91b11a5a07dc38181e11a860c2c21a834f07465004693470383c2350c3e38d310b3234b4053c30b01da34ec6938d3d0a66029a185c1e11a8610d40058d4100ee0174036830b01991bd67ec87131e5d0c2e0f08d43050634d413e8d2f0f8e34c40058d41050234b40fb8f2f20361c4a0f0c00b1a8201dc02e800103c215f42bd8d2d1a6e0c2c0058d4103c215ec69b857d1a5a15e437a80b7135a07b237ac00b1a8207842bc857b1a6e15f469683bf0de701e48c18caa83c30784a4e43db9a6234ac1e1c271218d0d1e14c82270e5d078669e81e11a6e002c6a083a901c2108472c8cc2860f539469c41e183c202e418381e1084e34ec2198d3f0a6214ec5ef4307873621120f0c00b1a8201dc02e800103c20c1c69881f703fa34b4185cd2b008606ac1a78032860f07840058d4100ee356402e806d01d61d1495090471a5e09d46968085035234d402c870302f60f0c69d81e501c23f647a341e18016350403b806d03c234b41838d3101d6411a183c1e11a5a3fb469a817b065a3c5469d84171a7620944108f8483c3002c6a080771ab20c1c69f817d061634d41a38d3101be07847974347860e34fc1858d350d0205f4211800b1a8201dc6ac805d00da03ac3a28d2f1f623d3437a80e10f0634ec1e1903b08b50c2e211800b1a8201dc0368e491a6209d495043079c42002c6a083071a62037c6938d99082e34ec69e83c31399078602c800b1a8201dc02e80010e261c3c7ec912503c2493469c81a31a560d5c0218032860f002c6a080771ab2017403680eb0e8a4a8469782751a6a3ec437a90130de21d3c075800100da0c1c1a386f307b60c2a1a3c32b1f621bc47e181a905fe40041138296860f00040368347060e0f6e69482d702ca12c42668d39083a3e7c1ed450984be104c1d4857f23761d747e38fd92191029e053817904be01640058d4101be0ecc78f8d3f077e2732053c17904be016406f800b1a82029c69e83b302724e748dd400b8016350c2848d37078a0d3c6524509a21234c49358f291a7603846938d3d001b104c0bc8139074e142400688f680174424698926b1e5234ec0708d2702f2015c20b800b1a6e34f409c939d1985142609c83a7191d002e8848d3124d6349c0bc83c51a663f746968509010e34e41c48579001514261e28d270a1234fc4e68d3c8a133ca469d80e1082e349c02b91091a6249ac0bc86cf0f0e34cc7ee8d2d0a621aa41f68ecd0a1234e2766d1091a623ca469d8d271d9a34f27eecc0b26f20af41ac4f29808a3ca27ddc43104ee4a827d0c5331a79323e0bc8c8e9f33104c21b8d3f236e14c48dd4e5b9a6e34b412f805b01c2103c72d8d43086210dc69c8d3f010e0d348db817d1f413e566a184311a7210dc69f91b7069a021c02d80e1081e06cc697825d1b423e82706cd3101be07b40d581b31a5634bc0fe871099c7201c69f841501c206ec695803b19c610d439b8d41076e07fc03586bd0ec6111c2968d3c8e6f1cdc7ca4ce39f3201b490f480780da10cc40382731f32487a403cd3d076a10cc6058d3119c6349c8cf91070d661b440f6827f0256061469a473180da3e6482342d99a660b646988267010a467c06c8e0d1a4e34ec7db80ef04e601b42078fdb208e37cc6a142d984ce082c0428e2101b2017c02a800100da0a1416c820103f63504695947f0356103c028921728be34e420c8d3685b3467c7108d3101be00040368fed1a6a0b643988d33057a349c9398fbb205d0b6669a8d2f011634a499482d9100d1cc68cf80df00020b5c15491170e621adc9394f9981de3aae69d8ea79a66383615f8d271f3234d26b5c25f0d6e3f6480b4d559a4e06146aa41e3884234f413180df075e078c6978085122e34b47538eaa922f34f41d782bf1a6a349c8cf818511ed078e13180df03c646d47538d2c901b0ebc69b842721dd1eae07785510196109414c911304821772205c03b04c6037c755806b1a5a1acc02f8fdd00da098c8c38eab1a5e517469641e3875e3aac6b540a5901a34f46a08579081603b463e80a51a6210ac3d58d2d03ea097c06f8143210e078c037480d881603b463e80a51a6235042158d330f5634b40fa880d1a7a050c1e385c305a2245a406d0871a791eae05b858f0c1a1eac693440b9a7a35040528d311c1a3c5463e80df0856050c843806f0d721bac1e380df085601b422d880f101a14ac06682831a6a05ec2054e0d885601b48808d2d03ea383463e51018502163c90f5087875e34dc2c690ee9c2f0d3c67940a59a8210ac60580ef04ee0f1c22b80a11a6603bc878833b0be20a62050c45709f2116a031d19f1a4e01dc06f8d3101c234ec03680630e5a1f0c69b83b1014a02849d385370726017c2bf8d2c8e5b31f4693919f01be34c41398d2d04ea34d40fc82771a8615f4050872c8a6f01b406780e11a7601dc06f8d311c2e350c3e180cd1a6e109429b834d1a7140de2f582588daf1d04a2d45cf82ca34a229bc3b12309102e19681a087f703bc70b433d98fa04dc2e786d71a62018469b84191a720294056805f1a5a)) (q (ReplayFast.packedGroup 6 0x487a050c0631a8204b421383c1014207847df412d80c63504096818904960f1c22b80a103c310140f0424b84a6018c6a08189025a092c183cd3905b30f1c872424b9a6e018c0c480a51a861084053834d04960e3c3a18fc305360a5c13882271a5e06a4397424b801633ea0c4c12d1a6e029c0368d3b031234e416c8d2f011a411c696824b1a4e002c63e81791f9a09ac18342d99a6e029c0058c7d1a76062469c90350e923e2416c8e051a590b661058189025a018c6a0806d10f244042ee42539f2634b20c4cd371a76104c0058c7d0756038409680a700aa06241258d2f053609d469a90fb1a8a3e32125c06d24e21d120c4c12d00da023c8238d2d1a6e029c0c48d432356104c0058c7d01c2015469983351a6a43ec7c682419fb238120c4c413001631f4070805504da092c0f88d2b1a660cd469a817b078634bc7c68fd91df904b669b80cb03120a6c821840f014e018c0058c7d048234b406c82531a760b646a18437086204b469f8d391f8e021c8208307995234d216cc00b18fa09b412581f11a5634cc11d83351a5e43ec2fe8fcd060d094e0058c7d01b2103c06580c5017e015403680a520ba10948138d431a7e34e40be80871f81092e0058c7d01c2394a096c00b18fa0294218812d1a750906821867b0cee018c6a089050b1e08443d58d3a8423002c7538c7c8313032c0c482990196002c63e8211053609041268d2f1a5607c46968d33066a0b6469a421181960a6c0f0cc0b042106260538d37001631f460581891a760784871905b086234e481a874b0d7a04a401d8d2b049a08420f0c40f1a6e002c63e80a7031234ec07083ab0d46446c0658c0b1a86092c69681e11a7210bc69f85fd1a5e48fc14d8211867634ca0f0c40f1a6e029c0058c7d031234ec1d580e122361a8c6a1824b1a5a018c6a083d1042210e20c4c0a7081e032c06280bf00da41742128d3f1a720d340058c7d072a1d1c7a18da1202a349a094c3ab23bd029e0318d410252416c6a180a71a5a160c69b857921de032c14d4129814e34b42bc80631a8204a487182991a86032c2c18183a1de34da094c0631a8204a40c183bd1a6d060e09483a500c6029c6968291030634ec07082271a82002c63e8583082610f46a181891a5e174411d8d391a5607c40e4c03b0377416403541899a7e03840058c7d00aa021413281a9195234d40c48fde8253018c0538d2d0522060c69d82270af235040058c7d0b8616fc2ad81291a6e160c1d5843d1a8606d4695823b19524b2c78e8431218906d60f881a50076477c0e486ed0d7504a60318579014e34b40c18d3b00da0e240948433036a10d46a141b59a7e34e4208808701c20cac0058c7d00aa09b46548d350d0206243668735061104a603081290199060e2bc8d4100da02946a185831a6e109c3e183c1025300ac1d140a78af209cc0dd91b5014e34ec878829905f2095c2f786571fc9029e2bc80631a8246d4697806d014e350c139921f025234dc0058c7d0bfa10f469f40a784e6438c14d82f90bd62412031c00b18fa01dc0318579036a029c696873103760ea4695803b025234dc2bd83b11a8601ac21886b30dae34e2094c273001631f46718128814f018c03b806d0afa15fc6a18d3704ee094a031cd33014e018c061900c80c7002c63e805f1a5a07e40318d3504d63552053c077001631f40008c0b014e07e40ff8d2d1a5634cc0d582bd2319029e0538d4300ee002c63e806d03c234b40c18745019a34bc3968fb11f4a1acc7fb800b123631f20f0c1e1014e01dc2d1806d208e103c1d08d3727660c2c69d8425085254cc69c8d3f001631f404383b11b42018c7e4430b80ee000460580e1061634ac281c1ab2319078603b800b18fa01b40f08d2d0e6209cc0dd8d2b07520c2c69b87c319c634ea1d4c00b00c631f2185c00b18fa0ec401d840f223107860538d4300ee002c63e806d04da060c3a280cd1a5e1cb47d88fa50d66078469b8421061507868d9800b1fee31f20c1c26d00ee002c63e806d0196103c0f0830b1a6e1f0c219842d1a7634fc69c83b71ac2140c0c18189035234a469a8d2f05ce46940d28d2a86170ec470441e1801631f47e28536814f01dc0368277014e03320dac00b18fa07e40ff8d2d037634aa053c06d00ee0fec69d800b18fa10c469c84351a6e40d43a586bd086e34fc1db80e1014e467c03440a780063452005c1b50af20c2c00586b11a61002ea4e830b036a15e40538d3703c2350c0058d4100ee0174036841307521bac14080cd08623e6469c875d069a220a185c1b5001635040758d3101da34ec0538d370752104c2bc8fa11cb246ea0dac0a71a6e002c6a08077036a34b418580b7017203ac07690631a6234ec7d085088617029c69b800b1a8206d4696857f03c2350c03b805d00da1bac1858d308dd734b405381e11a86002c6a0807700ba01b437580cd0856396c69d46eb801635040fb80a71a6e15fc0f08d4304fa0a0c6978d350dea3ec2358c0a71a6e07846a1800b1a8201dc02e806d06170fec13b8fbb053634ec0668d390656038420983a9086e0d3469f838f02fa14c43a386eb034204bca8541b5814e34dc0f08d430016350403b805d00da0a048da8efb23623884697801d1a560c2c0668fa300f210ac09783a5036a07846a1842b1a7610dc69f853101c2103c04280a71a6e) (q (ReplayFast.packedGroup 6 0xd40098d37085a34e404386cf0f0e10cc69f80a11a7610d46a186810253142c69e40a7806a018c0158d2d001631f40fa80df1f1502960058c7d00c600ac69683a51ad5028601a80131a6e0184031802b1a5a097c0058c7d03ea037c03684270142029403b80cd04fa34bc05390551e99029e05080131a6e0184213806d014a01dc066828321f502860098d37084e01840058c7d00c600ac69681f500da04a487d827b1a5e028480d87508143029c0098d37084e05542bc83a30696028469c803520a60f5a0aac0a11a72004c69b842700da0184053812921f609ec697802b1a5a06a401a806304be002c63e81f500023ec43788fc30e9e084c16b845707da0f6425881550b9d04a60508d39010e074c031802b1a5a097c06f80a11a72021c0058c7d006a350c0098d37084e07d436281291a8215e44068d3c83a700d4031802b1a5a097c0058c7d03ea037c3534129814234e40438d43002634dc213803500c600ac696825f001631f40fa80df00da15f484e90fb0d4d029e0508d39010e350c0098d37084e00d4031802b1a5a097c0058c7d03ea037c03683a5078235ac3628d410e261e742be909d072217ec1818d348143350c031802b1a5a097c0058c7d03ea037c0508d551a6902860098d37084e00d40058c7d00c600ac69681f500da427416c8d40806b004c69b80351a76028478b4035806a34fc031802b1a5a097c06f800b18fa07d46aa8d35002634dc03084170822350c69c808f21ad028603680131a6e01840508d43083a34e47dc840f00c600ac696825f01be002c63e81f51aaa34d413d8e1a814300d469f8063005634b412f80df001631f40fa8d551a6a004c69b80611be6435a01ac063005634b412f80df001631f40fa8d551a6a004c69b806100da1054211841b1a76350c69c82831f71004e01a80ab002500d60158d2d006a34ec050806304be002c63e81f501be33dc70440a18b0615fc0528d428027018c0158d2d04be037c0508d430842004a050c0351a76018c0158d2d04be002c63e81f501be02942bf83b11fa634e42e88d2f1f623e9486840358716018c0158d2d04be002c63e81f501be01b472b8e5b0756104c6a18e090af200d4697808d04fa033469380a70fb60282053c1851a6a061c8608d3e814301548584035805634b40d48413001631f41d58063005634b412f81f503be1be47d286b31e16001c87e402b801631f403180df0056096c1408d4304f234bc0508d3b006a34dc20b8085122e34ca01ac02b0196517c01a8063014234ec0058c7d1a8208041db89de806b00ac1408d4300c6028469d82791a5e021413f8d3504b602f406f800b18fa0e940968d2b02520e9420b80df001631f405381ab00be000401a818980660d8c0ea4129801631f4031820102523502050c02b00c6002c63e80a1031208041e38d40831309e4697827f1a6a0e9406f800b18fa0624868808501be002c63e8055250506261408d4308420eec69b412d807607ec03586bb0e2a0a2a050c02b04f234bc03180df001631f40508d41040204b43888d2a825b017c00081ab28ce06ac0158279050202f402f800100a200cc1aa85dc8143302c0508d370b2243dc1ad912720bd04a60058c7d03f61b2469540a1801631f4050802b0502350c03181e31a65029e85d9030814300ac14082790196162c18383d10bb900ae02f806301be002c63e805500da028469d8fb91a72021c0158d37014e10641a6820103f602946958d331a8646c415f82630af234d46938185253900ae0508d3b00be01b421380cd005601dc6a08591078243da053c0a11a76017c031800b18fa01b40538d3f0852033403b80a51a8604a41d2840b1a560fdc8d84129801631f467b880e814f002c63e8cf70832021c0508d3b00be018c06f800b18fa029c0528d4304c636847e490310af200ec8d88d2a814f018c0058c7d00da01dc066842b1a8615ec1318da11fa5028602f8063050a01b40508d4100ee0334706800b18fa35041db80630402029c69b839b13bd029e0318d530c02350a050c063001631f40508d370826029c2bc858f1a86098c096812903f634ac8ae85f88253037c0058c7d025200d4003803b0f7a34ac3a4857303561c5481281d2825b002c63e86b30e8240aa053c0a11a6e018c142800b18fa01b48d88d2b007607ec09486bb0e2a490c0f68f95243d028639b859100da10d490f4063801631f469880631a8204b40508d3b014e34b4139859119c5029e0508d3b1a6204b4030806d03c2029c20b84111a8634e413b808f0199029e12581891a5e0994042800b18fa028469d80e11a62029c02a82411f95092e6998d3121b243ea0f0c1891a5e06a4132800b18fa028469d80e11a6204b402a80cb081e10cc21a8d3f1a86368404286cd0e0a0d1a0c4c00b18fa06240f883da8313028469d80e11a6204b403080a700da07843a28189081e10cc21684351a5634fc69c8d43010e49341368f8904a507860508d3b01c234c40968061014e018c6a0806d1a5e02141328fb11fb23e2412581e1019a103c2198d3f04a748e469341e1811e078440f424b9a5e0214070800b18fa015413b82751a8634d487d8f4683c316242c685dc83130f0c69840a19a6201b40318d41025a109c0c48d2d014201843a28d2f035202946a180a7052e089c70286f11f861cba0c4c2730b22) (ReplayFast.packedGroup 6 0xaac9a647c789da4bf23e1c5d50bb610d474a47bd83a207540d694c48f5718cc31c8aaa88ab0eec22a404d809a3db23cec04f02311e4e0f6825b231d0ce60c5827a86670ccc19c867c8f070d3c7d4477f89ce126c904476f8c661a9489a87930c2248323afd1350c96185c90e4751a36a0baa3a4c1e903791d1627c907e8e8713ac8b447378c6648d239ac5f122811cce31e88088e6313dc29e472f864a1a32396c5b90cb115ae0d8856b22391c4e08994448dbb150c78a81468ac315848f086dc8e23054c5ea470f8856116a382c1ef1ea11c0e0898b2a8dff024c2778f0704711be60e081c3156d1bde2f2951c8deb176c2ea83db84fa1832115c3db0456351a378c4690ddb143c24846eb844606f236ec2a1056d1b5e98691788d9b1a4c9d146c9858a0b1c13f94aa8d8f15bc2df46c588ce457c02783830d630d3c24946a787a243d2351c30d05520b12304c6331fe117f60e2858a8bf7437c2eb81e185fa07822eec5212121173e290846f22a5162e31c87a70cce1e54390858a8b4b2534a6589488b37178c0e387910e32162ea8685608aff151430891ef0bad15f625492e08af70dac5644567a3ba45322b1cb292746255a29bc4e52609142e252914c8a1336e40b68d668883139c9a2443d826e04e464844398542159a216c51b0c121a2a207c5a50c863f42205c697068510167b987d10e4a1ddc9dd82dc87ef05740b1818d09a10f6e048822b1bde08c46fe43d9805a00c49bd915107090f0e27691ac87531a7490d43a1883e14bc1c6876f09590e6e043877e872b1a9430b855e872303f4961438f8a2a14ec213849486ab0bdc10e82b125b50d2e2f59176868f53847c34047808e3bc219ec04701390c2e2ed8257086248f2184c5e908810c1e018822504fa23aa16dc1c503be0ae216cc55900690a3e021807a85174e842b042538bd6087417b825684971e4438c92130ac1090631c8f0c842745fc18691b50595084615492ae83cb185c78441e388ce457c45c8117022a0e7c9428cb883c3082c16d41dfa3c2158a0eec471073e124a0e9c66f0cf62eda0d4c04d0086052a0abc157278d061e15e81e90f9246320c1c60f26e1055e4808bca82ab00bc46c41298216042455040ab8216042454d40a9971617845e740a785ea0d0a052cefb0bad028602f850280eb13b40899269090901b62f2809309de4bfa033c23520f20aca031c5eb043a176a01ac3e521d500ae27684e9175d004e07c815e801f183421885da80170f7c004c5e92225000600780011a5a54c400980ef1a76000469680351a4e002c63e8137001202b405480cf04de3e446a180670d6601d481440019a66349c0058c7d026e004c067802b1a5600ec004826b1a6a099469780350002415c8d48d28805700241358d3504be34c419a8265005634ba01ac009001631f401a8d2d04be09ac13281f11a6234d46978d2b1a660cd401540358012004c058800b18fa01b47f68d3504c254047558d30801f34c400482611a6a097ca034009801200d469b80ab1a4e004c06780b9016e02c40058c7d001e34b403184170822350c69c8357026e1bdc8318cf31a81018e6938013001631f469d80ef0f8234c2007c0ab1a4e004c067800b18fa003c69580631a7603bc698813724a23802031c0351a6e002c63e8415082e34fc6a18599100d003e007800b18fa467c0a3891e806b349c00584130842107c69d8d43067a34fa007c1ab002602dc0058c7d03da003c69882011a8249042c786ff1a6d003e00980b700da03bc7ed8d3b1a86104c2cc8d368013003c6968fed0011003e0058c7d233e003c6938013019e002c63e81790ded003e6938013019e02e405b80b1001631f402a81f520c607c46988d411a5603bc69d813702f200d43a686b3001e000c8c7400f8026033c00581dd18f900266938d35030a004c06780b3001631f4000800f1a5a02840428087001234bc69c81b328ce34ac0318d3b01de34c409b8fd51f1e3802050cd27030a004c067800b18fa01547e586d500c6349c00980cf001631f402a800100da34ec0778d31203249d439940638016004c21d821101e1003e6938d35030a004c06780b9001631f402a859b212643cc0fc81f51a56350469880ef1a7600d43a68fcb231e1acc7ec8003001e01a40f283ab0af2060a01ac085197e34ba015c23b052d004e0098d37014a00ac2198dc28057028469d80131a6e01840058c7d00c600ac69681f501be01b40538d3504f634bc01a85791f623e943598d3d233e42ca01ac0a71a6a029401a80131a6e01840058c7d00c600ac69681f500da349c0bf81871a5234fc04590d71a86427483340a7a17602960538d2f011a028469d8035002634dc0308063005634b412f800b18fa037c02a806d069e02947e580871a7210b413d80cd1a6a09f46a18d49002634dc0438d39085a00ac69690ef11fe15f46a040a5814e34bc04680a11a76004c69b806100c601b40528129074609ec0668d3504fa3522094cfd9001631f402a806301be00d40158d2d04be004c69b842d1a72021c36386dd03ea10cc69f91af0e1e0a3c19580a71a5e01b40aa8d35025219fc8a582d705ce077c694800f2186055a094c063005634b412f80df001631f402a8035002634dc2168d39010e1b3c3c380a11a7610cc0948d3e82ab018c0158d2d04be037c0058c7d00aa)))) (q (q (ReplayFast.packedGroup 6 0x25d633a897492df13a48a744a785f2129a48cc62d0d911bb62768113237d129e337879d094d147e276952a894f4e8c1f0cd3f048f065c0ca8b3a800b19bc848851f000a091c7ba896f0ca9091e00290910a1e13fc17b8a8f07c21bb423782f9048e129c48c8d410d962e745718a65162e126c58d4a658b4619343d68ef914ca4a5c5c94ae395be126c5714a6594ca4a5c54c49199a822464694819d162d246658d891915c534a62d187c71aa9129e00290910a1e0bdc547846f0cf6508c253941724fa25b433a854b271925b615692049233358469a8b92894f00142378493073a11bc249824705ee2a3c1f086ed08de0be433d867500c225b4253906d1912051c48c4a63849e46d43c044a7800a0e5c03082470dda4244291851f0a1e0bdc54783e108de19eca1182f90cea346c5319409250a1564364803305aa05147ab8073099a1f8c2538217049d298e03880411a520b54531897292db38cc799946707ed091e33a82f905ee42442918d6b0cf611bc123896d07f23e1a4b6c123102225b416a81471e26124a123c67505ee42442918d6b08de19eca11867929060f94408815d198e00b40108247012e176486b8b4d9df60b2a4b7c46f21de124a4b6c8110d91129e33c823d1e3a1762002c46f000a124c17b83e12122129c33793a30a1e1bb4a418d33171e2e0424d8b9e894f148c33a881102ba4e341ac801b27e615248654005a122148c23782f705f219d433784a710220574249938d06b24fcc0028589058e195416a49638712124a253c46f2906424428783e10dda36644b18b7d169a129c4b6496392de2d3c24e896292df1264250896e9b330bdc37683e11a6535ae2378551290620449c64d6194ca34d454c4d2b9a562aea6accab529022ec25c9cb930f8e2e126aaca7114ca2a6454b82ff0f99354e89594149a8719d4a0582ca9a672a545c0807515c934a63328973152a04a45c092b3173d2a3e237867b0cea19bc290951f0b9a34ca4bbc19d176125c657887c71611252e089810912952556577811314d925261de85768f3b143c84845a588223ed21f0c46f0cf6508c17b86750cde16941b583e10f3a4a248af865509260de41a392851e811e762d2845d129225c433a867b05ee16941b583e112aa11bc93d879d01f625d6a0582c692930bdc33d85a506d60f841ee894892e319d433d82f70b4a0dac1f0895505f20b524aac46f22be352445c83470fb60e224a4c3a324f5169617b867b12ea19bca09837306c2350c32a86ed05f216946a4802308de19eca1186751a2916968b6810509621e74a5f80f909fe14846a085a512e229c22d2c9610c8216944a48f4f05421c5c77c9297163650ac4aa4949929212a457145a592c219042d28dbf032e2b8a4bacd2905ee19ec99e8d5292e32a3c0cf893492330b5493b893512e225dc4ba8949197e24626a9c46f1db60fda6a1c67b05ee34a4237916d068e4cf41de927a9a832c840ce8b909a5311bc33d94230cea0df41b48d411a92008c2a7940884d709ac1338e729a4f152c70745a592aa25dc2d28d3512e91bb633d8d270dda34a4a0b83691a86352623794231a8f457c6a2d28919e5350e69386ed1a830df41b4867b08de508c33a916d207e152ca044d3f931e06744ae4d37a33a2f8a694c46f0cf619bc69386ed06e234a4a11867528260df42b483691a6e424269dc9cf185a284269bd27d28111bb617c8d3b0dda29ec697c19d15611bb617c82f71a4e34bc3328d370dda34fc0ce8075175934fe03a8b268ddb19bc8ba8d3b0dda2eb45ac84a7274625fa376d1750dda34f6589819d16cd1bb624c84a10dd934ee33d866f28251bb623793a30dda263a69bc66f22ea11bc33a8a6d15de2b742a581130c620a7c15a871f0ed6121425093a312a134be23782f71a5e34ec69b8aef160a126c3768afa9a7711bc5608aa109361bb45584d379a5e0be433d866f1a6e2d1c0ce941317c534de17c8d370936424427f850f0a422cec5f281131a733da494b4d3788de0be459384910a1e06745d64d2f9a4e0fb417b82f90cf619d43378d371a7234f45e08b2715de152c6978d330b4619445e187af185a1c9469d4d3d9a6e199417b8d3d25f62c1269ec0751a6d17362e684d09a770a840b3940c9a7334e469b8d2708de19eca1186750a960dd41b194811196502269ccd3705ee2c1403a8bc09a6f2b04693866f0cea19ec17b854b1a660be484884ff14da29ec5618d3585fe493a699c46f0a4237a4347863103162042534ca6914ee4a5c55a4d31a91a057229fc50f0a7d34be2a586790aee45c47ac4d2d956e2ed497d8bec9a574c0c5dc4d278cde19eca098d269a531484a8f85ff241d349e2f08bd905f206745a04d158ab2502267dc52523310fde1fb84d699ef03fc0b14cf3822a045c01947438bc21d0a109c2ad04250036070800c99c705e480a4cc381c2330a1f0c3e122410a2606a828885df0bdc17745878c86161a65fc5af29d132ae276913e9953106494a470f81de1c3a398c69d0e61323e228853a98fb14ac0ab4c0b811241225edc5511cf52aae2aa94a4939b06c481149ad81a2523a48dc0372975245e166946e885b1a5421648f789e6451246cc0e917b5220e02e943490f318cc89c48258c6e4ba2410c1b31c5d207e2f18e8c901f0c5c9cb480d89e24c9a404c4f923e5201e26f91bc8fb7) (ReplayFast.packedGroup 6 0x8f421e84ff0cf2099c170872b0fae11942f985d90baa444c10b835b089643da133c3d10a2a145c10585d904ce43523cfc2f914e619bc9d18b290f9e10f427f877d0ef61cac3ea913108ca082c2f994ed1e2d1da63e7866f2746492c00282f70a2e2be427f82f90cf21da45948a730c820a840a984b70ef21df43bd879f0e561f542a2913108ca082c9fd47698f9e0be427f856394f6054c2b146d989c6054c23086d3a7263d3a343c1530809158e25b811322b61de221ec67b0cde150a146c15309c61012133c5db0bb218b414082ca802b19ec33780150a8509262b18a7d1666337429a423d80be018406184930652322a107c493283609fc70a420d85ee25520d3ca6f02262bc2051c0510ae6426200ac20d047a0bdc002801503a605840518e2b04920be433d82271bd6388c0d3812f1f2e400c0bc8e390256099c3698fc3041d090e090814a841b0bdc002801503a605840518deb1c6204bc29582f9044e38dc121820d087a332406d901d0d0e0614095828d0db11a1e71b8e39057e38a40fa89c50f6626da21ec12f028a36bc06f80f50ec9090e130825f1c720afc714420d85ee001400a81d302c2028c33d866f041a33240a2853d27ea36bc0b68e391aba0ff46bf87ba841b0bdc00281d302c2028c6f58e31041a38e415f87c11c51083617b800503a605849fa80a38cde19ec29e8169014635ec00a80a30cde1a1c0a640a38a56005428c851702d210f409782f705f2089c0bb80d911b2352c7d386d30db21b547a18fc31f121ba435c81a1014635dc11e82491ae635940d39021041a35bc6c082730651028e051832d1aca360412182bf1ae635bc0fa904e887b00540b4843c8d0f346c4048b02887b1a1c0a2843c8d0f2364648443d82a21f421e9cf5d1911049e06891d0802b14ac00282f70cf619bc11387690cba2004a6091610232041407980f9087a30dc6f580570a86530c7878f1111b213fc7218cc91aba021c09b80d9006e049c0b881790da61b5436086e914ca06841f886870cce24c44a6872107a6533400a443d9002458481f8005087922d62338fcf0b12124a3c1c5511f9d10f68b094c1023203ec079802708ce19ec33a866f0a7a150c28c8f0f1e22236445c8f17211e164c2a487830892096c041816902ee352c6c58d91192210f420e80d9231d02ae0558979022624e2400c50b0a3219ec33788010a851e263c4894b1261200617b800502c204743e8c8d90fd11eee6f58e431c62391c0988dce8f1304240858a668ed319ec337853d0ed2001417b82f90cf619bc11385190a2e05842a1878905421f444c581531316138c57c8f0f1e2223647218cc90d421fa46ae804f023203cc6f581270da61b043dd83f11e691f460ca8b3502a63c44656478985ee145c17c8ad7032a254a3b4c2f90a16145c53f81951285169613982ca8afb03b48f342a785fe1c94a0682df054e083a29ad2691ba5147e15081531e9e0bf4a43450b8cf619bc29e44a7894e042c0848aa2894f26040898940800b1e7425382f905ee2a3c002850b0a3e2b145478535156a067453f45358a6a2bfc5718bb08a6b25c43309149033a2caa28fc50b05f20bdc28f8a8f12c1147e17b867b0a6a3e1c23784d3151e49f42be450b8a16147a2bed16d08de19ec0278351284619d43c4451f85f2129c69b450b8cba0be400286330a16169428f86a50ed215f45938a7b022612122bec2f90a1616942be849b164d169628585a50f9f0bdc17c8ad28b4b4ccc2be850b0cf611bc29a84d31f0e0be417b8a8f0cea1694254927d22da0d4402787cf054213a432e80051e691f3e237942312661e2668a8d488b4b142c17c936714f515f617c8b3b0a17142c69745379eee0b2a285c50b09d219ec237853509a613fc29b929705421c0c3e8871902ce0ad229bc2f715f5142e33d846f0a6a134c27f82f7000a1f3c17f8afb08de19ec29a84d3000a1cdc27f86330cba1e3c3d787cf0c82142c2be85370a6a11bc24982ff0cf63e1c23782f70cea0d5c2d2838915b2251c3ed8d488b4b0bdc1ce8aef06e252c229ac2f905ee2a3c0028151212213fc0918b1b0c6614d432e85a50f1e1f443c4868710024b848b68aef09362bea400c19d14d11e260028b1b0c660be417b8a8f0a6a19740a8909109fe048c2d2878f0fa21e24534896f093645b4539478985f20bdc002909102462c6c29a815109fe13342d287890c6619743c787d108ca190433c916d225e17cc24d8acb28f22c523c4c65d159e0a8440088b48b4b0be417b84e909da1e242d288b5a2da2c923c4d16d153916962d28703a52e3feca0a45a5a2da54b229ac2f72122048c547853509d213b48b68bb08a6b0bdc8488123094e2a3c29a8a6f15fe45b44b84535963618cc17b90910a46057407984cd024613fc0a884a705f22a3c00286610f7e1c8c5a58a7f162a512c13388b5167e18cc3c7878922da291c3818d9d0a6a376c0bd819b0b492d2e17b8a8f1696067455a4b4b8cc2001417b8a8f05424244091916d100225da58dc2f7094e0be45478b1b17ce06745a54b1b85ee424409184ff02a2129c17c8005044e2c6a343c2ff0cba1efc34387230c2a503258dd16d0cba492c015878f0d4a1efc3e88f5f0e462c6c57e819d145d2c6e58d82ff173b3daca064b1b99ba3d3c53e4ac5958a2c245e28ae38cc21bb2532c0d30129)) (q (ReplayFast.packedGroup 6 0x1a3c5954687820a19ec8af811313ee001400a8105041a1b6433d915f02261a1c5d68ba7000a005433c8893038a2ed2449cfe70e421ee4449845f0c261b2c32685af0b562eca449cfe70e2e3d840a9925304164cac3d084bb09fe0f4479585da910b190c2d5864c900316dc6814687822619ec08286d922be083400a800510022f0c5d68ba705fe1a1a400d39f0cf6457c00286752a4a152c70788cb06da48ec902821b21891f462db87d08faf399475281ef1d091f5624d84628fa319d4a0b854927a51ece2e18e2683c319bc2ff868d03c253b236ec5011a691b660ce867b020a457c1068015000a1b6408981531745118e23186508db3044c1068005002a19ec082915f26561b645aa86dd05fa354c150866f17462ec434784ff13e616cc32892910f5e0714392877717560b8425c877b84161c0e1e890c48dbb1ecca2587270e521c943d886e30e72194419781fd02da32ac4f946d98db219ec082915f002a2d5424f801517591b6633d810522be126c9bf446388c61eba106c67b020a457c10646878a020a322a9c67b26a5142e54e8501153510f621883ea880b1df43bd872b0faa2e72133c519092104fe650813b1b3502ae0a1813f0272325200ac67b0cde02ac45c87d1002a19bc05594c30a2a22e41a79161022a4a248fb94c108ce0bdc0e993a305f219d433c839d0fb600cc90b808d016202f486a83291a8618b421e845706ee53bc15e824f9e2a0532055c67b1f2e02aa0b5c16b1a9902ae05580150cde4e8c2a98267000a093c28584ff02ce05bc2028563984e2b02202c2ff0e061014554435986525072127cac30156044c5e140ab800a154c28584ff0a2e02ac5ea84e302a6093c7a78ac2849f1c5c7b084b708c22f0a11ec1ed236a09cc12740ab85f20bdc00a81d30a16145c337855304ce19ec17f835901560ab411e43598032009c05e81210652355a055c00504ce154c33780150a160be433d82f7015608f664486dc815719bc28b867b03a608f42a182ff0a2a058433a802f08e6383c249810306b202ac9d185510fae52ba055c67b0cde150c0b086790ac64f8c05545638cde350c71d83a302d220240238d828157452c86b85510746202478d85d8802b154c13380050cf619bc00a856301561a1c29e84ff0a2e06544c589830db2250a343c50b0a2e22146698109154902ae00282670aa600542b18687094e142c27f82ff0156059c0b784048e23054c05546878aa6099c00280150ac619ec337868709fe14f2343c2ff0e2220040ca8937127213b43434801832a2502388cd39032a26044c484ed02a61184a3194148ac7119c8b08105092213fc2b187111a7206544cf471185fe06544a0828d1271158ea60916102320ab48fb8ac31172458408291f708ce19ec3378f4f0e2e1c8c0ca898b02a6512c17e85431a863c5a00ac6750cde0054a6091611002009c08c401585ee0014337867b002a14f428c81610a2e154c08e889313421c442b18ac2912700142a98267032a224a458caa109422a12449c97f127e261c1508153285e3d9ca064801a746519423394c122c24a24248849302aa0ef428a92851e7d154e13385530cde4e8c17b880086b319d424683c106b23cfa400c19512a1154e17b88930aa619ec33786dd05f20bdc0e9850b0a2e08f433d866f0a8622c4a6088b9100224c2458c6750cf619bc2a18c8908e6383c24988018aa23c5a3ebc7d71001228e017801f0241200664484731c1e524c24947d7a98204548a389308aa70be416a85528f9f2b942f08b008af716f43c045538cf619bc5db855305ee0be433d86750cde14f428b93d10af6119ca60916102aa24c49428cef12ea1b222bdc66f0cf6154c17b800502c204743c48da70a860bdc3c4811d02d22364000455385ee0be433d867503a6154c2bd82ad0b11090e00b802100ba090a2c4c149029a0104090457b858a0b1c13f8f970651154e23394c122c24a2408a89310aa62462133c2f905ee099c3b487d7100219bc33a867b000a16248b0810523ee530429582270f9e15ec15a87210f72228c4a388b31161251e15a87210f721c5c7b08feb166a054c29e84ff096e184c94c48a395ae3fac517457b8fae099c2bd8801853e3f3a2bdc2f90cde19d417b800504ce162411388a3145e47dc2959161020a1da43e78af91e6a200456885ad0bc215ec56348a380ee0be4133866f0cea16243eb94c1114622c645889319f9e1b4c94248a384ce47dc8b081050cde19d417c82f7000a16243b4852b0f9e0a8457c8f351002228c1b58b410b5e17844eb48a3914616bc2d98b10914727544ed480180ee168c3eb867505f2099ca608371282e0da444d941e8f9f200445187cf09c613bc58c836b06ee2c342d68b2e9147138c56647cf8542138c3e7480189c62cca3ebc5510cde19ec67787d19e2e150a3e7cb330f83055c94c479fa7e633ba3b4c2f914f51b4e1a788b8809b423c0264589a2c25304233946509260ef41a7849127e6162484793a30231099e133850a88cb505c9024267802a001417b82f909fe14640b08267166204742328acb14e6255c0a98563821204e46c9446595a6118426f856286b7054c36942678a2e0be45a482f9000a2cc427187cf0cde4e8c27f82f90ed2117c310846109262ca40a9840505fa1e7c25c83d105f2228c33793a316521f3c17b85190a2e) (q (ReplayFast.packedGroup 6 0x66c593424985f20a9c17b824915a6054ca17852f27621c5a124c22705f20bdc0028107054e11e43378507025e4e8c1248a2e8a0f141c3b6872102263d3c0cb89448a0f044c6e9419b8caa4e8c233915f0926530c0aa83bd27e5064e083819303362b020f0c18d02c1066e17c810703262d1c00a81070326066c0ce88e711da0784350419b83360054083800503264d241138f310cde3d3c38b8f610e460b740a98bd285bb512ca0a819d05fa2f9c5e68a832705066e08381930226154c5e041938cf60be400a82dd054e141c33781930cf2001434386550b6a054c2718f7503363d3c38b871f1ec21c8c371944b02e60bf40488b3b0caa14bc9be87a10972117c1e88b2709261b1470b8491081a3adc78c41938a0e0a9c16e8015000a0bdc17c867b0cea19bc36c819303370414089915f164d064e59d81530dba14d47a787170e46512c17e819303362c9c79386550b6a04bc233915f092622d40a294a70b2233dca1246dd9eea226c29a819712ae1fac8af8655116a055402780fb246e00ca36cc0150d0f067434386a1832a263a343c66f27450b7600282f91662065400a866f000a4e8c0ce898483c319ec33a81e2820f1a1c0f082a70a0e041c16e84a523d616cc17c89dc85bb1a1c0f08507054e041c00a800505f22cb40a982dd0b66276216ec8a9165a239ca9383a50c8e19ec33a866f0d421b6416e8b0b0956078c4ac42dd854219bc7a786dd0e2e184c7b08723096e515416e46d99672190c32386d90dbb3dc47a746d9874a2c2c2338493069e33ec1d146a1985a2cfa285c8b90a16530a343c2a70a0e0a840838015000a19bc33c8f4f0e2e3d84391819d0d0e30b494c86130c86055c271815305ba44c425b84bb05fa082c27f83d10d1e434c5f0468783c2067400a85b314090fc624f865084d34a241b08373022a1dba0f0c1e1033a07841538107002a001417c952707e24bcc5898b27054e041c2838f4f0e421ee438b8723002a001417c95270542198479a867b0cea0dcc8af836b25121a1c59788ab032e054c4ad826905b91a1e2f092eb113e2c742a889308bef05242c4802d08e603ec36593f887e3005400282f92a4e07841538507020e19bc1f8837116250fc69798f4f0e2e1c8c7b082a11646054c36c41e1802a0be40f083f1161e0be400a85071152239c15381070fa22ce432182a105f24a642d589d887e3078400a88e7054e141c08380051e9e1c843dc83f102a62d7c46a87d1179222144fd43f187e200540028bca87e30a9c08385071e9e1c5c39182a105ba0bf4a0a91310e3e1b8c7b081e10cc2005433784e31e6a05cc34383710bee0fc489484b927022ec2343c20b16d61a3c27f8703097117de15381070a0e3d3c38b872305420b7417e94151ec20054337837106da2df45c98461270507861538507054219840838015000a0be433781e1166e2d8c5e384e302a63d3c79a87170e3e3d8439186e305ba50540b982fd17ba1a3c27f84b7097211841f88bab06d62e320f0c01505f22cec2fb85e10cca0a9c28382a1020e005400282271e9e1c7438b871f0e421bf439186e30f724bac0f08bc902a64eac501819505ba05cc0e2832d191a08220f0c2a7020e141c7a787170e46005400281e102a62f2a0f0c2a1282a07845f245f7854e141c1508661020e005400285f725724a6427181568bef16bc79a932b0bee138c5af45f786d64ea229bc6331b55141e17b80150a0e2bea285c34f27e5141e17c82f7033a2b4a282d15f11720d3c679447b8bc22b92134c2fd04d10a9e00a8ab1033a1da2134c11708ce22e4498834f0c5a14dc679420d89fe530a088c1971561042e2ff9112820f154c00a80050d0e041c03b886b10c61f5442f41078aa6005434382f9020e04440cb820c820f0bdc00281070216005432385530d0e2a04082814716061a82085c163020200bc44941078aa60414083805d028e488a083c10b002a1a1c2a9810702220be4539819f126d042e00a86870aa6041c08882f9021608360ce893282232a74085893a820f154c00a80050d0e4d1c17c820d0cde089c083826902224ee454e89bd08f6054c1538885155e1f441ce917b092a193427f8615096e3d8c0f042a78f5e1ed439287770f3612dc27f84950d1e1a2c1c5839d05fa17cc55782dd0c8616ac146c61f0b0909a6553849b15350446088849b14e62a9417f850b0519044653b8869137a219455a815305fe0a3427f85070a0a12541ce8aaf0b561f2c7f585f70f5e066438082a6820f154c17c80150d0e083400282f702222a7453b8aa702a6041c6ac82ff1a6a45345b484ff0f5e1ee42f984910e4a1ddc39e847322ca44a47fe816304d20f4414287ba82231a1c00282f91166044417c8005041a1a1c2a986dd033a29fc0a9912d100d1b7654d8a730dba2a92459c5530d0e0be44598107033a29ca459c0050d0e0be4088c19d14e9041e9cf8015000a1a1c9a3820d05ee19bc33c8111020e054c45985a322f6505c3e8896d12322d343464919825e0e941928327019a058406780731bd64d3c66448b388c219443d787250eee12dc89484ff07a21a3c79582fd05be082c2ed489399ee0584064818d092e062c6a183a28edf4a1401985591f9d16b62d685e10edd1a1e082867b22be1a1a36cd44b05c20bf43bd86d909711a1e17c868702262c9a36cc4ff0a02) (ReplayFast.packedGroup 6 0x15ec41181f524e222ea2bdc957251e254a029c023272a005c0ea80530af6251449d4957a72a014c4a9857b12760174011895912ae02aa4acd27112a6208c02f805d1966050c09c8caf03de32c24abd11d128b16ec16a48bb92a6208c02f88bb027639740f88e789177017c6f881f11bed014e41180c30166017c02e829b0f02496c49d805311760174059857b018a018416a83cf28ca25124a9c57b0ff124362dd946491fb12c41f548c38a1e483a2bdc57b1045168602f805d03f607bc675457b8046005c49d88c303aa168416880c30166017c02e829b0af5230e49d82d1120e168447e9395104621cc44287af0ece1c641b8836d1196230c27592e28b4324ec4a982d100c2017c48385a10aa23bfc486495380be0bf4165862f2515253632f94309297151c16d49478be209624a2c36d08b1250e34a868c8eff17843bf49418bc2151c79b493b80c2017c49cce15092524de097805d0042005c944811f24ed1686030805f0aa217fc2d04933861218ac8a9493183f633aa48cc22305e123b62ea85db04fa528a412c825056a186c310916e916b153c0d585769167001481b48ab808201e2405ca4d14311ea63d4880a8f7705a40b380008f5305b40b38d4e8f431e849e48b6d0b66281a3d0cb752922283a3c9cbe3256a2eb23b4c00504b11bbe1c283810bda340a026c05d008606ac662804d00f202c405b91b10dde165c1a7941e8ddf06ac021804d00f202c4662805d0a051326264842f06b9165653082871691140e2498cef0c5e0e4a223c28714bd0e4e82f941e860b1a5430542798c62062623b8188848b1b2c23892b6831311d40194181893627da056c37103a9013602680431f4602dc05691b082d705e409c8fd4809b0f2c0268077008633140d5805d02d64e440c094ae82d7010c056c1ab00ba0f2c0268077077e02b445992050b2a331470740ad8356328c0ea404d808606ac0ea804d015a062404580891b3e05ac6f64189831206ac0218cc500ba481477d85951c1d06260218cc50356017445581ed017a07540c0c56d27a503f6a0d849281ef105c22340ad809a0efc1d280f7015a46d42bc80fd024a1b6c3a5818102da362412286ee830315e455640fd9bc637642098fbd16b502b602680fd015a3d548378148815b384c1d28f15077e03dc07e91b10af203840bc804d00860174459857503123e8c0978149057e22d407a81250db61d2c0568aad1d3a3b54770841103010626072807304aa19bc17c865505aa35f40b68dcc81fb3c541df80f701c205e4026804300ba02dc12d828104fe09cc7d188ed116a04bc05680fd01ea3bbc7738e9f1dba10640c040fd81c205e402b8533001a3a7476a8ee9010a0cb420b8f9d1bb903de78a83a5077e3b940268ddf024a1b6c3a5945b1dd6010c02e80ad8356485c1568cc503aa0db43d087bb28ad013678a80ad004e00bc07e804d01ee06240a28ec8831303f415681ab00863e8c05b8503236101360218cc5035601740978fa3016e44743d491b10bde013207bc0ad01f209e41df83a50356010c07b8e4102d23624072833d06da075207bc0f302f23f5436d874b01c203e40d58413060a46d47168792815b01740d5946704f20efc78a83a500861da47d1812f0312022c05e91b10af202b47728eeb08320e4a056c0ad00fe022c0218fa3025e42b413c83bf01c203dc76040ad817a46c42bc80890116010c7d1812f04f20efc1d280ad12320e4e1c987471e862d6c7d38e44923336240b48e4081ef05e4209800d231e03dc72248ed91da3ac23b4c0430356017448c427984f21da248cc0b103111da670190e71c15140e8e381d484f309e470882bf1c1509e6196826102f6037c1df8f15008633140d5805d1c3a3864209805b1c1609e488e90ad23620af42a480b1211e140a13cc043016e09e47d18dff025e1da40428f9a91db3ad40068eb8915722ac45948d58086075245acdd11bc6377c6ec8dc904c20032459c04320d122ae1df8ca2809b340c2a4804c915343c40658552913f018c218913a913701240ea4893a85e2ed2435cb0116824a5c5f748698cba198458448658bc22c52431c5eb0ab2086c2eb485f827642a20bbc17902ee379a19bc33727c5204617b821d21111fae31c84ed02264a7a3eac5bb0cb10bce0af82f28fa313bc2748b8e8f7710c477d923b08ee41323d0c5d323691bce1e293790b2200c437980b703d91e7e0468e9885cb062c172881088b702d4064845a8edb18fc86e47699c3e14cc70e47018f3e3caa36ed3111386070c0e28a1e8db301141c346c58252044c49f46a180a241a2343c08504ba3f2a2a9c0ef08b5132e654904b28b50b7610e94568517178c14381c30515048e2658123111a122a153c2a7172e179452b42a78bc6178451d42698bc6178451c4249838a4a042d39350833710c491d41938a26375a081c2ad0205041e10d855903790056713836d0b85001600a8107000a066c12482a703260bdc2a98afd269219ec16e8baf11da0654134899085bb2f340a9866f08f250bc38b8f610e460b72134c50b04d2457a0cdc19b0aa70674124419b800a0054337867b05ee064c0cd932b04920a9c5e5866f0cf6066c57d85530cde4e8c0ca897a8aa711840898507a3ae50ba124c01505f22cec124800505f22cc2124c10704920be45a342498cde19ec17c81930492)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1476128889b04a9112e32394af130216bc32387a1073a112c45c89f6889726042d7851d0c8e1e844e18a110c82112c48f84a313b645f228ec6470f4226042d78a0512f627544fb4305860a14724edc10d1eca47a43d786212549276690884371cd127563e3917c938b19848f849818c8e52bc32387a113020e740f589c30b3e26545f78bcf0c824a6c45c8bb493870e7428b84948b3f143c978444b8f4207ae03b85a30d960e7431584950b3e146428a81eb019a112c03993888dff179437f435b89c60d6a28ec6950a3a26f62258542814f0c3405349b7855a0b1a39dcfe70e763ff24c5c1e90b3d1fbe18a87ee931318fc853498585fe2da24c0c64713021e824c1c895072526064bc8647295e25ee1ce88b892f32ed42768bd90c8e126c696497588e2213208dc0f90235141e26f84610a0d19e627c85428b431a741a445718c02180c06645618c6a369229ec30f05ea4844734936922fd147628e853c88c719e423182d316da25a4542857102120b3c18a8e6923fe482c20585a315ba0be451981c70ac2151c2d0446388c625d433c8b7516da15c431a80611cd217fc7f78b708fdf0b3420545718cf21fbc17c86790d2e118c2ef876d0ae125d627484e316ce05dc5b0497185424a624b7c1e30a1519e633c8d3c92db13bc2748b4e8ff317fc34845718ae21fe45a8495b8a4a0332409c51d0d1d0c1619283048fc30f943f0479fa0e6094233cd1f708c7118c33c879f059e482a3cfc81316b1000e001879e8a07000c2814279800609e20c4c00303110e4e0018392848b000c1224505800614123b7c0030edd1f0e00187c288cb000c2324959800625b219cc0030671078e00181e287b3000c1ec41878006061a1c8c0030721255e001946687f7000c1fd49538006334211fc003047d251600193f09277000c8a347e380061f8a49bc0032555241e00194b891e3000c9bb48e7800650ca46fc00326d5232e00192169177000ca0444498006112244ac003250921ce001936c90b7000c8a8484d800632e2423c003240909ee001827a9087000c8d048358006435a411c00320b9033600180cc8897000c2254033800600ca235c00308d519e65ac8b1310261a4c4118b67033e19e23ffc2f70ffd20c627c8f969047118c409869325c9204e5ba88132462118a409cb670f8e2a123ffc21d26b51fe62f08b528fdf178c51944638bba118a3f2d1b90c2644ba3cbc52124211dfe275877f0c22184c3cb87de8ecb1234a5145fb8aa2509a231cb590eca118c1bf8b6d05a62b743f28a330bc61a4c4b48a85054204340e38655056e168c38b85610e4615142a38b710bd217fc2fd47e58c760be42f8874516ce065c16989688ecb1d9423147e18bd2042a3b2c6931626065433cd3a312d1118e5ac8b6115ba1e845ba8a85054219e495a84628cf3240408992988b4317fc5b8459d82a6024c0b9457b86ba132487445718bc22db229ac21d2682018a286c50d05ce520a286c5e907ca00d42ec8551218112768a9862b0939018632e806116ed127627a83e5006a440c26a40618bba0182121c6310457000c83e417789e6144c34a853c818b17fca2840c38a26462a059c4f5212d018632f8b6080bf17fc345405d8bd619f2029c5510bfe3ab42eb402583d21672001c003004a014c1678ede804b204c001c0031045005e75f8e850b063b3a001d39500060174166805280071fe44398003004a017c944801709b6239c465849d021a4bcc44a853511bd00960018dfb24fa009202fc05300be05da02ec9370006005c26d88e72512090c3f287ef25fa1ffa00bd289002d008e0f78bfc804333a466b81ef19fd005e8cd800300a6030c059805f0042005c030811b2446031493e8697062a008c165805d0c520cec2f58298818b014c92a927c80c3014c02f82cd1c2a4a2a012c06125e1008e00b8023004a073a060c5eb0bad017602f805d0ae2030464d81ef193903060f881fb1b75009602982f9002e008c88a885a800724ec02982cd0ff2000c49d8053059a009400b80210232017406280c11b2a04dc64c40c5a2c24882060c01700a60b3401081190166017c02e80c1018a02742f88f4917f207c460c40c5802e014c1668021023203042f580c482ef0aa40b7c30d0595031602982f900be3d2412c86292011030606080b300be01740108017298e13e404e8001296a07c464b4025802e24ec02982cd0006008c88a81d50bde0dc47a484db0ff2241c465931910e5000e06180b300be017414c8d7519f235d4001890700be017406180b305321e042d1884711e2537c439400380be017406180b3053235d43c085a302de005c04d80530d3a14ac1d280230c7a2004012867d2436511c198822502ee000c062884c8007014c195805d0a1a08ac2bd80d90eca06840018fd6818b014c4188843106a0b3432182a10fc2042494c40258186014c06280c1004a008401184f1298e13e41f59301044a43122b8c05f00ba36c464c81f51b6505be02f805d018602cc14c8023002e21cc0e787810b4615c433c85df0136014c34e834502de0b3402980c100be0174010801702320c34000815d192e368c0f887a882df014c082810902de489491187ff062a0dc4a6b8737133115c602f805d002e008c67c8571111d15ee02e822b026e1432029c05312ae208c02e857b19b216849388d008af7) (ReplayFast.packedGroup 6 0x13bc51a4a8d89de2a3251bc4ef09c628da58cc4ef09c62c6254dc4ed09c62a6a5adc31f03252d5627684e317492d460a98bce969f50540b38f4e969b178439b4b4b820a45ac94c43958c9a1ebc3d8879107292cfe0468b3b8112472259cc4f120fd2cde30e8482966b023404482569667191c2e14a139606442412c4209961e25a209ec6510f6a1bf414381c1041204f49aa49a5934a222c0e18a128d8b1b14094897e92b7149c4ad4b2fa5aa470459b454d8a9215323bfc639288503de24d877e81c7038c07b41e58c1e07921ecc02907b10ede1d283b6965b16dc9c54b298b6e47f2592c69d291514d617b85349027146429d47058d2a204a173c2e726d1097e12f870486170c2c2eb43958c6a0e52591c0551f550e6e02d839a847f022411f41e58cc607921ecc01d07b1037e06f9282876f0edca7e4b1d8bd6548a58dc4f529c51c6e330871a962b179c9ef48f1a6de23c2546c4e31519144e317851326ad2c460278386890f18c48308487285919263238648961f127c255897e90870c8c190884291bf437c29288de961b19ac3378250956b2ad45084b0b8a2e14ea584c5410c6129362778a4c95ff1a742a148098d3a202257ec4e313c92a2e27684ef15152b5e2768ad695f313bc4f44ae389da13a45d64ad9a7722ac256bc4ef17012b461ce86cb0c5e503c24a4acf9aa252d2566d32516fe13845d24a3989da28e2565cbbf09362f824c6cced13192b1e27684ef17092b1627692f493cf13bc27489e6954f13b456345cd89e21732537ca6f04a12a0e276811323b129ce2778b52868f0d1c8b645138a2629ca540d1f7142129ce1728dd694cb12ac252898e87634f8468383b11d7929362718b888d0b19043424a0d8c7a17b43a247e58fca186423e498589e20fda4acc4ab093e25f22e6c62b0a2617340614793a8ae431430283ea8b5746d4553444b93ee16ac5dd42e391ce0be41a24025804a112c03b837506c60db444a85a30bce0b8a2c9c47328410096506844b0c7a01dc012846709031f6c050c369090100962258549004a168c05085e722e2042a050c077004a112c31e85491c1e168c1bd836714ca22540508bda8863148488543ff94da2b0c4c28a7a839f17bc7a44187a9f64eb45d64025830e073c01241eb88d62a020e7c44b0c7a01dc1b88467298228342a48a46804b112c0e785ab004a2eec55e8bf30cba07ac2ef85ef14b607043f541eb8cba28342d58abd089601dc2d1836d173607aca0b895905c710c471341eb94b607042f287ea804b073c2d9844b004a07ac2f782e30b66112c5418b5912d22ddc51984a3021a4b4a0f5c1cf089616cc0f582e395062a120f5c44b0b4615240e780250b662a0c5ac896916ee128c086864105c500960c3844b0bce07ac31e80770b46340c0288025282e0ffa171d33b0aed073e3c9844b0aea0b8c2258793039e28341b6843085c7073c506844b00ee0aac4ac41cf889629342ba81cf149a112c03b85a305c611941ce946a85c7014453941cf958a4dcca4089f6804b168c2a480510c7a3dfc9cd900b039e0e0445a802505c6497c165828321aa164c54ec48d259d29362258077149a2a72563c4ef13c52a7654e8ac593be127c4fb4a9d8896168c68185ed0bbe4dcc4f58a1113ee13ac9704187830e2834225837115392ad62d58bf283032ad40c08a04956b16ac557cbdf09362eea551c56d07252a760c38a9d0b562f7c55e87c717752a765518a9c955b22541634879a25e453c43c4aa783da09cc1284aa58c862fca54eca9d13ed2a8e55185ab177613945ef4aa3940a13944fb4a9d940a4bf44df4a8f816e032c22c4a0d941a277c2d58b70941b16cc2d48a0c830f112c0c38a8380ee29362d1839d24be07a453e8846948f0da44a24187830e112c2d1854929a60734a0b863d00ee0ffe281839f14fa00ca0c3c44b0a9218f403b87931efe061c23380511289061e0c387930c8e448c22585490c7a01dc2d185e727be4e6c8b883ff0142291c16382cb06630cc485b47938896168c71344818a920df44ea41878896179c22585a31a0601440c381cf05c7152445a8025086a497a0c3c44b0b46340c2a4863d05c601dc7bf8051112a0e0445d818714ee530a171c44b0b46340c8918077089618f42d185491a0601441b38895030e0bf43238a4d0d3e0ddc0df803326e622d4012925f0be6164c9ef845f07fe45cc33e8481020a191c0a3884505c61fa469e8649894a1e4a240c64705721c5c38f8ef90ed61204324868516b912065b484811785293603b85a31a06014444a82cd149a073a540cd451b1929fe233826694fb18f46934a77831e14a2052d1b5014921e643c86150c861c841598abe886318f403b85a30a96383c232863106ea4f7c8058e510862175a53ac1ed1df63bca539c1cf116a47f2537d2f704a929a61be8a67912a3f3a532c0770b46216e1b3885a8a9b15343804a4d916a0b1a523c5490c7a01dc70780a12795061e16281870595204e1938812931b263424d897c8ea30aa43a84a3b89e219f23a8c751059528e62778b7e93fb4f9c4fe4a2fa83652aa50cc149029a0104963434788d213cc1a34a038c5613424fdc0b5017214a24f9c63f08d218c24edd4d90065275631f846b1289270e26886730c610c9619280cc93030c6c18e80cc913713ec44d848b06ca351244dc37908d5)) (q (ReplayFast.packedGroup 6 0x1b14242453f8d3a029a0dac53f0a960be42f3863d13923374113869d1c4e156c38887130f5244241d28801078e39947628d090b5606d474247a98bce1a7431e871305f2152c4e4830b10ce26ec1e98f5d02c6372a389c2f906911c462f3863d0a7e152c17c89c919ba54943888e0f108d1c4616685e70c7a14fc17c854b13920c2c1058f4909b626ec713802514261c4c43387a90ca21ebc3928767137e271c15091eb0e220b823d4c2851eba058c71386470b86009432887af0f6a1d9c37e87a903b60af410391c708be11f45ac806512fd1ea608e87a88e270be434e82bb84b2012c1a282bb21f114fe34e95250e2619ec17a853f062a39a4382819319ee181c4de453f8e2619ec34e8e27195a1c4c17a86030cf61a7429f47138e26179c31e869d1392029c301840b862a102a389c69d1c4e191c389867b05ea32b44e9c2250a7f3d748a18d310a7d1c4e2f3863d1c4e191c4e489d3044a0f1c58586038bce191c71382251002152c012892f0196003c7578712844b152c2f385c326f628943008603247608942ed49d38bce18f434e867d139200942a58e270c8e0aa418693010a7a274c4008a3b0e2735bc38949d38a96389c2f385c31eba471c16594c70b1e032472885d493472a9c32889d30f5e1d9c4d14ba98f5e1d9c6b544dd89ba27943d787670f6218cc5d44d738dee2aa44a68a9490332bd440c8aee9adf170c49783cb208a24c26b5d10f154125b69b886f79436179454a464b8226476c8b1864a885b18649b840c3885a17fc08580c3247510fe0758258852b18cc01286510f5e1bdc997875312da2ac450d8a95087e0a5237bc6631562286c37b8a949acb399468481fb1d49274e39b93710cc2274a6b0caa11ba62aa25a2cec524ee2d12493c927021228526aec2f7043a0c2a6acd517024d27e610d8863218a18041f549bb963a26a6025825292db01844b6937087eb13bc1fa47e58ca21ebc3b389e50fc91c4e32887af0ece27dc40c871313751f9655387e513f1268e33289a908fa188454189b90bca268a4d4c9a90bca278a6abca51094a28ca65ec47d17d232f45e14cf78bce152c9bd8f5d144a181c67b822517113556528819d1459354e8da81e70f3d16362c68f1b1dd9354627f84bf0fa617cc7764b0f9342128c5e1420984122c3c2518b589a9b389c3758d26947746d49c749cba8e2515a4e4c69d1475271e4e489c7139626be24f881884d309a44d749a78c8219747f586090f5e26bc8f885e1134d26be4d785e513d12896a2b8eed044a032c91d49eb93d628926a5c1f91cf1337610d830a888f111c5074cb1976e32c466e8cb49a93023404480b1017a47326a1c5ff28ad35068428f5504a934fe54790f09613154458487f893db3bdc24849b393da024c4d94d3d98fe33940f78cfc940324740cb8a00888f111c5a3405380a6525c3fc4d398c0e18140664d3389524ffa26ec4dd27512fa65c085e5148527ae2f28ae48c1727ac50343178d2e0c5c305494f8946253a5cdcb9b0bc22fa2694c5e11701349e42385c293d717844f549e5936217944f544dd89ba139c4f24d159bea04ec66d4d0b8c9644d43d786610c321d9c23e89c8986f0f2c49846178c9a18243d7865f0c2e198461b87910fbe2b825cbcb9714bd203e40791a2996332c45ec4d0388923cb267fc21d262d2ef6066895b064e064230ec635212915963e287a70ed61e542b2861d0a8e120c5de4cfb8bb6175430391a2970729140498b82808f011c2a14cf7803e00743038605044a0fac2ed4cf182c2062c0c6868e972f17945cf4391872212425c7cbd90bc22e3a5a2cb9712d1267665e91350c8626745a2819f17c12e666788b98860f08ac183803299e7184464b4ced886e1bd2674c4ed09c628fa66eccb10bc6126c5214cd99602178c5124cd7945a178c5a04b999732179452c4ba98d4a1f945d44cd38a9606f45c443dd87ba0f9437a4cd18a2a24ba664c4ff0be624ca65cc389214a1752659c09900652ede5db8a5e9963178c5284cad878e150a3afc60f0ebd32a66508bec860f0c1c1f14ca38c223df25b7c0b7017218321d8c04d07612d5e5ab94ff16dd2ea632e865f17512dfe5bf85e10bc628d2650c5e1173d326ea90825096ff29042f28b7e84fb17a4875827d0ba92cf627892ec9323065c0ca8b3c92bf26440ce895e92e725cc2f0899499333b5c68983ab1da52e1e27184e9170d325e31a92d6992b163c2eb4c918c0a4eba57bc65f0cc22bda645c92d032e294261bc65f0cc22bca5fec49b17712f9e5e1849b17c92f6e5c7849b17012f36112800e979313b46c343e387c643aa5e2c42f0bb12efe1f3910c972b09a452a85e517292ede2f18bec808301047914bb38a2a14ea5d8c3e321892ebe3e891349757024c93047a98f5249fa3e1c54b0bce1f0a4bac7c912ea00ca5d2c389248a3bb2497d23b0de924964928a45094224ba5d1c02f07092e76502843f13d52b3e0a492488f531ea40f88ace972f2e5c4c7438380a20e0a5cbc43f12e52e4e27b8f48971b3a1409d8df89713232c862400f801e175a13ec27d04492e1669181371c3d24c6498928719b207d472e49319cf224c47274b7d809e0e125b8c4c50c6127e665e89f896d703640d043b187622daa3b6c5ed0ed92dae6858ec907563b025b4d3f7058d192695a864916b12d8e49d8a6696bf) (q (ReplayFast.packedGroup 6 0x1a469bd85e70a9218f42ff94e702160d44a3b866f103208943c585210d212066154831f16124d7214ac025030603c432887af0ece1c6497c85e710021f9465e82950c424d7c6aa4813aa4a18f43ce858d0a0601140a347c388e63fd23d9c49528320b2a2d5cd530b551d262f9944c8e2317945c5461986e20e7a078c0f106e20e7c078460395ca2d3c54a438f974e082c964431ba7b60bfc10589ca81e303c40c18647071e00142f78e272a4a152c53e831a871f03c4323838e890b00944dd8d6b0d8a47ac40c431b890a177418d448594fa152ca928e27000a18f434f873309fa4e341558d26871f29f42a595251c4e00142f7879d06373374693427992ee2caa0d3c485034e059c17040f1830618f432385e71c4e54942a5809f0636047413c838f0c060dd41b183c7052e0b5444a80f10c620b14193831f1a7217546408ce684f3191c0c182790636047404f854b2a4a389c012863d0e2218641de837506c60b5445d93e514fa057c67347118636060c13c9525004a191c30c837506c60b544a946198c8e4be44b586510f5e1d9c65e8619133a1c445f4457ba18213242ea431b8a96389c2f38b330c0629f4179cc89028d09e62a595251c4e18f41c7837506c60f1c44a827906361a548fa86310af63bb4860853a84f3191c1c7818304f20b54a92837506c6254a13cd525071e0dd41b1889503060a5c71383c70bce152c301809f0c7a03c417982fb0e9209e41938b390d2a34e4318857b0ba909e62a585e704f224bc205c0cb1ef509e6a92837506c622542a5863d081609e23a4c09f0bce152c1c786031c4e0f1c0c1829701e254943a4831baa4a0e3c1ba8363112a389c1de854b0bce18f418d440b8a96179c0168c890c06051a18dd38d19a21252179c5e70a960e3ca92837506c6225431e82f3063e0c6c205800e8e931c1434a8d390d190bce1c78e2706ea0f1ca928363112a152ca92863d14fa204c9c6839304460bca389cc7f1a7a3352358c1e905951a8e3268feb1549180e1e585768a7f0b342fb44dd9ef20b24a0d90ab092512fe1be836916c50e7e2338369284101060a4804102990d4e16686a286830aac3a4433b92ea00cc317839f092d0cce2338ff482ab119c8af815528410a4e27888c2830754942a5818306d229a20dac63d2719060e0c181b52a4a389c2f3863d0c8e0a4c884834106ea0d8c44a835309fa0cec19943538526191c0da81831c4e44241a085e710020d4a1a0c96b07a60b340a54293836a152c71385e70c7a0a4c27e834105f209647a5911f017227ec497858d09290d061498647036a060c71385e7068220041ba83630c7a54942a58895097e179c26e83150f263abc16544dd925e032c0078eaf058e0b340c344bfa2fe102e1118392868325ac7ae8225122e057c9804293830606d42a595250bce191c1a082f904b2346c0258293295225aa149c63d05250d0632381b50306389c1a985b712d64dec7ae83d3059a0d021a9c54b2a4a18f432383530b850a4e1b188ba83070a4c17c818306ea54941b188950bce152c31e8c9b04360e4a149c18306ea54941b188950bce06d431e8293081612fc27e833386660b1225fc63d2a4a152c45d440b8526389c0c183cb0bce20042a5833f06220c3418a840b17990a4e0c183752a4a0d8c2f381b50a9618f4149833b117613f2149c4bf013e060ca928e2707960f1c07882930cde0bd43018e6913b233c43038bbc852706d425f84fd0bce060c4008e270a96009431e8647052619f40168697014a19446b784dc897f12fc0c1440b8a96179c012840a897f18f4a92854b06a70d8c1ba88ba8527389c0c183cb0bce20042a59525004a191c423829306a60d1434b840b934624c4757838183ce003a1a9c1831c4e009418a82bf186e268a149c3752a4a0d8c44a85e71002152c51d8d4c8307389c14985e705f2284c0c181b507a6114c0a58b448577163c776429383063d749bd81b50a96389c2f3863d0c8e0f4c04f838f08a60a4c1c082bb06a60ccca0194570b1e0b221c0cf5d0a9618f411282a9260218c4781815e86a718f42f38e270a960aec1a094292a4a51bc19f80f10f1615c4a2b43418c7a179c713854b05760cfc0a7878b008a2e2215dc2a9061a4c0473786310b1e133c2ea4293813e0f4c0c18f5d036a152c2f3866d014e13f41499405053202d40ae87e88527179c2a5866d1c4e029c9bd83410f16176ca2b88390986385c247418383060be42f3863d05260cec12c804b07020d4c3584293830606d47ae82cd27b2179c31e866d09fa0aec149911f081654942488493097e148c3e1440b89fa13143f442bb85f20aea0c1c5e70c7a102c198833b1c4e0e3c16694290c8e06d42a5802525f214fc112871313ca060c68547138a9618f449882bd271914fe15493010c622c2422f86510f5e1d9c65e440b836a152c2f3863d09fa102c23788ed10721242205c2a916e24c021c7c6470f6506d63d485e70c7a1a742a581b508160be438989c905260c2c34e834306260e3c13d440b836a191c34e8e270a7e102c4e385b713a5271e34e8647195a170a205c5e70a9606d4323853f1c4e19ec27882251002102c278867b0d3a24bc8228348836b20742f381b51002152c71389c7125e0f1c5d94a258bca29824e3c69d09e232b20dac2cd041206d43d4c54b06fa54941b48a668e23) (ReplayFast.packedGroup 6 0x14f410480251fd61ebc392871902ba180c7f587af0e321eb43208a71159230b4134cfe7020a15743bf845f1b19082610492f9004a0e54104802500a60c6c22042098a7a00940ae820915162b14a6f850d031609a456384e309da47d45bd418b8552062a134cfeb0f5e1c9438c84ed169e2b7a104c53d004a014c13482950552062c5ca820929be13240898a3484130cec4dc418b84a62c748ac9133118e082400d818b02be531c44f851107ce280a14ac025072a00942208b8115ca2e84480811312e109a629e802502ba014c39b8feb0bc61ee439e86eb05521cc43998269052a2852399d1331ede231a398cb1714e2044ca9789d68dd700947f587af0e4a1c6429e815d0c062c5c53892bd15911a462a889448b5f1784a34453d804a13bc29e45ad804a0e5229ec5e107290cee2d78a150a7a0cea2d0c4b11e35164e10593da872b18cc1ca86110c1e36922c6d1f71531157e25285e10ebe16b2220c441156d010629f8a1900822bfc33d85a0853b3fac3d78791093a2d2c8b640f18e6e03c414e84ef152514f62f185e1142914de08984c88a1b13b45af44c98a6e183c30d9298893b3fac39b87af146e166c54644878c76417a242c5590dd512060178592868315541a043e38aae0f8a207c4df22a90b8e05882e285cf14f4980423f8a1a1272096c0db02590826073823e82bb00940ae80530c660b9c17c840f0c1608244f384852a0e12043d386090f2a18442af44858fde2802207c15d1cd20b9c02984852a0e103ca6b815d05ce082417c8ab10fde065c49f440f88821f3c2ff81c50542103c5cd448582ba0b9c17c8053103a4cc4a838485090e183c9b88bd90fde12a44ca44878c1219845804485971e1fbc0cb8972890319844e742bb85762f62220c5e115290d0e24f864a85df0bbc34742e780a60b9c1048b950686535c216d4df13610d0e99789bf172a286c19dc1c303c90b9e0ae805304120b9c5038053172a4cc455b8b010e360c2e0e08a5485cf484473482f522fe4c043f782e70c7e263408e92271849082640e815c836b17fc4a1415d804a06d40ae82090496535c5084279a9ae27ba125c5e1174106d60ae805317dd057610480530496057413c833b036a1784185860a86773fac3d68ef90f5e1ddc392871926621cdc5c785df0f9e3d3c082916d01522d44a64913128f63e020aec9bb02b906d639b81b513cd0c6e97c85e117b6192c5c042bb8f8e2ed2125c15d034e0aec10480530636092c362952e8637014c51c86410cba18244b9931917690aee34e820902ba0be402982bb04f21cc427f91d505fa0b341a1427985e609e4125830b997e2b92179cfeb0f5e1c6451c873711261f3a125c60b04950aee34e80a684f31784125d4d7154e1cda104c2091585029e16680a68413014c323917d041205741258a95265e2d32125c24b034f18fc0d3424b95162d3454a420980a62ada0d3c5eb1725057602981a702ba08245cc802529be535c4da41e583ca33cc3044209958605760d3815d04f2014c125802526b2082465f82bb14420aa4186952f270e249a15dc0250bc206d2125cb95004a4d644d88feb0f5e07143f9824a84f3069c4df8a1b004a3fac112c7af0f2247e20aec1a700a6009413c822526b2057414acb7f022654ba112c225004a3fac3d7865d23e2285450b85e1296d069e0298bef00a629540128feb0f5e1c64320865d0c660a545ca81a70c122be4179932c852b0aec14a42f383821fcc15c42bb9fd61ebc38c86410cba28e43048b7f0bca2a440e092b0852b27a44fa84eb134d09e655389a6844b54a4545420993ce269a0dac73729ae4cba0d3d3310f1d060e252844082bb535c39b80f189de2852061cc4918ae07c460440a185060d12029c18301e2014c0ae8d490c7a15241be8369018627e4050415d81e2014c0c1815d0bde20042a48f5d0bfe539c0858ef322e600140d38259207248ea0d3c5ff2a3e11bc290866d0ff246a4269415d841203c402985ef0a92060ca69815d000a069c185858d042e124c24a862f09920aec3d941a7804a17bc4008647000a1e748488b5d0d3e3544399415d804a014c0ae81a70ca21ebc3b3848482bb03c42a480530bde20047ae81a727b2191c0c182d50412534c0da9405053602d4073815d19cd06d623780050bde009412c91731dda26141fb8e17091e35444b041a78306191c078854900a6534c0d3858d287a17bc400854926f6534c31e84871026001434f84fd0e65069e07880530a9217bc40081a729a644247ae82f2834f1e740da829f0306191c078869f004a19443d787670e4a082402985ef100215249bd8f5d1a9218f4002825904a21ccc025820b09b60cec6a881a704f106d607885490369082607880530bde200431e82a9135243e209ec63d0fe211a424040c38fe211a44a240538f5203c402985b71c4d014e3238295030603c402985e70186114c4b5829705aa50a47628d65173a277a029c29501e2179c40082090306191c14a80f10bce0b544009429052e389c2a480250c7a1f9467c85910b1e17ec02982a9044a4e345628a8b179204f467442258ca21ebc3b3842d1979014e31e86470cca2fa437b89e50ca21ebc38c87250ece11f422f8621238e4d7c154822513d628b418d83d30a42014a1e9ca2514790a5607885e710020f4c9bd8e270c8e204c34886490529)))) (q (q (ReplayFast.packedGroup 6 0x2cc26d8657014e16f4a5781d1023a03c42538db91856159425e49338ce6541c34082e72602131c262866d0cee0c3417a82a90a96471c37a904506891a0617a830d2602541c33685010ce60aa4415815f1dee006c0178691042514068168344897b2824a598a5688d70d9c02942cf8be61a0477683d1097901865428933059e2dd428080f1037e29cc319806108d622f633393210c1111ae1678b750a0203c44b4863f16a622f42f085e516da28cc0e581cd0a9611ac5234969859e2dd45ac8025059e2dd428080f1037e044c15c87210f721f1c5b38feb16ee24043264501859e2dd42808b5909da044c3e38b6709f224cc7cb8b771fd61ebc38c876722ad24ce167802516e91406280837716d923c695d8f4e8d0b152c1bd863d05ee08fc10e913b00c62ec447888732a3245641178ef70d2114061678b750ab6118c0128b771fd6537c3d787ad146626a477c8b590a022d9c4b486851ee617cc27f81a712662c4c0818add05ee0aa467f916092d30b3c2ad846316ea2ddc0128feb0f5e26a45ac94df14660bf40d38701138d1406167855b08c62dd45bb80251fd61eb477c94df1466140417e8701136914061678b750d0a3dcc2f984ff0a0224cc5b042cf8cae0b3c5b389cb137225a24e5c2cf16ce0b4c0ce8b12938f2c4c17f8adc937717bc2a5821d1aba00d44dd49b9833e2c4a167cedf13720b3c58949b9a87606544b449b595ba32fc4ef49a98ece1c644d3c4ed25c526960df886e934700949ac499d91f62d02358c62f0d61266617b821d21b5222e0e681cb0065097e12f888b1a3207dc672488b840207d4748425f9d6233f40fc8e7683df069412f81ef2a051bae375888b14f2070451549858926125423789fa84e3095c12c82711b0925e61e5942892ef29049898a9e92e30224047840c8c3f00940f24593891a3cfa2bfc61f0b2615fa4b5c637261d254e0df871a929f18f44904943830e250628784f124c524d62468f32847708ec0e849238f5e1eb43bb8ef905750e068da838101491f7649a8941124502ae05587dc92830a1c4964935850e257209fcd0f074e344209ac0cb207104ce099813f028204d465b457d8afa233a497c1f71a01249e00d8ba2887f421421f807c924317b4782491b84ea3ada48bc42b0c19244e2f38892883f39fc20f8e86922300943e548fb940e0a1c52a46ff850e1bfa3ddc7bb1ab636b2175d1b527ee0baa477c63d06ce0dec2b4898291d7505c01981cd10b5231e44a86c88abb072c2ae446b86fa11aa134c69504d107ae1b481ea91870ab4954450589ee26f21acc4f70a0900ae1ac802a9127152c00743f789ea0f941fb439f827a0e7a426c37700a5210e02880329033152c99f481383560292403c57700a20e4a3fcc5511d5e32523f8c36706f62252202d4af0b7a397a127c2970f42171472f40418082093c592439585fe14041ca815308091a260898a4486b30dac99a40bba87602fc05e80bb011e022c9d190510cda19bc80f868906b11f961438a1a8387070c7d689b08387070c0e389be891718bc15694d90232122a3e7c5e313611f3631d8a2f05911cc63988911038a24823d9c153289515969e08ca10c6a15923d3c51b091d1e9631a84eb12811c0615491328aaf155c380475f89de2e7a3a4c2f719fd1cce2778b868e63071c48944dd9cd20c5426e46eb8ab6269230bc571232909362f8824d01e1180e23880328b5b0dac285458d9c6637522aec341055606cc083453d91d600ca29bc62f072514d602283848a3733b42ea4511a00a246a1eec5e907b914362e28c76893b00c494944859a66253c57543e783a205721a3c3e5068d0e560a98806867713b455043258f4a33243e6431b837e0c262f482f7043a094c04c809707c6022443988f125ba210c69c83df0bb10bce2f18a1a857753243a49206847f0f9403185350c5608fa14ec4e309d22f2a14ac30922a617cc5bc4209888207920bbc2af0909040e3d787190e4a2d3a078c177052a03c4029829d26620aec104802509921cdc08281030bba06740128bc70cbe22e48af86091e3619dc321810b17ad040e082846711f604244cc88b9298645b47fa834f031a051c08180450edd082614a829d00a6082214ec17722c2041402980f1053a0aec01284c90f3a293215dc05301e22ada14ec17722c204148fb805301e211040128b9517de26ec6168b0082ef05dc02980f112f105de0bb805301e228e4012879d057648c481e8517245e1a5430b860527ba323c32188ef04d105de0bb829c83170aa43994177804a014c0788177172a2ed40c581130f9e0bcc1508bef12024a6215dc737177214dc55d429d81e2014c15d8440852b057402980f1168109e600282fa84d31c1469c868b0d1a146c19240f181e209a413c94d713ce16b213cc53d152909a6078853d02ba014c58f8209833a2e3a0bbc053088103c629e820901e209a4012858d29ae09e40bb8afd072909e629e820901e209a413c858c84d3014c18d80530882009414a864d0f5e1eb438c87cf04d23d3a14ac901174103c60128641041214f40ae8295067626ec1f3829d004a127423487f1055213dc31f850d25a2536442680f08a1b065449a43e794e2537c514433b804a0a5439b853d0412057419d8feb0f5e1c9438c860286772c645388ac9266630b214ac053052a0c6e4dd8b94852b) (ReplayFast.packedGroup 6 0x3a14006852b01ba0ed407d406f88023a0420880eb074a0efc1de8ce11d12037407d875d0eb21adc3a6806f04b60a248f1411b81f2039207dc3ed080205f422140df8776469a006c00d015e037c1fc83a081bf3a0407d800d077639fc1e48ce1074a03ac46c82631ad100367418e850a663a1474180fb074a03ac07080df077e39fc6fc8413001a05e412d80110dce1d646ee91bb0656361473a40118e821b441c680111fa9037e741804f1d0a03ec1d28ce1023635a40a680de82370384057833d07da1004740841108861d743ad86b70e9e23d4003c00707ad037e06f811b01c90a267f988ac84bb17143d08e8881f703ec73f8e8506c2338414482991e86037c075825d07650a2607d8e7f01be03ac057942d06a23a04144911f1ad10a6635c80eb075e41ec4d68e83080e35a207dc04f01be31348458c8901f60a642a487c885330d3c5d2425d81f2322206fc0eb01be3a0c742825d0532108c228814d12cd114606f8e830a663a12211c25d06c302bc4554299815e0ed44558ce084bb037c12e83bd1cfe0dac1d28e851d0611e407580af067a35a41b083cb19c241ec1448f430ee23a04256852d1d0e0a641d9ce251f4e37e212ec65908ce3a241b894f881bf037c057825d0743109422c425d84ba0e9406f80af08aa39fc74284791d020e84743842908b10e861a680eb0741097622980df815e037c73f842726c9037e1fc8e810832101c29c8d6906ee0dac02d8e8507da11e40578df907660eb474480df075e20a467040df9bf205e406980eb015e04540a690832212392c73a803d1ff208c436186bf1f5e1b5406f825d1f4e39f42978e7287670d3407584630742516c2658e870e8e12c421485291e8606347d38e2485130ebc131c34d0832365c4d640ef87da0dfa032c06500c103ae0758e84815f03bc7418263082639fc6fc8e85082e3a2c70b8e89015e0a246708b8d19c61b6c2998773004a12ba131ce8504c60a26163862f01620114249834f1129098e6708df901de3a0c67186db0ec635b20bec4111d0103ae09c8df881cb05a471240af81de3a0c74283b5074e0ecc6708e7f1d1203ac0728e171cea35a4745853304c60a24743817d015e108602b8df8851303bc7418e85076a33840758e75074e39fc1d98e891c2e3a2c13184170a6603946b48081019e02d46fc805702f21aa40b683ef1b7a114474040af81de3a0c20a8081019e1aa405783ed07de12c478d8e8081df033c07780e901da35a4670803708423a2c211828900d2049c20f93fc8513108474580ed19c20a2420f8e848a5f46a4712441f87720ebc7448e171cfd0a2629784211d1603b40748d6901de39d406786810512107a228c1691c4a03e43f6441f8d6e338402a8f0f0ba239cc343841f02d21334712428988423a2c07680ef06ae0a246528659111e3a2401289e085131aec38a84211d1603b40748d6901de39d41e08451111e174473982890656053443846819d02416473f83bb00c1108e0768b8d19c110860778e7504c603b4670805501d235a401b8081019e108c73f84211d0a0ebc47a86b30e9a14be0bc8df888470eec0778e7504c603b467080e91ad200dc0408c4d1d0a050c2118df90a5e107474083f91e1e143c229452f82f20d3c06780b116461f6467c80f3126a210a211c0ed19c23a140778e7504c601540748d690102033c05a8e870a5e108c0be80af02d212c44f68e248c6f30a433e45cb804a47522e3c36f006515c62a58035043642e41bd818886330c64a684565923e065c5024501a85e1c5c7b0872322521dec89844c7a80a29ba262c637104913066518560897b1dac59b44a782a61a0a23fc20b0e0612ea206c639238508865b7807c827f3264110813e85eb3a4c75981f51a390bae2c7828123610a66266947484430ed41d78ed082df1a2450e41598a361342059c1d11892029e0ac89c080030bd48bf822305520004175816e80030aa41869387016645fc154882b2a0e0c3417a80a70002088433886690c7a444c28081d10ae205741a2886701de1032110d5070aa20004053829903a2057400482a90c6208849804299aa0e0aa41868eed162a163c1654001a6020aa42a880010cd218c4053866b2226088618685410596166424a4001814e1544059917f2a0e195c00085a3162a1e84110921b0b8e4e12110c6572a0e029c00085a3162a45f411081d10c7e047431f84a7182d08869a584bc80030bd418693012a0e140405380010aa245fc11182a91056195c0af80131dee0b2c00d802f0c62275433884a72226163c61440a7a2fe0884a83830d05ea029c14c834500020aa42a886690c624c0434e83d102a2195c23f899f032e2f8a23fc45f0aa20aa40128fcf053a1b140c386510f5e1d9c3bb847f09762e9a0acc4bd29664d2c50e40a7a2fe172c000855101660aa498080b5014e19a477b8630814f02d498082f50cfa189c31f863d02be1b2c4934001a9aa15448bf82a92a0e4c04186865713e6056c00083e50ba23bd426791c70c62074433480f1014e129c08e8c17183e1b7425e400188de4c040ac82a90aa227cc059917f044220aca83830d05ea195c26891c70c6219c433481d1014e04741a288671046103407884a7182e30846118001097a0fbc9e140b3a6020aa434084c1098a131c0598551138502ce49986732a0e1a0427982f50cda)) (q (ReplayFast.packedGroup 6 0x197402881bf10ee13341f49457041606b40198b3d14da01b417f8a1b034e29ea144c193158645343d7872504c62aa412d826b00a6014443b89110b9617cc27f88f7197605441f49457041606b40198b3d05be29b20c9c02504c62aa423485cd26ae064c5ad865102a20bf44f98a6d0f5e0a7ca24426b84b611041318aa9152a47d456184ef229d098e12d8a950cbe13848fb8ac30c82098c220912e84c747dc561914d0f6212c412d863304c6069c6b94263a3ee2b0c8a687b104b6014c258863310ee29ec6b981cb039a07ac0ca893e84bb18fca60846706d60d94348850a84b718fc43b846706ca0de434885ac849f009439b4239833a29ea112c02503cb2ea432841d78fca26fa0d7c5e71a861d942fd41a185f21fba0cdc4f910124ce47a4417f8052023400c808f03ae17ac2ed417daa262b020a4c4f9258904ce68681f51d5103eea208d0c81cb0a3c21f40e3925624f40e0891c81bf037c01581d1052e03944ce8a551682281c55b81c1080a093c61f8e5d14aa0704071897b0fd62ed2071cb9501c62fbc2ff836b207a32c2071ca550382190439d8fff0d5a038c66c40e581be00ac0e881c301ca212c07d85c500c2399c62482d51ce2355c24f80eb12de290a07dca1b116e2e5407d87af1cd60dac092c113148503ee5ca8feb0c9a1944530890106d632c2072c02b01be03940e181d1052e178c07d8a7b10ee1f940f28405049e136c1128feb15860c144bd8ae281f700ac06f94de81d713e407840e5885a26fa06fc0250057297c14b844703a2029c127802b22fa30fc5db92cd01be1d7c276836b1781037e333870d0e4208e40b682b880570a5c0e88447014e30fc1278405176e00ac5f680df14be136c223890b15822d1c50783050b362fd437d87390e76080c5438b0501c7076c17e92648057074422380a7049e00ac5f6829703a2111c0538c3f176e037e2c58ac0815f1a5c736406f835e0b1a034cdb51b8a07ec64f40559c4e01340218069077e15d402a808d23a6001459d82cd127101562ba856d00aa211c03780ae81bb237c95f40af835a175a037c36d06c60154445856d008618f458a88bb033501a602a80431f4602c449d80b7009a2ca41b68363108e15d40d781ad112618f49c6879280ab010c31e83bf007f009c016850280731b146e64007800e519432c8ee300722614168950a8073001c7719465092a0db41e78429130a1162006cceb125e348a003c00d0caa19bc335869b000e0bf424894731e5611cc2bb803906ea3f8c1654007800e0dc49c8811d001a51941dd8993077e04cc4c740078caa1a6c003866b001a0dc432c866f27220afc08e849108e600e41df8297002100e659f8464800f0dc49c8811d077e001a006ce27091a0e5c32a866f0cd61a6c00640118d8a0f52006c63d06ea15b4318939b167e2252003c0ab123d000e05780691ad2000c1f6911e800737e40038dbd00060034741853101c20394740841b088a33343ae400d800e05fc6de400381ca3a040038dbd1d0a000c208841d1d063a2c006801119c200e447a86b30da20372008c0e51d02000c20880ea801b3a14003841f00de3382001c0df1d163a14001841f01f63382001c0df1d16038c73e817b1d0a3a1c0728e81010e001c6de80af001a338401c80d900aa09ac0088002801b001c6de8e8701be3a2c05780e31cfa0494210803f04d60034001412581c203ae78a8e82807f3a1c06f8e8b086e038c73e817b1d0a03947408087000e36f407580af0e9a1b9c0348d69011200fc0b38e25031a033413b8e75065a0684299807907923a0a06fc0df00d235a202ac055024903ee1d2814881bf3a1407d80df02fa338206fc0af076a0ebc7418e7f080e037a07dc0e31cfa09bc0bd8e8501ca3a0404380071b7a03ec670805500720364092cf8311e903ee0718e7d04de3a14003825b1cfe016c09280e51d02021c05780e10a664e943b180fb223d096e1df8ace81c7001c6de80e302ff23640b68d6881c73a140038dbd01d63a0c29980e319c200e448a40e39d0a3a0c0578e8700d235a404488351d1605f429980e31cfe0394740834d02fe3a241e5814882ff05fc8c2414980d205220bfcfc70eba330a071c0af011220d4745818f0866033412d82751cea038c3b087850bf20d3c1df90cc82fb001c1d28ace82932c0c6b4412591b23a0a072c06901ca35a208dc4f706fd039620080af223d03760928df880df05247884069800e05b46de405789623c3a008c0071b7a00360c681671c49001e0088e83000e39fc7428f1519c20ebc0088e831e2a338446c8d69009e03ac4d686b30d721b443b8800d08f2048407c83b2801b3a14006852b01d612b2008c0071cfe3a140758413074e015c3ac8df902f2004202bc0071cfe330c7424007800e01bc670400780ae00340038e8307763b7c644806906ee0972034c3bb084e02bc22b4007800e35a401b80571d0a003429580eb00d20fb41f78e811e36245420a850f1d0d01a60758e85076a26b435e876301a200342958443082a10447438e811dea0392003ce8501d602bc19e88d908020fb47418e81082201bc67080dd076a05f43ae875b0d6e1d3c003806880df013c05791ec80af003429580eb015e03cc07c8df91c4a015c041817f023635a419e88d91d0601bc7ea86db0ec605f44228ce082fb236474180af067a) (q (ReplayFast.packedGroup 6 0x209c33a800503a6208406f83590a96175435389f6834f50ec48f83ef033726fc0cd83f7034e27dc8fb8941142227fc27183fe834f13b44a089ff03360fdc08981a707fe28420d3d3c521da147c4e7419b8bbe19942088405140e182c3e7834b034e283c4fb80252632247c166819a880b10440e789e5080a44144ff44058822177c34e863d243610144e7441189ee13e427889f70c1627fc4f2826b2a0e273a202c1cf13ca09ac1bb89f687ff18e43c787af072e195c50743f78cba197c50891f513fd0f3e1e783ef832a27721eac37701bd0f3e1ea89f7032e28141e7916087ab26fc3f38a0e879f04140978a0f137e04748fb94c11422046407c8025260230b44e743c98cda25ba1d9d15f0cda19521d0c2ff0afd08e6154823906a90e7e31988bc872f00947f5401394fe004c8b0434395c60d0c5d6438d82a61aac8b2438b93021c02057c29f0c61017e2ff80af00bd0da631e8d2085d315041744361847226ea1a0c59514210cf63ee891e865b088c1a0432586ce23aa191cbf505fe2d1a190c2d516d10c5e17c805c860b1a5c93740078b76001a172c4f90e690b7ea029070856f044c262429980a215da0f9c1f319090a566b38d7103e2324a147c4ef05131794352426b82a61402134c9812651093e36e8a0b14b2070455d40e38e62038a119c36513b50896276864a841b08cc15b41e3899e3bda0d7c159041a08940f18159154221dc127849f035e01846478268849f078c4808159041a2ea47b241af83c6056428b8ad880bf1a5c31e85ff062e06bc02f41e58c8e005402941e383ca078c561864114da0564550820d1552137c230865f049e09ac17f8a7b004a18247f586f70f5e054c27c8777096e13fc931426b958604a448885f304d63bb20f1cac304d6093c0948eed0be605645508877000a078c02985730512127c0308a7d08c90a261068159175245320f1c1e5025218f40f189210d3a0ffa135c3d1158619040f28a6d041a2aa40ac8aa102a644a43bc87b104b7009432641e5841a04a443b854b03ca018c44f913b0be6096c561868506ba3c6c01287d309fe123a12dc7ff03c9093e094854b0bce0834554815915422ac456c8183229907961278159154221dc0f2849f00c2096c34a90ed0a2e32441918321191e0332131c36d00a5096e561864102b22a840f2849f00c204a41068aa909be197c012860906da1bda0f2c02502b208340f2424f82b20834112cad90449073e31e81ce841b0564094863d0bce093c13582f913922b6443b820900a607341068ac30a96098c27f825b0fed098e094820900a609ac43b826284d705645508209152a13ac1068ac3049e1bdc8a7815912822b62127c20d158605645508209152a13ac13586f7049d09ae1068ac3025208240298877047229b41358a7b02b213fc69a850f15b109ae43b81290412014c131c1cb039a0624248425b8be64c1c45d420d825218f4106854b0a264e32106c1290bce082402981bf02b22a5443b8ad9041a08e437b8a1b04b64314085820b157a009490c87af01264efa12dc1290412014c02883e910ee04a4106854b0c7a21cc9c642398a96018c0e581cd05620fa4019420d8252152c10480530c7a21dc106866d08de14849c6868f00be0b9455e84d90c860fa411c81cd117508e6536866102b22b6437b8025175d08360948a6d0cc200940ac8ad90a962a841048a9509d6014c31e88771bd210c49c683e901fe222c4b642098252152c31e887706f60d9c45d41e382520564550849f02fb0db40304129956e04a4558917b041201840be8abd25d62adc0948ab122f60824030817d157a151c3218159154218cc43b87af0f6a1eb43c8879b0fbe2a5427c8f9715861974404879d14f62aa423084df0c4647c414f8a1b000a0dbc0f1838b072e161c2c281db0be60b2c43182fd006647542398fe884130564550849f0ca21ebc3b387431ad6441454a417d873a04a4558817d0b3e2aa20bec64702522ac48bd839d02fa037c0028a7b03c705645508495092613fc28b862f15863fac8ea840f03270bfc536417d8b3e2aa40be8041859a01020bec81d158619040ac8aa1127e1b14327412982fa08e455b815915424f3407b8a95157a4bac3d7876709ca126c0008a6d138a286c0c98ac303421e5c49f81291ac1064e00081591542126c92b8d6b08de520c19283f701fe0bf49c386c482fb00940ac8aa109362adc07b8651152a1ebc3b385511ad611bc3f0817c83071184491417d852a2b0a0acc25b152a056455884e701e206fc012817d04122ada0bec17d06e201820bec1591562096c54a8025094a19443db878d041a060a0acc15909ee18fc43b81e302b21e0c27b848a82b32af412d8a9502b24b9c55b8371073d056655e864302b213dc12d863310ee2aa40be805306e20da454284ab0b5224fc3268d470f62072c6b9417d84b62a54270865f0c8e2af4321844102fa18220acc25b152a21dc1318aa904d6014c028802503262b0c32e8289027a056465d84ff0fa617cc9839457035a00cc1478a7b05fe29b416e8298851f069c89141598512064c561865d004a096c135805304c62aa454a8633051e17cc0ac81cb05331bdc888415984c62aa40c9826b0bce13dc234854b02b20fa456187f709fe197412d805300a206fc54a887700662cf41ff84ef10f2069c37b428f9dda) (ReplayFast.packedGroup 6 0x2ac205fc08d011e02f405f90e0827f04fc0304119823207520b5c005239e0c3c293852526de239c1824123a01e096208cc0310bd6156410d80e281f3013c023811881e719dc0ea8b34815b02b4027916d1172026c15480ad0c5a0df41bc91610bd61ccc78d85d50be601441b98cb91c2e03c408583b315ee32a496687bf17c62f4c5fa84a71609038e2eb843d0bb502b604d82ab055a00142f580ad166a1b4c01940ad813618b4056952502fd02b604d82ab055a12fc0ea40a5864e534204dcfcf0a9615642f5800508ce18fc1f7802706e6075459a8242812b070c52a4027804e19a4a3583bb08e61b2c24880471186025404d85dd0ffe33c204dc6730c4a19a4338851b0a8630d204aca7d004e18fc8368625005a11cc3658047118612441568095230243048ca40958c4a19c405282ca804f011ca3583bd013602540a38027003611cc01786cb118e0f84a3282d481370efca354095812a011c46184730922063400d8027005a51ac365839907760efc1de821303c222343ce8797099a026c18887e3015a038c2b6863d1c1d038e016906d28fa17c404b8cc6815b0c4401681ed136e0cd421f409b808e11cc365946b077a0efc156801b005a4e1c16581ed236a02dc13980ab066602b471984870136298c0718508815b00bc00d8027005a18f4713856d1305025602388c308e612440c6863f22c245b409182e70f85011e23982ad004e00b404a80f328d61b2c1df83bd015a099ca3280f90d3a04741b583710912011c719835902ba0c44165823d014e52bc7388d15133d03e6079946b077a02b4a3284730d960254156802d0642240a056c0f3003600b404a80f9015a047207cc0f328d60ef41df8027003600b41cc84730d96124404a80f9023a18fc1b5837109120f840788657266a07cca35865704260ab40168e0f0a8a05ac16590ab21be21a4a578ca901b215844cb41f388e60ab4364416b831e0c5419885c9203d050e4c8895e81e70254239802f0036009c53e8b7d1db618fc27d869102a903665c28139028502560178027005a351425e8a7d005a006c0ea946b077a4e441df84732a221244013802d0036091404a802f1a8a04bc25782cd1c4e41b426283ed1c4e0e9415680f3005a0b2c0c780df295e089c0028df519b639c40b5817901b2323413a907103e6217a04ac02d004e00bc6a2812f055a03cc00d81bf096e051416882cd28d60e4421984bd074a09141de8e2720da131c165818f012a0ffa0b5c5f104b2147404b827a812b0fb40df878104ea033406780e703e600f40df80df295e089c9918095191a1b0c66086d502d5131e0df801b005a13160f691b5016e09cc04d88b301bd12f653e8926896f06fc257c2ad136e00bc00d802d004e3514a3583910866517c9fc839d0ddd12b631e87f115450d2ea92834a851b190c32687af0f6a1c643cd828d056510a62148ab089570acc0d7445988e2124a1a5c34b08b1123e1ba8363112a18f41ce85b70a920f3c4ba445986ea0d8c44a836d0c7a152c45d83930f2606cc165434b86ea0d8c44a836d0c7a116445d863107261e4c2f381ad100225241a5849488b315b42b48e2680ab18f41ce85b706da00fc1b18375079e015479d8847271202c422c40dd93b2241c06e860712b50e661cc946b0c06124a1a4d0070691122e34e8504890f266c2d38994852b202c0cb80e283e70a540f98c8303f2357a0f9c1ff03e5050e0a18cc0870b0dfc1c2804b128d11a60e285a70dad11962d38e3c88bb11bc77b409b813602740029076876b0ed40304457875e018222ad085213e0962228ce33232d022e0458eda888b3d3c57d444384ee246a21fc781066510c66db8d06885b199c30e87212a1910a67f38afa8847152c060889316de131a045c02d004e226c49340898112363c04581691c890b8e171803288431e2415c441f8c2a096a16dc4ed0226071415c82db097a1c7a20ec7ff0d09090631c82410e36199c14281bf0e565044128441b838a0cca20ac2f90ed9104e2a58487174910463c8840f838a4a321fbccf906670fdc108c405136226fc0098a0509d208440828a0f289e27dc01284c929be0ccc4f2440587fe084408289bf0026281417c8197123e0b4c50787ef06a6009469d433386ee281a108c40522da10441548211141e0094202845d13fe197c00989bf140a13a4078840f037e0e7a108c411080a004c32b89dd032a247c168821122da4144199441188220fdc5074411802610444f389cf080a26fc5028413094a01841b880f10c16254a209c01313ce26fc012866126e2194430587af134a014a208c45d0809103e305835513c910164df83f7141e004c50287c713ed0fde1ff82d307ed0ffe0098a05033a27721fbc0130ac90d86a928360807f006c01f43ef8aa2155a05dc2d10175069e34e81a6879f15544c5435b835e2b02005c60100150d6634e89bc869718ac2bd42e38bd633720e9c3a51249069e05a82e280271e740d389f700262a020d3c9bf0026284434a89ff033648c44e7419b822611840a9835b28aa33d2009c9ff0336277400989cf02a60bfc4df8cf5020a044c8b089f68027069c50783970f5e1c643b389bf002613fca6189a713ed004e4ff84e30552069c5078397004a1cdc3d787770b961f4c17e85f303a6103c176801313ed074e1e7891f05520b2c2ef84e30336))))) (q (q (q (ReplayFast.packedGroup 6 0x2aa452594df179d03de030834b246200945e78bcb171603dc0568ba6841319343d787191fce055c57441b58f8e27c20abc1130f8e0ae40ab8da8831700141874149829207d41008e968293352c75c409b874e0182043c12311a9021669394d2810712840304081952e024c50e407fa79e2a22033c1490c8e0d6c041814900fe1ebc190825b0c8623fc043873903160cbc17e81b50136009432886150102021403381bf0382213440d849b1029062e1908305010d026e043814900fe1ebc190825b0c220e5c0128081013623e4145882c8137021c0a4807f0f5e096c32188ff004a194491781ef11c6126c25288c912f6118a043c14900fe1ebc12d864311fe00943288397010e2144917883d0936129441d897b106d021e041814900fe1ebc12d864311fe02b4917814900fe1ebc012865111d2126c4664083829201fc3d7837280ff062c03f8149010e06fc04182090ffe0e5c154809b11a1082604381bf0106062c39282091d3602b44434209815a2172043c087031601fc38c81490ffe0e5c12d931b10f9021e03f8149047a096a041c08701061ddc894807f029208e41048235072e238211ac47903160c241048310831701fc0a4818b046e09cc1a38399046a009413182e0846f062c11b883b04ce217211bc149037e08dc131802500fe0b861f88060846f0d1c0c5c18b046e212443a81c711e508de0c587070102021413982370bc623ca0c5c707029221340df818a84e701fc38c81491066090e20f82b2847b1c9438c8083010a185417082b310a5062e1908081010a21249f5833280ff21d43928e9b112208f40c5814900fe03c44e6933e847b062c190814900fe0cac32383d4831702b403f40af86c20d5203fc7ad1df21c9403f80af048608f445f8359110e08fc0c5841d1191062e0a4823d004a1eb477c82430f721cf4462885d0eee1c640a48083010e062c0df82b3116e188433284ba847b02bc3bb86e1010602041398209195608f2139c0830dc202041d9418b8642062c1884209864e08240a44243868e090c0df839904e608d60df8707064205243238081010a08d4143821087331c1c1908081010a20ec11a828710290d1e3838321010223cc1a3883b240620521a3c8f30e0e0c84040808504e6207c901880284e70c9c41942438dc2020c04082430e0e0c84040808504e621749f6881484e7052402987770106021c89482730b9e236a139c90f010e020c3bb91290292014ca3688da815f05241f68273073202bc1a3805311e50d1e04187070dc202040df8347195620ca057c3ed015e08e60788148815f0fb41f787770e4a01fc041808510da08f431e854b039a072c11c818910a602bc17043ef864e0e661f687250e0e052403f88c900a606fc1a3883b10ba3a6c11c8886868f0204042885684e71d4c1a385e107da1ec40a4802507de2174468839929be2b8c13987ff10750fbe0a480250b5d0e660a4863311a247d44a688c4872306fc0784373872e243a190c3210292191c479887506e607141084373915e21d4041808524a60004448432186e60c840a4839704b62404487437386660c840a488e908da2214030805511fd0c8619088ae86b33a6c42e4347810e02042f09166864f1b84041808119550c463bb87250106021c11e83271d360c42193c7770e4a221c74d823c8643000444887af0e4a3a6c0d78148862344a4444423d8106021c11e430f843a10742114243906632ac41d423d90ba44a44304149847a22bc12181491091090e121887503820cca121c87504860c161438332848724240408085046a1c247af82b9033a042418793a30ff505260568305047a0d1c1828311047a05241218bad033a2282121c24311a622940cf87f48293242436681488487020c043808104850c160a4922d029247dc48481490106021c18286df1ec21c8c19091290972217427f8e9b25960c7c443432182920c444308e9b24622222182c8cd010602041f741498622020c04380810292238405688d122521df4372832682930c144748311047a020c0438081029222941b991290efa1b946558854829305240418087010202141ac84e306420e448b2838d0e52117c3718173020a3634466439192121a6431d807f000a01744a784f7110e08e44dd432186b2020c043808107e505261888e8f047a020c0428391114a235c0a482f710c222248b287271ebe4a0440b4149862217ac48486990c7601740a484f711820c84462439192121a641888e8f0c76020c043808107220e64002805d09ee23241f9d1290efa1b941f7ccab10e90e662718083010e020431a85e10f7e1f147b0875709720fcc27f843b0a750e461cc877d0dca00142f58909010602040a48391076732ac42c43998106021c8948005072317ac48486990c7601740a484f7117d0dce11e80ad11410c160ce830486b30c4446d43479a5e2152193ccab10f90c4611e8311115d0c8604380810bc225ac3aa83f4862306742f589090c7608f404180810622229c34c84f12282220442a8e9b0e521b8c65588a122da0d1c082889d09de05ca188c90911d20654a1d87fa861f1a644744305847a22ba023c047118509ce0418085117e221c432885c84cf070440a4243a2521dd4655423d8cae2422109c58f1df507ce32380de83df191c01294df06b5078616684dc831b160c0f7417f888a) (ReplayFast.packedGroup 6 0x9cc53542898cc20a22133c49f04cd0a2603f87af15c64dd20f0d3e70665073e03f87af0e32009402981bf039d069e6748a9b29be2d5202ac015034e191c02a923105f6283406f4055835e48c49168025034e03c40df81cf0e421ee402a41cf839e09ca0d3c8310ffe03c403f87af0e32191c1ad81a1837e03767f389550571017e20e80ae803f0d6ca6d8b04802b207400a8697062a0bbc02f801f002a0da43cb80ad09f9017e34b8797003e33c400a84150c8e0d2c02f811d11865494a6a85c30649017e0d080159cd2181c00f805f0c8e037400a91b1062a4e6c16540f3a16a497a06ec797003e014c06e880f1efe1e4a06ec01f0c7a0b9a01cc68f086e1a3200fc01f034e20742f480010d2e1e5c678831513b200941af836b29a2078408e88c3007203cc17c815501ba239c04b81230b8d00e600f81a706d6078408e94d50c8e16f40128038834f01fc73486070f5e276400087970cfe007c1d280a90cbe03c414481a703a10a2607881bf0e3218cc399824d0f1e096e2208fe708f5093607881bf0e3218cc3c7824388823f9c58041f3901610a20aad1e5238a093459a40f381e6028465a8bd881e707bc1668c8a803f007c73440a1835e08945da408981e212741c14047a63e0e1200fc0a1003e181404480f1008e47144734047803e0be402340898c0a007c2f580a101121a5c17c80f311ce0c541a240f385f200a400c80f312e1028634b831881131a5c00f82f9011209dc05040898856007c0d3801f05f2154c023401fa9aa5254012881d003e011c33d808903e605544b241f383a20a547384089862a0b3419f4047862a1a5c1a2401f87ce39a413b881d0e1e02244ec94d5292a118c00f8031074607ca00fce69103a1c3c04489d929aa52542318001008e007c1d18e6904ee27640f9d02d25421e8a023c0890f2e1a5c6788047060d022640e8025292a118c17084a50111069e17c83150e0a069c0668029003203cc8f2824d2395073e37b8fe713d5061e2d8820481ef071c07b41499dda29f4029837b119500360a4800c82b30c7c6f0413d89f2073a085c07f0f5e0094319878f0e6e197c5ea407f804a096c3218feb00fe02b408591f7027a297455f94df0c322faa09ec07f021647dc05680251fd6298409e807f021647dc0128feb02b2537c5f7413d80fe042c8fb80251fd60ddc426813d037e2f5403f810b23ee02b40128feb09c6061c50f83d304e5061e03f810b23ee056412d860f004a3fac319824302970a245d0410b804a3fac0858be5029601fc0128651094a25ec030414b821601fc05680250ca2096c3218feb14ba2f840f784a517d60dc45b9410b80fe02b4012865104b6190c085814b03c229940c38b65149e0d2c0f78bd6830f5354085414b821601fc05680250ca21294030834b06d60f9a085c07f02b2009403f810b109a06fc1a58377015a22e42ee854d0e663c6c99f82730bbe33ea085c07f015a07ca03fc18706220094328807f0296192203fc311004a194403f81870bba2b8c7f58649074a0e74054849509fe06bc190849b02162f62190c1af15c62ed4085c25b0c26191c10894d7038a177c1218779276e042a188c07f04b6240412d8643004a2abc3284187830e01fe12d8643004a3fac5f980250ca23fac03f8bc3093e0182184c1cd04970dec029407f873a116402a807f0496001459a839d287a51ac184803303d2041a184c36f01e1092e02a85f101e101fe02a88050bd601fa122c39d29e901fe0d78311037e00947f5807f0f3a2f5418484df073a096c30986470422535c24a84930486092c27f85150ef20dbc25a824507a206b49a18aab21a90c460a580251fd62fba0a5c39d00aa00140a5863d0bde098c01f8363167e222a184c0251fd62f0a03fc0250ca23fac5f34055804a194412d86431fd6191c1848055061200947f5807f0f3a2f5426f8bc280ff0c2412d8643004a3fac5f9807f0612052c01286511fd6191c19085df017e2f0c24f832700c101fe184814b004a19447f58647062201fc43f8327891e037a190c25b0c1e18cc3528f5f0612009412d86151fd6191c530935f04210c460128ab28613096c480814b004a194432386490696037a0c3c90104b501565ae8acb113201540f78bfd0611052e0c382cd06220094328825b0c863fac32381e116ba2b2c1ce86cb092a51ac23784712836385453b81e91e7601c4644814a830f0c4401281870ca10c4602080251fd62074587865086132f740f78a5285c320fc0f788e484873d7c3d8824284e70e7c307861b1fa1099e2528bac80cf019c818424980ce1aa211ec0671f6d08e603386ce846f15cc731417d89c61c8c7b0815308fe44c207bc5e30b1503962be867b01c902a65ea80f717a601840be8aa9277a2f449cc8bcf13fe48c457a8249106202a20bec65717962cc43498f27033e0b444c340f782fa03da11ac7c7174d05f640e8bcb032e07844c340f781ee05f45548af500c208dc63e823d04722f3c11a8aa88473014c0df8238847b31f40548053037e0dc40128208846f2bd45548237069602a211ccfe70e421ee412d423797162f2c273871b037e014c5e78235a9ae0ffa0bec0f702fa2aa457a8157054200940568ba70f8e044c3e040f78ffe03dc0abc025046903de07b80611552009413181bf02ae0dac5d340f781ee01841a581f2846b)) (q (ReplayFast.packedGroup 6 0x13c1dd85a329ee00e631e863f20da016c046802b0cea18ec3388259191203c40338c3d181e306c5c18081007205ba033c08d01e219c4015867504b218f431d8067014e3032033c03d04020234078863b1365016e046805b180a321c1fc806680b700f402783bb0b4653dc02d808d00cf2fec0158bff17ee08c4338867504b218f431f906d0c763224078816f17f1016e02783bb18060d3420c808d17f600ac5ff83ed080e2fdc7fc86bf0e7e0f5a027c0c3007b189c01e84271f6500f6033805b011e019c01e808d009e0f1c03540b383f6514a035c3a50056319c62481fb01b600ec03586b30da23e94a828c57025a00ac33a8671036602cc0748259182a460406b40b3867230cc06c8fa71871013e03383bb011e019c1d2808d005619cc33a86690ce203546338c4918e207ec06d803b185e06ec31b8c73009e02ca06ac5792a11023e31d863d181216f41228067811a18f431d85c51812312463b808f02d100f6046803d00ce0f1c6244067807a019c1e38c0880cf00f41d28131005618f433a86690c7600ec0338c5f18da07ec06d806b0d761c541a2812280cf00f41e3806718dd016e1e38c76807b04c4046863d0c76018409b850d011a00ac31e863f02d22ffc6008c0304c2016c1bf83f9080e0fb46028bf7083200f406a823102f63eba0b4c061005618f433a863b0c7e19c41d78c5f06fe101c0fd83ed04b230441188d59025e074a09bcbfb18820ebc6234131826218f431d906a826331dc047c6730cea19a4338808f009e30bc31b412d825a3162095c1fb0a223fe2068c02b01b603446074123a0ea089c06f4067981200ec0158c6703f60984339863d0cea19a431f867102f6019c20c8c73190e0d441fc8c15162205b431b4067981200ac63380db00ce0ebc63b40ef805607e40fb8bfe81a714740e840cf980e18f4719863f185e37545fc40c38c7a18ec3d040b38c7a18fc1a883f9070d023e31e863f0776422a046c051005618f433a863f0ce2074424e9115070e101c0914039838e2ae2015c02b007218a480482c6805700ac313808d0b22124a046c1db00720cac142863d0c7618fc0478335059a02346378c3302f602cc4cf893f066604ac03f86d50f6a1ba437e8203040e07145b587c712f902ce33986750cd219c409b81311812439c31b408d8c7600ac31e86270119023e015863d0c76189c635808d8d961e8201cc629007209d42d24039805618f431d90f1053641c46c280cf007209140308c450f4231d4a8a8c6b0b320b5415f8c7b025e31bc619841704de08f201cc2450c7618f406f82270c7e01842e287a118d631d460a8c0905aa0edc09780c301de3562015c63d0c7616f431e863b295e00ac635833518de05ec31d808f17e2189433486710166089c14880390192534478e800f0dea31ec8da88670476315c60a8c4900b2160c01e80d318e20d5c04685f517e9023613780c91f5e08e41f6878707d612c42918f0118f100e6015808f01660a446358335011a19cc31286290cd219c44738039001e44cc5df8867182a058406bc169187102ce31e863b016500ae046863d0c7652bc8088c6b05aa04bc619802b02f204ac7a186b901ae09dc1fd8d8520e2096c6048c15074a26b206bc66918f61a34345872f057e208c4ad8c5718ea033c1368417047900ae31d863d2022023c01586250c5219c4a4283812276400c165408f811e53cc31f80090c761a8c3d7835b13522eea047c63d0c7652bc312863f001219c4a02800f011e174463d91b518ae160c63883890776174463d858318e209b463a83a510ce305406b823b189206941df8c08847718f411d41a5834a07c485090fe811f18fc00486250ce2189c28d86f520661752046c6250ce2023404785da84b701848529514831702fc0c542258a960c2403f87ad1df21ebc38c95250c7a001453e8225037e072c13942258a960c24a92805308d615c417141e189da0ada0acc2971ca901569138f4e801300240ac8bb5035e002402a81e1044a090e3e38afa844b01fc3d78719285e06ba0acc1af0012015403f87af0e3207840ac8bad03df50bc57d415980fe1ebc38c81af002a056494083fe82b305640048aef03c3005432387ff01bd05660d7944f00fe1ebc38c81af0c8e005400480df0ffe1014940895482930d0c55840a980fe1ebc38c81af1fce3362004c00903ca06fc0d7807f0f5e1c6415c8fe712aa01fc3d78719001207940df81af0a960acc14f85e710260c7c165400983de002405485ff035e350c10585490c7a0154571807f0f5e1c943b381591d5e07840a482ab0fb60b2c22f82fd217e2b6c23e41499d5e01fc3d7871902921e2c0df9361059505662ff8159258219bc174935c83df00242ff81af05ba218c03f81490f5e1c640d040a98bfe2cb2004c0550012118c1338025015206bc11281af00aa07bc03f87af0e4a00945718bad0abe17fc2a88a4317021ffc06087e1071e2bba054c00908c60154323826715c634b2004c00901e2074403f87af0e32015400480f1037e2b8c3ff80a90cc6096c12640a995c6187c121400980fe1ebc3bb83a50cfe1f8405480550bfe00241e88ae3073a125436584ff08be12d2170c08d011e43aa14ac2af1231078603f87af0e3206bc52181e115dd0a2652181ef176909ce159829f0725090e03f87af0e32009457182430512) (q (ReplayFast.packedGroup 6 0x17ac12882df04ad06261b7823f07ca07c40c48b1a83ef06bc03f87af004a104419941f184360b620f5c25d220a042a0eec4d10071069e77c83a0821700940d3810a828b051432380f101be1274056931e828b191c06f80ad028a051c0b6c58d01e10516323802501be02b42fb8145002607742de8de31a3605b46c741dd83ba1b620e9c009007201fc3d88633129a042c566927909be54a44f141c9800a01720e3c2ad27f106ee5588bad10164ac20dccd8f02da378a0dac11319e9069617b93370f3d06162f884f901a105fe3ce803882f73b8c28b903d1c2e1252092c1251435046e34c86790236233a0b8d1f50071008e01183c882df008c18b41698046164a0b3c023100d057e011869080bb008c02e415d804641820abc0231e7905260119096826f008c198413180461d12096c02311d904ae01183928247008c4a240ef804624da076c023261103ae01194aa81d3008c44140e38046383a06dc02320bd036601190f881af008c9c640d5804622ea069c023104103460118f48819f008c7bb40c3804606e2059c0231e9501ce0118f32807f008c33e4019804618c2009c07f0f5e1c640d780130166006401f8073037e010c84f8fe7016e02d424580c312a212a457d40c3a2fe02b48054073807e02cc1b5815c807f00fc13180c3002602cc00c8015035e06fc0218f55213e02d405c80cf061a45fc93681ad0d3a01cc24889430a51033e03f87af0e32108201fc0c3002602cc842803f008607547aa909f0f7a06b40768aff22fe121201fc0230186004c05980cf12a24c041df950b007e02d44a1815e8187004c0d7807f0f5e1c647f38f4f037e098c06140cf894612a45d680eb0d3a3b62061c333038a48a2059c64700260b52039c0230c5614da009c1af0c8e0b340388073077e004c24a80b101be098ca9285e72016448c84d842f1dea09a2058c5eb0cb61c0410e838b106a2f12009c49509fe02c403f87af0e32004c0618fe7083602ca061c02315c6002403f87ad1df21ebc3bb8afb092633bca1e938d0936117c01c810b15e2177c15d40b380120a8405940138162004c27f800901860a845808b0704c6172c02682fd287d030e27f80b100260024059c07f0f5a3be43d78719056606fc131886a802701fc3d78791004a103c00940b1877e22e2057c2a9015d006600c80b11f45029ea9280e3035a07aa048c49f0d5e26ba047c4f5007101ae03080f308a642d41d8404585fe090201cc06b17a600e4a1d8044807300e44c3408d81ee151c0b8828a80d72aa403f806b011a1eba035caa900d60ddc0478045007203c40e681cb11ba07ac4c3408f86ee03c40df807f0f5e1ec438c82b30c3618cc525828f171500e601c8195166102364d48ba680d702b40ab40678e421ee403f404580722cc40ce8bca807b196c154805e807300e45e58aa9008a195c5e9801517aa197403f87b1004a1eac01e80f1037e4f540008ae1051e288a01ecaa9008a195c5e9807f0f5e1c6400a8bd500d6000401e807f0f5e1c644d1806680d7008c27c85ed149608441d493e715e9019e4fe8af280b7008c1724045815a00e432b8bd317962aa49158ba700824c644c3403d9492288c65f89aa807314ac32b8bd3002a2f5403f87af0002016c01e804515ea0a74525840d134600e41bb8bce809f54940274045807a016c000865717a600545ea8641004a08240da81c1008900f602d80ad0079016e32b81af17a5013e53e837d0edd01163e38a3e807b195c11a8bd280731c4452540358ab200b411182af052a00d496c40378f5e1c640b382b88057008c3e984ff0f960bf4320864d0f5e1c642f8867d09f22ac45d6814902260ad4030817f053e0bb43a88ad113d9008e01580230c4e53c2015c0230c7a18fc31380452116124a011c63b0422013c01e8039006e008c02d80cf0ce200ac33a863d03a2147400e82551c6618ec31f950f040207d46298c570b8a019c09784511832050462a4067874a315c2bc863f0146321c6278c51206a04843a580671831016e0278671005619d431e80390046074428e801d04aa38cc01e8579006e18ec31f8c6317fe312ca8780ef18ce17141d2951b190e3194630805b206a04843a58c1b00cf1af49f7405b805618f431f812f0282114460d404f809e06b40289114809f18ec01c82110047013c0118bfb03ea30ea011c1fb0045013e0158bff187a07c4625403d807200ac31e863b0b7a52bc6048c6718ae07d41084039805618f433a863b0ce200e42de94af236a3024633803d009e312412881fb1361013e015863d0cea19c40d580d2807b18f411381d10056319c624822918b100ee1ad833303860c2a01cd4f5007a00e42c88c09066607ec01d8c48807b00e42bc80370056319c6318bff0b22163c62f8c69009e303c62d82bf18ba30c413781851f9a00f2027c02b007618f433a86690c7619c404882590692037a01cc03b005600e45ff863b187a07fc108403d990e318201cc03d040200e201ec33303fa2fec01dc051198900e631d8210806f00dc01e85a3009e0eeca7b40378072019c02d808d007a013c1dd83a500560fb420380d1006e317c61e81ff039100de0688201007631046068037037500ee01d80b30d661ad439f86c11ff2304420c834d07ad019e02d804f074a0234015806707da0fe42038c4318c204ac6094067807a) (ReplayFast.packedGroup 6 0x245cb40ef801232a2076c009176d03a6004844681bb002469b40db80120a9a06cc009109d035e0048f3081ab002443d40cd8012242a060c00915a902a60048b46814f002459040a180122e7a04cc009172102460048be2811300245fa408780122b9a03fc009144d019e0048b0480ab002444b405380122742027c0091439011e0048bc0806f00240cb899e804b002452f401385520062005c4f90291002600480ad006d0026199800900c216cc0058053052600e4048804e801300dc0098371001217ac023800b031606bc02a87210f7200943514055834203c2029c04701e206fc00981af006e17ac00580090316013c02986a30f5e1c647f3824280a700dc2f5800b002600240c5804701e206fc0d78ab51ea606042b3404f806e17ac00580130012062c02380f1037e06bc22580090d461ebc4378aee808f004c1b6800b0c8e170c19980610b66004c2a581af006e17ac0058e2706ee06fc004818b07ba1a8c01c87af01221c641129136802700dc0028155035e07dc03f80ad0f5e1c64023801301e205b40df8e33093a0ae4913814700e203a42378118802700dc05680250016191c00985bd03ee489c08e80370c8e378c6e6898d030a0b52009c04700fe1ebc3b38719006e02b401280050016191c2fb804f028e004c2de83a51bc606e470f80f502f20efc2008ee71e8a3bba027c03702aa06bc0fb810503123d3c15a8b55053e1d248ab8aec808f00dc056804711462df2023c037015a022402386470016170401281f7009e2d5c0a38b030371013e00285eb030a051c581804104e1011e323800b0b82018401281f7023a489c4ac8de280832c0c8408086806f06bc01b807f0f5e1c6419981f70c8e037c52a800127ce2c0201bc3330082070401b804706ee01fc3d787191fce2b9427781ce808f00dc19980410382019c06e4037808201fc01280010a96002c023804f06ee0f7401c922b066607043d7871905660a8c152862105721ee439e87770016044c0878bbb164e2f0c543803706020c0c0cc84bb059e0e6c146404f80820ccc0e0807f0f5e1c6415c80470566186c3d880250c66206456b814b0e6e044c5f440478bce152c00581e51026499a020c00b066601040f28a5b06ee06fc44281252559010602087d10082152c52887c7039e4cfc521404181e23dfc0df854b0bce002c199864714b622143d7871905720414092810906e224b42e1916d0532029a00aca5b050e2d0a005c015245e013c0058041053e01fc3d7871902520e44159404180161544170804700820182023c36f06be2252020c04f00fe002c1548041002a011c0c2805303ee2ee45938103153d014e012849f00a5011e02781f700160aa41558041053e01fc3d787190aa209f41f2810b035e02a415a811312ed010600a84f90aa20b8400582ad055608ca00ac00b055a0aac154829f00fe1ebc38c804f0aa20ccc323804105c217a402a81f304fa037c18383e5002a00e4023818306f20a2202ac00b009e0154056802503ee191c5ab80a080ab18bc365405383ee0282023c1f714b24d7c55d404180160aa4020807f0f5e013c0fb8b010cc20932020c04f03ee4cc2015c019113e018c1ae82f700c60874076400b80a6010402a800b0bd2154417080d700723f3c00c845f00fe013c023802b016a0e2c04c402b80a6010402a8047000a17a42a880d700723f3c00c845f00fe013c015821d013300243d68ef90f5e1ddc38c81f71a560aec5d681ef156100ae02a855105c2002c06685e90072002403f87ad1df21ebc3bb8025009e07dc32380c1231217cc34f8d2b057600aa02ac55105c202dc06382170c2d011e0298041000a15440c285e905c23f3c00480d701c6013c323805502c6011c16581e902560dbc04c85c501b21124681895703e2154400c80d50ba5036628c8190808f154406b80e3030a015400285e905c2036c7e783292832404406c821b02560dbc02340d9800a154406b85db21120ff429d4055843a08bc4cc404180a615440278fcf01ae006422f80d901de1544170800900fe1ebc38c804f03ee191c0f580df035e0004020805519b103be03f87af0e3206ea06cc5e90aa200e4004807f009e07dc077405380a603642a880d71f9e00642a885eb009e00e422f81d3001201fc0fb8b8f01df248c5f740d98aa2035c7e7807f0f5e1c6402781f701e206fc0e980ef0882010406c40ef81e206fc03f87af0e3207dc220814501b3489c15c4053809e191c1f380de809f1544a92848f009e014c06c8fcf01b6433a06cc04f053e01fc3d7871900a606fc255404f86f6013c06c800b2a4a123c53e81f901e603bc23587f102be00cc66981371c2e05a49678eec826f087c27c922f0bce38543588495031e04dc19440f38ae6036653e85e72a4a1544713829906ce0c94256815f162a2a741e740d5891a14ea027c5e72a4a123c030807f0f5e1ddc53e80250aa215e40278e27053212fc571826700d60d9c19284ad02be035458a900b034607a422f803907a2387c74f8e97097609947f0406b80d6036415e80f2809f013c2b98052809f013c2ae952511dd07e62c781e90a79013ea9287f1009e15cc2a880d7007200242f39525091e018401280ef0ff20b2c04882fd17864a9c5d6404f86ca013a0e3c02d038d040e0818aec81df152ca9281e508d6092c19680ee83e3)))) (q (q (ReplayFast.packedGroup 6 0x140054039804a06745934037804a0f8201acedf0001009632b8000803705740ab9420801318d433387bf0ac21cac0d340018032002400d8001011205ac01d40018cfe006c000803a80370d6c03380470cc20094376400986b600d411380a9026e009407992b900ce035c00d8009014e014a01ac35b01e604dc01292b9007900be57184df02e1009601280f1004a00bc01b801b00ce00d4002835b01ba052c01c805c80a706740484037804a03bc2a580cd006a00bc2ef8093006e072c0e6814914fa00cc0c0834f0ae60d8c03587a6806f009407785df0a9600bc066803710020d8c1ba8381112a041c0954037804a03bc057806706b60a8401a85df012602440238191150500d61ad8025006e00d40334037804a02bc0774035837e03ba012c053004a03b401a800100cd00d601b802501da01540c2803506b601d40234055804a03b4029801b00ce042c01b804706b6040c0da80750a0e054401a808f030605b40c54053806e00941ad804701da014c01a807507860c6c0334053800a029a000c001003500de012805301da0614048853f006d014e01280ed008e177c1ad805301ba113402b853b00ce05b40a981b480a7001417e870100ce042c09880dc80730524023801f02161a7c0da816d00710096023866506b6040c029803b004a019c2a582a100aa11840a9817d0dbe1c5c106817280a70d6c02380cd0bbe050c029806680bf4f5c116873a80af006c34a805a80ab05240d7405380a609ac04740538a960deca17826b0e2e060c39185db0416086c898815102d206240af8032806b04f404840098012007e09281490921002600f852b06b600d4084802f0cc20a848fd8019008e03d41a5841b0011007e048801900a6007c7cb4053812243b417e80a102e213841ad803503ca014c01287b3227a1672029c09129aa015a024c10d0a0d00d601a803d8076019a01ac7ff00cd00be06680ef01e2152c01a802f00ce017c03180c505620abc0c08084805f00d4078835b0bbe00f40598155005e011a01ec03502e2037201ac0350e3e1dac00c804708c219940818482806b006402380f101de0d6c0bc826b00cd00be34b819b024a4842015c51d03562c3200dc01b1022087417b933704a60aa48ac92df0bd600f409a90e103c601cc951401b8552456410e82f7266e17ac05f802b003600bc0ad8035013a02e40b740358bd602fc01582a922b20404380821d012e260405883df20661762015c21d05ee00ac01a83e3196500ae154821d0bd600ac11580490349013e1bd812a80770004154835b009e037c0128333015203a40e082b90e3a1c6437e870b0e722eac54380a105fa17b416581db0406168c01d404f8032040a01dd5250a9622d40b34027805a0abc7ad81ad25ba5262011c7e924fe0ed43dd40198f5202b423380230cee19b426d815509f6009c32a85a3009e2e540e1865f192e151401d8018809f008c27b80270cae19b49d18b2e807718b415484930b4204b2013c0ad08ce2624011815509ee19ec233803b009e014c15481052986009ca079498804f009c0454053911a530a027c04f000222340b18161092e03fc07182cb018e165c075404f861a0c4c0b0403b804613ec056809f015a00ec01184fb015a036c00481550cbe13dc26d867b00a6073c0274053a59a197c02a805305524c04178820b00da0262029c65f15f601fc0438d63032e043c16680530dfe030202ac0db02a6353c38d80808047457c02a80f901764e8c45c9391077a008a02ad15f01f2063c8af811511720d3c08b80ad01da1dbc004807700aa036421c80d4831f02b48af80f906a6037a00fc04706b6007c0f041798a9600ac97789ba803f03bc078835b003e082c10e806702f2063c0a581bf84d6011a0c7c35b0cda063c0df82fd024a1a3a0dfc10311e105e605680f0803f03c4077867b003e152c0f8401f81de152c078801f00ce0aa4015401f81de03c40e681bf218a0f442a5835b019a136c336801f02f20604091401f9fce1c5c7b082d703a613fc34782fd003d074e0a984b882df23f4870416982d206040c4413d8322011a07ac191263903460e98ec28127052c06840859116021202bc81d012604f42f782f90846085c02b83db122e10dc29d40578d3a05bc0a58eed00ae20e429d409383d20614a5780f500120794076809283d30024077833301ea0794234835a8127151c012892906b501fe03f8093010d07963f98657020507766bc8ea30462398a0e9cec7096638d20e7c635085906ee21288fc837331fc22b8930835f060c047827d0312077401694888073054401c41a382920772030c3ab00c106861d6806083330ee40304191893201820c7c4b109f90586258816082cb12c40b241638962058a01cc4d30071062e26a80388313135c01c418387ca00e20c0c3e9007105e6261803882db143c01c415b82b600e20b4c4750071057e23b803882ab13cc01c414b89e200e20a4c46f0071051e2f3818a80bf549402f40bb85a602ea0a2c27f01d5050ea92841c826f04dc2718038826f050c3788136828713b4023413789d20242094cb030ed1049629080388233164467c40a78be204c204cc0a7033a0262004c00917d9007e004801e81030024040410f8012267a085c009064504260049334820b00240a141038012158a07ac00917e103ce0048c2681e3) (ReplayFast.packedGroup 6 0x224002866b003a302c482401d85924c2c06f401780960ccc0288ac3002e03fc5f781c500ba399200bc04b006a003c07b801b020a014406c801d17e6428c06d8016801f012c00780330122022405480190cde19ac07f8333004a0104023400f80962fcc019800f066600ac01f808b00ce01543eb93fd002e010c0ea8283058601ca02ac03f01160154015800f0196031c05b8069011219ac337845500e201dc586827b059101de05e849d155901a601f808b00960ccc0158cf91c66027401a806906d637540a780d680cf00fc025833300560f141e093fd00f2006a01fc03f0057003c14091b50112019c337866b011600ac02a4067a8ae16fa007c04b001e07b40db80890cd60e02007c033001e0f2c01fc333007e1f5c028c04b003200d4012403f8ae616fa007c333111e33e49fe80770096245c033801b007e014404581d500aa06b40d885eb001d01de19993fd00f601da04ec04b00f300d403c407b809600d403c8f17003501e62998be480ef000c03b813280d3012c199801b01de114c5478063122e038c02a8069000600cc1e083cd02662fcc03bc0fb0b06497202ac04b03a2093c02a4069a36a46c4586808880c702440194061806603fc01f805d0231011e9fe86a11ac90086044866f0cd600cc04880ff0666010401093fd0b223afa020cea51606010473282590063070c083402d80c63bea014d3fd20ca1f5a013c9851e4a1252012cbe503222f0a010c09b00c2342200ec0111a1201848518ebe80230ed404d90a31a090036011801d00f200b4006941700ee045c9ec808d0cd622d4008400d803a00c40148895001a024c085400d804e02340128023003a01e40108333001a097c04d81a1026900860128027011a007401180790ae60082013c0250046007403c854f006200b4014888b112a06f410a809d00410096012937b0bda153c45a8093070100960258023005200940f382bf12b60312012c023003a01e40608573004204b404e4023804600740138025006200a444a80470de60b1a023c03500962612013c03300460074012c0b100f5008e00c8027004a16fc00e802d004e011c2b98023015e04840a683330d8a01a2011c0270ae6008c0bb80b50046022415f80d28173053401b4047804e008c0738019105e15cc2b7808d05ee086201fc3b501363412013c02700324dea013c077005a011c00e8023005224ec42d866f004e052400940238062008c0168029003a00641ec882f0356222c0468121022e00460088332804700c401280b5005a00a400e80190b7e24ec05c80ad0096048c058811f0292059406786c726f603cc01f84090045033e01280b9015a033c229813101e6100c01f40b9804a02e401880cf07462612067c019019e13e49bd40cf80324dec22780d4804b04dc01240c383a20fda012c0770cd619bc09c80cf018601cc05b8025011a10fa09cc0770cde00cc06081390d620a5419b4139816a1172010c021066504de0498047803220ba010c021008e24c209ac4571a3d008617a871308ae0082098c5ed0b7d0096012879e800305ec000411b82360002096c443000104ae01281a4824f00940f84015804a0052092c90d0001045e9c88000822b009420540e581ca0002087cf750001042e20980008213009419e4107804a2672082c0250269040e01287dc8203009480840ffa6c6000207bc025115103d63e6800081e7009413c40f1804a2cfa077c0251a7d03b60128cd681d3009412340e38faa000206fc025200503760128d8481b700940ec40d9804a521206bc02512c10356467800081a34ef400040cd804a452a062d2cb0001030677180008177485400040b39d6e0002058c2d1000102be3298000815b1a4c00040a98d320002053c025164d028e0128b1e81430094194409f804a2d0204ec02505350266012895c812f00945a140938b6a0002048c5b9000102360128296811716ec00040899e4e0002043c025145502160128a2c810300945a4407f804a2b4a03bc655000101d62b990bc80df00041a78f21017243bc2da80190a69001e003800080db5194000406b804a29ea031c1b7070100ce32c80008037000432c8001004a006c2dd80331cc6018c14b86eb1d46070c47d40638066006c199806300060f2c2184063800200cc00d872d0bd6001402bc0250b5500ce000801b0b764714719849d00a200cc0d5806e80974144000401b8002009400d93631e4e19ac337804b160601041388001004a006c9b1804b1e4e19ac33780411cc62c0c76f8ec5052e202c0ee81910032290a020c04103a1012e00c8001003619647628d0708ae3af42c880031c2e3b2c9b1857900ae028c8458e630862012c9268d791f4a1acc093401b80023b14031838900d6341c0cc8ec9214603242198f270cda068c068949908e603fc00d406b80c6211405c90a280cf10d430640639d8a3af422b8d071606000476281a108ae341c8288d79108a3b248848ea3016e2dbc2df8ecb046e063400191b51225017600c90bc80af3b1409c8e0680ab00941a0815880a7020c689403d8b4e1974046403980722b8c271817e807300e45da8025164e00f40ca897e808f026c389403d8002001c16893630902162201cc039175a00040bf865f28ca168c550803d066634a42fe403d80022a840bf865f28ca168c07b800109f21a640e48a428077)) (q (ReplayFast.packedGroup 6 0x60018001000e2ada000c03515620004006800b158500360118035156200042bc800d0006009c55b801f0bde004c49f80e500ca051c692800f003a344a011c035156200042bc800d1586002c009893f00ca008c06c88411a49008e75d82211a01003601380090032022c00988b1127d002655b80038032008c015800905e602342ad81d100d6075c01380030b4600345618e5d187e00040178ab1004a043c0c84023803200ac00482f3011a156c0e8806b03ae009c00185a30cba003472e8023021e064479c8ab109b6137c1bf811b07f205b40d140238032009c004855b001a197417980030b4616fc01284db195a2b8a004c019005200cc2f9800b157a00240188a6d067600642f88aa100d653ac889820b07a2008c0c1400980322a84013806b0cba168c2ad8441152a13ac2f58031001229b2019c019154200a433f865d004e168c31a855b006629b400e803b08822a5427584c08077009c001803d00762ac201ec0191542009c001806b03920e54047403380322a8432e80270006168c0198abd0f4a2a5402d8ab1006b065c009893e8067009c001810f05ee156c10e855100ba049a018c5f30016514455e402b80322a82014c0151585008e230838c803b2b0c0c9806a8037006401c400b804e002c00e80230026000c2bc85f30666023405d94571dda50a48da838900520194041802b0032006a015d25919bd00a60468333127e24b40e0908d037200a2011c00b0026009c0458333004624fc4968021007a2652011c00b004e0ccc045800d03a2023400e8013005605040118b9506d600c408e8db28063009c045800b00260074015802301da050419985a3020e252c0eb402b8666022c00681d1011a168c01581070062076c4bc83bd005100c61028e3f08ca1bec50d8b951cd604341b58a42805725e466740238016009c199808b001a0744046801d0b46050409d8df1001a041c8bc87990e420ae400fc7e500d500760058013004e00740458333011a07440068e5d020632bc0098978803b002c00980270af2007449f80130666000c04680bb125a04240e085731cb900760098027000615e42f9833301760194a2b8eed285246d41c48ceb0b06345a005c0270af217cc00f80210bd6004c001867f0392002c4a882a90e020b7489d9159063a08740158f2b0bb238cc4068c348017000c0e484db000a004c33f893f0bd602fc431865d05ae0bfc022800b0116515c776854b14ea50a41c48493003a18bc2388149019a013c0dd813e8017004c4b9800b0045007e19980270006168c2f98031003e01940458019000a00d401f8033032a027a01fc0270006168c32e807f16022bbc3d28ae5033e002c57d4033804e168c2a381c503be3f9a00fc5f3004e00c400185a30cfe00cc536806b05fe007c01acab70cba00640028aa10f4a2a540058110803f00c41998863002615e404594571dda29d4a1483890032007455080cd003d00ce2f9802700620ccc3228579032a01fc01981c5013e022c77683890032124c0538049029100ce2f9803100fe0ccc00185a30af23f9c0c387170b021dfc22f8033013e022c4b18eec80673f9c38e879522f217840518019014e118404781c8806317ac009913b05ee0874015856b1a8202aa015c5eb043a04aa014cccb0b063352013c06d0047004c01b40218026026200fc06500a5000e05780028037029c1828a42802f329c6e381f51b81005600180b1002e00540558979018100560018015015a02c449f8951003200e40cd801e802b00549334017800602c407c40158006030415f80b3042606dc0d982eb000202c400c801501a603cc00881271915005605680a4802702c40014011823a089c36280110026005404683050666005c0e8800d1b65005e09280652852327200ac0e9002700dc0088333050e24fc0e086c5044e047400981d1011a36ca009c001127e089c362833303820ae438f876b00220a1c08e808d183a00e40e084ed0fd6268402f854b12a2004c22f8482802302640748333023a1b14035822703820ae438e879500220344092808d03a236cc00a8e4d020d004615c871f0ed6029c0418dd302fd003e08a90ae801b1be404a4003801e000c044866f0096005ca358029001a018c075862f00220b12006c02b001a03fc0e8801a801b00a400b946b001e000c044866f006600d400c804b03da16fc011800d1e4a0044a0e401b8056005c01a804b0042009c00d402181fe0234010809b1d4200c4730402b8052000c044866f0cd600cc01f8091005603740268128807f46c402b402b806a02e2014c20f002f00cc0018591038e003c044866f0096004407a80cb21dd00468da827f028a0b04050814929320bc2007c00300660324a2f93e501f9000e00b810102ea032406380330b46012c01a8019001e1974199800300b2004403180e30c1a00a49fe813304da00ac00d83c1127100ae0708533082e2eb45ef8bd90f4a0922014c0170666004401983c5003b4f94a1f4011802e040406480b5006a116c014801b108a01840084017803a005c01983c51271009664b85fd0a8e2af200bc01d01c6005c1998cf9093a0224335866f004a03c401a8037058e06a444a4025803a038c00b80c2803b012c01a8033003a01bc4c28844803b00cc00c801700ea0fda00bc04b0039003e025800f002e018c0808105011a) (q (ReplayFast.packedGroup 3 0x162d182da8007001c0018005013d001e00a8005000e04bc01040078032000400280a702260ccc00485ef000e15e408e800f001a002c040400f8032029c0418098801b379406c8b6f005a01f400b40058032000c009800100120ccc08e8015000a06544ca4005803200e40898005032a2682002c0070bde009c01b80e50af2002c0028de501b200b400b40058bde15e404187fd000a05fc283830f12a1002619980190012004c0084009810a00640048007007202340008113002604740068a311b8d00360ca81028013004c0018087032a24aa001c01b0002044c00083330b4e252a000c3330002009c00480931579) (ReplayFast.packedGroup 1 0x4c00080270126000c4cd8001004e024c0018195012d00060008007032a004c4ca4001803200041998039000a009a003c001013e0ccc0138019014e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34363 : (runProg 6 (evenMask 217) (s34363,get4 s34363 0) p34363).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1.H4 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6277 := (m.poolC false [12, 43] [57] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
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
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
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
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h14 h16 h28 h30 h56 h64 h75 h78 h84 h90 h91 h98 h107 h108 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u27 := (R u91 Z1341 91)
  have u34 := (R u98 Z1712 98)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s34363 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4124 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z989,(R Z5172 u84 84),Z989,Z989⟩,⟨(R u98 Z1957 98),Z5994,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u117 Z2863 117),(R (R Z7244 u75 75) u108 108),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4371,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1174 71),(R Z5353 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2160 u34 34),Z6715,(R Z2160 u34 34),(R Z2160 u34 34)⟩,⟨Z3231,(R Z7591 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4700 u56 56) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1562,(R (R Z5574 u56 56) u120 120),Z1562,Z1562⟩,⟨Z2404,(R Z6835 u108 108),Z2404,Z2404⟩,Z3519⟩,⟨⟨(R u7 Z719 7),Z4866,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u98 Z1760 98),(R (R Z5714 u56 56) u120 120),(R u98 Z1760 98),(R u98 Z1760 98)⟩,⟨Z2626,(R Z7005 u108 108),Z2626,Z2626⟩,Z3753⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z4177 u56 56) u84 84) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1064 117),Z5224,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u7 Z1996 7),Z6146,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2947 57),Z7309,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4431,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u57 Z1242 57),(R (R (R Z5379 u56 56) u90 90) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2257,Z6739,Z2257,Z2257⟩,⟨Z3317,(R Z7690 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4768 u90 90),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1594,Z5606,Z1594,Z1594⟩,⟨(R u107 Z2439 107),(R Z6878 u108 108),(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3570⟩,⟨⟨(R u16 Z783 16),(R (R Z4902 u56 56) u120 120),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u107 Z1808 107),(R (R Z5751 u56 56) u120 120),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R Z2665 u123 123),Z7054,(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4232,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1106,Z5271,Z1106,Z1106⟩,⟨Z2048,Z6374,Z2048,Z2048⟩,⟨(R u57 Z3019 57),Z7381,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4523,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u91 Z1378 91),(R (R (R Z5415 u56 56) u90 90) u120 120),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2325,(R Z6762 u75 75),Z2325,Z2325⟩,⟨Z3373,(R Z7752 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z561,(R Z4797 u90 90),Z561,Z561⟩,⟨Z1654,(R (R Z5640 u56 56) u120 120),Z1654,Z1654⟩,⟨(R (R Z2505 u80 80) u108 108),Z6899,(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,Z3642⟩,⟨⟨Z875,(R (R Z5086 u84 84) u90 90),Z875,Z875⟩,⟨Z1850,(R (R Z5786 u56 56) u120 120),Z1850,Z1850⟩,⟨(R Z2716 u84 84),(R Z7103 u108 108),(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3874⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4283 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1137 7),(R (R Z5311 u56 56) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2089 57),Z6510,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7524 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),Z4647,(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨(R Z1472 u30 30),Z5534,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u62 Z2356 62),(R Z6808 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3452,Z7821,Z3452,Z3452⟩⟩,⟨⟨(R Z649 u78 78),Z4837,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u98 Z1740 98),(R (R Z5684 u56 56) u120 120),(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨Z2582,Z6948,Z2582,Z2582⟩,Z3694⟩,⟨⟨Z940,(R Z5136 u84 84),Z940,Z940⟩,⟨Z1902,Z5846,Z1902,Z1902⟩,⟨(R u62 Z2789 62),(R Z7167 u108 108),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4138 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z996 u28 28),(R Z5181 u84 84),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u98 Z1968 98),Z6022,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2868,(R (R (R Z7253 u28 28) u75 75) u108 108),Z2868,Z2868⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4391,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1203,(R Z5362 u90 90),Z1203,Z1203⟩,⟨(R u98 Z2180 98),Z6720,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z3257,(R Z7595 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u14 Z452 14),(R (R Z4723 u56 56) u120 120),(R u14 Z452 14),(R u14 Z452 14)⟩,⟨(R Z1578 u27 27),Z5586,(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R Z2423 u43 43),(R (R Z6844 u28 28) u108 108),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3530⟩,⟨⟨(R u7 Z725 7),Z4881,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u98 Z1764 98),Z5726,(R u98 Z1764 98),(R u98 Z1764 98)⟩,⟨Z2642,Z7020,Z2642,Z2642⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4182 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1077,Z5236,Z1077,Z1077⟩,⟨(R u71 Z2012 71),Z6162,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2953 121),(R Z7328 u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4444,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R (R Z5394 u56 56) u90 90) u120 120),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2261,Z6745,Z2261,Z2261⟩,⟨Z3326,(R Z7696 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R (R Z517 u27 27) u43 43),Z4774,(R (R Z517 u27 27) u43 43),(R (R Z517 u27 27) u43 43)⟩,⟨Z1603,Z5615,Z1603,Z1603⟩,⟨Z2451,Z6885,Z2451,Z2451⟩,Z3595⟩,⟨⟨(R u1 Z823 1),(R Z5063 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1824,Z5767,Z1824,Z1824⟩,⟨Z2674,Z7059,Z2674,Z2674⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4243 u56 56) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1113,Z5286,Z1113,Z1113⟩,⟨Z2058,Z6394,Z2058,Z2058⟩,⟨Z3079,Z7490,Z3079,Z3079⟩⟩,⟨⟨(R u71 Z331 71),Z4567,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R u91 (R Z1392 u75 75) 91) u123 123),Z5510,(R (R u91 (R Z1392 u75 75) 91) u123 123),(R (R u91 (R Z1392 u75 75) 91) u123 123)⟩,⟨Z2332,(R Z6775 u108 108),Z2332,Z2332⟩,⟨Z3385,(R Z7761 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R (R (R Z595 u75 75) u80 80) u108 108),Z4815,(R (R (R Z595 u75 75) u80 80) u108 108),(R (R (R Z595 u75 75) u80 80) u108 108)⟩,⟨(R Z1658 u80 80),(R (R Z5651 u56 56) u120 120),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u121 Z2535 121),(R Z6906 u75 75),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3649⟩,⟨⟨Z887,(R Z5105 u84 84),Z887,Z887⟩,⟨(R u98 Z1857 98),Z5818,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u117 Z2751 117),Z7126,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3878⟩⟩,⟨⟨⟨Z163,(R Z4287 u90 90),Z163,Z163⟩,⟨(R u7 Z1145 7),(R Z5333 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2115 121),Z6530,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3200 126),Z7547,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4663 u56 56) u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1490,Z5543,Z1490,Z1490⟩,⟨(R u62 (R u14 Z2364 14) 62),Z6813,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3471,Z7832,Z3471,Z3471⟩⟩,⟨⟨(R u16 (R u14 Z654 14) 16),(R (R Z4846 u56 56) u120 120),(R u16 (R u14 Z654 14) 16),(R u16 (R u14 Z654 14) 16)⟩,⟨(R u98 Z1746 98),Z5691,(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨(R u98 Z2589 98),(R Z6961 u28 28),(R u98 Z2589 98),(R u98 Z2589 98)⟩,Z3710⟩,⟨⟨(R u91 Z958 91),(R Z5142 u84 84),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u117 Z1914 117),(R (R Z5854 u56 56) u120 120),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z7181 u75 75),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩,Z3996⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4146 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1047 u53 53),(R (R (R Z5191 u56 56) u84 84) u120 120),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u7 Z1981 7),Z6074,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2939 57),(R Z7263 u75 75),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z247,(R (R Z4411 u56 56) u120 120),Z247,Z247⟩,⟨Z1210,(R Z5367 u90 90),Z1210,Z1210⟩,⟨(R (R (R u107 (R Z2238 u75 75) 107) u108 108) u123 123),(R Z6727 u108 108),(R (R (R u107 (R Z2238 u75 75) 107) u108 108) u123 123),(R (R (R u107 (R Z2238 u75 75) 107) u108 108) u123 123)⟩,⟨(R (R Z3263 u123 123) u125 125),Z7616,(R (R Z3263 u123 123) u125 125),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨(R u14 Z458 14),(R Z4751 u84 84),(R u14 Z458 14),(R u14 Z458 14)⟩,⟨(R u91 Z1584 91),Z5592,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2429,Z6851,Z2429,Z2429⟩,Z3546⟩,⟨⟨(R (R Z754 u75 75) u80 80),Z4887,(R (R Z754 u75 75) u80 80),(R (R Z754 u75 75) u80 80)⟩,⟨(R Z1789 u43 43),Z5736,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2649,(R Z7033 u108 108),Z2649,Z2649⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4190 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1088,Z5248,Z1088,Z1088⟩,⟨(R u71 Z2019 71),(R Z6190 u75 75),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),(R Z7349 u108 108),(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨(R u71 Z318 71),Z4462,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1280 121),(R (R (R Z5400 u56 56) u90 90) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2295,(R Z6751 u75 75),Z2295,Z2295⟩,⟨Z3341,Z7716,Z3341,Z3341⟩⟩,⟨⟨(R u16 Z547 16),(R Z4785 u90 90),(R u16 Z547 16),(R u16 Z547 16)⟩,⟨Z1633,(R (R Z5629 u56 56) u120 120),Z1633,Z1633⟩,⟨(R u16 Z2463 16),Z6890,(R u16 Z2463 16),(R u16 Z2463 16)⟩,Z3609⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1828,Z5773,Z1828,Z1828⟩,⟨Z2682,Z7082,Z2682,Z2682⟩,Z3860⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z4251,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1124,(R (R Z5295 u56 56) u120 120),Z1124,Z1124⟩,⟨Z2074,Z6426,Z2074,Z2074⟩,⟨(R (R Z3097 u28 28) u64 64),Z7499,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),Z4587,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u91 Z1430 91),Z5515,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2342 u125 125),(R Z6796 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3422,Z7777,Z3422,Z3422⟩⟩,⟨⟨Z599,(R (R Z4823 u56 56) u120 120),Z599,Z599⟩,⟨(R u98 (R u65 Z1692 65) 98),Z5657,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6919,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3665⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5113 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1871,(R (R Z5829 u56 56) u120 120),Z1871,Z1871⟩,⟨(R u117 Z2761 117),Z7143,(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3882⟩⟩,⟨⟨⟨Z182,(R Z4296 u90 90),Z182,Z182⟩,⟨(R u71 Z1158 71),(R Z5341 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6646,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3204 126),(R Z7562 u108 108),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z386 u80 80),(R (R Z4682 u56 56) u120 120),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R Z1498 u125 125),Z5550,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u126 Z2377 126),Z6817,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3500,(R Z7843 u108 108),Z3500,Z3500⟩⟩,⟨⟨(R u16 (R u14 Z667 14) 16),Z4853,(R u16 (R u14 Z667 14) 16),(R u16 (R u14 Z667 14) 16)⟩,⟨(R u98 Z1752 98),(R (R Z5699 u56 56) u120 120),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2599,Z6969,Z2599,Z2599⟩,Z3729⟩,⟨⟨Z973,(R Z5149 u84 84),Z973,Z973⟩,⟨Z1934,(R (R Z5866 u56 56) u120 120),Z1934,Z1934⟩,⟨(R u126 Z2818 126),(R Z7204 u75 75),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4162 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1054,(R Z5201 u90 90),Z1054,Z1054⟩,⟨(R u7 Z1990 7),Z6118,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2943 57),(R Z7276 u75 75),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z292,Z4420,Z292,Z292⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5372 u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2253,Z6734,Z2253,Z2253⟩,⟨(R u126 Z3302 126),Z7636,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4757 u84 84),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1589,Z5600,Z1589,Z1589⟩,⟨(R u107 Z2434 107),Z6867,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3564⟩,⟨⟨(R u16 (R u14 Z772 14) 16),Z4893,(R u16 (R u14 Z772 14) 16),(R u16 (R u14 Z772 14) 16)⟩,⟨(R u107 Z1796 107),Z5742,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2658,(R (R Z7043 u28 28) u75 75),Z2658,Z2658⟩,Z3783⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4208,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1102 u30 30),(R (R Z5265 u56 56) u120 120),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2024,Z6286,Z2024,Z2024⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7366 u108 108),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z322 71),Z4486,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5406 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2319,(R Z6757 u75 75),Z2319,Z2319⟩,⟨Z3355,(R Z7728 u108 108),Z3355,Z3355⟩⟩,⟨⟨(R u16 Z553 16),(R Z4791 u90 90),(R u16 Z553 16),(R u16 Z553 16)⟩,⟨Z1641,Z5633,Z1641,Z1641⟩,⟨Z2488,Z6895,Z2488,Z2488⟩,Z3615⟩,⟨⟨(R u65 Z854 65),(R (R Z5077 u84 84) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1838,Z5778,Z1838,Z1838⟩,⟨Z2700,Z7093,Z2700,Z2700⟩,Z3864⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4271 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1128,Z5302,Z1128,Z1128⟩,⟨(R Z2080 u120 120),Z6486,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R Z3121 u108 108) u123 123),Z7515,(R (R Z3121 u108 108) u123 123),(R (R Z3121 u108 108) u123 123)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R (R Z4638 u56 56) u120 120),(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨Z1461,Z5522,Z1461,Z1461⟩,⟨(R Z2347 u125 125),(R Z6802 u108 108),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3428,Z7788,Z3428,Z3428⟩⟩,⟨⟨Z641,Z4831,Z641,Z641⟩,⟨(R u65 Z1700 65),(R (R Z5669 u56 56) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6925,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3689⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5120 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1895 u53 53),(R (R Z5840 u56 56) u120 120),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R (R u117 Z2769 117) u125 125),Z7156,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,Z3895⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4306 u90 90),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u71 Z1167 71),(R Z5346 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2136,Z6702,Z2136,Z2136⟩,⟨(R u126 Z3208 126),(R Z7584 u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4691,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u126 Z1541 126),Z5565,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2388 126),(R Z6829 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3506⟩,⟨⟨(R u16 (R u7 Z710 7) 16),Z4860,(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨(R u98 Z1756 98),Z5707,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨Z2613,(R Z6996 u28 28),Z2613,Z2613⟩,Z3737⟩,⟨⟨Z980,(R Z5156 u84 84),Z980,Z980⟩,⟨(R u98 Z1951 98),Z5958,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R (R Z2848 u53 53) u56 56),(R (R Z7217 u28 28) u75 75),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩,(R (R Z4038 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4127 u84 84) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z992 u28 28),(R Z5173 u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u98 Z1961 98),Z6002,(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨(R u117 Z2864 117),(R Z7246 u75 75),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4372,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1175 71),(R Z5356 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2161 u34 34),Z6717,(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨(R Z3232 u64 64),(R Z7592 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z436 u75 75),Z4704,(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1563,(R (R Z5578 u56 56) u120 120),Z1563,Z1563⟩,⟨Z2411,Z6837,Z2411,Z2411⟩,Z3521⟩,⟨⟨(R u7 Z720 7),Z4867,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u98 Z1761 98),Z5715,(R u98 Z1761 98),(R u98 Z1761 98)⟩,⟨Z2632,Z7007,Z2632,Z2632⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4178 u56 56) u84 84) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1067 117),Z5227,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u7 Z1997 7),Z6150,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2948 57),(R Z7316 u108 108),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z305 7),Z4432,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u57 Z1244 57),(R Z5380 u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2258,Z6741,Z2258,Z2258⟩,⟨Z3318,(R Z7692 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4771,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1595,Z5609,Z1595,Z1595⟩,⟨(R u107 Z2440 107),(R Z6879 u108 108),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3589⟩,⟨⟨Z811,(R (R Z5057 u84 84) u90 90),Z811,Z811⟩,⟨Z1814,Z5761,Z1814,Z1814⟩,⟨Z2666,Z7055,Z2666,Z2666⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4234,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1107,(R (R Z5274 u56 56) u120 120),Z1107,Z1107⟩,⟨Z2052,Z6378,Z2052,Z2052⟩,⟨(R u57 Z3020 57),(R Z7384 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4542 u56 56) u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R u91 Z1389 91) u123 123),(R (R (R Z5416 u56 56) u90 90) u120 120),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨Z2326,Z6765,Z2326,Z2326⟩,⟨Z3375,(R Z7754 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u16 Z564 16),(R Z4798 u90 90),(R u16 Z564 16),(R u16 Z564 16)⟩,⟨(R Z1655 u80 80),(R (R Z5644 u56 56) u120 120),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2506 u80 80) u108 108),Z6900,(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,Z3644⟩,⟨⟨Z877,(R (R Z5087 u84 84) u90 90),Z877,Z877⟩,⟨Z1851,(R (R Z5787 u56 56) u120 120),Z1851,Z1851⟩,⟨(R (R Z2717 u84 84) u120 120),Z7105,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3875⟩⟩,⟨⟨⟨Z141,(R Z4284 u90 90),Z141,Z141⟩,⟨(R u7 Z1139 7),Z5312,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2091 57),Z6514,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u62 Z3181 62),(R Z7526 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z344 7),Z4651,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1476,Z5535,Z1476,Z1476⟩,⟨(R u62 (R u14 Z2358 14) 62),Z6809,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3456,(R Z7823 u108 108),Z3456,Z3456⟩⟩,⟨⟨(R Z650 u78 78),Z4838,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u98 Z1741 98),Z5687,(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨(R Z2584 u34 34),(R Z6949 u28 28),(R Z2584 u34 34),(R Z2584 u34 34)⟩,Z3696⟩,⟨⟨(R Z942 u27 27),(R Z5138 u84 84),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u117 Z1903 117),(R (R Z5850 u56 56) u120 120),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u62 Z2790 62),(R Z7168 u108 108),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4140 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1023,(R Z5182 u84 84),Z1023,Z1023⟩,⟨(R u98 Z1969 98),Z6030,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z2869,(R (R Z7255 u28 28) u75 75),Z2869,Z2869⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4396,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1205 u56 56),(R Z5363 u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2185 u108 108),(R Z6721 u28 28),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R (R Z3258 u123 123) u125 125),(R Z7596 u28 28),(R (R Z3258 u123 123) u125 125),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨(R u14 Z453 14),(R (R Z4724 u56 56) u120 120),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R Z1579 u27 27),Z5588,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R Z2426 u43 43),(R Z6846 u28 28),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3531⟩,⟨⟨(R u71 Z745 71),Z4882,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1765,(R (R Z5729 u56 56) u120 120),Z1765,Z1765⟩,⟨Z2643,(R Z7023 u108 108),Z2643,Z2643⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4184 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1079,Z5241,Z1079,Z1079⟩,⟨(R u71 Z2013 71),Z6163,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2961 121),(R Z7339 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4448,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5395 u90 90),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2262,Z6746,Z2262,Z2262⟩,⟨Z3328,Z7698,Z3328,Z3328⟩⟩,⟨⟨(R (R Z518 u27 27) u43 43),Z4778,(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨Z1606,Z5616,Z1606,Z1606⟩,⟨Z2454,Z6887,Z2454,Z2454⟩,Z3596⟩,⟨⟨(R u65 Z840 65),(R Z5065 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1825,Z5768,Z1825,Z1825⟩,⟨Z2675,Z7061,Z2675,Z2675⟩,Z3854⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R Z4244 u56 56) u120 120),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1114,(R (R Z5289 u56 56) u120 120),Z1114,Z1114⟩,⟨Z2061,Z6406,Z2061,Z2061⟩,⟨(R Z3092 u64 64),(R Z7491 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4578 u56 56) u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R u91 (R Z1393 u75 75) 91) u123 123),Z5511,(R (R u91 (R Z1393 u75 75) 91) u123 123),(R (R u91 (R Z1393 u75 75) 91) u123 123)⟩,⟨Z2334,Z6793,Z2334,Z2334⟩,⟨Z3386,(R Z7762 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R (R Z596 u75 75) u108 108),Z4816,(R (R Z596 u75 75) u108 108),(R (R Z596 u75 75) u108 108)⟩,⟨Z1659,Z5652,Z1659,Z1659⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6913 u75 75) u108 108),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3651⟩,⟨⟨Z897,(R Z5107 u84 84),Z897,Z897⟩,⟨(R u98 Z1860 98),(R (R Z5820 u56 56) u120 120),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u117 Z2755 117),(R (R Z7133 u28 28) u108 108),(R u117 Z2755 117),(R u117 Z2755 117)⟩,Z3879⟩⟩,⟨⟨⟨Z164,(R Z4288 u90 90),Z164,Z164⟩,⟨(R u7 Z1146 7),(R Z5334 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2117 121),(R Z6562 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3201 126),(R Z7548 u108 108),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4666,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1495 u125 125),Z5544,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u62 Z2365 62),(R Z6814 u108 108),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3472,Z7835,Z3472,Z3472⟩⟩,⟨⟨(R u14 Z657 14),Z4847,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u98 Z1749 98),Z5692,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2590,Z6964,Z2590,Z2590⟩,Z3713⟩,⟨⟨(R u91 Z961 91),(R (R (R Z5145 u56 56) u84 84) u120 120),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1919,Z5856,Z1919,Z1919⟩,⟨(R u126 (R u117 Z2807 117) 126),(R (R Z7184 u75 75) u108 108),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4150 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1049 u53 53),(R Z5195 u90 90),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1984 7),Z6078,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2940 57),(R Z7273 u75 75),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u14 Z267 14),(R (R Z4412 u56 56) u120 120),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1222,(R Z5368 u90 90),Z1222,Z1222⟩,⟨(R (R (R u107 (R Z2239 u75 75) 107) u108 108) u123 123),Z6729,(R (R (R u107 (R Z2239 u75 75) 107) u108 108) u123 123),(R (R (R u107 (R Z2239 u75 75) 107) u108 108) u123 123)⟩,⟨(R u126 Z3291 126),(R Z7623 u108 108),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u14 Z459 14),(R (R Z4752 u84 84) u90 90),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R u91 Z1585 91),(R (R Z5595 u56 56) u120 120),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2430,(R Z6852 u108 108),Z2430,Z2430⟩,Z3547⟩,⟨⟨(R u16 (R u14 Z762 14) 16),Z4888,(R u16 (R u14 Z762 14) 16),(R u16 (R u14 Z762 14) 16)⟩,⟨(R Z1790 u43 43),Z5737,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2651,(R Z7037 u75 75),Z2651,Z2651⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4191 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1095,(R (R Z5255 u56 56) u120 120),Z1095,Z1095⟩,⟨(R u71 Z2021 71),(R Z6226 u75 75),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7355 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z319 71),Z4464,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5401 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2310,(R Z6753 u75 75),Z2310,Z2310⟩,⟨Z3351,(R Z7723 u108 108),Z3351,Z3351⟩⟩,⟨⟨Z548,(R Z4786 u90 90),Z548,Z548⟩,⟨Z1634,Z5630,Z1634,Z1634⟩,⟨(R u16 Z2472 16),(R Z6891 u28 28),(R u16 Z2472 16),(R u16 Z2472 16)⟩,Z3610⟩,⟨⟨(R u65 Z849 65),(R Z5071 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1835,Z5774,Z1835,Z1835⟩,⟨Z2686,Z7084,Z2686,Z2686⟩,Z3861⟩⟩,⟨⟨⟨Z88,(R Z4259 u90 90),Z88,Z88⟩,⟨Z1125,Z5297,Z1125,Z1125⟩,⟨(R Z2077 u120 120),Z6430,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3115,Z7501,Z3115,Z3115⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),Z4623,(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨Z1439,(R (R Z5518 u56 56) u120 120),Z1439,Z1439⟩,⟨(R Z2344 u125 125),Z6797,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3424,(R Z7778 u108 108),Z3424,Z3424⟩⟩,⟨⟨(R u14 Z609 14),Z4825,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R (R Z5660 u56 56) u120 120),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨(R u121 Z2547 121),Z6920,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3672⟩,⟨⟨(R Z913 u84 84),(R Z5114 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1876,(R (R Z5835 u56 56) u120 120),Z1876,Z1876⟩,⟨(R u117 Z2764 117),Z7153,(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z3883⟩⟩,⟨⟨⟨Z185,(R (R (R Z4302 u56 56) u90 90) u120 120),Z185,Z185⟩,⟨(R u71 Z1161 71),(R Z5342 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6666,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3205 126),(R Z7568 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z387,(R (R Z4683 u56 56) u120 120),Z387,Z387⟩,⟨(R Z1499 u125 125),Z5560,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u126 Z2380 126),Z6818,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3501,(R Z7844 u108 108),Z3501,Z3501⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R (R Z4856 u56 56) u120 120),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨(R u98 Z1753 98),Z5701,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u98 Z2602 98),(R Z6978 u108 108),(R u98 Z2602 98),(R u98 Z2602 98)⟩,Z3732⟩,⟨⟨Z974,(R Z5150 u84 84),Z974,Z974⟩,⟨Z1948,(R (R Z5867 u56 56) u120 120),Z1948,Z1948⟩,⟨Z2825,(R (R Z7211 u75 75) u108 108),Z2825,Z2825⟩,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4163 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1056 117),(R (R (R Z5205 u56 56) u90 90) u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1992 7),Z6126,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2944 57),(R (R Z7283 u75 75) u108 108),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R Z294 u78 78),Z4422,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5374 u90 90),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2254,Z6735,Z2254,Z2254⟩,⟨(R u126 Z3303 126),Z7668,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4761 u84 84),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u91 Z1590 91),Z5601,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2435,(R Z6870 u108 108),Z2435,Z2435⟩,Z3566⟩,⟨⟨(R u16 (R u14 Z773 14) 16),(R (R Z4895 u56 56) u120 120),(R u16 (R u14 Z773 14) 16),(R u16 (R u14 Z773 14) 16)⟩,⟨Z1797,(R (R Z5744 u56 56) u120 120),Z1797,Z1797⟩,⟨(R Z2660 u123 123),(R Z7044 u75 75),(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3789⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4215,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1103,Z5266,Z1103,Z1103⟩,⟨Z2030,Z6350,Z2030,Z2030⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7368,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4502 u56 56) u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u91 Z1368 91),(R Z5407 u90 90),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2320,(R Z6759 u75 75),Z2320,Z2320⟩,⟨Z3357,(R Z7729 u108 108),Z3357,Z3357⟩⟩,⟨⟨Z555,(R Z4792 u90 90),Z555,Z555⟩,⟨Z1643,(R (R Z5635 u56 56) u120 120),Z1643,Z1643⟩,⟨(R (R Z2502 u80 80) u108 108),Z6896,(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,Z3616⟩,⟨⟨(R u65 Z856 65),(R (R Z5080 u84 84) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u98 Z1845 98),(R (R Z5780 u56 56) u120 120),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2706,Z7096,Z2706,Z2706⟩,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4274 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1129,(R (R Z5304 u56 56) u120 120),Z1129,Z1129⟩,⟨(R Z2081 u120 120),(R Z6494 u28 28),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R Z3123 u108 108),Z7516,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4639 u56 56) u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1469 u30 30),Z5525,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2348,Z6804,Z2348,Z2348⟩,⟨Z3430,(R Z7791 u108 108),Z3430,Z3430⟩⟩,⟨⟨Z644,Z4832,Z644,Z644⟩,⟨(R u65 Z1701 65),Z5670,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2560,Z6927,Z2560,Z2560⟩,Z3690⟩,⟨⟨Z917,(R Z5121 u84 84),Z917,Z917⟩,⟨(R Z1897 u53 53),Z5841,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7159 u108 108),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,(R Z3903 u84 84)⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z4308 u90 90),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u71 Z1169 71),(R (R (R Z5349 u56 56) u90 90) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2140,Z6710,Z2140,Z2140⟩,⟨(R u126 Z3209 126),Z7586,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4692,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1547 u78 78) u90 90),(R (R Z5569 u56 56) u120 120),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R u126 Z2391 126),Z6830,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3509⟩,⟨⟨(R u16 (R u7 Z713 7) 16),Z4861,(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨(R u98 Z1757 98),Z5709,(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨Z2619,(R (R Z6997 u28 28) u108 108),Z2619,Z2619⟩,Z3739⟩,⟨⟨Z982,(R Z5165 u84 84),Z982,Z982⟩,⟨Z1952,Z5974,Z1952,Z1952⟩,⟨(R Z2850 u56 56),(R (R Z7223 u75 75) u108 108),(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R (R Z4039 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4128 u84 84) u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z994 u28 28),(R (R (R Z5175 u56 56) u84 84) u120 120),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u98 Z1962 98),Z6006,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R u117 Z2865 117),(R (R Z7250 u28 28) u75 75),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4376,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1182,(R (R (R Z5360 u56 56) u90 90) u120 120),Z1182,Z1182⟩,⟨(R Z2162 u34 34),Z6718,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R Z3233 u64 64),(R (R Z7593 u28 28) u108 108),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z440,Z4708,Z440,Z440⟩,⟨Z1569,(R (R Z5584 u56 56) u120 120),Z1569,Z1569⟩,⟨Z2415,(R Z6841 u28 28),Z2415,Z2415⟩,Z3524⟩,⟨⟨(R u7 Z722 7),Z4876,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u98 Z1762 98),Z5716,(R u98 Z1762 98),(R u98 Z1762 98)⟩,⟨Z2634,Z7017,Z2634,Z2634⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4179 u56 56) u84 84) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1070,(R (R Z5232 u56 56) u120 120),Z1070,Z1070⟩,⟨(R u71 Z2007 71),(R Z6154 u108 108),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2951 121),(R Z7322 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4439,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u57 Z1245 57),(R Z5381 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2259,Z6743,Z2259,Z2259⟩,⟨Z3319,(R (R Z7693 u28 28) u108 108),Z3319,Z3319⟩⟩,⟨⟨(R Z514 u27 27),Z4772,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u91 Z1597 91),Z5610,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u107 Z2444 107),(R Z6880 u108 108),(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3591⟩,⟨⟨(R u1 Z814 1),(R Z5060 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1818,Z5762,Z1818,Z1818⟩,⟨Z2668,Z7056,Z2668,Z2668⟩,Z3830⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4236,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1108,Z5275,Z1108,Z1108⟩,⟨(R Z2054 u56 56),Z6382,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z3029 57),(R Z7393 u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4559,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R u91 (R Z1390 u75 75) 91) u123 123),(R Z5417 u90 90),(R (R u91 (R Z1390 u75 75) 91) u123 123),(R (R u91 (R Z1390 u75 75) 91) u123 123)⟩,⟨Z2328,Z6766,Z2328,Z2328⟩,⟨Z3382,(R (R Z7759 u28 28) u108 108),Z3382,Z3382⟩⟩,⟨⟨Z586,Z4813,Z586,Z586⟩,⟨(R Z1656 u80 80),Z5646,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2507,(R Z6903 u75 75),Z2507,Z2507⟩,Z3645⟩,⟨⟨Z879,(R Z5102 u84 84),Z879,Z879⟩,⟨Z1854,Z5788,Z1854,Z1854⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7118 u28 28),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3876⟩⟩,⟨⟨⟨Z161,(R Z4285 u90 90),Z161,Z161⟩,⟨(R u7 Z1141 7),(R Z5329 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2093 57),(R Z6518 u108 108),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u62 Z3191 62),(R (R Z7527 u28 28) u108 108),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z361 71),Z4652,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1485,(R (R Z5539 u56 56) u120 120),Z1485,Z1485⟩,⟨(R u62 Z2360 62),Z6811,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3458,Z7825,Z3458,Z3458⟩⟩,⟨⟨Z651,Z4839,Z651,Z651⟩,⟨(R u98 Z1743 98),Z5688,(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨(R Z2585 u34 34),(R Z6955 u108 108),(R Z2585 u34 34),(R Z2585 u34 34)⟩,Z3707⟩,⟨⟨(R Z943 u27 27),(R Z5140 u84 84),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u117 Z1905 117),(R (R Z5851 u56 56) u120 120),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u62 Z2792 62),(R Z7169 u108 108),(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R Z3986 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4142 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1044,(R (R (R Z5184 u56 56) u84 84) u120 120),Z1044,Z1044⟩,⟨Z1974,Z6046,Z1974,Z1974⟩,⟨(R Z2876 u120 120),(R Z7258 u75 75),(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4400,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1206 u56 56),(R Z5365 u90 90),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u107 Z2226 107),Z6722,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R Z3259 u123 123) u125 125),Z7613,(R (R Z3259 u123 123) u125 125),(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨Z456,(R (R Z4726 u56 56) u120 120),Z456,Z456⟩,⟨(R u91 Z1580 91),Z5590,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2427 u43 43),(R Z6847 u28 28),(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3534⟩,⟨⟨(R u71 Z746 71),Z4883,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1787 u43 43),Z5732,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2645,(R Z7031 u108 108),Z2645,Z2645⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4187 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1080,(R (R Z5244 u56 56) u120 120),Z1080,Z1080⟩,⟨(R u71 Z2016 71),Z6166,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2962 121),Z7341,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4452,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5397 u90 90),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z2264 u43 43),(R Z6748 u75 75),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3333,Z7712,Z3333,Z3333⟩⟩,⟨⟨(R (R Z519 u27 27) u43 43),(R (R Z4781 u56 56) u120 120),(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨(R u16 Z1614 16),Z5625,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2459,Z6888,Z2459,Z2459⟩,Z3606⟩,⟨⟨(R u65 Z843 65),(R Z5066 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1826,(R (R Z5771 u56 56) u120 120),Z1826,Z1826⟩,⟨Z2680,Z7063,Z2680,Z2680⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4246,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1115,Z5292,Z1115,Z1115⟩,⟨Z2067,(R Z6410 u28 28),Z2067,Z2067⟩,⟨(R (R Z3093 u28 28) u64 64),Z7494,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4579 u56 56) u120 120),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u91 Z1426 91),Z5513,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2336,Z6794,Z2336,Z2336⟩,⟨Z3388,(R (R Z7764 u28 28) u108 108),Z3388,Z3388⟩⟩,⟨⟨(R (R (R Z597 u75 75) u80 80) u108 108),Z4818,(R (R (R Z597 u75 75) u80 80) u108 108),(R (R (R Z597 u75 75) u80 80) u108 108)⟩,⟨(R u1 Z1672 1),Z5653,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2541 121),(R Z6915 u75 75),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3661⟩,⟨⟨Z909,(R Z5108 u84 84),Z909,Z909⟩,⟨Z1863,Z5821,Z1863,Z1863⟩,⟨(R u117 Z2757 117),(R Z7135 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3880⟩⟩,⟨⟨⟨Z165,(R Z4291 u90 90),Z165,Z165⟩,⟨(R u7 Z1148 7),(R (R (R Z5337 u56 56) u90 90) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2119 121),Z6574,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3202 126),(R Z7557 u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z367 71),Z4668,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1496 u125 125),Z5545,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u62 (R u14 Z2367 14) 62),Z6815,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3495,(R Z7837 u108 108),Z3495,Z3495⟩⟩,⟨⟨(R u16 (R u14 Z663 14) 16),Z4849,(R u16 (R u14 Z663 14) 16),(R u16 (R u14 Z663 14) 16)⟩,⟨(R u98 Z1750 98),(R (R Z5695 u56 56) u120 120),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u98 Z2596 98),Z6965,(R u98 Z2596 98),(R u98 Z2596 98)⟩,Z3715⟩,⟨⟨(R Z966 u84 84),(R Z5146 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1924,(R (R Z5860 u56 56) u120 120),Z1924,Z1924⟩,⟨(R u126 Z2815 126),(R Z7186 u75 75),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4151 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1050,(R Z5197 u90 90),Z1050,Z1050⟩,⟨(R u7 Z1986 7),Z6094,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2941 57),(R (R Z7274 u75 75) u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z270,Z4414,Z270,Z270⟩,⟨(R Z1229 u84 84),(R (R (R Z5370 u56 56) u90 90) u120 120),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R (R u107 (R Z2240 u75 75) 107) u108 108) u123 123),(R Z6731 u75 75),(R (R (R u107 (R Z2240 u75 75) 107) u108 108) u123 123),(R (R (R u107 (R Z2240 u75 75) 107) u108 108) u123 123)⟩,⟨(R u126 Z3293 126),(R Z7627 u108 108),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z470,(R Z4755 u84 84),Z470,Z470⟩,⟨(R u91 Z1586 91),Z5596,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u107 Z2432 107),Z6864,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3550⟩,⟨⟨(R u16 (R u14 Z770 14) 16),(R (R Z4891 u56 56) u120 120),(R u16 (R u14 Z770 14) 16),(R u16 (R u14 Z770 14) 16)⟩,⟨(R Z1791 u43 43),(R (R Z5740 u56 56) u120 120),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2652,(R Z7039 u75 75),Z2652,Z2652⟩,Z3780⟩⟩,⟨⟨⟨Z35,Z4198,Z35,Z35⟩,⟨(R Z1097 u30 30),Z5258,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u71 Z2022 71),Z6266,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7357 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z320 71),Z4467,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5402 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2316,(R (R Z6754 u28 28) u75 75),Z2316,Z2316⟩,⟨Z3352,Z7725,Z3352,Z3352⟩⟩,⟨⟨Z550,(R Z4788 u90 90),Z550,Z550⟩,⟨Z1637,Z5631,Z1637,Z1637⟩,⟨(R Z2475 u64 64),Z6892,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3611⟩,⟨⟨(R u65 Z851 65),(R Z5072 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1836,(R (R Z5776 u56 56) u120 120),Z1836,Z1836⟩,⟨Z2694,(R Z7085 u28 28),Z2694,Z2694⟩,Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4263 u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1126,(R (R Z5300 u56 56) u120 120),Z1126,Z1126⟩,⟨Z2078,(R Z6434 u108 108),Z2078,Z2078⟩,⟨(R (R Z3118 u108 108) u123 123),(R Z7512 u28 28),(R (R Z3118 u108 108) u123 123),(R (R Z3118 u108 108) u123 123)⟩⟩,⟨⟨(R u7 Z337 7),Z4624,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5519,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R Z2345 u125 125),Z6799,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3425,Z7780,Z3425,Z3425⟩⟩,⟨⟨Z615,Z4827,Z615,Z615⟩,⟨(R u98 (R u65 Z1695 65) 98),Z5665,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨(R u121 Z2548 121),(R Z6922 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3675⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5115 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1893,(R (R Z5836 u56 56) u120 120),Z1893,Z1893⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z7154 u108 108),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,Z3885⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R (R Z4303 u56 56) u90 90) u120 120),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u71 Z1163 71),(R Z5344 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2126 121),Z6682,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3206 126),(R Z7578 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4684 u56 56) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u126 Z1530 126),(R (R Z5563 u56 56) u120 120),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u126 Z2382 126),Z6820,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3503,(R Z7849 u108 108),Z3503,Z3503⟩⟩,⟨⟨Z705,Z4857,Z705,Z705⟩,⟨(R u98 Z1754 98),(R (R Z5705 u56 56) u120 120),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u98 Z2605 98),Z6985,(R u98 Z2605 98),(R u98 Z2605 98)⟩,Z3733⟩,⟨⟨Z976,(R Z5151 u84 84),Z976,Z976⟩,⟨(R Z1949 u34 34),(R (R Z5872 u56 56) u120 120),(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨Z2842,(R Z7213 u75 75),Z2842,Z2842⟩,Z4019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4168 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1058 117),(R Z5206 u90 90),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u7 Z1993 7),Z6127,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2945 57),(R Z7285 u75 75),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z295 u78 78),Z4427,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5375 u90 90),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2255,Z6737,Z2255,Z2255⟩,⟨(R u126 Z3306 126),Z7671,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z4762 u84 84),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R u91 Z1591 91),Z5603,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2437,(R Z6874 u108 108),Z2437,Z2437⟩,Z3568⟩,⟨⟨(R u16 (R u14 Z774 14) 16),Z4897,(R u16 (R u14 Z774 14) 16),(R u16 (R u14 Z774 14) 16)⟩,⟨(R u107 Z1799 107),Z5746,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R Z2661 u123 123),(R (R Z7049 u75 75) u108 108),(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3821⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4227,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1104,Z5267,Z1104,Z1104⟩,⟨Z2035,Z6358,Z2035,Z2035⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7377,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4504 u56 56) u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u91 Z1369 91),(R (R (R Z5409 u56 56) u90 90) u120 120),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2321,(R (R Z6760 u75 75) u108 108),Z2321,Z2321⟩,⟨Z3359,(R Z7749 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u16 Z557 16),(R Z4793 u90 90),(R u16 Z557 16),(R u16 Z557 16)⟩,⟨Z1650,Z5636,Z1650,Z1650⟩,⟨(R (R Z2503 u80 80) u108 108),(R Z6897 u108 108),(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,Z3619⟩,⟨⟨Z859,(R (R Z5081 u84 84) u90 90),Z859,Z859⟩,⟨(R u98 Z1847 98),Z5781,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7097 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4275 u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1132 7),Z5306,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2082 u120 120),Z6498,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7518 u108 108),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4640 u56 56) u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1470 u30 30),(R (R Z5529 u56 56) u120 120),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u62 Z2351 62),Z6806,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3443,(R Z7792 u108 108),Z3443,Z3443⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z4835 u56 56) u120 120),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u65 Z1703 65),Z5671,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2567,(R Z6928 u108 108),Z2567,Z2567⟩,Z3691⟩,⟨⟨Z924,(R (R (R Z5124 u56 56) u84 84) u120 120),Z924,Z924⟩,⟨Z1899,Z5842,Z1899,Z1899⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7163 u108 108),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,(R (R Z3963 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z192 u84 84),(R Z4311 u90 90),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u71 Z1171 71),(R Z5350 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2157 u34 34),Z6713,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R u126 (R Z3210 u125 125) 126),(R Z7588 u28 28),(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4698 u56 56) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1553,Z5570,Z1553,Z1553⟩,⟨(R Z2396 u78 78),Z6832,(R Z2396 u78 78),(R Z2396 u78 78)⟩,Z3512⟩,⟨⟨(R u16 (R u7 Z714 7) 16),Z4862,(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨(R u98 Z1758 98),Z5710,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2620,(R Z6999 u28 28),Z2620,Z2620⟩,Z3741⟩,⟨⟨Z983,(R Z5166 u84 84),Z983,Z983⟩,⟨Z1954,Z5978,Z1954,Z1954⟩,⟨(R Z2851 u53 53),(R Z7227 u75 75),(R Z2851 u53 53),(R Z2851 u53 53)⟩,(R (R Z4040 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4136 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z995 u28 28),(R (R (R Z5180 u56 56) u84 84) u120 120),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u98 Z1963 98),(R Z6014 u108 108),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u117 Z2866 117),(R (R Z7252 u28 28) u75 75),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4383,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1193,(R Z5361 u90 90),Z1193,Z1193⟩,⟨(R u98 Z2171 98),Z6719,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R Z3234 u64 64),(R Z7594 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u14 Z447 14),(R (R Z4722 u56 56) u120 120),(R u14 Z447 14),(R u14 Z447 14)⟩,⟨(R Z1574 u27 27),(R (R Z5585 u56 56) u120 120),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2417,(R Z6843 u28 28),Z2417,Z2417⟩,Z3528⟩,⟨⟨(R u7 Z723 7),(R (R Z4880 u56 56) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u98 Z1763 98),Z5725,(R u98 Z1763 98),(R u98 Z1763 98)⟩,⟨Z2637,(R Z7018 u108 108),Z2637,Z2637⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4180 u56 56) u84 84) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1076,Z5233,Z1076,Z1076⟩,⟨(R u71 Z2010 71),Z6158,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2952 121),Z7325,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z310 7),Z4443,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u57 Z1253 57),(R Z5390 u90 90),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2260,(R Z6744 u108 108),Z2260,Z2260⟩,⟨Z3322,(R Z7695 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R Z515 u43 43),Z4773,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u91 Z1598 91),(R (R Z5614 u56 56) u120 120),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u107 Z2446 107),(R Z6884 u75 75),(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3593⟩,⟨⟨(R u1 Z817 1),(R Z5062 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1823,(R (R Z5765 u56 56) u120 120),Z1823,Z1823⟩,⟨Z2670,(R Z7058 u28 28),Z2670,Z2670⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4242 u56 56) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1110,Z5276,Z1110,Z1110⟩,⟨(R Z2055 u56 56),(R Z6386 u108 108),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3071,(R Z7394 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z330 71),Z4562,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R u91 (R Z1391 u75 75) 91) u123 123),Z5509,(R (R u91 (R Z1391 u75 75) 91) u123 123),(R (R u91 (R Z1391 u75 75) 91) u123 123)⟩,⟨Z2330,Z6772,Z2330,Z2330⟩,⟨Z3384,(R Z7760 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R (R (R Z594 u75 75) u80 80) u108 108),Z4814,(R (R (R Z594 u75 75) u80 80) u108 108),(R (R (R Z594 u75 75) u80 80) u108 108)⟩,⟨(R Z1657 u80 80),(R (R Z5650 u56 56) u120 120),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u57 Z2509 57),(R Z6905 u75 75),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3647⟩,⟨⟨Z882,(R Z5103 u84 84),Z882,Z882⟩,⟨(R u98 Z1856 98),Z5817,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u117 Z2749 117),(R Z7124 u108 108),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3877⟩⟩,⟨⟨⟨Z162,(R Z4286 u90 90),Z162,Z162⟩,⟨(R u7 Z1143 7),(R Z5330 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6526,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7529 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4662 u56 56) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1487,Z5540,Z1487,Z1487⟩,⟨(R u62 Z2362 62),Z6812,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3469,(R Z7828 u108 108),Z3469,Z3469⟩⟩,⟨⟨(R u16 (R u14 Z653 14) 16),Z4842,(R u16 (R u14 Z653 14) 16),(R u16 (R u14 Z653 14) 16)⟩,⟨(R u98 Z1744 98),(R (R Z5690 u56 56) u120 120),(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨(R Z2586 u34 34),Z6957,(R Z2586 u34 34),(R Z2586 u34 34)⟩,Z3708⟩,⟨⟨(R u91 Z954 91),(R Z5141 u84 84),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u117 Z1911 117),Z5852,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z7179 u75 75),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩,(R Z3988 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4144 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1046 u53 53),(R (R (R Z5190 u56 56) u84 84) u120 120),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1977,Z6058,Z1977,Z1977⟩,⟨(R u57 Z2938 57),(R (R Z7261 u75 75) u108 108),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4404,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1207 u56 56),(R Z5366 u90 90),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),Z6724,(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,⟨(R (R Z3260 u123 123) u125 125),(R Z7614 u108 108),(R (R Z3260 u123 123) u125 125),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨(R u14 Z457 14),(R (R Z4727 u56 56) u120 120),(R u14 Z457 14),(R u14 Z457 14)⟩,⟨Z1583,Z5591,Z1583,Z1583⟩,⟨(R u107 Z2428 107),Z6849,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3545⟩,⟨⟨(R u71 Z751 71),(R (R Z4886 u56 56) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1788,(R (R Z5735 u56 56) u120 120),Z1788,Z1788⟩,⟨Z2646,(R Z7032 u108 108),Z2646,Z2646⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4188 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1082,Z5245,Z1082,Z1082⟩,⟨(R u71 Z2018 71),(R Z6178 u75 75),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2963 121),Z7346,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4459 u56 56) u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1279 121),(R Z5398 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2267 u43 43),(R Z6750 u75 75),(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3337,Z7713,Z3337,Z3337⟩⟩,⟨⟨Z546,Z4782,Z546,Z546⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5626,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u16 Z2461 16),Z6889,(R u16 Z2461 16),(R u16 Z2461 16)⟩,Z3608⟩,⟨⟨(R u65 Z845 65),(R Z5067 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1827,Z5772,Z1827,Z1827⟩,⟨Z2681,(R Z7064 u108 108),Z2681,Z2681⟩,Z3859⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z4248,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1123,Z5293,Z1123,Z1123⟩,⟨Z2071,Z6422,Z2071,Z2071⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7497 u108 108),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z334,Z4582,Z334,Z334⟩,⟨(R u91 Z1427 91),Z5514,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2339,Z6795,Z2339,Z2339⟩,⟨Z3390,(R (R Z7765 u28 28) u108 108),Z3390,Z3390⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),Z4819,(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨(R u98 (R u65 Z1689 65) 98),Z5656,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R u121 Z2542 121),Z6918,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3663⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5112 u56 56) u84 84) u120 120),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1869 u108 108),(R (R Z5825 u56 56) u120 120),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u117 Z2758 117),(R Z7141 u108 108),(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z3881⟩⟩,⟨⟨⟨Z166,(R Z4292 u90 90),Z166,Z166⟩,⟨(R u7 Z1149 7),(R Z5339 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6594,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3203 126),(R Z7561 u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z370 71),Z4676,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1497 u125 125),(R (R Z5548 u56 56) u120 120),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u62 (R u14 Z2368 14) 62),Z6816,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3498,(R Z7838 u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u16 (R u14 Z665 14) 16),Z4852,(R u16 (R u14 Z665 14) 16),(R u16 (R u14 Z665 14) 16)⟩,⟨(R u98 Z1751 98),Z5696,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u98 Z2598 98),(R Z6967 u108 108),(R u98 Z2598 98),(R u98 Z2598 98)⟩,Z3725⟩,⟨⟨Z971,(R Z5147 u84 84),Z971,Z971⟩,⟨Z1928,(R (R Z5861 u56 56) u120 120),Z1928,Z1928⟩,⟨(R u126 Z2816 126),(R Z7203 u75 75),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4159 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u117 Z1053 117),(R Z5198 u90 90),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u7 Z1987 7),Z6114,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2942 57),(R Z7275 u75 75),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z289,Z4416,Z289,Z289⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5371 u90 90),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R (R u107 (R Z2241 u75 75) 107) u123 123),Z6732,(R (R u107 (R Z2241 u75 75) 107) u123 123),(R (R u107 (R Z2241 u75 75) 107) u123 123)⟩,⟨(R u126 Z3294 126),(R Z7628 u108 108),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z481,(R Z4756 u84 84),Z481,Z481⟩,⟨Z1588,Z5598,Z1588,Z1588⟩,⟨(R u107 Z2433 107),(R Z6865 u108 108),(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3563⟩,⟨⟨(R u16 (R u14 Z771 14) 16),Z4892,(R u16 (R u14 Z771 14) 16),(R u16 (R u14 Z771 14) 16)⟩,⟨(R u107 Z1793 107),Z5741,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2655,(R Z7040 u75 75),Z2655,Z2655⟩,Z3782⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4207,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1101 u30 30),Z5260,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2023 71),(R Z6277 u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7358 u28 28) u108 108),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z321 71),Z4474,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1312 u28 28),(R (R (R Z5405 u56 56) u90 90) u120 120),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2318,(R Z6755 u75 75),Z2318,Z2318⟩,⟨Z3353,(R Z7727 u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u16 Z551 16),(R Z4789 u90 90),(R u16 Z551 16),(R u16 Z551 16)⟩,⟨Z1639,Z5632,Z1639,Z1639⟩,⟨Z2482,Z6894,Z2482,Z2482⟩,Z3613⟩,⟨⟨(R u65 Z853 65),(R (R Z5075 u84 84) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1837,Z5777,Z1837,Z1837⟩,⟨Z2695,Z7090,Z2695,Z2695⟩,Z3863⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4264 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1127,Z5301,Z1127,Z1127⟩,⟨(R Z2079 u120 120),Z6442,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R (R Z3120 u108 108) u123 123),Z7513,(R (R Z3120 u108 108) u123 123),(R (R Z3120 u108 108) u123 123)⟩⟩,⟨⟨(R u7 Z338 7),Z4627,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1447,Z5520,Z1447,Z1447⟩,⟨(R Z2346 u125 125),Z6801,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3427,(R Z7787 u108 108),Z3427,Z3427⟩⟩,⟨⟨Z625,Z4828,Z625,Z625⟩,⟨(R u65 Z1698 65),Z5666,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6923,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3677⟩,⟨⟨(R Z915 u90 90),(R Z5116 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1894 u53 53),Z5838,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R (R u117 Z2767 117) u125 125),Z7155,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,Z3886⟩⟩,⟨⟨⟨Z189,(R (R (R Z4304 u56 56) u90 90) u120 120),Z189,Z189⟩,⟨(R u71 Z1165 71),(R Z5345 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2128 121),(R Z6694 u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3207 126),Z7581,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4688,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u126 Z1535 126),Z5564,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2386 126),Z6822,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3505⟩,⟨⟨(R u16 (R u7 Z707 7) 16),Z4858,(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨(R u98 Z1755 98),(R (R Z5706 u56 56) u120 120),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2608,(R Z6988 u108 108),Z2608,Z2608⟩,Z3735⟩,⟨⟨Z977,(R (R (R Z5154 u56 56) u84 84) u120 120),Z977,Z977⟩,⟨(R Z1950 u34 34),Z5954,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2843,(R Z7216 u75 75),Z2843,Z2843⟩,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4172 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 Z1062 117),(R Z5207 u90 90),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u7 Z1995 7),Z6134,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2946 57),(R (R Z7288 u75 75) u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z298 u78 78),Z4428,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1235,(R Z5376 u90 90),Z1235,Z1235⟩,⟨Z2256,(R Z6738 u28 28),Z2256,Z2256⟩,⟨(R Z3315 u120 120),(R Z7683 u108 108),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R Z490 u90 90),(R (R (R Z4765 u56 56) u84 84) u120 120),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u91 Z1592 91),(R (R Z5605 u56 56) u120 120),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u107 Z2438 107),Z6876,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3569⟩,⟨⟨(R u16 Z777 16),(R (R Z4901 u56 56) u120 120),(R u16 Z777 16),(R u16 Z777 16)⟩,⟨(R u107 Z1805 107),(R (R Z5750 u56 56) u120 120),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R Z2663 u123 123),(R Z7051 u75 75),(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4228,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1105,Z5269,Z1105,Z1105⟩,⟨Z2041,Z6359,Z2041,Z2041⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7378,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z326 71),Z4515,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u91 Z1372 91),(R Z5411 u90 90),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2323,(R Z6761 u75 75),Z2323,Z2323⟩,⟨Z3372,(R (R Z7750 u28 28) u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u16 Z559 16),(R (R (R Z4796 u56 56) u90 90) u120 120),(R u16 Z559 16),(R u16 Z559 16)⟩,⟨(R Z1653 u80 80),Z5637,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R Z2504 u80 80),Z6898,(R Z2504 u80 80),(R Z2504 u80 80)⟩,Z3620⟩,⟨⟨Z864,(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),Z864,Z864⟩,⟨(R u98 Z1848 98),Z5782,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R (R Z2715 u84 84) u120 120),Z7102,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3873⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4276 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z5310 u56 56) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2083,Z6506,Z2083,Z2083⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7520,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),Z4642,(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨(R Z1471 u30 30),Z5532,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u62 Z2354 62),Z6807,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3451,(R Z7819 u108 108),Z3451,Z3451⟩⟩,⟨⟨(R Z647 u78 78),Z4836,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u98 Z1739 98),Z5680,(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨(R Z2581 u34 34),Z6946,(R Z2581 u34 34),(R Z2581 u34 34)⟩,Z3692⟩,⟨⟨(R Z938 u27 27),(R (R (R Z5135 u56 56) u84 84) u120 120),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u117 Z1900 117),(R (R Z5844 u56 56) u120 120),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2772,Z7165,Z2772,Z2772⟩,(R Z3978 u84 84)⟩⟩,⟨⟨⟨Z194,(R Z4312 u90 90),Z194,Z194⟩,⟨(R u71 Z1172 71),(R Z5351 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2159,(R Z6714 u75 75),Z2159,Z2159⟩,⟨Z3211,(R Z7590 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4699 u56 56) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1557,Z5571,Z1557,Z1557⟩,⟨Z2401,Z6834,Z2401,Z2401⟩,Z3517⟩,⟨⟨(R u7 Z716 7),(R (R Z4865 u56 56) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u98 Z1759 98),Z5711,(R u98 Z1759 98),(R u98 Z1759 98)⟩,⟨Z2623,Z7002,Z2623,Z2623⟩,Z3752⟩,⟨⟨Z986,(R (R (R Z5169 u56 56) u84 84) u120 120),Z986,Z986⟩,⟨(R u98 Z1955 98),Z5986,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u117 Z2862 117),(R Z7236 u75 75),(R u117 Z2862 117),(R u117 Z2862 117)⟩,Z4042⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34363 ok34363)
