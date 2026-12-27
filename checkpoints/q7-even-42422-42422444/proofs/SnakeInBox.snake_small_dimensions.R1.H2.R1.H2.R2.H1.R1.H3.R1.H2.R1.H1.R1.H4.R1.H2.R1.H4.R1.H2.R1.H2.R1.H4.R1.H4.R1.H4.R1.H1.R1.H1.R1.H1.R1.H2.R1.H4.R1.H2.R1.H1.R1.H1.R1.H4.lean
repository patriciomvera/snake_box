import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s18157 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109956263641140) (lf 57349) (lf 57349)) (node (lf 1466419) (lf 6494019607249497178132) (lf 1466419) (lf 1466419)) (lf 13208400242012121219142) (lf 3375481)) (node (node (lf 81605370723245044590002182) (lf 1053942375477149750) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 5033730115) (lf 999903583229689918) (lf 5033730115) (lf 5033730115)) (lf 811091) (lf 128649974677515)) (node (node (lf 10335977612) (lf 105559156686912) (lf 10335977612) (lf 10335977612)) (lf 44535388921925) (lf 3383707) (lf 105557411659816)) (node (node (lf 162730942472230) (lf 136347495694420) (lf 162730942472230) (lf 162730942472230)) (lf 66526963769429) (lf 3227973) (lf 1144008871808237612))) (node (node (node (lf 1597579) (lf 139646433132596) (lf 1597579) (lf 1597579)) (node (lf 11437512784544503578662) (lf 936838887815544854) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 1876169) (lf 3359103)) (node (node (lf 3288604689) (lf 13422395464) (lf 3288604689) (lf 3288604689)) (node (lf 55530505183301) (lf 7969885260326791331908) (lf 55530505183301) (lf 55530505183301)) (lf 8121147495) (lf 1026904284635496472)) (node (node (lf 10625612834976808763408) (lf 1026926274868412480) (lf 10625612834976808763408) (lf 10625612834976808763408)) (lf 6375989319) (lf 3162391) (lf 688168)) (node (node (lf 24741897609229) (lf 1144040757645852768) (lf 24741897609229) (lf 24741897609229)) (lf 12765696389844703002650) (lf 3178833) (lf 94563637755948))) (node (node (node (lf 11074183301) (lf 12214501430) (lf 11074183301) (lf 11074183301)) (node (lf 136902151184537) (lf 118759604551712) (lf 136902151184537) (lf 136902151184537)) (lf 7315693645) (lf 11543863340)) (node (node (lf 1220629) (lf 17046683724) (lf 1220629) (lf 1220629)) (lf 12027736546106405347334) (lf 206716307144792) (lf 864774697781821464)) (node (node (lf 29140078338083) (lf 1144024264971337800) (lf 29140078338083) (lf 29140078338083)) (lf 101553310987325458780586000) (lf 3211559) (lf 1117002666804314152)) (node (node (lf 7449485359) (lf 828743704692031500) (lf 7449485359) (lf 7449485359)) (lf 1585320401457315920) (lf 3490139) (lf 1116987273641672748))) (node (node (node (lf 614411) (lf 1026920777310109750) (lf 614411) (lf 614411)) (node (lf 864796144030826654) (lf 855785095410728998) (lf 864796144030826654) (lf 864796144030826654)) (lf 17114718383) (lf 15301640203)) (node (node (lf 48929945346069) (lf 15704342624) (lf 48929945346069) (lf 48929945346069)) (lf 1646791) (lf 140204243271902) (lf 1116976278525345816)) (node (node (lf 1368103) (lf 126450683035724) (lf 1368103) (lf 1368103)) (lf 12544308436063486623764) (lf 3424565) (lf 125351037239336)) (node (node (lf 1450033) (lf 7453232280287582666764) (lf 1450033) (lf 1450033)) (lf 15772442787) (lf 3408231) (lf 13422362676)))) (node (node (node (node (lf 155659) (lf 1144024264971190324) (lf 155659) (lf 155659)) (node (lf 3691405331) (lf 936849887495585812) (lf 3691405331) (lf 3691405331)) (lf 15504007335) (lf 3473785)) (node (node (lf 1695889) (lf 9371972910223507357750) (lf 1695889) (lf 1695889)) (node (lf 13356277955) (lf 999906881764573252) (lf 13356277955) (lf 13356277955)) (lf 2023651) (lf 774702701744554008)) (node (node (lf 4228128799) (lf 1053947873035124800) (lf 4228128799) (lf 4228128799)) (lf 42336231399437) (lf 3260685) (lf 6442876968)) (node (node (lf 10994466657705893576714) (lf 1053968763756265556) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 66526426865689) (lf 3211591) (lf 11543461932))) (node (node (node (lf 873787397950750852) (lf 136347495645236) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 101717107957927) (lf 114361557975062) (lf 101717107957927) (lf 101717107957927)) (lf 61030076604459) (lf 3473791)) (node (node (lf 11879456909) (lf 125357748158536) (lf 11879456909) (lf 11879456909)) (node (lf 97926090784102505085681668) (lf 8191291228506517274698) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 7986798647) (lf 819738701508034584)) (node (node (lf 2617548835) (lf 8634103152771341254720) (lf 2617548835) (lf 2617548835)) (lf 14027448519) (lf 3326231) (lf 15435874344)) (node (node (lf 97318390292645) (lf 9372063010803357253738) (lf 97318390292645) (lf 97318390292645)) (lf 69825498701915) (lf 3293521) (lf 1053936877918847020))) (node (node (node (lf 319495) (lf 126456051843126) (lf 319495) (lf 319495)) (node (lf 1116998273120780440) (lf 7674593222366639472676) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 69826438324327) (lf 1116987274916986924)) (node (node (lf 10182836929063844724740) (lf 15435874388) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 1646665) (lf 1007723) (lf 8412616101106624823320)) (node (node (lf 55528894308389) (lf 8634103157169387765832) (lf 55528894308389) (lf 55528894308389)) (lf 14027448521) (lf 3326247) (lf 128649974612008)) (node (node (lf 7449468967) (lf 7453151215494289850380) (lf 7449468967) (lf 7449468967)) (lf 1859683) (lf 3375457) (lf 8634103141776224976940))) (node (node (node (lf 1663115) (lf 1144014369366573110) (lf 1663115) (lf 1663115)) (node (lf 1144019320927797406) (lf 936849888703545382) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 1958097) (lf 15704612970)) (node (node (lf 1261056276323049492) (lf 128658162139236) (lf 1261056276323049492) (lf 1261056276323049492)) (lf 1646789) (lf 1148553160883421374) (lf 1116976278525444120)) (node (node (lf 56628540137507) (lf 128649974775884) (lf 56628540137507) (lf 56628540137507)) (lf 14967054535) (lf 3359031) (lf 1035953265466703912)) (node (node (lf 35737416572945) (lf 909828289194442764) (lf 35737416572945) (lf 35737416572945)) (lf 13134604257418382426148) (lf 3391851) (lf 786484)))) (node (node (node (node (lf 548883) (lf 126450682921012) (lf 548883) (lf 548883)) (node (lf 29140480991253) (lf 7674737328758622568468) (lf 29140480991253) (lf 29140480991253)) (lf 15503777959) (lf 3219847)) (node (node (lf 1433759) (lf 12885524544) (lf 1433759) (lf 1433759)) (node (lf 13624729795) (lf 999917876880851032) (lf 13624729795) (lf 13624729795)) (lf 1859763) (lf 83568923836440)) (node (node (lf 4228112407) (lf 1035933474257272896) (lf 4228112407) (lf 4228112407)) (lf 12249124497688531337228) (lf 3244303) (lf 139646432870440)) (node (node (lf 783720904639398026) (lf 1117019159478976602) (lf 783720904639398026) (lf 783720904639398026)) (lf 66526426767385) (lf 3342663) (lf 139649520484396))) (node (node (node (lf 2483200005) (lf 128649974775860) (lf 2483200005) (lf 2483200005)) (node (lf 9076653869361651925158) (lf 828753601236353050) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 129207851638955) (lf 9328558120)) (node (node (lf 14027202705) (lf 139651399532616) (lf 14027202705) (lf 14027202705)) (lf 1026930679425286276) (lf 17114783975) (lf 10201284632)) (node (node (lf 12013838499) (lf 1026930672914759752) (lf 12013838499) (lf 12013838499)) (lf 14966972619) (lf 3178785) (lf 105558753935400)) (node (node (lf 792728653582860428) (lf 118759604838488) (lf 792728653582860428) (lf 792728653582860428)) (lf 12913288357932668928030) (lf 3424597) (lf 1026915279752036396))) (node (node (node (lf 10201727108) (lf 864791189650931766) (lf 10201727108) (lf 10201727108)) (node (lf 69823350956079) (lf 7969786163542802956324) (lf 69823350956079) (lf 69823350956079)) (lf 13503516619794991923246) (lf 136348770959412)) (node (node (lf 10268876933) (lf 786522) (lf 10268876933) (lf 10268876933)) (lf 48933703852101) (lf 2089087) (lf 83568924131352)) (node (node (lf 88255274378863047984037892) (lf 9150639012831959007304) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 6107603027) (lf 3162411) (lf 125351037141032)) (node (node (lf 12819243183) (lf 8781316788803793485836) (lf 12819243183) (lf 12819243183)) (lf 7181492323) (lf 3514795) (lf 9371999926323713490988))) (node (node (node (lf 81000834017446539126980612) (lf 1035927976699134006) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 175926223028256) (lf 7231979452087373643814) (lf 175926223028256) (lf 175926223028256)) (lf 15973613744) (lf 109956263641095)) (node (node (lf 14564139161) (lf 136355146301546) (lf 14564139161) (lf 14564139161)) (lf 1663051) (lf 3227907) (lf 864785690750451752)) (node (node (lf 88859811120685952352403462) (lf 1144039658134208588) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1108007568621060294) (lf 3522871) (lf 864785690750517292)) (node (node (lf 106114751783085) (lf 936830091722407956) (lf 106114751783085) (lf 106114751783085)) (lf 15369789637) (lf 3285391) (lf 17046683700)))) (node (node (node (node (lf 1335429) (lf 6040485940) (lf 1335429) (lf 1335429)) (node (lf 1387172460461588500) (lf 114354578259990) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 16711999717) (lf 3441021)) (node (node (lf 1187857) (lf 125357211287616) (lf 1187857) (lf 1187857)) (node (lf 15235375299) (lf 7969876249829001691198) (lf 15235375299) (lf 15235375299)) (lf 958565) (lf 8412490000317058220056)) (node (node (lf 14966841503) (lf 105559559454784) (lf 14966841503) (lf 14966841503)) (lf 7449747535) (lf 3178773) (lf 1035927976698888232)) (node (node (lf 1053937981793255562) (lf 1035953265466703968) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 16711884953) (lf 3195211) (lf 8633941012189639344172))) (node (node (node (lf 1351813) (lf 1144039658134208564) (lf 1351813) (lf 1351813)) (node (lf 1107989974220161190) (lf 972867685371379744) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 129207784521898) (lf 126450682626055)) (node (node (lf 1812127763) (lf 15301640268) (lf 1812127763) (lf 1812127763)) (lf 56629748359235) (lf 2039929) (lf 128653061865496)) (node (node (lf 15235080355) (lf 1117002666804412488) (lf 15235080355) (lf 15235080355)) (lf 16040845519) (lf 3326241) (lf 109956263641128)) (node (node (lf 1433647) (lf 6051198665889813790732) (lf 1433647) (lf 1433647)) (lf 53332690018385) (lf 3178841) (lf 94564443177004))) (node (node (node (lf 13423018128) (lf 900819987475267638) (lf 13423018128) (lf 13423018128)) (node (lf 140200686117039) (lf 8191291207615796346916) (lf 140200686117039) (lf 140200686117039)) (lf 16040943823) (lf 1138764)) (node (node (lf 10256632915856673923078) (lf 16643981402) (lf 10256632915856673923078) (lf 10256632915856673923078)) (lf 13490512069) (lf 14093884496544902398014) (lf 1116976278525280280)) (node (node (lf 125355869642914) (lf 128649974677580) (lf 125355869642914) (lf 125355869642914)) (lf 1728659) (lf 3178801) (lf 139646433132584)) (node (node (lf 16040452267) (lf 828752500785184780) (lf 16040452267) (lf 16040452267)) (lf 15369789635) (lf 3457381) (lf 100061195714612))) (node (node (node (lf 774698310208405636) (lf 1026920777310224438) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 106115624272048) (lf 972878686393663536) (lf 106115624272048) (lf 106115624272048)) (lf 974899) (lf 6040420363)) (node (node (lf 86871821664394) (lf 900825484630753344) (lf 86871821664394) (lf 86871821664394)) (lf 113263322349706) (lf 3318163) (lf 94564442800168)) (node (node (lf 126456052433063) (lf 1144050653250650188) (lf 126456052433063) (lf 126456052433063)) (lf 135254830153926) (lf 3440961) (lf 94564040212524)) (node (node (lf 12953460909) (lf 7305649324896429572116) (lf 12953460909) (lf 12953460909)) (lf 125909249589412) (lf 3359091) (lf 105559156588596))))) (node (node (node (node (node (lf 548869) (lf 109956800512052) (lf 548869) (lf 548869)) (node (lf 3691421747) (lf 7674638249566820237332) (lf 3691421747) (lf 3691421747)) (lf 13208400242012121219110) (lf 3408249)) (node (node (lf 1187979) (lf 1116992771199860790) (lf 1187979) (lf 1187979)) (node (lf 5570601027) (lf 909834889216999492) (lf 5570601027) (lf 5570601027)) (lf 811059) (lf 139646433132555)) (node (node (lf 1302559) (lf 105559559340096) (lf 1302559) (lf 1302559)) (lf 59928820162635) (lf 3178765) (lf 5100699688)) (node (node (lf 162730942472228) (lf 139646433230932) (lf 162730942472228) (lf 162730942472228)) (lf 53332287332377) (lf 3260741) (lf 819749696221659180))) (node (node (node (lf 1335443) (lf 125351037190196) (lf 1335443) (lf 1335443)) (node (lf 11437512784544503578646) (lf 972867685371379734) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 2040009) (lf 3383707)) (node (node (lf 5436088337) (lf 13422461000) (lf 5436088337) (lf 5436088337)) (node (lf 55531042054213) (lf 7674755369545411149892) (lf 55531042054213) (lf 55531042054213)) (lf 8121147447) (lf 100065759117336)) (node (node (lf 10625756950164884619280) (lf 1035933474257371200) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 7449731143) (lf 3211543) (lf 737320)) (node (node (lf 26941055082509) (lf 1144050653250650208) (lf 26941055082509) (lf 26941055082509)) (lf 12765696388194831515674) (lf 3211601) (lf 94564040409132))) (node (node (node (lf 13221666949) (lf 12214550582) (lf 13221666949) (lf 13221666949)) (node (lf 105565532897432) (lf 972885277557686304) (lf 105565532897432) (lf 105565532897432)) (lf 7315693613) (lf 94567328809004)) (node (node (lf 46732801122323) (lf 737364) (lf 46732801122323) (lf 46732801122323)) (lf 12027736546106338197510) (lf 16711884985) (lf 8412580072309605793816)) (node (node (lf 55528894275619) (lf 1053952271081799752) (lf 55528894275619) (lf 55528894275619)) (lf 12396576851988690042896) (lf 3227943) (lf 5637767208)) (node (node (lf 4228243499) (lf 7010429357724455305228) (lf 4228243499) (lf 4228243499)) (lf 1585320401457315872) (lf 3162463) (lf 1026915279752134700))) (node (node (node (lf 1155211) (lf 1035927976699068470) (lf 1155211) (lf 1155211)) (node (lf 1144019871287656622) (lf 882806693175001126) (lf 1144019871287656622) (lf 1144019871287656622)) (lf 140203773485263) (lf 15301959780)) (node (node (lf 48930482233367) (lf 16643981408) (lf 48930482233367) (lf 48930482233367)) (lf 14027399365) (lf 140204243271870) (lf 1026904284635807768)) (node (node (lf 30239321546787) (lf 128649974726732) (lf 30239321546787) (lf 30239321546787)) (lf 12544308434414017740820) (lf 3473717) (lf 128649974775848)) (node (node (lf 35737416622125) (lf 828755799320117260) (lf 35737416622125) (lf 35737416622125)) (lf 8634112179769926238370) (lf 3424615) (lf 622644)))) (node (node (node (node (lf 286731) (lf 5637767220) (lf 286731) (lf 286731)) (node (lf 12282388643) (lf 7674701299961603538964) (lf 12282388643) (lf 12282388643)) (lf 16040911047) (lf 3506553)) (node (node (lf 1302667) (lf 9371981917422762115126) (lf 1302667) (lf 1302667)) (node (lf 13624713411) (lf 1071964475802632260) (lf 13624713411) (lf 13624713411)) (lf 2023635) (lf 83566373699608)) (node (node (lf 6375612447) (lf 1116998268757835840) (lf 6375612447) (lf 6375612447)) (lf 59928551710733) (lf 3326221) (lf 125351036878888)) (node (node (lf 90068884478223274941366282) (lf 1144040757645852756) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 66526963769417) (lf 3227975) (lf 125355869110316))) (node (node (node (lf 1409392645) (lf 139646433181748) (lf 1409392645) (lf 1409392645)) (node (lf 105015777091751) (lf 936853181466918934) (lf 105015777091751) (lf 105015777091751)) (lf 109412288176133265261609034) (lf 3506559)) (node (node (lf 14026940557) (lf 126457259802696) (lf 14026940557) (lf 14026940557)) (lf 125357748953282) (lf 17114800375) (lf 109961363914776)) (node (node (lf 2885984291) (lf 109956800544840) (lf 2885984291) (lf 2885984291)) (lf 14966989007) (lf 3408153) (lf 16643981352)) (node (node (lf 97318390292621) (lf 101166076616740) (lf 97318390292621) (lf 97318390292621)) (lf 69825498701903) (lf 3342673) (lf 1116987273641558060))) (node (node (node (lf 581639) (lf 128655075131446) (lf 581639) (lf 581639)) (node (lf 136352328261784) (lf 828755800930730020) (lf 136352328261784) (lf 136352328261784)) (lf 61030076833839) (lf 9328869428)) (node (node (lf 10182981044251920580612) (lf 15704342612) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 44535120453701) (lf 1007707) (lf 8633977029991542095896)) (node (node (lf 55528088969221) (lf 9371972920119112007752) (lf 55528088969221) (lf 55528088969221)) (lf 14027399313) (lf 3408169) (lf 136347495530536)) (node (node (lf 7449600047) (lf 7674512144379207122956) (lf 7449600047) (lf 7449600047)) (lf 6913040483) (lf 3408225) (lf 9150611975841031946284))) (node (node (node (lf 1155085) (lf 100061598613558) (lf 1155085) (lf 1155085)) (node (lf 1581121) (lf 972878685722574886) (lf 1581121) (lf 1581121)) (lf 1958065) (lf 16643981323)) (node (node (lf 12416393365) (lf 136354743648356) (lf 12416393365) (lf 12416393365)) (lf 14564335817) (lf 3162371) (lf 8486529178191163850776)) (node (node (lf 56628540203047) (lf 136347495694412) (lf 56628540203047) (lf 56628540203047)) (lf 16577716441) (lf 3408183) (lf 1117018059967332392)) (node (node (lf 91880723694654925561987088) (lf 936849886958714892) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 13134604253569890156580) (lf 3441003) (lf 15301640244)))) (node (node (node (node (lf 77978150488493595035746308) (lf 128649974612020) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1387172460461703204) (lf 7674755343157132083220) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 131407143297191) (lf 3375485)) (node (node (lf 1695903) (lf 12885590080) (lf 1695903) (lf 1695903)) (node (lf 14161600707) (lf 1071975470918910040) (lf 14161600707) (lf 14161600707)) (lf 1728691) (lf 1026904284635398168)) (node (node (lf 6375596055) (lf 1053947873035190336) (lf 6375596055) (lf 6375596055)) (lf 5436465227) (lf 3260687) (lf 12214255656)) (node (node (lf 8633859947400709554314) (lf 1117021358502264922) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 12691792317210304249880) (lf 3424585) (lf 864785691555921964))) (node (node (node (lf 4630683653) (lf 136347495694388) (lf 4630683653) (lf 4630683653)) (node (lf 1107989974287311026) (lf 891802890870751264) (lf 1107989974287311026) (lf 1107989974287311026)) (lf 130857656139978) (lf 1138728)) (node (node (lf 1543675923) (lf 688204) (lf 1543675923) (lf 1543675923)) (lf 125357547602052) (lf 2089207) (lf 10201333784)) (node (node (lf 15235063971) (lf 1053952271081635912) (lf 15235063971) (lf 15235063971)) (lf 16040714443) (lf 3211553) (lf 105559156588584)) (node (node (lf 96768634470540) (lf 666609712141336588) (lf 96768634470540) (lf 96768634470540)) (lf 17114587343) (lf 3473749) (lf 1035922479140995116))) (node (node (node (lf 109961364504708) (lf 864791190053584950) (lf 109961364504708) (lf 109961364504708)) (node (lf 106115691372719) (lf 882806693040783396) (lf 106115691372719) (lf 106115691372719)) (lf 13503584176538181550126) (lf 12214951990)) (node (node (lf 83572884127876) (lf 15301640282) (lf 83572884127876) (lf 83572884127876)) (lf 1477229061188665412) (lf 69826438225983) (lf 83569326784536)) (node (node (lf 125905692565667) (lf 9372062992111659581512) (lf 125905692565667) (lf 125905692565667)) (lf 5704933443) (lf 3195179) (lf 126450682986536)) (node (node (lf 16040468655) (lf 738667307118805004) (lf 16040468655) (lf 16040468655)) (lf 6913024067) (lf 3375461) (lf 12214255668))) (node (node (node (lf 9887797121270329483274) (lf 1053942375477051446) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 175926222913568) (lf 828759099868315690) (lf 175926222913568) (lf 175926222913568)) (lf 1007735) (lf 109956800512007)) (node (node (lf 118759605084308) (lf 139654620758136) (lf 118759605084308) (lf 118759605084308)) (lf 58829979623499) (lf 3252619) (lf 900814488306286632)) (node (node (lf 100067236438178) (lf 1144040757645852748) (lf 100067236438178) (lf 100067236438178)) (lf 122060287918278) (lf 3350935) (lf 900814488306352172)) (node (node (lf 11879702701) (lf 936830091722489876) (lf 11879702701) (lf 11879702701)) (lf 15369789605) (lf 3309935) (lf 900825483422728244)))) (node (node (node (node (lf 1597573) (lf 6443139124) (lf 1597573) (lf 1597573)) (node (lf 1499191) (lf 765702099425329174) (lf 1499191) (lf 1499191)) (lf 2040039) (lf 3473789)) (node (node (lf 2214731789) (lf 126456722931776) (lf 2214731789) (lf 2214731789)) (node (lf 8338874188302428700867) (lf 7674737351848366751806) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 958549) (lf 10200973336)) (node (node (lf 122058542669978) (lf 1026926274868363328) (lf 122058542669978) (lf 122058542669978)) (lf 5302214727) (lf 3195157) (lf 12885426216)) (node (node (lf 1417261) (lf 1053967664244621408) (lf 1417261) (lf 1417261)) (lf 136354006106264) (lf 3391821) (lf 900814488574951468))) (node (node (node (lf 1613957) (lf 1144042956669141044) (lf 1613957) (lf 1613957)) (node (lf 106115288719513) (lf 999889283538255904) (lf 106115288719513) (lf 106115288719513)) (lf 7315742821) (lf 136348770959400)) (node (node (lf 12013756563) (lf 15435874380) (lf 12013756563) (lf 12013756563)) (lf 56630151028807) (lf 1693419988264583256) (lf 136349643374616)) (node (node (lf 12013887651) (lf 1144024264971288648) (lf 12013887651) (lf 12013887651)) (lf 1712209) (lf 3178789) (lf 109956800512040)) (node (node (lf 3288719403) (lf 6124985642184786214924) (lf 3288719403) (lf 3288719403)) (lf 53332690018337) (lf 3359067) (lf 1026915279752085548))) (node (node (node (lf 106507) (lf 9150485880549023481910) (lf 106507) (lf 106507)) (node (lf 140200686117023) (lf 8781623046772594769956) (lf 140200686117023) (lf 140200686117023)) (lf 16040943791) (lf 688139)) (node (node (lf 10256632915856606773254) (lf 17046683738) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 14027399367) (lf 140204310388959) (lf 83568924196888)) (node (node (lf 1026915284114751620) (lf 136347495596108) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 46734814781461) (lf 3244337) (lf 6443188264)) (node (node (lf 12819226791) (lf 7305649320498383061004) (lf 12819226791) (lf 12819226791)) (lf 15369789603) (lf 3506533) (lf 1035927976698888244))) (node (node (node (lf 139271) (lf 1116992771199811638) (lf 139271) (lf 139271)) (node (lf 12953518256) (lf 7969876242132420296752) (lf 12953518256) (lf 12953518256)) (lf 1007715) (lf 128649974611979)) (node (node (lf 10403094669) (lf 900825485033406528) (lf 10403094669) (lf 10403094669)) (lf 128656686538890) (lf 3449251) (lf 1116987273641295912)) (node (node (lf 26940786663461) (lf 125351037190228) (lf 26940786663461) (lf 26940786663461)) (lf 135254830104774) (lf 3506497) (lf 94564442865708)) (node (node (lf 11879686289) (lf 7674584206371291693076) (lf 11879686289) (lf 11879686289)) (lf 1892455) (lf 3391859) (lf 105559559241780))))) (node (node (node (node (node (lf 155655) (lf 109957605818420) (lf 155655) (lf 155655)) (node (lf 3557187603) (lf 882806691967041556) (lf 3557187603) (lf 3557187603)) (lf 13208400238163494748198) (lf 3424633)) (node (node (lf 1302673) (lf 8486529194683838267446) (lf 1302673) (lf 1302673)) (node (lf 5033746499) (lf 936856486981271620) (lf 5033746499) (lf 5033746499)) (lf 679987) (lf 136348770959456)) (node (node (lf 2214846491) (lf 1026926274868248640) (lf 2214846491) (lf 2214846491)) (lf 44535388921869) (lf 3195149) (lf 5637570600)) (node (node (lf 1400875) (lf 1035953265466703956) (lf 1400875) (lf 1400875)) (lf 66526426865737) (lf 3342661) (lf 109962706092076))) (node (node (node (lf 1597587) (lf 126450683035700) (lf 1597587) (lf 1597587)) (node (lf 11437512780695877238806) (lf 101166210138134) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 136354878750920) (lf 3408255)) (node (node (lf 5436219409) (lf 13422510152) (lf 5436219409) (lf 5436219409)) (node (lf 55530236715013) (lf 7969903274725300846660) (lf 55530236715013) (lf 55530236715013)) (lf 8523800679) (lf 819738700702728216)) (node (node (lf 10625756967207516225552) (lf 1116998268757999680) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 7449862223) (lf 3227927) (lf 786472)) (node (node (lf 11068532859376786292772) (lf 9150621013826612281444) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 104576584825607806998102042) (lf 3244369) (lf 94564443062316))) (node (node (node (lf 13221798021) (lf 12214599734) (lf 13221798021) (lf 13221798021)) (node (lf 136352328261814) (lf 972891874627551264) (lf 136352328261814) (lf 136352328261814)) (lf 7315497005) (lf 94567328858156)) (node (node (lf 46732801155093) (lf 786516) (lf 46732801155093) (lf 46732801155093)) (lf 13893181639) (lf 136905708208312) (lf 900803493458673688)) (node (node (lf 29140078370853) (lf 1117002666804510792) (lf 29140078370853) (lf 29140078370853)) (lf 12396644407632502292496) (lf 3260711) (lf 6040420392)) (node (node (lf 7449468971) (lf 7231790286609372577804) (lf 7449468971) (lf 7449468971)) (lf 1585320401457250336) (lf 3318163) (lf 1053936877919010860))) (node (node (node (lf 1269899) (lf 1053942375476985910) (lf 1269899) (lf 1269899)) (node (lf 1144019871287656606) (lf 891813892429758502) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 140203773485231) (lf 15435874315)) (node (node (lf 48930482233365) (lf 17046683744) (lf 48930482233365) (lf 48930482233365)) (lf 14564270277) (lf 140204243140798) (lf 1035911484024766488)) (node (node (lf 30239724216359) (lf 136347495645260) (lf 30239724216359) (lf 30239724216359)) (lf 12544308436063486509076) (lf 3506485) (lf 136347495694376)) (node (node (lf 35737416605737) (lf 828759097855049740) (lf 35737416605737) (lf 35737416605737)) (lf 1876069) (lf 3457383) (lf 688180)))) (node (node (node (node (lf 548875) (lf 6040420404) (lf 548875) (lf 548875)) (node (lf 12282388627) (lf 7453367392674450538516) (lf 12282388627) (lf 12282388627)) (lf 16040911015) (lf 3539321)) (node (node (lf 1433739) (lf 9372062982216054931510) (lf 1433739) (lf 1433739)) (node (lf 14161584323) (lf 972888582535184458) (lf 14161584323) (lf 14161584323)) (lf 2023603) (lf 10200875032)) (node (node (lf 2080595991) (lf 105559156752448) (lf 2080595991) (lf 2080595991)) (lf 44535388872717) (lf 3162383) (lf 126450682724392)) (node (node (lf 129204361732267) (lf 1144050653250650196) (lf 129204361732267) (lf 129204361732267)) (lf 53332287234073) (lf 3260743) (lf 128654404042796))) (node (node (node (lf 2483134469) (lf 125351037239348) (lf 2483134469) (lf 2483134469)) (node (lf 105015642841255) (lf 972891874627551254) (lf 105015642841255) (lf 105015642841255)) (lf 109412288176133265261609002) (lf 3539327)) (node (node (lf 1450129) (lf 128656283091016) (lf 1450129) (lf 1450129)) (lf 109964384813188) (lf 2040055) (lf 10201169944)) (node (node (lf 11208532131) (lf 109957203198024) (lf 11208532131) (lf 11208532131)) (lf 16040730831) (lf 3195163) (lf 17046683688)) (node (node (lf 95119232770189) (lf 101166210785318) (lf 95119232770189) (lf 95119232770189)) (lf 69825498701855) (lf 3375445) (lf 1144008871808434220))) (node (node (node (lf 10268844165) (lf 136351656640566) (lf 10268844165) (lf 10268844165)) (node (lf 1564735) (lf 828759099465662500) (lf 1564735) (lf 1564735)) (lf 69826438291535) (lf 125353654517812)) (node (node (lf 10182981059645284720658) (lf 16643981396) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 48933166964805) (lf 1007725) (lf 9150485864056349065240)) (node (node (lf 55528894341157) (lf 8634112164368642523208) (lf 55528894341157) (lf 55528894341157)) (lf 114912791167120) (lf 3424553) (lf 139646433067048)) (node (node (lf 11879702699) (lf 7969660049559096819724) (lf 11879702699) (lf 11879702699)) (lf 7181475939) (lf 3440993) (lf 9371972904725949218860))) (node (node (node (lf 9887652990688889487364) (lf 100062001266742) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 35738356162593) (lf 999900283486847014) (lf 35738356162593) (lf 35738356162593)) (lf 16040730801) (lf 16644137080)) (node (node (lf 14563877013) (lf 139653278580836) (lf 14563877013) (lf 14563877013)) (lf 1712329) (lf 3187075) (lf 9371981900930087698456)) (node (node (lf 88858040197222780681601030) (lf 1053967664244621388) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 14967005383) (lf 3424567) (lf 1117021358502264872)) (node (node (lf 11215841098488869093392) (lf 972878683977744396) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 107598678076771388835266596) (lf 3457387) (lf 15704342580)))) (node (node (node (node (lf 1138821) (lf 136347495530548) (lf 1138821) (lf 1138821)) (node (lf 1387172460461703188) (lf 7969930269934786052116) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 9076870067985174806694) (lf 3391869)) (node (node (lf 1695919) (lf 12885639232) (lf 1695919) (lf 1695919)) (node (lf 15235342531) (lf 7305793463174249873470) (lf 15235342531) (lf 15235342531)) (lf 135255098540210) (lf 774702702281457688)) (node (node (lf 12819095707) (lf 1116998268757901376) (lf 12819095707) (lf 12819095707)) (lf 5436465223) (lf 3293455) (lf 100060658843688)) (node (node (lf 1053937981860438154) (lf 1144042956669141082) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 16711885001) (lf 3490121) (lf 864785692495446060))) (node (node (node (lf 1155205) (lf 139646433230900) (lf 1155205) (lf 1155205)) (node (lf 1107986675685277862) (lf 909817289648668704) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 130857656139946) (lf 109955994943499)) (node (node (lf 1812111379) (lf 737356) (lf 1812111379) (lf 1812111379)) (lf 125357748953220) (lf 17114783927) (lf 125354526933016)) (node (node (lf 11476983971) (lf 1026930672914825288) (lf 11476983971) (lf 11476983971)) (lf 14966972615) (lf 3244321) (lf 105559559241768)) (node (node (lf 95119165653132) (lf 5682263784414951669772) (lf 95119165653132) (lf 95119165653132)) (lf 17114587295) (lf 3490133) (lf 1053936877918912556))) (node (node (node (lf 13422952580) (lf 900819986133090358) (lf 13422952580) (lf 13422952580)) (node (lf 106115691372703) (lf 891813892295540772) (lf 106115691372703) (lf 106115691372703)) (lf 16040943847) (lf 1116992772475125814)) (node (node (lf 84022336846697872777953286) (lf 15435874394) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1477229061658452036) (lf 14093884496544902529118) (lf 1026904284635693080)) (node (node (lf 125905692565637) (lf 6040485964) (lf 125905692565637) (lf 125905692565637)) (lf 5704933395) (lf 3457325) (lf 128649974677544)) (node (node (lf 11745452199) (lf 765688905285681164) (lf 11745452199) (lf 11745452199)) (lf 6913024035) (lf 3391845) (lf 900819985864507444))) (node (node (node (lf 11611021453) (lf 1116992771199762486) (lf 11611021453) (lf 11611021453)) (node (lf 12953567416) (lf 972878685991010346) (lf 12953567416) (lf 12953567416)) (lf 974947) (lf 1144024264971190283)) (node (node (lf 1269787) (lf 900825483691229248) (lf 1269787) (lf 1269787)) (lf 99740291179273090748661770) (lf 3260675) (lf 94563637493800)) (node (node (lf 126455515504802) (lf 1117021358502264908) (lf 126455515504802) (lf 126455515504802)) (lf 135254830153938) (lf 3375425) (lf 94563100688428)) (node (node (lf 12953460911) (lf 6272631656766815633428) (lf 12953460911) (lf 12953460911)) (lf 125909316706469) (lf 3342703) (lf 105558217064500)))) (node (node (node (node (lf 1204363) (lf 126450682986548) (lf 1204363) (lf 1204363)) (node (lf 34638307581975) (lf 792723697592205334) (lf 34638307581975) (lf 34638307581975)) (lf 1892553) (lf 3506557)) (node (node (lf 3288473613) (lf 128655746220096) (lf 3288473613) (lf 3288473613)) (node (lf 1613893) (lf 7969885257028256448574) (lf 1613893) (lf 1613893)) (lf 958517) (lf 83568521281560)) (node (node (lf 53330676293657) (lf 1035933474257322048) (lf 53330676293657) (lf 53330676293657)) (lf 6375989323) (lf 3227925) (lf 13422362664)) (node (node (lf 26941055131685) (lf 1144039658134208608) (lf 26941055131685) (lf 26941055131685)) (lf 52232909840411) (lf 3457357) (lf 8633977040986658373676))) (node (node (node (lf 11074117765) (lf 1144050653250650164) (lf 11074117765) (lf 11074117765)) (node (lf 136902151184567) (lf 101166210138144) (lf 136902151184567) (lf 136902151184567)) (lf 7315742797) (lf 94567328546860)) (node (node (lf 14161240211) (lf 15704342604) (lf 14161240211) (lf 14161240211)) (lf 12027628456416746422278) (lf 206716307161204) (lf 139648178307096)) (node (node (lf 15235113123) (lf 1053952271081750600) (lf 15235113123) (lf 15235113123)) (lf 53331750412361) (lf 3227941) (lf 109957605818408)) (node (node (lf 3288719399) (lf 6272559594774731063308) (lf 3288719399) (lf 3288719399)) (lf 53332689952801) (lf 3391835) (lf 1035922479141044268))) (node (node (node (lf 221195) (lf 100061195894838) (lf 221195) (lf 221195)) (node (lf 140200551833775) (lf 828755801064947750) (lf 140200551833775) (lf 140200551833775)) (lf 17114718439) (lf 737291)) (node (node (lf 1253401) (lf 15301640288) (lf 1253401) (lf 1253401)) (lf 14027399367) (lf 140204310388927) (lf 1026904284635758616)) (node (node (lf 125355399856260) (lf 139646433132620) (lf 125355399856260) (lf 125355399856260)) (lf 48933972254741) (lf 3375413) (lf 126450683035688)) (node (node (lf 16040452263) (lf 7969732107153134878732) (lf 16040452263) (lf 16040452263)) (lf 15772475619) (lf 3539301) (lf 1116992771199516724))) (node (node (node (lf 385035) (lf 1026920777310273590) (lf 385035) (lf 385035)) (node (lf 1597507) (lf 882809992917844030) (lf 1597507) (lf 1597507)) (lf 1007699) (lf 136348770959436)) (node (node (lf 1269901) (lf 9150485886046581620800) (lf 1269901) (lf 1269901)) (lf 128656485138570) (lf 3514795) (lf 1144008871808172072)) (node (node (lf 1333091880732508196) (lf 136347495645268) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 1777753) (lf 3522881) (lf 1053936877918650412)) (node (node (lf 12953460881) (lf 828753600833699860) (lf 12953460881) (lf 12953460881)) (lf 61029808365607) (lf 3506547) (lf 1026926274868150324))))) (node (node (node (node (node (lf 286727) (lf 1117002666804314164) (lf 286727) (lf 286727)) (node (lf 3691405347) (lf 891813891221798932) (lf 3691405347) (lf 3691405347)) (lf 15504007367) (lf 3449251)) (node (node (lf 1433745) (lf 8634103147273783115830) (lf 1433745) (lf 1433745)) (node (lf 5570617411) (lf 972885284000301124) (lf 5570617411) (lf 5570617411)) (lf 111830139851395718072385586) (lf 1117018061242564708)) (node (node (lf 2214846487) (lf 1035933474257207360) (lf 2214846487) (lf 2214846487)) (lf 59928551710789) (lf 3244301) (lf 6040223784)) (node (node (lf 25841543503907) (lf 1053967664244621396) (lf 25841543503907) (lf 25841543503907)) (lf 48933972287513) (lf 3162439) (lf 11543347244))) (node (node (node (lf 1597603) (lf 128649974726708) (lf 1597603) (lf 1597603)) (node (lf 11437512784544503480342) (lf 792726996127137814) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 1925227) (lf 3441023)) (node (node (lf 1187981) (lf 13422559304) (lf 1187981) (lf 1187981)) (node (lf 55531042086981) (lf 7969930296323065118788) (lf 55531042086981) (lf 55531042086981)) (lf 8523800631) (lf 819738701105381400)) (node (node (lf 87046201075363972919787536) (lf 1144019866924875840) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 14027448523) (lf 3277079) (lf 15301640232)) (node (node (lf 11068532859376786243596) (lf 9371981942711529554020) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 1826911) (lf 3260753) (lf 1026915279751970860))) (node (node (node (lf 188423) (lf 125356540198966) (lf 188423) (lf 188423)) (node (lf 136351858475160) (lf 828753601907441700) (lf 136351858475160) (lf 136351858475160)) (lf 1957999) (lf 94567328907308)) (node (node (lf 46732801122309) (lf 15301640276) (lf 46732801122309) (lf 46732801122309)) (lf 1035941177416278210) (lf 1040507) (lf 900803493995544600)) (node (node (lf 55528357437477) (lf 1144024264971386952) (lf 55528357437477) (lf 55528357437477)) (lf 12396644407632502259728) (lf 3309863) (lf 125351037075496)) (node (node (lf 4228243495) (lf 7305577262904345001996) (lf 4228243495) (lf 4228243495)) (lf 1585320401054597152) (lf 3342687) (lf 1116987273641721900))) (node (node (node (lf 1400971) (lf 1116992771199696950) (lf 1400971) (lf 1400971)) (node (lf 1144019871287591070) (lf 909828290939273254) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 9372022478413690945710) (lf 15436177510)) (node (node (lf 10330573015638421454868) (lf 126459138850916) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 14564270277) (lf 140203706269886) (lf 1053925882802733080)) (node (node (lf 56628540153895) (lf 139646433181772) (lf 56628540153895) (lf 56628540153895)) (lf 14967054547) (lf 3522869) (lf 139646433230888)) (node (node (lf 35737416605713) (lf 882806691430170636) (lf 35737416605713) (lf 35737416605713)) (lf 13134604257418382426180) (lf 3539303) (lf 737332)))) (node (node (node (node (lf 286739) (lf 6443073588) (lf 286739) (lf 286739)) (node (lf 100067571941522) (lf 7674728321559367811092) (lf 100067571941522) (lf 100067571941522)) (lf 16577781959) (lf 3187075)) (node (node (lf 1695883) (lf 109964048269376) (lf 1695883) (lf 1695883)) (node (lf 15235326147) (lf 972891881070067792) (lf 15235326147) (lf 15235326147)) (lf 1859795) (lf 864774695634141208)) (node (node (lf 4228112411) (lf 105559559405632) (lf 4228112411) (lf 4228112411)) (lf 12249124497688531386436) (lf 3211535) (lf 136347495333928)) (node (node (lf 129204227498147) (lf 139646433230938) (lf 129204227498147) (lf 129204227498147)) (lf 66526963769369) (lf 3293511) (lf 136350985551916))) (node (node (node (lf 4630618117) (lf 126450683084852) (lf 4630618117) (lf 4630618117)) (node (lf 855785096552530086) (lf 738675003700281370) (lf 855785096552530086) (lf 855785096552530086)) (lf 131407411765419) (lf 864774695634010119)) (node (node (lf 1712273) (lf 136352864600136) (lf 1712273) (lf 1712273)) (lf 1026930679425286276) (lf 16712130743) (lf 10201235480)) (node (node (lf 11476967587) (lf 109957605851208) (lf 11476967587) (lf 11476967587)) (lf 13893198023) (lf 3244315) (lf 105558217064488)) (node (node (lf 96768634470564) (lf 101166210834470) (lf 96768634470564) (lf 96768634470564)) (lf 12913153249393756454942) (lf 3391829) (lf 94564040474668))) (node (node (node (lf 13490135185) (lf 139650191573046) (lf 13490135185) (lf 13490135185)) (node (lf 69823350956087) (lf 7674638258362913259556) (lf 69823350956087) (lf 69823350956087)) (lf 69826438291503) (lf 126450682724359)) (node (node (lf 10268876947) (lf 17046683732) (lf 10268876947) (lf 10268876947)) (lf 48933703852103) (lf 208915397509228) (lf 83568521478168)) (node (node (lf 55528894275589) (lf 9150620998433449492552) (lf 55528894275589) (lf 55528894275589)) (lf 1728595) (lf 3522857) (lf 6040485928)) (node (node (lf 11879702695) (lf 8191020978444014092300) (lf 11879702695) (lf 11879702695)) (lf 6778806339) (lf 3490145) (lf 9150638997438796218412))) (node (node (node (lf 9887797105876965343236) (lf 1026920777310175286) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 175926223028272) (lf 1071957877524906022) (lf 175926223028272) (lf 175926223028272)) (lf 1712305) (lf 900825483422728199)) (node (node (lf 119309428007061) (lf 136354877866086) (lf 119309428007061) (lf 119309428007061)) (lf 1777865) (lf 3195139) (lf 11543085096)) (node (node (lf 88859811084653856798556166) (lf 1117018059967332428) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 16577716423) (lf 3473719) (lf 1144050653250650152)) (node (node (lf 11215908654132681310224) (lf 7969876222341210996748) (lf 11215908654132681310224) (lf 11215908654132681310224)) (lf 13134604257418382180388) (lf 3244399) (lf 16643981364)))) (node (node (node (node (lf 1204357) (lf 139646433067060) (lf 1204357) (lf 1204357)) (node (lf 11363716796102272647188) (lf 8781587009179482718228) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 1892581) (lf 3416479)) (node (node (lf 927837191354318986) (lf 12885688384) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 14161633475) (lf 7674728344649111994430) (lf 14161633475) (lf 14161633475)) (lf 991349) (lf 774702704831594520)) (node (node (lf 14966579355) (lf 1144019866924777536) (lf 14966579355) (lf 14966579355)) (lf 6376005711) (lf 3326223) (lf 100061598367784)) (node (node (lf 1053936882281627786) (lf 1144050653250650202) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 14564270233) (lf 3162443) (lf 8412580083304722071596))) (node (node (node (lf 1220741) (lf 1117018059967332404) (lf 1220741) (lf 1220741)) (node (lf 1107989974287311014) (lf 936838887815544864) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 130857655943338) (lf 125353654517800)) (node (node (lf 5570207763) (lf 786508) (lf 5570207763) (lf 5570207763)) (lf 1630279) (lf 2023607) (lf 126454038577176)) (node (node (lf 12013854883) (lf 1053952271081701448) (lf 12013854883) (lf 12013854883)) (lf 16040714439) (lf 3277089) (lf 1026926274868150312)) (node (node (lf 96768634421388) (lf 666609712812425228) (lf 96768634421388) (lf 96768634421388)) (lf 139652943691934) (lf 3539285) (lf 1116987273641623596))) (node (node (node (lf 13423018116) (lf 900819986669961270) (lf 13423018116) (lf 13423018116)) (node (lf 140200686117047) (lf 972878685588357156) (lf 140200686117047) (lf 140200686117047)) (lf 17114718443) (lf 622603)) (node (node (lf 10256524826167014998022) (lf 15704342618) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 13490512069) (lf 14093884496544902529086) (lf 1035911484024651800)) (node (node (lf 94569074278532) (lf 125351037141068) (lf 94569074278532) (lf 94569074278532)) (lf 1728707) (lf 3522861) (lf 136347495596072)) (node (node (lf 12819226795) (lf 792710503452557324) (lf 12819226795) (lf 12819226795)) (lf 15772459235) (lf 3424613) (lf 100060658843700))) (node (node (node (lf 11610988677) (lf 100062001315894) (lf 11610988677) (lf 11610988677)) (node (lf 12953567408) (lf 882806693846089776) (lf 12953567408) (lf 12953567408)) (lf 974931) (lf 6040420359)) (node (node (lf 1270031589404983306) (lf 900825484228100160) (lf 1270031589404983306) (lf 1270031589404983306)) (lf 129206509461699) (lf 3293443) (lf 94564040146984)) (node (node (lf 126456052375714) (lf 1144042956669141068) (lf 126456052375714) (lf 126456052375714)) (lf 135254427451590) (lf 3408193) (lf 94563637559340)) (node (node (lf 106114751766673) (lf 6493992585651732906004) (lf 106114751766673) (lf 106114751766673)) (lf 15369543845) (lf 3482023) (lf 105558753935412)))) (node (node (node (node (lf 1335435) (lf 136347495596084) (lf 1335435) (lf 1335435)) (node (lf 11437260579116744491030) (lf 891802890870751254) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 2040037) (lf 3539325)) (node (node (lf 5435957261) (lf 136352327729216) (lf 5435957261) (lf 5435957261)) (node (lf 46734412161093) (lf 7969930293024530235454) (lf 46734412161093) (lf 46734412161093)) (lf 8523817079) (lf 83569326587928)) (node (node (lf 53330676293649) (lf 1116998268757950528) (lf 53330676293649) (lf 53330676293649)) (lf 7449731147) (lf 3277077) (lf 622632)) (node (node (lf 26941055131661) (lf 1117019159478976608) (lf 26941055131661) (lf 26941055131661)) (lf 12765696389844703002698) (lf 3490125) (lf 9150485875051465343020))) (node (node (node (lf 13221601413) (lf 12214435894) (lf 13221601413) (lf 13221601413)) (node (lf 136901614297241) (lf 114361557975072) (lf 136901614297241) (lf 136901614297241)) (lf 7315742765) (lf 819749699509993516)) (node (node (lf 945853788618653843) (lf 16643981388) (lf 945853788618653843) (lf 945853788618653843)) (lf 98531217785703672605851654) (lf 1693419988264583256) (lf 864774697379168280)) (node (node (lf 1351717) (lf 1117002666804461640) (lf 1351717) (lf 1351717)) (lf 53331750395977) (lf 3162407) (lf 1026930672914726952)) (node (node (lf 4228259887) (lf 6493920523659648335884) (lf 4228259887) (lf 4228259887)) (lf 53332287299617) (lf 3440987) (lf 1053936877918961708))) (node (node (node (lf 352267) (lf 100062001201206) (lf 352267) (lf 352267)) (node (lf 140200551833759) (lf 828759099599880230) (lf 140200551833759) (lf 140200551833759)) (lf 17114718415) (lf 1138778)) (node (node (lf 18143619768341) (lf 15435874400) (lf 18143619768341) (lf 18143619768341)) (lf 14564270279) (lf 140203773386943) (lf 1053925882802634776)) (node (node (lf 125355869642884) (lf 125351037190220) (lf 125355869642884) (lf 125355869642884)) (lf 12544308436063486623812) (lf 3391797) (lf 136347495645224)) (node (node (lf 16040583343) (lf 828753600296828940) (lf 16040583343) (lf 16040583343)) (lf 15772442819) (lf 3359079) (lf 12885426228))) (node (node (node (lf 647199) (lf 1035927976699232310) (lf 647199) (lf 647199)) (node (lf 4765294659) (lf 972881985465417790) (lf 4765294659) (lf 4765294659)) (lf 1007667) (lf 126453166162004)) (node (node (lf 1220749) (lf 105558754033728) (lf 1220749) (lf 1220749)) (lf 1053955576127045770) (lf 3547567) (lf 426024)) (node (node (lf 162730472685604) (lf 128649974775892) (lf 162730472685604) (lf 162730472685604)) (lf 53332287332425) (lf 3547567) (lf 1116987273641361452)) (node (node (lf 864788446912544912) (lf 7674593213570546450452) (lf 864788446912544912) (lf 864788446912544912)) (lf 61029808136231) (lf 3252619) (lf 1035933474257109044))))))
set_option maxRecDepth 524288 in
private def p18157 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x131c26c45ff862e2c122fbc1bf162917d62638b2884cb131c13245f3898e2bf22f8c4c715d910b6264842c8857132421543a589960e921cfc4cb073d0fae24c83ea87db12641f640f780ba03da0b6c04902d901c602d80708317017c0c542bf80960afa036c05b00d90bd603082f4857b012c15e42c380960b0a160c04b058105c6024817082df01240b740db808e036a06cc04701b101be02d806e80e7016c0394217893a085a10ac49d0429086624e821886cb126c1b2436389360d8a1b0c49b06c1084e24e8212897b125c25e44d5898e13521d1c4cb07450e8626583a08983125c260435f89360d7a26bc4c709ad0fbe24c83ee87cf12641f343e989320fa22f1c6070bc5164e30385928adb181c2b6454d8c0e15322ebc6070bad174630b86148b37185c2cd44f18bfe13c229ec5ff0a7914762ff851c8b2f183c5a844eb8c1e13aa2bfc60f0b2d15f62bf857c8acf15fc2b345578afe155a2a7c57f0a9d173e2e885ce8b8317442e045b58ba216d22cfc5d10b3d16562e885948bdb17dc2f645e58bee17922cec5f70b3917662fb85d889ef188c27b45df8c46177a2b9c5730be9171e2b985c68b5715cc2d545858ae616122e2c5c50be514de2f88536899f187c26746198c3a133a30ac615099d17f630d84ce8bf3186426744878bfa121a27bc5f9090d004e27b801289eb13d400944f189e2004a275c4eb002504160828ad6960f029c5834add80ce2b7217cc06905f101e6031807885fb01a417e419980ce06620c8c0670321064e0338192832b019c0ca419780ce065a561c03915852c8e0578b2295af01745b2410f81422d4a06ac10f0092087406a454780722b5a286c013167a151a276c0a100c22cac1df84ed0a192dbe0a48ab096db10340ba4b6b80360b1a55cc03b15712da60ec846696cf00e402a4513865611c2040c51301012cae1898b2a96cb02d407b4b6385c20152162c2c500a92d86195809696bf2c9c038451f8be2147a5a9c26d024118460408b530a191666308859896bb019c0e6809685f701a417d4b5b83f6025a17fc06905fd2d6622488ba96af073c04b4b5580ea06da5a9c60f0b420d0a28bc51701012d261de8b4896a31434040415f82be05ba2fdc6170bf6121a58ac26d03dd2c161de8346824f0204582812689df004c0408b1509dd2c5e0338b168b0317fc2c04b4f82b205745a6c12f036516462b98590964f2c9c0404b4b825e055a287c50f01012afe0408abf06812d260408347157f2afc2864b4783f206ca06ac0b901a9062602f81889667125c5994b4583ca09ca5a1c4c304952d062d585730a152cfe3028578967b171427b4b3b897a2ce626786030c2e185227ec4fd0b692cde0568058966b0e5402c4b33893e12f22dec6170b792cc61d383748c0b181c30245158a2a02022d7c6170b5d2bd608a82688c43188c3108af4965f08fc13145518c1e154256ac03915a92cb605782ed00b12be601a8af88a8717fc2a140d7808e035a279c04709e52cae052808095e7024c1344ab3893a084c57984bc8a0b184428245598ab207b2280c487099e2acc2fc44d98a021362594c4970a022bd2584c4871612174a2a9c6110aa52c9e286860f0a05144628880808b1717fc2c54b258a8e17142c74b2380722b1a590c03700a12c7e0348327012d2c7658e808096372c6c04045258bfe149258ec5250bfe144258dc513081e0352279c0810a2213cc29280da8a43183c2904b0f808e2c3a58cc0dd00a114b6308852c962f04bc0cc45878c1e161a58ac6110a1d13b62768b138a62048a582cb050a612c4604281fe961f02e4586c0810a2213cc29280d68a4f149c2f88544961714cc28dc6110a352c2631185f8959b01a456644f989f2151a583c03500a117a630b85e882bf151c04084f90a2905660ac801902bd07ae0f5855981021564582c60f0a192c0e042808704d104b60968174960302b457fc03b00a92bf624f8af109ad2bee00d802702ad2af601d8abc95f3029c02a4af7894a135c280c6210a02184e30984ce81f3019407c4aaf856e0dda132c49f155d098e132809104c515c622e84e289ff13fc2b84139826e04e424a44fd89fa182a578c6210a022bc257ac49f0ac12bce301855f8c2e157a578c60109752bbe19d84708af7173c27e857b04e12bb625384d895d7047413845758aea15a6311856895d30f042d786170b95158626384d889f7158413884fb0af12b9e31086230ab92b961018167044116c630385b095c712ac2714ae1817612522ddc6230b752b7e303856083eb07f40fa809695bb075c0c845cd8782181430385cc95b7129c127822095b3005c01282ac95af02b40284ad585de015a1bcc29106f114fe0f6853f0c1e1562569c58d081f17c42934407858e101c207849495a3023c0144acf89320fbc099c4cf0bae181c30c4131826204cc24a4acd86620bfa565c339012d2b26244848f06e9170e30785c2958f0bb402a4ac589561312561c0ad00a92b061748054957f183c2d0437980d20cbc17c437386f2122c1b94ab780d20a2c55b4abd815e0b8c02a4abb86520b741634ab9815e0b8c0294ab7864e0be255ac4cf04de185430b85769567188c3094ab1892e12f41f485d58c06155630b85d4834b069426785550bee186a557c4bd09ae2ab63008aab8c46188225fc497094612fa25dc4970975) (ReplayFast.packedGroup 6 0x32961b084850429328e263849f17692ce659c84c0985f0dfc1c088068ca70a8432941ef814a07ba565c063159501c6016807096f710ec61745ff813e2dea2fbc0a30bfd099605085f68453125c1324137826e08a2646c1171919322e12785f096c702b45b140bd822e02f2204c409191532861208c02993f0ce40ec8096993b095c61d4c9b872e0dca64cc14708862f7a64bc1cf02f13256011801702b908a611481769927124c11a4c918672046426f83b68e730a9c15187389597029c565416d8252071c0b64af1893e2bc2647c40b187d02f605e80f8973f099c5cf8260991b0cc41db4c8b8912123c09c81cf02e932260568c48990f11041f34c8589420f2c61b84bc8a03080c2804c8388822ac2621c3ff188532061a8835e98ff180c63bc35118ed2bc657884d482bf04a40af4c7d89f205ba63ac10718e931ee0ab83f898f32b4c16149e180b601844f04c778b5e0d7a63ac0a1161931ce0838c718166035a637c02b013601ba5bec02b01362df2038c1a300e131b628b85ab068913f627e84c098d7159c10c4c69984a0fba310c6211665319e0d1855882bf05ec0af4c65897613dc3004c638b1a162c20785110012035a630c3cd08760fa262fc48f09120dda62ec3cb07cd316e2af821898b3041c4d94c57893e1352587c21d038e2c72086c10d161d31563018c538abe084a5bec06f16fa032a323c4430c8d3146062836496eb080c5ba4be1984a084a30ac61502e117265f085c8989f093c2f88c4d84de312e2be862c98930bbc02c415f837a057a623c27f059a0af2622c129188707240b74c41806a029c0294b7980762de2568cad1058d30fe19b82c6987b0a2c17c4c3b896a138a61cc0470226145261bc6030aaa0f9a61ac45d186712c42704c1f8882307a618c03700ad30be1518c2d879a0f9a60cc47708f23062615c4b504ae139260fc2a107cd198e240835b07d9194e1e5844107ce0c3c2cfc59f0bb519361d4839e8c87093c138464194ba299c2148a6e8c6f2d1c00e415b8bf22b7c109401d803a19b424b86530c8218dc3268c1f0c0500763208653003a005400f86430836199c20f866302b618cc0a38167148d15c6258857093c7068c4f14c21860a2a12323c14707dd191614284ee8c87023400f8172890f121c31fc5b506bd007600e866d18422d1c31f84a30c8e190c1c084bb0c0616bc03180650202030460d86449853018c00a8067003e05740da4c2787d230962ec85629847080c10a4c21803a19b4329864d0c0618dc24b8c1f8ba2197e265865e8c9b128c25e463780d2019c21f84430cd22dfc33146318c6205140a686368c6318c40a3864c983b0f341f4401d8482007260dc35106c130661b08c17842a034e2b385b6803b018c00e801500ca034c0804c1580c6019c0da4c138bfa17641f34c11802a007c0ae4b4780c6019c5a34c0f80d2019c5c94c018ace3002606c3a90741302e25684c4981307e413d4c0797aa0d7a602c45708e1300e25683990989300630684bc8ea3075409a81748e771d443a182a10e752bde263843f08922bda5ffc13b027a1252275c049025213aa5ccc28917312ff618f828507fe0b0a0d5c0a9035601e25fdc4a509ad2fe60e681a917ef04bc0c84bf58072014a310c6210c012fce182830113892a8e15082f315452fc612184c4844f0cdc270421f843e11e41134bef8082034a07bc10d01ed2cf60198b3c97db019c0eb809697d7147406540b9816602e44da40bb817603e2586c04716192fa60dd812b033a062a2f5c095011205d400c8054865f0cbc2f54b1d820e2c7406c4be7822a2f960eb826097c72b7c2bc4be1955613525efc3cb07d12f762ef85d28c57173c31545eb85220b1a15ac5d70bd50aae155801b05692f6e01f8bd985160ab25ebc2030ace084a5eac5b50c312f4e1d483c297a316bc2aa83e709020d7a5e7c4b706f52f361d384d49797080c1278222979316fc30284bc978f0f5c2194bc58b960f025e1c5b50c1612ea5e0c49f09752efe0eb8266977b180c25d4b5b83e62d6a5ddc461012d2cfe59f8270977312cc2724bb788ae138a0c9c12f03252ed659c84ba97670d441d14af583ae2bd2274c4b309d12ec6030831f0b2d2ebe00b8156975b01040ae4bab8a42140a5d4c3dd08652e9e25984e2974b02b4560c03b15812e8e175805897432c1c0804b9f896a1382149c29505261252147c28f05592e7622f84e097370d441cf4b9985ae0b1a5cbc3170b2d2e5623184e09727115c21b4b9183a607fa5c7c09506992e3608c8260971704645654b89877e0d025c3c27f05792e1622c809697070fec1634b81851e0ac2565c1df15952dfe1eb843896fb147428340f7817203da5bdc30d00dd2de61738056958f02bc5634b77804e05725bac2130abe15dc1374b73877e048a5b8c0d716cb103c27a4b5f86520d325a9c2890559000e00182bc96a300d40538ac69657028c5954b3d86ba032a595c3bf1627165c5894b15962a0982594c4d104c52c9601c8050962b077c2704b0584fe0afa57ec4b309c12bb608680b901ad01b6015806c95af103c06b462382660fb22ddc5bb073d187e267857d04e10a3e147828d092918762b4855c8c3718642e783c08c2f0d4414f835e8c2b151420780da846f12dc11c422f845e123411b460f964a0afa303c05b16bd057e024815e89b3)) (q (ReplayFast.packedGroup 6 0x23cc14d8479119d0a6e260882b18fe354a067c3b706d20d9c08b829b0202033c014411b86fa116422a8d5d031a019c22383d700ea01dc0d680fd07f2329414e8b99051a025c08d83a71ae6245208dc11b179e098a48ac9150982254c4cb898d12f216fc4d149158c06182c2d785cf122a320449d895d1a3a260a48ac98f12ce25041e048fd9ab629fa43ac99310e923ee114824f0dc20e0442046e98dd223f448a837f12491ba63748385070223ea4a3c94712a626341bf89a2928f233c1c28381128d356e6ad8d690c4a23342d78d669ad333244264d5b9ad22f0248fc91f1ab529fe6b6891f11262f0430185af19022252520ca7f14f209b45204d73874e32cc6b8c8cd11b222fc47185bf115d247e48f83a9124935be43d886710ea216c2df88829adb32cc6ad89249ad715b43134d699aa2180c2d788411902210a6b3cc8111b1351617a8d4500e5359607c81009ac7080c4224d61916223046aa88ce95cf2b9c6644d5f82ce2b6a6aec42108d62be40d94d5b9216247c48a85bf11f935662618a849aab0cfc6aa47fb8ff61fcc3fc87f50fee0ea42df499f8eca059c4cf4d57897a180c2af8ce1108a210c427864d1081355614f837f154d32ce6598c569aa73154410482b98aa20aa6a8c24f0be51b2e03a81f703650e461c8838507121b2a1c8c93707221b7a108c21106c5353e1e68c1e88570f342154d4d883a20426a5c24f04dd155e5a08344834f155c0d346478546191a6a4c1f504f534ae69583e89a5f127c221814d1a5d351e05283429a8b15fc2814d43814a07042ac4c65894631922ddc5bb0ba5332e1018cca9a37052468d4941867e2502635c0c518d517262e483c29a83322c573cae719c110b61e6842c9a13132468445578aae1772345c1470d1530760a68be197c230722d8c16708050e862d883a08f53309c10947a78f4e1ea266cc49919b134fe1538c81198e0fba69ec0c5182d24e61c689389a77024c1a64d39888e0e9c6754d3783b22e9a677c11d0d2d33561ab8cd4996b125c6514c77823a33bc26742fb86620bea574c357092916761bf859c8b7f0a7c19f837f15d232022d8c5bf0b62320260cc29f180d079e0f381e3010130363d18ca297af0e2460c47c58b7a1f125e2c3a709c92f0e3d28cac8b3b0d4414f833f0b3a320417985af104e2f124cac35105e60dfc2cec29f067e0d7c187859d0b65204e2518bc3190117362e684ba8f6b204c222843d0f69204e4ac843f0f411df65eb88130ef90e861a883a09203006401382ac91f323e414f890092d331dc3d147bf899226523d1c7bf087a10fc3d147c586a230323d2c7c5087a10fc3d247c592d211143e24c2f985e1b3223cc48508f232d2617c383070e25124c9c88306fe216a4bbc20309460882374c6e9121d20ce0f2826e900b2014403883306fe207a402c805185e0e2c4014805900a0e1440d46e9871623da370c86d070a2162366c6e90d9a0dfc370483b893e128c250888a904f20ec1d48826902711144094975899613244c9496381962c2c09147d18fa210f421f87ac8fa31f4422289768f9f1f3c21e843f0f551f3e3e7844512e91efe3df844512c534d610082129a6705141094c4d9992093c62641318262055a4cac4c709962652698c4a319b534062658d009a5f2ccc696cab10c06120c6294d2b88f22f82694c4410c31349e263849f08822cea5e4cbc9098134966128bde8df305340a486f89a4721ec48f824f132d34860a681490df5347e24b8b389a3b0cfc1e04d1b829a1bda68cc497176917562ea84ba8ec305143b04cf9887633e268bc0a102bd345612786208f9312743e44d13849e2ad2688c1e515690bf617d82fd064e0ccc65782989a1f12742e84d0d8b9a2f025bac24f16e9342e22185d08c7f18fc2ed46f1829a05243784d09826630b21b0c0c506c133f62b38cfc9a0f0dfc151835e9a0b175c2bc4d038892129426a4d0186a2301a632c20318c933fe1538bd099fb11e41094c19818a306267dc38110f933e621f879699ef2f845ef415b893a056a60bcc1706c933d61e584a1156113de10184a909ed33ce25087da905f0e044174cf1898e127c66d4cef8afa2d12603c49b180d33b625b837499d712ac2704ce9894212f2673c33b088e11c259dc4971675339605681fe99c70534670c203042531ae63584ce8f4f10ec3d34299804e006c14c4bd7887e10f43ba496d8bf2175c64347c997ae133a3d4c7c9088611043d447c98f9211144b647a7887e10f43d34c7b8182306214cc299051631ea652c3f908420ab260ccc191949337e193833308e1194e19f865299bb11046424cdb893a2ed25eacbd506c9336626483cd0876335e09983e8998b021c0448cc499ab12cc24a4cd3892e126441b4cd1849e2cfa667c1d7199b045413342178406085a665c0c504293326253824f09ad331e2da85da998b066401382fe996732cc313494387020e144a14ca58976180c2af85af1949330e14e83f898ab31542604cad898e32b2660c6030981316e2ae82129793316c301464d86a2193424f8bc8997f12ac5ce4cbd86fa0dca65dcbd10c0532e600d815c996f07dc0db4cb597860d7a59fcb3f097d32ce3028b329963125c24d881e995f07e42384cad8ba2180c5994b1d808e2c724a8c37f07022542655c36501a60862654c4ab09c9329e46f844911c9) (ReplayFast.packedGroup 6 0x105c07a81cd15f208e43e3824d03c208d40e78087010a1fec117840914ee05d20e7c1ff039e08ba11cc0f515f2105c0e681e1046a092c42d8083010a022413387fb051a32941068489081208e23a5c39b13261b343a5485b81ea07fc04a809103c2105c0e68af9046a092c3fd885b051b0edc1ec83f917320a345e7485b882e3294247848910b51fee00b80d11ac91f164928b90846b1f1c4c9811b0ff6223c2698234839b0f5c1fc846b178e10d414581cd05f21e7e04481fe8bff00bc2ff459d8b3a2f0a22cc89d12d60bf622c8cdf178d03d617e8af901ea055402b81f9036609dc604823b15ea03ac08040f581ea1b3407a894705fa2be401189ed158609dc1268741020203445a58981082e1f123b6c34d08e11d0608a80f881eb0bf457c89ed0046247c5f780d11696260420b80f504ea09343b640f593da08ec07a879f0e8103d64f680f4923f0bf40118af9020203e40428b668047008c5d74857851600a2414c28b0f47337c17c459d95e20ea43d18cac85fb2be44a984170b3a09d412682fd100e1f1e4f68829128e1f1642b87c50f8e27bc4a7897c905327b43b6c76d104f27b453a89ed151a26a2403c967178d167657c8953082e0bf42ce8947100e259c235827708ce324419b8cbc900f254c17e89ed178e1f4642b89ed13521f161c087b51959167657c895305fa27b42ce87c512ce1db23e2c95305fa27b45e3876d8f7e1f4459c8741931a247c4d1459d95f2254c17e84170f8a08ec1cd859d12ce11ac13b882708cd16763e28af912a60bf420b8bc70b3a238c3d289ed1945167611d839b13da2a4c3e7876d0e8216740a283a114b5167640f8815105216744034a9384762a341268a9184ee07f402c4a8d8c420ea460647c595f2254c17e84170f8a259c235827708ce077c579496787ae259c53fc01914ef009c65247c595f2254c17e89ed178e03d653a89a913da1f1465180f50f6a1df463d810094eb29d447147c593da26a45998ca30c061ed43e287a2935327bc46c42fd85fa0a641eb8981194a0be400c80950321265e06b80090b2d26061eb8435087211644b5c29905f1254e0fc81b6928b0e043574941928225e249cc98112d60a7c4a2491f9352254c4bc8359132d1f060fc81af04ee1ede0eb81988f3f1f443df89388edb1eac3e087b7123e1e7a3a0c7570e821db253ac7a5194527be1d48d7090af1e9465688e2831710a40c546178b5e233c46d88b10c2e2302418c29705f1209e19c833706e5203e24b8859104e20c4407843d19451b86370838b10ad046e08d8d23049e220c1d48d6e8f3f16fc3cf44fb89f6084a4f6c49d1961119e0ef846693d70cd416346cd84621b324cac4a71795264e4a38992817f124424780bf0051264e3df87d11a3e23ca44ec3d7178e10e40978966846b127c5998aad0469216e0488095076e0b1c1bd474b9522134c549461d99c218745e547418ebe1d041ac874a904f209c1d484491049216642c885a911f224c4478897112a22741ac889090b731543f4485995e231541d487e690af215c42c838110b5254641e8cab131923ee47d871282fb05140be494f86fe254457b894e846308c4462838b114523464628c8111a1263e08c837284cf021c0428266930729e452b819d14e9259e21c845b032124e641d8bb4841b082c10647c78f3e1f1c1bf87b6924b021c0448466923f1f1c1d487c0922b357421a420d841a00a247ec32b069923ee127871a91f307740ba482b823a0cfc1e34809896e0dda366cc2f0d9a24e44c0439199660e446568449087a22ea3fdc7fb0dd220ac08d47fb9012313c6b7447996662bc430585cf0ff611e41e0482b95e22274224889a90132ccc3108601049e2aac4258d0310911fee65388e088f3131c24f8d1908f20cfc21e88ac88f32d6445e43a191e211244774359887a265216ac33f05a9033e21080ce853712dc1ac820d0929033e20f80ce846b23f426a4231870a0e04453411b923e2492067c45908aa3574217818f031a111c213819b08d211ac0ba80cf15f206dc09f83f7023608d43748947100a0a6c47d84b704522ccc12686030462157c69a429b92ba11e445f42358236111c11a83a112ba2bc44f68a79151a0274184831d0502351208dc447048a046c14d83a7196622fc47188cd1aaa22ba11ac9ef154e29ec552809d060a0c4c6a2827d050a30fc550411b846a251c08d88c11012250211ac201046a0a6a1d0cd6111c90a6e676837306ae0b1a11acc91046d046e4f78aa7154a0c1446040cf9aba06340c7845502ea11ac2348459085e019c22383d7084e066c1be839b023606dc09f815507ee033c14d882b046a25741cd837d15e22f042f98601049a2aac117891501ea0e8447e87fb112623e41d48d6291fb332442283a9108508d60ba88fd096e08d4106802904fa279c5418a77151211e404e831d1a8920ae1cd837d01de091408084b701ea333411c820107430e84415895d919a22fc14f88ae905731541d1c7e50fc60a7c3f043a18746233447188d907520e821d1cbc10c0616bc62a87e519021f9a14dc39b053620ac46083a31283254c14f898c87470df426086030b7a2304404848511b6245407a83a306120c044f5491581da0402415c39b06fa03bc1228101096e23cc6668239040220264608c551aa60a7c404447993ce3084541429b86fa))) (q (q (ReplayFast.packedGroup 6 0x4d40458c590a210a1662c8ba5138a028c142831308960afc2c585a51211112e5d28bf3089627341778a891381112e051828500960c4c03089430b4616842cc859705ea112c23589d096b32c6c56a4135837206ec0de81c1137a26ec09a89d096970b2c4e2803b059e27341648b1b00ad2d06052834685830c8c1604b0d82f626e457b8b2313952bde1ff8323014a270457b89cd136e2b441678b0d0b492ce64e68b1b81e22702588c451084e0bfa587c5c50b512c362c582c09613006c563418987fe09fc19182c2825704ac0ce818895ef03c456a42d785ae323a578c83317c634ca289c09706ae144c5ce4ae989922ba250ec3bf077228ea3d6c44308821eb2423c899049e211a4ebc3cb0809274e4e981a1033a275a4e9c9d3033e2872574c4cb11ad2b765f98a0e94272b74509830913952b76186830113912b4618a83bf059e0d1a565c10701b10d0e565834288530c0448484291597168c2cc82f492130c044844ac396820d0a556cb0d096e004415e4aa5815623f2549c24f10892a36078895c95171c043788736951302b4540c0f100b129fe00c8027056129f60ae8c148c87190c64549f78342067c4fb464586361912046cbad0201022e2c58194803b0234045801d04c129de2c582be94eb009c012820e94e7019c0348b7e94e30a9c3af4a5b903e0a9c40a49ef8aaa247e629848307d520b6220891e8f87128c6008ce08ec31c2441681470ef501160228b7705611be620289ef043d167e37c87610f850c4622083110b3e0fba525c483042527be27f85e68b73161c2dc4985888626124f1c2b706e126a658483e6934b06f40b749a38a0a31ba4ccc3cb1825264e21d8d0893230ecc5ce48278066209a2d8c4a90b6126360a38c60852f0a5c17f4985829a247a20acd59154d08b65e88bbc8273125420a813903b608b40b949818292247a4bec4b3076a1392092c3bd0249258e1d48c56902702cc083896280f300d403c45bb8702204a1e6c351079a0a9c64382f30b7517565bd83850ba914fe0d1809d0a7d07b62ad81ec906f11545d446fb83b20662321cc4b0c851a1e3b5870f029a1bea328c145028e20da098c039026119263438649029a19424b5c331187904d609a8b6c92d32ffc56e496781be27020f5c05f037606740f545858b0a142a4aec0af174525460518b7283ab04d40ea8172929f26644c283811349250e1678b8892830c9418c83c0844b011c0248224911f0894447804716c924e60ee8178923f247c23a8d2a923f34b425e4915893a3192484c3130685223e11082250222035a2f6c33105f106161e685d90bda06141f4487b83f209da30ec4a70c3921d60898c7090b70c846234859862a311a42bc0af02322d82414c06703aa025a0cac31b050a0af209ec195032204f421940db8226036a413c27f059a0d74154480f87ae10d2403c45708691fee12b82468fa309345e24273814a09ca3dac32302520fca3d1c42f05fd17a66648d6b15b510b621d85550bd22f7c0c2c42d027e06140d7479f88ae2f1a209c41311f11436094850d02d907be0e081ee8edb037c639442b887610aa216c43b08591d7e21d8c2c8e9704645654071813a01c2036c09b00d91b8624e8cd28a031274280461780922c3a307c047163512de0238c6287e70ffc3078c42821b017408643a38932342a0fbc49b17a907c60fb81f1012d0e4625584e103be32a21bdc03700a50d5e22f8bba85fb096c12c8096846b250c49b838b12fd07361d485f082ab01d465b411b8076015a021c03f0086040203cc0a700f103d630189690f69033e37088748053105c0e68af90052033c077c1b703f60162067c15500ad00a657c81cd06ae06dc09f81b3025e1d4401480f501de0f5c3d1879f05fa033c0128297065e20a42388239177e03e41db8101018208d45e78245023508d64a3894112a1046e08d8391046a2a041d4893886af2b0c1bd4029805203d40e68af906f6054c1ab879f07450d5e1f981cd02a62be4197835707472b0c077435785e2127c07a813f039a0f5c48a80cf0f462fe4238828b06ae0bdc11c83b7177e2f3c1c88d5707450dee0e680f515f20dec3cf87c508f30f6c53f437b839a2be40da828b05f21d2c1564029846203d457c81cd0ebe06d41f98029048a0f6409f84b706ae1f1c100885918aa111c1bd880f08f10dee48a879f17f20cbc66f847106f608e41db43f3928e185a077c1b30332021c04a81d90ed900a607a8af9039a1d7c0da824507e608c40da815302aa1e8c23c83a705362b441b980ef0202019401447a3922a1e7c5fc87a2836b06d40db83f903e60f6c1eb81988f8f12dc57446178c2e33023afc0f5039a2be43af802705161e7c1fb87c48ebf03d40e68af90ebd1f160da81b703e606623cfc0cf178d1d7e156801902aa06d40db81f30332033c5e382f90e97024c3fd459d8996236a269c445087e22f222cc445087e2422204ca7313c6292a1c8ca7d1512134c545428d80d2215a0ffc083011a07fa125c0950f3d08e60428d3a839b07344f6823908b2105c125423993da073420b82390497264c3e889ed104e092c23c84d30b39092e3e788cd12ba340446c423985fa25ac4034235927e26443af897d12ca21ec14f816714e1073e0488b10839b2b0c4f680f5082e07343e2899304721f1c0e7874b074e35c41c88478839f) (ReplayFast.packedGroup 6 0x2407186171386062c4df80ad07e5062e0718049021606f427640918a8201244db82ef16f2271404882cb139e18d41b7410d937604a44e38c430a92150c27c8591064607241ff80dd009226dc0c482c3138a003401d810d139e02ec4e5854118b21452086c9b70216144404c805481b707140c54091936e022c4e4833100d2002404889bf015a2d5c23589bb07fe2742048c3fb01222d644dc817b138226ec078805900ae021c2184091936e3164048813507f626dc04589c9062a1504025810d01b626f40ec89d107fe1d444dd41d9810e0cc42178925052e136c30a410d866201a418a85410096002404b810d13760ffc4e88b8b03b2270c4de826d03d50436004882903ba26f44e8805f033a350a05dc0bb1519036e02f819d0ab102ee057832b00ca271c4db8009164626e405d89bf174a24244e2809716ae09fc16681d3137627445b987b481772af459180af065601944e38009138a09fc16680db139201a404b8135136e02840f089b91366041c081832313a207740ec89bb137a06c40bd80ba820712dc15e40db80ca271c4e282cd026a26dc0508061063626cc0838aac81770674379406580ca006c56380b980362d8c4df8135136e028414889c900c20a244e289cb14260c4c1b489cd077e0b441a086710b4231642cb409196b226e2032c9eb00ca10444dd407d801206e40e0809080cb0cd44d9836d13d6002403e89cb00ca1504205840713a2072408680bb136902462cc89be80cb01f44e5831900c901f60288065991e2742028c9b71366041c5bb80648013040c02889bb0012272c06d89c70a82149c164807d139e046408b89b3138626d405c81c7043a0174048860f06320c4c4e889c905220cbc22a8acc812301f44e789b3136e036c4e380e3065101f629382c90012272c2a080db138e01444dd81030126021418b852901ba2fd402989b9003600ec16389c507f60b4403e815f012114a64d9800913960c5c4db85270592150406d89c700a226ec29481151386071c10e858d07f60cbc4e48061163914a629382c90012272c02889bb010a14a40de89bf13822a244e68aff05a22712294c9b50012272c18b85410219149e00489cb0a4e036c4e3831316c1149e00489cb0a82040c29389b710b2270c08a8119136602e44e7892d01ae14a42d585f6925b01f400489cb0a82036c4e380511376040c04280dd01c6259c4e682df17ea2a244dc815f137d216600489cb0a82149c4d9858d80a226ec00489cb0a82071c0b8407d8012272c2a080511376017403e89b5022a26cc0b889c28a83028c4db452787f6036c4e382e1136e036c4e38009139601444dd8093010a0b1c197801b05122724029806117e603744d986171386045408c89b5139e0e7449640db81b626ca0b6c2cb170d036e06d89cd010a0bbc54089c081b726dc00489cb01461504071805113762b2c06d858c801326dc02889bb08de26fc0de80a105da021400480d581ba0162004c2ed00a226ec06a89cf10b22b5c02e8009136a04544d989c3157608740b640d59366045c4da8119138601444dd821d01aa05b6293816c90b30c8442c89c682db270c02889bb164626e45b6816c95af01444dd80490206020420789b3136e01444dd8abb0172045430b89c29577040c06b4a8d93822a344e64859864a0c744e889c90522323a30acbff0331163610e89c283ab02844db40db820604544d980b901ad036608b810080a301444d94091939a32244df405180a20214048817300322c640488179082202440bc840d138e02440b98019010a01540ea89bd00be040c4e88323038a0b2455d89b680a301441fd89b7010a103420889d1138e036406e80e300b20bbc4e640d98646021456089c5043626dc06d89cb05da03644e1861501422d9206dc32304fe028c1658615057e270c2c681150232103c05c80db139d0146042809102ea05e400c80270436014402a80dd136e0bbc5608b4b05da27344e289c713962b2c569885895772ab405182ed1395185608181cb0646151625b8b1d00be00344de82c307f61d422a0cad10b5614a217ac31305020bd2279c3150b4a162c6234431803205d206cc1db015e26dc0838abd00aa271400c827f02ea0fec63c80d887e7077c64783370042025a0b8c111008e0874005851109e6150c007817080170024005861486df0c5c5a4416f82320cd45f6816f015a26fa0b7c0bd066a04645f6816f139233141b780f908622b820b7c16f06530da44e6416f808e038c2764065839202bc1f9816f138e0ca40328ad707f604ae5848aba80cb15042a28553081e036406b821d0172270c0328b67022a2fb44dc8097137a074409589be95af31145b389b882df0fcc05781c907fe05bc5fe89c9064e0d320b7c58d0b1e103c27c80d7001e05ba1f9c2c905ba0b8c4e389c504fe0c8c0c483f30b1a003c56b4b7785da2dce0578b6713722db60bd8b6588de26fa55fc039137205ec4df80ad136e2afc23789ca957f2afc5b0c3791391265e2d285a10a4a265a55fc31300c2028c1708ac116ce01544e28bf31372006c64789d1169626ec02481c902f627044df8a89139a26cc1df82d1020e2afa5a5c2e1082217ac1634909802a01a404189c900aa0bb44e582e10116271a2ccc0ad012d112e08481bf0b2d0a1602f81c30a21022e5a580a300960c4c0308285137e)) (q (ReplayFast.packedGroup 6 0x29342618a508ea3097c4be427f84fe0bf45d3442b8ebe0ad615a842a8b3f167c3b0431f86320c9418f8aa8833b06744ec410389c209a2006caad001a040a3a3c3311061114e39f8b0f06320704229473f86320d1a208c4c711e50cce1f0818f08690b8619987a280170b845a58411004e002c043817480cf019c64f45eb8bd62b2202fc05f00a91cf6328872a8e77051c0a487808e7327dc00446f38e82040209bc44303ca051c09b46d98db225bc22287ca8db3110c22087aa8da712941d4856086df0dbc13840d381a6306a322c4cb0fcd18d624c89928c330bc441b422789660a2411382c6873f11041cf43c98792330a30bc5cb0aee047430b8aea89fb13f468346178fa20f0a30ac33305f117d622082ee8bd727ac62f45c98b9214d22ebc37910620dda2e4c52515d916e612787d28a8305242a045b191660e0445b41c7838e24bc1c186c4838f0dfc1c386d28387071c0e18a5c8b23211c476458f891a124c30a42278766089a2c6c44119fd16160518ad08aeb0c646a342f586020bd20b6c31502d9156e0fc81ae8a93038443a4545896626422a1c4c70f91121e24d84868a8310ec5f0453f887e3072294c4411a7d149e12c8d36813b027463345158916324a27cc1db02f108b615383810459075624b838103a90e7e24b85f91a32175c23a8c1e83ab0d4430c8d010b8207541cf44ed99761302272c56d044112de22e8c9c88b707e45a7895288ab346425d847b186d10c664c8d051689104e24b8cac881b0f2c2d8413389320f2c2208133183d0fce1e58c1e87d305ec29f43b18876110c3cc4393954a06da14ac499093624d211ec421005108ce14a89d313a908be53a8292841712bc11e8c9d04ae106c119822f041623e2078c3cb01e10dbe2ba8220867b128c59d43298a9605fa177c14905dd08462d7849d042217ea191c49d098e17442fa8cf10aee0eec1384321805e0aa42c2806e85df12742fe84cf0bb2159c1774307888605342aa855f05df292c1f442db893a31aa162c23f18050b0e0fa8276857f041c09140e581ca2cf214bc38b067a0eac686427f85fa25f41ab426584ca09fc3a3429580d6274c50d81a3144d067e035819f081109fe39d8265053e1cfa132c7390e7508ae11d8274843b115c64e41ef86420eec15e85b9072507ae58a84e483bb0c9c17c41d985b62d7a0eac301060e186a0e9c0e512a22c2c59e41c580c219120d3c5f908f60f9a0c5c457174d06261d485c882e710e41998c3c82e3052405d821882df00e402b4137834e0fa209ac1190ae1045641187070ef23264412410d88b62e12078c2a7190d035623d8ab0817730941f540b98d9e1b4c1c086d8812302842ac408b849e20ca03ec115020101960518b9680bf021c0b94051877a0ec2005c0550bd62daa004c051139626cc00589d10012271c170840b191e0cbc013801b017227242098057139e26ec0e28b388013002c4e88009137e04d402889cb0a8226dc4d98107008e0c5403289cd05de01f406e811b15aa27144dc82cb00be14442c58265045626ec0bd809080bf017c31a89bd02f6087203ec9b7136601444e58541001226fc09a8065139a0bbc18a8107011601f4556408b801226fc09a89b300a2272c18a89b7020e150403289cd05de0034081807d8596271458d811a80cb0c5408380e3059e01940068aac801700244df813500a2272c2a089b71366041c02383190016271c03e89cd01c6265c568407d938e01444e581ef13762c34086406581c60b3c15f400b80a2272c18c8447001226fc09a8541136e26cc08382e1138201f44dd806500be018402e89bd139226d419783fb001605c44e1816f04360c8a032c2e11366022c4e780650651022e02889cb0a820c644d98047001226fc09a89b7020e270403e89bb05c20ef46368b61001226fc02889cb136626dc5f9818b023603c44e6407d88222d2c09b8297052a1f1c0bb4009936e242400489d100fa2702004c051139626dc00481d903a6271c04589c880fb2e944e280ad136e242402889cb0176015406a8a89003627341df82d100fa271c5a5836e80fb01444e589cd05a20c642a089b71366041c15b808b04fe040c03e837281772e944e28051139626dc17089c703d6022c4e781dd139101f64e4833100f901465b280bb08d2274417680af01aa015400d8b4b00a102ee09a81d508d2274417689b3136e02bc06a80bb139e0c9408389c7158e006401d84b7138a062413f89bb05860fec162854486df1cf455f89ba83a70ccc0e98598857f041c08141ef963607ba115c31505962c120f7c2ef136e022c4e483151912016402b8265137e021c04480190036163c0e081750b8a0fec588410d938e0bbc11589bb15ee0ffc4dc8c45021a150c2ad81ef04d62d0c4e0422b85de08ac2ad858b1636099618a805916f2015c04389c500320b2c13f817507f60afa115c9b703de099413589c3138208ac26180f10491014602889ba866f0f5c1fc42d785120b5a191cc3315e9019603280e3136d0b1610d8176852f009c00c829705c20b1a14bc08905890a16085836e843b26ec206875083d7271c16482ef139a13cc2fb41dd938a271c13f8315009601a4164854100120cc423589d1136e02b42cc8b5716ba07444dd89bd13860ffc0848a770509076619b800903a6166400a8b62838b018418b8541136e) (q (ReplayFast.packedGroup 6 0x1b1e3d686c689d317b417c84e901262e7a23ac4750d491f461e584028f9b1284251887e8917115c259848b09c11f0e22084ce8f63239454988968af704742bd46f59a06112421686248d8f25c422287cc8d8b259c4a546638932266222ac6c70d8a1b221d0c47308a90cf61d088f2846b0cf411a41f78bfa07dc60385d90cc5139625384d709ca189a373c6e70882110c3d046e78f6211144ab46df919e224c12788408d4b126466b46a38996236234fc4cb11a51a765098add14191a3e0798c408b1f1bcc13b44c987b60fe2146c337051a2dfa093c09b024d0ad615a8c608737025457943638a96060a1adc49b0bfa176415183e70902301a067c903054e243a05cc0b91096033c26480b906c60d6c21e80b91676128420b887e86c702e42648d1f087a20fa1adc85d0702217a11accfb10dd033e05c8235099212e424b85f90c0a12f468f84a1019e107443f4235887610f443041a789020d8a05cc39b117a0e6c47080b9099a069c1cd87ed0f8604fc465835b11ad02e61cd858f12fe069c05c84210469163e1cd88cb070202e625184bd0c0616bc1cd80b909721fb46988833053e1ed41cb82451141069e1cd88bd0736128c25e86030aaa18142c7899b12fe110415381a68b1f0e6c2c7844111d1163e1cd858f0702232a2c7c39b0946232c116881319b61fb21adc38106b50f4615087d087370f441cd85b087a3163c25f86010992128c68c843d0fc6105c26488b3117622d41e8835109ed163e2c784c906790e6e264839a8b7730545ad8b55012d163e21d843d1171092624686fb0b1e138a0cbc43d0f0d02e605c819704921b7c1c086e68173065c05c86a488570a9c21540b9832e092405c43c98d3a0e0434f40b9899212e405c839b887a0cf2124c197071e0e244624197832e212c0cb82490d710d6e1a885bb07922452124c1970fda092425184bb0c16173c301855f032e332c1ad842112fe24dc415895886b7128c25d86030abe332c0cb898703b61d52124c197094612ec301855f0fda332c48941db829233820cbc1970d46065c4c8843d0fae2f5c42e4197932626cc34789b1132612e41248417084200a41cd8a57032e265c5358c9702f2076c5204197897209241cd8993082e128c25d860d0afa1804301855f09921ca437f83d109ee308c08d834f07f22a1c244835b0e02065c4c186f48e030784235885904dd1a3e25184bb0c06157c347813f19c21f7a347c4a30976180c2af89930972092420b842100520e6c52b868f132e29ac0bc893903b62e9a347c7310d1e332c38049b1932626c44d9c42102dd26c623c8b070f89265e0bd8b3714f1264e4c987eb13261ad45eb88c6932710ec4c8c4c91a3d1bc63788a8b028e1dc23c9c43d0f2524ee14a893a8fc3028c3f0496f89a61e323e9c3810fa51cfe052873e81ab11cc06a4051862e01424a1c0a312850496051812492970a544a543e9837a0fa20b9c1730869069e24c81a688530c4c214450d809214322a1c43b0a85071602581c481ab133406a419f83c2067a225c0a108950196085806480a3042c02844f7893a13da4a1c315128504960858124872712e41c9493395d2347a367c2a305421b3a354c2a3054222ca04ec05b01390ece5d383b305f91a963548381071e1a92081c32b065a040a1dac3b515f921b62518cf28d531aa41c4886c9253262c1c089a0905f20bc40e487f90fe0e044384453814a114a1d8c3b119f224a23cec3811969119e17e84668f3724cc3cd843d0f3924ce21f8445126525a605581b2906725a4419496d8aba15a456d496988fa0d7a048c4bf0c1a15f46a8832519a2352c085809092cf0a7c4b8494d89921e324a4c80f16fe118c17c425d84ba118461d493d897200a221bc4410ba104f609e843681a303cc0688054926b346c383493186920d2c04b492d809e025a41bc92d106e2522496c837087a24c22e6c49f0752173219ccc2b06723272450c9b119b5204e26488e884ab095404b47e181be204a0c2c43b03090e4e49688a907261f846788441114124b614a88b0832f2ffc0cb49098932304a245c45709162eda47cc1d70f8d122e24587c6915b22b4182830113cd22b6541830d13d1007612b801d05f9228e13b87fb04f51d063a0897d01f107f60fe827f8a8a09fa42cc24d174d211e1ef8cd48d8b0a9c3624837888210ec4994833980e11dc68c47d3854e08b423a84770c7e321a2c6c58d17791d1e0a483cb040613dc62d4393846222ba0ccc1990df6075c27142959142228c4148295072620dc45443938956115c5db8ceb0f8e122c0fc8333195e0e4c5528bad192a1bca14ac2951141122e0eb813d091625a214ac8a310520a5445488330fa61d1c49e47d3854e11041e687d30836253241bc8a5079a22b2419c2a7088212ac22b8139176e33ac08c87c703ae098445288ab06a231742ed85b519020d8c1be8ac5047e1f8406286aa8f8f2e4c3e38806905320a445041398ae2117425883dd106e0de4245813890632c5c0d9442b85e610aa414c8a9115e229445182a7088208c4680427584ea096c0f8827a879b0a9c17983cd1a7210aa3a3c2a71325122e24588310e8e2e523e9c7b513311f4615388f68f8f0f7c2f647b5899622922bdc57b078d1e8e22087a28f5710f459d47a3899617e2116c44104591e0622083cb12d9163e0eb858e8ec3) (ReplayFast.packedGroup 6 0xc764c087248617097404b41838bba07942a7818283cf096c4be41a78b6a069a0d2c4c71a25061e0628caa8283107c14a412189521294446406d8a120c2c18e8061013601b404081210282061c0f381a48347068c415455b81120be229fc6870a7e1944690877e8a7f1dac32887ca89fb04645f644f9899e33f459d44f1894e08846b585f089d303141c1861706c3157c2d78215090a0d82269c41f04790bee0c582fb177112de20b8421065d0fa609483e902f62692199c33315161ff40a2879689632dac02b449b85d2046a203c12f01710db61b6840688fb126c2fe4479810e0214130447591f61cb2077cb0701dd11560438b8e87b713e449c8ae282a70f6c0a983f8886f2fdc3d64429893210da16dc14d05b51096263879087db052466c43e7980e12044844147926a346c0a3877883ef126415181f68347002439c81a314010e261c4868902921a521efc38718a10f2624c87808747110c1d142b185620f9a1d1c14d0d490e6e1ef85ea83ef07dc23d847d0c7e0fb2158c47d0562176a1c7ca1d14b10e260a6868a86670f9437842b18b6a341a086c10d10fd09a615182a111fd08a601d82b0842f0f241c4838f103505960138cb882c722f444388c4825f12e41f2816302e60e8460881f904ee096412d8165025e12c426e8897084904be0fc85130d9604bc0cc41658272232a0b1c42903f20ccc0b98277027e093413483e5093e2ccc11486210c06180419285550abe15a4630839b0fda21cc23a820312ee085c67a8ab107de0894111816502c600cc05983cf08a217bc29284f10a921a042c6867a86670f9421481f902e609dc1268333088e08a4134c26907450cce64a81f90666057403b80410b1d0bde17b897288530f941d0c15902e50e7e22188808673053442c42f793421f4c4c542f38546134a161c4c711d904ce2658132856b0e2c220839f05420e82142c6d50dba0a7c36442498d9e115209dc13b049108d61ef82f6845b12644d4422b81460a1210ec2810851076624e874683ab0e0427e417382e6075412b887b01ea05cc0ea8339193a087422384b704ae08ac0ec822d0ea20b0a116c7a7045a2604319422d8c7a1fb431882b483b32ba407a87a711ba347c59d838f0dd5075607a8173097207540fc8b4702aa09dc12d825906ae144c44b84b10849075607a817303aa08d422b8ae908ba1e9c0ec886d1675075607a817305e608d425984e1074e07540ecc22d03b21bbc29f839a845b1e9c4c041d595d21e9c3f6822d11761c1c384870303aa1c1211ac0f505e62ba43d382351a3d0bce07a81730972303c0c5825b04b204e40fe88ca856b0ad43f182f30fcd08b63bd87750fa61dda0ecc2030e2505ce0b981d9045a09a646082690eb21f4c3b3426988822602116c17301ea23b20b9c22d02e607e45998601155609a469388b30702091c45a426982e6349c45b4173845a254c583822d0ab607e407a846510f609340eb82690452111c46e88c708e20e0411c841d02e511d621d84410e92076c43244458882343a0ecc1d901ea20e41d1c817106a1f4c410439b8ec61d243e9875483b308b41d18b330c061554304849f03f207643f6875f030a112423c841d0736202c2ea88008737353c5388802848f258c67385cc83b308b42ad818d03f2254c0aa81d908ca2c1a0ecc4b904ee09341cd826904520464223827b08e2091c0ec8c9b06990b5614f82d4874703d43f5422d81ea111411683a30d8e26144c086fc874703d4222822d0d8e1c4439d80d508ea2cea116c44501ea08b4697841308821e1a116c22d1666180c26383a288f32044153881c845b2ccc3018555093e1dd43bb84410459111607a88ed01ea131c24f8445167508b611682a70b3e0fba22cc2a707dd065e0e08c6c82e712e413b824d0be6109422382ed08e103d620b842109d203d423c8af90f8903d623c84e9032e24f40b9825d01ea0fe40ba83d90922123c2a28237080e17ac5e784df06fa0e9c26089330c1618343d284590b9e15f41e0870115dd03d6274893d02e60a7411380f515b212d41be88090e82124c021828e81eb130407a893289d305cc49e833707ae12d422b843312d6138222cc4590f261e62232c23b04f5065e2108173127a065c2358c9c851b2404264419782e612e4014825704ed05ce0b980b9032e11e43e041738972065c1eb833702e6063419b828d09d208f20cbc41708ca2ba40cb87cc88cb238446b8465066d238625c823c91af12e4146c337047a108422b88e1195e0a32420c38506bd203e22b880e89d3115c274828b178d13a622b84e9178d119622b88e4851b0cdc1eb890115b2235c232884103220a32472cbc711c211c41258c3c91c311a455b8bc689a70e146404445917211143c5419792de134c0cb48d7901e2f1c0c8809518790cb6196832b09cd232e22b84711262109245ec38f12891cd622b84b3117a062a398c7370e5e1cd43e987308f9b1f3468f48bd906623e427048bb828e33623e6c7cd1675221e1c486b29103051c3524873910e21cc44087d310c91e0615387809143062c22b889784b2096c43fc931195d217e058834c90b3132c3c445278a4e2fda311c4990c4520ce22b8833176d210600d801908ca118c0c882f908710bde17b8463086520ce5c684e090571ce44fa44db89b617b421946eb89421baa3d6c10d0869))))) (q (q (q (ReplayFast.packedGroup 6 0x17da02dc0a30772013c08581230a7216ac16885f6804b0094536832714d601944fe804f187a0de417c8a6314ca09f451e835d059a07ba012c1170bda009407c4053947a014c0088a6d064e016c5188c8d0966175a02dca3d00ca27f40088a6b016a026428e80e5156e298a029ca6b009e026c08583bb0022048c55b853514c6162c42d837914c900b65a889de80570da40688a6c802329a404f806513fa00ac027806f14d6014c53182d106ba17fc016850700222faa029c05b00de0194001803b05b203cc029405b80de29ac534806513fa00ac53282cf062a016c1828a67051628f418a806513fa00ac167805b060a299c04f804f077e16142d385370246042c2f68a6c80df29a404f806513fa00ac0828a6501da298c0648a3d14ce2894182876d175601ba076c31501d9041616f836914da034429185050bfe298c07dc03b16a503b618682cb00b503a6283852501a301944fe804f00fd00fe5ed803f0516108415940c985ca0a2c01d82ac81530b240018afe80db2894083806513fa02cc023802b00c2013c00189ad135e1db42918525081e141428d853518de03241848a6300760b8c15688fd04fa29b403684f4814f0c9c00182eb0699026603289fd0a5e041203fc875144901ce08382bf013214c2032c07305da0192039c07f14c601cc5358a6900ca0b240278a3d05b229945128315020e02642d085848133161c29082bd0022035a03fca3d144a041c534807314d6013c4a885330a0a17fc4ef80fb0b9228c2039c065072e000c590406580060194076837a80e3080c4b68c2280cb302c53586cd00060342027c04f1479016e04f8ac300dd014629580e8809f03740018a2501be2c844fe402d861a0c82001c44b000629b451e810b015e29a41de831705ea026402d804f0682168c2d085a70a0a14dc092812300de0374000802d00ca291c2a38a5f03c601ca027c0af14d20c3453180af14d202241828c3d14cd000e028800314c602bc5348099014e013c4ef8a3d14ca0da45358a25077e01c42848537057d014651e804f14ca0da40288a6a809f000c53180a713be00bc0578a69061a05b42c485050375000e0578a6900060c6418a859f14dd000e0018a6b06d2289403f8a6505ea026405682e714be28f4083800d03820bfc5374003809e0df4001848d09260bd40578a69010602b401d8a5f147a0efc1bb828905b208344f58b0307f6134426f845314dd013e51e8a6105ea026408480ad14be09e40df804f14d60da45328a25001a01fe06e8b78809f02b452f826d037e042405389df05ea02bc53483bf00a2016c093866f009e18ba038c0af0bfe29a2001c0a713be02bc534800314c60c340388a6b147a0efc17a80990bfe142428585370b560d0403f895100a3038c512400380062994028808905120b641b64003814e277c0388a6b00a202bc53480a914c6064c0578a69062a28f40388a6b05ea250c2d285a30b16141400181bb814e277c04c806e815328f405389df015e29a418684f3128501c602880a914ca029c4ef807114c602bc534830d147a02b452f82f5037629bc2ba85a30a0a17520ddc04b015e29a418a830d0376324453041bb947a02b452f805b05ea02bc5348099037e04243084071814e277c0578a6900a201c40c9c30512d6299a038c0ad14be029c4ef80af14d202a4532831505ea02640c98a47158601c20c9c05105ce00ec1b58367092a0fd45c040a986d2014602880af14d229b41de8a3c80a329b40548a65014e277c51e805b009602bc53482f5045601440578a69062e0bd40568a5f037629741a385a50b46162c2828193032a299a0c9c0af14d20264043842f052201c45238193033601ca148c30d05c20a2c531405194de28f402582f5015e29a414885f70b4a168416085c3089e0142160c2f50b160b02148ca3d00b602bc53482f5045502a653683450152299c14880ad14be07040dd8a6f05c22972054c0af14d20c5c05485a30a0a0b5c0568a5e85af02bc53481c114de029c4ef85ff05ad02a617a80af14d202641a0830513be02a45a08a5e868b0d14225c0a713bd0d1e17a80af14d202641a34345815e29a4536831705ea026402d8a25008e044c1a242d785ae298a1a2c5970b420d0418283448817011c51242f5815e29a417a8a6b015a297c1678a6505a2298c16b8a6f03820c6451e83bf014e277c02d8099144a011c071810716250d161bc8a6685eb0d1416480af14d2022422582d70816298c1b4832f144a29b405680a714ce22b44f0804714be277c51e85d50a0615fc2e1806505ea01440dd842709a22da452e444b859229bc2258a6d0aa2298c5128047022602bc5348319013202b40538a5f13be28f40e0805b164e17aa2a8c44b14da02bc5348319013202b40538a5f13be28f418685d5077a155a225c369068b0b240578a690132299405680a700960c541658a5f13be28f4531805b0bd6141417f8a6f03820d1217fc0ad14be012c0578a69062a28f405389df00b617ac281844b14c20bfc6488a6c868b163428742ff815a297c05389df007602bc5348a3d0bd6140c2a882ff0a1616ac18a8099077a0d1217fc0af14d202241828a6705160b8417f82af14ba109c1fb8be9148d17ae01d85d5060a2f6453345d580e231bc52389fd01da2b522cfc2d714c916360838a248a9f12ac6758b8d09c5) (ReplayFast.packedGroup 6 0x10e2096cb5b036d010e039875104ba15141fb85bb00e60fdc07a8073025a107c1f8829b13da1f3c4ba829d0276108425a874111c622bc021828f09262f3c1d388cd06fe340430d833f12c904b62a28c3d0f3d01ce2108af902ea12d43a881ab01e6097420b812d02ae01cc0c38023084205bc0988d6501d614520c3c54516b6054c03a818680e70f5c4038c05035201ca0bac1ab04ba055c09d83f902ea123c5e784df08e215143a8859882eb0fe4248825d082e08dc096c175025a13220abc1ab015e03ca09dc1ab01e6105c2a28421096a089c16384b7004e006c1ec829307f2055c0dc8469033210cc09d41b98356105c2108545058e009c00d822707b20fe40ab875116b603cc2388c050df601d40d941ab8cbe29cc20f84170cce19b4334865909421eaa0d3c4cf0ace086439581450f1d06662378968832b0f2c1cf419387760e3a0c3c199036505b61ab8ae282c712a42ef84f7080a0d3c5574127960e2c940db41258846302c1208b07152230c402b807d002e3592091c1b700722d3a090cc9517dd047e1ab809709c60744238411988d62b8c0e8854e822f021c1c881f308c211c421188fc821f080c6a0824f189e05ec27841058546061a081c4cf0c4603e62b38a4a81df0f2c1d140ed81a2107c35a869b0d1a03b435e84c70bea1ab2076c05b01a203b435c845719d60e9c21186ab0d5a1ac42df86ae81db1ac4068841f01a21ad435683cd0d5d034635d869b01da1ad406880ee81e715143a8830a81df20b435640ed8d621aec20b86b7094212f430185af0d5a1abc0b1842119020a7c35540e98796076c0a48c2681cb108c2a284ab08ae062c27083b516b611c455281b303ae20ca06dc149043205c40d3856481a71a6c068c1490d19032e2aa8149123d03260698c22816b042408740a987ba0e6a04ac0930129029e1c682d48147122426d4095812a040a04fc49709f102664cf888280ff097c5ad407387ae227414c82f9012a0224049843680db29d4423405b80c6016c21188e280b7016c20e806280b7237c25087e900c601b4210805b11b901b625e86030abe1fa40318213090601b421088dc80db320c45b406380da238c118806311be128425d86030b5e234446288a7053e22da037ca0909862852031c41700c501b620f806280cf05240f2830706c5018e03188e3114e237445b82a108821fa4033872502920fbc2ee8567043201b416286b280db03144624067914e237445b87e9108a1c94032c2a10882052463481da80c722dc3f488dd08820c7202dc1490e49014e2af81da809f331c1f9403f881a2f7462e40258712009201ac11f04e60f1a001c167000500ce0b780ee805b095c43d402b88360f6a012c6990d420514349401188fe1ea2007c3b315f900162508120800728f403289fd009e000c085800514d2028c1de81230a6a149403f4005800a0bac55e8a6300060094533806513fa2be44ef830901d231ba002cabd14c629ac007802514ce2af4531800300ca27f41ae8281009e0b2416e81ef14c9000e015802514ce000c18d8a65062629a403282dd000a298c007c06513fa29ac1ae802514ce013c51280f30166310401a89de800b03cc55c40038056000c002801100b6277a002c003004a299c016803e80070014537805314c200cc2058063037e297c237806513fa29b40028a6f0006014c53080330816018c0e18067022e28c405a8a25021200ac535804f14d200441df81d313be01cc531800f14c900ce05180a10065018e0028a6f00a629840158a6b0212009453380610b2e14c4027810f12a200ce52f846d14d100160028a630066277c55e801080670014531805314c2072c0158a6b14da0194001800f14ca012c0198a6906560b8c1a64033821200945338061009e2caa007c2d90d1d00160158a6b004a299c03289fd009e0d7400780050096299401a89df005a00cc1808a6905ba19ca019c02514ce0a0403289fd0066013c15485830a3e032a01ac30916f9003e0128a6700c2014c5308109039601944fe800f005a277c04d83091346143a016c2c915f1003e0158a6b00a6298400780a3013600b4534400f804a299c030810903960a0403289fd06ba00cc02785110a1e2ec428e85810aa614c4154830913be00d403c819b021e2cf452f800f0356036c52e405394da014c195800305da0d32029c01113be00ac5358a69077e028c536802514ce01944fe805b00c629940298a63060201bc036405385d2014a036c301104d018e0018063171629bc08c802514ce0cd4036809717da06e40e88a5d14be1cfc2d4821d0b8a298c228828905b22e0a02dc06505921a3a015ca6d0056016c029c01100a501b601280030e9604645f6864080b729b4015800311f9014e57c89de807f01b44ef402b86d229940128a6700ca27f4164819500b62892012c05314d228f401f8a63004a01944fe802b06d22994512831505962e1c02dcad30ed900ae51e805314d2028c0278a6d02160ef4091802b0a61014e0538024805700fc53180250b0e14840b6802b14c900fe0648025807e298c51e806513fa29ac0128a31016a013c59e851d013100fe029803f13bd00960128a6914d6016c5368331187a298c03289fd06ba00cc5128a3d077e1f82037c5810b4a250a02dc02514d229ac02783b9147a042c05181230a7216ac02d8a630152)) (q (ReplayFast.packedGroup 6 0x25d445f88af119a236421e835106fe306207fc07707ee108403684d3101e1e7c17d81a9031a301411c807304c102fe3ee81670e1d01fe61d807f08e101de09d842100ee2c0457c81b680ef06d420b841f01ea23bc0a9817700da0fe41ec824502ae01dc07e80ff017d01b62698b47008607e40ff827f084209dc36581090f3e01b42ad41098f6e2c5c14640b59992322c192824f040615f42b384ff04de09c46708adb0142042c0af4081821206fc05a85370101062e0f18457101e062c02183b517c9078e4078a730842078c19b820d03fa30120f1ca7303c5083622a8901032107fe12c8461174d07ce0f78603092e1744209859c83df07bc26084bd09422ccc25c8947083a24a20f7c05b0ea21514021825d098212f42508b3309720e041c5893b083a253c417867f03de2d6c4988c050ea60fb44c441ef8972253c0dc87b283870dfc0e1835a813f027c239847f1565078e13f80870966115c5fb87c709c1017602e8b70832f01740cb41d780ba345a0e9c05d111d074602e850c839f0174277415f80ba057a0ccc05d18e9060e02e8c3882db0174307413780ba13aa09ac05d1639047e02e8610822b017428b408180ba0202033c05d0a1d014e02e851080270174009401d80ba1562008c79519de1ee2001c011003a000c255846f03fe092c0e780ad023d004600e800307ca106c00887f90ef2051c08a81830e0d004609a83cb09a2068400e8003028e014c2218bdf0bb617742da856700ce05b406e80110f5212141018205043221dc42987171a0e04dc2fa8b7d086105b60338003028e04d4029844317be17742b383e502b200741218ce3149a214c0f2871680cf05b41be8ac5047e13440d08053003a22540338691071a1d6a0b6c003028e014c1f28159003a1d8444a81e50e45014e001805302da0744261819918061a5a0ccc4d10006051c0cc81a083a31344001816d028e0684562823f0d2e066608287ae82db13440d0837d158a08fc34b838d0f71014e00186f7026a014c3c141358836209400e8003123a1ef4033875c824704d461a401d803a096c571811788d609da00ec0030416045c2a2801c822f049426180890106352200ec01d0c6e05b2015c02b181102c657c81228007134405881a1059212ac1f285451852106c08b8003030f0e6416280e5023e2d6c0bac075024503962a2897d030e263a001c4d107ca30a42a280e5010a1d4413f800281cb0f9461484ab023e2d6c2dd8075180a20c2058c4d103420b2425583e5011a08e422a81d5010602c4055812d0366039458b81d10006074c5db408d859208e416481d5015602c40418ca1058a04b4234819902ea2b8c5f3808c83a70b240e941d5869a23f465f41d3847e15141a6885f015604860db8c9502421bca0e8c4d103422b1416483990065039625581f9168e045c289808904ea00ae26181248007236c25581cd06fa000c40c88c50db621ac48686170abe076c3a7400383420a8c46d84ab039a0df4001864b00b6070c1ad863508861fb407287788007068400182a311b612ac0e6837d18a204142db81490ace332c38b400391b612ac0e686a70836130c01586e500061a320e6c12517e1072e1c38d3c83870a8c23d84cd056106ee0a381048023133400841a191b606840dd8295084623620ddc421028224fa0d0c8a50342108446941a1916a107446a8cdd054e230a029c16700a60524194419f818a0d82097c409033e0684526406197921df468f405d80c2070c097805d0c0612f425086650376107414a41c3825e017430184bd094219942608b330d060e1420e8674837704bc02e860309820e2c1c288c480c30184097841719d21992030c60300bb16f402e80610cb62ecc32e416b89321f0a097c66b025e196c32e805d00c2132c5d985c1093234a432b412f883e1982067cca10d35024608e8bd2801b016c09787d3001a0f941c9812f0546075424083810982180c2aa83eb019e18342be860b0b9e00d4300856906a212140dc883f012205ac0dd88c082d70a5c68a83ad1a962b6c33c815e81230a8c0ea848107021304301855507d616bc1b280310c0215a41a98355090a11dc11287e300a62f5c0a18657111e06ec0b588c101223452097c00d025e24ac42e838b097e180c42e880b00a61d0a097c2b5001a0f941c940cf801a101c09784b90dd2033c0e188ff10a223dc22083d109460cfc64284bb1222180c2cd8619061d070e09787d31121033e006812f09721ba448180cf118a1104276400d837600340e5841d0385072e2208cdd054e104c46741c3838600340dd82f700b6072c3e988708397110412783230fa620720e1c00d037604bc0e189270fa6245a0e1c12f0386127c0068441083a24441e5812f07ca1fdc5b7873083870034220812f054e32143ce841d12450036097889100b606ec16481b9083a0034434897319d2180c2af881703b61d32006c8b3107e20ec1c08d51178218045558c8b075a182c2e78941049e0734306857d0ad218242f28b3f006a352c08e81c112c219e433b855902ce275c006821e837704bc39a8406837326140dc84430c8a347a0dcc05b07021f920d5c25304a9063e098815c830f08bc163401f802a007a096c545025905d65a681b682af18ec00186548263009c098401f803e29cc53e413187c2063c098413b8086134a098c4350c2a) (q (ReplayFast.packedGroup 6 0x1e3a06ac00d1099033e00688cc8183003441e40b1801a1caa053c00d0efd028e006870e806b00343ab401f91e2003601a80030146016c00f849f001a0b0c59d88b9118e0e0432683030b99028e006801f11d902060508080812b083c24a4035803e2382006c00d03de180c2d780350052000c1798605092e1e8c4594035803e0b240f78605092e000c04a87a30876230424b81ef0c0a028c3d1860d0afa182c2e7860311661f8c38f805b112216c432680cb006a029a051c17303de180c09f80a31166035421440a3827e028c0f78603016200a406082a703f2033c00f881703f207bc3008aab08ca000c02d8217048d033e5eb84650d5903062aa89ef07d60fbc1e584411a9902c60f786030b5e15540b9813f0d520fac0588481108102c62aa89ef07de110440540a38182033c051801f01821efc05884970ba1033e0588307018215543f6898d0dfd030624581b90162109421487868163180c0f7800c814f02c42e640978882116204ac01f03e501e614f802880cb03ac618405d947628bc1ce8a348057006400d83e2802731f4009401d81420072001c02b00062252015c079020a00a407c806500ba107c015897b012e208c14f8203039500ae08280f9024a01e420f82ab00520a840158159028e130c529402b805603e2032c0a700ca025434640a781f2017465086a680cb03e420f809500f20414014869b00ca1b8a04acca101f101e64aa80f9083e257c082880d024a0df40148ca10da203043a2405d81f2107c03c80f9020a01740148095104620341f985db0b2a206406780a700b5025646988c301f20174391812506fa041401480c1194203b203cc0f90836235202ec003020a1fe401480f90e66017435f8919071a224c06080e880bb0b1407c401180b60dfc1af40038fce039c07c800311b6004403c80950882131c33b805d0e890256073844101f2106c4b04079898e127403c401181f2004416288428023039c076805b00220444263849d012a110c2638c770e9d004600880f9084600ca08fc203049e13ea084c38d0051004608487bb01da03e4008837d072a00a40dd87ae802309ac00887b9021203b407c87bb084600a40a38159071a28e2088c0f911b6000c0734109883e03e2082c42301f1039e07380f991b203e400f88da81f303e446c800d020a1e2446c80f91a5e1f9a07cc4d101f1041603988d903de180c26388d30fce111445a40ff8096101207cc23d11a503d622084c70c4603e40b540f383ee00a2077c2a3005103a620f891a812f107c43c4079812e01e2073c41f11a503060a48104817315cc2e281150306012410f40b58142042c00e40b186260c041408342805b0b44014c0290059025622182da805b00b44554029883600a203cc5d1099e189405a402d80f200b445840798e3a025403c80b901621fca05cc029083e22a404a80790f6a02c42fa88f4816300a420f809f83f202c204ac71d013e00a420f88a90f6a0bbc2208671125e017404a82c512561aac0e3811d033e031429585770b96039c575803507860f1c08882510756047a04fc029083e22a43da88010792200a04ac7b50faa0bbc220885480bb0524252804d02ce080c127805d0c3a2dd4038809506dd01761278203094a0f2c24c8bfb15ce1894313862d029e050c2af85fb0ada178c2be8401184602dc4ca8271050e037c083805c812f126426785670ba218942b584a5079614046648c23049e265430f81a5012b02dc227844d01be066203cc71d00f222a404a87730f6a065204ac029083e1ed445480ef0f0901e620f8028805b0504014c097115200b44578095115201e40144097915e025420381ef0c060f9424b87b5106e174204ac82900ee00a2016c0430051007e0168079003e1cd2016c4b3012e115c27083a700ee2edc12f824d181e09740f7860d0afa182c2e7801f012a2314449826f03c2301419d8931005a0f0204ac0950702016a04ac097012a12cc22b84e1074e07bc30585cf013e0cec1e0805a813f115c607854500fd025604b8077012a025c03b84b308ae138412e81ef0c1a15f430585cf0c0616f42aa86e708ae04f41788077074e2e6c00f83a709a2016c0d0838107820cec60287010e661e54323891a812f010c04b8c2900eb097403a4097892e07bc3018043012e174404f878b014710ec3c6409f837210fc4744097929a06e4409407581e615143a881fb00ea20c42dd409583de180c24b85d1012a191419c869e812b125c2e8809f0c8901e600f80b880ef01cc0c5404d83b213340744023881204bc0ce89e4803f008c036801e8047007c021801f01ea008c3a0804d00f20402030c0b30331013600f80f50a4e2bec4a48ae90182105c21080f5027e013402d838b00c101363cd87cc803f079c00f83a0805b0e2c14a401f809a01dc0518259005a122426e8433003e077458f832703e2006c03a8b4f02a900b603b80a304b201340168095026203fc0f8809702e604245d680750b1d01de259804d00ee05cc614802d027501de196807704ed04ee12c8095162e1b2c17e404d809a21ea051cc2904ee07c4231823509c6028c273404d985201340448357195d042664a817281ff005453e404d83e20bf403a84b9114601345a78172805b00b41d04077985207c2039c4d301fe01b403b83f7021201cc05c410981fe107c21088f100b6) (ReplayFast.packedGroup 6 0x1201ac423000900ae062819f00a1003e6058004801b110401a8662800b033c09d802b018a034409d800d009a08ec01e801102ee27b4002800f0bf22b7c04c8212805704ec008804d000a05dc4f6800f034d0036008804d000a003411e8158801b013400280110162021406080a7098e024c015800d032a06e40394085810a024e0268005013102164d5802b009a001400780e9019e039c00681b5010901fe10281d080e704bc007880501e5013609d804d012627b4008800f02ee033c02d80e7099e159c03980430162051403f8421001901ce0088177180e121469980b0809b024c007801102ee02c4039800d009a01fa049c155019e04ec04f80e9054e024a04fc9ed001e039c00881770ba2152c04c87c902b6035410080b103ca3444126823702c205f204cc017034102560b384e4801f003c00b8172801f003c074409380e6003203cc079011f010c640408d8406129c1b74085854e01fa00fc01f0509020e51480df147d01fe24c8102809b0134006402985a600a203ec2b9005101de15d802880eb0b2c014406d859e00a2035c2a5005101a61c38028809f0b34014404386fe00a2010c0a50041010624c87a2806f12a4572402b802208f2010c319032d007e1f28248802f0044269401588362cb41cc801102562b1c01b82ed15f20dcc19580d9076d004600f801704ba00442348ac715c633ac00a885680230044135801f0042005c12e8ce50056107c60287a68043007c20f8423005201040468c29095600842a281868083007c20f80410a8a30a400b807508ae01fa020c01f0846107c234846f03aa02ac0908ae28057005c015801f084600a420f80211166231c4648133000500ae00f84230052004420f805b03861fac25584e9058a03b200fc017003e010c01081a902e600ac006847f0276039c0da8cf68057005c00f8043004206a400683cb0081007e039800d0316007c097802b02a5007e0c58073001a00840d483c901d100460088155002e095c08b8c9c8023004410580168023108c014801f04d2000c44983510042005c03487ff0fea013c008406980d2341c1ef82c50d8101a62d985d900c7226c0788890803f01a44498423083e0aac01484ab0ffa2484031837f053e0cfc20a808d003e1b0a034c41f002e082c44c805b083e108c00b825d041601a40358457027a0bc40148653112101ae44c805b0fbe0ccc1d88bdf0bba159c2ed85b50052084c2428d07112501a6010889a80c7050420f890480bb028c20f870a806b0a84014402b8bea00d200fc4e91131005e02e801f095601a40e6801706ce2ee423c8c48802f007c25580690042108c20f8063165a301402b8019002e00aa034c01f084601742558021073203940f5806906ee01ac00f8423095600841cc80e500ba07ac05e8af9020101ae00f80eb180501a611789ea80c7017408c801e805700ac04a405d80ba007c09284c304f5017631b81fc807b080c06a401f81d200f42108063007a01dc21080cf0052007c1ac8002807b003401e80b1009b052409d403d801a110401081a91a4a04ec00680b103b60352010c13908ba008420b803d083611c461a841d11fa02ac041800d0246007c66c813f025900f601e8c0f083605ac0068cd9003d00f620e802108ba15c461a847108aa215a010c41d0a8a008420b841b0dc200342b88003099600a40f0824d02462d6c0fa817303422b3c150803c804300a400a802100d2020c0478c0f069a000c20d841702ae007c0af800d055e0cfc551404183421a9201fc33f005100f655a8140801f01cc220800c800b0014036809e800b01f401f833b000a007c20e81a9001e00f40c68099017e024c5a381f904ee06ac0208953000601ac036800d00ba033c0a48351009a051c153831080bb05dc1e58143033a1104484403f801e001400f803d031a02640498b4703f209dc0d5806d001a10740d48471088e03a4220807d00ba067401f813080bb01f4002801f00da0034007803d031a026404981f904ee01044a9847101d210bc02d84fd000603f406781490a52064c02e407d81d206dc01a4041800a007c007803d031a02640fc81ad010a010403e40bf968e228203ec07d04ed02665a3810c810b00f40d6806d08b500f6002801f03f201b40d981af007a063a007c06d03f205d2002c41d035202140fc8caf06920d2c04c800f000a01b400680f9085a000c2f081050fa206fc05f400f968e003a07cc427030502665a381ab10f5021620e842703f221ec13d80850ff62494093408590f6077c5a38099010a02244964099884e107443d81f904f608ec126806d001a111c0d4842d0bc206143148b4708ce117c00287d10132033c00186d3085603e2082c11100da00340fc81bb020906fe0678351099601b4006841d0352076406a41bb87521bd20dcc41d035106de036800d036e176420e80f1035106de0db84cb000506de036800d088211f2006c00d11d502fe00680be836b003439e41a7801a069a04cc00d013106a600688ee8343003429f419d801a296a0c5c00d0d45060e006833c82ef00342084173801a1b620b5c00d0c91057e006867c82af00343424155801a227a0a9c00d12b5051e00688668287003440a4141801a242a09dc00d0fdd04c600687dc825f003440f4111801a1d92082c00d0edd03e6006897881d3003445f40e7801a)))) (q (q (ReplayFast.packedGroup 6 0x410181db0292043c2ae811f16ea0c942b4810b0382028405c854108a1002e0288884801300040288848800300d422383fb0892000400e800910960cbc01280a90865002622384d1003a00d40048025002a11c45d2807701a200b2004c035001200740128447002e00542388ba509a201dc01680cd0292024a004c009006a009400b80268013002400e803e80130074000844d089e008c01a8025001e2be400a800b001228e451189dd013604d2005c9f91466287c4ed80b30136041c0b6400987f60ffc036800b001228dc0308a20803b111c01a8005165a2cdc2384001803a000401d401d806a000400e80210116059c0f285790a9a0602010c017098e1c2c382844301de198a00ec001003a005c3f5401d80021bfc1e5824f094a059c00e804700961be200ec01d02ce093c010821f09320f2c0148209040e059c127844d089e129401784050bc2179c2f285af0afa18a41378271191607a40858199022a037c071811d0b8e0ebc60d88c4805f009415b8373074e000c3218c4f1916041c0f486250c4e019c2de854d02fe14b40a580f7038a0e92010c499079600740148209040e059c12780010436113422784a50ad615bc27f856d0aaa1794316857913ae322c137827103d2042c00180410da6008404282ed00fa073c0a5806b07d500a625284c70bf615ac6af401d879602ac012824f089a113c252834f090a00740b38d5f09e215bc1d385e513c6275a00ec485049e129400e82230ade00e42f2804901fd00761a780ab004a011c59880428003113422784a5098e12741018001079600a401280ab005e093c019804902ce00e44ca8043003a0e9c2bb85fb069e0dd2017c09f000202ac01283cb098e00dc0b185d3005d00de0b38044806302ec670402f87f600f2014c00119c6110c0a68d24800313440008029002e066c101821b01820294109855d0ad2033401b4029802e093c000820315e21c9a000c203088e0004003824f1abe15b42bc826f03c200542384007802e00ba000c001002e0292000c203089e12941278029008e0004003807b044a18742b681510af214f40f6826e805302ac1278203093a113422784a5098e00e456d899507fa05a41ff8043074e00742bb85790abe17ec2c9821519c20d3c05b803102a20dd429d837d017a04dc1418028803b09c400e826e8087190c00e8c4e807f0374011401d820e007201cc4ff0ada18b42bc856104e202d413740338796080c12784a5011a0884278810b0ad615bc2b6855f0bca15e40ed840504de012c00e400f81d6003a002c005001d009602f800e804701bc007401f818a03b200cc0ef0d89003e028800f010602f400c84b10112016200cc00f010602f40b78043002e003c04180bd0032008c0128a5514a6257403a801e8047003c04180bd006500660078083017a00cc007808312ba007c05e8c3100e6016c01f8059010e015c00c8b37188200e40c880228087003c0418b7880731dd406287a0804f2d9c01c815d004e006404480af015a004400b8051058e015c0278b030452010a027c0b100aa001402b404381ba00b405f8063009e010c067404f954e2a8453d8a4300960c54040402d805a2a7454f8075153100b60168a9b009e2a5a016c02d00da2a52032c0110e59002601a801f00ca0022031c0bf01de033201ec03d00c5034601e8474819f00f43d840cd807a1642060c03d066502fe01e86de800b08fc00240bd872a0012058c4af000902ae2568004814b00f439b409f807a224a04ec03d0e5d026601e890680ef00f4131406f807a090a02fc4c3000901562628004808b00f438d403b807a1f7a017c03d1131006e01e889a8017292464b8a4e801300142118005003e006c508800b093627c44f9810715f2002411f8ba51406012c01789ff037a00ec4fd817b07d201dc04e403b87ee0112017c0051582021c01d805f02f2106453f401b81f6002e002806f141e013c508800b13fe006c501841f04ca05ec4fd803902ca00140378a0f00aa02240278a11001627fc00d8a0315f2002416383fb08320fa45a789fa80370014507806f15f20024017804f1422002c4ff804916c611ac4f9801b13e2285c083809b0392106c01e8009065e0b1c4f5869d063e092c0cd8606810b016c04c8085141628ac04f869b014a02cc01a80430fb2033428c85210eda15241e2862b0be102960028399153d027e01e80a48133001401e824d010a016c00f80ab0132224c058823f0d3604742bd837d013d02c601e8b288133001401e84d1003e2cbc002803d0d360e0c2688ccf003e02c408e8099072a31040b78a8903621dc40d180df0465026604c8a2c8163001401e84d1013e099c59a40ab810a2e84002803d09a22cbc00f40a3806a010a042c05b01460214053c0350211021604280a300b600f4522811d0fbd029606e8243003d028e34d80eb003d027e50c8a4501c2038c4f9409981be2852049c03d0b721f7a042c0050986007e0028423003d020e1cc8004803f0014601800518162de454280050106107c00f4083947e020c54780e31451020e002839501ba30c40418a08807b001409284c3007901ce08d895d00b2015c5028a090112006c03a82c7140d014620d8004809b03bc06d4015802a001201ec03d01ba00d459b827a807b001420f8035055600f400f816f14a63024012403d9942) (ReplayFast.packedGroup 4 0x7400888ce803b0074002800d003e008a00ec011003a213c26383c9003a20fa011c00d004600d41e580ef02e1008e00680230d1a0044396801d006a031400084a5079603bc0348c510b6616b42ec85e515560fac2008403029e01f460b807f09ad008e008872d098e007400283c90e29007601a800d01de007426384a904060f2c24e80230bf60d4400140238002008c26384a904060f2c2f086250802332415b8025045a110404e4025815600941a78bcd06e1008e06585e10819007607783cb00221cb40a48030801b0074263800d0e0a014402e870d07921c0a006c017001a1faa010c03500d1007600887f0801b00443f88035003a014400680050d3620740778069098e0f9c2208810801b00d4263800d0fc500761f28009007600d4028801d1992189431385af0bc6103440e80ef00b620740478002803b1f6c263800d0fad00561278c2300e215742af8aab0ad215dc6648c8b132a09bc1388001064a070408980a103ae02e42a18450802704a4009400f8292003c573400980a2002400088e68013000439480010012005422080990012000400a8441001e204200ac499004603742538001098e0054127800f0c9e184c0d284d90c3e15a40e080a1064a042c02980b90a4a114466c817b15b6087c10480d6802b000400d400f849e)) (q (ReplayFast.packedGroup 3 0x17a406380c3037a1894001801306a20f3c108400b8002002a003c0510036000600e8007002e0084002800d0046007400c84a50002007c001886f10fa0ea426a86250b5e218401a80788033007400c80111339006600e88c7014600744638021000a037400680230022000c44480c90406031c061801902ce12a41a884cb06be121c2d683d307aa15a40e94019806a0062010c00d003a004400b80ed0042231c4ce811d070600aa010c4a500020084462811d014e062400140218042067c2e5805b0122000a011c01d002e1c9a00fc203049e025200ec01d003e1104459401f803e003401184c705dd008e00e8720803f) (q (ReplayFast.packedGroup 2 0x1e00680c5000a00040268728800b00044734003801a00040028003134e222c03281db0292158c2ec809712e5000e002800d000e000400480030ed2002c1018c4d15ce05ec2f44003800a0024006800701de000c0a4800f001a000407a88628007131c002800d00021c6431c8203002a129c6268cc915ce) (ReplayFast.packedGroup 1 0x35002e014400180011191000e008800d0002000c00280ef000e1bb406980f50dad))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18157 : (runProg 6 (evenMask 217) (s18157,get4 s18157 0) p18157).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4169 := (m.poolC true [19, 50] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h28 h29 h30 h64 h68 h75 h78 h80 h84 h90 h93 h107 h110 h116 h118 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u43 := (R u107 Z2189 107)
  have u46 := (R u110 Z2348 110)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u109 := (R u126 (R u110 (R u78 Z2384 78) 110) 126)
  have u112 := (R u126 (R u110 (R u78 Z2390 78) 110) 126)
  have u106 := (R u126 (R u110 (R u78 Z2393 78) 110) 126)
  have u102 := (R u126 (R u110 (R u78 Z2394 78) 110) 126)
  have good : Claims4 f s18157 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5352 u90 90) u102 102),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1235,Z7107,Z1235,Z1235⟩,(R Z2634 u52 52),Z3858⟩,⟨⟨(R u7 Z317 7),(R Z5490 u112 112),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u1 Z1666 1),(R Z7738 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u57 Z2945 57),(R Z4575 u106 106)⟩,⟨⟨(R (R (R u78 Z699 78) u80 80) u94 94),(R (R Z5600 u102 102) u109 109),(R (R (R u78 Z699 78) u80 80) u94 94),(R (R (R u78 Z699 78) u80 80) u94 94)⟩,Z1925,Z3341,(R (R Z5075 u84 84) u90 90)⟩,⟨⟨(R (R (R Z995 u4 4) u28 28) u52 52),(R (R Z5772 u106 106) u112 112),(R (R (R Z995 u4 4) u28 28) u52 52),(R (R (R Z995 u4 4) u28 28) u52 52)⟩,Z2254,Z3635,(R Z5207 u90 90)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5381 u90 90) u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1363 u28 28),(R Z7210 u75 75),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u120 (R u116 Z2704 116) 120),Z3880⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5521 u29 29) u93 93) u102 102),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1724,Z7799,Z1724,Z1724⟩,(R u57 Z3020 57),(R Z4793 u90 90)⟩,⟨⟨(R Z779 u14 14),(R Z5632 u112 112),(R Z779 u14 14),(R Z779 u14 14)⟩,(R u7 Z1995 7),Z3422,(R (R (R (R Z5105 u29 29) u84 84) u93 93) u106 106)⟩,⟨⟨Z1082,(R Z5846 u112 112),Z1082,Z1082⟩,(R Z2318 u46 46),Z3689,(R (R Z5258 u102 102) u106 106)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5421 u29 29) u93 93) u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1439,(R (R Z7449 u28 28) u80 80),Z1439,Z1439⟩,(R u62 Z2789 62),(R (R Z4200 u29 29) u93 93)⟩,⟨⟨Z440,(R (R (R Z5541 u29 29) u93 93) u102 102),Z440,Z440⟩,(R Z1790 u43 43),(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z4831 u112 112)⟩,⟨⟨Z869,(R Z5686 u109 109),Z869,Z869⟩,Z2052,Z3500,(R Z5136 u84 84)⟩,⟨⟨(R u7 Z1139 7),(R Z6891 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R (R Z2475 u46 46) u64 64),Z3739,(R Z5290 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5458 u102 102),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1600 u93 93),(R Z7588 u28 28),(R Z1600 u93 93),(R Z1600 u93 93)⟩,(R u120 Z2860 120),(R (R Z4399 u29 29) u93 93)⟩,⟨⟨Z550,(R (R (R Z5568 u29 29) u93 93) u112 112),Z550,Z550⟩,(R u116 (R u68 Z1854 68) 116),(R (R Z3258 u125 125) u128 128),(R Z4866 u106 106)⟩,⟨⟨Z917,(R (R Z5727 u102 102) u109 109),Z917,Z917⟩,(R Z2159 u46 46),Z3566,(R (R Z5172 u84 84) u112 112)⟩,⟨⟨Z1182,Z6965,Z1182,Z1182⟩,(R u121 Z2551 121),Z3786,(R (R (R Z5328 u29 29) u90 90) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5362 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u57 Z1251 57),(R Z7132 u28 28),(R u57 Z1251 57),(R u57 Z1251 57)⟩,(R u116 Z2643 116),Z3862⟩,⟨⟨(R u71 Z322 71),Z5498,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u65 Z1689 65),(R Z7745 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 Z2955 121),(R Z4751 u84 84)⟩,⟨⟨(R u7 Z713 7),(R Z5604 u102 102),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1931,Z3376,(R (R (R Z5081 u84 84) u90 90) u112 112)⟩,⟨⟨(R Z1044 u29 29),(R Z5779 u106 106),(R Z1044 u29 29),(R Z1044 u29 29)⟩,Z2258,Z3644,(R (R (R Z5227 u29 29) u93 93) u109 109)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z5395 u90 90) u109 109),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1369,(R (R Z7252 u28 28) u75 75),Z1369,Z1369⟩,Z2735,Z3884⟩,⟨⟨(R u71 Z363 71),(R (R Z5526 u29 29) u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1734,Z7834,Z1734,Z1734⟩,(R u57 Z3033 57),(R Z4806 u112 112)⟩,⟨⟨(R u1 Z814 1),Z5639,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u71 Z2010 71),Z3430,(R (R (R Z5110 u29 29) u84 84) u93 93)⟩,⟨⟨Z1103,Z5871,Z1103,Z1103⟩,Z2404,Z3694,(R Z5264 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5426 u29 29) u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1445 u84 84),Z7496,(R Z1445 u84 84),(R Z1445 u84 84)⟩,Z2836,Z4248⟩,⟨⟨(R Z461 u14 14),(R (R (R Z5546 u29 29) u93 93) u106 106),(R Z461 u14 14),(R Z461 u14 14)⟩,Z1818,(R u62 (R u57 Z3129 57) 62),Z4843⟩,⟨⟨Z879,Z5694,Z879,Z879⟩,(R u120 Z2062 120),Z3506,(R (R Z5144 u84 84) u102 102)⟩,⟨⟨(R u7 Z1148 7),Z6895,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2507,Z3758,Z5299⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5463 u102 102),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1605 u93 93),(R Z7592 u28 28),(R Z1605 u93 93),(R Z1605 u93 93)⟩,(R u120 (R u116 Z2910 116) 120),(R (R Z4408 u29 29) u93 93)⟩,⟨⟨(R (R Z572 u4 4) u28 28),(R (R Z5573 u29 29) u93 93),(R (R Z572 u4 4) u28 28),(R (R Z572 u4 4) u28 28)⟩,(R u116 (R u68 Z1860 68) 116),(R Z3263 u125 125),(R Z4887 u112 112)⟩,⟨⟨Z932,(R (R Z5734 u102 102) u112 112),Z932,Z932⟩,(R u107 Z2220 107),Z3572,(R Z5178 u84 84)⟩,⟨⟨Z1199,(R Z6995 u28 28),Z1199,Z1199⟩,(R Z2582 u52 52),Z3803,(R (R (R (R Z5333 u29 29) u90 90) u93 93) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5368 u90 90) u102 102),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1296,Z7153,Z1296,Z1296⟩,(R u116 Z2649 116),Z3868⟩,⟨⟨(R u71 Z330 71),(R (R (R Z5510 u29 29) u93 93) u102 102),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u65 Z1698 65),(R Z7763 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 Z2962 121),(R (R Z4760 u84 84) u109 109)⟩,⟨⟨(R u7 Z722 7),(R Z5612 u106 106),(R u7 Z722 7),(R u7 Z722 7)⟩,(R Z1950 u46 46),Z3385,(R (R Z5087 u84 84) u90 90)⟩,⟨⟨(R Z1070 u93 93),(R Z5830 u109 109),(R Z1070 u93 93),(R Z1070 u93 93)⟩,Z2262,Z3651,(R (R Z5234 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5399 u90 90) u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1389,(R Z7322 u28 28),Z1389,Z1389⟩,Z2764,(R (R Z4128 u84 84) u90 90)⟩,⟨⟨(R u71 Z370 71),(R (R Z5531 u29 29) u93 93),(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1762 u106 106),(R u121 Z3055 121),(R (R (R Z4818 u29 29) u93 93) u109 109)⟩,⟨⟨(R u65 Z845 65),(R Z5657 u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u71 Z2018 71),Z3469,(R (R Z5117 u84 84) u106 106)⟩,⟨⟨(R Z1125 u118 118),(R Z6555 u28 28),(R Z1125 u118 118),(R Z1125 u118 118)⟩,(R Z2426 u43 43),Z3710,(R Z5271 u106 106)⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u67 67) 68) u84 84),(R Z5433 u106 106),(R (R u68 (R Z188 u67 67) 68) u84 84),(R (R u68 (R Z188 u67 67) 68) u84 84)⟩,⟨Z1562,Z7518,Z1562,Z1562⟩,(R Z2848 u56 56),(R Z4308 u90 90)⟩,⟨⟨(R u78 Z477 78),(R (R (R (R Z5559 u29 29) u93 93) u109 109) u112 112),(R u78 Z477 78),(R u78 Z477 78)⟩,Z1829,Z3211,(R (R Z4851 u102 102) u109 109)⟩,⟨⟨Z887,Z5703,Z887,Z887⟩,(R u57 Z2089 57),Z3517,(R (R Z5151 u84 84) u106 106)⟩,⟨⟨(R u71 Z1163 71),Z6900,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u57 Z2518 57),Z3763,Z5309⟩⟩,⟨⟨⟨Z270,(R Z5468 u106 106),Z270,Z270⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z7597,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R (R u120 (R Z2928 u118 118) 120) u128 128),(R Z4469 u102 102)⟩,⟨⟨(R u68 Z592 68),(R (R Z5582 u29 29) u93 93),(R u68 Z592 68),(R u68 Z592 68)⟩,Z1871,Z3321,(R Z5060 u84 84)⟩,⟨⟨Z943,(R Z5742 u102 102),Z943,Z943⟩,(R u107 Z2236 107),Z3579,(R Z5195 u90 90)⟩,⟨⟨Z1210,(R Z7048 u75 75),Z1210,Z1210⟩,(R u116 Z2589 116),Z3823,(R (R (R Z5339 u29 29) u90 90) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5374 u90 90) u106 106) u109 109),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z7197 u75 75) u80 80),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,(R u116 Z2694 116),Z3876⟩,⟨⟨Z334,(R (R Z5515 u29 29) u93 93),Z334,Z334⟩,⟨(R u65 Z1704 65),Z7772,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u62 (R u57 Z2970 57) 62),Z4778⟩,⟨⟨(R u71 Z751 71),(R (R Z5625 u109 109) u112 112),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u7 Z1987 7),Z3412,(R Z5097 u84 84)⟩,⟨⟨(R Z1075 u93 93),(R Z5838 u112 112),(R Z1075 u93 93),(R Z1075 u93 93)⟩,(R u107 Z2278 107),Z3663,Z5243⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z5407 u90 90),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1393 u75 75),(R Z7407 u80 80),(R Z1393 u75 75),(R Z1393 u75 75)⟩,(R (R Z2770 u118 118) u125 125),(R Z4169 u84 84)⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5536 u29 29) u93 93) u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1768,Z3071,(R (R Z4822 u29 29) u93 93)⟩,⟨⟨(R u65 Z853 65),(R Z5670 u106 106),(R u65 Z853 65),(R u65 Z853 65)⟩,(R u71 Z2023 71),Z3475,(R (R Z5127 u84 84) u102 102)⟩,⟨⟨Z1129,Z6887,Z1129,Z1129⟩,Z2459,Z3725,(R (R Z5285 u109 109) u112 112)⟩⟩,⟨⟨⟨(R (R u68 (R Z192 u67 67) 68) u84 84),(R Z5447 u112 112),(R (R u68 (R Z192 u67 67) 68) u84 84),(R (R u68 (R Z192 u67 67) 68) u84 84)⟩,⟨Z1588,Z7558,Z1588,Z1588⟩,(R u120 Z2854 120),(R (R (R Z4380 u29 29) u93 93) u102 102)⟩,⟨⟨(R Z518 u43 43),(R (R (R Z5564 u29 29) u93 93) u109 109),(R Z518 u43 43),(R Z518 u43 43)⟩,(R u68 Z1848 68),(R Z3234 u64 64),(R Z4857 u102 102)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5713 u102 102) u106 106),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R u121 (R u107 Z2125 107) 121),Z3545,(R (R Z5156 u84 84) u106 106)⟩,⟨⟨(R u71 Z1171 71),(R Z6949 u28 28),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u121 Z2541 121),Z3780,(R (R Z5317 u90 90) u106 106)⟩⟩,⟨⟨⟨(R Z296 u102 102),(R Z5482 u109 109),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z7693 u28 28),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,(R u57 Z2941 57),(R (R Z4523 u102 102) u109 109)⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z5590 u109 109),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,(R (R Z1919 u102 102) u109 109),Z3326,(R (R Z5066 u84 84) u112 112)⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R Z5752 u102 102),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,(R u107 (R Z2240 u75 75) 107),Z3616,(R (R Z5200 u90 90) u109 109)⟩,⟨⟨(R u120 Z1223 120),Z7088,(R u120 Z1223 120),(R u120 Z1223 120)⟩,(R (R Z2611 u118 118) u122 122),Z3833,(R (R Z5344 u90 90) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5353 u90 90) u106 106),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u57 Z1239 57),Z7123,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R Z2635 u52 52),Z3859⟩,⟨⟨(R u71 Z318 71),(R Z5492 u112 112),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u1 Z1668 1),(R Z7742 u28 28),(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R u57 Z2946 57),(R Z4587 u106 106)⟩,⟨⟨Z705,(R (R Z5601 u102 102) u112 112),Z705,Z705⟩,Z1927,Z3372,(R (R (R Z5077 u84 84) u90 90) u102 102)⟩,⟨⟨(R (R (R Z996 u4 4) u28 28) u52 52),(R (R Z5773 u106 106) u112 112),(R (R (R Z996 u4 4) u28 28) u52 52),(R (R (R Z996 u4 4) u28 28) u52 52)⟩,Z2255,Z3637,(R Z5214 u109 109)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5391 u90 90) u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1364 u28 28),(R Z7211 u75 75),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u120 (R u116 Z2709 116) 120),Z3881⟩,⟨⟨(R u7 Z343 7),(R (R (R Z5522 u29 29) u93 93) u106 106),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1726,Z7803,Z1726,Z1726⟩,(R u57 Z3022 57),(R (R Z4799 u29 29) u93 93)⟩,⟨⟨(R Z780 u14 14),(R Z5633 u112 112),(R Z780 u14 14),(R Z780 u14 14)⟩,(R u7 Z1996 7),Z3424,(R (R (R (R Z5107 u29 29) u84 84) u93 93) u109 109)⟩,⟨⟨Z1088,(R Z5852 u112 112),Z1088,Z1088⟩,(R Z2320 u46 46),Z3690,(R (R Z5260 u102 102) u109 109)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5423 u29 29) u93 93) u109 109),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z7464 u80 80),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,(R u62 Z2790 62),(R Z4216 u106 106)⟩,⟨⟨Z450,(R (R (R (R Z5543 u29 29) u93 93) u106 106) u109 109),Z450,Z450⟩,(R Z1791 u43 43),(R u116 Z3117 116),Z4832⟩,⟨⟨Z873,(R Z5689 u112 112),Z873,Z873⟩,(R Z2053 u56 56),Z3501,(R (R (R Z5138 u84 84) u102 102) u106 106)⟩,⟨⟨(R u7 Z1143 7),Z6892,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R (R Z2477 u46 46) u64 64),Z3750,(R Z5292 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5459 u102 102),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1601 u93 93),(R Z7589 u28 28),(R Z1601 u93 93),(R Z1601 u93 93)⟩,Z2865,(R (R Z4400 u29 29) u93 93)⟩,⟨⟨Z553,(R (R (R Z5570 u29 29) u93 93) u112 112),Z553,Z553⟩,(R u68 Z1857 68),(R (R Z3259 u125 125) u128 128),(R Z4877 u109 109)⟩,⟨⟨Z919,(R (R Z5728 u102 102) u109 109),Z919,Z919⟩,(R Z2161 u46 46),Z3568,(R (R Z5174 u84 84) u112 112)⟩,⟨⟨Z1184,(R Z6972 u28 28),Z1184,Z1184⟩,Z2556,Z3787,(R (R (R (R Z5329 u29 29) u90 90) u93 93) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z5363 u90 90) u102 102) u106 106),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u121 Z1276 121),Z7140,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u116 Z2645 116),Z3863⟩,⟨⟨(R u71 Z324 71),Z5502,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u65 Z1692 65),(R Z7747 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 Z2956 121),(R (R Z4752 u84 84) u90 90)⟩,⟨⟨(R u7 Z714 7),(R Z5606 u102 102),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1934,Z3380,(R (R Z5082 u84 84) u90 90)⟩,⟨⟨Z1046,(R Z5782 u106 106),Z1046,Z1046⟩,Z2259,Z3645,(R (R Z5229 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5396 u90 90) u109 109),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1372,(R Z7260 u75 75),Z1372,Z1372⟩,Z2740,Z3885⟩,⟨⟨(R u71 Z364 71),(R (R Z5527 u29 29) u93 93),(R u71 Z364 71),(R u71 Z364 71)⟩,(R (R Z1759 u102 102) u106 106),(R u121 Z3045 121),(R (R Z4814 u29 29) u93 93)⟩,⟨⟨(R u1 Z817 1),(R (R Z5653 u102 102) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u71 Z2012 71),Z3433,(R (R (R Z5113 u29 29) u84 84) u93 93)⟩,⟨⟨Z1105,(R Z6363 u28 28),Z1105,Z1105⟩,Z2409,Z3696,(R Z5266 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5427 u29 29) u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z7502 u28 28),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,Z2838,(R (R Z4284 u90 90) u109 109)⟩,⟨⟨(R Z462 u14 14),(R (R (R Z5547 u29 29) u93 93) u106 106),(R Z462 u14 14),(R Z462 u14 14)⟩,Z1819,(R u62 (R u57 Z3130 57) 62),Z4845⟩,⟨⟨Z880,Z5697,Z880,Z880⟩,(R u120 Z2075 120),Z3509,(R (R Z5146 u84 84) u102 102)⟩,⟨⟨(R u7 Z1149 7),Z6896,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u57 Z2509 57),Z3759,Z5301⟩⟩,⟨⟨⟨Z247,(R (R Z5465 u106 106) u109 109),Z247,Z247⟩,⟨Z1606,(R Z7593 u28 28),Z1606,Z1606⟩,(R u120 (R u116 Z2911 116) 120),(R (R Z4415 u29 29) u93 93)⟩,⟨⟨(R u68 Z586 68),(R (R Z5575 u29 29) u93 93),(R u68 Z586 68),(R u68 Z586 68)⟩,(R u68 Z1862 68),Z3317,Z4889⟩,⟨⟨Z935,(R (R Z5736 u102 102) u112 112),Z935,Z935⟩,(R u107 Z2221 107),Z3574,(R Z5181 u84 84)⟩,⟨⟨Z1203,(R Z6996 u28 28),Z1203,Z1203⟩,(R Z2584 u52 52),Z3805,(R (R (R Z5334 u29 29) u90 90) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5369 u90 90) u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1310 u28 28) u30 30),Z7158,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,Z2658,Z3873⟩,⟨⟨(R u71 Z331 71),(R (R (R Z5511 u29 29) u93 93) u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u65 Z1700 65),(R Z7765 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u121 Z2963 121),(R Z4762 u84 84)⟩,⟨⟨(R u7 Z723 7),(R Z5613 u106 106),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u7 Z1981 7),Z3386,(R (R (R Z5088 u29 29) u84 84) u93 93)⟩,⟨⟨Z1072,(R Z5833 u109 109),Z1072,Z1072⟩,(R Z2264 u43 43),Z3654,(R Z5236 u102 102)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5401 u90 90) u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1390 u75 75),(R Z7404 u80 80),(R Z1390 u75 75),(R Z1390 u75 75)⟩,(R (R Z2766 u118 118) u125 125),(R (R (R Z4136 u29 29) u84 84) u93 93)⟩,⟨⟨(R u1 Z389 1),(R (R (R (R Z5532 u29 29) u93 93) u102 102) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R Z1763 u102 102) u106 106),(R u121 (R u107 Z3056 107) 121),(R (R (R Z4819 u29 29) u93 93) u112 112)⟩,⟨⟨(R u65 Z847 65),(R Z5659 u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u71 Z2019 71),Z3470,(R (R Z5119 u84 84) u109 109)⟩,⟨⟨(R (R Z1126 u94 94) u118 118),(R Z6884 u75 75),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,(R u107 Z2444 107),Z3712,(R Z5272 u106 106)⟩⟩,⟨⟨⟨(R u68 (R Z189 u67 67) 68),(R Z5435 u109 109),(R u68 (R Z189 u67 67) 68),(R u68 (R Z189 u67 67) 68)⟩,⟨Z1584,(R Z7523 u28 28),Z1584,Z1584⟩,(R Z2850 u56 56),(R (R Z4316 u29 29) u93 93)⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R (R Z5560 u29 29) u93 93) u109 109),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,(R (R Z1842 u4 4) u52 52),Z3231,(R (R Z4852 u102 102) u112 112)⟩,⟨⟨Z897,Z5707,Z897,Z897⟩,(R u57 Z2091 57),Z3519,(R (R Z5152 u84 84) u106 106)⟩,⟨⟨(R u71 Z1165 71),(R Z6903 u75 75),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u57 Z2521 57),Z3775,(R (R (R Z5313 u29 29) u90 90) u93 93)⟩⟩,⟨⟨⟨(R Z271 u14 14),(R Z5469 u106 106),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z7633 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u57 Z2938 57),(R Z4473 u106 106)⟩,⟨⟨(R (R Z595 u75 75) u80 80),(R (R Z5586 u29 29) u93 93),(R (R Z595 u75 75) u80 80),(R (R Z595 u75 75) u80 80)⟩,Z1879,Z3322,(R Z5061 u84 84)⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z5746 u102 102),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,(R u107 (R Z2237 u75 75) 107),Z3613,(R Z5196 u90 90)⟩,⟨⟨(R u120 Z1212 120),(R Z7077 u80 80),(R u120 Z1212 120),(R u120 Z1212 120)⟩,(R u116 Z2590 116),Z3824,(R Z5340 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5375 u90 90) u106 106) u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1341,(R Z7203 u75 75),Z1341,Z1341⟩,(R u120 (R u116 Z2697 116) 120),Z3877⟩,⟨⟨(R u7 Z336 7),(R (R Z5516 u29 29) u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1706,Z7777,Z1706,Z1706⟩,(R u62 (R u57 Z2971 57) 62),(R (R (R Z4785 u29 29) u90 90) u93 93)⟩,⟨⟨(R (R Z754 u75 75) u80 80),(R Z5626 u109 109),(R (R Z754 u75 75) u80 80),(R (R Z754 u75 75) u80 80)⟩,(R u7 Z1990 7),Z3413,(R (R (R Z5102 u29 29) u84 84) u93 93)⟩,⟨⟨Z1076,(R Z5839 u112 112),Z1076,Z1076⟩,(R (R Z2294 u106 106) u112 112),Z3672,(R Z5247 u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z5414 u90 90),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1426,(R Z7408 u80 80),Z1426,Z1426⟩,(R u62 Z2777 62),(R Z4184 u84 84)⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5537 u29 29) u93 93) u102 102),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1771,(R (R Z3092 u52 52) u64 64),(R (R Z4824 u29 29) u93 93)⟩,⟨⟨(R u65 Z854 65),(R Z5671 u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,Z2030,Z3488,(R (R Z5128 u84 84) u106 106)⟩,⟨⟨(R u7 Z1132 7),Z6888,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2461,Z3733,(R Z5286 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5452,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1589,Z7563,Z1589,Z1589⟩,(R u120 Z2855 120),(R (R (R Z4383 u29 29) u93 93) u106 106)⟩,⟨⟨(R Z519 u43 43),(R (R (R Z5565 u29 29) u93 93) u109 109),(R Z519 u43 43),(R Z519 u43 43)⟩,(R u116 Z1850 116),Z3254,(R (R Z4860 u106 106) u109 109)⟩,⟨⟨(R Z913 u84 84),(R (R Z5715 u102 102) u106 106),(R Z913 u84 84),(R Z913 u84 84)⟩,Z2145,Z3547,(R (R (R Z5165 u84 84) u109 109) u112 112)⟩,⟨⟨(R u71 Z1172 71),Z6952,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u121 Z2542 121),Z3782,(R Z5322 u90 90)⟩⟩,⟨⟨⟨(R u7 Z303 7),(R Z5486 u109 109),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),Z7708,(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,(R u57 Z2942 57),(R Z4539 u102 102)⟩,⟨⟨(R u78 Z683 78),(R Z5591 u112 112),(R u78 Z683 78),(R u78 Z683 78)⟩,(R (R Z1921 u102 102) u109 109),Z3333,(R Z5071 u84 84)⟩,⟨⟨Z971,(R (R Z5762 u106 106) u109 109),Z971,Z971⟩,(R u107 (R Z2241 u75 75) 107),Z3618,(R (R Z5201 u90 90) u112 112)⟩,⟨⟨(R u120 Z1224 120),Z7090,(R u120 Z1224 120),(R u120 Z1224 120)⟩,Z2613,Z3835,(R (R Z5345 u90 90) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5356 u90 90) u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u57 Z1245 57),(R Z7129 u28 28),(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R Z2637 u52 52),Z3860⟩,⟨⟨(R u71 Z320 71),Z5494,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u1 Z1672 1),(R Z7743 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u57 Z2947 57),(R Z4668 u112 112)⟩,⟨⟨(R u7 Z707 7),(R Z5602 u102 102),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1928,Z3373,(R (R (R Z5078 u84 84) u90 90) u106 106)⟩,⟨⟨Z1023,(R Z5774 u106 106),Z1023,Z1023⟩,Z2256,Z3641,(R (R Z5223 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5392 u90 90) u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1365 u28 28),(R (R Z7217 u28 28) u75 75),(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R u116 (R Z2716 u84 84) 116),Z3882⟩,⟨⟨(R u7 Z344 7),(R (R (R Z5524 u29 29) u93 93) u109 109),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1728,Z7804,Z1728,Z1728⟩,(R u57 Z3029 57),(R Z4803 u106 106)⟩,⟨⟨(R Z782 u14 14),(R Z5636 u112 112),(R Z782 u14 14),(R Z782 u14 14)⟩,(R u7 Z1997 7),Z3425,(R (R (R (R Z5108 u29 29) u84 84) u93 93) u112 112)⟩,⟨⟨(R Z1098 u30 30),Z5855,(R Z1098 u30 30),(R Z1098 u30 30)⟩,Z2321,Z3691,(R (R Z5261 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5424 u29 29) u93 93) u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z7479 u80 80),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R u62 Z2792 62),(R Z4224 u109 109)⟩,⟨⟨Z456,(R (R (R (R Z5544 u29 29) u93 93) u106 106) u112 112),Z456,Z456⟩,(R u107 Z1796 107),(R (R Z3120 u122 122) u128 128),(R Z4838 u102 102)⟩,⟨⟨Z875,(R Z5691 u112 112),Z875,Z875⟩,(R Z2054 u56 56),Z3503,(R (R (R Z5140 u84 84) u102 102) u109 109)⟩,⟨⟨(R u7 Z1145 7),Z6893,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R (R Z2478 u46 46) u64 64),Z3756,(R Z5294 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5460 u102 102),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1602 u93 93),(R Z7590 u28 28),(R Z1602 u93 93),(R Z1602 u93 93)⟩,Z2866,(R (R Z4403 u29 29) u93 93)⟩,⟨⟨Z559,(R (R (R Z5571 u29 29) u93 93) u112 112),Z559,Z559⟩,(R u116 Z1858 116),(R (R Z3260 u125 125) u128 128),(R Z4878 u109 109)⟩,⟨⟨Z922,(R (R Z5730 u102 102) u109 109),Z922,Z922⟩,(R Z2162 u46 46),Z3569,(R (R Z5176 u84 84) u112 112)⟩,⟨⟨Z1193,(R Z6982 u28 28),Z1193,Z1193⟩,Z2560,Z3789,(R (R (R (R Z5330 u29 29) u90 90) u93 93) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z5365 u90 90) u102 102) u109 109),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u121 Z1277 121),Z7146,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u116 Z2646 116),Z3864⟩,⟨⟨(R u71 Z325 71),Z5508,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u65 Z1694 65),(R Z7755 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 Z2957 121),(R (R (R Z4754 u29 29) u84 84) u93 93)⟩,⟨⟨(R u7 Z716 7),(R (R Z5609 u106 106) u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1937,Z3382,(R (R Z5083 u84 84) u90 90)⟩,⟨⟨Z1053,(R Z5788 u106 106),Z1053,Z1053⟩,Z2260,Z3647,(R (R Z5231 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5397 u90 90) u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1378,(R Z7283 u75 75),Z1378,Z1378⟩,Z2741,Z3886⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R (R Z5528 u29 29) u93 93),(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,(R (R Z1760 u102 102) u106 106),(R u121 (R u107 Z3047 107) 121),(R (R (R Z4815 u29 29) u93 93) u102 102)⟩,⟨⟨(R u65 Z840 65),(R (R Z5655 u102 102) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u71 Z2013 71),Z3443,(R (R (R Z5114 u29 29) u84 84) u93 93)⟩,⟨⟨Z1108,(R Z6409 u28 28),Z1108,Z1108⟩,Z2411,Z3707,(R Z5267 u102 102)⟩⟩,⟨⟨⟨(R u68 Z178 68),(R (R Z5429 u29 29) u93 93),(R u68 Z178 68),(R u68 Z178 68)⟩,⟨Z1553,(R Z7512 u28 28),Z1553,Z1553⟩,Z2842,(R Z4292 u90 90)⟩,⟨⟨(R Z463 u14 14),(R (R (R Z5549 u29 29) u93 93) u106 106),(R Z463 u14 14),(R Z463 u14 14)⟩,Z1820,(R u62 Z3181 62),Z4847⟩,⟨⟨Z882,Z5698,Z882,Z882⟩,(R (R Z2078 u102 102) u112 112),Z3510,(R (R Z5147 u84 84) u102 102)⟩,⟨⟨(R u71 Z1158 71),Z6897,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u57 Z2512 57),Z3760,Z5302⟩⟩,⟨⟨⟨(R Z268 u14 14),(R (R Z5466 u106 106) u112 112),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1614,(R Z7594 u28 28),Z1614,Z1614⟩,(R u120 Z2914 120),(R (R Z4416 u29 29) u93 93)⟩,⟨⟨(R u68 Z587 68),(R (R Z5576 u29 29) u93 93),(R u68 Z587 68),(R u68 Z587 68)⟩,(R u116 (R u68 Z1863 68) 116),Z3318,Z4897⟩,⟨⟨Z938,(R Z5739 u102 102),Z938,Z938⟩,(R u107 Z2226 107),Z3575,(R Z5188 u84 84)⟩,⟨⟨(R Z1205 u56 56),(R Z6997 u28 28),(R Z1205 u56 56),(R Z1205 u56 56)⟩,Z2585,Z3806,(R (R (R Z5336 u29 29) u90 90) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5371 u90 90) u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1311 u28 28) u30 30),Z7163,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,Z2665,Z3874⟩,⟨⟨(R u71 Z332 71),(R (R (R Z5513 u29 29) u93 93) u109 109),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u65 Z1701 65),Z7769,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4768 u90 90)⟩,⟨⟨(R u71 Z745 71),(R Z5615 u106 106),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u7 Z1984 7),Z3388,(R (R Z5091 u84 84) u102 102)⟩,⟨⟨(R Z1073 u93 93),(R Z5834 u109 109),(R Z1073 u93 93),(R Z1073 u93 93)⟩,(R u107 Z2276 107),Z3658,(R Z5239 u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z5402 u90 90) u112 112),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1391 u75 75),(R Z7405 u80 80),(R Z1391 u75 75),(R Z1391 u75 75)⟩,(R (R Z2767 u118 118) u125 125),(R Z4143 u84 84)⟩,⟨⟨(R u1 Z392 1),(R (R (R (R Z5534 u29 29) u93 93) u102 102) u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R Z1764 u102 102) u106 106),(R u121 Z3057 121),(R (R Z4820 u29 29) u93 93)⟩,⟨⟨(R u65 Z849 65),(R Z5666 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u71 Z2021 71),Z3471,(R (R Z5120 u84 84) u112 112)⟩,⟨⟨(R (R Z1127 u94 94) u118 118),Z6885,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,(R u107 Z2446 107),Z3713,(R Z5273 u106 106)⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),(R Z5443 u102 102),(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨Z1585,(R Z7524 u28 28),Z1585,Z1585⟩,(R u120 Z2852 120),Z4364⟩,⟨⟨Z514,(R (R (R Z5561 u29 29) u93 93) u109 109),Z514,Z514⟩,(R (R Z1844 u4 4) u52 52),(R Z3232 u64 64),(R Z4853 u102 102)⟩,⟨⟨Z909,(R (R (R Z5709 u102 102) u106 106) u109 109),Z909,Z909⟩,(R u57 Z2093 57),Z3531,(R (R Z5153 u84 84) u106 106)⟩,⟨⟨(R u71 Z1167 71),(R Z6905 u75 75),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u57 Z2522 57),Z3776,(R Z5315 u90 90)⟩⟩,⟨⟨⟨(R u78 Z287 78),(R Z5471 u106 106),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R Z7648 u28 28),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,(R u57 Z2939 57),Z4511⟩,⟨⟨Z599,(R Z5587 u102 102),Z599,Z599⟩,Z1894,Z3323,(R (R Z5063 u84 84) u106 106)⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z5748 u102 102),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,(R u107 (R Z2238 u75 75) 107),Z3614,(R (R Z5197 u90 90) u102 102)⟩,⟨⟨(R u120 Z1217 120),Z7083,(R u120 Z1217 120),(R u120 Z1217 120)⟩,Z2596,Z3825,(R (R Z5341 u90 90) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5377 u90 90) u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1358,(R Z7204 u75 75),Z1358,Z1358⟩,(R u120 (R u116 Z2698 116) 120),Z3878⟩,⟨⟨(R u7 Z337 7),(R (R Z5517 u29 29) u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1712,Z7778,Z1712,Z1712⟩,(R u62 (R u57 Z2972 57) 62),(R (R Z4789 u90 90) u106 106)⟩,⟨⟨Z777,(R Z5627 u109 109),Z777,Z777⟩,(R u7 Z1992 7),Z3415,(R (R (R Z5103 u29 29) u84 84) u93 93)⟩,⟨⟨Z1077,(R Z5842 u112 112),Z1077,Z1077⟩,Z2310,Z3675,Z5254⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5417 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1427,(R (R Z7413 u28 28) u80 80),Z1427,Z1427⟩,(R u62 Z2780 62),(R Z4192 u90 90)⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5538 u29 29) u93 93) u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,(R Z1787 u43 43),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z4825 u29 29) u93 93)⟩,⟨⟨(R u65 Z856 65),(R Z5683 u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,Z2035,Z3491,(R (R Z5131 u84 84) u112 112)⟩,⟨⟨(R u7 Z1135 7),Z6889,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2463,Z3735,(R Z5287 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5454 u102 102) u106 106),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1597,(R Z7568 u28 28),Z1597,Z1597⟩,(R u120 Z2856 120),(R (R (R Z4391 u29 29) u93 93) u109 109)⟩,⟨⟨Z546,(R (R (R Z5566 u29 29) u93 93) u112 112),Z546,Z546⟩,(R u68 Z1851 68),Z3255,(R Z4862 u106 106)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5716 u102 102) u106 106),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,Z2151,Z3563,(R (R Z5167 u84 84) u109 109)⟩,⟨⟨(R u71 Z1174 71),Z6955,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u121 Z2544 121),Z3783,(R Z5325 u90 90)⟩⟩,⟨⟨⟨(R u7 Z309 7),(R Z5488 u112 112),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1659,(R Z7733 u28 28),Z1659,Z1659⟩,(R u57 Z2943 57),(R Z4548 u102 102)⟩,⟨⟨(R u110 (R u78 Z687 78) 110),Z5596,(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,(R (R Z1922 u102 102) u109 109),Z3337,(R Z5072 u84 84)⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R (R Z5766 u106 106) u109 109),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,Z2242,Z3619,(R Z5204 u90 90)⟩,⟨⟨(R u120 Z1228 120),(R Z7097 u28 28),(R u120 Z1228 120),(R u120 Z1228 120)⟩,Z2626,Z3840,(R Z5346 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z5361 u90 90),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u57 Z1250 57),(R Z7130 u28 28),(R u57 Z1250 57),(R u57 Z1250 57)⟩,(R u116 Z2642 116),Z3861⟩,⟨⟨(R u71 Z321 71),Z5495,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u1 Z1674 1),(R Z7744 u28 28),(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u57 Z2948 57),Z4688⟩,⟨⟨(R u7 Z710 7),(R Z5603 u102 102),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1930,Z3375,(R (R (R Z5080 u84 84) u90 90) u109 109)⟩,⟨⟨Z1024,(R Z5775 u106 106),Z1024,Z1024⟩,Z2257,Z3642,(R (R (R Z5224 u29 29) u93 93) u102 102)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5393 u90 90) u109 109),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1366 u28 28),(R Z7227 u75 75),(R Z1366 u28 28),(R Z1366 u28 28)⟩,Z2719,Z3883⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R (R (R Z5525 u29 29) u93 93) u112 112),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨Z1729,Z7808,Z1729,Z1729⟩,(R u57 Z3031 57),(R Z4805 u109 109)⟩,⟨⟨Z783,(R Z5637 u112 112),Z783,Z783⟩,(R u71 Z2007 71),Z3427,(R (R (R Z5109 u29 29) u84 84) u93 93)⟩,⟨⟨(R Z1102 u30 30),Z5856,(R Z1102 u30 30),(R Z1102 u30 30)⟩,Z2401,Z3692,(R Z5262 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5425 u29 29) u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z7491 u28 28),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,Z2825,(R Z4228 u112 112)⟩,⟨⟨Z460,(R (R (R Z5545 u29 29) u93 93) u106 106),Z460,Z460⟩,(R Z1814 u67 67),(R u62 (R u57 Z3125 57) 62),(R Z4839 u106 106)⟩,⟨⟨Z877,(R Z5692 u112 112),Z877,Z877⟩,(R Z2055 u56 56),Z3505,(R (R Z5142 u84 84) u102 102)⟩,⟨⟨(R u7 Z1146 7),Z6894,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R (R Z2480 u46 46) u64 64),Z3757,(R Z5296 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5462 u102 102),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1603 u93 93),(R Z7591 u28 28),(R Z1603 u93 93),(R Z1603 u93 93)⟩,Z2877,(R (R Z4404 u29 29) u93 93)⟩,⟨⟨(R Z569 u28 28),(R (R Z5572 u29 29) u93 93),(R Z569 u28 28),(R Z569 u28 28)⟩,(R u68 Z1859 68),(R (R Z3261 u125 125) u128 128),(R Z4885 u112 112)⟩,⟨⟨Z926,(R (R Z5731 u102 102) u109 109),Z926,Z926⟩,(R u107 Z2216 107),Z3570,(R (R Z5177 u84 84) u112 112)⟩,⟨⟨Z1196,(R Z6993 u28 28),Z1196,Z1196⟩,(R Z2581 u52 52),Z3792,(R (R (R (R Z5332 u29 29) u90 90) u93 93) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z5366 u90 90) u102 102) u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1282 u90 90) u93 93),Z7147,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,(R u116 Z2647 116),Z3866⟩,⟨⟨(R u71 Z326 71),(R (R Z5509 u29 29) u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u65 Z1695 65),(R Z7759 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u121 Z2961 121),(R Z4755 u84 84)⟩,⟨⟨(R u7 Z719 7),(R (R Z5610 u106 106) u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,(R Z1945 u46 46),Z3384,(R (R Z5086 u84 84) u90 90)⟩,⟨⟨Z1056,(R (R Z5822 u109 109) u112 112),Z1056,Z1056⟩,Z2261,Z3649,(R (R Z5233 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5398 u90 90) u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1388 u75 75),(R Z7293 u80 80),(R Z1388 u75 75),(R Z1388 u75 75)⟩,Z2761,Z3997⟩,⟨⟨(R u71 (R u68 Z367 68) 71),(R (R Z5530 u29 29) u93 93),(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,(R Z1761 u102 102),(R u121 Z3048 121),(R (R (R Z4816 u29 29) u93 93) u106 106)⟩,⟨⟨(R u65 Z843 65),(R (R Z5656 u102 102) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u71 Z2016 71),Z3445,(R (R Z5116 u84 84) u102 102)⟩,⟨⟨(R (R Z1124 u94 94) u118 118),(R Z6411 u28 28),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,(R Z2423 u43 43),Z3708,(R (R Z5269 u106 106) u109 109)⟩⟩,⟨⟨⟨(R u68 Z185 68),(R (R Z5430 u29 29) u93 93),(R u68 Z185 68),(R u68 Z185 68)⟩,⟨Z1560,Z7517,Z1560,Z1560⟩,Z2843,(R Z4293 u90 90)⟩,⟨⟨(R u78 Z467 78),(R (R (R Z5550 u29 29) u93 93) u106 106),(R u78 Z467 78),(R u78 Z467 78)⟩,Z1823,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R Z4849 u102 102) u106 106)⟩,⟨⟨Z884,Z5700,Z884,Z884⟩,Z2083,Z3515,(R (R (R Z5149 u84 84) u106 106) u109 109)⟩,⟨⟨(R u71 Z1161 71),Z6898,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u57 Z2515 57),Z3762,Z5308⟩⟩,⟨⟨⟨(R Z269 u14 14),(R Z5467 u106 106),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z7596 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u120 (R u116 Z2923 116) 120),Z4421⟩,⟨⟨Z588,(R (R Z5579 u29 29) u93 93),Z588,Z588⟩,(R u116 (R u68 Z1864 68) 116),Z3319,(R (R (R Z5059 u29 29) u84 84) u93 93)⟩,⟨⟨Z940,(R Z5741 u102 102),Z940,Z940⟩,(R u107 Z2232 107),Z3577,(R Z5192 u84 84)⟩,⟨⟨(R Z1207 u56 56),Z7012,(R Z1207 u56 56),(R Z1207 u56 56)⟩,(R Z2586 u52 52),Z3821,(R (R (R Z5338 u29 29) u90 90) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5372 u90 90) u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1312 u28 28),Z7166,(R Z1312 u28 28),(R Z1312 u28 28)⟩,(R u120 (R u116 Z2693 116) 120),Z3875⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R (R Z5514 u29 29) u93 93) u112 112),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u65 Z1703 65),Z7771,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u62 (R u57 Z2966 57) 62),(R Z4776 u109 109)⟩,⟨⟨(R u71 Z746 71),(R Z5616 u106 106),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u7 Z1986 7),Z3390,(R (R Z5094 u84 84) u109 109)⟩,⟨⟨(R Z1074 u93 93),(R Z5837 u109 109),(R Z1074 u93 93),(R Z1074 u93 93)⟩,(R u107 Z2277 107),Z3661,Z5241⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z5406 u90 90),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1392 u75 75),(R Z7406 u80 80),(R Z1392 u75 75),(R Z1392 u75 75)⟩,(R (R Z2769 u118 118) u125 125),(R Z4168 u84 84)⟩,⟨⟨(R u1 Z396 1),(R (R (R (R Z5535 u29 29) u93 93) u102 102) u112 112),(R u1 Z396 1),(R u1 Z396 1)⟩,Z1765,(R u121 (R u107 Z3060 107) 121),(R (R Z4821 u29 29) u93 93)⟩,⟨⟨(R u65 Z851 65),(R Z5668 u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u71 Z2022 71),Z3472,(R Z5121 u84 84)⟩,⟨⟨(R (R Z1128 u94 94) u118 118),(R Z6886 u80 80),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,(R (R Z2451 u109 109) u112 112),Z3715,(R Z5275 u106 106)⟩⟩,⟨⟨⟨(R (R u68 (R Z191 u67 67) 68) u84 84),(R Z5444 u106 106),(R (R u68 (R Z191 u67 67) 68) u84 84),(R (R u68 (R Z191 u67 67) 68) u84 84)⟩,⟨Z1586,(R Z7527 u28 28),Z1586,Z1586⟩,(R u120 Z2853 120),(R (R (R Z4379 u29 29) u93 93) u102 102)⟩,⟨⟨(R Z515 u43 43),(R (R (R Z5562 u29 29) u93 93) u109 109),(R Z515 u43 43),(R Z515 u43 43)⟩,(R u116 Z1847 116),(R Z3233 u64 64),(R Z4854 u102 102)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5711 u102 102) u106 106),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R u121 (R u107 Z2123 107) 121),Z3534,(R (R Z5155 u84 84) u106 106)⟩,⟨⟨(R u71 Z1169 71),(R Z6906 u75 75),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u121 Z2538 121),Z3778,(R (R Z5316 u90 90) u102 102)⟩⟩,⟨⟨⟨(R u78 Z290 78),(R (R Z5481 u109 109) u112 112),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z7689 u28 28),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,(R u57 Z2940 57),(R (R Z4521 u102 102) u109 109)⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R Z5588 u106 106),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,Z1909,Z3325,(R (R Z5065 u84 84) u109 109)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5749 u102 102),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,(R u107 (R Z2239 u75 75) 107),Z3615,(R (R Z5198 u90 90) u106 106)⟩,⟨⟨Z1222,Z7084,Z1222,Z1222⟩,(R u116 Z2602 116),Z3830,(R (R Z5342 u90 90) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5380 u90 90) u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1362 u28 28),(R Z7208 u75 75),(R Z1362 u28 28),(R Z1362 u28 28)⟩,(R u120 (R u116 Z2703 116) 120),Z3879⟩,⟨⟨(R u7 Z338 7),(R (R Z5519 u29 29) u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1723,Z7787,Z1723,Z1723⟩,(R u57 Z3019 57),(R (R Z4792 u90 90) u112 112)⟩,⟨⟨Z778,(R Z5630 u109 109),Z778,Z778⟩,(R u7 Z1993 7),Z3417,(R (R (R (R Z5104 u29 29) u84 84) u93 93) u102 102)⟩,⟨⟨Z1079,(R Z5845 u112 112),Z1079,Z1079⟩,(R Z2316 u46 46),Z3677,Z5256⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5420 u29 29) u93 93) u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1430,(R (R Z7448 u28 28) u80 80),Z1430,Z1430⟩,(R u62 Z2781 62),Z4196⟩,⟨⟨(R Z436 u75 75),(R (R (R Z5540 u29 29) u93 93) u102 102),(R Z436 u75 75),(R Z436 u75 75)⟩,Z1788,(R (R Z3094 u28 28) u64 64),(R Z4830 u109 109)⟩,⟨⟨Z864,(R Z5685 u109 109),Z864,Z864⟩,Z2041,Z3498,(R Z5132 u84 84)⟩,⟨⟨(R u7 Z1137 7),Z6890,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2472,Z3737,(R Z5288 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5457 u102 102) u112 112),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1598,(R Z7578 u28 28),Z1598,Z1598⟩,(R u120 Z2859 120),(R (R (R Z4392 u29 29) u93 93) u109 109)⟩,⟨⟨Z547,(R (R (R Z5567 u29 29) u93 93) u112 112),Z547,Z547⟩,(R u68 Z1853 68),Z3257,(R Z4864 u106 106)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5726 u102 102) u109 109),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R Z2157 u46 46),Z3564,(R (R Z5170 u84 84) u109 109)⟩,⟨⟨(R u71 Z1175 71),(R Z6961 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u121 Z2550 121),Z3784,(R (R (R Z5327 u29 29) u90 90) u93 93)⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z5489 u112 112),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u1 Z1663 1),(R Z7737 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u57 Z2944 57),(R Z4572 u106 106)⟩,⟨⟨(R u110 (R u78 Z696 78) 110),(R (R Z5598 u102 102) u106 106),(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,(R Z1923 u109 109),Z3339,(R (R (R (R Z5074 u29 29) u84 84) u90 90) u93 93)⟩,⟨⟨(R (R (R Z994 u4 4) u28 28) u52 52),(R (R Z5770 u106 106) u112 112),(R (R (R Z994 u4 4) u28 28) u52 52),(R (R (R Z994 u4 4) u28 28) u52 52)⟩,Z2253,Z3620,(R Z5206 u90 90)⟩,⟨⟨(R Z1229 u84 84),Z7102,(R Z1229 u84 84),(R Z1229 u84 84)⟩,Z2632,Z3854,(R Z5347 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18157 ok18157)
