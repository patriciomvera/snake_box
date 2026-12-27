import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s35426 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457381) (lf 792724800862027814) (lf 90117)) (node (lf 1035927981531652258) (lf 918820090991149084) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 927853687049044106) (lf 12885426234) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7315742821) (lf 138000118644778) (lf 7315742821) (lf 7315742821))) (node (node (lf 1663115) (lf 100064886702120) (lf 1071975470918910040) (lf 1663115)) (node (lf 8781505959783715651750) (lf 1008892085552283676) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 46734814781461) (lf 9150503904843137646664) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056419) (lf 7010429355525432049672) (lf 2056419) (lf 2056419))) (node (node (lf 1220629) (lf 1026930675532202056) (lf 1220629) (lf 1220629)) (node (lf 136352328261814) (lf 14630469672) (lf 136352328261814) (lf 136352328261814)) (node (lf 52232909905947) (lf 125358553464916) (lf 52232909905947) (lf 52232909905947)) (node (lf 3449251) (lf 828743704692031500) (lf 3449251) (lf 3449251))) (node (node (lf 14832345237) (lf 116553870016536) (lf 14832345237) (lf 14832345237)) (node (lf 97926681079912863791333380) (lf 8855446056262632734764) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7181492323) (lf 1130494775330652172) (lf 7181492323) (lf 7181492323)) (node (lf 3522861) (lf 7010555462912068419604) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1204363) (lf 3408241) (lf 1071947978162110502) (lf 1204363)) (node (lf 783720904639398026) (lf 8412490002516081475612) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 130305886871693) (lf 1080987063388209210) (lf 130305886871693) (lf 130305886871693)) (node (lf 1957999) (lf 104465953628222) (lf 1957999) (lf 1957999))) (node (node (lf 7527046286980976582794) (lf 864785695783780396) (lf 972888577166475338) (lf 7527046286980976582794)) (node (lf 106114751766673) (lf 918834384642424872) (lf 106114751766673) (lf 106114751766673)) (node (lf 990909030104334484) (lf 125357748158536) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16712130743) (lf 7231871349203642138632) (lf 16712130743) (lf 16712130743))) (node (node (lf 1237015) (lf 116555346771979) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 819749694074175532) (lf 1564735) (lf 1564735)) (node (lf 6241869901) (lf 126458870415456) (lf 6241869901) (lf 6241869901)) (node (lf 3326221) (lf 828747003226963980) (lf 3326221) (lf 3326221))) (node (node (lf 14966579355) (lf 12214255640) (lf 14966579355) (lf 14966579355)) (node (lf 125907840311429) (lf 918834384642457654) (lf 125907840311429) (lf 125907840311429)) (node (lf 15369789637) (lf 1130507970007253012) (lf 15369789637) (lf 15369789637)) (node (lf 3350935) (lf 693636812966674454) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122437) (lf 3219847) (lf 909828291610361904) (lf 1122437)) (node (lf 11068532865974057410572) (lf 10469457948) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 1695947) (lf 109964048269376) (lf 1695947) (lf 1695947)) (node (lf 131407076245678) (lf 1130534361507938372) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1695883) (lf 918834384642424843) (lf 1695883) (lf 1695883)) (node (lf 12282388627) (lf 954868679756480552) (lf 12282388627) (lf 12282388627)) (node (lf 2023575) (lf 116561923440716) (lf 2023575) (lf 2023575)) (node (lf 1007723) (lf 792708308187611144) (lf 1007723) (lf 1007723))) (node (node (lf 1269787) (lf 1117018061242564708) (lf 1269787) (lf 1269787)) (node (lf 35738356260913) (lf 11543199788) (lf 35738356260913) (lf 35738356260913)) (node (lf 14832803997) (lf 9150666050922397696102) (lf 14832803997) (lf 14832803997)) (node (lf 3293463) (lf 7453277316283856453644) (lf 3293463) (lf 3293463))) (node (node (lf 1335331) (lf 1008918473160097816) (lf 1335331) (lf 1335331)) (node (lf 126457663258818) (lf 7822338321638029361206) (lf 126457663258818) (lf 126457663258818)) (node (lf 62129454243941) (lf 1130494776270176282) (lf 62129454243941) (lf 62129454243941)) (node (lf 3440973) (lf 82470352060438) (lf 3440973) (lf 3440973)))) (node (node (node (lf 79790579942186610048679940) (lf 119856096296984) (lf 1071953475720249392) (lf 79790579942186610048679940)) (node (lf 3154468903) (lf 8043699236229295472668) (lf 3154468903) (lf 3154468903)) (node (lf 101553901350691461298454544) (lf 1026926275271098432) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 132507124990128) (lf 1130534363252768862) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 11879456905) (lf 131948912001035) (lf 11879456905) (lf 11879456905)) (node (lf 105015777091751) (lf 954875276826345512) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101272277) (lf 126457528238156) (lf 15101272277) (lf 15101272277)) (node (lf 140754267504860) (lf 8191237149027105013768) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 1286173) (lf 16643981323) (lf 1286173) (lf 1286173)) (node (lf 1614019) (lf 8043699245025388494892) (lf 1614019) (lf 1614019)) (node (lf 1843297) (lf 1130496974085505032) (lf 1843297) (lf 1843297)) (node (lf 3162407) (lf 972854492306014220) (lf 3162407) (lf 3162407))) (node (node (lf 1417349) (lf 1035953265466703896) (lf 1417349) (lf 1417349)) (node (lf 14564270217) (lf 8486511180285328752694) (lf 14564270217) (lf 14564270217)) (node (lf 66528037642313) (lf 1130507971215212582) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359067) (lf 972878684917268506) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 155655) (lf 3457383) (lf 101166210482214) (lf 155655)) (node (lf 57727649128457) (lf 1026906483658653724) (lf 57727649128457) (lf 57727649128457)) (node (lf 44535388921925) (lf 1008916274136809530) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584194637) (lf 855780694478536752) (lf 7584194637) (lf 7584194637))) (node (node (lf 42334217805837) (lf 109960491499560) (lf 882809987549134910) (lf 42334217805837)) (node (lf 62125695672361) (lf 126454307012636) (lf 62125695672361) (lf 62125695672361)) (node (lf 102762974726246480931749908) (lf 8412670170690432434248) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1859763) (lf 828744803935240200) (lf 1859763) (lf 1859763))) (node (node (lf 10182728842672787832836) (lf 13422362635) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 34638576115739) (lf 15033172008) (lf 34638576115739) (lf 34638576115739)) (node (lf 104576584816600607743361050) (lf 14227947604) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3383707) (lf 666609716033650700) (lf 3383707) (lf 3383707))) (node (node (lf 2080595991) (lf 327704) (lf 2080595991) (lf 2080595991)) (node (lf 125907571876035) (lf 8855464070661142249516) (lf 125907571876035) (lf 125907571876035)) (node (lf 15504007363) (lf 1130507969470382092) (lf 15504007363) (lf 15504007363)) (node (lf 3309873) (lf 972878684514615316) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597587) (lf 3359091) (lf 909828291207708714) (lf 1597587)) (node (lf 1417261) (lf 94568469331996) (lf 1417261) (lf 1417261)) (node (lf 990904631520952460) (lf 15435874362) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 13503521126143666995246) (lf 12349038672) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 647185) (lf 981879286095626284) (lf 130849266532432) (lf 647185)) (node (lf 864788446912544912) (lf 1026920777309929512) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14564352151) (lf 126457259802696) (lf 14564352151) (lf 14564352151)) (node (lf 2039929) (lf 6494019600652427411464) (lf 2039929) (lf 2039929))) (node (node (lf 10256632912558071889926) (lf 14228217940) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 11732417495893935505438) (lf 8412535047308448284716) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 6510321693) (lf 131956428636256) (lf 6510321693) (lf 6510321693)) (node (lf 3260687) (lf 6272640659568023879692) (lf 3260687) (lf 3260687))) (node (node (lf 15100797085) (lf 475160) (lf 15100797085) (lf 15100797085)) (node (lf 8412634141899923931268) (lf 12214288438) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 61029942616103) (lf 1130488178931875862) (lf 61029942616103) (lf 61029942616103)) (node (lf 3473729) (lf 792716004769005590) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13221601413) (lf 3441021) (lf 1071957878195994672) (lf 13221601413)) (node (lf 11611234445) (lf 8412580074508629049372) (lf 11611234445) (lf 11611234445)) (node (lf 1958095) (lf 918839884214009920) (lf 1958095) (lf 1958095)) (node (lf 62129856913457) (lf 138002266128458) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 927837191354318986) (lf 1008906381418037302) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 12349489300) (lf 1035933474257109032) (lf 12349489300) (lf 12349489300)) (node (lf 66526963769429) (lf 119860458373196) (lf 66526963769429) (lf 66526963769429)) (node (lf 1007725) (lf 101164197216264) (lf 1007725) (lf 1007725))) (node (node (lf 50031738740763) (lf 1080990363735162982) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115691389105) (lf 8486367059599694495788) (lf 106115691389105) (lf 106115691389105)) (node (lf 53332690034767) (lf 16643981418) (lf 53332690034767) (lf 53332690034767)) (node (lf 3522841) (lf 909828289194442764) (lf 3522841) (lf 3522841))) (node (node (lf 1368227) (lf 1117004865827602456) (lf 1368227) (lf 1368227)) (node (lf 44535120437257) (lf 8486421108292781178934) (lf 44535120437257) (lf 44535120437257)) (node (lf 66528037642343) (lf 138001058578458) (lf 66528037642343) (lf 66528037642343)) (node (lf 3211601) (lf 828753601236353050) (lf 3211601) (lf 3211601)))) (node (node (node (lf 9664798852) (lf 196619) (lf 104465953521726) (lf 9664798852)) (node (lf 7449468967) (lf 112160655638556) (lf 7449468967) (lf 7449468967)) (node (lf 5704933443) (lf 126456722931776) (lf 5704933443) (lf 5704933443)) (node (lf 1007735) (lf 6124949611188743929864) (lf 1007735) (lf 1007735))) (node (node (lf 1812111379) (lf 1138746) (lf 1812111379) (lf 1812111379)) (node (lf 135802102669479) (lf 1080976068271767592) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711950553) (lf 9150666036628746534988) (lf 16711950553) (lf 16711950553)) (node (lf 17248952545) (lf 909801898499457032) (lf 17248952545) (lf 17248952545))) (node (node (lf 51129237069837) (lf 864776894657298456) (lf 51129237069837) (lf 51129237069837)) (node (lf 1663171) (lf 918828889097732140) (lf 1663171) (lf 1663171)) (node (lf 1585320401457348696) (lf 1130511267736879112) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3326247) (lf 7010438369321756573716) (lf 3326247) (lf 3326247))) (node (node (lf 1368103) (lf 1080990361923141656) (lf 1368103) (lf 1368103)) (node (lf 50032947060803) (lf 1026920777712959542) (lf 50032947060803) (lf 50032947060803)) (node (lf 61030211084331) (lf 1130525563401519142) (lf 61030211084331) (lf 61030211084331)) (node (lf 3277151) (lf 882790194729222170) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 286739) (lf 3457387) (lf 1071957877524906022) (lf 286739)) (node (lf 1333122667527872520) (lf 10469310492) (lf 1333122667527872520) (lf 1333122667527872520)) (node (lf 100344827939109294114947140) (lf 13690830906) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315497005) (lf 972874284387729456) (lf 7315497005) (lf 7315497005))) (node (node (lf 112710479126669) (lf 125353654517800) (lf 909834883848290372) (lf 112710479126669)) (node (lf 91880723694654925561987088) (lf 94561892663336) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 121510330785989) (lf 8412697192288196706376) (lf 121510330785989) (lf 121510330785989)) (node (lf 958565) (lf 6272586614173472079880) (lf 958565) (lf 958565))) (node (node (lf 10537312403) (lf 1026932874555457612) (lf 10537312403) (lf 10537312403)) (node (lf 94905178124558541550600218) (lf 15301640232) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224371956933029675210) (lf 125358956118106) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260681) (lf 8781316788803793485836) (lf 3260681) (lf 3260681))) (node (node (lf 6375596055) (lf 954857684640038936) (lf 6375596055) (lf 6375596055)) (node (lf 117111747322053) (lf 8855473077860397006892) (lf 117111747322053) (lf 117111747322053)) (node (lf 59930162520133) (lf 137998105378828) (lf 59930162520133) (lf 59930162520133)) (node (lf 3359035) (lf 882786896194338836) (lf 3359035) (lf 3359035)))) (node (node (node (lf 872488965) (lf 3375481) (lf 7453340383171314171946) (lf 872488965)) (node (lf 33538124898317) (lf 8264961085922410414108) (lf 33538124898317) (lf 33538124898317)) (node (lf 1062970472097415308) (lf 16643981370) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 13503516619794991923246) (lf 16845832296) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 647215) (lf 1080958477897957420) (lf 647215) (lf 647215)) (node (lf 1080969475564880016) (lf 116553870164008) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1777815) (lf 131954818023496) (lf 1777815) (lf 1777815)) (node (lf 1693419988130267224) (lf 765686708812726280) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 100066162565266) (lf 14630469639) (lf 100066162565266) (lf 100066162565266)) (node (lf 106115691372703) (lf 100067101294636) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101305051) (lf 126459138850916) (lf 15101305051) (lf 15101305051)) (node (lf 3195157) (lf 747674510937079820) (lf 3195157) (lf 3195157))) (node (node (lf 15101075613) (lf 12885426200) (lf 15101075613) (lf 15101075613)) (node (lf 1646787) (lf 7527172402059630149686) (lf 1646787) (lf 1646787)) (node (lf 16040911075) (lf 138001058545686) (lf 16040911075) (lf 16040911075)) (node (lf 3178821) (lf 101165136936982) (lf 3178821) (lf 3178821)))) (node (node (node (lf 73735) (lf 3383707) (lf 882802289357127728) (lf 73735)) (node (lf 15906250925) (lf 105563585773596) (lf 15906250925) (lf 15906250925)) (node (lf 53331750395977) (lf 8855392024062220468288) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129454063665) (lf 7852589136) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5435957261) (lf 1080963975456096310) (lf 5435957261) (lf 5435957261)) (node (lf 34638307581975) (lf 918844280247222312) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426865689) (lf 9150593979034708475980) (lf 66526426865689) (lf 66526426865689)) (node (lf 761917) (lf 1071957875511640072) (lf 761917) (lf 761917))) (node (node (lf 85232590957989897410068490) (lf 131950724382826) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 17248559295) (lf 105564659515436) (lf 17248559295) (lf 17248559295)) (node (lf 12913153249393756454942) (lf 138001460928574) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3277083) (lf 7453340366678639755276) (lf 3277083) (lf 3277083))) (node (node (lf 11476983971) (lf 116555346771992) (lf 11476983971) (lf 11476983971)) (node (lf 57730333810761) (lf 8412670160794827784246) (lf 57730333810761) (lf 57730333810761)) (node (lf 66527500754985) (lf 137999044706330) (lf 66527500754985) (lf 66527500754985)) (node (lf 3391829) (lf 7231889373497756303386) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1138699) (lf 981870490002604060) (lf 972885284000301124) (lf 1138699)) (node (lf 12819243183) (lf 8855392004271011168284) (lf 12819243183) (lf 12819243183)) (node (lf 14295916691) (lf 136352327729216) (lf 14295916691) (lf 14295916691)) (node (lf 1007699) (lf 7231754255613330292744) (lf 1007699) (lf 1007699))) (node (node (lf 12013707411) (lf 981890281211904064) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 1008922871206674472) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136903762026697) (lf 8412697198885266473044) (lf 136903762026697) (lf 136903762026697)) (node (lf 3162371) (lf 972852293282758664) (lf 3162371) (lf 3162371))) (node (node (lf 10478164998020038606860) (lf 1008892084880637976) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 15235375299) (lf 8265096202707324796972) (lf 15235375299) (lf 15235375299)) (node (lf 15101321433) (lf 1130525561388253192) (lf 15101321433) (lf 15101321433)) (node (lf 3522857) (lf 6272640663966070390804) (lf 3522857) (lf 3522857))) (node (node (lf 88859811120685952419553286) (lf 868376) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 99739700883462732043010058) (lf 131953610063926) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030076604459) (lf 1130500274902138922) (lf 61030076604459) (lf 61030076604459)) (node (lf 3408225) (lf 972862188887408666) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 882796793409601574) (lf 1138821)) (node (lf 90068884478223274941366282) (lf 7379472334386467536924) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100344827939109294114897932) (lf 14227767354) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906676941) (lf 96765278486576) (lf 15906676941) (lf 15906676941))) (node (node (lf 112711552966797) (lf 136348770959400) (lf 1071964470836330564) (lf 112711552966797)) (node (lf 91882494649641645356941328) (lf 1026915279751708712) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 121510330671253) (lf 8486529204579442917448) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121147447) (lf 693629114774667272) (lf 8121147447) (lf 8121147447))) (node (node (lf 117108525670533) (lf 13690830859) (lf 117108525670533) (lf 117108525670533)) (node (lf 4094124061) (lf 868392) (lf 4094124061) (lf 4094124061)) (node (lf 9224371956382669815962) (lf 131956025983066) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3195149) (lf 675616915288408076) (lf 3195149) (lf 3195149))) (node (node (lf 1564831) (lf 1116987273641295896) (lf 1564831) (lf 1564831)) (node (lf 117111478853765) (lf 9150666019036560490540) (lf 117111478853765) (lf 117111478853765)) (node (lf 13134604255219359170628) (lf 1130494775867523092) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3522875) (lf 972858890352525332) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630618117) (lf 3473785) (lf 972870984980430890) (lf 4630618117)) (node (lf 11068532865974057410602) (lf 900805692213379100) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 7449747535) (lf 8486403099391829803072) (lf 7449747535) (lf 7449747535)) (node (lf 131957436235950) (lf 1130522266477199422) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1433745) (lf 11543863340) (lf 1433745) (lf 1433745)) (node (lf 1499315) (lf 131948912001064) (lf 1499315) (lf 1499315)) (node (lf 1728663) (lf 8486457149184428113996) (lf 1728663) (lf 1728663)) (node (lf 1153058410315055288) (lf 7010555456314998652936) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 48929945329673) (lf 15033171979) (lf 48929945329673) (lf 48929945329673)) (node (lf 105565935485086) (lf 1035922479140782124) (lf 105565935485086) (lf 105565935485086)) (node (lf 15101305045) (lf 131956697071716) (lf 15101305045) (lf 15101305045)) (node (lf 3162391) (lf 7231889365801174908940) (lf 3162391) (lf 3162391))) (node (node (lf 123158188507292) (lf 1080973869248479256) (lf 123158188507292) (lf 123158188507292)) (node (lf 1892553) (lf 8412616117599299239990) (lf 1892553) (lf 1892553)) (node (lf 135805726941351) (lf 1130522263792844822) (lf 135805726941351) (lf 135805726941351)) (node (lf 3162443) (lf 882787997316579350) (lf 3162443) (lf 3162443)))) (node (node (node (lf 22541666164741) (lf 100064886702104) (lf 96764003221552) (lf 22541666164741)) (node (lf 3288719403) (lf 8265042150715703230492) (lf 3288719403) (lf 3288719403)) (node (lf 53331750363153) (lf 8412724209487914467392) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507192107185) (lf 1130525566756962392) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 9731940489) (lf 112159514787898) (lf 9731940489) (lf 9731940489)) (node (lf 11437512784544503578646) (lf 1035937872303685672) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526426767385) (lf 8855464088253328293964) (lf 66526426767385) (lf 66526426767385)) (node (lf 2056413) (lf 855758702970912776) (lf 2056413) (lf 2056413))) (node (node (lf 8043492070650799079562) (lf 1117024658312331376) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1153027620231119024) (lf 900814490588217388) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 123710025195727) (lf 1130484879457419272) (lf 123710025195727) (lf 123710025195727)) (node (lf 3391773) (lf 909804095912099852) (lf 3391773) (lf 3391773))) (node (node (lf 15235113123) (lf 1026943867054456856) (lf 15235113123) (lf 15235113123)) (node (lf 12101532535098123517960) (lf 116560447045686) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 62129454227497) (lf 1130534358689366042) (lf 62129454227497) (lf 62129454227497)) (node (lf 3539285) (lf 765696606027989018) (lf 3539285) (lf 3539285)))) (node (node (node (lf 614411) (lf 1116978478823964700) (lf 118759604551760) (lf 614411)) (node (lf 16040452267) (lf 8412697168098940895260) (lf 16040452267) (lf 16040452267)) (node (lf 14698569923) (lf 8412634141893413404744) (lf 14698569923) (lf 14698569923)) (node (lf 2056439) (lf 630578721601978376) (lf 2056439) (lf 2056439))) (node (node (lf 14161207443) (lf 918844280247222283) (lf 14161207443) (lf 14161207443)) (node (lf 12953526455) (lf 14227767336) (lf 12953526455) (lf 12953526455)) (node (lf 52233044189259) (lf 123159530176596) (lf 52233044189259) (lf 52233044189259)) (node (lf 3252619) (lf 5682263784414951669772) (lf 3252619) (lf 3252619))) (node (node (lf 14832345243) (lf 10469212184) (lf 14832345243) (lf 14832345243)) (node (lf 55530505183301) (lf 9150539918246993887276) (lf 55530505183301) (lf 55530505183301)) (node (lf 1153045214564942040) (lf 666609718919331852) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3260715) (lf 747678908983590932) (lf 3260715) (lf 3260715))) (node (node (lf 100067236438178) (lf 819740897712603164) (lf 100067236438178) (lf 100067236438178)) (node (lf 113813212455107) (lf 1035933474257109050) (lf 113813212455107) (lf 113813212455107)) (node (lf 109412288167125515646877738) (lf 1130514568553513002) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3514795) (lf 765703203097755686) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 155653) (lf 3506533) (lf 855785095410728998) (lf 155653)) (node (lf 26940786663433) (lf 954848888546983964) (lf 26940786663433) (lf 26940786663433)) (node (lf 981897982156300426) (lf 918844280247222330) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 7315742797) (lf 1130534359763107882) (lf 7315742797) (lf 7315742797))) (node (node (lf 1155085) (lf 3892641803) (lf 122058139566174) (lf 1155085)) (node (lf 1450033) (lf 123155772080156) (lf 1450033) (lf 1450033)) (node (lf 48933972254741) (lf 112163608428616) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056403) (lf 7969660047360073564168) (lf 2056403) (lf 2056403))) (node (node (lf 46730922074131) (lf 109960491778120) (lf 46730922074131) (lf 46730922074131)) (node (lf 34638710399019) (lf 1035951066443415592) (lf 34638710399019) (lf 34638710399019)) (node (lf 52232909840411) (lf 8855473099850629562452) (lf 52232909840411) (lf 52232909840411)) (node (lf 3482023) (lf 7010429357724455305228) (lf 3482023) (lf 3482023))) (node (node (lf 14832345229) (lf 123151745089560) (lf 14832345229) (lf 14832345229)) (node (lf 97926681115943860034904068) (lf 9150593961442522431532) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15504023779) (lf 1130496974353940492) (lf 15504023779) (lf 15504023779)) (node (lf 3178801) (lf 792714905257377812) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1335435) (lf 3441009) (lf 828759099868315690) (lf 1335435)) (node (lf 95669055742090) (lf 774704904928591900) (lf 95669055742090) (lf 95669055742090)) (node (lf 121509793800333) (lf 15033172026) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856929895) (lf 138001461477438) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 7527046286980775231620) (lf 900814488306286603) (lf 118754235842640) (lf 7527046286980775231620)) (node (lf 132504104607917) (lf 954863182198259752) (lf 132504104607917) (lf 132504104607917)) (node (lf 990910679573102740) (lf 1035937872572366920) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 2023655) (lf 747672310303211528) (lf 2023655) (lf 2023655))) (node (node (lf 30238650343447) (lf 116557561544788) (lf 30238650343447) (lf 30238650343447)) (node (lf 35738356244535) (lf 7084369473998944649260) (lf 35738356244535) (lf 35738356244535)) (node (lf 6241869853) (lf 1080987063388291168) (lf 6241869853) (lf 6241869853)) (node (lf 3162383) (lf 7231817308207136849932) (lf 3162383) (lf 3162383))) (node (node (lf 12819095703) (lf 116553870163992) (lf 12819095703) (lf 12819095703)) (node (lf 125908377182341) (lf 981884780365168694) (lf 125908377182341) (lf 125908377182341)) (node (lf 15906676933) (lf 1130514567077117972) (lf 15906676933) (lf 15906676933)) (node (lf 3375425) (lf 828753600967917590) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221568645) (lf 3375485) (lf 101166881570864) (lf 13221568645)) (node (lf 11879686315) (lf 7379562406379015110684) (lf 11879686315) (lf 11879686315)) (node (lf 14966972619) (lf 8265060184905422045248) (lf 14966972619) (lf 14966972619)) (node (lf 1974385) (lf 138002265931850) (lf 1974385) (lf 1974385))) (node (node (lf 1433759) (lf 918834388870463542) (lf 1433759) (lf 1433759)) (node (lf 1515699) (lf 981890277923356712) (lf 1515699) (lf 1515699)) (node (lf 1108007568621060246) (lf 8265123241897275113548) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 1007707) (lf 855785093397463048) (lf 1007707) (lf 1007707))) (node (node (lf 32437539397651) (lf 15301640203) (lf 32437539397651) (lf 32437539397651)) (node (lf 1441187619047702576) (lf 7379562415175108132908) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 14832738461) (lf 131956831289446) (lf 14832738461) (lf 14832738461)) (node (lf 3326231) (lf 792710505600253964) (lf 3326231) (lf 3326231))) (node (node (lf 2886000675) (lf 1026932871938015256) (lf 2886000675) (lf 2886000675)) (node (lf 1646665) (lf 8043699250522946633782) (lf 1646665) (lf 1646665)) (node (lf 66527500755045) (lf 765696606900404250) (lf 66527500755045) (lf 66527500755045)) (node (lf 3457357) (lf 972859989864153110) (lf 3457357) (lf 3457357)))) (node (node (node (lf 79791760533807327459983364) (lf 123154631229464) (lf 882809992917844030) (lf 79791760533807327459983364)) (node (lf 4228243499) (lf 8265060165114212745244) (lf 4228243499) (lf 4228243499)) (node (lf 101553901350691461164236816) (lf 8855464081656258527296) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1153054011731837104) (lf 138004682096744) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1450129) (lf 131950724382778) (lf 1450129) (lf 1450129)) (node (lf 105015777091735) (lf 981896874993221672) (lf 105015777091735) (lf 105015777091735)) (node (lf 14564368585) (lf 1080976068272013388) (lf 14564368585) (lf 14564368585)) (node (lf 17249018097) (lf 882780300735184904) (lf 17249018097) (lf 17249018097))) (node (node (lf 15944730714125) (lf 16644137080) (lf 15944730714125) (lf 15944730714125)) (node (lf 13624713411) (lf 8265060173910305767468) (lf 13624713411) (lf 13624713411)) (node (lf 53332690018385) (lf 1130500272620437512) (lf 53332690018385) (lf 53332690018385)) (node (lf 3227943) (lf 5682272796012252938260) (lf 3227943) (lf 3227943))) (node (node (lf 1876141) (lf 125351439925272) (lf 1876141) (lf 1876141)) (node (lf 119310502109321) (lf 8855446061760190873654) (lf 119310502109321) (lf 119310502109321)) (node (lf 66528037642281) (lf 1130514568285077542) (lf 66528037642281) (lf 66528037642281)) (node (lf 3391835) (lf 101165405372442) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 286727) (lf 3359083) (lf 972878685722574886) (lf 286727)) (node (lf 1333122667527872550) (lf 1035913683047612444) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 44535388921869) (lf 13422362682) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584194605) (lf 1130507971886301232) (lf 7584194605) (lf 7584194605))) (node (node (lf 80999653353768227677749252) (lf 112159514787880) (lf 104460584615998) (lf 80999653353768227677749252)) (node (lf 62126769446957) (lf 10469851164) (lf 62126769446957) (lf 62126769446957)) (node (lf 102762974726248130400518164) (lf 954873079279550536) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1728691) (lf 675614716265152520) (lf 1728691) (lf 1728691))) (node (node (lf 83418980732527781374738436) (lf 954875280517398604) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 34638576050203) (lf 1035953265466703912) (lf 34638576050203) (lf 34638576050203)) (node (lf 121510733373595) (lf 131955623329876) (lf 121510733373595) (lf 121510733373595)) (node (lf 3178761) (lf 7969660049559096819724) (lf 3178761) (lf 3178761))) (node (node (lf 4228112411) (lf 864785690750451736) (lf 4228112411) (lf 4228112411)) (node (lf 117111747289283) (lf 9150611975841031946284) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504007331) (lf 1130514566540247052) (lf 15504007331) (lf 15504007331)) (node (lf 3359031) (lf 7969849205141493235732) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597603) (lf 3391859) (lf 101166478917674) (lf 1597603)) (node (lf 33538393350187) (lf 819740897981153308) (lf 33538393350187) (lf 33538393350187)) (node (lf 1062962225558880396) (lf 131948912394298) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 110620845065368920025317422) (lf 16845832272) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 253963) (lf 94565113888779) (lf 1071975465952804952) (lf 253963)) (node (lf 1080969475564880044) (lf 100062672109608) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1827033) (lf 1117002666804592712) (lf 1827033) (lf 1827033)) (node (lf 13872496543863466164312) (lf 828755799051681800) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10256632915856673923078) (lf 1008926172627337306) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 11732417495893667069982) (lf 819749697295401004) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 6241820749) (lf 136354475212896) (lf 6241820749) (lf 6241820749)) (node (lf 3293455) (lf 6494001588452941152268) (lf 3293455) (lf 3293455))) (node (node (lf 15101075615) (lf 918839882200645656) (lf 15101075615) (lf 15101075615)) (node (lf 8412670170696942895236) (lf 7379562420672666271798) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61029808365607) (lf 1130494776001740822) (lf 61029808365607) (lf 61029808365607)) (node (lf 3506497) (lf 882806692101259286) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1220741) (lf 3473789) (lf 855780691592855600) (lf 1220741)) (node (lf 15906218155) (lf 864776897476165660) (lf 15906218155) (lf 15906218155)) (node (lf 16040845519) (lf 8855355995265201438784) (lf 16040845519) (lf 16040845519)) (node (lf 62129856716849) (lf 1130534361910591562) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1187857) (lf 1026920779927552054) (lf 1187857) (lf 1187857)) (node (lf 1499191) (lf 1080969471201902632) (lf 1499191) (lf 1499191)) (node (lf 53332287332377) (lf 8412724216084984234060) (lf 53332287332377) (lf 53332287332377)) (node (lf 1007677) (lf 972878683709308936) (lf 1007677) (lf 1007677))) (node (node (lf 85231410240267290920763402) (lf 15435874315) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953575609) (lf 864785693569187884) (lf 12953575609) (lf 12953575609)) (node (lf 53332690034719) (lf 136355548954736) (lf 53332690034719) (lf 53332690034719)) (node (lf 3162395) (lf 101164465651724) (lf 3162395) (lf 3162395))) (node (node (lf 1400995) (lf 13690830872) (lf 1400995) (lf 1400995)) (node (lf 57730333745221) (lf 9150503894947532996662) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129454243913) (lf 1130507970409906202) (lf 62129454243913) (lf 62129454243913)) (node (lf 3244369) (lf 6494019610548032061466) (lf 3244369) (lf 3244369)))) (node (node (node (lf 109960827576452) (lf 85771235426332) (lf 1071961177267748926) (lf 109960827576452)) (node (lf 7449600047) (lf 8043735265026314502172) (lf 7449600047) (lf 7449600047)) (node (lf 1745107) (lf 12885770304) (lf 1745107) (lf 1745107)) (node (lf 974947) (lf 6272523563778688778248) (lf 974947) (lf 974947))) (node (node (lf 1812127763) (lf 900825483422728203) (lf 1812127763) (lf 1812127763)) (node (lf 105015642841239) (lf 1117004865827602472) (lf 105015642841239) (lf 105015642841239)) (node (lf 16711885001) (lf 131955086458956) (lf 16711885001) (lf 16711885001)) (node (lf 17248952513) (lf 972852292208951304) (lf 17248952513) (lf 17248952513))) (node (node (lf 33537050976269) (lf 918820090991050776) (lf 33537050976269) (lf 33537050976269)) (node (lf 1728707) (lf 8855355984270085161004) (lf 1728707) (lf 1728707)) (node (lf 1585320401457348688) (lf 1130514566271811592) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3408169) (lf 675621314945531924) (lf 3408169) (lf 3408169))) (node (node (lf 56628540153895) (lf 15435874328) (lf 56628540153895) (lf 56628540153895)) (node (lf 58829979623499) (lf 125356540198966) (lf 58829979623499) (lf 58829979623499)) (node (lf 59930564976683) (lf 91267720347686) (lf 59930564976683) (lf 59930564976683)) (node (lf 3318163) (lf 882790196339834906) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548883) (lf 3506539) (lf 855775195645329446) (lf 548883)) (node (lf 1400875) (lf 6715389547731715719196) (lf 1400875) (lf 1400875)) (node (lf 100344237589254090412032012) (lf 1008922871206674490) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16175177957) (lf 972874284790382640) (lf 16175177957) (lf 16175177957))) (node (node (lf 112711552868493) (lf 126453166161960) (lf 972885277557784644) (lf 112711552868493)) (node (lf 91882494582086001678942224) (lf 864785690750451752) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 121510599237829) (lf 119860189937736) (lf 121510599237829) (lf 121510599237829)) (node (lf 958549) (lf 828747002958528520) (lf 958549) (lf 958549))) (node (node (lf 117108525670547) (lf 112157300195339) (lf 117108525670547) (lf 117108525670547)) (node (lf 94905178115550791936065562) (lf 1080990361923141672) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9224371956933029675162) (lf 126458467762266) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293449) (lf 6272568601973985820684) (lf 3293449) (lf 3293449))) (node (node (lf 6375858207) (lf 1008900880973791256) (lf 6375858207) (lf 6375858207)) (node (lf 125907840344261) (lf 126455380754476) (lf 125907840344261) (lf 125907840344261)) (node (lf 59930430971973) (lf 1130534357749841932) (lf 59930430971973) (lf 59930430971973)) (node (lf 3391803) (lf 7969876226739257507860) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1409359877) (lf 3408249) (lf 882798992432857130) (lf 1409359877)) (node (lf 59926403964941) (lf 8412535038512355262492) (lf 59926403964941) (lf 59926403964941)) (node (lf 1695823) (lf 7527172407557188288576) (lf 1695823) (lf 1695823)) (node (lf 132507192058063) (lf 138004682702958) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 81605370723245044590002182) (lf 1116987274916986924) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1080969475564863632) (lf 119852807700520) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 16577667223) (lf 136352864600136) (lf 16577667223) (lf 16577667223)) (node (lf 141303956054201) (lf 765686710423339016) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 13745439023113) (lf 14630469643) (lf 13745439023113) (lf 13745439023113)) (node (lf 864796144030826654) (lf 864785690750566444) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 14832853205) (lf 1080989262411546724) (lf 14832853205) (lf 14832853205)) (node (lf 3227925) (lf 6494019602851450667020) (lf 3227925) (lf 3227925))) (node (node (lf 15101075601) (lf 918844280247222296) (lf 15101075601) (lf 15101075601)) (node (lf 15503794371) (lf 7822320307239519846454) (lf 15503794371) (lf 15503794371)) (node (lf 131407143526567) (lf 1130507970141470742) (lf 131407143526567) (lf 131407143526567)) (node (lf 3195205) (lf 7453367393773962166294) (lf 3195205) (lf 3195205)))) (node (node (node (lf 188423) (lf 85771235328024) (lf 7969876242132420296752) (lf 188423)) (node (lf 15906218125) (lf 7527172387765978988572) (lf 15906218125) (lf 15906218125)) (node (lf 62127843418185) (lf 116561118134336) (lf 62127843418185) (lf 62127843418185)) (node (lf 13577312605488510992464) (lf 8255242320) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3288473609) (lf 12214255627) (lf 3288473609) (lf 3288473609)) (node (lf 65425170161703) (lf 954873077803057192) (lf 65425170161703) (lf 65425170161703)) (node (lf 66526963769417) (lf 123158993305676) (lf 66526963769417) (lf 66526963769417)) (node (lf 14020074998952721350716) (lf 7231979435594699227144) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 87421711769747) (lf 136348770959466) (lf 87421711769747) (lf 87421711769747)) (node (lf 12953526449) (lf 7527172396562072010796) (lf 12953526449) (lf 12953526449)) (node (lf 1576312652513787934) (lf 138002266234954) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3293467) (lf 7453367388276404027404) (lf 3293467) (lf 3293467))) (node (node (lf 12013854883) (lf 14227767320) (lf 12013854883) (lf 12013854883)) (node (lf 48933703852041) (lf 8486457137089800208438) (lf 48933703852041) (lf 48933703852041)) (node (lf 57731273269289) (lf 1130522264061280282) (lf 57731273269289) (lf 57731273269289)) (node (lf 3424597) (lf 765696604417376282) (lf 3424597) (lf 3424597)))) (node (node (node (lf 106507) (lf 1026906486276390940) (lf 107764488405060) (lf 106507)) (node (lf 16040468655) (lf 9150539909450900865052) (lf 16040468655) (lf 16040468655)) (node (lf 1794259) (lf 7822338331533634011208) (lf 1794259) (lf 1794259)) (node (lf 811091) (lf 7453115184498247565320) (lf 811091) (lf 811091))) (node (node (lf 14161191059) (lf 1026926277485690944) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925142) (lf 1026937269984591912) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136904298930377) (lf 119860995244116) (lf 136904298930377) (lf 136904298930377)) (node (lf 3187075) (lf 999873891047030792) (lf 3187075) (lf 3187075))) (node (node (lf 10478164998020038557708) (lf 1026906483658555416) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 1613893) (lf 8412670155297269645356) (lf 1613893) (lf 1613893)) (node (lf 17248821471) (lf 137997836943368) (lf 17248821471) (lf 17248821471)) (node (lf 3162411) (lf 6494001592850987663380) (lf 3162411) (lf 3162411))) (node (node (lf 88859811120685952352403462) (lf 16107044888) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99740291179273090748661770) (lf 136351656640566) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 58830516477995) (lf 138001058709546) (lf 58830516477995) (lf 58830516477995)) (node (lf 3440993) (lf 828755801064947750) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1204357) (lf 3309935) (lf 972868784883367974) (lf 1204357)) (node (lf 90068884532267570048622602) (lf 7527046286976412385308) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 130305886871749) (lf 119853881704506) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906676909) (lf 138000521297968) (lf 15906676909) (lf 15906676909))) (node (node (lf 6346382602072256233604) (lf 327691) (lf 972885278631592004) (lf 6346382602072256233604)) (node (lf 106114751783085) (lf 1116987273641295912) (lf 106114751783085) (lf 106114751783085)) (node (lf 990910679573217476) (lf 1026930673317609544) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 7986798647) (lf 693629116385280008) (lf 7986798647) (lf 7986798647))) (node (node (lf 14295474325) (lf 13691347020) (lf 14295474325) (lf 14295474325)) (node (lf 4362575917) (lf 1117024657037197352) (lf 4362575917) (lf 4362575917)) (node (lf 1810525) (lf 136354072559706) (lf 1810525) (lf 1810525)) (node (lf 3244301) (lf 675616916899020812) (lf 3244301) (lf 3244301))) (node (node (lf 1826975) (lf 11543085080) (lf 1826975) (lf 1826975)) (node (lf 125907571875973) (lf 131952938975276) (lf 125907571875973) (lf 125907571875973)) (node (lf 13134604257418382426180) (lf 1130496974890811412) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3244351) (lf 999880488116797460) (lf 3244351) (lf 3244351)))) (node (node (node (lf 4630683653) (lf 3506553) (lf 1071950177185366058) (lf 4630683653)) (node (lf 11068532859376786292748) (lf 1026906483658801180) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 6375989323) (lf 900825485704495168) (lf 6375989323) (lf 6375989323)) (node (lf 1080995317645164718) (lf 1130525565012131902) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1695889) (lf 100059450884103) (lf 1695889) (lf 1695889)) (node (lf 1466531) (lf 136347495383080) (lf 1466531) (lf 1466531)) (node (lf 2023647) (lf 954875278302806092) (lf 2023647) (lf 2023647)) (node (lf 136905708208312) (lf 7231916385199915925512) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 1261056275853262868) (lf 1035953267949748324) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 864796144030826654) (lf 94565114003500) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101305037) (lf 136354743648356) (lf 15101305037) (lf 15101305037)) (node (lf 3211543) (lf 7453250294686092181516) (lf 3211543) (lf 3211543))) (node (node (lf 1008911880251736208) (lf 1117002666804314136) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 1695939) (lf 900819988146356278) (lf 1695939) (lf 1695939)) (node (lf 16040911015) (lf 1130525562327777302) (lf 16040911015) (lf 16040911015)) (node (lf 3195211) (lf 909809593470238742) (lf 3195211) (lf 3195211)))) (node (node (node (lf 22541666230281) (lf 105562444922904) (lf 972874283515314224) (lf 22541666230281)) (node (lf 3288719399) (lf 9150485866255372320796) (lf 3288719399) (lf 3288719399)) (node (lf 101553310987325458780586000) (lf 8486511185782886891584) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 141303419363505) (lf 138003205652568) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1187981) (lf 119856096297018) (lf 1187981) (lf 1187981)) (node (lf 11437512780695877238806) (lf 1080973869248479272) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12691792317210304249880) (lf 9150611993433217990732) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 2105581) (lf 7453367386077380771848) (lf 2105581) (lf 2105581))) (node (node (lf 981871590655615114) (lf 16107044871) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1597507) (lf 8855337969871575646252) (lf 1597507) (lf 1597507)) (node (lf 15101321423) (lf 1130485978969063432) (lf 15101321423) (lf 15101321423)) (node (lf 3440925) (lf 7969903243938975268876) (lf 3440925) (lf 3440925))) (node (node (lf 1417379) (lf 1035951066443415576) (lf 1417379) (lf 1417379)) (node (lf 99135754527527676485861384) (lf 8412697182392592056374) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66527500738633) (lf 1130496976098770982) (lf 66527500738633) (lf 66527500738633)) (node (lf 3178841) (lf 828759098794573850) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1155211) (lf 10469212171) (lf 12348883024) (lf 1155211)) (node (lf 12819226791) (lf 981870487788011548) (lf 12819226791) (lf 12819226791)) (node (lf 14698569875) (lf 8486421118188385828936) (lf 14698569875) (lf 14698569875)) (node (lf 2023651) (lf 6124985639985762959368) (lf 2023651) (lf 2023651))) (node (node (lf 12013756563) (lf 918844284475113544) (lf 12013756563) (lf 12013756563)) (node (lf 16711622839) (lf 1008926169741606952) (lf 16711622839) (lf 16711622839)) (node (lf 52233044189211) (lf 8486529211176512684116) (lf 52233044189211) (lf 52233044189211)) (node (lf 3260675) (lf 6124985642184786214924) (lf 3260675) (lf 3260675))) (node (node (lf 86322065875085) (lf 94560953106456) (lf 86322065875085) (lf 86322065875085)) (node (lf 55531042054213) (lf 116559775957036) (lf 55531042054213) (lf 55531042054213)) (node (lf 1859683) (lf 1130484879725854732) (lf 1859683) (lf 1859683)) (node (lf 3309867) (lf 6494019607249497178132) (lf 3309867) (lf 3309867))) (node (node (lf 126455515504802) (lf 85765799608348) (lf 126455515504802) (lf 126455515504802)) (node (lf 120410416455883) (lf 105560230330426) (lf 120410416455883) (lf 120410416455883)) (node (lf 109412288176132714901618730) (lf 138000118448170) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3375461) (lf 828759099599880230) (lf 3375461) (lf 3375461)))))) (node (node (node (node (node (lf 286725) (lf 3539301) (lf 882806693175001126) (lf 286725)) (node (lf 57727649128487) (lf 981870486713860124) (lf 57727649128487) (lf 57727649128487)) (node (lf 981897982089117834) (lf 954873077803057210) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7315742765) (lf 138001058758704) (lf 7315742765) (lf 7315742765))) (node (node (lf 24740152582149) (lf 9328607272) (lf 130854232637544) (lf 24740152582149)) (node (lf 35737416622121) (lf 125354795368476) (lf 35737416622121) (lf 35737416622121)) (node (lf 102762974726248130400632900) (lf 8043735289215570313288) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2056371) (lf 666607518621007880) (lf 2056371) (lf 2056371))) (node (node (lf 46731190542357) (lf 1080973871060746312) (lf 46731190542357) (lf 46731190542357)) (node (lf 34638710399003) (lf 1080987063388209192) (lf 34638710399003) (lf 34638710399003)) (node (lf 50033349713947) (lf 126458065109076) (lf 50033349713947) (lf 50033349713947)) (node (lf 3514795) (lf 7231790286609372577804) (lf 3514795) (lf 3514795))) (node (node (lf 990878240020267148) (lf 7113867288) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 112713432342723) (lf 123156845821996) (lf 112713432342723) (lf 112713432342723)) (node (lf 15369789635) (lf 1130500272888872972) (lf 15369789635) (lf 15369789635)) (node (lf 3211569) (lf 882806691967041556) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1597579) (lf 3457393) (lf 7010555475006696325162) (lf 1597579)) (node (lf 94569476931722) (lf 8855211860285916020764) (lf 94569476931722) (lf 94569476931722)) (node (lf 130305886822541) (lf 125351439925306) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856929871) (lf 138002266783818) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 139275) (lf 954857688331354156) (lf 1071975465952673872) (lf 139275)) (node (lf 132503030833297) (lf 981884780365135912) (lf 132503030833297) (lf 132503030833297)) (node (lf 14967054547) (lf 8855473093253559795784) (lf 14967054547) (lf 14967054547)) (node (lf 16577781943) (lf 7969741112153366380552) (lf 16577781943) (lf 16577781943))) (node (node (lf 84022336846697872777953286) (lf 1080980468130512980) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 35738356244511) (lf 7379517379178834346028) (lf 35738356244511) (lf 35738356244511)) (node (lf 6510321749) (lf 15033253984) (lf 6510321749) (lf 6510321749)) (node (lf 3211535) (lf 7453178237092054122508) (lf 3211535) (lf 3211535))) (node (node (lf 14966841503) (lf 123151745237016) (lf 14966841503) (lf 14966841503)) (node (lf 8412670172896167502018) (lf 100062672142390) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 129757741859012) (lf 137998642053140) (lf 129757741859012) (lf 129757741859012)) (node (lf 3408193) (lf 747680008495218710) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10000375941) (lf 3391869) (lf 972878686393663536) (lf 10000375941)) (node (lf 97318390292621) (lf 8043645193033766928412) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040714443) (lf 8412634137495366893632) (lf 16040714443) (lf 16040714443)) (node (lf 62129856946225) (lf 1130522267282505802) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1695903) (lf 954863185889493046) (lf 1695903) (lf 1695903)) (node (lf 1466517) (lf 1008911876090232872) (lf 1466517) (lf 1466517)) (node (lf 1777753) (lf 8412697194487219961932) (lf 1777753) (lf 1777753)) (node (lf 1007675) (lf 882806691161735176) (lf 1007675) (lf 1007675))) (node (node (lf 50029725442067) (lf 15301959780) (lf 50029725442067) (lf 50029725442067)) (node (lf 175926223028284) (lf 8265006130714777223212) (lf 175926223028284) (lf 175926223028284)) (node (lf 8265136760400524181660) (lf 136354877866086) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3408153) (lf 792710507210866700) (lf 3408153) (lf 3408153))) (node (node (lf 3422871587) (lf 1035940071326973976) (lf 3422871587) (lf 3422871587)) (node (lf 48933703852101) (lf 8265060179407863906358) (lf 48933703852101) (lf 48933703852101)) (node (lf 57731273498697) (lf 1130496975293464602) (lf 57731273498697) (lf 57731273498697)) (node (lf 3490125) (lf 999881587628425238) (lf 3490125) (lf 3490125)))) (node (node (node (lf 79791760605864921497911300) (lf 9329000472) (lf 104465953325118) (lf 79791760605864921497911300)) (node (lf 7449468971) (lf 8412634117704157593628) (lf 7449468971) (lf 7449468971)) (node (lf 1728595) (lf 125357211287616) (lf 1728595) (lf 1728595)) (node (lf 140753663541424) (lf 5460866824533992112136) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 1204243) (lf 136348770959418) (lf 1204243) (lf 1204243)) (node (lf 135802505339063) (lf 1008918473160097832) (lf 135802505339063) (lf 135802505339063)) (node (lf 16711885013) (lf 1117004865827848268) (lf 16711885013) (lf 16711885013)) (node (lf 17249018081) (lf 8781532959386884407304) (lf 17249018081) (lf 17249018081))) (node (node (lf 51129237069845) (lf 774704900767711256) (lf 51129237069845) (lf 51129237069845)) (node (lf 14161584323) (lf 8412634126500250615852) (lf 14161584323) (lf 14161584323)) (node (lf 53332555800657) (lf 138001058430984) (lf 53332555800657) (lf 53332555800657)) (node (lf 3260711) (lf 6272568606372032331796) (lf 3260711) (lf 3260711))) (node (node (lf 1876101) (lf 1080989262411497496) (lf 1876101) (lf 1876101)) (node (lf 118760746287240) (lf 9150593966940080570422) (lf 118760746287240) (lf 118760746287240)) (node (lf 62129453998121) (lf 137999850012710) (lf 62129453998121) (lf 62129453998121)) (node (lf 3490139) (lf 7453340374375221149722) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 155659) (lf 3391851) (lf 999900283486847014) (lf 155659)) (node (lf 1333122667058085896) (lf 1080949679992406044) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 42336231399437) (lf 981896874993221690) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315693645) (lf 1130514568956166192) (lf 7315693645) (lf 7315693645))) (node (node (lf 81000833945388945089052676) (lf 116557561364520) (lf 972881980096708670) (lf 81000833945388945089052676)) (node (lf 35737416572945) (lf 136349911810076) (lf 35737416572945) (lf 35737416572945)) (node (lf 121510599237843) (lf 9150539933640156676168) (lf 121510599237843) (lf 121510599237843)) (node (lf 1126035161941164210) (lf 7969669054559328321544) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 10182981044251920580612) (lf 981896878281670732) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 94905178124558541550665770) (lf 1080989262411497512) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 122610245066955) (lf 136353669906516) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211529) (lf 8191020978444014092300) (lf 3211529) (lf 3211529))) (node (node (lf 6375596059) (lf 900814488306286616) (lf 6375596059) (lf 6375596059)) (node (lf 125907840311491) (lf 125355869110316) (lf 125907840311491) (lf 125907840311491)) (node (lf 1035953273856082082) (lf 137998105182220) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3408183) (lf 855765300040679444) (lf 3408183) (lf 3408183)))) (node (node (node (lf 873787397950750852) (lf 3424627) (lf 972878685991010346) (lf 873787397950750852)) (node (lf 26941055131661) (lf 7379517370382741323804) (lf 26941055131661) (lf 26941055131661)) (node (lf 1062970472097464460) (lf 868410) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 13503521126143666798638) (lf 138003206307928) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 385055) (lf 94567328989228) (lf 385055) (lf 385055)) (node (lf 1080961229026328720) (lf 12214255656) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 16577716441) (lf 13422641224) (lf 16577716441) (lf 16577716441)) (node (lf 1693419988264583272) (lf 7010528434717234380808) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10256632915856606773254) (lf 119856096428122) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11732412989545260630046) (lf 8855256905078282829868) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6241820701) (lf 8855473108646722584676) (lf 6241820701) (lf 6241820701)) (node (lf 3326223) (lf 828753600296828940) (lf 3326223) (lf 3326223))) (node (node (lf 12953297041) (lf 1026926274868150296) (lf 12953297041) (lf 12953297041)) (node (lf 8412670172895966150788) (lf 8265006136212335362102) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 65428391780391) (lf 1130496975025029142) (lf 65428391780391) (lf 65428391780391)) (node (lf 3522881) (lf 101165136740374) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221666949) (lf 3506557) (lf 7969849220534656024624) (lf 13221666949)) (node (lf 130303739125901) (lf 8855301932278463594524) (lf 130303739125901) (lf 130303739125901)) (node (lf 53331750412365) (lf 9150503900445091135552) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129722695761) (lf 138003205521488) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1140957193) (lf 100064887128118) (lf 1140957193) (lf 1140957193)) (node (lf 34638307680295) (lf 1116998268757737512) (lf 34638307680295) (lf 34638307680295)) (node (lf 66526426865737) (lf 8486511192379956658252) (lf 66526426865737) (lf 66526426865737)) (node (lf 893021) (lf 999900281473581064) (lf 893021) (lf 893021))) (node (node (lf 85232590831888008332066826) (lf 15436177510) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 141300197744825) (lf 8855301941074556616748) (lf 141300197744825) (lf 141300197744825)) (node (lf 1576312652513886286) (lf 137998776573974) (lf 1576312652513886286) (lf 1576312652513886286)) (node (lf 3195163) (lf 972878683977744396) (lf 3195163) (lf 3195163))) (node (node (lf 1466531) (lf 1026937269984591896) (lf 1466531) (lf 1466531)) (node (lf 48933166948361) (lf 112162400469046) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129454243881) (lf 1130511268944838682) (lf 62129454243881) (lf 62129454243881)) (node (lf 3342673) (lf 828755800259641370) (lf 3342673) (lf 3342673)))) (node (node (node (lf 109960827576452) (lf 819740903416971292) (lf 909834889216999492) (lf 109960827576452)) (node (lf 11879702699) (lf 8265096193911231774748) (lf 11879702699) (lf 11879702699)) (node (lf 14698586323) (lf 9150666030031676768320) (lf 14698586323) (lf 14698586323)) (node (lf 974931) (lf 6493884492663606050824) (lf 974931) (lf 974931))) (node (node (lf 10134659219) (lf 900825487919087680) (lf 10134659219) (lf 10134659219)) (node (lf 105015642742935) (lf 13690830888) (lf 105015642742935) (lf 105015642742935)) (node (lf 123709622493385) (lf 136353133035596) (lf 123709622493385) (lf 123709622493385)) (node (lf 17248821441) (lf 999873890375827464) (lf 17248821441) (lf 17248821441))) (node (node (lf 51129237020685) (lf 954848888546885656) (lf 51129237020685) (lf 51129237020685)) (node (lf 1859779) (lf 9150503889449974857772) (lf 1859779) (lf 1859779)) (node (lf 1585320401323098192) (lf 137997836746760) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3424553) (lf 6272586620770541846548) (lf 3424553) (lf 3424553))) (node (node (lf 88858040197222780681601030) (lf 131948912394264) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 58829979639883) (lf 126456051843126) (lf 58829979639883) (lf 58829979639883)) (node (lf 61030076801099) (lf 137999850209318) (lf 61030076801099) (lf 61030076801099)) (node (lf 3342687) (lf 7969903251635556663322) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 548899) (lf 3211631) (lf 882796791798988838) (lf 548899)) (node (lf 58827831877675) (lf 774704901707366428) (lf 58827831877675) (lf 58827831877675)) (node (lf 100344827939109294114947084) (lf 116555346772026) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16175177933) (lf 1130522265537675312) (lf 16175177933) (lf 16175177933))) (node (node (lf 112710479093893) (lf 9329000488) (lf 999906875724660804) (lf 112710479093893)) (node (lf 91882494649641645491191824) (lf 900814488306286632) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 121510599237781) (lf 9150593976835685220424) (lf 121510599237781) (lf 121510599237781)) (node (lf 2023543) (lf 7231817306008113594376) (lf 2023543) (lf 2023543))) (node (node (lf 14295408787) (lf 112159515033676) (lf 14295408787) (lf 14295408787)) (node (lf 4362575931) (lf 1117019159478976552) (lf 4362575931) (lf 4362575931)) (node (lf 9224371956933029609626) (lf 1080983764853407834) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3326217) (lf 7231799293808627335180) (lf 3326217) (lf 3326217))) (node (node (lf 1302683) (lf 1026915279751708696) (lf 1302683) (lf 1302683)) (node (lf 112713432342661) (lf 1080958476085968940) (lf 112713432342661) (lf 112713432342661)) (node (lf 107598678076773038304280644) (lf 1130485979774369812) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3473723) (lf 909808493958610964) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4630585349) (lf 3424633) (lf 909820590197129258) (lf 4630585349)) (node (lf 33538393350157) (lf 100066027552796) (lf 33538393350157) (lf 33538393350157)) (node (lf 5436465227) (lf 7822320312737077985344) (lf 5436465227) (lf 5436465227)) (node (lf 132507192058031) (lf 1130514569895690302) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1187979) (lf 11543085063) (lf 1187979) (lf 1187979)) (node (lf 1466419) (lf 125351036928040) (lf 1466419) (lf 1466419)) (node (lf 1827027) (lf 8265096220299510841420) (lf 1827027) (lf 1827027)) (node (lf 140754200477912) (lf 8781415865796572561416) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 48929945346069) (lf 14630871130) (lf 48929945346069) (lf 48929945346069)) (node (lf 105565935550638) (lf 981879282807029804) (lf 105565935550638) (lf 105565935550638)) (node (lf 14832853197) (lf 15301689444) (lf 14832853197) (lf 14832853197)) (node (lf 3277077) (lf 828755799320117260) (lf 3277077) (lf 3277077))) (node (node (lf 105563720745104) (lf 1008916274136809496) (lf 105563720745104) (lf 105563720745104)) (node (lf 1695945) (lf 8043681236124437119030) (lf 1695945) (lf 1695945)) (node (lf 15504007335) (lf 1130514567211335702) (lf 15504007335) (lf 15504007335)) (node (lf 3342661) (lf 882787995705966614) (lf 3342661) (lf 3342661)))) (node (node (node (lf 319495) (lf 2684551179) (lf 882802290967740464) (lf 319495)) (node (lf 1062946280693907596) (lf 7822320292945868685340) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 62128917192781) (lf 8265123235300205346880) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312605488510992432) (lf 16845176912) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5435957257) (lf 12214951990) (lf 5435957257) (lf 5435957257)) (node (lf 65425170161687) (lf 1008916274136809512) (lf 65425170161687) (lf 65425170161687)) (node (lf 53332287234073) (lf 8486529206778466173004) (lf 53332287234073) (lf 53332287234073)) (node (lf 2105595) (lf 855758701360300040) (lf 2105595) (lf 2105595))) (node (node (lf 120407060603027) (lf 868363) (lf 120407060603027) (lf 120407060603027)) (node (lf 17248559289) (lf 7822320301741961707564) (lf 17248559289) (lf 17248559289)) (node (lf 1576312102422429726) (lf 138003608412254) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3326235) (lf 882782498147827724) (lf 3326235) (lf 3326235))) (node (node (lf 15235080355) (lf 1008926169741606936) (lf 15235080355) (lf 15235080355)) (node (lf 57729796874249) (lf 8855392018564662329398) (lf 57729796874249) (lf 57729796874249)) (node (lf 66528037642341) (lf 1130525562596212762) (lf 66528037642341) (lf 66528037642341)) (node (lf 3473749) (lf 7969759136447480545306) (lf 3473749) (lf 3473749)))) (node (node (node (lf 221195) (lf 85771235967004) (lf 111063023091786) (lf 221195)) (node (lf 11745452199) (lf 116558702215196) (lf 11745452199) (lf 11745452199)) (node (lf 1728707) (lf 8043699260418551283784) (lf 1728707) (lf 1728707)) (node (lf 679987) (lf 630578719991365640) (lf 679987) (lf 679987))) (node (node (lf 10403111059) (lf 12885426187) (lf 10403111059) (lf 10403111059)) (node (lf 9076626847213796245654) (lf 1080980466318344232) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1117015867454554312) (lf 8412724220483030745172) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3195139) (lf 1071931485487693832) (lf 3195139) (lf 3195139))) (node (node (lf 10537361557) (lf 1080949679992307736) (lf 10537361557) (lf 10537361557)) (node (lf 42336097181763) (lf 954857686116761644) (lf 42336097181763) (lf 42336097181763)) (node (lf 15101305049) (lf 1130534357481406472) (lf 15101305049) (lf 15101305049)) (node (lf 3195179) (lf 828753600833699860) (lf 3195179) (lf 3195179))) (node (node (lf 127005875298467) (lf 16643981336) (lf 127005875298467) (lf 127005875298467)) (node (lf 99740291233317385855918090) (lf 900825483422728250) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 109412288176133265261609034) (lf 1130507971483648042) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3473761) (lf 7010528451209908797478) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1335429) (lf 3342703) (lf 91266445082662) (lf 1335429)) (node (lf 90068884532267569981440010) (lf 8043555121041219354652) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 112713566560397) (lf 1080983764853276730) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906480301) (lf 1071953476190060592) (lf 15906480301) (lf 15906480301))) (node (node (lf 7526974222789667537028) (lf 1138728) (lf 999906876395864132) (lf 7526974222789667537028)) (node (lf 132503030849709) (lf 11543085096) (lf 132503030849709) (lf 132503030849709)) (node (lf 990910679573217428) (lf 8855464086054305038408) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 16712130791) (lf 828753600028393480) (lf 16712130791) (lf 16712130791))) (node (node (lf 14295408773) (lf 981901276328181844) (lf 14295408773) (lf 14295408773)) (node (lf 4362575901) (lf 16107044904) (lf 4362575901) (lf 4362575901)) (node (lf 6510321755) (lf 125359358771296) (lf 6510321755) (lf 6510321755)) (node (lf 3260685) (lf 6272586616372495335436) (lf 3260685) (lf 3260685))) (node (node (lf 10671579287) (lf 918834384642424856) (lf 10671579287) (lf 10671579287)) (node (lf 125908377247941) (lf 136350985551916) (lf 125908377247941) (lf 125908377247941)) (node (lf 13134604257418583777348) (lf 1130500273425743892) (lf 13134604257418583777348) (lf 13134604257418583777348)) (node (lf 3277119) (lf 6272586621870053474326) (lf 3277119) (lf 3277119)))) (node (node (node (lf 9463472261) (lf 3539321) (lf 855785096081817648) (lf 9463472261)) (node (lf 90673421238059478307651596) (lf 85769020981276) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7449731147) (lf 8855337980866691924032) (lf 7449731147) (lf 7449731147)) (node (lf 131957436039342) (lf 138001460822078) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1302667) (lf 100064886734902) (lf 1302667) (lf 1302667)) (node (lf 1466515) (lf 475176) (lf 1466515) (lf 1466515)) (node (lf 1826967) (lf 8855392030659290234956) (lf 1826967) (lf 1826967)) (node (lf 140754200232120) (lf 792708306576998408) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 1261056275853262856) (lf 125353654567012) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 105015575691422) (lf 1080958476085575724) (lf 105015575691422) (lf 105015575691422)) (node (lf 15101304989) (lf 1080990361923174502) (lf 15101304989) (lf 15101304989)) (node (lf 3227927) (lf 7969759128750899150860) (lf 3227927) (lf 3227927))) (node (node (lf 123158188507280) (lf 13422362648) (lf 123158188507280) (lf 123158188507280)) (node (lf 1892547) (lf 8855337975369133785142) (lf 1892547) (lf 1892547)) (node (lf 16577781927) (lf 137998776467478) (lf 16577781927) (lf 16577781927)) (node (lf 3342667) (lf 909809595080851478) (lf 3342667) (lf 3342667)))) (node (node (node (lf 40133852274697) (lf 112159514787864) (lf 8781623053369664536624) (lf 40133852274697)) (node (lf 4228259887) (lf 109961632350236) (lf 4228259887) (lf 4228259887)) (node (lf 101553901283135817486237712) (lf 8855446067257749012544) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 140753663541484) (lf 1130534362850115672) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 11879456909) (lf 125353654517818) (lf 11879456909) (lf 11879456909)) (node (lf 101717107957927) (lf 1117002666804314152) (lf 101717107957927) (lf 101717107957927)) (node (lf 12691900407449987383320) (lf 125358016593996) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 2105565) (lf 882780299124572168) (lf 2105565) (lf 2105565))) (node (node (lf 981870491076804746) (lf 16107044875) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 5033730115) (lf 109962706092076) (lf 5033730115) (lf 5033730115)) (node (lf 14967070927) (lf 1130488177992351752) (lf 14967070927) (lf 14967070927)) (node (lf 3490077) (lf 8781559983183671934988) (lf 3490077) (lf 3490077))) (node (node (lf 15369347235) (lf 1080987063388209176) (lf 15369347235) (lf 15369347235)) (node (lf 14564270277) (lf 119858981978166) (lf 14564270277) (lf 14564270277)) (node (lf 66527500738601) (lf 1130500274633703462) (lf 66527500738601) (lf 66527500738601)) (node (lf 3277145) (lf 909828290133966874) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1269899) (lf 10470121500) (lf 130854232637520) (lf 1269899)) (node (lf 16040452263) (lf 119857237147676) (lf 16040452263) (lf 16040452263)) (node (lf 1744981) (lf 918844282260521032) (lf 1744981) (lf 1744981)) (node (lf 2023635) (lf 6493920521460625080328) (lf 2023635) (lf 2023635))) (node (node (lf 14161240211) (lf 954873077803057163) (lf 14161240211) (lf 14161240211)) (node (lf 136902151184567) (lf 119853881704488) (lf 136902151184567) (lf 136902151184567)) (node (lf 51133398212635) (lf 1026937270387376212) (lf 51133398212635) (lf 51133398212635)) (node (lf 3318163) (lf 6272559594774731063308) (lf 3318163) (lf 3318163))) (node (node (lf 121506572230797) (lf 3892641816) (lf 121506572230797) (lf 121506572230797)) (node (lf 55531042086981) (lf 119858310889516) (lf 55531042086981) (lf 55531042086981)) (node (lf 6913040483) (lf 1130485979237498892) (lf 6913040483) (lf 6913040483)) (node (lf 3391789) (lf 828755799856988180) (lf 3391789) (lf 3391789))) (node (node (lf 126456052375714) (lf 864776894657396764) (lf 126456052375714) (lf 126456052375714)) (node (lf 120410282221763) (lf 1080969471201902650) (lf 120410282221763) (lf 120410282221763)) (node (lf 1941613) (lf 1130522265135022122) (lf 1941613) (lf 1941613)) (node (lf 3391845) (lf 7010555472807673069606) (lf 3391845) (lf 3391845)))))) (node (node (node (node (node (lf 548869) (lf 3359079) (lf 909828290939273254) (lf 548869)) (node (lf 57727112241161) (lf 1008892084880736284) (lf 57727112241161) (lf 57727112241161)) (node (lf 1679437) (lf 981894675969933370) (lf 1679437) (lf 1679437)) (node (lf 7584194661) (lf 855780694075883568) (lf 7584194661) (lf 7584194661))) (node (node (lf 42333143965709) (lf 105562444922920) (lf 882809985938522174) (lf 42333143965709)) (node (lf 35737416605737) (lf 9150620974244193681436) (lf 35737416605737) (lf 35737416605737)) (node (lf 102762974726248130400632852) (lf 8265096218100487585864) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1859795) (lf 6493929528659879837704) (lf 1859795) (lf 1859795))) (node (node (lf 46730922074117) (lf 1117002668079775816) (lf 46730922074117) (lf 46730922074117)) (node (lf 33539064422427) (lf 1117015860944044072) (lf 33539064422427) (lf 33539064422427)) (node (lf 104576584825608357357895706) (lf 1080980466318524500) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3547567) (lf 7453151215494289850380) (lf 3547567) (lf 3547567))) (node (node (lf 1302559) (lf 131948911853592) (lf 1302559) (lf 1302559)) (node (lf 117111478853827) (lf 1026915280154820652) (lf 117111478853827) (lf 117111478853827)) (node (lf 15369789603) (lf 138001058463756) (lf 15369789603) (lf 15369789603)) (node (lf 3244337) (lf 101165002522644) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1335443) (lf 3482023) (lf 792726999885283370) (lf 1335443)) (node (lf 95668988559498) (lf 9150359765465805717532) (lf 95668988559498) (lf 95668988559498)) (node (lf 1062970472097464516) (lf 15301640250) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 61030076833871) (lf 12348989520) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 253969) (lf 981879282806915083) (lf 122052770775120) (lf 253969)) (node (lf 132504104607889) (lf 1008906378532012072) (lf 132504104607889) (lf 132504104607889)) (node (lf 1777875) (lf 9150620998433449492552) (lf 1777875) (lf 1777875)) (node (lf 2023607) (lf 747672311913824264) (lf 2023607) (lf 2023607))) (node (node (lf 10256524826167014998022) (lf 14227767307) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 96111964126363120197550110) (lf 7527091331768779194412) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6510321741) (lf 9150666047623862812768) (lf 6510321741) (lf 6510321741)) (node (lf 3244303) (lf 7969687071156861091852) (lf 3244303) (lf 3244303))) (node (node (lf 12953313437) (lf 7114014744) (lf 12953313437) (lf 12953313437)) (node (lf 7822338331541218279556) (lf 1116992771199549494) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892455) (lf 1130534358286712852) (lf 1892455) (lf 1892455)) (node (lf 3440961) (lf 7453250300183650320406) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1155205) (lf 3416479) (lf 101166881767472) (lf 1155205)) (node (lf 130304007577771) (lf 8265006121918684200988) (lf 130304007577771) (lf 130304007577771)) (node (lf 1827023) (lf 8486421113790339317824) (lf 1827023) (lf 1827023)) (node (lf 62129856913489) (lf 1130525565817438282) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1695919) (lf 981884783653765174) (lf 1695919) (lf 1695919)) (node (lf 1515669) (lf 1026926274868150312) (lf 1515669) (lf 1515669)) (node (lf 53332287332425) (lf 981896876067078220) (lf 53332287332425) (lf 53332287332425)) (node (lf 2056411) (lf 909828288926007304) (lf 2056411) (lf 2056411))) (node (node (lf 50031738724379) (lf 126453166194790) (lf 50031738724379) (lf 50031738724379)) (node (lf 175926223011888) (lf 8412580083304722071596) (lf 175926223011888) (lf 175926223011888)) (node (lf 1826911) (lf 16107044970) (lf 1826911) (lf 1826911)) (node (lf 3490073) (lf 882806691430170636) (lf 3490073) (lf 3490073))) (node (node (lf 6644097059) (lf 1080976068271767576) (lf 6644097059) (lf 6644097059)) (node (lf 57729796874309) (lf 8412634131997808754742) (lf 57729796874309) (lf 57729796874309)) (node (lf 57731273498665) (lf 1130500273828397082) (lf 57731273498665) (lf 57731273498665)) (node (lf 3178833) (lf 6272640667264605274138) (lf 3178833) (lf 3178833)))) (node (node (node (lf 79791760605869320014209030) (lf 131950724382744) (lf 972881985465417790) (lf 79791760605869320014209030)) (node (lf 4228243495) (lf 918820093004709916) (lf 4228243495) (lf 4228243495)) (node (lf 6107603027) (lf 1035933474525855808) (lf 6107603027) (lf 6107603027)) (node (lf 140753663525040) (lf 5682227753418909384712) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 1543675923) (lf 475147) (lf 1543675923) (lf 1543675923)) (node (lf 101717107859607) (lf 1026932871938015272) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101272265) (lf 13691076684) (lf 15101272265) (lf 15101272265)) (node (lf 17249018049) (lf 909801896888844296) (lf 17249018049) (lf 17249018049))) (node (node (lf 33537051025421) (lf 819740897712504856) (lf 33537051025421) (lf 33537051025421)) (node (lf 15235326147) (lf 8486421102795223040044) (lf 15235326147) (lf 15235326147)) (node (lf 12986944728738600517712) (lf 1130507969201946632) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3309863) (lf 828744804740546580) (lf 3309863) (lf 3309863))) (node (node (lf 125355869618308) (lf 15301640216) (lf 125355869618308) (lf 125355869618308)) (node (lf 1663051) (lf 123157516910646) (lf 1663051) (lf 1663051)) (node (lf 66527500509225) (lf 1130522264866586662) (lf 66527500509225) (lf 66527500509225)) (node (lf 3162463) (lf 7453367395972985421850) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 286731) (lf 3441003) (lf 101166210678822) (lf 286731)) (node (lf 10920940892388331929608) (lf 1116978477548240924) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 44535388872717) (lf 1035940071326974010) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315693613) (lf 138000521101360) (lf 7315693613) (lf 7315693613))) (node (node (lf 81000834017446539126980612) (lf 119856096297000) (lf 909834882237677636) (lf 81000834017446539126980612)) (node (lf 62126769446953) (lf 819749693805658152) (lf 62126769446953) (lf 62126769446953)) (node (lf 119311307530437) (lf 116561655005256) (lf 119311307530437) (lf 119311307530437)) (node (lf 991349) (lf 675614717875765256) (lf 991349) (lf 991349))) (node (node (lf 10182981046451145187332) (lf 1008918476045942860) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 94905178124558541550665754) (lf 1117018059967332392) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122610245001371) (lf 123159932829786) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227913) (lf 666609717644263436) (lf 3227913) (lf 3227913))) (node (node (lf 4228112407) (lf 918828887084204056) (lf 4228112407) (lf 4228112407)) (node (lf 125908377182403) (lf 1035922479409578028) (lf 125908377182403) (lf 125908377182403)) (node (lf 1876069) (lf 1130525561656688652) (lf 1876069) (lf 1876069)) (node (lf 3522871) (lf 7453367392674450538516) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1089541) (lf 3252619) (lf 101166479114282) (lf 1089541)) (node (lf 59926672416811) (lf 7527091322972686172188) (lf 59926672416811) (lf 59926672416811)) (node (lf 8707854107422429315212) (lf 16107044922) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13503521126143398363182) (lf 138003608961118) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 647199) (lf 1080958476085461003) (lf 647199) (lf 647199)) (node (lf 8855301943827497320592) (lf 105557411708968) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 2023641) (lf 9150666034429723279432) (lf 2023641) (lf 2023641)) (node (lf 1693419988264583256) (lf 7231889363602151653384) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 12282159251) (lf 1117012563684425818) (lf 12282159251) (lf 12282159251)) (node (lf 106115691372719) (lf 9150404810258172526636) (lf 106115691372719) (lf 106115691372719)) (node (lf 6241755165) (lf 9150621013826612281444) (lf 6241755165) (lf 6241755165)) (node (lf 3178773) (lf 7453232280287582666764) (lf 3178773) (lf 3178773))) (node (node (lf 15100780689) (lf 1080969471201902616) (lf 15100780689) (lf 15100780689)) (node (lf 8412670172896167501956) (lf 105565330604086) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 108203214782563847118798886) (lf 1130500273559961622) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3547567) (lf 972878684648833046) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1613957) (lf 3539325) (lf 855780693203468336) (lf 1613957)) (node (lf 11879686285) (lf 9150449837458353291292) (lf 11879686285) (lf 11879686285)) (node (lf 62128917192783) (lf 112163071557696) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129722695729) (lf 138003608223824) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 3288473613) (lf 1080963973643681803) (lf 3288473613) (lf 3288473613)) (node (lf 34638307680279) (lf 12885426216) (lf 34638307680279) (lf 34638307680279)) (node (lf 48933972287513) (lf 1008918473831350348) (lf 48933972287513) (lf 48933972287513)) (node (lf 892989) (lf 101164197412872) (lf 892989) (lf 892989))) (node (node (lf 85232590957989897477251082) (lf 131948912394251) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953575601) (lf 9150449846254446313516) (lf 12953575601) (lf 12953575601)) (node (lf 12913153249393756454942) (lf 137999045009434) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3244315) (lf 101164465848332) (lf 3244315) (lf 3244315))) (node (node (lf 1859747) (lf 1035944469373550616) (lf 1859747) (lf 1859747)) (node (lf 57729259970569) (lf 8265096208204882935862) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500755017) (lf 1130514567479771162) (lf 66527500755017) (lf 66527500755017)) (node (lf 3375445) (lf 7010528444612839030810) (lf 3375445) (lf 3375445)))) (node (node (node (lf 109960827576452) (lf 918820095219302428) (lf 107764488208452) (lf 109960827576452)) (node (lf 11879702695) (lf 954848890023739420) (lf 11879702695) (lf 11879702695)) (node (lf 14295916739) (lf 131954281152576) (lf 14295916739) (lf 14295916739)) (node (lf 1007715) (lf 828739306377019400) (lf 1007715) (lf 1007715))) (node (node (lf 10403094675) (lf 954868683447631936) (lf 10403094675) (lf 10403094675)) (node (lf 135802505322647) (lf 981901273039798312) (lf 135802505322647) (lf 135802505322647)) (node (lf 136904298930389) (lf 8265123246295321624660) (lf 136904298930389) (lf 136904298930389)) (node (lf 1157561459784024256) (lf 74773770665992) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 10478164998020038606868) (lf 981870486713761816) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 14161633475) (lf 112161729380396) (lf 14161633475) (lf 14161633475)) (node (lf 15101321437) (lf 1130522262853320712) (lf 15101321437) (lf 15101321437)) (node (lf 3457321) (lf 7453178241490100633620) (lf 3457321) (lf 3457321))) (node (node (lf 88859811084653856798556166) (lf 136347495776280) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 58829979607107) (lf 12214681654) (lf 58829979607107) (lf 58829979607107)) (node (lf 61030076801067) (lf 1130534359494672422) (lf 61030076801067) (lf 61030076801067)) (node (lf 3375457) (lf 84669375315994) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260783) (lf 7969876236634862157862) (lf 77978150488493595035746308)) (node (lf 90067113590792198824411146) (lf 7084324429206577840156) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 100344827939107644646129676) (lf 1080980466318344250) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16175177901) (lf 1130525564072607792) (lf 16175177901) (lf 16175177901))) (node (node (lf 112711552835717) (lf 131950724382760) (lf 107759119499332) (lf 112711552835717)) (node (lf 91882494649641645491159056) (lf 954857684640038952) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 119311307415701) (lf 123158724870216) (lf 119311307415701) (lf 119311307415701)) (node (lf 8121147495) (lf 7453178234893030866952) (lf 8121147495) (lf 8121147495))) (node (node (lf 10537312389) (lf 1117004867103031372) (lf 10537312389) (lf 10537312389)) (node (lf 4094124077) (lf 15435874344) (lf 4094124077) (lf 4094124077)) (node (lf 9224362949183415074970) (lf 14630600794) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3178765) (lf 7453160222693544607756) (lf 3178765) (lf 3178765))) (node (node (lf 1302679) (lf 1080958476085461016) (lf 1302679) (lf 1302679)) (node (lf 125908377215173) (lf 11543593004) (lf 125908377215173) (lf 125908377215173)) (node (lf 13134604257418583777378) (lf 1130488178797658132) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 3506491) (lf 81370840432660) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1409392645) (lf 3449251) (lf 93465468338218) (lf 1409392645)) (node (lf 11068316686594672508940) (lf 864776894657544220) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 6376005711) (lf 8265042170506912530496) (lf 6376005711) (lf 6376005711)) (node (lf 131957436235982) (lf 138001460625470) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1302673) (lf 11543085067) (lf 1302673) (lf 1302673)) (node (lf 3959873587) (lf 126450682773544) (lf 3959873587) (lf 3959873587)) (node (lf 14967005335) (lf 8412670172889455689804) (lf 14967005335) (lf 14967005335)) (node (lf 140754200477880) (lf 828759097586614280) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 48929945346057) (lf 123154631311456) (lf 48929945346057) (lf 48929945346057)) (node (lf 105565935550622) (lf 1026915279751823404) (lf 105565935550622) (lf 105565935550622)) (node (lf 14832853149) (lf 9150666049822886068324) (lf 14832853149) (lf 14832853149)) (node (lf 3326229) (lf 7010528436916257636364) (lf 3326229) (lf 3326229))) (node (node (lf 123155906789520) (lf 109958276907032) (lf 123155906789520) (lf 123155906789520)) (node (lf 15503843529) (lf 8265042165009354391606) (lf 15503843529) (lf 15503843529)) (node (lf 16577847527) (lf 137998776270870) (lf 16577847527) (lf 16577847527)) (node (lf 3490121) (lf 7969876227838769135638) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1122313) (lf 94567328481304) (lf 972874282441506864) (lf 1122313)) (node (lf 1433647) (lf 8043681221830785957916) (lf 1433647) (lf 1433647)) (node (lf 62128917192777) (lf 119859653066816) (lf 62128917192777) (lf 62128917192777)) (node (lf 13577312604388730732592) (lf 138004682096720) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 5436219409) (lf 105562444922938) (lf 5436219409) (lf 5436219409)) (node (lf 11437512784544503578662) (lf 1026930672914726952) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526963769369) (lf 1026932872340865100) (lf 66526963769369) (lf 66526963769369)) (node (lf 2056429) (lf 7969849198544423469064) (lf 2056429) (lf 2056429))) (node (node (lf 711654513434574986) (lf 1138794) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 17248559281) (lf 8412616112101741101100) (lf 17248559281) (lf 17248559281)) (node (lf 15101321435) (lf 1130480481410842632) (lf 15101321435) (lf 15101321435)) (node (lf 3375389) (lf 882782499758440460) (lf 3375389) (lf 3375389))) (node (node (lf 12013887651) (lf 14630469656) (lf 12013887651) (lf 12013887651)) (node (lf 57730333745161) (lf 9150539923744552026166) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129454227529) (lf 137999044902938) (lf 62129454227529) (lf 62129454227529)) (node (lf 3490133) (lf 8191120065332397817882) (lf 3490133) (lf 3490133)))) (node (node (node (lf 352267) (lf 1080949681804935196) (lf 111063023288394) (lf 352267)) (node (lf 12819226795) (lf 8265123215508996046876) (lf 12819226795) (lf 12819226795)) (node (lf 1728659) (lf 8265060189303468556360) (lf 1728659) (lf 1728659)) (node (lf 111830139851395718072385586) (lf 7969624018563054534664) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12013723795) (lf 12886040640) (lf 12013723795) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 1117009263874179112) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1794139) (lf 8486511196778003169364) (lf 1794139) (lf 1794139)) (node (lf 3219847) (lf 5534689831825006821388) (lf 3219847) (lf 3219847))) (node (node (lf 10537361549) (lf 1116978477548142616) (lf 10537361549) (lf 10537361549)) (node (lf 46734412161093) (lf 8855392013067104190508) (lf 46734412161093) (lf 46734412161093)) (node (lf 17248821465) (lf 666609718516678668) (lf 17248821465) (lf 17248821465)) (node (lf 3244331) (lf 7969741118750436147220) (lf 3244331) (lf 3244331))) (node (node (lf 127005875364007) (lf 774704900767809564) (lf 127005875364007) (lf 127005875364007)) (node (lf 99740291233317385788735498) (lf 1026926274868150330) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 109412288176133265261412394) (lf 1130511270018580522) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3490145) (lf 7453250308979743342630) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1597573) (lf 3375473) (lf 972868785957175334) (lf 1597573)) (node (lf 783720904639398026) (lf 8264916049926136627228) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 121509793849485) (lf 14630469690) (lf 121509793849485) (lf 121509793849485)) (node (lf 1080994217999302828) (lf 1130534360165761072) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 7527046280383705464964) (lf 94567328596012) (lf 111057654382666) (lf 7527046280383705464964)) (node (lf 132504104607919) (lf 100059450884136) (lf 132504104607919) (lf 132504104607919)) (node (lf 972894631594852500) (lf 9150611991234194735176) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2040055) (lf 7010510420318724866056) (lf 2040055) (lf 2040055))) (node (node (lf 954848892909928580) (lf 1008922874092453972) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4094009373) (lf 16643981352) (lf 4094009373) (lf 4094009373)) (node (lf 6241869909) (lf 9150621011627589025888) (lf 6241869909) (lf 6241869909)) (node (lf 3293453) (lf 6493947545257412608012) (lf 3293453) (lf 3293453))) (node (node (lf 12819095707) (lf 1026920777309929496) (lf 12819095707) (lf 12819095707)) (node (lf 117111747289221) (lf 864791188308705334) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676963) (lf 138001058529300) (lf 15906676963) (lf 15906676963)) (node (lf 3309887) (lf 828747003898052630) (lf 3309887) (lf 3309887)))) (node (node (node (lf 10000343173) (lf 3187075) (lf 882806693846089776) (lf 10000343173)) (node (lf 11068532865973856059404) (lf 1116978477548388380) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 7449862223) (lf 9150485886046581620800) (lf 7449862223) (lf 7449862223)) (node (lf 1080995317645164718) (lf 1130534361105285182) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1433739) (lf 864791188308672523) (lf 1433739) (lf 1433739)) (node (lf 12282388643) (lf 918839882200645672) (lf 12282388643) (lf 12282388643)) (node (lf 16577716375) (lf 9150539935839179931724) (lf 16577716375) (lf 16577716375)) (node (lf 2056315) (lf 7969786148149640167432) (lf 2056315) (lf 2056315))) (node (node (lf 1261056275853246472) (lf 1080989264223535204) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 1581121) (lf 1116987273641410604) (lf 1581121) (lf 1581121)) (node (lf 14832804045) (lf 15435907174) (lf 14832804045) (lf 14832804045)) (node (lf 3277079) (lf 765688909446594572) (lf 3277079) (lf 3277079))) (node (node (lf 123158188490896) (lf 981896874993221656) (lf 123158188490896) (lf 123158188490896)) (node (lf 1892559) (lf 109963377180726) (lf 1892559) (lf 1892559)) (node (lf 1108016365720846502) (lf 1130534358420930582) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3391821) (lf 972859988790345750) (lf 3391821) (lf 3391821)))) (node (node (node (lf 40134926082057) (lf 116557561364504) (lf 999895881279586352) (lf 40134926082057)) (node (lf 7449485359) (lf 7822338307344378200092) (lf 7449485359) (lf 7449485359)) (node (lf 101553901350691461298487312) (lf 123158187999296) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1153054011731837104) (lf 138003608305758) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1187977) (lf 9329000506) (lf 1187977) (lf 1187977)) (node (lf 101717107957911) (lf 13422362664) (lf 101717107957911) (lf 101717107957911)) (node (lf 103972048137830297449857048) (lf 1035940071595622476) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 1941725) (lf 7969876220142187741192) (lf 1941725) (lf 1941725))) (node (node (lf 981871590588432522) (lf 16107266160) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 6644342851) (lf 7822338316140471222316) (lf 6644342851) (lf 6644342851)) (node (lf 1008928926708908190) (lf 1130494775062216712) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3522845) (lf 76972793921548) (lf 3522845) (lf 3522845))) (node (node (lf 1876131) (lf 15033171992) (lf 1876131) (lf 1876131)) (node (lf 13490495625) (lf 8412724203990356328502) (lf 13490495625) (lf 13490495625)) (node (lf 57731139051561) (lf 138001058676774) (lf 57731139051561) (lf 57731139051561)) (node (lf 3342681) (lf 101165405175834) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1400971) (lf 94567328481320) (lf 118759604682840) (lf 1400971)) (node (lf 16040583343) (lf 8412724189696705167388) (lf 16040583343) (lf 16040583343)) (node (lf 51132995625029) (lf 8855355999663247949896) (lf 51132995625029) (lf 51132995625029)) (node (lf 2023603) (lf 828743704423596040) (lf 2023603) (lf 2023603))) (node (node (lf 7748434236364146507923) (lf 954873081494143048) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711688377) (lf 1080983764853276712) (lf 16711688377) (lf 16711688377)) (node (lf 52232909905995) (lf 9150611997831264501844) (lf 52232909905995) (lf 52232909905995)) (node (lf 3350935) (lf 6493920523659648335884) (lf 3350935) (lf 3350935))) (node (node (lf 10537312397) (lf 109955994943512) (lf 10537312397) (lf 10537312397)) (node (lf 97926090784102505085681668) (lf 1008900881645305900) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7181475939) (lf 1130488178260787212) (lf 7181475939) (lf 7181475939)) (node (lf 3457325) (lf 7010528441314304147476) (lf 3457325) (lf 3457325))) (node (node (lf 126456052433063) (lf 900805692213231644) (lf 126456052433063) (lf 126456052433063)) (node (lf 8043708269824413548682) (lf 1116998268757737530) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584194667) (lf 1130525563669954602) (lf 7584194667) (lf 7584194667)) (node (lf 3424613) (lf 7969786164642314584102) (lf 3424613) (lf 3424613)))))))
set_option maxRecDepth 524288 in
private def p35426 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x360c165803701161c5c38c86f30dee1d843c281f10526188c5cb5217807e441a90ac03300c1484e34286790332461c17a833ca423210438c517ba2f60a4a907c2cb230148362588578a417035c6f250cd8cee1b4c8668828a41312f472751938cee464c3fd5207808e026a902c8410ee9471e8e38762a40701548fc52019bc635ac8fc80d3222147fe36c803d007e061237fc0b30dfe1cb28fec727016547ee0e08226a3f3070c0f751f782fe06d28fad15d04ee47ce0138226a3e309dc1134e0585960cd41a58e04a3df1b1c21e91dba22638328bfc07d22fd361e03b822d019e476a14ac2952372462c8e68d871be547ae07280eb234637128f3d1131b9d361e8f38985052a47348dc91eb1b0d47b6030800302491e263c480b2a3c7478c21c8d6ca3d708b48f4c6d70daa198c715864b1735479e8e68e04a3cb00fc03451cd84f60b848b2429584f607248e6819905294786417873ca3ab1cf48e3c82f0e4d0a5613d80db008e01ec8e3898506720cf4064833f05da47248ea822923b24784702825f086601a46d8805323ca034c05987230de61e0c14a864b1c554796029843323c7097c8eb8d6d0166192c3c4c72b052a1bf637e8788a3c336c40c48dc8a3bf47746ea81911b5147760c4818d1b75476e12f86c7052245f43c1800b00a61bcc6d68773222608642f88db4a3b301d403b8dc4a3af035c0698d6ca3ab1a148ba82c8a3a7371c0c48daea3a337140c48daca2eb01ec0bf9174a39f20fc39c5179816645e438551cd85c207e23a8c8190ea1472e10a8abca38f074411351c5869246fe1708334a3670b2c19f91c2a333096c02a80b322fa1c9c19f86f9066a1d8c16581ec930b06644c25195a3321d828bbd1771cad38ce0c48124930b471c16591bf130a093c70f91c51aea034c02882491c0609648d99195067206d413d817f1bde369c101918100661d84379870b00c238cc09982e31b7d47260bb91a8a38f465419a51c5a37e011c8d98068a3870a4488781eca38320fc3b051bf930a46f68d591b8a37721043a651b98dae46de12a91b580fe09dc8d851b3930a1b5c05a80b701720ce415080db04aa46c60e58226a35f02cc8d6c74d10821c928d5c19904e20d3c19c4985930a38ca8d4c6c7234f01f40ad51a5816e0aa28d1c19f22b946860768130a33f1cfc40c8764a33b0494030919b8e72466641f870a930b26148c3d18705f245be0cc8338930b461c1708def05c636fc8b7918b1c0602e41388e1f045a364c16380471b4e01a46ba8133040625f410a8984a32f2104398516f8332465c71982f922de0cf28cbc199067245be54e80b904f609c46f7916f1c3d46561a58e32a3272144414518b80fe462a87cc08121f1464637e8766901b211c406518f85c604c28c6c76701661bf4395517f8d8e45fa8c5c27704454626171918786960cd28c2c01b004e079a8c1c07d22fd46060e181eca2ff03d40af517d852245ee059878322f320fc39151778d8e035c14887830de61c8c059843522e145d6022809aa2e71b1c21d9171a226392a8b7c2031aea45b60208068a2d702dc8b4c0b90679459e13d9165839207e28b1c2fb0d6d458613d8825839207ea381c7031049457e36c8683072e126a8aec6c7066f01f40af4335866e030c19a515b84fe19043c7c0c506711c1e1c8853f09350756383878e83a7074c0ea868c8d5f121c3eb86af0e0b1c1441d51598a5215a23d1c7a30689455e0488430a2ab051c0b75131a2621e428a9c2b90591454635082fb0d71453e35086e705fa1ae28a6c7f70e0a1eac1a2514b8dc61ad28a4d0fd00591c2638487a2a28f0a3c5c4514588d613948a0514388d615048a0c11b093944fe428878a8e031c043d3513d8d1e1aba89dc5350dc120b64168676a2731d6c3e9c8370fa51f863f088510ead44de07d868c8e8f1c143a351358096079a899c8510fc144c64288830a25f038c154512d854e0a7c064512b804e00a42c651298d02433a10fc277043d449e36988490e021ffc2cb512584ea0882891c4ef22431b9435a47f3906a20dc3f9511f8b4a1b7c24d511d803600a41d3511b897a12d407f511981c201a288bc6dd0a7606e40db819906b144561b490dea2270204220836908094446149910f8ec220fc3c1510d8176442e06281b6a2131a8c1e0510781be01aa882c8190e7d440e060802ca2031a442ce90ff8da61ffc41b8848a1fb07340e7868ca1f71a8c22083c0a1f3110c20250f781be065c0da50f588960322879c53b085943c633d8687098543be21a845ea1db037c0cb81b6a1d7037c03443e381be0f8c03547e7907e1f9a874c0ed023d06fe29d8430837306fc05b81b8a1cf187437050e581c201b2871c0e306a60ac2870c2730c7d437e040844107fd43766b585031ae1436e0cd81b5036e1bb42b786e0a1b311d423b90d4a1af1b4c1a18845108e1e9286ac1e503be00b2869c69909ae1aba868c683219f150c37050cd90a2210a865c6c30c060fac2fb50c98d1e1ab42cb90c790661ff642387fca18b1b0c2908611218708e4860c6d30efe209c42550bf8d0642f630e90bb8a761b8285cc68b0cfa06740cf82f2a16f1b0c29083eb0a1142d634786990d5d42ce18e831f16992896526831b144942c62378471005942be36282b706460c5418650ad83d6082a355c68f0d553346229845719a1) (ReplayFast.packedGroup 6 0x1972948c73102114a3e6f8830b1c154a3603f9260a5170374154527580fe49d2944c051019a022c03192878e1e1c6a942c0eb02494a0e1858216a4ef038c93b5281833e49fe1388338a4ef06548ae802722fe01f4342867923560bdc13781fb019249dc158527d80ee085a93dc20b24f31dbc41c52778c661b5436b865c8fa304e409b8d948edb0c6c380c287068d056e37f917f00fa2c643c586c70d0a1a0436b8c2d032a056c8ae91c902ea009c00d82c9249a0bec63589f11a920c5402f8cad0e022e5c0f38287068e1e9442387d10b4a1a3c3638d1706e60e5c68484670a3e13442424701985a0c5434286790dae078c69a85dd237a0bdc0f4926104aa0a0c10583470e021db293ac26d044d1e4e4238792a4e700fc875527185f20bca937c7cd0f421c8238fc77b0fd61c7a92fc0d51ba1365e06e824f05511bfe37f925f1b2d49b603d80dd049e481a935d1ab1b8d1bfe6e486ff24d33574931c04121d51bfe931878b16321bfc4f85267906a1e9a37fc05102021b64099805f00b604e46d48dd305c6065c1738dcb1b82099c1018dc701c606f40da8571030a37546e8807b049e011c0c9843705660aa404f864304da101c22e91d90dfe1f32932d1ff2451498e080924d0f1549860e88275044d493634282f9059136c613781f89b3f1ab43c8c6d31066211c422476f904e1dba3c5cbef24c21e44924924d0dae1e2c6cb917f032a45748e48d95004e35ec1688d9f1b320d4c0fc82751b3a498c6cd478b8f22255c924924d16321b1c3c5917f032a45748e4815b004e006c0d6806913e249941a98d65026636c2932d2651ab636bc1048dbca4cb1b5c09982d11aae358c6af81f904ea3584931c255045a2e5a3c5d2610db21a0c3c58d0924c612723c5c791185a492492692611b9227c41a98dc71a9e0adc58c86d9020a2a2c17f8185036235240238d250d32434c91488311aba214410181330f160b6a931c9f124c22c6436c86830942138c656805f009e43ac6ae52618d8e497c928c07d24a1497e1638dc88d5f1a3c23384d10a3e1aba382c7050fad49761379164a3eb0d2419a47918f2230b28f4c68523d135468fa8ddc8fc7211c3f147918f2231ac4ab8d5113e2497c1a592571b42497409980411acd497e92f834b1b95497e363925181de05d40ae4d518d0a494471147918d7e0c545f782b7061e1e4442887ef0f9e0cfc19a8e2324ae04846e58d510d8e19e4341830124be151c68b84c309ca13ac26284e91a1232b471e8d2508ce147c24283c70ad9497e03e86c71c7606840af801b01de36844f8925d826643ac6b3525ba3c21dda3d1c79110a21e8a41ac8371069496639580b2a4af372c8bf8db29b6336c492ad17f1b91494e42387d0a4a30b2491b8dc8a49f089c6fa5249867e49246164c2b8c9630aa926d24917f547ee02a918103da47ec6e2524b86923722924cbef064631aa384c3430e121e42923ce35087a38fa920c07d248149160e58224a487067c19e5241844a088c01380c322b948fe0ca91c8a47b170c864517f833a45fa917c07d0d8e48ba91dc07d0d8e00c40198d891b4248be077817b02b945d606d91748e631cc4420870ca3d348dc16447899b8a17c46e746f38f122614379828323d11e26379828304fe1e2454e8ddf040648bc6b250dda1ba35723c4c27f03320cf4379918b05da16ec31c864103f6190c219844b004e468c8ec91df067a0bb419c833f1b62014c6f98e2b04b2035c3c451998daa1b5c22591d08de70a0c379919923e948e60d182e3067948de07791a2a45f010436a86d700d202ec8e8c6670c79463e0d1918e8de71bcc8ccc27f230d444613f825b00aa070c8cc84330c8218f42d38643222247e2379c6f7030e1bcc8e8915d245b006c87551d1830e43ac8ff834b2313037c0da46f3972e1bdc05580a7130a462c8c49187017e031c91691d11ac2080c379522d8be248b41018a9ca45b061c3638d5b1ad606242028d5d0052457237bc2830ded1dce41f8772a433444c72151eb8d8e444c6fc51cb838646648e58b188def47d437b8984a3af01fc13b8223044e08a40e091988def48b40cc9187069602e40da86f7087210f490d8e428def1b1c889834b066a0b2c8c3827700aa097c37b8d6b1bf2034c10180770166471c8c046f9905e1d8a37bc34b066a0b2c8c382770332462412f80790dee47248eb922f0406356c6ae80eb0f091bde03c805504be48c405987250e4e1bdc37c87750e7a1d8c91b8dad23d648640ba9234a46f01e402a825f038646042f88203043208b46ab52359b5a366c6b0923382660492918c0d3019e355a917d1d900aa02cc39386f90ec646046d691eb243237e2916c1990696037c0da806923fe006c8ae470f905e1c3a90fc6c7222635aa90ac055040648528fad189052a47d490589850dae1b543638dab243e061c0c48dc1230e01f48ae91c9018e09dc01491b91b02198c6f28ddb080a08b43258de30be22e528fac07100ea01dc6e08ddb033e47d290fc2951b56487c4c2922504be0d2c19a82cb0f0948ae325862ca45303640345227a226378a912c4391bc91e160298784a43f0394075921ea447035c059522190a21e4290fd1a31b814876062833ca4371b1c889521980f247443c2c0b30e4e1be439e812c8de7462c0cf915d01de366c8d4816100aa097c1a591c9066a)) (q (ReplayFast.packedGroup 6 0x4be404086c7088a100c36c840506c64bd421852f9a5de140c71a827f230e389297bc30b256a37fa97ac1210daa18f406492f181ba199a977c30b256a4b6a968c07f04f2089c01586c7088a101295ac07f04f246c2167c7270e1e0192090c195059e03546e892b50d8e307c0cc82cf01aa04841858e368243048416780d525734a346fd52b5859e035490d8e430a060b3c06a92b8859f048406280c30d8e0b3c88992b125a10b3e0ca8121251a47640c380c50186014416781970332066c97192b501661c94394884110321d343ba87bb0fd24ac4363911325e24bbc97680eb02a20c2c979cae31c694bbe6df92ef1c7d4bc68f592a71bfd4bbe075830b02a14bb66d98db505aa0fda975c6c725cb0c2c60f45e98e5a02ca167c19502424a348ec8187018a030c02886c7032e06640cd92dd25c64b6c95a830b01661c94394884110321d343ce92e522264b9c97482cf01d6052a167c30b0d7e148c9568e471aa614046168329065a17a42f7831d059d4ab618592aca5d336ec2818db4a5cf39842819170a5cb048406180c525614b7e94692b125bd4b8e971826304ca4ac471f52e3a51a37d495891eca5c310d472b52dfa3d610f470152d9a3da4b6295ac0c501861b1c9589173256a37228b8c6c722e14b763638e3b2226140c71a52dba3d6140c6ff52d99bea099471f52d7818a02dc05e86d90d8e1b5c04d80a1003e01242028426a5ab125c27a52d38266049a968c121251a0654967c15b25971e246ec43f78be20fda8f6c26323d94b0616581f8a573066c72751c5a38a38ba957c70f0f954ab62f88c2c85ab098c1858013002a05441f7821c859f0b5416790cca54f140c2aa529d85120a2c567525f8daa1b5c333524f8e4602ca90cd2b704ba37d2090c197024147ee8ec8dc5038622fa8c6c6c70876479a8bbd17704d209ac6f051779bde099c71f4dc9a226391a6ded2751bf5361e16982cd21990cae2f88c1a8243048406180bd065646c46d648bfa31a07ba195c121033636ec9538dab065606546d48075030e0314061805104c2361c6df86410b4e22fc0f787670fd61cac05980d51b6d361e090819b1b7606546d486c7243636d42818ae38be2345a45fc2071b790cae06180bd0382070c1138dac82431a1433c812125822b8c6c3832105ee372416888bf249e0caa6e4d2c115c6361c16881210d0a19e419082f7117e0cac133805101a637248bb819b1cc201d413391fb1bfe0c2c54f51fb830e031406180bd0d8e089c111802b045210148be843d1c8d45de028826705a222fc0698dc9065601d40ca8187018602f45d49177087e4ab28bbd177253208a41114dc9818a030c320863d0b4e190c90c81f08657099c0ca8187018602f48fd8763105e1e6c19548bf85a2099c0ca8187018a014410192b9255e37246e3835324ea497c45f929d1b894b261858ba8a573080c168924f81862ea418592a1240e0d4c5d75207a4ea37ca6c3d2c125924aa40ca92c91b964b0409086850cf20bdc061819b25722b8c9658e231b0e1b1c8898e350a062b0a6c3c1951b9601d49278187016e030c05e8051034e0d4c95280d304b64b3c71f843f22fa08a41118df51b0e481c6c452cf84b6031406186410c7a169c32181ef2433443c14b4ae382420654061921903362b8c9098dca95c74864960812101862b8c10392131c792b8e061812124324ae496080c5017a1b6436386850cf21b5c96482f725964b3c12d8261254a37d41138245005636242028e37085a38d4205850315c54b3e92780eb00ea061c06280510d8e38dc06a843701661c8c3928727107e2104417870b0dea1d343dd876303de169c8898e350a0605340b092cf06b6001c1e083c300c94b3e05b80bd00a2005c1f8802f0062101c04e8d88a59b046c250482b908e20ac33b52cba49e03ac0c38051259607b43b387eb0e8204b2965c0c5018602f436c86c70dae096c1308e0b1bea089c122802b1b12101471b842d1c6a102c55052c98242030c90952b9a42638ea90cd2c102421a1433c832105a20bdc90c819b155a081c72f52af8336375290cd24905a24abc133833f2432234c0ca818700a21b6436386d72226373c21d83eb179a4b2405987850e4e0044417876303da4ae421652c9832a497a90cd2af030e1b1c03a80eb0a062ea40a38a3503522f9c2a4878501aa4862963c6c7255e0c8c60f52c58d8e315a961c3531bbd4b060cd8de9018604849098de1032a370436392c11bb60c2c60f8503244d4b0606180bd23611e1e3878786a2f345e4033524f818602f40e081c3249d4afe19189a8a57b49d470052bba4ea380a95cc1950186080c6cb8dc6a56f098c12c8e0aa56b0314061843d25623982917c031006636049178d98a567014401a83cf00c54ac62dd8640a3db09ac701519d80a247b43f5876703da0044002919ca3db0144389874123d945ce21f9172a38f471c0f852af8d8e2f72956c0b306561ca4955c8190f394aa61038e3ca54f1b1c21d91131b694a9670582d11b5d490e1389242a54703ac0c4807706160b440a5928523c21d3a3bdc7eb0ef54a866f8929f80fe46c294ec1c306561e6c3cf882f0fd61d8c39581f30166169c21f9173253709cc3205299a532376293ac1cb24e94a661858e02a52f0c2c196424580f6091411152958e4a02ca8d6c30b016646b40a5529384e6) (q (ReplayFast.packedGroup 6 0xc2c21a83ed0a8e12ac4d38de7026e393270ac2730de914160e282630316051403a805101661c9c417873d0a0a4ab425e8db501d612ac09381371c8914160e2826300ea062c02880b30e4e20bc39e8145088e17b470a81c70a0a08bc25e8db49c2b09f470a91988bdb01442f684ab01d6049c09b8e5c9c2b09bc95845058d8e051409084470abe15840e2826300ea062c02880b30e4e20bc39e872510821dd4391883f0f8e0c2c2a381c7038608741f5822f0bda14146aa86370c8643bc6f3d2091b6d355602885a7117e080c6a6c2071c35141613985048bdb12f46df422f831601d41174505888e01440598723107e1f1c19081210d0a19e428285ed097a1bd417b8dbf05a222f22f6c0510c82169c9688e548a0b1b1c09084470abe1584877845b0c860f4c31e84ab1cb913f613e91d08683112c72b41c5a43617b40e28439087a390a0e2c5ed04d6062c0a2807500a202cc393882f0e7a071494684bd1b5a03ac2558127026e37f20e2c5ed04d601d40c5805101661c9c417873d028a0c2493a81c7038a12f41178db4838b05140c5826b00ea01440598727105e1cf40e3850509fa07120e3c051097a36ac07584ab024e04dc6f341c580fe09ac02880b30e4e20bc3b1873d0e4620fc3c183210d0a19e435f84bd09560bdc3ce820303960894114829105260d049248623117e07c40e282d11a9a071a3cec051254a38546d7813702551bd6223864581c60322184c26b00ea062c6ed84bd061117b60a285ab1c964b84701807f24c237bc1909177031601d425e822f1b7d16ae22585ab0b5b09f495845ab8242112c0c582d3065212f425583051bb637f46f88dad026e080c27dc2d123390ca612e82671bb90c261178dac860b1b5436b827923a10b4e225818b00ea09cc25e80e3019201fc6fc8ddb1bf636b41338435045f03ac1688784828b1b1c889822f09f63984723814501a6033470b8d8f235638ec169824584da09120a2c22f09f6398472381451c7646d46ff85f1060a37a48e28294860b13ec1828e1704062c62182c12104e238bc19c4145845e13ec7308145251a0b4e9568dfe828b08bc27d8e61087a01d40c5805104d602cc39288410eea37a40a28dff0be20c2c0e1821c828b13ec6f4822f1cc210f403a818b00a209ac059872910321e7427e85051aaa1afc0a28e1704061bd43228305065a0ca461682d3059a0d042f690cc860b191403a818b04d60c2418281c70b5a16ac86646f580fe09ac8bd83e9845249120a2c07f0e4a210437a8723107e1c5c27d807500a209b41228223044e363c11481c10062140404583e9028a005a71fc0bb0561389606980d51c6e46ac7074d539aa2377a316c36301ba10c22f7c9851c7d13ee363911309f51406018808e838f02cc39587eb10361c9c4178763117e07c431781c705a6191486644fb845e140c27d850122e6063403a812100a2390c06a85ef04ae02cc39488190f3a18b46fc8d531c6a09ec1388de31c1a361e10191ca9aa702e42818e431c961b5436b830b1aa609bc6c34d538a06461c725462da2e601d40c68e4301aa014412b80b30e561fac40d80bf1c96354c35f86d50dae09dc930826d1c6a378c3318e0d0c96080c3168c2f0c5e45ec18483050b5a16ac30290cc8bdf140c72180d5045e392c27d850122e6063403a812100a2389494f8df904ca02cc39287270e52210441788190eea1d8c3ce85ef1cbe38d48d582949cbf390c72586d50dae0c2c47480c901c6361e3318e0d0c9630ba2f7c2650242378c2f78e35067a0ce416591dc8bdf378c0e182651aa6063403a86bf0616085c10e8329065a181418d85ef1b0d38962818e4301aa08bc7259173031a01d409080510176397c6fc826501661c9c394882f10321d8c3ce91b125ba0cf419c82cb23ba378c1708e24a3bb01448c082031c4a0d2470651b18a06392c1328e43031a1b5436b830b06520cfc32e8c2f0c960ac4706518786160634132832d06520cfc28186d90daa378c16892e9241a06f272fc0c1236108be363911324be391c27e85051aaa461c03a80510d7e393c06a84351cbe031c12b827304fa09fc13c8e171bd238ec6ff82030386062c45f80b30b4e1c943938637108220bc32187750ec645ec10e9181045e08ac2f98d869cbf497c72780d502420144224863d0c864a7c6ff8e5f015a062c8ee8e3b067a0ce48d582cb05da0cfc70b8de9221f080c14b910f2301397e32085a724be391c21a80d500ea01449588de91cbe09840e192d1840e22fa717c3491c5d361606980cd1b09497e92f827f25ba497c13e827304ae031c27d85010a0606348c380750d8e4b4488992ee859f0b3c05952f58f8e1172977c0510d7e354c7218e0d1bc6035421b81c3040602cc45f87230e4a1c9c2d3883f108220bc31b87830eea1d8c3218293043a07b4302822b0b02361a968d25f04f2140c8f5525f82421b6436386d50dae112431e925f0102100c9778404a4bf112431e92d10a0638d48d5925ea5df0d8c97a80c8a5a3048436c86c70daa1b5c968826325de02042228403080a032431e836325eb4bc421852ef8a06063403a80511c86035421b80b30e4e20bc3b184490c82169c9588de31c92081c8fc52d18a064bbc96891eaa5df4a7c6fc5187a5de461c13f92f71c75461e97b8e3b230e38ba977d2ef25ea09fc96e52f58dae) (ReplayFast.packedGroup 6 0x3892720c07500a202cc393882f0ec61c94420874d0e4620fc3c1870b028a376c6fa82031bda01942d38003000a18dc0a881ed0c860c8c14b4d159c6a17c468a4e25828a01d402886c702a23074001801100ca0a2410b4e058d8e14169478c1e8657192c68c43098d8e346200ac121002a4a3413783090866381496f92b122e60cac2f7843d0a090cae8b9814502421b1c195830b11b61bd2282c6c71c9e390c282855e9c0b10cc21c84350b5a45c26fec44b1c9d0cae3638dff1cc2444c185832b1c8d37de205890c861300541378309028a048436380e3126a0322184d1ab0612111c6de4309802a4a3418481450d8e37dc6fa85ef22264bca6fbc015251a0c2496c807500a202cc39488190fd20514363855525ca111c6ff4df381661ca440c87e9028a15526dec18b031a38ea184c309002a4a346f98e230bdb05149754309817600541378353056218cc4124015a35600520e3d1c70165005600a81c71c6d0b4e1688bdc838f00540a286c7183e0c2c6de4015802a071c1698433087210d48da917085a7071c00a807500a2111c8da91772419091642087ba838f00540a28121038e10e421a82d322e1071e0c58015028a01d409080510d8e0914169917701661c943938841105e1d343ba87bb0e7a17b40e39113097a08bc976830901c6372603f826d01910d6e040840285a71b1c13991130dea0b4c12fc30b11b509162238015828a01d402886c7048a363c12f8e3b1bc206348898e351b9245dc2f780b30e461c94393883f108220bc38587bb0e7a39041ad8013002a38941e183d3078238e42d384b1117e36cc02f81269b930484139863d0c82190c72b85a71c7a37d41ea82611c95363e3638437086a372212fc245028a0484363825f22ee363c60f89350616376c13686449b1f1b1c88980750316014405981451b1e37dc972872910321fa439288410f76062c0a280751c0937de1e18075031601440a286c706b600541e085a7117e364602f89d69b1f1b1c0a28d9125ca1b1c889872910321fa439288410f76062c0a280751b1e1544649856324ea47ac6fe83f107ba10246fb4d918e4a21043a6818b028a01d4090801302a205341858161240e038c0e2425f828a048436382730c7a190488986430b4e395c12f8d9125ca376a6c8c18b028a01d409080510d8e099c059872510821eec72583d51c9238041f8840b0616364446d80dd0191392e02880b30e4620fc3e3845d1bda081c7248e31081636441a98d969bdb01440598723107e1c2c0328005117d097e0c5807500a2004c12f8ded07aa376c72582630165395e03f8223054b0a940644e4b828a01d409087230e4a20fc42087c70e9a11840a6856102c22b8e07181b684bf00540c5807500a2099c05988bf0e4a081c4208e490e9a1dd416a92bc848b051403a80510d8e0304063843304be38ec0c69113089238d48bb85ef01661c8c392883f10821c5c3dd8e41000e09145718df4848b09141118d890452102c0474e4187ee0fc46fa840b048a3622712c051000e4aa40324e058db21b1c36b8d8f0aa211441f88cc923d609142164d8f9c8e37fc1f882450816363a12fc051028a11242198075031645dc059872910321fa4702825f07a6062c219822f0aaa36ec2588e589c0b062c21985551bd1097e36381450daa1b5c12f8e051a2e324c1db8d130c46197468c4e058e4a21043dd874d031610cc05d80c1028a01d48b892bb07e20c2c20384090816053c7208d9302c2012404e425f8e4a21043a6818b0176051403a8121002605440a6830b02c2481c0e2c353036905262b081b6828b071471281451c0a052412f827b23320a520a4c149038a461a702c149028a151c7028e4b1cae01d43638de51c1e379c10191130312390c21e91cb23ae37ea72bd1ab1c97381431081c50d8e492488992469c0b052472b81c50bde461c8e2825f838a38dc0a4ce57038a05242d685ef0872381414a8e0b04be4912702c14904de46ac0e28e57029216b42f7843925c649120a4c6c7028a048472b855f0ac2071436a86d722f217bc21c92492356198c72584bd0956484c13b8e050c96474c0c481491b56080c55c51d38c9610e403a805101661c8c393883f105e1f1c39e8461038e0f4c10191cb1bf9381603a814123a636bc0758e050f0949268bb9245828a071403a8051241b12f42558db31c7203ac0c48137241302cc8eed1d5024d45e672b81c5028a1b5436b91b522f2095c8e85179828a071472b91b50d8e47148bc9113086a38d28e2c6d50dae09fc8e85179828a071403a80511bc2382c10184bd095636cc71c8189026e0f4c8bc51b58d8e048436c86d704e6444c37a864100f60ee48d58d89085a38f471a840b07aa23ea27ec6d50dae13f28d8c0e31c99461e8d58e36a1df1b1c72fc0810809395e22381449c97097c1348ddc9c2b49d46fc41c5828a04840e280cb01a6033406a8e0f1c960c2c6c6807b088e393490d8e149cab0b442f88ba49c2b0c842a386850cf2390c9048de71bca0bdc1688e15174a17c472b4e4d84de0322725cd8d048a37ea722c6d50dae10e427e9170838b1b1c88981c4934f0f2422d450581021b1c202836308061b5c13780c901ba06fa0e2c1c5061605142828433134e12f472285ad1c9610e47214e459b6a0c8434286791bc60bdc717c2d11751269e0a281c50a0a)))) (q (q (ReplayFast.packedGroup 6 0x1b1c35f80151baa463445f80b31aaa1c9c31b882f0c861d8c8bd91810456085434d82cd183e13fc27c90cc8e57378c6da8da3040618b61688133233917b609091c91b090c26363807d0242057c077917f1be2366c6d683091bb5101695b92191be10cae1958de51b6e36947078309826648520a2c00702b61b1c2f683090bde05142f88403a22638d20a2c309028a09b46fa43098bda048436c86c70dae0c24395928d04de1e741a08081080610143168e4c8e571b1c88985ed22ee0c24003815b02420144363872b00fa45fc0af879d01ca03bc1368d7f1b1a17c46f18db51b46070c168813302521cfc40c876503e616a47244d8da2fe37e46d6818f0f1135fe0288dbf1c0637bc0c782d11aa61cfc40c87652302081c73147898d8e01f4090815f01de03948bf800702b6014403c843d0be2376c6cd8dad02660b44092873f10321ca405980cd2392360a395d2750683001c96743098bda001c3958341002a0c2494691ed251a1e248bf86c7018204840af802701ca10cc6d882cb065636dc6fd80770f091e260038dd08613001c3958341002a031c06085ed02421b1c8bb8dd122fe057c01380e501de089c889832b06110d0606380c1000e056c09086c70682110c6e88e4302be17c401382271bf51cae06380c10bda048436384471afe1e248bf815f004e03bc0fd91130b4e4a348f68007002a0354219815b00a20edc6c6807701661c8c395883f0fd61c2c40d8d8f0be23924323862e9b1f03540288dbf1b4e398c019813307aa018a6c6c6d50dae19747018e010c8e0f546584d7f800e111c00a85ed22ee035406380c102421b1c3c4917f02be009c07280ef044e444c184c433000e056c028830900ee02cc393882f0e7a354c2f88de31b6a246c6d14d5380a236fc6d3891b1bdd0c2621980c70182014402b83091bb636b403c82d10166475491a4789800e056c3638dd9222649d43c44d15831e36fc6da8b358be236b248dc2d1246517b6003812104e62cd413980070242112448d84490bda09cc00381211a9a34546a986f51b1d354e13984490c7a19042d385ed0656001c09080510d0a19e437a8e57225a00543b082f722fe37046eb8267040e47ea6a6c6d90d8e1b5c03e807b010235fc2168df71b9d345609091b0983b099c6ed4b359b9601f42248644923737443cec07d0c8917b6003815b0db21b1c36b91130bda01f403d8dcf085a0fac48d45ed889209cc09086448657001c09080cd01aa36348e48dd0828b001c09086c71b9637d403e81448613001c09086c71b9e37e40a2d1f302bd00560c781931b7645fc6ea4007828a001c36389d700b62c02003c145002a0c242f68007130a0a54195879d24491eee028910e800f005400383090bda1eec21980af028a01d43638e0f09fa379410191111566085457e47bb8f76383a57fc22d16691d8696392c4865747bc70f4309802a051419585ed0ec20a5418486c716011eee6fd82770f751d862f6832b000e048413f833d15fe09643b082cb00ea37941768db701d606243c2476186562bfc12c81210bda09fc19e82cb06720cfc003807500a2080c8c087670ec21fac41f872b0f0602cc14b818d0c8637f431e4aff8bda09fc19580070f77048419e82cb06720cfc0288dfb00fe49848c582271bca08a40e0820304b6470a2f6c0071c6e17b400392b9000e379419581450f3b1b1c1018b008b570894114917a8657001c00a8e0e800f00540a286c70d0a19e40038433087210d46c791711c8a471488984bd1c6a378c2d582f71b6a0b5618582d11745053e36391da800f00540a286c70daa1b5c0a78663000e0a544c282d50c962bfc184c2031aa50b5600a814f000e0a544c28ddd05aa37c413b92a085ab1b1c8898e0d028a17c46a68afc800f005436a86d7029e198c0a2879d0612053c003928d25b201d40288145002a1b5436b86630f3a34540c580b30e4a21043dd87750e9a1c8c41f870b02821b1c16a40078a0a053c3ce80150daa1b5c33181451c96053c3ce80150daa1b5c33181450d8e0cac60e807f029e45dc03a805101661c8c41f870b0f3a45c46f78203000e01941e98e5d096208bc6df400780ea0144059872510821eec3a68145005e001c001800500620fc40a68dbd1b26101c0b08229014530760a79177183a1e7268ac6c70bde37d432591131a2936f603a805101661c9c4178763028a080c8be81ed05964b1a60ec07500a202cc39288410f761dd43a68723107e1c2c00a86d50dae053c331814502821b1c18482d5a2e2380c94c82d51c8e307422983f08f3b00540a7814500ea01447058e1f1c0a062c135807f24c202cc6ee8727105e1cf43ce8dbd1c2d1e7625e84ab0f3936f60c5807500a209ac6f9414f829e00546d9c4492389053e00a814f089213f20a7c14f0a0b062c0c48dbd097a36ca0a7c505089200540a2807500a21b1c7128de122260c14101825b1c6a37d405981c30e4a355442086410c6e1d343dd80bf0172190c8bd8229045a3624023809f0136101c0b083f5042a053a712c0150daa1b5c333807500a2141412e80b30e4a21043dd87750e9a1c8c41f870b089200540a286c70c6e39041858e2502a23074009801108a635541f892269c831414224863d04f239041ea8e008a0b00540a286c708920c142824e4b8bde0c2632583089c8f005436a86d70cce) (ReplayFast.packedGroup 6 0x38f46c48e3908160f4447d4309861623a216ac2730d0a19e417b86d90d8e1b5c16a80e1019201ec21683091c6a4b7471b8df71b110c26363830b117a236c46f88d925d20fac1688de285ab1a1433c82f7000e1b1c6af8d5b1ace437416a415b84e61a1433c82f7000e1b6436386d71ac237d46fc8ddb1b5a03841688449019201ec46688c7024310b41f588c2815b02b4090825f03e2056c0a2c14521ed056e342867902b50bb68ff806884bf4b2c37f41f1800e1b1c6b38d6b1aea0c2c2f88c1b097a4372090c0ad000e09cc07184490c82032425e8019024207c46ae412181c604820f8c0070d8e437412f8d6682b70d4c178922d026105168ff90ea815b00548ec80071ac237e46ed8055028a380c21e80ad0e5220643f4815b097a37fa0adcdf91c0610f49538dc4815b02cc0568dfa80df010c0374145800e3584070827308921904064801902430ee403540ad81a2360c055c03d2451005600a826304c2378200acc1d1be9001e00a91ab015a001c0558014815b0054003812104f60cf417091e9002a001c090827b067a0bb494681f123be0d048d584fc800f1b1c889801502421b1c056807d02be009c8f880ad0242051400a800702b60cac4c282cd239246e437983090be208b46c543098d8e01f4090815f01ca46a40b08015246e45fc0a281f1014e366c1848dad006604cc948440390321cd2195c01522fe09fc90940ad828a07c405380ad002a001c09080511b82371c101832b00fe462c13b822704520ce419e81c123650cae00381f1014e02b400a81210682371413f8339067a0cfc16587bb0c86112431e40ab81560a520f8d21b002a07c419582951b660052195d1ab002907c600a86850cf207c4195917f0bda4a04921834905e90cae0698015000e49aa0f8c01503e2095c195917f24250cae00a812104ae0ce40038dc104b6492c6e341f1802a048436381f100fa057c01391f10656051400a800702b6014402b8403130a0b3421e92250c4e18948f58203157a08549004403865610cc00a814523890cae0f88015065609dc201807700f237e2201c00702b6051400a81f1065609dc13f82cd130a01440598723107e1c2c18485f11b0e378a195d17f242600520f8c145000e371c6e78dc103e210d46e841f18406001c6e78079002a048402880b323ae1c9c1a08dc5105e09fc3b1920f0679051600a800702421a1433c827106720cf41a4925505e9005636380150806001c00a92571b961b1c03e812102be03bc6d0813301ca009c0a285ed02b601e40f88de1251a37d420285f10bde09f427c832b032238ec27ec44b09f90cae028832b016513e621985ac86570144393882f0e7a4b0409241f180f2001c00a92571b961b1c03e812102be03bc6d08133235205840a285ed2476382c90a870d10821c6471b91c91b12102c04640158d8e444c00a414f8c961172055c44509f90056003815b01560054946834122fe34540558015251a0d04363807d0242057c07780e5028a17b48bf91ed00a2053c6da8da31bf204cc03b81f1016610cc7228e4283e301448ee414f8156005494683410d8e01f4090815f01de03940a285ed22fe001c0ad82cd23da014403c814f0bd602ca0a7c00702b64a3418280510e4e20bc39e814f0be20caa0a7c723107e1c2c0288da7006604cc03082091cc500560558145000e048436c86c70daa1b5c8bb84f900fa45fc0af80ef029e063c00a8daf1b7e36d48e484ab0cc636dc2168d7d1b72192c20587d1138d053e0a280ab22ee13e4363807d0242057c07785ed22fe07c4395814e83e302ac8bb814509f245fc342867905ee16ac0f885eb887a4b820f8d241045201e4363807d0242057c07780e5235205842f6917f00a202cc3918727107e20bc38b873d1aa617ac0f8922f011609246c041f180f201440598727105e1d8c391883f0f061c5c114800702b6080c149917d0c464b1c45f81f107d60014168808f049235f22f5c0511b5e367448d8ddc8b571b1c03e812102be03bc072917f0f1235fa27cc0071bb20d046e38dcf1b8201e421e84f909ff063c00a84bd1b5113e610180d300fe001c0ad805101661c8c3938729107e20bc40c870b0f061d8c3f484f91b520b440e381ed0c4607042d544f98406034c03f800709f2009c11282290526192c6e844f980fe001c02884f900c200bc01a81cb005a0d846e644f9800e048425e8dd500a204c416584b103da154c6e9800509aa0192195d2d31b350c1659a8dbe859b38346f885f11c3d02ae0a2844909fa11240a2800702421b1c166807d22fe46a40af816101de13e413c83050156063c0c980151b5e36546d684ab006647246dc8d7d1bce1f4411683d325110c160a28449059a01f48bf81210bda1b1c0af80ef09f209e4072832900a20c146ed8dab1b32378c03b8133024e1ce439f883f10321c2c394832b01650c1622481450daa1b5c18286670c6d0c1622486c702420514166807d22fe17b40af80ef09f209e4072832900a2169c27f8203060a47e403b81c30ece35543f587130e820cac6da82d102590cae0a28435065513fe0a292a51b5e367470d8133040e467227cc6d50dae4742182cd9b0c5a36b2166c329000e371c6e78dc101a6080c16684bd095636a46e9818f05a204dc8ce42cd800e0c146e281c302b617ac2f980791b8e080c0698d4f00a2)) (q (ReplayFast.packedGroup 6 0x28a04fc07b013d10060408400844f01fc113422180fe0882111c07f0445089603f82248a271b1c28945158d8e145228bc6c70a2d14463638510813b01ec04e409b80f6026a050c07b0141056603e815882af01f40ab415d80fa057228cc6c70a311d361f380ac8e97001c90f473f8d3a452a39ec04121c90f8e02183e28e73001c6ba4735800e35ba396c0071ad51cae0038d688e53001c6b14727800e3582392c0071abd1c8e0038d5a8e33001c6ac46ff800e355a37dc0071ab91bd60038d668d7f001c6b9462d832e4682313c8270efd189606992148be71ba433345ef86aa1b8430c81e68aa3036c03d809d013606dc2a881b48bdb1bb485d45eb832e04c22d6c4eb0b571a7c35a45518dda42f2282c22922e913fe30e842689fb062c02a82d1250913e601483c087d3066c2b881b68683157c239851686571fac3cf42ed84ce062c1859181065a1d8c417879a85ab063c8ce42cd8f421ef210bc71702bf20fc3a540ada3560056056801500fa001c363819502be006c8758d6b1ace01e40ca91a902ea05848e4917f000e358c6ad92311aae356412e8053031e00dc166808b0e32210439282171ad90b360038229045a49046b040ad815a00548bf807d0d8e1a1433c819502be009c6d882f306a649da0f8c029075902b6363801500fa06540af801b01c645fc342867905ee001c05680691acd02b6363807d032a057c00d91a902ea47240a0878b22fe1a1405682c88167001c6b240ad81c60d4c0348761000e1b6436b8d5f1ad6356c16883eb085a2f3200ac0b3015a498c1668015251a05140038d631ad61b5436b8d750cc607c2166c2cd05aa498c0038d6b255a35d216ac015000e4a3417642cd800e0d0400a82cd24c60b52194c19701910b5618582d504de365c00383531ac90b560038d6d01c61b6436386d71aae10b420588d9181a43740cd844b1c990b3600a928d000e35840208007251a44646b0422f8392079a0a2c4490b59005600a80b3800e49a200ac015015b001c9318d66810b09e4320406b808201b200ac145002a02b4059819b045e0b54195843d0daa1b5c3318329031601d400380851abe482c6f280df0c9606d40de91ff0ac201ac1e184610f9a1e84396895b042d021600a80ad01661b5436b8663045e066c16a832b010a001c34286791ada192c25e82f71ab60b445f8408581be0212117c18b00ea0cfc16a822f0656498c03f80071abe01541f491e2845f1b5416a86d70cc60b3493181f1800e35846b6830b0be230aa059c0b3028b001c1a040b3845e02b400a800705aa0cac0f880b324c635c2059c43d0652062c34286790a061d8417b8197028a01d400380b301b606d40de816102fe15846ac855101d21fb40a687a10ea902ce3638931253e48c405c80b3037a1ca42b0840590321fa42a8422f800e08bc1a0d2631ad508be36a801506b202b400386c703e20b541178d5f1bd2140c49880ab068108be16a8055068202ac17c822f032e01fc0988027049208921a0c43d06560ca40c5807524c60d021f7cd170c46344a1a0c00721ba35c491880b30e5220643f4855485ab001c9318d7483e31a1433c82d503e20bdc055822e83e302b4182926303e10b5600a832b000e0b54176432b800e498c6b142cd859a4a3c61640ada56a02b2182c00705db498c6b040ad802a001c0568d6b1bf20c2c0558df91c1a1b5c12a8d8b045a2d0216ac30b002a1b5c12a9263000e1b1c86e8aff1aad0b4e39480b2815b005493180ac842f10d491140ad8652062c03a80071abe35b46b08d6300aa035c21a830b038602cc39288410e9a1dd410b8229045a355c03d804722ea036c6ac809b01d205840a54015802a001c0908d5c802b005405680071ace097e05b916c8243010488c40ad8d0a19e40568de305aa0482056c015033602b20adc055254502b6342867905aa0bdc056927502b508be00386c71abe356c86e82d282b7056c1858305045d056e6ed8dad05a2056a117c6c7174a2e8c2f892e6815b00543428679015a378c0cb812185ee36d470a82d1259102b693a801503361a1433c82d505ee005400386d90dae1a0c05681210ec2437496d822f007a0c2c12f842707c6130a090c0c5018618f40d382a325ad02b636c86d7015a10b4176830b04be08bc168812085db1b1c6fd8ddb1b064b6c20582d117850b560cb801484bf1b1c5d28ba307d62e82090d2c30ec1005693a8014815b1b5c36c842d0d8e4ba46db8d7d0816332200ac0150a0a13fc6e54015a3b2001c056812104be0b5400a8d671c4603841a9808585da06d200ac6850cf20bdc18580151bc638bc6da40158d0a19e417b801506160cac070808506820b449568dbe860b4bac117c50325d20b446f4408586161b1c45d88bd17462e941f683050be20fbc0758def038608bc096873f0e7a206441786fb0ef21d3c00b8217029600bc042822902c2026c6c94341a55a37ba195c0071abe356c72a8d7485ab048412f80ad002a37d46fc8ddb1b5a380c21e822f000e358407086d90dae37ec0688d83007a0b54213830987be01b216ac03d00f60384932809c82b71b1c96d8bdc82431a1433c80ad05ee001c36c86d704e6056c37f8dcb1b9e35746e08da91ba203841688449019201ec0908d4c82b709cc05686d90dae056c224864105aa1bd403d84ab077210b41848e351c6e) (q (ReplayFast.packedGroup 6 0x1a328d6c07704b249628d4c0e306a60aa28ccc0eb1c7546562008e5f0a6a382a8c6c07908761ee28c3c209201d4606133819323f945fe2b18552a2fb038c8bcc199019145de29d841b0dc145ce071819b019145c683883c920f13e167c383c91f0945161368220a28306647245125805238dc858811ea24317542ce9117a18e1ab2888c31b0689443e29e84e121f711ac8a050f58afe166a872c04f1785437620584091e09397672e8300a1670c6c14590d69e871954731c703107139760cc8e5c9cc33c2c09b8ef69cbb1a7c0de84e92241396606d8f089caf00c4205808c8e3f08b438f4e5587a60f247db471f81161c7c93e4e4f8b760802725c27105513926138833a9c8f4abc22e4e45a50e022a721c7ed0efd390606a84351c7522fe01d88be9c7b01fc13b80c88e630f3424180630e62042a71dc053241138e6027802c9c6f162471ac6a50d1938ce150861d012609526ffc4411bfd38be0cf827706650ace06e809e85570acc05c82aa9c4b06043704e1b8afa165a70bc5390dc1385629c8da69c1f14e424d4e0d8dc61ada705c4730a25381607781569c07126c34385a49c0311b424d4dff86d20f026fec7f7101d37ee37186e0875f184c33343a5874a007c1d74df98ece1c0c32b4df7809210746fac363074d37ce3eb877e9be31b943704def8a6611b424e4da98c0236a26f4d2530ffa165433984849bcf11b42504de5873a12826f1c6050eea1f742fb4de18d4e0bca6eec46b093d376e1cb84a29bb31bb42bc4dd78ece1fac2fc4dd58d0e16940278365074d374e235849c9ba31ba43704dcf8eba1dfa6e6c397223d372e3e984869b8f1bac3704dc5906a121c336913c9b83115430484149b7f0e749664dbd823212826ddc5870b0a00b26d6c5291b590a962368510853b0a741524db9a4ce0d126dbc1af035203226dac835216936ce145823c9b5f1e443554da980f201dc6d44dad80ea01cc18e81709b5720d489e4da98afe17e26d3c6ed0dc1369603d80db0191368e29a85169b43012404e4d9d86b6397c1b181be9b37035406680d31e8536668e787169b2b00d40698209079e01926c9c03d013915762ae84730a21363e0ce80f502ad363630e842e9b1302ec05c863c9b0f03ec0ab4d85833a04c26c0c18f05a204926bfc4730a62155c2884d7d81de06540ba81569aeb079c15d82c89ae7034401c840f011d16de0cc81bc8b6316c42db868c9ae316343464d6f80f606126b6c5410dc135ae1b6836b86d61a326b4c07704c646b26b3c53b084d35968ca81ee9ac70d5c3704d61833247da6afd25b0439071607181c49abb0f8403641a3834603226adc0310792103c0318d59a50e02326abc7150f7611820e2c1970389355613982af0c2a196c3704d53803201a26a8c1a304e20d2417183329a9f09cc15447778eee478427e4d4d818606d268ac26523f930ae29f86e0983b0c2c0c5814a983718548674ba5834a2e92383c4e308d61c1a606c04f074d2f0e41483aa85df14ac36942eb85de0bac3464ba584fe43d248dc91b02112e8e207808c974318648794b3585861a3257fc0b9016e0ce2512c2530dc1269e9108774930b0d841d3495b80560ea2498d0fd03cd246e8e7872e91b71ee497a48bf8906042a45dc70f00c92146224884f86c20f02420c841026121363d686d2909709fc424c4490191211e3038778908b09fc19c4843a1fe166a420c0f7059120fe1c986192252169241bc71b0e660422417c361075520b636987ad068920a61b383650d19209e13f833a8d7b1b8c35e4551808a05fc2a8481d8d4e0bc240dc055117d071e02a81c6903343ec26142ed80aa0bb2408c0772505202e06a89a687ef01e41fb4809887e1552403c073251120062a191168a0301cc2804295852a3542032c05100c90186028806080c70144031406780a2019a2fdc6c10bf517de36085f68bf31b042fc45f58d8217d2283c6c30a0d166634885988b371a442cd414b80ea052a0f6c05503d9023e039808e843301dc10c414d80ea05320a8c07502a1022e039808a87e701e41f941f380aa07ca0f7c05503dd04b6029812c824f014c093412980a604a2095c05302550496029812487e301e41f843f580f20fd2046c0730119122e349848a89131a4c24444878d26121a10ec07704391ab634786ac861b1b1418645098d861422189c6c506250c463628310861f1b1418746b18d1e1ac2242c6930909086e03b821a8fff42cc512459d8d2216722cac6910b29165e34885968ff320dc41647f7906e1ffa3bcc8470ef11efe42387be8efb211c3be4759908e1d62399c82f0e651ee641f924e802f20fc00b47af907e1ee23d6c7af0f591e663d787988f031ebc3c047718f5e1dc23afc7af0ebd1d263d787488fdb1fe43fb47e58ff21f923ebc7f90fad1f163fc87c48f6f1fe43db475d8ff21d723f5c82710211fa641388088f87209c3e147df904e200233bc8510ced1f76428880a8fa3214440347a18f4220723e6c7a10fd91ef63d087de8f771e843e647b58f421ed23d9c7eb10351e7e40c87e88f3b20643ee478990821eca369c84f0da51dfe42686d28ef32114369477590861b4a3b3c84b0da51bc642486d28cef20a433b40178de2005a193c30b0316098c193476381d6014c71947618a8245123aac07f2249087e03f821e87ff02041ff40a380f6) (ReplayFast.packedGroup 6 0x17640f1894092471a7445e491f9aca019248ac68f09a614a46d54911a05e3d3c1169046846723a4488823312c5244609288cb8dce1a7c35b48c98afa1a4486648c7918e3c642048f14918f102c2068fb4918b1a7435b48c3810201ec30c842c917b1b9c35b487d8d160b2243ace430ad121b627486b8846708cc46a48538a7622f2119d1d12402049445c885310da21d47b4887d118608cc70a892a84671a3c05f807b00fe008c03e8523028e0adc18b86c51f9a3c847cf82330da61e6418782d103f23f22461c8b910a64744900812510da21f415b83170d1e1b1403d801900fa17f44618523028e1b4c4d38f211f3e1e64116830f1fb60b442488fc8918721d47b4893490eb22e4429812510da21f44ab8929042a181415b831700f6008400c807f0a5a269c79a8163023e3df2436c86b0362020403f886d0a8614dc487892b126e08541f5902890e31f5c242486d8362247c43188c90d3201ec03e81850202476c357892a90b3184c370485391720494465885910da3da418b868f0d8a21ac43888530a3a434c41987790c0a21d2436c12510b221f4436851b0a4a14748ed891c90db158418b86c51186132443648c3a40e1814491486d862e1a3c362808100f642d441987790bfa184481888678a8610b242cc561062e1a3c36291dd10da21ac8e988c50a4a1dfc3eb87ed10b21494040807b0ada15a42a389110a8614dc46188c708ce219c24249118a4a020403d807d030a14540808f8b118d232e0b0856110ef02f405a81b690cf103c2048f48824b0bfc4b1812510ee219c45c48a9810201f423284670a2e22a245ec6152415219e1a9886690e71774864486791ba1b1403d807f04aa17f436f861d0c3621cc46889510d320adc433488189da126a433c93f0afe1a3c44b82c723de17743fd87df10ce19dc41c84650d561314268849d124921ce362868f1b862204439866b0d32230c465886d23d60c6429790fe90e71b1445e88330ffa24548f78911127621ca48ac6c510ea245449dc31923f5220644a8891110215fc2ea892d8d32432245ec6ad0baa17242f0893b0772240243bc12505fe258c45e889f0d3223744718877106637144424877824a227c17f896300f601fc3fe887706a6095246ec07b00fe0a8c8fc48778bfa186c30b88df23de2372437c6df04a9049609288e890d701ec03e8541023606120a1c53909c2374a092c2ff12c647446da812510ee21bc435801906a60d2c8758143028e3ab4447486f80fe02fc01181f9017a02d403d82c71aa60d4c1a581b7028614c429d892d10de3c4c0448f331cd6080c7944f13810201fc4368fa710e1354e05a8d529d5b02f405a8eac90ef04948e882ff12c636d443b492d8a360c5c362868f119a24b434c85330a6214d48ea89150c2236ae6d586f090ef085405e80b510ee24b4756c531036d21de05e80b500f601f4163887510ca06dc29c853b1246245408280891df104968e882ff12c636d418b86c50452480400c8353069643ac092920d028702fc01181f900fe01f47ce8fc71f963f3c74882d1028504966da81248287080c4404125a41e0d54370801921d60d2c1a980bf004607e4114807b00fe0b1c0f385ef0b46184c756818b10ee050c7998f371dfa39ac7948f131e7e3ce406982d10266049279bc07f00fa058c0448f631ee20b444614f3380f601fc79981631ef521de03f886b10ee178c14490269d5b01ec03f8f7f204a3fd479b8ead02c6080c435520f862e1b14114920d842a233443a869906aa1b842fe80190046079c2f78613122a22544a891fb8a5e47ea437c86f028e2432905c08100f610b28fdc68f23f548262bf8596a40302fc05e8081067a00528fdc7911b8b178c356492d925a21d26dac1b11b6a47ec2a18dc29b6b02fc01181f9062e1b143478611240236d42a08537240e0d2c6e284c90de220d489e869911a93716040807f119224ac7d389369b6b480430883170d8a1a3c03d807d030a040408d92071b8a218c46484d11b6a1bc26e2c68f09921dfc37887d71b89481e347885f118a247c3c890d2a40301ec03e851b0a56149c0c2811b123d47ee18b86c50d1e01ec03e885d1186243c869883520621bc428d8525030a046c48550318c0a24527c5c4cb1eef119c2434f69810201f429991fa9ec73d8c1a58f689ecb3d9409b82d11eed3d9674081371f153d8e7b2830b1ec53fde0108019023d3e9e10a83eb20623e9c1688ff6a3ff0fac2fc51fb88da145a6e1c07b00fa0b1c0c249a78d8a01fc03e83131b86269a8fcc61704a947ce3b387df0b29478e8f188d4a3e309548f6c0bf23d947be2bf91eaa3db02d4158492d828e24b2456d1ed12a2182c45651ed8bfe181445851eb8b2e47a62ee85d5112d24f649e86070c02254249ec93d0bfe24fa3c6c7930f19478e19188f6a3bf070c00b51dd8c0a23328edc08100fa47662398516a3af00c403192870a01475649184c9126d474e46284c911911c1638284868d731a7c35c51d1804202f409851cb817e02d415651c98e061d9a6e5cdcb0de1471e6f98484a38b1a3c355883323871ff43bc866f0b2d466e13a81d103f50496959919b0249124607191b5039236c4352826f03ce0aa415686130b0616941a782b91ac61a3416482f30922060487451b584de20928d9c049013d07665798ae106f22b4a0ebc1d703b2))))) (q (q (q (ReplayFast.packedGroup 6 0x297c2938a6c996b14a42978cb4a66b14ac292852d14c54cce023809ca663180c3008ccaa65f180c3008a64a65b1f5c245458d86e21632995c4450cc54ca63068df49be737cc245532786d2110420053258d8215fc3009126a64709fc33153218bce173c5854dbd8a7e0e7c6de531f86464bca98ec0270052089c0638e5ea627030c0629312a617181c985531b88ea00b298cc3711cbd4c5e3eb8802a62b0dc41b185a4a627089c0158e5ea6230e4c4a3530f833a03d40ac530d8fda15b2985c5d526131de4983c8330d613cce7998e5ea60b37cc24453039042194a980c4770d194bfe6f48832a2e345c476547efa2661fba933c44524cd4bf606181bca5f715b43f9c7f30d614be63118d048ff31fe440785f8a5ef13cc2bc52f5872a10c2979cdb921694bbe0ca80c8a5db0a8c9334dd78d82375a975c6070da54ba61478df8a5cf0dec89052e586f643d2971c8330d554b8613c8660a5bf1a4436086010afe375a7cec0d51f39000e12e8002883314bc20c52dd89ae3c626b4c18b1ad1043601d810ca5b711148ca4df58b8637d296cc0df00d5154636b855092531744494518180aa46028bfc43722fd4a5e1319296a55b18049565155863245527c5c51f1f153dc60c68f709aa718046a94ba381a22e8a8bec27122f94b5e30a86669ac3036c6b04d5b81a2356a408c26310210fde21e83f69013064c40448078062201a440c53911010fc621a83f0a3bb06848ee523b834248ea8eac54323a943d630090f491a317fc4684e4f84fa393a969c1a5104d361607a8d848a03033428051e780ea1b1c03c91e6a5a31b1c0ae8029234e031472f819f0029434e34790d290db1b94436424d88420934967809f003a007c11080c708014b3e05c80bb044200ac20052cb89da15e2964c8350d594b1e271849aa58b13b496252c3a5862342962c46d1c1d4b0e40688210ca94b062e3860f1c354af613781fea577083470d876b8ffa1daa086c48302194ae60e481fca56f181c2ca52b58cae398c3584e5d86963972959c35324bd19960e18664a56341dc84285f1205d4ab61be90f499b3336495686090c0e335a956ccd91a6618346714cd98bfe180c3008cd8a55314e424e52a18bae4a82953cca90c4632b2952d2a50b92178c56c52a595ba173465352a3a542327c2f18ad6a54317942f08b0ea5330df41bd8ad0a51f32a41bc8ce09c8b00c472252898c0e167449b86549b2703646c95287807e43a2942c9f500be2c7a941c46d0a2549de0d08e04a2ab148c8aa526b8d1a20a4934c58b0059499e375866287e30d7420483f08eab07443aa4e45819a391403051f7832e036c8fb51dd88864772932c0f5231d498615486170561497e07181b5037a0aa4158925b8a7a18e637492128c6f18dc0638638a4af09bc0fd52558092026a927c1b71b4e06d2925c60d0b2937d634b857d1bea1ab2209c5270825492630690c8a48f14fc250524582ee0272921c51f08ce12121a4c3490ccd390e721856ca477143c0ac5237868e15b43f687aaa46b186486752338cfa1a2c17b52319bde0e9a917c28b245b0c6c1a3414b8076052a914c4f5244f14fc912c46b0941488e41c86b08e87153c3e68742a43f085485752198a72047a90ac1c31035480e1309202a427185c370520f8d7e1b82906c74d0e59481e773840d1ce93dde28f8f76a4031aac33b8830a3f715fc3008596a3df15f42ca51eb8a7e374a59ac5a116693796235853f1bc94776287855ea3ab187404c8430a33306248cc51d38c2a1002866c5250ad140c630985a48f1300d403183810f121c32814c60f0b393eae1e481331f550bf635082fd1179409e30d86e0a04b1a7c17f88bc9feb1b9c17f86b89d0f0a3c1a34e7d9d0e04d473e4fdb8f120dfa7e5c1f3233e04b27e3c5370dc13e7e7c18e7d040e3dca10bc25b1035052e068818d02c6140c5d1821702953e7622d88bb91761f2a790c03d1e413dfe88183c09efb11241e04f7b818a02ec0de471f817602e4320471d86c60ffa0a5c0e902c60532001c30b045a1c740a5800300221c7a38ec7530ea21dec38e8811000a022a7b8c50302a13d8e0c9826b06591c7e12c871e9e7f0624075812c9e6f036c0bb809a9e6711d41b8868c8ccb09840f946618cc21b6c3324f29831e04b2790c0d900d93c666dc86b09e2b139c2bc4f13888a0dc42004ead83f6008c0644df590661ff42ca47e18fc205c26e1c46b1b6b1a9c3464d6588de0ea26a9c37b134f15fc2ca4959833238f24a6c6070a4a131c2eb894986f637a2240c6730902166a20cc31f0831251e2c185a4928310443e28802927716940278df48833184404487670f861062468c6230b0217d2466c61d013209521cdc389073600b20f8c01b03e1224e7f990070be2404231dc899017e008c0fc823311ba049431d88d1112e24a44a4463b913208cc46e8125119a224c06080bf112a18ec3119084919b226411988dd024a030405f808100fe233481790770c76251c2f89084919b226405f823311ba0494060863b017e008c0fc8929119a421249bc7f71045233631188cc925307ac80748998466237444c895e913b178c2e488929133226444e85cd1299226611988dd11321a744af89630bc6227244cc23311ba049445e889912b2225c2ee81e3127d226611988990baa178c0f188909133049445e82331132) (ReplayFast.packedGroup 6 0x2af41918ace980b134c60253e7a7ce4faaa2fcd49042a30c2a2dc0491e42184c0f1945b01ba027c154841d018648346e881bc894b129425690fca8bb1a9c980545b83c61984024871f013e0e347be5391a7222e72a2cc1110059515e15d82bd005951565a08b85173a2d449c686c5062a51146d5c68f275236aaa28c2bf28a112ce25984a90d19514ea11943aa8a30b04016544f8c821982a26d04f1db2080c809544b84fa07ea8add15b0029510e81c908d06163fc2209c5272886104aa24c19b2741511e66983eb1a1d511629285271981510e20b84510c0632b2979c323062a4bcaa20cecf208e080c807543f8d4e11dc160868ca87b1504858802d022612726e8c53d1ba14eb6a1d93af275950ee6598d0d098e34aaa1cc1830dc1219e04c8866a86f0c5418954358a7a37c2a15c0f101e61a32952d42b1ff6081c75b4d8d8a863632652d2a515b632942e88caea86714dc288543197e20c8c6174d1f960e07ac68f542f88f6144aa16c6091b5d50ae10282091d3950a629e8da6a84f275c2678c92a5db4d64976542584e60ab21fcc3f921e543e621683f99b3a0fe487c5423a8461334268898ca8472d5426c8990a8432dec268899a9917322c26684d1136d322e64584d913a1274e4e984cd283f13444de49d3991e13644e9541d8afe4322a0dc6a30b7d506634c8bf0a7d311149f454178bb617742ea8ada8fef180429587f6a82b1a942df4df586e637d2a08c37d282116ae37284e90b5543d687a9242a8271a7437284f30d6950461bd8c80a81f150424e540d8ca245ea9cfc6c10a424e7aa05c6a30d1a49a62c49268a8134e1c016498389a2260aa03c541098a43eaa02c4d113bd500e2358dd30942138ca00c04f07524ffe01581e6a7fb1a8c93548738afe18044395223a446165a577c52515dd4fb630093eca7f7138c6e953f9809e24c29fbc61508614fd63be87a4a7e70a2410853f186fa4cb495652238fbe488a496c57f1259482690486b0a7df17749f647f78d221b043fb4b758c1e18045ba53ed8d56482641987fd24114c5e18082c8a2230c6c4269110a1eb4c5c87a4405880a0b4a9f5cd0f0a3e33e29f4c08101914eee9dd8d28a7cf149428e8cf2a7cb13946e953e38812492a9f0c54327b94f7e1bd8cc0a2c71b8c3509162a2971a7c275914a971313ac35d4b87970e17fc302860117114f7630a8dfaa60708fc3c088048ed71dac1084937926e195a4a6c94d260516be2c0869b0c4607ac2d74f33888a3cca9edc3eb08210f6e40187b707b5335e41483a896cb2d9466b53258d224c929ecc101098a121a9ebc4c3088e157a9eac4d1090d4f4e23a90d4a7a31a4c9e653cf851e2d0a9e6c31b26861b4a9e5c69f05f61aea9e4c4510ad94f1e1448654a78b42d45f352b588aa178c14492b4a7870bec8a953c198820c6c5ae53bfa76201240c2539b88a24e6a9dec39b0b49207e14586548fa31f4440f53bb8c4634829dcc6c11a914ede2218400a76b1b043bc4017802e1ec41c053b3a76618443018b74a76732ec3028b5ea763061406d809ea7232d742e78b929c6b119c85b4ccf8b0638d2643cc730a4e321a5bfc6c127212d8e5bf86030c0a2d8a5bfcccf0c222dfa9d7c4c9099a13444da53ad99f2134c64753ab99f2135c4e94343850e0d0a16ac26705a204cc06982d4a7531a6434b8beca74f1a3c6d545678a3a159c3f78506a59b150423592cc9adf01f46b74e4180f239029d2c203042d4e8e06380bb05594e860c280db03794e7e3ba9133216d4e761ce836308014e369c686030c0a2dba9c6cb970c22339a5b5d38d0c0a17fc5cd4b6996d2180c30285ff16d54e6e26a8e42a733184c6fd53978b0e160c7bf539588d6139424d53118c324c429c9c1410a114e463618d16a6af1b0c9ab538f8ef21e941a3538d9a8e182c5cb4b959bea2e3a5b4cb6919c618445ca4d3386c6437a5b4c6090c162da25c3cd330c16181c5c3538b8d322fba699cd330c1e2e529c4c04501354e1e352858b0d194e1602280dd01354e0e9c1851d0a4e33229c1ccd30a42343a9c0c5db09a64dec2cb4a058a3a2812522ca450a3a291a6d7c68f1b5d4dfe1b984a0a6fb0dcc88b537ba18e1aaa9bcc5dd15d94dde34c9248a6eb184c4a353738d2e33829b8c6a30d194d463009350a6df11143304ccb9996149c2948a64a6db14bc5034ccb999614bc53f536ba6d6334c2978a82a6d7149c2948a68a6d334742938cdca6cf14cc2369365809e012c25053398c264ce2976ccf30a423302677c61725d929ae535851d0a4629b2535ccef0a5229aa88bc601222e269a9b1c60f0ef121c64388802a6b714b49ad51578a86455a9b0c51f0a5633129afd33706b54d76306837d238d4d6e28f852514ed4d6628f852b19914d5e23391c6a6ab0df46f453058c1a0df4982535381b6026a9a8c605168d4d3e222865ca69b14ec2bc532da65a200a9a5c52b0ecd4d261548660a68f1f44418523d8afa1a5c91e5293a526199a94dd29b0ccd4d1635282f4a6871eb43b6534181c6353415451c78d26471a99fc7d90e9204fa99ec69b0d22170c6cf533b808e028a3fbc7f70de14ce6371865c96cb18045b25337818e02ec99b47f78fee4ab266bccd70c1e18345b44cd7970e184466b4b658c0a180c5b2533785524caa99ad0c1047d32d6044877f0f8a105a52fd335196a)) (q (ReplayFast.packedGroup 6 0x1341d34db99b721ab2a16c5c9285944e62918467020a121c89c9154a53709cc8b94fafa53619727c4cf891d9604cc7d7549980f60204217548d80fa020428b54899bfe109aa43c12f28f34d24261545d825e0bd2a2ad45128b950ee172868ca73b18d433040d981b2027a9afc585071e16929abc51f0a562432001c0cf0005157629b855ca66f147c9ab515b8d1219ec179455da866145c2ae81a10191321e64385250a5631da048c1e3012143ee31a8226a1f302e497e4ea9832a0cda6ead47918e135561ad80148de712bc6b5436b8d4e0daa0adc1e51aa90246a448dd5098a056c9ba804f0122077c08d849d1ade42c2048c15b1baa1314a448091266e4dd4309804f0de62612396c2b91c6d056e6ea84c5291243ec6ea84c529120244309815b266e1bce3748dd10d8e43e42bc415b9baa056c04886130e5a50ec3748dd10d8e07949af9107002a1bfc72586f30e511cb66ea815b0122184c99b86e91ba21b1c00381e526be322c883915b002a1cb437f94810e72392c2f886f31d514cde9d68dd48473085411c50f38aae382a6eac6131baa1ba40ad8091273a06fc879838d266e43bc867539d8c263754374815b01223744363935f002a2bfc725806b27231ca437986fe9f4f1b143608c2c9bab37540ad9489023635bc8169391074651547bd939d1f4d5156a44811b205a056c7bd83c0a72340b4250930188e24352816c38f08de12826eac15b1baa31c46868d2b163e1a4c2928b9d2772352430293cc9e9b1a8c9804dd5a9120244309948703ca077ca40948d1e9a10b46ea4f4d858e13d483f902d208a3d34116949a9bab184ca4481e51ade375434494610b493756a4386131baa4dd42d28585287937560489489290e079488384f50e6a35bc3098dd502b6168434686a327a64e44a4c9454a91b184ca4e936f2919527649d85852939527e05a80bd03795116a228cf90a56334aa4ed0df080251ac881524d81024932a4dca9d0bce2d72a4cd05b1ec208b4a409038a92f149457c54958d8e51446da54938a4a15b2a48c0b5017e0aa2a47c0e303795236a468585071a1692a46c0811cbe4354a35c11102aa06129c8d39128d6522e2f385cf162d50be0aa942e9b6b11cc6da4dbf818e36faa44c6dd075e14f4a43c15b01c646940de54858086441aa41c2870421469606191a4a8a70c545a04e4b95fe392a9f4c71f1a9d4ece02785a49b7f02ec154415b83621bac048861302b6150437086c71b7e0a8c8dc93ae9b7f1bac30985410dc21b1c34181ad034e01ac37f93b30e521bcc00a8dbf0b711bce8c586f3045a1c9a9d9c6eb0c260a7c8d5801527d219725d1c0391745056e37580910c26056c37081e309ea4ecc93187350e521bfca29822d0e4e52060e58224a7671b1c8d593afa22600520adc0910c26056c15181dd04aa089c13c8cee82b7056c7f0c613180b1bac333415b89ea498c0bc8181034e150c29b851b02c249d41a9834f16fe30141649153057a056a602d45328764ebc9d98c0482b749740988ecb1fc2402c8168f8920ce3ebc099815aa7670c5c347828319164ecc10a90c2980b301460952f1881e320a926c363005930162648c04a1a351a413f921c8cf3039c093409181221bac86881b10cf14346309854102361b8434184a103ca0e740f192f1013d19e604886eb0c26011c0f181ad034e05fc0c184f5013e1b8486886790d0a1b1c92682c927ae0d2c1a985eb002a00a49958e5e934713244d1547f84ee089aa3ed0ef002951ee1b783fea7a751c4209d45d27a50d0e18d83428123104c790861303c602446e881e50a7a06bc04f842728eb0f9c3a54f3384f607ea048cf3328ea01ec02381df21aa515c0888d9708f64c6404881bca8d309fc3205349888e0f0298cc15326313cce0f194690122150c0239475082601ec30994571e66169298cc19701fd3cce33d8681084e4c6479980c72691517ea2f8b9ca8f330c41918bf2a8d3011c0f1841326ea51a404f54778d1e4c22a3ac4130c2616142d2547385722072a38c2b91b6951b61fe8426a8b7181458c543d9efa19826cbc5371b2d4ff623b80fe9b2f11ec0aa8d9725174edc28b4d978a6e50cc289840102aa440a2dcd32b06b5104e30984130dd2078c9454413809201ec2dc8d9700f60124a2d8df708263e9e2c186130d464354a2b84770d1a1b5405686668827104c114838d01b646ca2dcc4130452516c2c18613009201ec26284f50a820e741c78497091e46cc05c80bb01ba2bfc33086670daa088c9ce93b127fa00b4a2b815501ea1a3466786950b7250f45f98c311a9233b47d38d1aa87b1a3c89e883316fe08a49c693830ef21efe18b831b1801104e024807b08261efc6cbc38f03be50f26aad0d528ae51b23dfcdf703c6516c2c1804906c20e9c04887bf0a8602b46cb8d5504de506a3dfc61328b601ec2c1836121aa044402494570592199c36a945d0601104ea2d85830c2601241b9807b0106131427a8541073a0e3c24b848f03c646cc06e86670daa4ec49fe802d28ae05543468695173a44f441987bf170a2e5c5b78b7d07d6104a9fec027039a4ff2a37c6a528a21a32945c66725264a2aa36c111059151ae1148c8f278232b46548adf192e32cc29286c10c0a1a5c2e88daea8d30374a33c71f0cc151963088240a8c732a42e88adea8c30d84a2b53eb955a) (q (ReplayFast.packedGroup 6 0x237e937845c916322c446f8e6d040a39a246fc20704123caa458cf4529f239e2456d2a5288122a67cf88a91d0a080c7bc48a99ee6081473d48a583f60bda44ecbd918320c8c629489998820c7418a8a38912f18345a9489586360c7450c48918c064e7a447c46b26e12236313823c911711542b648538c32214a444c75d02dd22162338105090d21fe85a9131215d218600c885d8046079a42dc08100f601fc03e80891e763c741f5814711bd215e3748e1690a714fc1ce94988fb30e5c7ec47d78a7213b46ed47498e92243c28e890c8e931484293892a8b2713b4954442b818202fc05e80b5004a10ac0de81b510ae164c309833928fa37422c9c42b2a7e164c47985dd110d164e05e80b5085606d40de853d1ade046ca9f89450bba2234aa2842b017a02d40de81b50a7a35bc080811b11d20c5442b885310fe1b14a9f868f0b26218442e84672609164e34784d10e92121c245866d0b264e9a3a4c7d90fae1d243bf813f0bfa001c6e84857910a551405e80b5085606d40de853d1ade046c444887f03c622b408088e90d8a54fc347885710b623c447788a109a2119c18b8dca9113020403d8ba090af10ac05e80b5037a06d429e8d6f0202046c474831503c622b4362953f0d1e1b4c3d68857124a48bc45248578d8a0c54456868f0de21f4c42b86c5062a1a3c36987ad245e257a42bc85711524f5243fd357123a1484485442b804624fc00c81e7113252e443f893f05f2551405a808100f6006421580690dd6184c3708015069e4e42442c8912a7d21fe05e80b5004200640c09219036d10ae05a801900d254fc34780bf055a22c44478895112e221443f8215113a178418b88892622222c1f590c50a42192421548b1aa7e01fc2f188b11d560824811493faa7e23740f18891a3d222442f1893ea3d347a4a9f5545817a02d40408021003201f47b49545036e06d408f85310a2e1a2ca5c81250591551629b91daaa7f54fc4b15543810201ec1c98428aa7f0064010953f004a550c0118f7f0b5a1b9ca4f4f73840e08247b95543aa86248e17f8922aa8754fca4f5541816a06f2a9fc5ab12c554f636385310dc154ee30e90cea167182c85951f980f601fc8fc5539817a02d40da5537817a02d40de853d1add54d605e80b50375238e05f80bd067122c64588951042a238aa99cdff085954c630c85a49bf7185c6fd54e58d82180c29787789b4700a423c8da329ca14429bdd37b134d315653e85291a1d291652285290a463152a97c0dd013954b636085ff274d54ae18f85290ef154a61be89a6a18f431c2cc55278aae15e2969c34b25a544863039120aa4b063c33c54a581aa52926dcc6991b71548e67b84d7139d276e26484d113b5548694d865c8cbf18d432f551f8d4a0bdaa8ec21506255346a6892bd0cbd52fe31194bf11a1546e14795198646545e362831521ad54561b7850d1cbd08e618b8238aa2737a4971495b803a256a051c045014554460f182aaaa1f037c0db465788a6195a829c3c920a5543629f839d09355156a2a802ca537112c94d4937926e167216bc1eb05ad319e5a48c67042a2fe2a85ca97051e2ddaa84c0d304121944a6f55078a6214f40ac40d9807a0362a82d47d06c60052a81c1430a721384026849aaa031a646e254ff81de03cc28952c78a8212827ecc46b258d301e03b80751fb1300e10a8c0307d6301aa7ec0cd00c9398e34d81eb285d1c2685783230e11350629f84a29a6f0de49254d2d8d2614b43bc4b0b961634dc5878b1b0b822c52589ce630cad2c2e6968b13161a17245854b138b8617545894d2d8ba217742f18d2c9a6f350469b85cd1a5d35062e385d91a8153ee2ef8d36a9f3080c79854f78412019aa7ac025075153ce018808aa9e303ac09354ef81d60532a76c4430a1e1c72a75c3670751075e0eb821ea9d300c403154e78c16181c5ab54e180365382187c2b7061d53960d08156a9c701dc03a8f1ca9c300a41d454df84b20a5aa6ec7b50e41536e0e8827503f14e860cb93a0a9b3037c0de54d7845e535615c82f900960b22a69c363276d0b6e029805505b5534613e81fea99f15642bc54cd89a214b49d354cb886a11725c4c69f171153262968105091547162ea86070d2247143358669224d531e08d9152a98b1a1c289851706e24edaa61c6c70a6e37ea99fd33f0915530622183fe96e31a2c33f84c29327046c6f7499196e2264c264899097072de45c184cb13312dc626b84d116e152fe2048652a97b188467754bb84ee0cf2a5cc2f922a552de29194b586321de2a59c2b70a520c640b883230eae4884187513b8d8e44ea984c68f0a5e0c7498454b1809e4932a57c19502ad52b630a861d0555053e06b814e859f014416754ab832219e291dc0f524751cc6019873086a30d4437052838a664a0a4a6c4570c0e2532a54c0d300c90b5e15b82d6a94f0e5c81850ffa1fe492a731ce630d5951ae2968dae8e0b1c14355542f856e0c8c16b52f78a764bda94bc18b252d4d6e29b946a9b1b02646c64a6ba6b629aa4d3c601134d35861a58d60a1e714c487951258a6e50ba700c5331c013d9601591249bc704cc7b2442b8d82378a214c42b0dbe10a2a52c3c9006a018a8ccc07523314d8e3489362a3871a448e142a185420a6c06454a38a421bc288ec04d223a047aa50c03f00d952763fe859ca937) (ReplayFast.packedGroup 6 0x3e4aa491fc85a700840a2864481ef00840a280f71dfe0cb477d82d323610c9e90a8f110b7607ea169c0f71dfe0cb477d826f01c23bdc0c7807700a647340138433088e110422482d324b23c347838f1125561ecc2f88f63059618c42d38200843b0cac7b140f781ee3be407e80fb004e35ec1968efb0b7a0c9c0708ef7031e4734072821c865b038477b818f239a0394168821d81f21e6c19640f9a3c204b207bc0e11dee063c07280f702a213dca9f80e501c23bdc0c780f702a2473403b84f701f23bec16881c30f0a3cfc1f68d5e81f301dc8e680e11dee063c0298141043a0b4c88291ad0f66009c07c8f110e9e169c8898f0f1e0e19242f8862a8e9f038477b818f239a03940138785064f0b2c0fe40f984fa16ec07c421d81c2009c10e8e4f05824ff210ecf11087a54fa07bc0e11dee063c03b8053239a1d3c3a891e105a603dc77d821d04fa4992166cd951e1d08760708ef7004e03e42dd926481f308041658f3e81ef1d4c195877b0e9e1be40e182d1102207b4143832681c34734072802901ea3be403a80e1059a03dc788827304fe09e413e8eff1e063bf477d8f730616015425e8f0d25b63c1c7b8843b235d03de07080f71dfe09bc77d8055059a03d477c8075239a03e488d9549252903e607a8ef901c203dc77f82711e0609b477e830b04de3bec0e182cd018e47340728029240a46ec10e81510be2555207bc0f901ee009c6bd88f11df616f409781fc95fb082478748f19ee612f4786843f1cf60b341fb8f0f0962206e1eb8f0a87ef23c478742cd81c2031c05c80f51df20084057818d03163c347818ba524c645f413d8f111cca3bfc77d8203028a085e10b8f0e81c303d477c80e1031a3caa070c021028a0b340648e5907ee3c449cf8eff0c9610e407080cb22fe3c0ca7c8efb01ea3be403a881b07ee3c44a7c95451df50fde166917f1e0603e407b8d7b0b6251a2070c021059a53e477d80e11e1d0b3657e94f91df65524a658efd086602ec8bf8f0300aa03d477c8075239a111c22084491e1a3c1c788818d0a0617a416683f71f2a39941018f011aa23bfa57ed4cb1dfa03d477c80f9088e11042248f0d0a323c1c78885030be22bf28bfc0f51df20394013917f2a9e1d44aa9844b088a551c7865553a2fe03e407b8d7b0b62554aaaac4f71cbe3c1a070c145040a081c77f80e11cc9554e320917eaa8f3c1c7b8830b2a8d554672f84010a6a144aaa7d54901ea3be40c594f91df6015403a91cd05a65536795954b886e3c228bfd17f2a9352ec7845547844e3bf28bfcf1101ea3be40c594f91df6015403a91cd22360b4c3cf80f51df2062c25e84b11e1a45fc78555458b523c3a88dc0f701ea10fc88d8f0caa7f444c78354f9a15e53e22dec5b50b7a1a32a7cc02703f14736a7c8257004e089c77e8263239a3c0aa7ccefb04c23bf412b94cb804e089a48fc191031a064c77b8ef9123e3c0a9eac1c91df51da62d48269040e07bc3b487a127a952a610194a8a8834314787425fa36a3bea0a2c25f028a3c241ea8f0e828b3c240a2843703363c326f6c3e100d5051678494bb2882051477d818724c606540cc8e651df23c0c03a826721c637b2a5dc0d51cf551062d381451df603140618f0f0b52190478850e3840e3c3a384c3150e1123c6103826911e1212e1ea90e28c531b7c33341459096498c0a28f111dee18a4732529787aa0354871c437059d212e0618f0105ce459212fc25f1cc918a678080530c520354784462983323c0c135819b1e1a10fc0ca8ef900ea061c06182d30bd24aac3d086290c5e169c0ff919b05964a5c77e46298186190c8718eff0c963c2210bc42b019238f413d82711dfa3bec77f80770386212c0698629042d4f5613484330c5d4e7e071832887e710d41ae83f2a2ff45fc78453578ca223ca982cd6b078139e61e183cf07820d84782484b885616a44258f10902f3c44325843901ae169c12b80c70772205c77b8053031e4c1477d82751dfa39e48d65305831e014c1688fcb23fa1e1437c801103e53f2e006800f1f95205e1de8816a57f07cc8cf8f3ea4cb4854788521982623bda90ac4391e1147a60d294baa3af3bec8e6d1cd1e01038607080c8a2f701dc13191fc9c7320a471c5131817202ec31f50dd81aa0192862c0d70ca21182857c2e71e013e7e22195149f2b0d747828f9187be01ba7bcc07724293dce06b8f089e3b143c88946298b52081490187690f4218a42f88f1d1e0d18a632485a904b618a240dc25b00aa206c8bd81c1038608a410f8efc91e316a400088f09e3b444c7b98f1d1e053dce0c9818b1e1a143c77c4f1d9e3a3be40c4818d1e8b3bdc795c4bd1e193c762878f0d03223bdc48fd2651e010006000800f123d13ee77b8e6109f539ee9318e649cf31ecc317481784d610e41e084bd0962169c7868f0b032618bc8bf879f102d25c64b68971099225da736d1531cd3012c08f4e178c1e18345b74cf589a2135c67a4ddb98d230a41918bec9adf2fac6328323184d2e8625784a70d192e0e5a88b3106462d0250cc4b50976074a4c8c9a1257e26c24afd0b517d524fe4c88b8292571a9c26149258a86109a48ed0dd1f21243e4878f95081a3c22487c40f08123c1a45dc0d5117623ca486c04f0759242e06691d691e71024a6548f184d2081c6f648ef81aa0f4c23092af00c5)))) (q (q (ReplayFast.packedGroup 6 0x1e478380771dfa000472c80010196498c73283c9042e1c4c38a86fd0f763c3c104865108ba0a4c2038229259d085e93182cd1cc907ce01a8ef7031e000406592631cca01443dc870b025207cc3158efe83e7000405a80051af63c0416e82e9025b072471c412981c6000207cc03503d21a9c15c82f6806b000407184b11e16498c732803507a63c2201ac4bd1e1a12c478592631cca3bfc01a8efb01f21f2c78484370ac6510201ac005028a42bc0984001806a0004223891f1e1900060f98f03006a04b49318e65000204a477d8203028a09d477b818903223be4786807d174a085c78842759e1204b40948efb0002498c73284b1097a3c2c78683d30ac603e43e5944083e700d40c781931e8900d6784812d000204a477d825b24c639941018f73000a05141698efd04ea3c1401a83c904020b3c3858079001e470478381ed08820b2c71e81f284eb0b4c77e807f1e1204b400081291df6096c9318e651ee601440a2836104ea47f403c8f07088238f40648f0304f23c4440b81291df655144a5427585a63bf403f8f090002051413a82ed078238f40648f0304f2205a176c00102523bec12d8f7324c63994028812d08823c1c03c85e90f9a080c2238f0d231a1e0c78484491e22192c14b833f0aa615847bd42d39e1204b400081291df6096c9318e6504063dcc02880771ef246b48fe85a70f661c3c1008f0506c209d46ff8f7d1e0e3c442f8922a84eb498c732800102523bec1018f090e1e080478283c307ba03e2100c03507924372096cf092a963c3400081291df6096c7b992631cca080caa6812d01ee3c0c21c84351e223c1c0408ba4825b12ac09641298252080413e8f1100023c24325828324c63994787866104120f5456d4129840209f478880011e12192c21c82751dfa01dc13d8f0304ae02fc7b992631cca07241698f0f02523c341dc81228253498c7328051000a064c42587b9005e1f1c09442d3a4c6399457e800084bf0b0c71c42019e120514787842b019220949318e651e1e0f54000865104120a0c2dd83b70cc22b6a000ceff00023c3a0f9cf0305a248620f7c035079222ea070c3d30ac6355c86e40018002169c12f8001085605142d48f1100cb09cc4244001a4c639940a28d7b0002081c77d8f0104de4aca000c1ef1e2210ac9318e65028a019477d826903e637240648efd2a9209c403b92031e061d9437c879f0402038477b818f05a248540004201a4c639941eb8f0b095648548c08f0c80cb01942158145077e3932032c06504bd074e0e981fa80cb07bc788842b028a07cc6e480c91dfa552413892031e061d948e0879f0e16498c7328e7924c639940338065006a03847828e6106c20f741e041f3a4c6399478486470ed2070c93a8efc83df05141398d7b25663c02094c02d06c20da47828f07078e23ca091c145088e048c13780e31d59048e2558f0b07a635ec77f84bd14323bdc73083ed0e16473c0fe81fb059609ec095818f1e0503e6101825b1ee600140a2870f0df2019c1958e61059604c207bcef7031e13ea070c005028a04c425e82cb1e1a202417684f7066e3be2053c34f066500169318e6501f2169c00282cb01c23bdc8e6802101ee3bec1688f031e0204a405381910312048c7868ef9088e0d2c717917d1dfa3bfc0e1820303de470438580670956206c787412981ee3bec0708ef7000a3c041688f03069603e48e681290b4e498c73280e11dee00141688f0303e60b2c0a2833283e709c413b8eff1dfa3dcc1018f7881ef498c732812901f2001416580e11dee014c01385bb1b62536c0fc8f111e1e3bfc77e827b0c923dcc1048f03031e03dc8d683230dfa537a096cf09086e3c32094c0050596038477b8027028a48547808f111c9e3bec16881f31e0503e6784802902520f0400282cb01c23bdc8e68021025a3c3425592631cca398407c80af031e3c0c8be8eff23d23bf47328f0b29760f0c6bb8d791e1e53dc32882090e261c5437e87bb2a120a4c230845d0c22159488840f9805204a40968f0d095603849318e651cc252ec1e083c31dee4734072812701f239048828f070e220cb403390e31df504b6a5d80e11dee064421b80f9805204a41e080050596038477b81451e0204b477d82d101f23c0c78881f38696209a096c02703f904a600282cb01c23bdc01380c70176080477d82d11e06397478040f98786498c1fb8e64800b038477b91cd01ca0014219844708823c347838f09032201e4a5d8784800b3c24014812d0782169c07091cd29760b4c78684ab1e16498c7328631025239841e98eff0e82441407c91910e223bec031800503e518c61698f0d09563c2c0708129220a39841e9871107d90b4ea5d8029025a0f042d3847701c23bdc8e680e51af6064421b878500ea3f2c77c8efb01f616f2096c0e1078604b4882871124c639941698efb01f23bfc1f68e6107ba18ae1668f0487db3dcca7b8f0e865b03840138439086e3c447868e4f05823c74a8a80fe81f3009c07c826f064d0b4e9318e65025a4414388874123220f0c8e6832b05a63bfc05480f885a70f0c8e690e305a60192195c20329520b4e00281ec825b038477b812d03223c349318e650253038477b80e509563984094412d81c23bdc072812c8003081c00081c681f3038477b8053239a0394169827104da3c0c77e818f00ee) (ReplayFast.packedGroup 6 0x105469584e319661144886835b25b24a147734415892a14e40dc86dd05fe0b2433f86b684cb13946764087801613946a4400b8f0614cc5bf853f0a72146c347800b1a4a339c68b80870fe230b4a5b860d271a078c69a4087898a4f242718cac80171a3c3c1853316fe124c24a853f0a361b7c262800b082a105c2718c83010e1ac441a826519ba18042a44417898a44f429c85330a7e511c5bf84150d1e20d42718c8304ca33742bf86012701099629f853316fe146c13286f103c64e32043c5db010e337220ac53307d6275c1f586030a7214cc29f94470d1e125428d84c5160210545ee94b918ae0c749cd8566882b14cc1f5851b0c0614e429f94470d32434c9d38833107610543fe87ed1a2215b42bf85dd27c5002e299878300162dfc29f841709c6131424684950c061b642e786990d2e2efc65494b928e231042c193090c5f2b7c2ee8ca08b9f146c9d3831f16ba078c65093ef15bd159e2718c92882f138c641400b8a662dfc29f800b082e18049c681e319b9105e29c853f19a6124c24a851b098a105c66e857f0bb64e042a4c4c50d322f34a3b831d2972313a20bc53f0a663324347851b0dbe021c132877f1b5e1f943368509028e3042132c53f063e078c5b740878b9e16942c18ce080171a3c2998b7f0926125428d84c50c06021c228800b04ca344472184158a660c7c0b3c1e316f9021e30185390a361b7436f808708a634a40b38d1d0afe176c1bc8d370ff6200c3ee87c50bea105c31080890cc62e14151930918bd059e29c808708a634a430193751a42173c0b386970a360c7c6d740878c06021a132c6030ed1021e29c851b010e104420a8379011234740b3c1e31709021e34787c10f8620d43b3831d18be52e49e2400b8a662dfc249851b0dbe1314228877b0bce002c2ed857b0b4a2c42005c4510ef6173c2f086030d1e002c3cd84148017180c04480871c8601cc18c81670ada159c3f8854b0a9220342fa85f904ca18bc40a87a1240a17a4005927c8ef7180c347879b082a1e7c336877b0d551e7e3018e4302ce15b43f790b68f371f0c3fa856c8f071e0c2718a5c8f07139454685390a7e29a4541851b098a114450885e725f51dee986883a8ed3176c1bc857f128234da3a9c31b04821d46145828716391d3e23d847921a91d06a2b947d0d19191630392e68c6313246d7462b9d6e410c1e4903e8b771b1418c93a68b67185437490ba8acb0c8c6dc420b8ede082a2a9c6eb0c2e0a8c33344fb86fa492a1cfc39f248d124633790c8865b1b7421841a38cda19a42968dca8247068c0918d0e82771ac409d87471075083e2ee860f0b2e4d0c40241238d2e344c0918d1113ae2c0410785dd28361a1c1dc8d17192647ec26c805f065a200c3db83d8841f1a5c68989d7160234442ee81e91a2e47ec4028771041a017c27d41238d2e344c34c8bdd092207a458089d7126a078c1dc8b7d1926179c26c805f0246346414486b124f2083a091c6e90c26048c35f84a889231a5c68985832835068e0d18d0e87ef41a4817830b1fc50cb61b9837b19e6138470741a383461a5c6898b010bce13ea0d1c69917ba0ae449a86971a261a541968d190c6a18cc68b81a305f2275c1fb8cf309a21ac441987fd092212a46888d5309f70ee464944a98572160c9e944918dd21b5c09186be87ef138423581432a06383c08a926b2a0a48e457f8ba50985068e34b8d130d322f7415c89350d2a068c67984e108d6050ca818e0f022a38c493541a38d2a1a645ee86971a260cb468c86350c660ae44eb84d107ee124449a81a30b760bd2248c1b315fd0fde15c8de105e216cc83f8e31095251c2196c6431b12345c1968c9307db1a5c199c3b91a250cb64eb84d90bfe1a645ee86210d6220e43818655065a0be462b828f16010cb61e189d7160201ac02f8ece86570ae417c94b906b20bc40258490864f0d8c72f42ed8a5a04146e542e993b6548a16ecfad1f0e04cc76442d39a3a181c69442cf9f120b3c7b381391d110b3e09b81351cfd0b36151835884eb06540db421788d65432100c31f0c2232d20f9c31f0c220224297933483db0e5c24f868720610746399810a828b0dcc2ce412986364d8a091c1210ccd03e600d8111276103de01690b107164b1a057c61d10cd00fe21b81930f7100d613f9178802300fc6ae400f84de4974a5c82a8800b10a430e91130a6a10c2000c00101c63bfc002825d1e06096c8eb4005806a000406592631cca0014057800f1cb210dc21c80111e1a3c4477d84ab01ee3c049698f02801f04a477f92631cca080c77d800f000902be00080e3000a0b2c0078efb1e1210dc78680af006a3bdc00080cb24c6399477f8203233a12ac7304011a4c6399421b84391e1a3c442dd8122801f072400080b9064d0016002800f06963c02007c005000202e40a28338800b000413a80f924c63994002820327aa07ca002c0010196498c7328051006a3bdc781818f000a47f437c91e1001e3bec16881ed00223ca2007c0f9000202e48b2400581f23c0c01a8ef7000202e4002807700f2003c77e8f07039652c478281f303a21c2c8e081ed22ca3bea0f6c2d103d907ce00080b924c6399410181f91df5074600092631cca080472c40f99e0603e477d81f3042e3c1400280771dfa074403c94b11e0d085e000821704eb038c77f421783e6)) (q (ReplayFast.packedGroup 6 0x100212cc47b01fd087e06b83c726ad086e0cf8d86843331ec65c837b19a9075e7868a40839b073450785c3141507362e385dd150d05969a490f082bb014c02a8fa482a307648394127a14a192482b40fb9a1a132c69540cfa8a250ea045c2c9057a454c2f581d71f0e3eb4073808b00f6036c067904322a60b24023840326660734114824902ba40ac7ef8259031202ac76482dd01f61524185900903f209f483e81510e76049a0a8d2052376086c0a885f109ee444c83a40fb81a600cc12c8e271c5241948b3900903861894101870b0e1a1c4c3b991970dfa49f410c810905260a4418c85ff02ca20b2067c08b03ae49b2045cf871e9600dc7d680e703ae03ec11482c9057a52bc7ef8163043e410c067808a843f075c07d82c9057a52bc7ef915304523eb4121925d09fa40ac80491ab0a92419207dcf871e9600dc7d680e703ae087c82180e3001e402427e91ab20ca360439d919701f6042227ec12105b9087e7c38f4b006e3eb40eb828309fa072c3aa8223043e402405c80c320ca0b447ca8fdf02c61d8c60e81b70dda0d623b1c0e712361d8a7cac1d71b0e0b2227ecf4b1f0e075c81584fd01f7058c7ef94af01f60b2260ed18905b913f611680cf1f0e00dc7d680e70117022c38d87330212498c16e440383ae011c9a941d7a4c6075a0aec15d0a6a368ca2b4375870a38f20ebcf951f0e3b24019915302c23eb416e80e703ae3ecc0848fdf0e5e100c8e7815f0e220dd480484fd0c4a41948a0904286eb459ca6d9065183a40aa0ebcf8700660584073810908061c44399871b0e5e0144164867f0d16454c03e81771e9601cc0668e890116023411481d71c56410c837927524ba0dd481591df20113ece16482bd22a605847c381a702623eb40738fcb1fbe05dc7a5803702121cbc20191cf0e22498c7648fb32a4a41927e5cfcb24c63b227e5cf8701ce454c0b0803302121cbc20191cf02be1c447d9906509fa307480494db20553ece1a790430c4a459c8044e2b809e51820ebc0e7019e00dc71581090e5e1ccc8e7871b011608b4815875503ae40246c090649f2b0b248a982bd0bd53e26374853b0cce10b406e8f889f2714ac1be932d09f53e262169255084d2e2e30e843096db2db466d861117152db6307860d16d93df6222871c9ef3132c89c4e638d22181c3c1478d9e221e347314f7389ca085a4a6c5d712992d2e3038b4a9ee30c8c3d18f109ecf0064a7a4f658d2e17443564327888a0c9a7b1c33904e24c8a7a2c12f01fd07760ee93bc887701d4281843b0809000e0b180029e1b3c34528443d887a1e12707c46b1c1d3c0e78181429e8714a44164f3f864620b2795c0ff24d13ca66a58b1f051e31c2788c323061d3c3e53a852919f13c361918a349e17342c2928d289e1318046734f079a8e180469c4f059e0a279430089ec9e0b181c2ff89e284c7099c1318ff29e0735f4879430d861e0c346dc919f2405055e0ab851682bb03ec0ae481f8c16207a65ac60d1969221628f8884801715040054f0185fe54da6d1c3fd1b4508e630282389dff034ca7b4efd8a62533a0a7c439029d365e0138d968007062c0014efb8406461a1f9c40907e53be62b081229def187489d4eada3724e426b3c6151acd3a2606694e89cf700c4a7e4e79826a52aa732c6e525ed0a9629982a484cb05fc1324e6180e6538a72ec46b2a0506760ce91829cb300947b244138572104a727c69728591576239855c9c9b184495a4de380ae378a6cbc01b1b2d390629593f09c7b14d4a364db58d8e36d26e0c5271b8138be2c29396857f0afc9c34df38bb64c826f0c61524cd1d0e3a186789b9f036c9224dcb809645226dcc18929e136c611694f284f309e41114d958232044c9344d898a7618641c984269af71ba49a6427b84f607fa6bcc52706fa1324a894d7789ae1fcc8ac4d5fa5fe1ac2445c5271115212627288489abb1a7c27286b49aaf185c6b647758eea488418742d78d360b5a6a9c6eb054e0eba69bc5411fb10f6e69b837907b5354626590cc9a9b3d0c3564cb58a564d52176c69305d92e9618f860b0de12d2e18e86f095fb0e947c94ae7873a4dd251bc6c708da4d9c49842cd8dd60b3250ccd451a96188c6a44a178c02183c5a54241863e022429790c10481285634886931911276e2c5822692830e4c818491faa42199a40cc46d09c2155c8798d7f06c6363c40c48f18b064dc22d7c5cd0b5d22ee17982f504f6074a433c28f208d212e2379300909311ac6e9849b104f013440dc3610751205e15c93d286ff1b1415b882a807300e41bf94dd011904f602980510279205615c868c90230b1c17a465b8cb6196437048098d120b0415f87f5873640c23f7c7ef142e0c5450a47ef86360c5c51b47dd863e0c745a247cd863e0c6459f47c38d2637ca0abc15702ba068428847c19dba102c76d479b918e3eca0ecc79b03b22b9a3d9c01d004e047a3d0c0b91a9907660ec879b06ee2b5a3cfc117022249a23cdd29903b11e0e36294b48ef710c429a87779cbe10a23b4c3231881043e241810e8b9f03a439845678096011c0c2454983861ddc40840f381e64c6a249c2b90e5a5022246c60d0c0634d220bc3191b9e45520acc0ef02b11056077815c84cb036c043c0450139002e299853f0016021c132841507d6139468d44158a7e002c13285330a72) (q (ReplayFast.packedGroup 6 0x1da45df88990d1e43fc6058ca114ba31042328c9706fe3d0a232cc4108ca29725adca150521119616c8f7086ff180465642d98282051c8798c9283ab075416c90e30d1e302c6508bbf195a1a642bf913d10660dfc2328541023612841b9937b142b177456f482b862e4d8a0eac1b103a90b660ea8791177e1a646058ca1191e0adc4de84d10dd61a3c87f8adf195a17742bf86ab230220cc641882b0c2a119c89d8c9283ab2efc16c81d48f33046c8d892a885b3302c620910f192e327c97941d5977e1e446058ca1191e310418a81d5275a4c7a0eac6e9062a1a3c87f8cad0c0228548a6933d0da61bc42ee81d50f3220d416c4a158a3e14ac6498c830d8e306a3c8ccb3028b117c5df8699028a28543c890ff194232c452e8607052214a42918c971e06324a0a2c45f177e1e4408d8541142a2d6c0a284c51ba505166588699194243fc30386ab1b5e20cc3fe8ca1023606c464b851d0a4e324c641846d028a491a5adcbbf0f222854605811b0a822d6c2628bb9a36212725dac6ef219d2d6e98f8c40942b2ecc3c8886b023615045df869918163284658831716ba477c1b991208f2332cc22f879116b6327487f8ca1177e32c46478a5d0d32181ca35479188be28545dc8a1518162d6c3c88bbf18824eb45da883321e61e4c7884a1598162d6c50a8ca11962181c87f8bbf191e1a643558daf106646246564b5b97662d6c6594bb983624eb25adc45f1816327418b8ca1177e32c46478b5d230e1a6464186ab10661ff48cf8cac8f2332cc22f8b5b193a2efc34c8a150f2232825adcb5b1767302c18c8a5c96b7117c6598c85193a2d6a3c8d0ff1962323c64986ab0c0e147c3c84b5b97661a643558b5b191e285487f8cb122aa324a5adc8330fc6494c87f8c891922147c2338f77248651dc639810106e631fc5ad4bb3942a43fc5de8bb917664c2a642ccb3190a3276a0f8c8e990b32846058c93191e2ed4419831724a61b443678de9196a119c7bb83730202320c41987e316ba31fe2a19178976b1ab434c8bbe97672ecc28f8bb498e720d44198a1521fe31fc3bc918d190a3eec6394b5b96b6539c64e4769a4062eac901876917e9480e6058323177d47ce34891f28ff308543fc51fd8a520a428f7c04f216132662e88c988fc31f8428451e988d6502a63ac5230a5e31d263bc52114a5296652c852f0a5231da52cca590a4e294a8efc4a1222311c423781e120db076c0164f4b817603140da4c7fa22231fc63c440d881a3d1e7a5840b08123d1a7a5d06d081e3d223e0c7c1240e10242078e72881b3d2c83a840d20dd475e75481849acb046c6e692a9009e3592788c1411e21473610a8708a383117c83f51bb85863e928dccd85274146c608d868b262d46be6c28fc2a35b06cc06440dd81ba02827c3d2c1050e20143b88f86a33f45fc4d3519d851e464618e834698ff18343038c7ea30732bc6408c8d2306325244ac89514860c7c5a14b5b8c1e181c5ad518d8a3e14ac63a48978c1e225a8c4c57f26f611fc1bf51878baa1b441be91810cd619b443892b69af314ac1be8d790cd619b4438924aa30711548495181996a4b8a8bfc37323a942462689090a2f302646c6818507ce4e4a8acc60f0c022d62176c4d105d945268a491fa8b2345449ec93c2861b0dfc2c8924285b30c5415b83230d3250bc85a82d909a20c328aac51f2615453634c8290a2933c6c4025141a53e095288dc5dd0b862b62848ccb5260d3fae84e90910a063faa888c6090c1a327287fc6c11959438e64b8c9f89ae26f2646cc8d2822327a860d14d0ad942ee30c81bea17318540df50af832a05d40da50ad822e5162852c6e90cb941760fa94148f831f0473847058cd219c438250438c3217b2766c60d1f753a4ea4e88329cff1bac42c4e6f9cfe3a4c7378ec51d8e052c766434d869a1b826e3c6151b8d3e4e26881051f2541062978290a07f3a341688ed69fbf171c8f74de78a66379a40fc623103d3ef62e48fbc87ff13dc1ff4fcb8c3635b27e2c11b1b993ef634b85ff0c4635327ddc6c3294535e63068d789f6718342be90fe90fb046c43e92c69a5f14e49654ca78a7215e2329c5ff0c46194a2e0c57d0b821652513c3170632289a58acb151f6634bc2ef8ca69f67174c2e38c9e962b2b7458785c516293e960278d749f43154c22f4a2b96420c7c5154e03872654c2278c39709e21ad436d86dd1c053e56a6881eb1d4d3e1e2e390ac8fa316bc3e886549b9b1504251467d8cf619f42788dcc9ed7191c328905c9e5717c48204f2580fa4bba78dc7810471117e22f9417254632742f38b0c88bf117c65794fb1635117e95092a30bb22b72047c08f08bd3c3628783369c5301cc03c8f248a1b1434221947a82b301f485c872d02b1219e2f188669c4f2e6c6cfc28718dd0fce2f883f297330a1c1478b989b0f1a443498cfe811f49bc0474d8180ee01cc03c8f3a99ab185c2f94c1d89da14e42514acda1621282543c00b09410dae1b59454941714642a2472d8d8e1a3423cc47b08f200b21b7c36f0e59246e7dc8fc11e363e847b58fc502963ef2463c6871e551e6e463879b1e2e103c7dd47738c3a06fa3b1cb1b15360a2c56642af81c60d3c15746498a621b94a934625833615e22a4c52726d913f6306910088071a1c993851085bb1d548c582f085231a3c6cf427d888a) (ReplayFast.packedGroup 6 0x193c0a1441988321a642ed81f30b06443c35480910bce3e9c9c68a1116122af454e8317122910662ed81f326ea0dcc2c1910f0d5202440fd868f179a2f9c51a8b3117de114420c4a7994f214845324cb9863e2d1a610c52319891066360841897030c040ad41f383e62e045fed20519612f8e5f1831506362cf25f1cb4d062e2ff25c0c1f30bc317842f38b1c9567348c62e8be3170221fc61041f383e6176c0fd8aab83be4dd4027842b0b061a8c92b83bf066a541434684771c712a9618f831d15252a7e2968525150507ce54f865f03e6323a32fc1e30bb507ce0f985db03be4dd402786a9085602442c186a3077a0efc92b872d242a2a949d641f383f6176c30986eb03be197c9ba9179009e160c21586a303e60ef41df92570e5a435472f84770d1a1c9490682050e512a7e54f85e715f12a7e2f384cd03e5197e92e865f03f107ce2a985db0b061a8c1df86eb26ea013c1b986a90856024430981fb03e62a7c0ef92570e5a32e4552c613071a397c7c44a9f8856176c7d386a326ea013c1b986a90122160c0ef92570e5a29ac58c8699153e27dc9d38605153927de18c831713ed2a7e54889fb1566181418f933683e73e9c3478aab151e2a7c4fc8605062e085499b81f3154a44ec550526f8dd24b5a935c31506362cda43fc21510fd499e37484f497b7147c5ed5265a4d216fa92bc42b24970ef4a2b448f8b42123a922c38d2a613336a15811e876f33341db52378c2625041c98585246d486623b9218a21f0e74a984cf7a64e35fa666c5ff0c162e3a5fcc9ed0c0a265a5c8cbf9199a14ac67b47d78d8234fa2e4c7d7072e13b493983e483f707ec8878b910b92443e1dc81fb221e1784902c5e315bd443e58e85e719613bf62738d7f1dfa10020eec61b03b9438e06180b7055917260fd85c89a7b17245c8c5e30ba2350a57ac0e305592116582852515e9172658b85c916390ede69e860517210e6e2068ad083f737a40f181fa867328442e88a8883f737a430981fb0be61ba4949912f1bd2211419c94b90c2653540ef839b01da354c35283b721c60cc488748459bd2078c0fd86e91bd2184c9498667085621149af9205225d31de00d83a326be10ac2d286870d0219ec63b4845908a45a60f18de893073ab400a48458d5237a404881fb22560ef430986e90cce49b49ba804f0b060efc2159215292a36747c4480982264b1a1a4d26307c90886110826d25c107ee6f48613248a1a9c2158349101207940ef839b025e078c19c81fb018a492a1cdc42b073636ec2d24339885620243539169053b0ec486a41fb853a031c0fd833905ed0a7621588450cc20a7492b4845a896211417b498185d217444c1926509ae26024c1c4c91305495e725925705ed499667b85d115e149563628c18a497030c8d2944ea48b0ee41a441f78d4a18d40fb85bea473444c2559124a46f10a43bd8dbf26dd48ae04d926d28cd45a617c94b901da45a290cc6a7290d48566069030891f123c3465207a6660952902d4b9022a43521a4c349225546c607690d4a33f43542c28816a31b1dec9a78428a313161c32751798e7a3f828b4c2f522c20bca0b2c58502c944aea45946286931aa46f48349012206e21a4c6eb26ea013c2c1861308560efc1a48cb926be11aca379505066244b43334cb9877a0e9a1a4d375073a13d49d6834925b21cd21a4c42b26ea013c1c694510b061a943758613199e50fc09684b905ea0d24a8f4a2186360c745104c91968e0c5c5fb4bf98a4a149c65c4b3396920c5c5fc49d9a25650fa4e6c9d9099227323f7c7ef19220c6418f8b32a2ab00ac00f81e69be72e4c18b8c289bd337a464ccc991be5446e941844302ad37ce58885d11a6132662e185dd162d2b5e6f9911b1be6326456b510f857249c20abc46d0a66055c0778516a1c71bac215912d0cbe03227b8c5250a562b92788c46b1e213d0e34686d909393c46543849e9e071b1c236868c9d5b48347564891828e224272cc31d29c9276e2468cdc84ef09dc4ed4395a1be0e5404b84309bd30ee42ed4cb5803e396264fc6151f11193e08e864e993b15043438d950939324618e87ee8c5f3dec20045db8c5e179c2ed8b1083470c740d14c859cba3212644c6e90856185448f8d7a990b0ea47074c779b9612820d1c1050345112e2258273019131d617c94c696b72d6c639c5d50bba2c72415c6c51055306e30882408c9f0454016425982aa0962326c64d0c9e48da601c47909252ef63608d3497670cc40644b5b9a72178c5884a57863a34b223ac4752815285663a8c7714ad22261be859c8f2f07546594791833245a40db437f8a720dfa283c37308cb1384707437f89c215e216cc6c70a62369a0eacbbf0d321e4423281d521fe302c6508a5d17662ef416c8c970a520dfc5ad42d998160adc5d98a5d0dd614e444484c50f2e0c840a182d91c1e3c0c08085791926151c2ad85232a0a05bc3ab91332442141c18992130b662d746018cac8f2f2ecc52e8797181522266508699142a1ff456f8cad0bba47ea3cbc14305b23c0c080830f19261e5c2918888977b297465086990dd61a3c647852d177a4eb489e85bb106617f43069253190644ec649830d88ce0c325decc8f1942507c52e8c8f0d3228542969253137a22140828c9309161b1c1be8bbc942b20cc50a86aa977b16cc641446583aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x429432f86a906022b040f182ab1566219c6078ac1214a078c55986990d520c04548952d15c2527c714815a9567197c5f18ab29583303c852865f03e61a6435588390fd21b04354830103c62fe46288ac10b5e527c0ad83bd18d12b065628ac115262abc318c3170c6131466288be322d1303e8528bfd8d520c0443ec87d10d60e3c0ad4abf93fa539455f4ab98aca2ae25c8c4e120fd21fe0ed8b668cbf42940f18613181e197c0dc48578286138490b8eca8cbf42943548091214a184c354830103e6197c7188dd08cbf1aa418090a50fae3e240f18699290207cc81783b92572403c42b887f1252197a3ebce292a86056a32fc7d71722197a43fcabd10fe2a72548c31506362a4242bcc6703d62ff455741198232044c6dd46838a72215c34191891c59429685281f30d520c0419a8d6f20d14856101903ca40b475492680ae9f4b046c7d2887ca14b07cc852518987c602ca8bcc52928ed1a0e42b86830166128444092168e0b041429687051a592fe630285ff16992f56291852114d12e06617887f17352ace360869903e62acc5ea86310c0a2fe45c08b3ca2d31b040f98b4d1566181431850818c6e420288dd14d17b629e23d0c7a11b4935e618e831b14252e0619192dc94c32e0453044138d06104a1cfc68b073d05962c18164828b1aa40a241d58d5207523c6c3150f192c562648d7895af2b5c58a464989d219226d8c0cd1b6112463348490909721ac4254f8990d63e22120c86b048141762c5905c8b83181c2e042af84e20aba6d1c5351b45365e0148d969c5316149224d8780ea38a251ec68f1b0d105e36284168acb0c542b242018a5e0802318c5250c61038606a80e088271a1c209410f8076043a248c6c90921173e09c85ce8e6304e43984a2394460c7c18b8a3c96770c645094a2396760c6451150a58d324fb27e1c969063e262a3eec7dd148d2fee7e18bfb0632292a7e1c31d062a28f27b8c61710ad055e0ab8401018a381488d4cd783c2335a7b5c5931101397623581431cba0454a054c17979a14bc51a447f8d1e15fc88b847f0ced26be4d78c51299a29325eacc5117aa341c5bb887f182d37a60998fc29a7b34042968a8499e30b1c9bf859c998f34942928d08997734042928d1c99735184a054c5598aa14742918a8298ff2f442928bde96e745345ef439f8576193c1cf945694f734246968a8a94cf2dcc53d852114cd2dce291852f198d164e1cc83870c9e42c42c941f383e62dcc69e4c59862e2e6a4fdc317153927de4fb89fb063e2a42093cf6b024d2fde1b98c7e947732e451d831d17ed29fe53f831d18b132e618a83191491068e34781a329992b867b88af10a4e2b82648cd091832314c90f8b7a98ef150465c484b8236212c96342b3849e0aca610c1e316d12f6e6bf8f4b08012a5e54b828b15810ece1d9945694f329e42978c20970314745314b39967229bc2958a66967314b42978cba9667138c6ee4981a4b60c0471141f3a2d207ca3ebcb3306360c5459c465f8fae197c9d3477b8c260e4c4a092d724da16143bd4809a6c232dc2908cf08be72f6c5e84339a4d632420f9cb73067237a430985f303e60ce46f4880917024e34a228fa716e607ec4c08dab1be6174454e831715792026309842b0a82529c1cb8c770d0e20246dd45f3a14a17cc0d893e899bf181466f4d058d120aec15e87f4970337a419c81f303f61aa4215854312821a042c28e7f170132e608d93fa86730ce46f4861316e61ba485284491f5d326668084d113cd16ee68284d113d50ce62dd81f31bd2326426281f30b762dcc383936b06712fb60fd8beb0b862fb2510ca211972292264cc42b0c26529c9af918903d92f4e5f084c917a5197e48a865e8b772dcc4c08c9916e607cc6f485bb246e44f6023922a939b33d44e64c9999322dcc4c04c9996e632642ddca5f067307ec9d4913d10663e9c3478339271a16ec3bc912b863e2d020cfc21b033e38141644c9996e61bac0f9861525ae19747d7844519320e4c93684289f13046c43e82c91c1f0e641c3945699fb046c6f34c11989e0c8c6084c6199ba14ac6804bcf98c22f142958bce98c3149c2928bc0988f317c2928c52973f2f9c2648bd896cf42b4a2b82c896471efca298b5096432c8c18d831516412c8e5cf8317164528065b385290a5e2f122a4c54915ca14a45004c0f8dd217cc949912e97d318045cb4b2b97d22ca43008b2a97d318143078be8942f285c9a88c6097fb08545494bc98c0a34d25bacb7505912e3e2688a6c96eb46147344b73877207ca5b3ca2f0a4e28c2555cb7516e6181467e41f383e644aa3fcc2b70ff124563088603171d197e66f8bc916ce311c43f8c0e83e7197c0f945dba5b202ca20cc0db04a90e8e2c186a308d6138472e8e0f071e0cd41df87408483150408d902d260212720f9c41917fa07ec2ed8aab03e6176c9ba83a30856077c858861326be193ca2b8419198a28b435480910b0607ec347891504821a647c484c50d463d0a592c1571bdd090635480910d1e0902516ca2d16a6180c5ac4a2d8c0a184463e4241a1fe2eec5928a2d1762181412082831fc1456652e852f1905443e2948a5c9f1344f44198d23a1fe325c52e952b16b9326e8ac8b570c0a326a2f0c61d1855106620c85e0998b160c88744198cbe07cc20c85db122b184c9af842b03be) (ReplayFast.packedGroup 6 0x14bc53b48198286119487981751031145e28b852f0a42287228bca1b0a462d821d1c46d07460d8c28b48a18a4614845314857940e148c57d47ff919a475405781cb2962449498e420186e60802070c43701c11fa65ec852d14691f7603f807b23e10c36929830c8fb33ddc921810117ed1e66383881908c91d2629987d88d07024437745f39ed21d222c9cec71da217c475545659c524352283cc1d03b6164a1d1c46d25164a0a1a1c34313e20d0c1d184d11a120e8c26b84d906863494656846506e614e438383b90fb2339c69f93291a690d0e1a189a106860e8c2688bd90aca0e8c26b84d9068613140f985070d0617cc29c87d9177d17ce10b86c114622edc5008bc5063a180c2f94683975617245d645078aca0e8c26b84d9068607cc5d78507177e11941b9868f0e0e0ee49d486ad222e20cc5198e59178d141e3608bdf14622edc2838601063a146c2f9c2910d2e0ee45f0456587461344341834317b1141e5ef8bb70c020ee47ec8df517c10d0e2b285070d3207cc2f986ad106620f43c987ad1336487c4c8834312f917ce4d8856583e61e641d185f309a2159460c47998746134462985f38a0e1a6436083a3098a07cc34785f30fba1ffc42b87e90d5a20cc41a846b042e22848a6851b0f321f6424d881926d522863028603131d215e3ff87dd0be6141c34c86c1074607cc4c589691f8618142628217208226aa3ffcbfd0fb91fa618e831b12c91f762f987e88f331e64a728523137d1e664b78fbb12d51a0e1d184c50d521a0a2f9c5070d321b041d184c503e61aa426c84d70ffe17cc2b287dd0a72119410b87d9145a1e6444a8819142a0a423eec1f30d82131410b8b6318120e5c3ec8d370a36453418e831b143d17ce3ff83a309ae136428386990be614e43ec8c408be71b040f98b450be6181428d85410fba0a423ffc3a309b2141c34c86c1098a07cc354868f0d5a20cc3fe86830ffe11941b989a703aa28842328707070e2d945ed8a790ef11ffe35483a3098a1a0c34c81f30ffe1ab441984d709b2141c34788571936348a42bc6c103e61c1c5b288571442332c5b948578d321ab441986c1222e0dcc7ec851b0252453418e8a1e8fff0e8c26b84d90a0e1a6426281f30d1e1ab441987fd0ffe11941b989a718c91ffe61b87072286310c3ee94e5148d141e0f185070fd31ffc4f3450783c607cc1d1850709a21fa4680450783c60e8c26c81d50d3207cc28386ad10661ff4450868f10ae0c74a7284650e0e0dcc4d38cdc90af1a640f986ad10661ff445088570d8224b4232870706e60e1c99789a7223524b634c81f30d5a20cc3fe88a110ae24b2283c1e3074613640ea81f30d32215c45085070d5a20cc3fe868f12f65394232870706e6269c622497b83e61ab441987fd125b11941b989a71475141e2838a4891430e8c45084d109ae33e2450c3a309ae136442b81f303c6325c34c86c111421c1c998914d0a36332c9be8fd891431b3ca0e8a7e90af078c450885703e61aa44bd8f05125a279a4bdd25b060238c2450c69903e61aa41d184c50d06078c3eb89cc90af078c1d184d10d5213143418d010fff07cc3f4c6990faf1804a0e46838a82046c5dc45f38fb230da283c507222d0e8e1d185f317dd18e636385310c7117ce1d185f325e630b232fc87d1f4917ce63583a3874607cc32f85f311421ac441e87ad0d062ab43eb8287232228d23ebca13233a2cb2341c1f311421ac441e87ad0746197c2f986a906021f5c341876d03e60e8c32f85f3114235e45c18f188d07184c0f986b1106635e43608a8f0c0a1fa434187fe8faf07cc358883d0f5a2cac42b87d7050e221c8c88a328faf482459445f38cbe0e8c354830103e6228455685f305561f5c14390468faf219c59645f38d5217cc3028b2b0c062c9c3eb80908be71b040f986a90be621f43098b2128ee02443eb8e311ba22f3a2f9c6c103e63e94598831b110e51dc63f85f317a21b1c29585b3178d22861d18bae910f18149044857a4122aa23ffcaa314ae27e23f4caa722f227e232fc1e303e60e8c35888330ffa47ec5f543a383e61a64355883d0f5a197c4bd83a3158226c43f48979063a3a1c4c447e983e61a64355883d0f5a261c3b68996874725ec0f987ff07462b0434c86ab107a1eb43f4828f232248b451447e98d321aac41e87ad245e2a721d1c7ff0bfe25ec852865f03e61a6435588330f262b041d187ef14a21c1464843a385561a6435588390fd220cc41a86a906021a3c0dc88570b5e2d2457088a10745215e360888713fa2a4c5528ba5157e148c30c839d1586077c6f38e3d0c9d1ffe32f81f30d321aac41e87ad15821ffc0f9856510ad26be2c1888e90af2ae43b68b3c8fff25ec32f8ac10ffe42940f986990d8229345fc917918ba26bc56586a90602172461e805f10ad25ee852865f0d520c045598ac51702078c155886703e61a64355883d0f5a48bc4bd4b81956626c2562cab30cbe27ca559c65f0d520c045598ac515820aac433865f15820aac5598ac503e61aa4180904705162a72562cab30cbe2b045c04ab39566429432f81f30d321aac41c87e90d520c0456082ab18de2b3c2d78ac516922f8c14488f71882056c02f801f220e3ada5f1c6a9060222841de815a96930aac5a48ae18512411a562c4e7077241141448b489583078c8524ab3981e)) (q (ReplayFast.packedGroup 6 0x127400182ff03ca168c2f784f506aa35b22f7d143130912b67cc8de91de1089600181b1058e000c24e84ad1096049417f82f909ea4eb416181e503be078c31483cb12fe3294112834b035a3e64778809f026646bc48e44ad85fe024224ec003024a17bc553849d074a53844ad811b0be20d5437082c31c7252c412984ad054b0a948eb45f1a80217be00182ff0bde4b340d884f48bdf000c17f82f9228606c49d68a490f2d000e1a98002880b42842f8903885a3125c88e428186c221441e0865d2745084e1e5879682d70c7c044946480070bfc16382d102d61a0496886fb0e521c641a580150dea084c0f18de52a6252046fb872700061bfa109c6bf0daa1b5c333845e82d70b44161812502d607940ef8e29208618a40b6d10d078105ae1aa82d10586049417c816b0392459495c8635018e1a8c1de90bd230a08bc09694af008e43cc3bb416b85fe18cc22f835506960b4416382c3024a0be44e38a310ac2050c29d85ed036606ac85e8571147a1e5c2fe91850bd605743c285ef009e011c4548a010852366c5d084a7088201cc1f38dff222615ec06485b109ee095c1408213080a04cc32289b702da05ac6eb44059f363e5c0c88437080917be2f781cf17411e1676c8ec11d0a3bbc74789dd1de6097406b818f01ce10dc469878494630d54886922909ea013c1c58c2b0c3a46148f483c0938f0bfc1aa82d1058e0b0c17c91eb0f2e271c85e83cb143f013c51849c7a21a0f2c0278bc3133b0d84884463386aa4b5c16845b98a063ba22cfc41d263a0952168c2c705a2050c1a585b90b3e1b5c340893b0029167e2dc81df03ca0b4416381430dda0b0c09282ff05f218a495c83af0c6615d46d3859f174118ce559861f930a0f2e5658a4907ae0f2c1e88edc8b730d2c16886ed05fe187c36b86c70d7e00542dc845e8c3f0b1c1688143074a06ac161812505fe0be4319845f0f2e2b2c2578575094e369c87e861f1ad612c40f0802d264e03fc6bf91a68c6706ac092855322aa18ca48ed05b1fe240e48468f9900063d8248dc91d078a3abc75d822d1ce122c656e8ad915a22b6c4fb8e4e91532a9474740d381a62ec2168c2c70586049417f82f905a213d49d68735143e459445881e503be3f8431488a9156522c68868a1f275a13d451786430aa62672454c9851491206e0ef86298b0611d2168c2c705864434168862910360e3c1e0481b88d6377425086d9157118a6168910d058e0b0c17f8ad70d7e0b540f0881b1572377216ad15507810b4617c910d069611ac16382c305fe1a8c1de947d135e28cc1688cd7150d0b46351846b221a0d2c50f9165077a51f44d78a3308020d548c29401267617ac3148797295e117c16a84ab115222c4a26891b15c2017c4d089c705a24072570ceef1dc63bcc74d814b1dd12ace31b858b15be32948308ef5040640824dcc6eb0c2e199a4cec3a522ca0d2c19f918522aa4cec2f58401133a1e5c4e889b9040627ba550c9a103d627aa531c00b1bb928ce24f8f43009e53aa517c3a5156526767528a631d0640fc517899d020a2f024dcc9b913a22b845198de30266243c5504ae194c640fc55044759e9a11d4016491d9d7a39d41168eb0921f243c48e8f8e95972924562cac5079a0f147774ac59dc60f4c84b4999a8462662319c633287926665bc84cf13312b0e30085ff16192b0601483aa8c5318a425042d5957e3bbc84590591f2e3f0416a901c957f2afc228845715d12afe582845315c92ace5248ab2957312bc98249bb937626220a2c14515b926ee26c84d5160d26e67df8e551d1926ce1aa9234931b150c1aa90e6893b2a9c1d28f6712b6046c8f7849c92ff26cc4dc89bb136a25fc726898c956705148c14a4994922acc1e383c91de12ace77583cf21452aa66578c8108aa3252553c5410a860e9231aca1f03f118ce33086330c6a46b2552cfc107923ee24eece8f05a23a9a4e3c9c713ba114c4e041efa00a40240f78e9c881b1034672496ba56225aa54ac583199e1b5c2d24a8f871e27e6a2b89f8938f114422b89c694ff12641c5920b0c9d29e64b4879692074ac44814a77915a25a456f4a639dbe39dc2078eea949b402c09b8fa292ef41ec839840f1e9d25d64ba8ea3079a40524bac3d3078a3a824b9c40d190525b687f89ff15a62a5456886931835259e0258ccc8c8b25d44b9897712ce25b434c86449493426c84983d51dbd291e02683aa8443072c1104a33942627bc12d806093df414c82b49d193a23a924f6c04b21fa1a346e5858503cd274680b83c920351e1e1e490088b2709841348eb4852f0a5c1018592852f408c795904881a707ac63d406181a6080c14b878700c125964b28d08936f27bc4f689b713a2278c9c5864494634ffc1d54a2da4ba459c1ac45f18be242aa510c029003e047a50fc0b9018606da50ec1b701860ab2509c03300620002503ceaf1dca17c476d4a0194020f241ea8f5694033d7c1e78f54824b0be4092496992d228041ea83c71d89280676783c920e527f683e90750be240aa093c1272156416c32590a28b174a9c65845898d1216242c589f98c9e0b221edc45307b526fe2288ce89357031c90e498f80f60204214497d8592012c874497b8b6a0bd24b7ca19210125ae2068c7c92d341ec76483cf20dd170699685c092cb27c45458c2d2272345a496c5270a42) (q (ReplayFast.packedGroup 6 0xa5c821933b115a25a41cd42978dda26ac5169155078206cc4d58035283507f6001800501a61bb41ac8233058a012c0fe904303be206c14b911d009626ac14f4297951e11920fec1e716ea073c235837f09761a32069c233052e000c16482bd0d120014936925d01c652bc15690f304e638ac88982a520860794925808b12d207f47a380d307350a96a0d82d4852f4e8c02582c50466001400182972086206c14f85a31c2a447214fc46509f2047a14bcb751cba0b520ecc4e108ca0d84642416599161032002c0030166000c465800502ca078c0ed81d90d4e0ae4a6a94b900060a5c5e1898f01e60eec4be88ba852f00140b281db03b2187435382b9297211ac29f811514fe52642574165800a5354a5c81d900061a9c15c829f052e25f40b28ccc853f11ac08a90fd13da214c0f3429785722dd20a2c42b00fe049c2028950800b07640028615028a3012140ca270f9a28fa109d1f9046505b614b8892828b00140ec8003054608cc0a28dff04260b24936816c8427051400282a303b2185437593851bfe0a04214416d9c5610a20a2c005054608cc14f838b00061a8c1df912d032e0514164868b09ea45cc2614145800a000c15182330d460e2c31a4005871607640018005054e084c6ff816d05921a247158429008e515c6d192b92a6222b422f8145158a16220b6c003257222b46ff82a506c205b2152c429054a078c8ba42a5854a0512109c1d9000a0a9c1c58003077a0e7c16482bd1c56084a153c07f00f608cc43782a6873f0e2c001804b058a206c1cf400587160764001867b000a0b2493682bd1c5610a41b48213a1aa084a002c1d9071619ec0028dff24da012c31484288cf7006403d8081046610a4322c1e3105d18a61b0882f0782078c9d140058716076400186a324da012c162862903c62f0c0024629858a1a8c3144635858a18a65ba82c521b227b434680ed02cb13d40b2458996fe29ac2c48b1927522b0c9f68daf14120c6455a439f88be0e7a2c4cb1b15ee2c1c5878a1912990e7e27a93ad20fd0e2e0ec80030a7e0a9c1c582c91c56489a1c5c39f1bfe05b429f838b084e10a430e9174873f0ef41cf42a7854e08ca1cfc589073e223a257d0fd13da38e43468dcb0c3a0dc421342a78c3a482a0ecc1d905fa076435382b929aa52e40018d6b054e12bc9a484f5199a25f487844af80060764a5c94d5054e0eee35382bb857233344be897a854f0ae43538d6b08d6370c08a90fd1b9638bc7bf807f010210ac7b385bd0b624d1425883cb1205076600188cb03b107f679692f1200907660ec8283054e000c0fe82bb257a12bc164863b24ea37fc71583bb03c64e8c8708969194a25b49588ca3195624a45dd44af83b20aec15381fd0096047c1dd81e300524e8c1e04495994a41fa15dc1fd054e000c24a82c9057a0aec314449583b20a9c24a858300960b140ef81e3239611d224ac1fd054e0eee27a93ad145d07f600181fd07760b2431d82bd0c6a1e5c715896887770a9c0ec811d022a0eec0f191cb1b760b140f191cb08d643541c78ba1223d0eee16282a708be076408e952f022a07f40018dff05aa090c0ed8f7f1ad60d841dd84af21c20f2c4b542d5a7460b520fec00303b20a9c0fe82c9057a12540f191cb0c691256164879712d2013c7b3946083fb000c08e8115058a47a44d78f6714f1076624a82a7000607f433d92b9115a07640f1864514be43fc5698add15aa1324458467b800607f416482bb057a1254153862989ea4eb451783bd03c60794119802c83fb125415380030c5207f20ecc45f074a07640a28abf212d07f652f84f5275a44743d983cb145e07f487f81e3115a22c2314c6a3092a0a9c27a93ad145e160c4b34495a21a0a9c001849505920aec31481e303c221dc3cb89f9077a4ae44568645957e022a314c00305920af4119862905aa18d686a935f0dbe40b2314c00305920af41de8e2b21aa29e224ac2c5022a04741538003092a078c7d081db10ee47a432792b9115a051455f89bb0de6428a24ac115023a11ac11991e913da19ec1e08ba106c2447c8aa42a7854e000c46542a78dd6000c31482a3054e52e4a6a82b90d4e125427a897d16ea059466644958d4e0ae4235811521fa27b40f380c10c2626bc7d742a78c520a9c885862900060a8c14f82a7046603240cb84950dd613d40ca917316e22dd486c8859264e282a24ad10d0c52000c1518233092a0b247158f10892b18a400182a3053e0a9c11980c9032e1bac8b9849508d643c4261910922aa0d84818449585a2125442c8a788c6709a4130903a8c5725d44e841ef8c6618ac0f790068c57284c045862b1f0a096c7d580608c6739bc04546298dd6000c1ac8199036e02d431494b929aa0ae4353863321d204bc2358dc306da372a319c6a705ea07240798d6b0b7a50f2314c6eb00061e441ac45f18c5a2102252c4a50be20f341e990508be33af41e28eba894b27bc75f422588be1afa092d143275a1cd2001c0030d8e444c1a580148007000c0d88225000626cc092449da59a0a9627a83ca824b000c1128543024a0bfc2f8862909ea4b542358dbd131a461407b84a5093a109420d82a4893b000c24e82248c5317c411280032286263450f45f185fe000c17c85efa59a084e27a8212893b0d54867422586a6000c24e82250bde168ca1445ef844a) (ReplayFast.packedGroup 6 0x255c0d948d596724b1453348cb8006183460b849d0f0a076c0f088d50366232a4bdc37d2939240664c947689130df424447a78d1e1e943d389010ef125d6297849c92e713dc88a48a1925a29821d1c53307451a2e01492188bdf1b1c2f7467d8a3a2282278c67d09e10566345815892e31824a5f496d858a46ea1cac01f07291f8629187e08877063421d496b848235924b3c4e71bb125962bf937692b70a2460d49519a4a2c54684494d8546335224ec491093903761be8379191d028606e9467014124a618b8b8c923b1b1c7b4846d28dd246e09788ba8f1f031c3c741198d0e04649634907964a37bc700836302ad24162938df88f9b05043e649038d8a2af2047c0d1011d240633492c891ff1324a0248fb96f60c5c60c48e98b5e2cc2472c6e92a79068e26881a2919728d45ec89a11f2613443359180919323248958a40893b127414848c9862e0c64514474383221d0a463c487183122f608882b903b642b471c836f1b1922c61038ffe8eef02f4a5c9540867b1fe48eb804706791d8e3bb8762912f20a440d487f8dba531243bc5d923f52176055812104a9212e414890c9087283c57580891535210610990708eef2e646368b990eed08ee144823a8be3182c2f8481ba1fa35c23fcc56727611fd6435811b23be0e641c3906c8f9b0adc18b951c860f1f8c4068779060e38d2159c04705651f0e26b89a2860f0c1c86547c18f8232f43088b768f83182c3048b5e8f67138c120448f90fa090442582c3091d1206a3b848105211e6e26889a48f2325c426b8b8e8f0b28ac18b8b3a8eef0a245a7477390761fb4445439b9ed238041cd8dee876707941d947358d12231a38cc60b0c0e2a622d7d501268e16ba315cfdf0c561fea37fc3c300051bce1be8fb28d4707840ed89f88cff077c31a467b8c0a1fe231acdbb0fe918ae89f82d68c53051c3c645f1851235322f7c5351b8d163608e91e880c3475c03093be89f313e4527831917fd105e29184168b1302d40364213842632322b2c195234d156e348884289f30c7418a8a3e8967011408f44af9b6a16346bf41a5834a3d8a252c60f14351276335816c892b2a7c78744818d2e1a645e9406180920cf2017c02f00c1103634784d108ce4802202c6ad10660a449b1860717350eee295935c875f02641c28772873f243c3e081330f350e6e1c3864e8657125c1c542d586560b521c5ca21148d0dfe08e81b2805f00bc3038994867b475c04f80b7066d0cae18b831b17fd0b5659f8315169d0a7e14f85252776331a167c6c71f8d0aee3b387c3238e1f7c24042a79846317c1918be6854b007c01580810e5a0d6a14fcd0b25f2342214bcd0b0c162dea10dc89718f218445ab42138426086c67f4225a29a2faa10dc37706f6336a109c37906f632fa0fec8b3042a23920f7ccd11551076628985190dbe4d3caa841b3a1623daa0cfc529198505b6348912682cb119c4644145862e30b2092c42b288623a207dc0fb13e901864cb802f8c16183c4f24005a7521ab2001d2d9000a06c401780050006531c09282fd00c104960178005024a05148b18090828b001401794b9024a0594a6a885d0289059637581812425051601786a729aa0ae400280032972044411789ed09720bd2092c02f0d4e001400194c70572535409281e3178605140408d8d05fa4eb424e8164828b00bc15c86a7000a000c0928d6b02a10496002802f2972044400194c7024a467c05f80c10c7a0bf404091cb275a13d40a24125805e535442e812482cb241c48288fb120223fc64391872389049601794d505721a9c0028003298e52e408889ed045e1a1c17a84b3229e4eb48e0402f800a06c4017406189ea0492017c02f03c6000c465800500c20064012886b0f2e0eac24e40618f2e0184017415183b607845b34061800a000c24e804f06c221fa017c005000600bc03088cb0121018600188cb00c1034e162868c80c308cc0028003005e056c0148565003e0014001887d275a13d41de861f092900be0028003005e0b2408b811b119613d43cb882f079500be33f82c52376001400188bd0bdd0016001802f000a21b403081e30aa60892030c003005e1a1416486c722ea444c4c1402f800a1bb4001802f2972535403086a7057242f40f180d31cda25f423b82bb1175034e66b846480c30014376800300c20d6401786a705725354a5c80d305ea07240a88f330b06223c6664151805e1a9c00182b9000a034ca6b82f481a71a9c15c94d512fa11ac2328dc321fa16840f34061805e1a9c15c80050dda000c1a780610656119485e81e319ad018635382b929aa52e4666897d05ea16d48da402f800a1bb40698151075e26e400286ed000605440d980d30b664ccc1ac81ab22ce17c4109864310da0cfc8aa940108ca2dd4162821b28ae462c19e879721e600bc993825704fe059425282cf0c5601848b8891b13310596262816502da25920b2c3e903dd054600280d30b661bb4001886d0546037411981ab225a17c42ad837f02a221640ef85310aea2dc41649115089244748a2897322e205944fe83d3078a281a0a8c5b310da500453c40d3800a1bb4001886d01a642f40f18a2d08be067c45681d9074a05420cfc003000a21b406981e30dda42f41288e15074a29e2069c0050dda000c11980d306b207f4164819f0d1243cc7158a2d2226)))) (q (q (ReplayFast.packedGroup 6 0x1ba46538d7b25b20752047c6e9194e35ec04783c325b207140eac1e50c3d07161e183a50795023e37485790dbe199c6bd86e90af214f44df86d9194e190c2b0827301c60d2400192d91a9e08a40f181db03c20e940ea800303f60ae404781c524be43c405e836a811f3d3c83d8ecf210625dc0188437011d0d260718d7b0dd2329c1a486e90af214f465381ab129a0d4c224912d004239b411943499a9e078c1a483611219143e28794c094571a1c34480fe8adb14a42b64a2780ee3452511c64708b9286e6dd953094272f245c64a0fa43600544bec003066924ee96c86be90ff000c1a145f18c164f1a2c4c53d2a4d144e2f185f084fb25f46318ac705122d1a00cc0190b110766309931521be184c98a81d904fa19820eec1fb1965076630993150d8e076428584010dc21bac0f18dbe83b3077430993150d0e4edc43f81d883bb184c98a827d03b90aa67619003040e41a207dc39101f5077630993152062020432e84010dba1bac06380bb08860e8c289893b08f607741544a0b8c261ba432e84451e2640c4472871c9413000c1804a07a89a281c10482071ff9281e75c82051d3d26fe06d9332902b20a46e5432d8db60cb2238c1f3080a1a9440a40618a8237bca078dcd08e2018240ac11b102a15042c789bf230a28dc19e49bf8236101415c886b03b626fc0f090b106e6503c26283e30d7e1a342bd8a06902b2054343857b10d632746ca84c5248e0dcc503d0c70d6120562358a0708d620542024a078c2a36f436a86bf2232199a502c1fb093928062e3816c93fb0e4c04846578bca195a4fcc693269527c619a8014897f12dc25f90fc897712ec25a90fc8d771a7c35d49ef886a1024405463f9ef644c497e863e93db094415549dd818e38fa4e8c539138f000c0dc40dd99420374641483f907e06124dfc54123bd26eea4789b9818626924dbc4ad026a04e474749b380362b024d7c6910d262bca4d2c0e30561268e858849e92a71b740c2819529b107f60fe8952933310ac040807f2562254a2c2d1530096077c2c28816932f2c2c35f497d92fa0a1c8a3497d95320a2c586491b8a86371a39cc6370e7104661cb81190b4923fea28802d06d64b443bd45858d0e1a042c286a728a2246c01644198832481a41fc195291d1e1635388fe8ef70b043c246b78d421b9435b43b58dd620fc1da877a8743182c8e493c6871b0e341d09450920f0dcc2ad467d96161d8c155867c8b1b04542c6467d8c6e286483040a38d4e52e415c82f1014619f430b817f030246f41a8467d85721a9c17882f524c652e4a6a81e722aa073ca4a867d21be241c0bf8eac920f12e4a38467d8dd6150c30a920e81470ae435382f505e2498ca5c800329aa25f4271846b0e0e154c4838931014619f24c7cb070a4a2bda4c6c6a109ca1aea4bfc6c5168125464a88af10a3e2bea4a8c51d15dd24b68e3867323e50aee34882ba91434eb427a88a091ff0b04a2e48a184262bf2438cd2b0a4a3432338c467077519be229893685770aec337867110e2166a3f4cced06fa34323ebc0dd27bd07be0f78d27137e32ba0cfc92d033d19f68898eac833f228433e819e8f87525c584479b970a14945bd473d8b6649bc39e86be8f171b1c601478588ee3d1212ac07f00f6095223fd47f251a0bc2202c1ad06850e562a1809525e906b60f981ac861b11b467841ad836606c400181b318ee0e440d686b110661ff48fd8404835b06cc1868003035a0e541aa8357119a076c0f0807f16ce00a49024395813218742a1953b1dee46f400a839500d21afa1c8c8ff27550c360d981b1061a20c441981b300061e14262847f07223f1223fc6a9127e2e7c2698699056e20ac7d386c908fe331a3c2c0030e0e0c3441986c90f0a1e6c3c58b308f371ff48fd882b18591e2e34c93ed172d1e162928cc7110e2e12364c7fd23f63422186c6b10d5a1a6418646698c2a1bac89444d38f861e6c609440592a2339a186cbe7173e134c3838bbe85db183c0b641b3868607cc0d9800305da1874186866d0d3228d438387e917b210145cf86b11066494c24381051341101634c870717b20b644d08ba91df2134489c430d8d5a20cc3fe91fb0366000c38386ad10660c341768a8b198e154c6a38e6318590c360d982ed0c3a14ec3eb8a8b0f1630b2176c2ed080a1f5c18644058cd619a434c8b3117ce28d43c2860f0a5205b2186c00303661c1c51182ed061a10142488291153e29d48fe8cf8880b1b243668404861b0bb40d985ef14d60c324b2c60f09390c3635688330d521a445bf829126c62dec49f8b3116820c345be42ed800606cc37689650d8218044bf87d70cda1a6451a878517b20bb44d0497f872234bc4408c1d1f3e45d42144965800606cc5cb8a8b2716183c18f849112ca1c1c6844965a99a27c246ac4d322f11e2e6d382d90f16051c68b48738dda42fc440485790ae14a450241b391aa4de446a81b30d9e21ca0d9c1b312ca3c2446ac1f311aa06cc0dc4965a6d6127246ac1b311aa25944c6866b0afe1ab44f8897f1a8d25965f389651a492636306924924461a6426b89a092ff135c3b948d58aa618340d9936b1197232424e4873979a1a64864857f19cd06ce0d98bcd15da1a644398ce683670d0c0f988cb0d32000c30692490d5a15fc41987fd0b3a0dcc1be88d5093a288c0ed81e11a12) (ReplayFast.packedGroup 6 0x35402880b51bbe3e8c52683e9201a403c21b8191030e107c927819503323f24801807524da3fec456825d2819069e1319296830f45d40bf826509fe49b4400414f829e3a72029c03f016a377c0298f75029f04cc09c8fa301c312c4805405386c209940bf9175084610949278197149a0f7424b81e3148d00fe01f900501c23e8c02980bd018a06640a78e9d149a04cc7ba804d092e0d841ee8a4722120f0425385830e81053e01f9005014f02d47c8405381c23e8c01f900500a6402c52681351d3a3dd41ef921680d709c40534053807e401403580e11f46014c79680d1016a377c1f18e9d02663dd48d59003030e06d4a4790af02c206042b885771f921b8480680eb029d061e01f900500d603847d183e31d3a04cc7ba8497009a377c0c385750362358c08f85a304a246120c3c06b06ae03847d180b5007e40141f18e9d02663dd48d5900300a63cb40688ddf036e05840ba8e251f9203ac255900d029f10dc6b48ff304da091c11140e1832e00fc80280b501c204c48d0801b1eea12c4805813906123a72070c06b2356403c215803f200a03847ba836109621a6c805804302723a720a5c273088a0ca20a4cddf0291038601f900500d6377c807842b01c205261b2836728e1038602691ab0d3501ae05a803f200a3e4474e806b016f0f54807406b816e058479680b5007e40147c88e9d1ff6013c035900701020d8c384870d242236c40708ff280d705247d181971e5a02d401f90051f223a742058435115a01aa0a4c0b702c23cb405a803f200a3e4474e80311ff603440998f75009a403c456842b07aa437438692111cae36c48038ff306c603860e58b66816f3fec3cd900f016a00fc8028f911d3a3fec79680d1254a02dc1ea870913fe32c438987150dfa1eec07083e9201a10dc862845d0ac202240dc833f0531038635e81f315b902de01f90051e5a3a74952803107ba3a7480580e1016e4032071c0d111be0232035c03121ba1c3490880d1011a3e740b08148807f02d401f83c3079201ac74e403f9e5a103c1b9804101c600fc8d5814e807f037c74e8051081e034403991ab200608b41148d730e4248443dd880b08ba158432189bb007e2b8c0c392950486098a01fc29b06ae08a46b987172006037c6ef81a7054200fc131826b048e40443708e25253611140bc8f75201a401c0a58fc8807f400c0688073016a1ee401f818f031640347d18fc9088603d42ae8ea8845b46ac80180df1d3a014420780d100e602d4116816117461c5c39087af0f76117432182ad21c6095c13682730f7200fc7f99011031e062c80683f31f463f2480380f51e1908b68d5900301be3a74028840f01a201cc05a9341045a1f243e387bb048a09e41eb82ad04ae09b413987b9007e3fcc808818f031640341f98fa31f9248ec80343d78356037c06880731bbe44b41eb901104d61ee401f818f031640347d18fc90ab24c3a1ebd29b0cb615d40474279a356400c74e805100e62b8c0c385e92902098a116c80b08ba15843218a1c829f400c03e807f01023f247f9842906162362071c0411d3a3fec79687c300d3103c38d87cb0a02053c114822d04f24042020c04100d1037e21c843720224a6c8064069816a01a201cc40f007102e6215900e816f12ac05c40b58b0e037c74e80e3016e02d405cc4bd149902d642280b5017602dc05c91731ff6037c74e83d70a4a242a40ac435200d12de25b8814908b02dc80484070816401c20794d32009038e25580b6819710e451140b7a01202ec05b80b9201a10dc06f8da501c63a747968ffb108a0f5c80480cb201e1c243288e46908b02dc05c80bb201236947968823880e102c99390068f871c3c384479b8ca2403a384cefb1cf5161e06d8f2c8a4b08a411682231fe512561e8900e87af402480783d501be3a721c8c3d7201d0b764858229045a09e613c8ff2853f14941c8879b198e08542c382dd0e120a1c14f849510890a7e16e82cb053e0d0c4c74495a88a18543cd839105ba331c10a8709050e1254a6189508b0f0e4416e879b0a4a0a2c3848215198d149614f8c4685d31b8c46242dd929a0ba49f3829f188e1f0c66383910f360a1c24a944504521b1c14f82ab042a0b7437792351e161e6c5188cba85bb1a8415c82fb05ba408a174d3e722c60ba21c8cc230a4a3062174c2e903f621c2174d445053e1e6c24a851b05d221c465d8391110e331a174d1db0c2a024471489fd12820e542c38a1b215a0554a249124853f511414f82e90a364f9c8ed849505f20ae48a9879f1b690ba651981ad053e32ec9888002853f1f0c174829f14661aa458593e70d9a32ec1c881ad24460ae42f8c57b1b690ba624a93e70d8e246a14fc51b27ce1b1c73f8f0b27ce146c3638e7f053e28cc3cd85e30be2208c41a86b11eca0ba2519d02510e128c614485d9229128be8db8358937f18dc842479ba88a4f9c24a879b03c202649ad81db092a48143cd4977a62202424a6cbd90a4a2f9a2cad17f0b291a6ea28881c8c534c4c8ae461f8a82046c8ef447f9c0e545a1a9cd550dc1075663b8002838b0ae417c81cb0d4e11fa047c6e90af207140ea808f0e7e45440018c410a7a29742988adf177e324c65486291815023e0ea81c5011e32ca1a4c69b17e5075637485790dbe0d2433341c58dd2329c6bd83c303aa4b640e241d58786)) (q (ReplayFast.packedGroup 6 0x40347d181910cf244143888e8907c63a72034c3c3016a01bc043806880df0f0c05a900d01e201bc05840f186c61104078911509ee142c80480111eea00fc05a8437021a3e8c3a1845901723cb40bb8da0821b0f0c00884b101c2374c02183a681e30f0c22080b5083a402479680d1086e02e47d1806f01c102e603980111eea00fc05a80e7032238ec12b8f2481633a7404383c300223dd4019803f1f9202c4203841d2012038479680d11f46058c136808c81630d8c88a92831819021e2558391201501b60088f7502c603a4385870d02be48440a680111eea058c05a818d03164034801844312b245f405c4067884a0e92032c42b016a118486286471ff60194808404da94a4abc4f740319d3a529438691970219004603680b1006240140088fa301da40241318465250e3a7403384b31e59004680481871d3a00440778fc90062401401f94a50e16473c6dc401180223f2401f80b51b72441438882470062401401f94a5201100460188011016249447008e68806300c40268e9c806340240188f2d1046019e01f801120160f4c74487150f760334036856108b610e421a9011200e020416e80df1ff500c6008900b016200fc804804d1d3a03541e980310f961c3c033926d1159013602680b5061101a60378e9c806302c480480b5010e0044805806d0ac203541e98148802302c40368ddf048a00c40089005009a125c1b0822d105e526c078853b0c3209aca994011a0120044018c1bb016a01b405891e51d3a09147968031019a158401f83c307ba018c804900f200a1c5438782630f7601a406584631ff6404432194248377091479680b523ca3a7401f8229201206ec1e183dd1216103c80241bba01202d403691e51d3a12ac270900d086e06ec802804d0c89091603680b50162021c29d93891bbe15dc51241bb816201b42b0803f04c65294957880a816302c40bf8f2c829f3e4474e4149880e107440a845a81733fcc6d88ffa816349cc74e8031016240140b0806d007e05d47e480b91f4618b487990090292038405484070816437c80340e1a0123a741e980e081733a742b09009201e062401880cd007e0f540548e89080e102c3858715200e057c3dd94ef09ee1c747be84332022191c23040b182c202d4123803f1ab64022054ce89019a3562036c06d1bbe0914802804d04ea40340cd80a901da43a4316817503021a9c15c84bf105252c48818340815302e47d1814f2012091480281bb05360f0c01f80b1015210e4226844f01be40447fd83df201e22b474e8eff0e261bf416e82930a0a3cb20ddc275201a091480281bb2012053c01f8ddf05423e8c14d8435200e0f7c040900f01be3fec4568651160a1af40f98b06854303b431688630d4e0ae425b429b84ea40340cd8245200a40240a7803f016a0f7c223900f1d3a10ac06a80c904ae46646be8fc884eb02d403682751f4603b414d81bb201640242b18547048a4014026803f1bbe05d40c0862d032e3f247058863057205248cf881d037a27541d683510a06106c80342798bc6403a13ad009086e06ec8058563029e0a8474e827904e90a86122900507be053a14dd009086e06ec8058563048a4014026814f00da43a47d1827904ea0f7c74e4275878600fc13a900e84f3064401f91cf0fce36e42a78fc909ee494213ac0d5086e158c38587c70fb6019c23085e309b909ce9368ffa84db36646dc4245848a06ec1b9814f00ae0f92131c0b5080e103c0438f2c837740240a781bb07ba40120ddc1bb048b49cc74e41bb807e02d4a52870b239e06ec0db8197032a3e8c6dc8fc8837700fc0b0817f0489053e01f80b5029e40140dd94a11d3a4024a52870b239e12c47d18db91f9205d413a42459ab63cb20ddd00b00da4eb4122814f200a00fc05a86b90dce40241398e9d294a1c2c8e784bd1f46066c6dc81bb02ea3f22122c0b504da403480582450ac64022122c03f2016053c80283cd1369053e026806d1bbe20bc1b083a7080e053c7e48263045a009c07880ed1f460914135c5831e9909161b0803f1bfe0f049a48851200e031c219900d1b72140c39d824507ea089c449422d9fee0134116882e84c701b40268361074e20bc2a188c300da0134417836102b5053e036814e845b0d8486a414f809a20bc03e80ef06c2056c026811e80db00fc804822d2016053c03689b5201209e474e822d2016053c1318fa300da00fc05a8563201a066c1358fc91b7244143888e891e5a05fc0db4299807e5294388879d09b509e60a78273816a5282036c0b5078a0f4c8028e9d009a01b2131c22d2016402424a822d201640240a784bd201a158c131426da9423a72135c17524ed098e01f89b4829f08b435d870704c60e5c8079009007e0ee41359327200e102c0a7426b938627242e189c484c7402c804803f200a0f947009115200e10244e08563201a066c69b950e845b138c1164247a3ca3a72116d009092e4014008c011036b00fc4de4011816a0f240088e9c830f02d48f2414f84ca3cb2029d4a508120d747ed870c808b46647d1403fa01200fc055803f016a377c74e8053029e3dd4132817f22ea187402281b5149a061c20f86e10aee271a0dac00323ed011601f814f1eea45d4022817f04ca3a7402980b5036a065c8fb90e910e606da0dac03f029e3dd413291750c3a08a40bf8e9d00a6) (q (ReplayFast.packedGroup 6 0x46ac00a84452a09014e90a8ec2809b2f3422a8bf08093141c0ed837e808b07ac00440439b7e46946e440418d0e1684250403f88ce1f6201ed2b9001100ee17c94b902fe28ba01cc2f9006500de311828f0fa100ce1dc92630166161401980090596498c03e807f00e201ec040842b1e9e3b3c81790771fc603341308039006e3ec4842818901d610f201cd2630066002403f842b205e0984767807b1e9e033403e8fe3010241dc02a8011006e266495884b1097a219483f908309ae10ea01bc0c1017e0ee432040338772498c95c8825017e02cc2c240318d2e0d22008c011076216b434f86e709d61aec2d58031098611dc86a82c71e0254d2018c0310b5a1b9c2d586dd0bd603b48dc81b8806313ac9e54013a572281a008c1e50b5a1b6c27586bb0d3e1b9c36a83b1096a2cd42d28689097612f436e85ab058e00449eb948d005a09640dc4011817a0684515802c80130024018900c801300ec80290090012401c008840b1e5a01242038dcf1f92010474e80d50072140c00940318022101c01d900520120024803840b1e5a012401f80411d3a03546e78fc9201e10ac21a80b50336111c06484bd04ae0112008c03f00823a7401883c300223dd4019900901aa018c38a87bb0012401c21a900f0072402c22d845d0ac640340cd8036807700e48058031078600447ba80411d3a00cc0049007007e120c0299008807300c41e180111eea010474e80330012401c03c803f016a0f74804900f200a0354a52804d081210ac1ae87890e161c543d787bb07e223cc10f80cb0bb23fec80892750956112401a900d2006152c0d3403180823a7401890050f0e06d2018d009201e00447ba80411d3a00cc0049007007e10d406a83d500c61c543dd80311f46065c25e84b100ca40342b1900a806300fc0208e9d201e0f540088f7500660354031870b239e1c3c2158361016a19e46dc81911f924034223934900623c9201bc42b016a19443238ffb08964042004c009201100c606190091d3a035402880b50062400c0c7803701be37248bd8ff2806f403c804803f1ff622b4328939d130d00c68079009007e09fc8be90110cc222b43238986801300c4802803f00121c2ca5280371d39002600491cf095602c48064037816a37b400440318012021c0378f2c8013002479680ab006240341f38037201100c602180091e5a00c404c8421083e02d46ef819b249d00c60088f75201600247968043083a4014241803b20120f1420380391f9203a401f80b50062026c0b088bf0e6e1ed41c1858f1ae900c60088f75201600fc01e803080870024796804700864014286844300223dd401c8fc901d20024796900b007e02d46ef809d02c222fc397815f03060d6c6cb94c509ee05340c4818b1f46400c17585ea808700240438f2c8073029c0048f2d02ee00e40048f2d07ce402401b900b0ac6151c0088f751b26107420f90051a82120c53685790dca35ec5398a7104f2280a01cc0091e5a0f9c80480372016158c21b80111eea05846c98407083a40141e2803908b61f2c8f08e791b1e3e8a01cd00900123cb40b080d704e500de74e80d5006d00261f380090072403474e900b00863c747e4404386d203340088f7502c6173c03680692009002622080111eea4024004816102c63f240218fa3011a029e78e900c811b034421b80b88087065491d90f721da03d4a838dd880733a740668037a016401c0088f751d3a40241e98563007200dc8028483053100e62209006806f402c80485631d3a0f4c21b803f00223dd401980630e2a1eec22d84070e3a13dc009ce9d201640241e980111eea00fc01980630e161f9c2b184370a9900260088f75007e40240218013007203a47e4807d009e029c74e80091ff6403c45683d50ca239145068adb045235d41c4815a8013029c0088f750072039c7d180e1014e02341148e9d0026013c0088f75007203a47e4807d01ce3e8c00480e5008640240688037007e02d40548e89080e102c387900706c6493428781cb201a3fcc21b814b055e40448018193144d029e009804f21d5023674e80111eea00e40738fa3007e03844034039802600447ba8037007e00e403492631d3a4a4474440398072004c01f80111eea00dc804900b200e102c04680a71d3902361e980a88073402406880111eea00dc01f80391d3a023480388371cad0236037801280730f8c009d00900223dd401b803f200a2e8c38d873300260f1401c4013a01240145d1871b0e6600fc0088f75006e004c01cd00b021200447ba80e709623e8a009cba30e361ccc0688483117e004c01c4043a01203440088f75006e00fc046900b008640141e28483174600e438d801303a1010e046900b0c8640240088f75006e010c803840b086a1254071404386c202348058643201200447ba8037007e01a405b900d0ac610dc07188ef080e3a7488a804307be48c205bc06906c202d40a7806d810200447ba8037007e3a240548407222a143c036408da01202dc06880111eea00dc01f83e1095612c48068fa30162039c39d9211232e2e8c046810b200a101c23e8043130902de80480111eea00dc01f8e9d1ab6401405b80a9081601bc803406d9f9213dc03640b7a01202dc74e40b180223dd401f84b129563e8a043c0b5083a3684040836302a246ca037c0111eea00fc03484ab0962) (ReplayFast.packedGroup 6 0x14f437284f3052a399431281750aa2111c6c385890762397a14ac26502ea08a69938d86829f4c740a741b5a5a2479a022c9610dce0bfc49182fd036a252c4698045113505be0b7840503f60a6430782af10661ff414d416f82de101414c82950c1e08a415c8a11247a2a2435282a114a21fbc5028c551e0615ec10742a18e0e000a0b7c60f045205bc0d9936b03f6232a0b7c58f054205bc1568ce10a4e0b04419882b18510b064f590d309ae2fb435842ad853211c414c860f0b1e2d6c15683731d260abea0386b0855b163c14c811b0a8208a46f39185067905be150829919a634842388d2916120a240b78c77192d0a86307923c8537150408d859d06e6489214cc29f0c1e10140fd829b2972040414c831709a61ac491188330ce6494c463429b880a1efc14cc1fb053e259214ac161036607ec18f860f0452163c24e829f0a4614a414a800305360a64864429b853e146c0d981fb0cd61ab441987fd0b3a0dcc7ec4295863e183c0d981fb093a14a4291829f247a455414a86ad05331a5451b8122852b14a414f860f106620f43fe87ad0b2e15ec14c876d148a0a5462d4299853e215c5818295a6ce24720b5c16b036618340fd8299052a0c7c4ba429582d62a0c30681b30a4e0a5214cc16b145206cc306852f052b1fbc502416b971a2c446328a85050e1db49fa816a85270cbc5d9427988ca13840a1826d009e006423582790c5a0a4a13cc53904f20064270821708ca013c40c8d3313e215cc813427984da044c3cc91130032013c089814304f2138419a879701260d0c6ea83012942419c76183d320c90a4e7a5829284f3044c30e85390859044e13c804f104e09b40894293933a130a13cc14304e706e4136c11b009e000c1398019068615049f2830102860cd46ea8e2304f209b404c827b907e43e494f88cc84f315049f28143009e1a0c7e5427388d60d84963426d88d64b1c2a0804f26ca0ea212cc5e1009e409c4244251a03a40541e78ea281ff185c1518418809f006463b804f077218eca9c404f8772076c12883870c9e0e5c027846b1c1e206c271839b073200b463b84c10aca03fa128cfd90dbe094412a8b33058e0ec4351425189c604841f2404f89c6006438386c70db23f646998015066a3fd44d5915f077251a41ef8cef132d006623586a70572078c00c870709c604341c382510d021b1c7a190df002a0ee435391611022013c09790eb04c1094615c81e300320434353846b0772225a086c6a708d63f6436c83b90762206a07bc6eb1aad006600c81e3021a0ae4353846b04a203dc44b4251831a000c23586a70572078c00c810d01ee225c089c465037103de56b893a80330784139825100320b1c3c24019857209b4353846b21fa00641288273025e0bdc30e853f0f0a0d3407b8143037103de097861d0a7e0ae4089825901ed094613680190c3a14fc15c920b23d10066139846b057209b471b86a703c60ea413c84a1022a372c00c827b058e094453b427988d60ae41368e3704e61a9c36f8279022a09ee6e582c7017a0954001927f05e109e613682b908d638dc0f183a914c509d62a089d084e709b415c85b51b8509b636c86c708d60ef41df911328fa09b425092d9016635844c1426d88d61b649b286d703c60ea4905846b0db24d940f183a90d8e444c34086a303b652144c182c7013223fa135d09d214e0f247794263a41a1ca2130c6c7222602cc8c78014821b0bec4c640f788d612840a18099293e03dc98c948f021a10b2129c3b904a61dec96889d904a600a400d8021004e168447f425384a604bc35383df08ee0ee416082c7016622ea129c01b0042009c130832b05a2094c16385da84c31a2c16392d908ee0b043c280b30b79095e93180b284a70e342d0836a80f710ac03d807f00fa0fdc488889e848f15f42e382ec848b06b44e6422d845a171c2e689e4845b27842ec89e8843f42c4a0741d184a650e20a6c4fb0ce605320e5c5c7257506ee5f58045162106d613d92bd06b1043e241810f09be1ef439b41a795be32c414493ce83470ae48a98cb50d45068636283151e7d065618e884d2321063e18a8e86831b21ac30f409b813605dc7a5418b8d22211a0c3c60d12f5060e0fd86ac806f17fc2e6803682df181c2eb83790cdd058e36391bf275d057e277899282b712a42c240bfa3ea02fa04ec6e50139026e0ca809a829f1b1c314414d8a5612220a5c5410fe903a629080e881cb0c6c07241498be60a7a092c6c1060d046603e8124821b18742cf410b8d221bca084c6c3081903c6268870481d71b0433d40e98c064f6a073c31d02dd03963058db281c7175c1ed40e183ca19fa06fc31d0345035643e82c701a34f94066c6dd1ab9032e1618ba08193115448240c39a3e2f9205fd0d1052902e692987e3007d02de30191fe816b0e244a340b19c4e2c72056cfa91d8204cc7c140a99e42521421840a7a572011204ec6e7054d026e0bb87a0811f0e4c85d408d822a047433f40878afe156a037c5d90b3901b663a81ac80d3184c08c4065820a4cfa031c6130dd201942ba929300c601b4370916f00d101b603186e90c2601943338575069e358c034ca0b0029018e374861300ca197494986670aea078c89781b11ac649b403193f680cb184c37480650ade247c333865d010202b432d40658c261ba4047865c80c7))))) (q (q (q (ReplayFast.packedGroup 6 0x1ecc03c8f6910a622cc43c892f122e07f442d407980f20e5c0f281df159a002c4d14079822a0a7203bc61723aa02bc193865c80eb1a4c1774073a6064ab2038c3170741011618d824680870c7c123400d92aa010c00681f30089010e4aa800d00860cfc1a181f300ea01e40398071101e204c41a87c50fca060c35889430cda1a5c4a580771232025485b895d1266370467b893880ef13140069311042e2424266892680e30034021833f068601e4039807700e217fc4a185f90cd6060c419877d01ca036a038c10f129601c44ae8943012b0034021833f0686160c0fb800d03e601e403b929f03b240d2038c95d001a010c19f8343021e252c354807100ea01e403b8615026a15ec3358673030620cc3f1894312ee2b9c0318095036a0a7c9d98e290c421424a3785f70c0a1d3c0f188a6826b043c4a5807900ee17ec3108943012b18540068043067e0d0c35280710b064dd49d9905d071a1cb404a92750cc1043e03c80770b0217e44a1860501b7078c45b40d98bfe4ed204ac00d03e601e403b91132069010e021800d03e60252021c94301b2257447a80db11a6018c021800d10d2434c49c40d98c86010c0a680d9026a23d206cc8f501b2043c4a185ef0dd61b1c0f18d5310b2079404f94811b02142c730410f8086043c0a6c00d11a6226ca80895c821f036436388f500e20be40ad894281b323d400681ad03f602560228954808723d441987fd24a6203404a80d912ba043c2f789431b5200340d694b9020253540fd86c7122618340a680431c3624840f3894b08da0afa087c00d021e04d603a807300ee0be4a5c81c51e6a3f340bd8414821f06b44a140d99066036408788e101b700340fd800329aa078ca5c81df01b5043e006883301b207ec3be807300ee000ca6a81e32972077c06d88af062e08fc302894e81b701c431a80ef2902301a06cc1e30f261df447388b700ea01cc03b8317062608fc11b82b70c220a0c46788c10dd64b5a04ac8f5012a00340d680d8812b20cc3be809511ea20cc3fe80d90c0e20346d488ab0087010c00681fb00e201d403c807329aa0be415c94b903b6386c2cb894b0af61a9434680db1fba3d240bd815881b71a94a15836f00590366419877d1286078c45b809580e601dc3058095047e0c5c441409580e601dc11d4045a3f637f46d4400d808a23d40068095116d003644d800d063a01d40398077050e036411e86cd02e21d743d5876c81b3189c3d4876c801b003443d409581b20034022807500f201cc499887b11ea0c7404a892708ce1f8204ac961012a24e4372800d036a14e412c4095801a21ec29480d9008a23d46d680950ead0366473800d10f603644b086491271036606c831512c201d403980770a5236b4a59875b0eae1d743e992210f560c4c33a80db124e234c2c8889b0dc63a1c4ae40db8032234a06cc04511e9029634892ea801b2584022800d014a0bec05280d900ea01e40398f4902fe3f72052c8e7014a036447a833513e201d403c807300ee0c5445b88d306460c3c7f28f510f2a05f431387eb01ca25743718859128636a44aa40d9814a03640398077164623d445b80db0f4a1df4072822112b9036e380889a81b303648ee807500ee23d447380db066a234c1918fce81b701d403b82fb1f99036605280d900ea01dc59188f511ce1e8c18840d981b6036409a814f021d04d60bd813482ff05ec9e1414f80e601dc17d8f34826b4f0c087c8f511ce0c8c46940db814a520206cc0a5290201d403b8fd7127201d403b8e61014a3f4c8f385631faa036c06c94390842027c00f862e81b301d403b86b31f9902963b081e300f201dc14f88f511ce250c4aa831525bd02564999221226601d403c80770a12239c47a8675286d0036372853d001a010c51286e5008654ec04a93271b010256021824b2869010e03c807300ee1b1c8f380431b06053c6c54043a47e479a006c07300ee00348f39241247e360a006c6e502c20114a1a817f014a010c2749481001a10847908425012a3cdc14a400d82c201cc00092d91b0245dc006404389d205fca1a85fd02c201d403b896b04ca043c02180d902ee0a541268fd51fa20f347484043a86a05fc4b5810f02c201cc00081af25b2003402182990536226a087c5a307490296022817f0a7a1b94a0984f3045202949df810f02ee14f49df807900e601dc00081af1f2204d479d8e732336010c09c8f2f1e82080c42a410f89e61b94087413580f201cc7ad810fa9da15e2052c045045213cc1e1817f278650d429e856102c201cc150818500023614993807900e63d4c7ad8f17026a043a006c0a5001a01cc03b8e6b1e7a1cc479c42a189e60584052800d00ea01dc06c8177052a09347b68fd51fa21cc47484295814a003403a8079054108a6279941302fe50d429e8161014a003403a80791cca52b40d78229052a05dc21080ab05433fb474b8f6f0e623f9a14ac1851e3a10a2114c6150c6e01e4039841b084a3e447ad8f591eba00047398f410c9604e44f9417fa86a08a414a817f083605d46c3422982ea08a214dc07900e601dc9938f3b1ce61d541018f2e853301e403993271e810996039807721fe23ac4518adf11fa23e418d8287111a27e2114c2990452099414cc29925b250d42748615295a05fc0ba807500e63c9c7918e671e3e0f340d34299a86a) (ReplayFast.packedGroup 6 0x1a9c15c8003006a006c01088e31c710086012836100060ae4353801d004e00841e0801b290a00d417b82f3024616d417d888f04be01fc08c896309b2133442f401b8d4e0ae4001801b0043031c3c783bf1149006e1b09485006a50fc00d802105720f042c189b30032043a01ac6a70572000c059816305ee1e3c07183c0804f0094013812f290a12e41309470804f009400e812f004e0d841e085830d4e00d42c186810d0e00649fc40358d020ae487240278d021a9c15c80c11c71007601281cf004e521435382b9003a12e4130868c803b008c00e83610d4e0ae40018055078207d417a82f701c600d40674055804e008c35382b9000611043c78015025a0bda01ac027004600741b082b9078247a420983aa804b015401582b9004a007c1b48035002a0db41b5403580aa007c001910712d20da4014802505720b941718d6b0e46468c9068aff0f1e1bec3948189006a1bda02ad2d9029e000c57f813500de053c17182e105f60ae400182cb0f1e0f042d384a70956035c07194710b6223c4128827702b201547e083cf1d15015602e83cf00aa0644135405d80063bbc2c98eb108be070c33092bf25023a6202ac055079e09ac8549037087e19943b286f9220a289c02e812a82b30034165909721323b7484a8fb503f609a421f8207032227d402e81c681af04d4001814f0f1e12ac25383c10b4e01bc17182e105f60ae4165815917422a542d8827702ba035c725827124c20ac400c92670cb9035e006866108be22a4135903320aa3b8c80c8191086e070c06b93a482bb0f241e388a91d4e3bcc0ae8191086e3bd43198eb30cca070c37c92bf144e3a6c06b92811d81056639583c70d7d053e35382b9026a12c425382f7029e0efca3e8122829f37fc1e08015018e074a09ad2d90795048e15c84b1174216d4a8f410f88ea160c0f340e38b4e0b2c877874b02c651f43a689830e4a0b8c394872304b648fc37d8189257e1bdc0e081c304fe18f487d872680df4b644b440699cbe17bc200405780ae346c03482fd18ae015c68d80690d420bec706833f00de2df40f18d110032048c679406980d22df45ee810f18ae038c64981351a22048c0278cf2826b059c034cbdd021e015c68d80e31926452c037405781c6324c1f68b0100ae34442ee817a80af015c687868f01c6324c49a81e316fa04d468c8b7f1a2e07cc30286ad106654ac53e806919e618c460f413583c62df402b8d0f1602038c64985e30c160a24589845519924c446898fbd1a2d015e5808ef9026a34640a78c57051e3714419877d00ae078c5be8d170472307a02bc14f160204d468c85e318ae0a3c77c8dc510721dbc10880570d52038c6498d11036a4484679837309da0f920a7c14f021e2f720a7c17f1a2224d458081351a32078c5be82890bc63be40c182f910721dbc108800702b504d658080631a2217740be40e3826a34440718b011a36179c0fb814e826b2c040718d1b0bce07dc35888390ede0f0c4eb805f0006078c62b948316f9038e1e1800301c605640f18b7d026a01ba0accd110dfe315c0918cf30ec216ac0dc40e3960236445808d130406038c0ac8bdd03d6344468c86070395056668882fd18ae048c679801902b1038e37180e31602344c2e983c303f9038e68982031a2215f4071820b16f9038e0fb86170c3a34640718cc88417344c1018d111602174c0fb92c110061edc1058d190c2a33241bc83d884174b04402877127e5080e1e180030406078c0ac42039602275c02f8d130ba60f0c371861303fb4b640fe82cb1f2907f68b18bdc83ef275c26c84d51a3616ac6874123824606d60da8d1a82472c04091847d0b1e07f4649837b0bbe07dc53e8c930dc6275c02f80a9074a4b6477140a98c2a150c86780a90d7d07f68a5812283ef048c580837b03ee07f43ea87df25ca345a0fec4c506f653244eb41f78bbe1b8c39f91511a262f742be81eb0b3220143b88d91041906d60bf8d0f080a07ec264814f829e1ac20bfc40503f605f677c817b8d5a053e41987fd23f6345a091c47d1a32053c68d8b0102461b4414f8ef91b8a20f43d68e8682473464580828f029e346c2ea8607024633240bd8a7d063a1e9c8c841239a32053c68d85d5162a0df409191171a2d05ee68c8b01051e053c68d85d50c0e275c26886b11abe20f41b987ad23aa48b45be414f96fe3464580828f0c0e053c0bd8a7c829f346458085d91a2e15fc147814f0c0e11f40be829f0dca307c8a48b7d217a1654003876a82fb346458085d91a2e4c9418a8c1e82f70c7469687a52321053e66493591a32181c0a78c930bae2c0414786571042509c4a4415980de2df20a7cd19160217641478cc906fa181c944893708aa343ca0983ee80df315c68c85ab03720c6c58082870b560d1c3d287fd0c1601bc679829f0d2605365bf877880df2c0408d84e50a82128c120837300de344209acc5716021cfc2d584e516fe345c14f8cf30c0a4f42087cb01059604d468d8923021e07ac689413580062c0416581ad1a22078c0f28b7d026a053495c8d130ba2275c0a78d19076a018c6a98cc91a1e4e0c6f5809f0c22434c26b8dab1e6220e411a820a829f0a2493d9500829b0ee4001413580062c040f58332821f0bfc491803c81cb03941018209203d0396458905a81b7361416f8db4812b07ac4d0407983c6)) (q (ReplayFast.packedGroup 6 0x33748fd8ce6815f01e400740a586fa0aea03fcdd5066a260203bc1b1013218741d78151015e0fe46ce80c7018a1ffc4ee92b300bb1b1c36a8076808b14dc30e809907fa0e14217403793ea00d400792d900be375419a8ec2806b03040078003188200d402e807f008a029465080370e7e530c50784c509ca32b402b93e1191e037487a4037806e0294650869115be2efc658828f0c0e54646054037808a00dc14f40a5808a017487f804b01aa078c658829f191e2d7434992032165011619f81b8807b3a1c3d680a4806f1d8402e40359952000c62080450196003c5df8035195a02fc2d3807f00ba43fc56f81eb006e00f465892d900961b8c13680b11942433c64785c70216320a065c00318820c54605403594ba032c18e8034819732b42c080bf21fe032c650860114022b7a065c1e30089032695c9012808b0174022804b196200d45ae828b06360cfc05f85a721fe18dc2c58adf0b9a0e841558e1c808b2b7c05f8ca1006a43fc0228b5c817f169c0078adf177e07ac00780030a3601fc02e803d25b202c43708df10d660a7c64b9143221d02c605f87690de901fe56f80b100ba1b5c36f8dfb1962000c03f828f188101fe058861b0006003c3b4805d0dae1b7c6fd8cb119421764348861d0bfa00d46418c0b062a545c03f85210a56456402b815f191d02c606080cf0dbe1b5c02e93dd15be032c0018ca10d224f042fe90ff22c61da4064876701ae1f7c06d80b101be0a1c5a992ad16b1037e61992ad1875036e02e80030ec206e206bc0cb19421a4400193c10bfa43fc86b86d3168630ec78d8bf4819f2b7c0658003194232c415581a70bb2003c3b48335209d032e00193c10dbe1b5c02e93990c320aac0d380c1001e000c65885fd21fe1da419a8e072096032486b8c3308aa30da064c05d14b21d8414f40c18b560172058cb55050e314a03fd0ff1906032464b406f8006003c1a1405d801e21fc659405b932a18144f140558d86148c3bc40518fe615a2025c6e30b5a000c8b1804b03c636fc371861300a24dd47d740518096078c8d28e491b7e541402893e926710146371873f0b06032c462404b8c261b8c3334005804a0012013c02510661a3c0a6402583061a5c0258027004a11940a180190cda1a3c007811b0e0e0e1c5448157185237cc02b9373112234fa025c1fb03061a5c35885bb0772274a013c1830d2e07ec35880251a42135c4f540258772003a00bc16f1709003600680168043003446d401d81624a745a8828f1539006e31c8056801f006c17d800e8037006c0ee801c801f4b64001800f00362b7c658801d0bb232840f182ab034e1ca4215815a803b006c0078cb125b22b7c15c80030d7e0084012801d00aa078c1648ca10c0e48f444c8a05004e219c4768a43187214b40d18c34804f015493689b904863d3c702927f1fc60fdc0b48a38803b0094007801b004232c44de8adf21fe009c0f18ca10c0e012c1478a5d2322007406f87a50a36148c64787fd061a015a025c01b006b000c6204027858e009401092d90036003c65889bd15be000c44a82ab034e3b047c181390d6220f43d68e871881009600d80031882008435492d9004a006c0078cb115be000c1478027208e47b44ee89b924fe51cc1378db6804f008435492d9004a14f400786bf00060b1c01382ab13da26e412781db03c21b840c2927f0aee15cc4d2826f006a48cc4954035833a03d406d92050805009e00682c700362b7c0078cb1051e008435492d9004a14f435f89bd05963b040568f8300a2016c17182e70272281c80086b101ca099c41c883d0aee15c482c87030f5a1b8482f818f0bfa064c21b8655043a4962010c021004e006c6594027a5b21afc007801b00060bec35b93c300aa012c088949f03b603cc2498035137d0086013801b0042296a013c01b02c232cc010c2fb0d6e271a00ec6070d220a3c0ca400fa5b2006c87f800322c6003c00e81e31942008431c805d0d7e1cf47b88a15004e30fc52d8c8104260c7427e40278042017439e801b1906006c4de800f003a078c650805d00421cf496c86bf1ee2000c0138639142a42443068c35063a2812013ca552122294a010c00f138d0076001800f003a458c00d8adf000632846598b5d195a15fc037400fa2c64b6400d8adf0572000c0488ca1001e009c02e802524b600846598b5d0be201be1078c408043006c56f91630122003c01392d900ba00946e8925b230a1cf410d853d1942000c659923d00de52448d2865900421a9493283370acd01be29e88ad058e0cf202ec01b22c60772013d2d90d8e1afc39282052226098a007d16325b2006c037801b22c6024465092d9137a2b7c15c8003004e496c2d9853d230a08bc08b8567035206bc164800f05ce0cdc659936703f62d740568287186a424461940278036458c0488ca100ba4b64012842b004e07240f0807f0236087a03fd2d9004a2b5c35281fb0856009c00d89bd057243949d6807f0592475445082e704263b7c0998fb680ff1a9415c90e5058e22f4420406f83ba1afa02ec01b196605bc5ae40558556069c8234035803600948b1858a804b006c4de86bf15be000c013802522864eb2013c4f50d4e11ac00c92cd091e4fe2012cef120fe0b1c3bb84ad05ce43e47bd939f01c9008600d8ca8803b018c0dc401b804e0074012948506c2) (q (ReplayFast.packedGroup 6 0x3c2036cb11002f024c20281fb004a20cc3fe91fb010a01b4237801712ae0be4351406d880a01b4306808503f6009441987fd00ee01bc04c859d06e622040dc40998a8233c4a63407780da18340fd802510661ff48fd85970af6386c69f82b905f21a9412b868c80db101403b8ce7004a20cc3fe806d0baa47ea036c099010a01dc00b80cb00da313c072c13301ed01b604280cb013201dc0368c4a819701dc0d981fb004a20cc3fe91fb19c601dc00b80990aa6313a04cc33f012701dc042858f0226005a042c40503f6009441987fd23f601dc042814f19cd02160fd80250d9220ca03bc40503f6005c30e806f0e0e01dc1c28097144252e4049808510ba02640dc40c1803e00ac1b8836a81331afc2d94093880a01dc0378707002e07ec04b8a212972124401288330ffa47ec41a861d06ea024c02b4097870a475203bc405004a20cc3fe81fb23f601da049ca8b0a46351c0918c6a80ef005c2028025106601bc09e80770e0e18743478fa70126025c31c82d917f602643668a7a81332fec7d388351066163c0ac86f0812f01bc049853b002e101409e80770252025c30e80992226109a04cc06f0196005a049c01700de101409e80770132005c0378405027a01dc0ed8129012e00b404980c12226039427f40c180de101409e8017004a20cc03b81290e0e076c04b802d01260a7c0418fa70eb220d430e868f0a6a11ec2f7842717f60fec37880c101e655440a08171151503ce8ee877a81830a7c012883b0fda20cc3ac86a9020253fc079854715021e448668a6e8127005c049806f0e0e187435480c10d8e3bdc29a86ef2972436ca7f40c1853e3e9c01288330b1e03045fd802702b3062c783412980de1c1c00b861d080a04f403b8099037e2e2c29a81b90183015c14f86a9002e009441994b90aa6030409480270f220c642694099802e0784065806e80ef02640a881e102b201dc9ad906c82b30be40a6c0990a860b1c13d413d804a20cc3fe81fb23f6255a094c10124a63ddc60a8a6f1cc6341a042c61d24ea09249fb832d08521b64331932b06de0212072d26d0dba4b5a065c25320d902e628e84c90171005e0658b970196005c0d6802510661ff40fd860f00de386c1dc8d3e8197005c0d6802510661ff40fd91fa80c3144402b4017880a009441e87ad002e0184591801d068d0186202802510661ff400b8c7302b9015634c8b30802f015400b856102de2d0402a80170ac205bc5148055002e15842c7816b00de06cc012883d0f5a20ec3f6816f0c862c8c5a885290786158435488b501ca2a741a383450e0e0a14146832516f624fca4980cb0279015603081591f4e04a4591868f00aa0a7c0b14055829a18540308159080a2c8c02a88e500ae055c5bd414d80c205647d3812916460532030c159080a009441e87ad02521ff40b7815f00c21db40fd8aed030e2be20afc16f03f616cc814816f06e642e46b380ab28e905660ad8471080a07ec09487fd0b1e2d940b3815902be0dcc67e805682cf02fc0b7415f880a009441a8b230d1e3b345b74159934e2e520a6c58f0d1e2d940a68778825320cc012840480c301bc0f98343004a20cc3fe806118a6061c8fd8c48817f01bc030c86b00c10156300860f172d005e00b81b3164601bc094870709da02fc70b802510661ff40fd868f0b3a0dcc700805500ad02fe03781290e0e163c0ac860d017d05663478b23036607ec012883510661ff4094806f0e0e16740ac8a68825306cc01288330ffa07ec094815f23f6292a0afc129145206cc012883d0f5a1db450841298366009441e87ad1066057c0b3876d02d2240c09441698a5a2be20b3c1b302ce14b45bd416792fe00944198b230d1e058e5f4877882bf314c2968b51004a20cc4158c0082bb47ec635415b8e0e01ba0acc37306f23eec01a92c500ad055e27b851f004d053e306888880c313b4030414d96de14ac5bd413d899215a209ac377006904ce93180b3069651d400a412f89e63fd2053c2cb014e3512096c3b11df90116001804502a1018608d940f22220182095c5ef00ad048e3488b4a804330c40f18d3b163e008408f8d4b0bb2181c638818f0f4a35243fe857f0b29047e02e85b2804334ac0f18d3b0d2231c458f861d080e27d413680fb023e0a7c02b86c7176a4ee46a486430c0230c418a93251c8621d42ef8020823f09b4638811f062a30c208fcd2b0a3a27d46388d0d01f602e43d287f1068e354414185470ffd046601a80e306ee33ac0258cdc822f3a542818eda821b1c1c14f410b8f6601ba010c4370ef220b43a287a5032604f41a3825d051a008207fcd4b10ee352207ac31f171903ce367817281db14d402b40e595da1db45b740e38fae00d206fc5cb0069037626a803481b7114c01a40d786f600d2067c61326220e4c714913d065a4632065c437004100ee15186eb0c2e00ea060c1e30182237449e40c183c6076ca5c94d5019600b406083670572003c086811e8183076ca6a80cb005a17f406081c505f252e415c8cb510ba02ca060c1db29aa032c01681e305f217f400780c1038a0e1471980cf059a0a8c1498de11002109a067d02505f2535415c8b0b1c620daa065c1e303b60be4a5c94d50bfa0ae407680c1038a38cc42e80b30bda0dac8ad8331036d031e93188ac8183071407f8cd8817f129453240b1891a) (ReplayFast.packedGroup 6 0xb2011c00d03c601bc1a180251066001c3478023004e1c1c067829f1f4e00b63f78b6b0ef1009e011800d03be07940f1806f000e009c01687ef03c60d0c9c6803f804a20cc3478fa70ef100b60a48098804f1aa41a186ef16d21b8436387ef033e009a011d263000e527c01186a9005a02ec57f803f0dde0b3c1a9403f805a001ca4f802306860ae400681df03ca078c03781f301c21afc088810f0e3e1984159883e805b001ca4f8023001a042c0f1806f005a038407c8153037900b6003829f1f4e0d0c01288330d1e2da459187788047003403780070726455c8b6806f0726042c14f81e31f4e0d0c01288330d1e2494591877916d6038491c83e4800f003403180230c32005c5b5802d00de4c441c981bf010606c41a1801d004a00fc419877d0ea6001c637402d802e008c006806f03ca00b2011ccf7004500fe5cb8b9b1f7a2e4a011c00d03c6015c006806303e600fc0118025008a20cc45c8b9716de2e6c40683eb11a22e4c2c1806f0216205c27394211cb5008e011803e808b00340318045062e30bc022831b00da00fc14481b1000f01b401288390ede07cc1088007001a31ac47b81e503be0ae47de810f18d10116006803f271a009c08592ec807f4e3402b88c917aa009c02b8bd5119200349c68b7f00c607cc036803f0d1e0a4434c9419146a256c5e6403f80aa145c148403b8c46144a016c61907264d4c0df401783c6003600b800d150a00fc01d802d001a005c5de81f31426011402884070e0e012446a803480a314cc3638017128a500c51b9367058e0b142c686a7045e06ec6984045805a005c5c68d35007611ac0068bbd0d1e015c022933b19ba455404483eb00de437c7a484e3058e080424f404580a200fc01d802d0e0e011443f4051801a005c291805700a233dc665405182b600ea024ccdd0f323472022c025106a005c5de868f14261bc201fc02d00ed00ee016800d002e00ec07a8a84807707cc00b803b007e2ef400b8900807f003400b8d3c807700b400b8a12805b003401d806f00da00b401f80251066494c00b8d01150a279c64c888500ae0ee40ed82b9095d00fe00b803b1a0201b4006802d150a07cc43f834317d61bb434c89e719321aac4199253110a015c77b812c80770034036802d002e2514024806e805b00b4027806e805b005c5428d1d0a5234d40f9868f1a02132435888331076494c40687ed005a33744ed94e51476279c08294c90ada222c24384091a7219cca5e85f4805b07cc00b8d1d1a0201bc1e18a85080e279c26486b110761fb43a3883324a614a400b8d77110a0414a64856d027e04ec243843700b2064423483810aaa1f9c3d8400d805a005c006806d007634e401f801703623474022805700a209b46804051802e2faca808833099202e40284045802e2faca8081b11a3a25140ea8d0109920114028c77319b90116099953b06aa011201fc00d002e34e469a8945005a00ec0d8806f03e60094a5c94d505f231d4419883900b6076c080811102a2340414f9253101a1c0c7bb848b012e015c66e878b12e234c201dc017184e005c5c68317170e06c40378017177a07cc02d9477021a4da2016c00d00da0d0c012883d0f5a005c6328d39031e309a006c017184e00b40d8800c805b00ec016800d007e496c00b802510662ef4347805d017e20240288779062a3192028c01713b500fe00b8057067200fc509806f0e0e005c0ab8d00807f009441a80170d1e2d9405f8fbb02ae32da01dc00d0d8e16cc05f800d11ca17f436385b324b600b40128833002e2ef434781b1067231843bc402d801a008e0d88342801b01bc00b8d1d001a008c01d803f00ae00b40c6814b0e0e05541d1402d801a076c011805b007600fc02b853723b6078423c81f3053e00b402881db29620d8c0f8814d02a100b614f800d03b6008c02d803b007e015c29b91db03c211e415c86c703e647546cb802d01820146a19854700a100fe01288330fc6494c3fe8017177a07cc347851d00b6013c0518c271a020c5401f80b10ef1028e00b8c6480b7005c26291431399008e1a180e5048a0d0c30b86eb059e015c072829f026654ec00b895f10661ff40118343002e1a3c66e8d35184e3404a5e8124804704cc375953b03e602c2006c01703e601bc1e1802306861bac05185fd0d9a2d940658b2b00b644ec2038707072a1a6415b8cf5216a015c5558109106620c435781070206119c929913f090a0b6c1af81e703820032051c02300de005c5de81f318ee0a7c1128077802e24a4613402380de005c0128833004631d4383833900ed008e07880251066005c5de81f30d1e0a7c3bc833929aa0be4a6b81e70046028a078c025107a1eb40f9806d0bfa2d942a1920b01e2285c17c94d7014503c600b876d1719032e6128605166d01de00b8bbd0d1e2d949b4877880db01b406580770ac201bc0f1810b12061c1c0f989f70a922a74576861128ee135c4c440cb802e2c4455e81e313f6078c48180770ac20a7c57c8a9d0992516c0f994768127033c43f407780ee024c5844099853e02341cb8acc81270d0c0368acf00de018c58e81e301260ee458b4093804a20e438181fb153a207c58c4077802e01dc5848063162101de5848077002e02160f18b1080ef07cc00b8b1100de2c744c485c9153a2be430584d10d6220cc0d88a11063e)))) (q (q (ReplayFast.packedGroup 6 0x375c1a280390616040c073406f81760c548ea806e8087024400d829f010e05c402140938046016404881e301ea0c543fb409180b2024c05b80b900c628f4003805b050e01140468087013e024205cc007011a016414f8087008a4f4402d409f8a3e0a7c08785b280e70854039409380b6021c0288059000e011429582870d26001c04680b70123024c861408b83c603d2043c08701ea18040114087804618140bf407d828a24b2027c1290dc1010e011808d010d0066021807d009e03d40b4809f011609cc00c408b8032010c03e800304f10066021807d0032022c00183010299022e03e80430032000c504865f037101e67f790a70a06427a027c07d00860064504804300fa013c0a18de500f202e40454079809e050c021807d00f1013e021807d009e018c03cc091138d013e027804300f218641ce8cc5291101e608d807d01e2010c23582c5018a0e3c24b82c7017a033403c81631c5a23c406540cd885646c2062c04308ca271a05ec2c7029a02e483d409f8086000a03ccfad20f204dc90b8ec8809f09d4021c079077201f402780f509c603948a1809f0d96010a04fc07d011a138c8a180ff01ea03942be8707009e027c483807d09c6450c07f80f501ca15f43488707009e027c235849b1bba049408086c30da605b43af85c7039a033c0b9404381fe016c0038043007102be0cd813e81033b9c2818eec80fb031434f84e51fea006423580d1023a01f4383804f02d624c203ec07d09ca006434f80d108d602041b080af109d01f603e8081819a4e5203ec4e500321a7c06883bf08d6045408e8ff509320cd4a828cb900fa020405e91d10986448c08540c581a23dcc278869f09ca3fd400c846b023a04540b58e2f01a502be06291a128f1006600c80af09e2003a057c0af00331a9c00c846b02fa047449882c704ad05f6353801908d6003c9fd8b330db24fe2075c3eb0b0203aa0bdc1290a820114233869300b214f42a1805102f61b0c28d805b02fa03d40c181e3279a001a0c1c61102ff078c003417d808a03ec1dd417b809a05c618a8058825f0c6c02c412d80aa11540244069800604bc1d8812d088e05c403480ab07be42e41ff9273121e0142034c0030762111c0348c9f121a0f92091c123025a259a0b8c171000604bc0228003025e06c40788105007104f6221813c82e304040a1416f9de616e474d4107828e041a0b5d32713e1054e9348153032e1cd20b4c15d00b5037e06f815f1639053683d92d91d9e05345c84035879200d20b3c3d50069058e1e8803480bf017c01a415f8ba600d20aec5df0069056e1e3803482b30f3c01a4157899e00d20aac457006905361e980348297131c01a41498bca00d20a2c5d70069050627b8544827f13dc2af413d89ee0d6a02bc51500ad04ee28c8056825b155c02b41298a6e015a092c53300ad048e2988056822711cc02b410f8d8e015a086c101136d01e62788078821747642af410986e20a92083c6c50ee9040e08280f081ff042408180ff0f32041a084c0390a5e0142083c0570a4600e2081c0390a5a011207fc0490a5200e207cc57d1c36166c644837308ca030207bc4510069017602e802d004a183400b40a780a214fc0224005800a029a07ac0051a750086002802081e7001407f40af800a02ba01bc005006d01fe002807e80f3001403c40f1800a27d2061c005018503960028d44819f001442140cb800a25ba060c0050fd102fe002867c8177001427c40b9800a07ba05bc00505a902c60028280814b00143b140a3800a3ca204fc00516d902660028a18812f00146ea4093800a517a046c005277101de0028bca80df0014626406d800a2f5a02ec005160d016e0028b1e80b300146384055800a352a028c00519d901360028c30809300146954045800a3432020c005174d00fe0028b2e8077001455d4039800a2a32016c00515d5009e0028a9a804b001457b4023800a352200bc52709960292006c5c50069002e0028bf2800f00145ce4001858e0002002c025001a078c006800502160034002887f0e0e005c9d483970046001c31d8749033e009c818808d0082002c0f640279f4e07cc5b488c9052100160028017877201ba002c025000e0a7c011800d03e63e9c0028027002e00b41db803a804f001401280070046003403681e3275200b401c8b97004e2e6a01ccfa727520a7c0f98039185a0c5c5b5829080734ea414f8605004e120418b8c2e805b21fc0498669128100167d38025000e0a7c011800d03e601b495c802d0c26154c3758d53290200e4002803f0c0a120418b8ba903ca07ac04f8ff904623cc201fc29f1f4e4ea461681f3062e4e3414840059f4e07cc5cb829f16822dbc30184810b020014418913f10662034347878314520b3c02b80b706060b5c598403997263e9c14f81f3007200ee6f984808073245466f402d9f4e0a7c0f9868f000a20cc610877903c600b46118317170900b60f9800510721c0c9d48df3005a009c0a28b96805b07cc6a38c59185e16bc0268652804f00ec47440258046003401c806e80470d0c0128833000e00340f9868f03c607940ef80230bfa1b7c30c86130b4627b4016801d208e3864163877902922b3414f4023868600340f180230a36009c9c68b23007d00b600681e31645009e28d81e300de0d0c01288330d1e150c29a80cf16fe) (ReplayFast.packedGroup 6 0x5c564405d802e2d1a02dc0171525016600b898a80ab005c5a64053802e2eba028c01718dd013e00b8c64809b005c6344049802e317a023c6b30001011600b8aae808716b4000401d802e0072020c0172a21001e00b8006804b005c2db400f82ae037467c40038002005c14f8037001e009496c80031a1627cc08c805f13763b7475e83a503c60072001c0170292006c7298e511362272c0018315135100de00b8001159e00e401b8b1100962c740208a9d063648bc3d2802d01aa2be414f869301b22c62020c085006f005c567803900562ab43488019053e00dc0d08abc807f0b1c004403b89d2000201cc5ab000100de3008b18801f000401b804b1a3a003c0ae8b08801f005c00792d912fa2c24153803313bd00de00b8d29001e4b644be8b09054e277c0a4803380be3b62018c1571dad000e0a48609000500b600085ab004500ae00082fb001100a60aa90c08047005c0dc401f81ae170200dc05f02923bba00bd025000100567c682091d01002e0058015002e006c0ac80811d31006e84785031fd1005e0b3815b022d005600a816702b63b8200aceed02b24252005c16f1fd600d403c40098002008c004801b002a002c016800112462c5a005c009002a45948d580c6801300a400a801f03fe002400b80012296409400589a524c6014a014c01f00362c5a00fc001001600548b2800900520ba458e90691246269481e865120c9005e005897d25b2005c761401b8016007c4be85a7002a07fc004802b00164b6476185a710a2006a016c199067500ae83585a920d100a683481e9040a0aa4090903c804f26c414789f2802b0004812801521f1002e000902500160004011cb89001d002e93180011322008c02593eb064202cc005805f03c613c4155807b115a4ae434e88c50766160c0f286db03920b2466680b516cd002e01181e30002008c02593eb05562e0c0058eb6804b03dc0aa8cea80474fac6b7801f02ba4b64767805f1321007e5c480008037418c01a9064802f41940b39068802b21b4000400b8512367a003c175037100166b785c727d5000e06d92e88003006400a80010006016c00285cd0059001600d80450d26016c00280070016000404680168037005400183b90002190c04c401780e20132005c0150002190c14f800b003603d40118005000e016c518804c801701142958050800b016c02281e301ea00042ec800500a2053c40187ed0f8a14ac060804d0d8a190c00a808722020c6401c81b1025a012420883e7004603a4094811300c2151c2b54005800a1a4c0224005800a016c01c80ff009a0c6404680010c86021c3b387df03c603cc07a40058c3a0054099953b06aa00140a8802b0052007c902400586ae0952000c0550002002c00a8553004a218401280150aa60014a5c82b929ae1a9c931913505ea02cc25c90fc800b009407a80150aa6023414f8003010e455400b80b116ea0ad41dc896d28ae039400280470062101c09593f702ca029a00bc01524c602cc001891b0772001600a855301e2009407a80270dd628b4004808701860014036803f002e0102013c0150aa6009c01d831700b9009600a855300061bac9318d53076a00cc059823310b2341486c80e10592044407781410c26436c0ec813a8017000400a80550aa6000c27381b100c62dd415e82b900d22dc40d581308003011402a80010d26005417c8003010e0234005804d00920adc03184e7077203d409180e50afa03e423380312325000607880550996000408081050049005e18b801700ed009600a82f9000600e40118025006200b61dc80e4804b00542a9804d05f2001c10a9481060a005448d80510aa6013400580070d26000c375802501ea184c1dc804f01ca119c0754025862e021c02880c1255a01cc87a87fb010604a491087cd0309000600a80030772039400a808d00020be401880f109961a4c01c800b009a0adc01284671f161f3c33b8581004500960878129025639fc02880231c8203d2000c0150aa603c40b08007009a3de4095805101120284000401b8006410c04793110156026439c4015802a0154022801b00720164043808d14ae1e948ce805a8043035c03e401b810e00b400d804500a2013402c8021000e04bc011808d00ea1e04145823880430164026808d062a27e43ef805b004a008ca94808a8037013400a802d0036021c00780230086039404c86370042029415580bf00b6387c01b85cd07ce4b0a021c00f262203d4010802300b628c400340378c3236245da402d802a015200dc04d00360162012c5d90115006e005801b00860c040128037005900962958025006f00dc1dc800480870cd404b8015010e0c0471080a32a2d006e19a8097002a021c00d8021014a0aac23f401b866a025c00a829f003618740f187dd060205441d7845f20d1006e00a80a5000e47340114015809a024430b801b0086003c037817b00fe1ba492d811f1e2a04f40d2801480ff01bc00d809103c603d40468059008a008407d8051062a19c2037c01b0122078c51e8087008a00e408184168087006c04881e3147a021c04b804301fe02ec00581070071010e04881e3147a01fc02c829f010e025c04683151059006e04881e301ea0114049809100360a7c04380230afe010c1b9806f00b2014404686930efe1d743bc87a50c2e03b48ea842707ce)) (q (ReplayFast.packedGroup 6 0x3c00481050056040401b8013008e028c01880390162000c052801d02aa4b6400d401d81060072001c0190dba150c0218002803b04040108081005200740864029805600d42ec85cd014202d404c4021805601ec04c85cd24c60432009c0390025007605580b6802700dc00a80bf0025004601b800f00220a3c00e8101002a007c00980070056498c01085cd0131008676080ad00be0154021401f805601ba00ac00700564ae2009d263140d004600e802b008e01bc00392630025002600c800903c601cc0158039053e342c5ec8d010d22181c0d08c18801300e403e926300320344031802b001e040400484c5027239f402a80808013006406880630e52006414f80d100c601cc015809100de495447d904d1c0e435c00485fd0f82433c011400f800e0064008807d00720a7c00792d9005601bc0108015005200dc02f8ed90122026400f802e8053006414f814901be02ec55b806116060c54014401180720064015806f0042005400880730092132c01b8045006a00f2022c02b00a600dc003804d0b9a00fe0f580c8807b020c01f8f98806b00ac2ec802f83c60282008c021005e308c008801919f21a4c14f802b006e2f9c169951a805f006414f8021005e495400880371832340418a803c805f020c2658021000e02fc05e8126801f0064262800f00fe0202010c02b163a01bc023804b003b02e401c80b2802b00740318057002a00d469c8015163a171c0038d42802b00e401a801500c600dc027801d004100560318015006a007400c8045005e3402022c019053e00bc68e8b8d0996182c18d808300b100be01b80218bb2015a00ac01900c600d40158015007202ec48189af0e320a7c00780c7005e42cc03b8045062e0082017c019053e00bc02d403580a2004402e4015a5b225f401a80150512024a02ed2d900c600dc00e803480af00fc7c14051805601bc0238b1d00c6012e9318015807e00547c04047a862014201ac05f02923b02018c08f00e900be548882c804b017c0184009808e0022005c02b12f9001e02e802f0072008c0038543025205e4057808325b22a9c4b9800a800f00ac01c80cb22ca0024017804700860024017803901960314044805d008e4b6450783bd0dc217f400380250c7a18548e983a50956015a012c3bd25b200bc01c802301160314044805d00f616fc255879f232a019c02b4007801200bc1de80390112009450792d90096032c1118fa7018a0a7c01191a900ba01ec6c28007013601b4043863d0b7e15ec50f8035017601c404980970142017c7578ebb0456156a036c3a508020212025c02f018a0024017803900460224023807b0056009404e806d03a200241638009005e00e404480cb018602fc011807b00560094023809d00da03040f090eb00ba212c05381db03f2089c43780a50096281c01b40c3801200bc01c802300f602240158025008e027403680c103c2484c30b8667030202cc0458153174103061618008814f0da4200406d8d0a01b4061409da3aa5414a9d408580de012c01ac085013a056c01a8ed8813b3b540ac908a810b421c76981672111012e2148097073e012a033c067030901b6084947c80bb00e406580890056160c000807b0c7a45942df402f80120b1c015807b010201fc065802f03b607e404280bf0046022c02a80890db618f42df81e10e6a05dc8a0402f803200ba02cce111c264e3a02ac07f00461b74067402f806e00bc039807b0102027403f8023011602d4069808501962bd4015805500a201ec040807f004a0a2402c806d099602848264059851201ec040807f004a176482d80d5209d0156012805900ba015426585d901264232017c07b0102027403f8023011602d4042829f005e00dc5bd831b0eda1e946808d0b052e17648e1402f80f6020404e807f0046034c04280cb15ea00ac012829f014e01ec040807f011602d404280cd005e1a4c00e80d9271d00be01784cb1736181c32680c120b5033634980850ea20d1c3d280d90ef24d8c30580da816b002436e86d50db601ec2c18e03016a435416380cd0ff1036e5b493111a7103667098e0901ab132c04b40d3810a01ec040807f00560a7c67c869301a62f9c5c28d290c16068461140d380f6020403f804881a301cc3a8950a813b00ac03d808501024b64031807f004a0074068809d209e058c82540d19d7e415c0b3905a815f022405740578016015a010c607004101ae05c806a819f18b40524025a2d60092066c0fd226d031e0398aa31562031ca8c404b80962f3204ec09d02960242038c09101ae0282013c07301ae04d40384017802e009a002c0170009012e00b8c108003012c00040cb802e43e2063c017152d031627280008187005c4f8409b802e026a04ec09d0001004600880008183005c13e40bf802e26ea05ec0170c7d02ee00b93ea8173005c4dc40b7802e254a059c017291d02c600b82a6814f005c59140a5802e46e2051c01703ad028600b8d6e8133005c6ed4097802e2642049c0171705024600b889c811f005c8f1408d9bf60002045c017293d022600b8f7a810f4f8400040858e7e0002041c4eb0001020635a800080ff1b94000407d8d3e000203dc69d000101e6371800080ef005c5634075802e235a039c01718a501c600b8c4480df005c19a406d802e26b2034c0171361018e00b82aa80c3) (q (ReplayFast.packedGroup 4 0x2c96c802b001e004404c86f50006185401889eb002700dc00592d9004a00ec01140118056004400980df006e011c00b89f2802700dc000802b02be005406b80130002057c00a861500164b6401586f50062005c4d4897913423e1c3c6899b028e03b4046401780164b64019401580164b6401580a10066279a009c09700be055c02180650012028a008c00b25b200ac01a80110dea1854018802c801f007400f8011000200dc015803500260054007801700821834315401f803a000c96c802b000200a400f80bb000a025c00c805f1dc5007e0008029001600dc0af801f01ae422200fc15f001600ac01f802900164b64015899f178e017c09a8ed2803b00dc015809900164b6401c801b003e000402f801d00524a3c76940398056026400592d90006000401480391da6017c4f54039826a00e200cc01900e1009e00c80268087006404f40418032038a004c009015100f600c838a8073006410c403580320242018c009219d00be0048042805300641d24021803201ca00fc019139d007600c8cfa8037006468140178032330200ac01917b1004e00c8d0080230064685400f80323062004c07900070054001802b012e0024020802b00d6000c4c48007045a2a848094009800e000c4c4802b13e627ac00b85cd012a4002001c01f0022) (ReplayFast.packedGroup 2 0xbc000864300050006007800300d2002c96c8021000e001437a80010012021c01480271da6017c03b8061001a4222004c021000e004c002c00125b200ac04c80bb000a025c00c805f1dc600a400480a3007a0414742400f800e002c96c802b001e004404c86f5002a00b4043801a802b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35426 : (runProg 6 (evenMask 217) (s35426,get4 s35426 0) p35426).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4725 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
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
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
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
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6499 := (m.poolC false [23, 30] [60] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h63 h64 h76 h80 h82 h84 h90 h93 h94 h99 h104 h107 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u35 := (R u99 Z1765 99)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have good : Claims4 f s35426 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3780,(R Z7586 u116 116),(R u1 Z4 1)⟩,⟨(R Z969 u67 67),(R Z4910 u84 84),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R Z1920 u117 117),(R (R (R Z5520 u63 63) u93 93) u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u62 Z2777 62),(R Z6488 u116 116),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4132 u84 84),(R Z7765 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1177,(R Z5038 u117 117),Z1177,Z1177⟩,⟨Z2145,Z5661,Z2145,Z2145⟩,⟨(R u121 Z2958 121),Z6739,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z440,Z4492,Z440,Z440⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R (R Z5171 u63 63) u84 84) u127 127),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2308,(R (R Z5778 u63 63) u127 127),Z2308,Z2308⟩,⟨Z3333,(R Z6891 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u80 Z691 80),(R (R Z4758 u76 76) u84 84),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1735,Z5295,Z1735,Z1735⟩,⟨(R u57 Z2518 57),Z6052,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3534,Z7119,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3827,(R Z7632 u116 116),(R u65 Z28 65)⟩,⟨(R Z1072 u117 117),Z4931,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1960,(R Z5569 u93 93),Z1960,Z1960⟩,⟨Z2825,(R Z6533 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z297,Z4204,(R Z7838 u116 116),Z297⟩,⟨Z1222,(R Z5091 u84 84),Z1222,Z1222⟩,⟨(R Z2187 u122 122),(R (R Z5697 u63 63) u127 127),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u121 Z3048 121),Z6810,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z493,(R Z4575 u117 117),Z493,Z493⟩,⟨Z1553,(R Z5208 u93 93),Z1553,Z1553⟩,⟨(R u62 Z2356 62),(R (R Z5846 u63 63) u127 127),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3380,(R Z6922 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4812 u63 63) u76 76) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1757,(R Z5420 u93 93),Z1757,Z1757⟩,⟨(R u82 Z2596 82),Z6136,(R u82 Z2596 82),(R u82 Z2596 82)⟩,⟨Z3613,(R Z7186 u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3868,(R Z7691 u28 28),(R u82 (R u65 Z64 65) 82)⟩,⟨(R Z1102 u18 18),(R (R (R Z4978 u63 63) u93 93) u127 127),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R (R Z5597 u63 63) u127 127),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6628,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z326 71),Z4327,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1277 121),(R Z5117 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 (R u99 Z2235 99) 107),(R (R Z5716 u63 63) u127 127),(R u107 (R u99 Z2235 99) 107),(R u107 (R u99 Z2235 99) 107)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6837 u116 116),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z599,Z4688,Z599,Z599⟩,⟨Z1608,(R (R (R Z5234 u63 63) u93 93) u127 127),Z1608,Z1608⟩,⟨(R u126 Z2393 126),Z5866,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3428,Z6986,Z3428,Z3428⟩⟩,⟨⟨Z811,(R Z4852 u76 76),Z811,Z811⟩,⟨(R u99 (R Z1814 u67 67) 99),Z5454,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2667,Z6244,Z2667,Z2667⟩,⟨Z3674,(R (R Z7285 u104 104) u116 116),Z3674,Z3674⟩⟩⟩,⟨⟨⟨Z162,(R Z4020 u76 76),(R Z7732 u116 116),Z162⟩,⟨(R u7 Z1141 7),Z5004,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2055,(R Z5639 u117 117),Z2055,Z2055⟩,⟨(R (R Z2927 u104 104) u116 116),Z6708,(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4411 u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1372,(R Z5138 u84 84),Z1372,Z1372⟩,⟨(R u107 Z2269 107),(R (R Z5746 u63 63) u127 127),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z6860,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨Z652,(R (R Z4731 u63 63) u127 127),Z652,Z652⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5260,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2454,Z5984,Z2454,Z2454⟩,⟨Z3498,(R Z7032 u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u90 (R u82 Z907 82) 90),(R Z4889 u76 76),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨(R u99 Z1853 99),Z5489,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨Z2683,Z6416,Z2683,Z2683⟩,⟨Z3733,(R Z7358 u28 28),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3789,(R (R Z7592 u28 28) u104 104),(R u1 Z9 1)⟩,⟨Z989,(R Z4915 u84 84),Z989,Z989⟩,⟨Z1925,(R Z5525 u93 93),Z1925,Z1925⟩,⟨(R u62 Z2786 62),Z6499,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z267,(R Z4144 u84 84),(R Z7774 u116 116),Z267⟩,⟨Z1195,(R (R Z5050 u63 63) u127 127),Z1195,Z1195⟩,⟨Z2161,Z5666,Z2161,Z2161⟩,⟨(R u121 Z2962 121),(R Z6754 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z461 u26 26),(R (R Z4511 u63 63) u127 127),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1459,(R (R (R Z5177 u63 63) u84 84) u127 127),Z1459,Z1459⟩,⟨Z2320,(R (R (R Z5785 u63 63) u117 117) u127 127),Z2320,Z2320⟩,⟨Z3341,(R Z6896 u104 104),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R (R Z4767 u63 63) u76 76) u84 84) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1741,Z5300,Z1741,Z1741⟩,⟨(R u121 Z2547 121),Z6068,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3550,(R Z7133 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3833,(R Z7646 u28 28),(R u65 Z32 65)⟩,⟨Z1076,(R (R Z4936 u63 63) u127 127),Z1076,Z1076⟩,⟨(R Z1972 u104 104),(R (R (R Z5580 u63 63) u93 93) u127 127),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2847 u63 63),(R (R Z6551 u28 28) u104 104),(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨(R u7 Z306 7),Z4224,(R (R Z7848 u104 104) u116 116),(R u7 Z306 7)⟩,⟨(R Z1229 u84 84),(R Z5096 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u107 Z2219 107),(R (R Z5701 u63 63) u127 127),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z3071,Z6818,Z3071,Z3071⟩⟩,⟨⟨(R Z517 u43 43),(R (R Z4588 u63 63) u127 127),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R Z1577 u63 63),Z5216,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u62 Z2364 62),(R (R Z5851 u63 63) u127 127),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3386,Z6959,Z3386,Z3386⟩⟩,⟨⟨(R u80 Z788 80),(R (R (R (R Z4825 u63 63) u76 76) u93 93) u127 127),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1761,(R (R (R Z5430 u63 63) u93 93) u127 127),Z1761,Z1761⟩,⟨Z2620,Z6172,Z2620,Z2620⟩,⟨Z3617,(R Z7246 u116 116),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3876,(R Z7696 u28 28),(R u65 Z68 65)⟩,⟨(R u82 Z1108 82),Z4985,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z5604 u117 117),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨Z2885,(R Z6668 u116 116),Z2885,Z2885⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4344,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5122 u84 84),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2254,(R (R Z5731 u63 63) u127 127),Z2254,Z2254⟩,⟨(R u62 Z3181 62),(R (R Z6843 u28 28) u104 104),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z615,Z4700,Z615,Z615⟩,⟨Z1637,Z5242,Z1637,Z1637⟩,⟨Z2403,(R (R (R Z5871 u63 63) u117 117) u127 127),Z2403,Z2403⟩,⟨Z3439,(R Z6995 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R Z4857 u76 76),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1831,Z5459,Z1831,Z1831⟩,⟨Z2671,(R Z6256 u28 28),Z2671,Z2671⟩,⟨Z3690,(R Z7322 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z4047 u63 63) u76 76) u127 127),(R (R Z7739 u28 28) u116 116),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R u7 Z1148 7),(R (R Z5011 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2091 57),(R (R Z5646 u63 63) u127 127),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2938 57),Z6718,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4420 u63 63) u93 93) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1376,(R Z5145 u84 84),Z1376,Z1376⟩,⟨(R u107 Z2274 107),Z5750,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u126 Z3304 126),(R Z6872 u116 116),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z661,(R Z4738 u76 76),Z661,Z661⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5264 u117 117),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R (R Z2477 u16 16) u64 64),Z6000,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3506,Z7044,Z3506,Z3506⟩⟩,⟨⟨Z917,(R Z4895 u76 76),Z917,Z917⟩,⟨Z1876,(R Z5495 u117 117),Z1876,Z1876⟩,⟨Z2723,Z6440,Z2723,Z2723⟩,⟨Z3754,(R Z7372 u104 104),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3806,(R Z7596 u28 28),(R u1 Z15 1)⟩,⟨(R (R Z996 u18 18) u28 28),(R (R (R Z4920 u63 63) u84 84) u127 127),(R (R Z996 u18 18) u28 28),(R (R Z996 u18 18) u28 28)⟩,⟨Z1945,(R (R (R Z5541 u63 63) u93 93) u127 127),Z1945,Z1945⟩,⟨(R u62 Z2792 62),Z6517,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z288,(R Z4168 u84 84),(R Z7806 u116 116),Z288⟩,⟨Z1203,(R (R Z5059 u84 84) u93 93),Z1203,Z1203⟩,⟨Z2167,Z5681,Z2167,Z2167⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6767,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u90 Z472 90),Z4532,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1471,(R (R (R Z5182 u63 63) u84 84) u127 127),Z1471,Z1471⟩,⟨Z2342,(R (R Z5827 u63 63) u127 127),Z2342,Z2342⟩,⟨Z3355,Z6900,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z723 7),(R Z4774 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1749,Z5304,Z1749,Z1749⟩,⟨Z2566,(R Z6096 u116 116),Z2566,Z2566⟩,⟨Z3589,(R Z7147 u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3858,Z7654,(R u1 Z36 1)⟩,⟨Z1084,Z4959,Z1084,Z1084⟩,⟨(R Z1976 u104 104),(R (R (R Z5586 u63 63) u93 93) u127 127),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2851 u63 63),(R (R Z6564 u28 28) u116 116),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u7 Z316 7),Z4244,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1233 u84 84),(R (R Z5105 u84 84) u93 93),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u107 (R u99 Z2224 99) 107),(R (R Z5706 u63 63) u127 127),(R u107 (R u99 Z2224 99) 107),(R u107 (R u99 Z2224 99) 107)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6824 u104 104),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R (R Z4645 u63 63) u127 127),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1585,(R (R Z5221 u63 63) u127 127),Z1585,Z1585⟩,⟨(R u126 Z2377 126),(R (R Z5856 u63 63) u127 127),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3413,(R Z6969 u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u80 Z800 80),(R (R (R Z4837 u63 63) u76 76) u127 127),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u107 (R u99 Z1793 99) 107),Z5443,(R u107 (R u99 Z1793 99) 107),(R u107 (R u99 Z1793 99) 107)⟩,⟨(R u99 Z2651 99),(R Z6196 u28 28),(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3632,(R (R Z7255 u28 28) u116 116),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3881,(R Z7707 u104 104),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u82 Z1115 82),(R (R Z4990 u63 63) u127 127),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z2041,Z5614,Z2041,Z2041⟩,⟨Z2897,(R (R Z6681 u104 104) u116 116),Z2897,Z2897⟩⟩,⟨⟨(R u7 Z338 7),Z4360,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1358,(R Z5127 u84 84),Z1358,Z1358⟩,⟨Z2258,Z5736,Z2258,Z2258⟩,⟨(R u62 Z3193 62),(R Z6847 u28 28),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z625,(R Z4712 u117 117),Z625,Z625⟩,⟨(R u80 Z1642 80),(R (R Z5246 u63 63) u127 127),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R Z2425 u63 63),Z5918,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3446,Z7003,Z3446,Z3446⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4864 u76 76) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1835,Z5467,Z1835,Z1835⟩,⟨Z2675,(R Z6276 u104 104),Z2675,Z2675⟩,⟨Z3708,Z7335,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z194,Z4092,(R Z7744 u28 28),Z194⟩,⟨(R u71 Z1163 71),Z5018,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2119 121),(R (R Z5652 u63 63) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2943 57),Z6723,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4440,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1389,(R Z5150 u84 84),Z1389,Z1389⟩,⟨Z2282,Z5762,Z2282,Z2282⟩,⟨Z3317,(R Z6879 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R Z676 u16 16),(R Z4744 u76 76),(R Z676 u16 16),(R Z676 u16 16)⟩,⟨(R u65 Z1704 65),Z5270,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u80 Z2487 80),Z6020,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3515,Z7095,Z3515,Z3515⟩⟩,⟨⟨Z942,(R (R (R (R Z4900 u63 63) u76 76) u117 117) u127 127),Z942,Z942⟩,⟨Z1893,(R (R Z5507 u63 63) u127 127),Z1893,Z1893⟩,⟨Z2735,Z6452,Z2735,Z2735⟩,⟨Z3759,(R Z7393 u116 116),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3823,(R Z7610 u116 116),(R u65 Z20 65)⟩,⟨Z1046,Z4925,Z1046,Z1046⟩,⟨Z1950,(R (R (R Z5550 u63 63) u93 93) u127 127),Z1950,Z1950⟩,⟨(R u126 Z2815 126),(R Z6527 u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z293,(R Z4184 u84 84),(R Z7811 u104 104),Z293⟩,⟨Z1208,(R Z5067 u84 84),Z1208,Z1208⟩,⟨Z2180,Z5693,Z2180,Z2180⟩,⟨(R u57 Z3022 57),(R Z6774 u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z484,(R (R Z4551 u63 63) u127 127),Z484,Z484⟩,⟨(R u62 Z1510 62),(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2347,(R (R Z5836 u63 63) u127 127),Z2347,Z2347⟩,⟨Z3373,(R Z6912 u104 104),Z3373,Z3373⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z4782 u76 76),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1753,Z5310,Z1753,Z1753⟩,⟨(R Z2584 u18 18),Z6120,(R Z2584 u18 18),(R Z2584 u18 18)⟩,⟨Z3596,(R Z7168 u116 116),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3862,(R Z7683 u116 116),(R u1 Z42 1)⟩,⟨(R Z1098 u18 18),(R Z4967 u93 93),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨(R u7 Z1987 7),Z5593,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2873 u117 117) u127 127),Z6588,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4252 u63 63) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z5112 u84 84) u93 93),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u107 (R u99 Z2230 99) 107),Z5712,(R u107 (R u99 Z2230 99) 107),(R u107 (R u99 Z2230 99) 107)⟩,⟨(R Z3120 u122 122),Z6830,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z561,(R (R Z4671 u63 63) u127 127),Z561,Z561⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5230 u93 93),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u126 Z2386 126),(R (R Z5861 u63 63) u127 127),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3422,Z6974,Z3422,Z3422⟩⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R Z4846 u76 76),(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨(R u107 (R u99 Z1799 99) 107),Z5448,(R u107 (R u99 Z1799 99) 107),(R u107 (R u99 Z1799 99) 107)⟩,⟨Z2657,Z6220,Z2657,Z2657⟩,⟨Z3661,(R Z7270 u116 116),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z155,(R Z3992 u76 76),(R (R Z7725 u104 104) u116 116),Z155⟩,⟨(R u7 Z1132 7),Z4995,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2048,Z5632,Z2048,Z2048⟩,⟨Z2908,Z6692,Z2908,Z2908⟩⟩,⟨⟨(R u71 Z361 71),(R Z4380 u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1364 u28 28),(R Z5133 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2262,Z5740,Z2262,Z2262⟩,⟨(R u126 Z3198 126),(R Z6854 u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z647,Z4724,Z647,Z647⟩,⟨(R Z1654 u94 94),(R Z5254 u117 117),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2429,Z5960,Z2429,Z2429⟩,⟨Z3452,(R Z7022 u104 104),Z3452,Z3452⟩⟩,⟨⟨(R u65 Z856 65),(R Z4883 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1842 u35 35),(R (R Z5472 u63 63) u127 127),(R Z1842 u35 35),(R Z1842 u35 35)⟩,⟨Z2679,Z6292,Z2679,Z2679⟩,⟨Z3715,(R Z7341 u116 116),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4116,(R (R Z7759 u28 28) u104 104),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1171 71),Z5030,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2126 121),Z5657,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2954 121),(R Z6729 u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4471,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u90 Z1421 90),(R (R (R Z5156 u63 63) u84 84) u127 127),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2297,(R (R Z5773 u63 63) u127 127),Z2297,Z2297⟩,⟨Z3322,Z6885,Z3322,Z3322⟩⟩,⟨⟨(R u80 Z682 80),(R (R (R Z4750 u63 63) u76 76) u127 127),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1724,Z5275,Z1724,Z1724⟩,⟨(R Z2501 u104 104),Z6031,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3522,(R Z7105 u116 116),Z3522,Z3522⟩⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z4906 u84 84),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1898,(R Z5516 u93 93),Z1898,Z1898⟩,⟨Z2744,Z6472,Z2744,Z2744⟩,⟨Z3763,(R Z7576 u116 116),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3782,(R Z7588 u28 28),(R u1 Z5 1)⟩,⟨Z976,(R Z4911 u84 84),Z976,Z976⟩,⟨(R Z1921 u117 117),(R Z5521 u93 93),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u62 Z2780 62),Z6492,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z247,(R (R Z4135 u84 84) u93 93),(R (R Z7766 u28 28) u116 116),Z247⟩,⟨Z1182,(R (R Z5041 u63 63) u127 127),Z1182,Z1182⟩,⟨Z2151,(R (R Z5662 u63 63) u127 127),Z2151,Z2151⟩,⟨(R u121 Z2959 121),Z6744,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z444,(R Z4500 u117 117),Z444,Z444⟩,⟨Z1449,(R Z5173 u84 84),Z1449,Z1449⟩,⟨Z2310,Z5780,Z2310,Z2310⟩,⟨Z3335,Z6892,Z3335,Z3335⟩⟩,⟨⟨(R u80 Z693 80),(R (R Z4761 u76 76) u84 84),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1738,Z5296,Z1738,Z1738⟩,⟨(R u121 Z2535 121),Z6056,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3545,(R Z7126 u116 116),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3828,(R Z7633 u28 28),(R u65 Z29 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z4933 u117 117),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1968,(R (R (R Z5571 u63 63) u93 93) u127 127),Z1968,Z1968⟩,⟨Z2826,(R Z6536 u28 28),Z2826,Z2826⟩⟩,⟨⟨Z298,Z4207,(R (R Z7844 u104 104) u116 116),Z298⟩,⟨Z1223,(R Z5092 u84 84),Z1223,Z1223⟩,⟨(R Z2188 u122 122),(R Z5698 u117 117),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6813 u104 104),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z499,(R Z4576 u117 117),Z499,Z499⟩,⟨Z1554,Z5209,Z1554,Z1554⟩,⟨(R u62 Z2358 62),(R Z5847 u117 117),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3382,Z6924,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4816 u76 76) u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1758,(R Z5423 u93 93),Z1758,Z1758⟩,⟨(R u82 Z2605 82),Z6148,(R u82 Z2605 82),(R u82 Z2605 82)⟩,⟨Z3614,(R Z7217 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3873,(R (R Z7692 u28 28) u104 104),(R u65 Z65 65)⟩,⟨(R u82 Z1103 82),Z4979,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u71 Z2018 71),Z5601,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2878,(R Z6656 u104 104),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z330 71),Z4328,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R Z5119 u84 84),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨(R u107 Z2238 107),Z5725,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6839 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z605,(R (R Z4691 u63 63) u127 127),Z605,Z605⟩,⟨(R (R Z1628 u28 28) u64 64),Z5235,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u126 Z2394 126),(R (R Z5867 u63 63) u127 127),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3430,(R Z6987 u104 104),Z3430,Z3430⟩⟩,⟨⟨(R u1 Z823 1),(R Z4853 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1818,Z5456,Z1818,Z1818⟩,⟨Z2668,Z6245,Z2668,Z2668⟩,⟨Z3675,(R Z7288 u116 116),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z163,(R Z4024 u76 76),(R Z7733 u28 28),Z163⟩,⟨(R u7 Z1143 7),Z5005,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2056,Z5640,Z2056,Z2056⟩,⟨(R Z2928 u104 104),(R Z6712 u116 116),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4412 u93 93),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1373,(R Z5140 u84 84),Z1373,Z1373⟩,⟨(R u107 Z2270 107),(R Z5747 u117 117),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u126 Z3301 126),(R Z6861 u116 116),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z657,(R (R Z4732 u63 63) u127 127),Z657,Z657⟩,⟨(R u65 Z1692 65),Z5261,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2459,Z5988,Z2459,Z2459⟩,⟨Z3501,Z7037,Z3501,Z3501⟩⟩,⟨⟨(R u90 (R u82 Z908 82) 90),(R (R Z4890 u76 76) u117 117),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨Z1859,Z5491,Z1859,Z1859⟩,⟨Z2684,Z6428,Z2684,Z2684⟩,⟨Z3735,(R (R Z7360 u28 28) u116 116),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3801,(R Z7593 u28 28),(R u1 Z10 1)⟩,⟨(R (R Z992 u18 18) u28 28),(R Z4916 u84 84),(R (R Z992 u18 18) u28 28),(R (R Z992 u18 18) u28 28)⟩,⟨Z1928,(R (R (R Z5531 u63 63) u93 93) u127 127),Z1928,Z1928⟩,⟨(R u62 Z2787 62),Z6500,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z268,(R Z4148 u84 84),(R (R Z7789 u104 104) u116 116),Z268⟩,⟨Z1197,(R (R (R Z5053 u63 63) u117 117) u127 127),Z1197,Z1197⟩,⟨Z2162,(R Z5668 u117 117),Z2162,Z2162⟩,⟨(R u121 Z2963 121),(R Z6759 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z462,Z4516,Z462,Z462⟩,⟨Z1461,(R Z5178 u84 84),Z1461,Z1461⟩,⟨Z2330,(R (R Z5787 u63 63) u127 127),Z2330,Z2330⟩,⟨Z3351,Z6897,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z719 7),(R Z4771 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1743,Z5301,Z1743,Z1743⟩,⟨(R u121 Z2548 121),Z6080,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3572,Z7141,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3835,(R (R Z7647 u28 28) u104 104),(R u65 Z33 65)⟩,⟨Z1078,(R Z4952 u93 93),Z1078,Z1078⟩,⟨(R Z1973 u104 104),(R (R Z5581 u93 93) u117 117),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2848,(R (R Z6552 u28 28) u104 104),Z2848,Z2848⟩⟩,⟨⟨(R u7 Z308 7),(R Z4239 u117 117),(R Z7851 u116 116),(R u7 Z308 7)⟩,⟨(R Z1230 u84 84),(R (R Z5098 u84 84) u117 117),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u107 (R u99 Z2220 99) 107),(R Z5703 u117 117),(R u107 (R u99 Z2220 99) 107),(R u107 (R u99 Z2220 99) 107)⟩,⟨(R Z3092 u64 64),(R Z6819 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R Z518 u43 43),Z4624,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R Z1578 u63 63),(R Z5218 u117 117),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u62 Z2365 62),(R (R Z5852 u63 63) u127 127),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3388,Z6960,Z3388,Z3388⟩⟩,⟨⟨(R u80 Z794 80),(R Z4827 u76 76),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1762,Z5431,Z1762,Z1762⟩,⟨Z2626,Z6184,Z2626,Z2626⟩,⟨Z3618,(R Z7249 u28 28),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3877,(R Z7700 u104 104),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u82 Z1109 82),(R Z4987 u117 117),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u71 Z2023 71),Z5605,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2888,Z6672,Z2888,Z2888⟩⟩,⟨⟨Z334,Z4348,Z334,Z334⟩,⟨Z1341,(R Z5124 u84 84),Z1341,Z1341⟩,⟨Z2255,Z5732,Z2255,Z2255⟩,⟨(R u62 Z3183 62),(R Z6844 u28 28),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨Z620,(R (R Z4707 u63 63) u127 127),Z620,Z620⟩,⟨(R u80 Z1638 80),(R Z5243 u117 117),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2405,(R (R Z5872 u63 63) u127 127),Z2405,Z2405⟩,⟨Z3441,(R (R Z6996 u28 28) u104 104),Z3441,Z3441⟩⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R (R (R Z4858 u63 63) u76 76) u127 127),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1832,Z5462,Z1832,Z1832⟩,⟨Z2672,Z6260,Z2672,Z2672⟩,⟨Z3691,Z7332,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R Z4052 u84 84),(R Z7740 u28 28),(R (R Z189 u67 67) u76 76)⟩,⟨(R u7 Z1149 7),Z5013,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R (R Z5649 u63 63) u117 117) u127 127),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u57 Z2939 57),Z6719,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4423,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1379,(R Z5146 u84 84),Z1379,Z1379⟩,⟨(R u107 Z2276 107),(R (R Z5751 u63 63) u127 127),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u126 Z3305 126),(R Z6874 u104 104),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z669,(R Z4740 u76 76),Z669,Z669⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5265,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R (R Z2478 u16 16) u64 64),Z6008,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3509,(R Z7051 u116 116),Z3509,Z3509⟩⟩,⟨⟨Z926,(R (R (R Z4897 u63 63) u76 76) u127 127),Z926,Z926⟩,⟨Z1879,(R (R Z5498 u63 63) u127 127),Z1879,Z1879⟩,⟨Z2729,(R Z6443 u116 116),Z2729,Z2729⟩,⟨Z3756,(R Z7375 u116 116),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3808,(R Z7603 u116 116),(R u1 Z16 1)⟩,⟨Z1023,Z4922,Z1023,Z1023⟩,⟨Z1946,(R Z5544 u93 93),Z1946,Z1946⟩,⟨(R u126 Z2809 126),Z6519,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z289,(R Z4172 u84 84),(R Z7808 u104 104),Z289⟩,⟨Z1205,(R Z5060 u84 84),Z1205,Z1205⟩,⟨Z2173,(R (R Z5686 u63 63) u127 127),Z2173,Z2173⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6769 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z473,(R Z4539 u117 117),Z473,Z473⟩,⟨Z1472,(R Z5184 u84 84),Z1472,Z1472⟩,⟨Z2344,(R (R Z5831 u63 63) u127 127),Z2344,Z2344⟩,⟨Z3357,Z6905,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z725 7),(R Z4777 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1750,(R (R Z5306 u63 63) u127 127),Z1750,Z1750⟩,⟨Z2572,Z6100,Z2572,Z2572⟩,⟨Z3591,Z7148,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3859,(R Z7665 u116 116),(R u1 Z37 1)⟩,⟨Z1086,Z4960,Z1086,Z1086⟩,⟨Z1977,Z5587,Z1977,Z1977⟩,⟨Z2857,(R Z6568 u28 28),Z2857,Z2857⟩⟩,⟨⟨(R u7 Z317 7),Z4248,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1234 u84 84),(R (R Z5107 u84 84) u93 93),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u107 Z2225 107),(R (R Z5707 u63 63) u127 127),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3116,(R Z6827 u116 116),Z3116,Z3116⟩⟩,⟨⟨Z548,(R (R Z4647 u63 63) u127 127),Z548,Z548⟩,⟨(R Z1600 u93 93),(R Z5222 u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u126 Z2380 126),(R Z5857 u117 117),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3415,Z6971,Z3415,Z3415⟩⟩,⟨⟨(R u80 Z804 80),(R Z4838 u76 76),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u99 Z1794 99),Z5444,(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨Z2652,Z6200,Z2652,Z2652⟩,⟨Z3633,Z7266,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3976 u76 76),Z7708,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u82 Z1121 82),Z4991,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2042,(R (R Z5616 u63 63) u127 127),Z2042,Z2042⟩,⟨(R Z2899 u64 64),(R (R Z6683 u104 104) u116 116),(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4367 u63 63) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1359,(R Z5128 u84 84),Z1359,Z1359⟩,⟨Z2259,(R (R Z5737 u63 63) u127 127),Z2259,Z2259⟩,⟨(R (R u62 Z3194 62) u64 64),Z6848,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨Z626,(R Z4716 u117 117),Z626,Z626⟩,⟨(R u80 Z1649 80),Z5247,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R (R Z2426 u43 43) u63 63),Z5930,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3447,Z7010,Z3447,Z3447⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4867 u63 63) u76 76) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1836,Z5468,Z1836,Z1836⟩,⟨Z2676,Z6280,Z2676,Z2676⟩,⟨Z3710,(R Z7338 u104 104),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4100,(R (R Z7746 u28 28) u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1165 71),Z5019,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5653,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u57 Z2945 57),Z6725,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4448,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1390,(R Z5151 u84 84),Z1390,Z1390⟩,⟨Z2285,(R (R Z5767 u63 63) u127 127),Z2285,Z2285⟩,⟨Z3318,(R Z6881 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R Z678 u16 16),(R Z4745 u76 76),(R Z678 u16 16),(R Z678 u16 16)⟩,⟨Z1712,Z5271,Z1712,Z1712⟩,⟨(R u80 Z2490 80),(R Z6024 u116 116),(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3517,Z7096,Z3517,Z3517⟩⟩,⟨⟨Z943,(R (R (R Z4902 u63 63) u76 76) u127 127),Z943,Z943⟩,⟨Z1894,(R (R Z5508 u63 63) u127 127),Z1894,Z1894⟩,⟨Z2738,(R Z6456 u28 28),Z2738,Z2738⟩,⟨Z3760,(R Z7568 u28 28),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3824,(R Z7623 u104 104),(R u65 Z21 65)⟩,⟨Z1047,Z4926,Z1047,Z1047⟩,⟨Z1956,(R (R Z5562 u93 93) u117 117),Z1956,Z1956⟩,⟨(R u126 Z2816 126),(R Z6528 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z294,(R (R (R Z4187 u63 63) u84 84) u127 127),(R Z7813 u116 116),Z294⟩,⟨Z1210,(R Z5071 u84 84),Z1210,Z1210⟩,⟨(R Z2183 u122 122),(R Z5694 u117 117),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u57 Z3033 57),(R Z6777 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u90 Z485 90),(R (R Z4552 u63 63) u127 127),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u62 Z1515 62),(R Z5190 u84 84),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2348,(R (R Z5837 u63 63) u127 127),Z2348,Z2348⟩,⟨Z3375,(R Z6915 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R (R Z4783 u63 63) u76 76) u127 127),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1754,(R (R Z5311 u63 63) u127 127),Z1754,Z1754⟩,⟨(R Z2585 u18 18),Z6124,(R Z2585 u18 18),(R Z2585 u18 18)⟩,⟨Z3609,(R Z7170 u116 116),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3863,(R Z7687 u116 116),(R u1 Z44 1)⟩,⟨(R Z1099 u18 18),(R Z4973 u93 93),(R Z1099 u18 18),(R Z1099 u18 18)⟩,⟨(R u7 Z1992 7),(R Z5594 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2874 u117 117),Z6592,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4313 u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5113 u84 84) u93 93),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u107 (R u99 Z2232 99) 107),(R Z5713 u117 117),(R u107 (R u99 Z2232 99) 107),(R u107 (R u99 Z2232 99) 107)⟩,⟨(R (R Z3121 u116 116) u122 122),Z6831,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),Z4676,(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R Z1604 u127 127),(R (R Z5231 u93 93) u117 117),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u126 Z2388 126),(R (R Z5862 u63 63) u127 127),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3424,Z6976,Z3424,Z3424⟩⟩,⟨⟨(R u80 Z808 80),(R Z4847 u76 76),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u107 (R u99 Z1802 99) 107),(R Z5450 u117 117),(R u107 (R u99 Z1802 99) 107),(R u107 (R u99 Z1802 99) 107)⟩,⟨(R u99 Z2658 99),Z6224,(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3663,(R Z7278 u104 104),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z158,(R Z4000 u76 76),(R Z7728 u116 116),Z158⟩,⟨(R u7 Z1135 7),Z5000,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2052,Z5633,Z2052,Z2052⟩,⟨Z2913,(R Z6696 u116 116),Z2913,Z2913⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4392 u93 93),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R Z1365 u28 28),(R Z5135 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2264 u43 43),Z5741,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨(R u126 Z3201 126),Z6857,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z649 u93 93),(R (R Z4725 u63 63) u127 127),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1659,Z5255,Z1659,Z1659⟩,⟨(R u107 Z2432 107),Z5964,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3454,Z7023,Z3454,Z3454⟩⟩,⟨⟨(R u90 (R u82 Z895 82) 90),(R Z4884 u76 76),(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨Z1844,Z5482,Z1844,Z1844⟩,⟨Z2680,Z6404,Z2680,Z2680⟩,⟨Z3725,(R Z7343 u28 28),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4119 u63 63) u127 127),(R (R (R Z7761 u28 28) u104 104) u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1172 71),(R Z5032 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2128 121),Z5658,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2955 121),Z6735,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4472,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u90 Z1424 90),(R Z5165 u84 84),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2299,Z5774,Z2299,Z2299⟩,⟨Z3323,Z6888,Z3323,Z3323⟩⟩,⟨⟨Z683,(R (R Z4751 u76 76) u84 84),Z683,Z683⟩,⟨Z1726,(R (R Z5276 u63 63) u127 127),Z1726,Z1726⟩,⟨Z2507,Z6032,Z2507,Z2507⟩,⟨Z3524,Z7107,Z3524,Z3524⟩⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R (R Z4907 u84 84) u93 93),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1899,(R (R Z5517 u93 93) u117 117),Z1899,Z1899⟩,⟨Z2745,(R Z6476 u104 104),Z2745,Z2745⟩,⟨Z3775,(R Z7578 u28 28),Z3775,Z3775⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3783,(R Z7589 u28 28),(R u1 Z6 1)⟩,⟨Z977,(R Z4913 u84 84),Z977,Z977⟩,⟨(R Z1923 u117 117),(R Z5522 u93 93),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u62 Z2781 62),(R Z6496 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z259,(R (R Z4136 u84 84) u93 93),(R (R Z7768 u28 28) u116 116),Z259⟩,⟨Z1187,(R (R Z5046 u63 63) u127 127),Z1187,Z1187⟩,⟨Z2157,Z5664,Z2157,Z2157⟩,⟨(R u121 Z2960 121),(R Z6746 u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z453,Z4504,Z453,Z453⟩,⟨Z1450,(R Z5175 u84 84),Z1450,Z1450⟩,⟨Z2313,(R (R Z5782 u63 63) u127 127),Z2313,Z2313⟩,⟨Z3337,Z6893,Z3337,Z3337⟩⟩,⟨⟨(R Z703 u94 94),(R (R (R Z4764 u76 76) u84 84) u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1739,(R (R Z5297 u63 63) u127 127),Z1739,Z1739⟩,⟨(R u121 Z2541 121),Z6060,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3546,(R Z7129 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3829,Z7634,(R u65 Z30 65)⟩,⟨(R (R Z1074 u93 93) u117 117),Z4934,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1969,(R (R Z5573 u93 93) u117 117),Z1969,Z1969⟩,⟨Z2828,(R Z6548 u28 28),Z2828,Z2828⟩⟩,⟨⟨(R u7 Z302 7),Z4216,(R Z7845 u104 104),(R u7 Z302 7)⟩,⟨Z1224,(R Z5094 u84 84),Z1224,Z1224⟩,⟨(R u107 Z2216 107),Z5699,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u121 Z3059 121),Z6814,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z514,Z4580,Z514,Z514⟩,⟨Z1556,Z5210,Z1556,Z1556⟩,⟨(R u62 Z2360 62),(R (R (R Z5849 u63 63) u117 117) u127 127),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3384,Z6926,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4819 u76 76) u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1759,(R (R Z5427 u93 93) u117 117),Z1759,Z1759⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z6152 u104 104),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3615,(R Z7225 u116 116),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3874,(R Z7693 u28 28),(R u65 Z66 65)⟩,⟨Z1105,Z4983,Z1105,Z1105⟩,⟨(R u71 Z2019 71),Z5602,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2882,Z6660,Z2882,Z2882⟩⟩,⟨⟨(R u71 Z331 71),Z4332,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R Z5120 u84 84),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2242,Z5726,Z2242,Z2242⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6840 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z606,(R (R Z4692 u63 63) u127 127),Z606,Z606⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5240,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨Z2396,(R (R Z5868 u63 63) u127 127),Z2396,Z2396⟩,⟨Z3433,(R Z6990 u116 116),Z3433,Z3433⟩⟩,⟨⟨(R u1 Z825 1),(R Z4854 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1829,Z5457,Z1829,Z1829⟩,⟨Z2669,Z6248,Z2669,Z2669⟩,⟨Z3677,(R Z7290 u116 116),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4036 u76 76) u117 117),(R (R Z7736 u28 28) u104 104),Z164⟩,⟨(R u7 Z1145 7),Z5006,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2083,(R (R Z5642 u63 63) u127 127),Z2083,Z2083⟩,⟨(R (R Z2929 u104 104) u116 116),Z6713,(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩⟩,⟨⟨Z387,(R Z4416 u93 93),Z387,Z387⟩,⟨Z1374,(R Z5141 u84 84),Z1374,Z1374⟩,⟨(R u107 Z2271 107),(R Z5748 u117 117),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u126 Z3302 126),Z6862,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z659,(R Z4734 u76 76),Z659,Z659⟩,⟨(R u65 Z1694 65),Z5262,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2465,(R Z5992 u28 28),Z2465,Z2465⟩,⟨Z3503,Z7041,Z3503,Z3503⟩⟩,⟨⟨(R u90 (R u82 Z910 82) 90),(R Z4891 u76 76),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨(R (R Z1870 u104 104) u116 116),Z5492,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z2685,(R Z6432 u104 104),Z2685,Z2685⟩,⟨Z3739,Z7364,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3803,(R Z7594 u28 28),(R u1 Z12 1)⟩,⟨(R (R Z994 u18 18) u28 28),(R Z4918 u84 84),(R (R Z994 u18 18) u28 28),(R (R Z994 u18 18) u28 28)⟩,⟨Z1931,(R Z5534 u93 93),Z1931,Z1931⟩,⟨(R u62 Z2789 62),Z6512,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z269,(R Z4152 u84 84),(R Z7792 u116 116),Z269⟩,⟨Z1199,(R (R Z5056 u63 63) u127 127),Z1199,Z1199⟩,⟨Z2163,Z5670,Z2163,Z2163⟩,⟨(R (R u121 Z2964 121) u122 122),Z6760,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R Z464 u26 26),Z4524,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1469,(R Z5180 u84 84),Z1469,Z1469⟩,⟨Z2332,(R (R Z5788 u63 63) u127 127),Z2332,Z2332⟩,⟨Z3352,Z6898,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z720 7),(R Z4772 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1744,(R (R Z5302 u63 63) u127 127),Z1744,Z1744⟩,⟨(R Z2556 u117 117),(R Z6084 u104 104),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3574,(R Z7143 u116 116),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3837,(R Z7648 u28 28),(R (R u65 Z34 65) u67 67)⟩,⟨Z1079,Z4954,Z1079,Z1079⟩,⟨(R Z1974 u104 104),(R (R (R (R Z5583 u63 63) u93 93) u117 117) u127 127),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R Z2849 u63 63),(R Z6556 u28 28),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4240 u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1231 u84 84),(R (R (R Z5101 u63 63) u84 84) u127 127),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u107 Z2221 107),(R (R (R Z5704 u63 63) u117 117) u127 127),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6820,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4636 u117 117),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1579 u63 63),Z5219,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u62 Z2367 62),Z5854,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3390,(R Z6961 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u80 Z798 80),(R Z4832 u76 76),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1763,Z5436,Z1763,Z1763⟩,⟨Z2631,Z6188,Z2631,Z2631⟩,⟨Z3619,(R (R Z7252 u28 28) u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3878,Z7701,(R u65 Z70 65)⟩,⟨Z1112,Z4988,Z1112,Z1112⟩,⟨Z2032,Z5606,Z2032,Z2032⟩,⟨Z2890,(R Z6676 u104 104),Z2890,Z2890⟩⟩,⟨⟨(R u7 Z335 7),(R Z4356 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1352,(R Z5125 u84 84),Z1352,Z1352⟩,⟨Z2256,Z5733,Z2256,Z2256⟩,⟨(R u62 Z3191 62),(R Z6845 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z621,(R (R Z4708 u63 63) u127 127),Z621,Z621⟩,⟨Z1639,Z5244,Z1639,Z1639⟩,⟨(R (R Z2422 u43 43) u63 63),Z5886,(R (R Z2422 u43 43) u63 63),(R (R Z2422 u43 43) u63 63)⟩,⟨Z3443,(R Z6997 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u82 (R u65 Z845 65) 82),(R Z4862 u76 76),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1833,(R (R Z5463 u63 63) u127 127),Z1833,Z1833⟩,⟨Z2673,Z6264,Z2673,Z2673⟩,⟨Z3696,(R Z7333 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z4064,(R Z7742 u28 28),(R (R Z190 u67 67) u84 84)⟩,⟨(R u71 Z1158 71),Z5014,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2115 121),Z5650,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2940 57),Z6720,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4424,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1384,(R (R (R Z5147 u63 63) u84 84) u127 127),Z1384,Z1384⟩,⟨Z2279,(R (R Z5752 u63 63) u127 127),Z2279,Z2279⟩,⟨(R u126 Z3306 126),(R Z6875 u104 104),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z670,(R Z4741 u76 76),Z670,Z670⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5266,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R (R Z2480 u16 16) u64 64),(R Z6012 u104 104),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3510,Z7056,Z3510,Z3510⟩⟩,⟨⟨Z938,(R (R Z4898 u76 76) u117 117),Z938,Z938⟩,⟨Z1885,(R (R Z5502 u63 63) u127 127),Z1885,Z1885⟩,⟨Z2731,(R Z6444 u116 116),Z2731,Z2731⟩,⟨Z3757,Z7384,Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3820,(R Z7607 u104 104),(R u1 Z17 1)⟩,⟨Z1032,(R Z4923 u93 93),Z1032,Z1032⟩,⟨Z1948,(R (R Z5547 u93 93) u117 117),Z1948,Z1948⟩,⟨(R u126 Z2812 126),Z6520,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z291,(R (R Z4176 u84 84) u117 117),(R Z7809 u104 104),Z291⟩,⟨Z1206,(R Z5061 u84 84),Z1206,Z1206⟩,⟨Z2175,Z5691,Z2175,Z2175⟩,⟨Z3018,Z6771,Z3018,Z3018⟩⟩,⟨⟨(R u90 Z476 90),(R Z4540 u117 117),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u62 Z1504 62),(R Z5185 u84 84),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2345,(R Z5832 u117 117),Z2345,Z2345⟩,⟨Z3359,Z6909,Z3359,Z3359⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z4778 u76 76),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1751,(R Z5307 u117 117),Z1751,Z1751⟩,⟨Z2581,Z6104,Z2581,Z2581⟩,⟨Z3594,(R Z7158 u104 104),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3860,(R Z7676 u116 116),(R u1 Z39 1)⟩,⟨Z1090,(R (R Z4965 u63 63) u127 127),Z1090,Z1090⟩,⟨(R u7 Z1981 7),Z5588,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2858,Z6580,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4249 u63 63) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1235,(R (R Z5109 u84 84) u93 93),Z1235,Z1235⟩,⟨(R u107 (R u99 Z2226 99) 107),Z5710,(R u107 (R u99 Z2226 99) 107),(R u107 (R u99 Z2226 99) 107)⟩,⟨(R (R Z3118 u116 116) u122 122),Z6828,(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨Z550,(R (R Z4648 u63 63) u127 127),Z550,Z550⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5227 u93 93),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u126 Z2382 126),(R (R (R Z5859 u63 63) u117 117) u127 127),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3417,(R Z6972 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R Z4842 u76 76),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨(R u107 (R u99 Z1796 99) 107),Z5446,(R u107 (R u99 Z1796 99) 107),(R u107 (R u99 Z1796 99) 107)⟩,⟨(R u99 Z2655 99),Z6212,(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3641,(R Z7267 u104 104),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3979 u76 76) u84 84),(R Z7710 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1126 u94 94),Z4992,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2044,Z5625,Z2044,Z2044⟩,⟨(R Z2900 u64 64),(R (R Z6684 u104 104) u116 116),(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4368 u63 63) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1360,(R Z5131 u84 84),Z1360,Z1360⟩,⟨Z2260,Z5738,Z2260,Z2260⟩,⟨(R u126 Z3195 126),(R Z6851 u104 104),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z632,(R (R (R Z4719 u63 63) u117 117) u127 127),Z632,Z632⟩,⟨(R u80 Z1651 80),Z5248,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R (R Z2427 u43 43) u63 63),Z5942,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3449,(R Z7011 u104 104),Z3449,Z3449⟩⟩,⟨⟨(R u65 Z853 65),(R Z4876 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1837,Z5470,Z1837,Z1837⟩,⟨Z2677,Z6284,Z2677,Z2677⟩,⟨Z3712,Z7339,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4108 u117 117),(R (R Z7754 u28 28) u104 104),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1167 71),(R (R Z5020 u63 63) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5655,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u57 Z2947 57),(R Z6726 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4467 u63 63) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1391,(R Z5154 u84 84),Z1391,Z1391⟩,⟨(R Z2294 u76 76),Z5768,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3319,(R Z6883 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u80 Z679 80),(R Z4748 u76 76),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1713,(R Z5273 u117 117),Z1713,Z1713⟩,⟨(R u80 Z2493 80),Z6028,(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3519,(R Z7097 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z958,(R (R (R Z4903 u63 63) u76 76) u127 127),Z958,Z958⟩,⟨Z1895,(R Z5509 u93 93),Z1895,Z1895⟩,⟨Z2740,Z6460,Z2740,Z2740⟩,⟨Z3761,Z7569,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3825,(R (R Z7625 u104 104) u116 116),(R u65 Z22 65)⟩,⟨Z1049,Z4929,Z1049,Z1049⟩,⟨Z1957,(R Z5563 u93 93),Z1957,Z1957⟩,⟨(R u126 Z2818 126),Z6529,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z295,(R (R (R Z4188 u63 63) u84 84) u127 127),(R Z7815 u116 116),Z295⟩,⟨Z1212,(R (R (R Z5072 u63 63) u84 84) u127 127),Z1212,Z1212⟩,⟨(R Z2185 u122 122),Z5695,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u121 Z3046 121),(R Z6808 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u90 Z486 90),Z4560,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u62 Z1516 62),(R (R (R Z5191 u63 63) u84 84) u127 127),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u62 Z2351 62),(R (R Z5842 u63 63) u127 127),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3376,Z6920,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z742 71),(R Z4802 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1755,(R (R Z5312 u63 63) u127 127),Z1755,Z1755⟩,⟨(R Z2586 u18 18),Z6128,(R Z2586 u18 18),(R Z2586 u18 18)⟩,⟨Z3610,Z7176,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3864,(R Z7688 u28 28),(R u65 Z62 65)⟩,⟨Z1100,(R (R Z4975 u93 93) u117 117),Z1100,Z1100⟩,⟨(R u7 Z1993 7),Z5595,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z6596 u116 116),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4316 u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R (R (R Z5114 u63 63) u84 84) u93 93) u127 127),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u107 (R u99 Z2233 99) 107),Z5714,(R u107 (R u99 Z2233 99) 107),(R u107 (R u99 Z2233 99) 107)⟩,⟨(R (R Z3123 u116 116) u122 122),(R Z6834 u104 104),(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R Z4680 u117 117),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5232 u93 93),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u126 Z2390 126),(R Z5863 u117 117),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3425,Z6978,Z3425,Z3425⟩⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R (R (R Z4848 u63 63) u76 76) u127 127),(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨(R u107 (R u99 Z1805 99) 107),Z5451,(R u107 (R u99 Z1805 99) 107),(R u107 (R u99 Z1805 99) 107)⟩,⟨(R u99 Z2659 99),(R Z6228 u116 116),(R u99 Z2659 99),(R u99 Z2659 99)⟩,⟨Z3670,(R Z7281 u116 116),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z159,(R Z4008 u76 76),Z7729,Z159⟩,⟨(R u7 Z1137 7),(R (R Z5001 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2053,Z5635,Z2053,Z2053⟩,⟨(R (R Z2925 u104 104) u116 116),Z6700,(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4400 u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1369,(R Z5136 u84 84),Z1369,Z1369⟩,⟨(R Z2267 u43 43),(R (R Z5742 u63 63) u127 127),(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨(R u126 Z3202 126),(R Z6858 u104 104),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z4727 u63 63) u127 127),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u1 Z1666 1),(R (R Z5257 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u107 Z2438 107),Z5968,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3456,Z7026,Z3456,Z3456⟩⟩,⟨⟨(R u82 Z897 82),(R Z4886 u76 76),(R u82 Z897 82),(R u82 Z897 82)⟩,⟨(R u99 Z1846 99),(R (R Z5487 u63 63) u127 127),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨Z2681,Z6408,Z2681,Z2681⟩,⟨Z3729,(R Z7356 u28 28),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4120 u63 63) u127 127),(R (R Z7762 u28 28) u104 104),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1174 71),(R (R Z5035 u63 63) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2136,(R Z5659 u117 117),Z2136,Z2136⟩,⟨(R u121 Z2956 121),Z6737,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4475,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1427,(R (R Z5168 u84 84) u117 117),Z1427,Z1427⟩,⟨Z2304,(R Z5775 u117 117),Z2304,Z2304⟩,⟨Z3326,Z6889,Z3326,Z3326⟩⟩,⟨⟨Z687,(R (R (R Z4754 u76 76) u84 84) u93 93),Z687,Z687⟩,⟨Z1729,(R (R Z5291 u63 63) u127 127),Z1729,Z1729⟩,⟨(R u57 Z2509 57),Z6036,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3528,(R Z7108 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z4908 u84 84),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1902,(R Z5518 u93 93),Z1902,Z1902⟩,⟨Z2772,Z6480,Z2772,Z2772⟩,⟨Z3776,Z7579,Z3776,Z3776⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3784,(R Z7591 u28 28),(R u1 Z7 1)⟩,⟨Z980,(R Z4914 u84 84),Z980,Z980⟩,⟨Z1924,(R Z5524 u93 93),Z1924,Z1924⟩,⟨(R u62 Z2783 62),Z6497,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z262,(R Z4140 u84 84),(R Z7771 u104 104),Z262⟩,⟨Z1193,Z5049,Z1193,Z1193⟩,⟨Z2159,Z5665,Z2159,Z2159⟩,⟨(R u121 Z2961 121),Z6753,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z455,Z4508,Z455,Z455⟩,⟨Z1455,(R Z5176 u84 84),Z1455,Z1455⟩,⟨Z2319,(R Z5783 u117 117),Z2319,Z2319⟩,⟨Z3339,Z6895,Z3339,Z3339⟩⟩,⟨⟨Z705,(R (R Z4765 u76 76) u84 84),Z705,Z705⟩,⟨Z1740,(R Z5299 u117 117),Z1740,Z1740⟩,⟨(R u121 Z2542 121),(R Z6064 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3547,(R (R Z7132 u28 28) u104 104),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3830,(R Z7641 u116 116),(R u65 Z31 65)⟩,⟨(R (R Z1075 u93 93) u117 117),Z4935,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R Z1971 u104 104),(R (R (R Z5576 u63 63) u93 93) u127 127),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2837,(R (R Z6549 u28 28) u104 104),Z2837,Z2837⟩⟩,⟨⟨(R u7 Z304 7),Z4223,(R (R Z7846 u104 104) u116 116),(R u7 Z304 7)⟩,⟨Z1228,(R Z5095 u84 84),Z1228,Z1228⟩,⟨(R u107 (R u99 Z2217 99) 107),Z5700,(R u107 (R u99 Z2217 99) 107),(R u107 (R u99 Z2217 99) 107)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6816 u116 116),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z4587 u63 63) u127 127),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1574,Z5211,Z1574,Z1574⟩,⟨(R u62 Z2362 62),Z5850,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3385,Z6928,Z3385,Z3385⟩⟩,⟨⟨(R u80 Z787 80),(R (R (R Z4822 u76 76) u93 93) u117 117),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1760,(R Z5429 u93 93),Z1760,Z1760⟩,⟨Z2613,Z6168,Z2613,Z2613⟩,⟨Z3616,Z7232,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3875,(R (R Z7695 u28 28) u116 116),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1106,Z4984,Z1106,Z1106⟩,⟨(R u99 (R u71 Z2021 71) 99),Z5603,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨Z2884,Z6664,Z2884,Z2884⟩⟩,⟨⟨(R u71 Z332 71),Z4340,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u90 (R u82 Z1328 82) 90),(R Z5121 u84 84),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2253,(R Z5728 u117 117),Z2253,Z2253⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6842 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z609,(R Z4696 u117 117),Z609,Z609⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5241,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨Z2401,(R (R (R Z5870 u63 63) u117 117) u127 127),Z2401,Z2401⟩,⟨Z3437,(R Z6993 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u1 Z827 1),(R Z4856 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1830,Z5458,Z1830,Z1830⟩,⟨Z2670,Z6252,Z2670,Z2670⟩,⟨Z3689,Z7320,Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z166,(R Z4040 u76 76),(R Z7737 u28 28),Z166⟩,⟨(R u7 Z1146 7),(R Z5008 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2089 57),(R Z5643 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z2930 u104 104) u116 116),Z6715,(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4419 u63 63) u93 93) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1375,(R Z5142 u84 84),Z1375,Z1375⟩,⟨(R u107 Z2273 107),(R (R (R Z5749 u63 63) u117 117) u127 127),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u126 Z3303 126),(R Z6869 u104 104),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z660,(R Z4736 u76 76),Z660,Z660⟩,⟨(R u65 Z1695 65),Z5263,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2475 u64 64),Z5996,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3505,(R Z7043 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R (R u82 Z913 82) u84 84),(R (R (R Z4893 u63 63) u76 76) u127 127),(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨Z1871,(R (R Z5493 u63 63) u127 127),Z1871,Z1871⟩,⟨Z2686,Z6436,Z2686,Z2686⟩,⟨Z3750,Z7371,Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3805,(R (R Z7595 u28 28) u116 116),(R u1 Z13 1)⟩,⟨(R Z995 u28 28),(R Z4919 u84 84),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨Z1937,(R Z5537 u93 93),Z1937,Z1937⟩,⟨(R u62 Z2790 62),(R Z6516 u104 104),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z270,(R Z4160 u84 84),(R Z7803 u104 104),Z270⟩,⟨Z1200,(R Z5058 u84 84),Z1200,Z1200⟩,⟨Z2164,(R (R Z5671 u63 63) u127 127),Z2164,Z2164⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6762 u116 116),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z466 u26 26),Z4528,(R Z466 u26 26),(R Z466 u26 26)⟩,⟨Z1470,(R Z5181 u84 84),Z1470,Z1470⟩,⟨Z2336,(R (R Z5822 u63 63) u127 127),Z2336,Z2336⟩,⟨Z3353,(R Z6899 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z722 7),(R Z4773 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1746,(R Z5303 u117 117),Z1746,Z1746⟩,⟨Z2560,Z6092,Z2560,Z2560⟩,⟨Z3579,Z7146,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z35,Z3854,(R (R Z7650 u28 28) u116 116),Z35⟩,⟨Z1080,Z4955,Z1080,Z1080⟩,⟨Z1975,(R (R (R Z5585 u63 63) u93 93) u127 127),Z1975,Z1975⟩,⟨(R Z2850 u63 63),(R Z6560 u28 28),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u7 Z315 7),Z4243,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1232,(R (R Z5102 u84 84) u93 93),Z1232,Z1232⟩,⟨(R u107 (R u99 Z2223 99) 107),Z5705,(R u107 (R u99 Z2223 99) 107),(R u107 (R u99 Z2223 99) 107)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6821,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u107 Z535 107),Z4644,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1584,Z5220,Z1584,Z1584⟩,⟨(R u62 Z2368 62),Z5855,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3412,Z6965,Z3412,Z3412⟩⟩,⟨⟨(R u80 Z799 80),(R Z4835 u76 76),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1764,(R (R Z5442 u63 63) u127 127),Z1764,Z1764⟩,⟨Z2635,Z6192,Z2635,Z2635⟩,⟨Z3620,(R Z7253 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3879,(R Z7703 u116 116),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u82 Z1114 82),Z4989,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z2038,(R (R Z5607 u63 63) u127 127),Z2038,Z2038⟩,⟨Z2891,(R Z6680 u104 104),Z2891,Z2891⟩⟩,⟨⟨(R u7 Z337 7),Z4359,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1353,(R (R (R Z5126 u63 63) u84 84) u127 127),Z1353,Z1353⟩,⟨Z2257,(R Z5734 u117 117),Z2257,Z2257⟩,⟨(R u62 Z3192 62),(R (R Z6846 u28 28) u116 116),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z623,(R Z4711 u117 117),Z623,Z623⟩,⟨(R u80 Z1640 80),Z5245,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R Z2423 u43 43),Z5890,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3445,(R (R Z6999 u28 28) u116 116),Z3445,Z3445⟩⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R Z4863 u76 76),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1834,Z5466,Z1834,Z1834⟩,⟨Z2674,Z6272,Z2674,Z2674⟩,⟨Z3707,Z7334,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z4080,(R (R Z7743 u28 28) u104 104),(R (R Z193 u76 76) u84 84)⟩,⟨(R u71 Z1161 71),(R Z5017 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2117 121),(R (R Z5651 u63 63) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2942 57),(R Z6721 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4432,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1386,(R Z5149 u84 84),Z1386,Z1386⟩,⟨Z2280,Z5761,Z2280,Z2280⟩,⟨(R Z3315 u127 127),(R (R Z6876 u104 104) u116 116),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R Z675 u16 16),(R Z4743 u76 76),(R Z675 u16 16),(R Z675 u16 16)⟩,⟨(R u65 Z1703 65),(R (R Z5267 u63 63) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u80 Z2484 80),Z6016,(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3512,Z7062,Z3512,Z3512⟩⟩,⟨⟨Z940,(R (R Z4899 u76 76) u117 117),Z940,Z940⟩,⟨Z1888,(R (R (R Z5505 u63 63) u117 117) u127 127),Z1888,Z1888⟩,⟨Z2732,Z6448,Z2732,Z2732⟩,⟨Z3758,(R (R Z7390 u104 104) u116 116),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3822,Z7608,(R u1 Z18 1)⟩,⟨Z1044,Z4924,Z1044,Z1044⟩,⟨Z1949,(R Z5548 u93 93),Z1949,Z1949⟩,⟨(R u126 Z2813 126),Z6524,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z292,(R Z4180 u84 84),(R (R Z7810 u104 104) u116 116),Z292⟩,⟨Z1207,(R Z5063 u84 84),Z1207,Z1207⟩,⟨Z2177,(R (R Z5692 u63 63) u127 127),Z2177,Z2177⟩,⟨(R u57 Z3020 57),Z6773,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u90 Z483 90),Z4548,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u62 Z1509 62),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2346,(R (R (R Z5834 u63 63) u117 117) u127 127),Z2346,Z2346⟩,⟨Z3372,Z6911,Z3372,Z3372⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z4781 u76 76),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1752,(R (R (R Z5309 u63 63) u117 117) u127 127),Z1752,Z1752⟩,⟨(R Z2582 u18 18),Z6108,(R Z2582 u18 18),(R Z2582 u18 18)⟩,⟨Z3595,(R (R Z7165 u104 104) u116 116),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3861,(R (R Z7680 u104 104) u116 116),(R u1 Z40 1)⟩,⟨(R Z1097 u18 18),(R Z4966 u93 93),(R Z1097 u18 18),(R Z1097 u18 18)⟩,⟨(R u7 Z1986 7),Z5591,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z6584 u104 104),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4251 u63 63) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1248 57),(R (R Z5110 u84 84) u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 Z2228 107),Z5711,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z6829 u28 28),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨Z555,(R Z4660 u117 117),Z555,Z555⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5229 u93 93),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u126 Z2384 126),Z5860,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3420,Z6973,Z3420,Z3420⟩⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R (R Z4845 u76 76) u117 117),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨(R u99 Z1797 99),Z5447,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R u99 Z2656 99),(R Z6216 u104 104),(R u99 Z2656 99),(R u99 Z2656 99)⟩,⟨Z3658,Z7268,Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z141,(R Z3984 u76 76),(R Z7723 u104 104),Z141⟩,⟨Z1129,Z4994,Z1129,Z1129⟩,⟨Z2047,(R (R Z5631 u63 63) u127 127),Z2047,Z2047⟩,⟨(R Z2904 u64 64),(R Z6688 u104 104),(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4372 u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1363 u28 28),(R Z5132 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2261,(R Z5739 u117 117),Z2261,Z2261⟩,⟨(R u126 Z3197 126),Z6852,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z646 u93 93),(R (R (R Z4720 u63 63) u117 117) u127 127),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u80 Z1652 80),Z5252,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u107 Z2428 107),Z5956,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3451,(R Z7014 u116 116),Z3451,Z3451⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4882 u63 63) u76 76) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1838,Z5471,Z1838,Z1838⟩,⟨Z2678,(R Z6288 u116 116),Z2678,Z2678⟩,⟨Z3713,Z7340,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4112,(R (R Z7757 u28 28) u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1169 71),Z5029,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5656,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u57 Z2948 57),Z6727,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4468 u63 63) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1393,(R Z5155 u84 84),Z1393,Z1393⟩,⟨Z2295,Z5769,Z2295,Z2295⟩,⟨Z3320,Z6884,Z3320,Z3320⟩⟩,⟨⟨(R u80 Z680 80),(R Z4749 u76 76),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1723,Z5274,Z1723,Z1723⟩,⟨(R u80 Z2499 80),Z6029,(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3521,Z7103,Z3521,Z3521⟩⟩,⟨⟨Z961,(R Z4904 u84 84),Z961,Z961⟩,⟨Z1897,(R Z5515 u93 93),Z1897,Z1897⟩,⟨Z2743,Z6464,Z2743,Z2743⟩,⟨Z3762,Z7572,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3826,(R Z7628 u116 116),(R u65 Z23 65)⟩,⟨(R Z1070 u93 93),Z4930,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1959,(R (R (R Z5565 u63 63) u93 93) u127 127),Z1959,Z1959⟩,⟨(R Z2821 u117 117),Z6532,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨Z296,(R Z4200 u93 93),(R (R Z7835 u104 104) u116 116),Z296⟩,⟨Z1217,(R (R Z5088 u84 84) u93 93),Z1217,Z1217⟩,⟨(R Z2186 u122 122),Z5696,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6809,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R Z488 u76 76),Z4564,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u62 Z1520 62),(R (R (R Z5192 u63 63) u84 84) u127 127),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u62 Z2354 62),Z5845,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3378,Z6921,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z745 71),(R Z4807 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1756,(R Z5418 u93 93),Z1756,Z1756⟩,⟨(R u82 Z2593 82),(R Z6132 u28 28),(R u82 Z2593 82),(R u82 Z2593 82)⟩,⟨Z3611,(R Z7178 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3866,(R Z7689 u28 28),(R u65 Z63 65)⟩,⟨(R Z1101 u18 18),(R Z4977 u93 93),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨(R u7 Z1997 7),Z5596,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2876 u127 127),Z6600,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z325 71),Z4319,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1276 121),(R Z5116 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2234 107),Z5715,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3124,Z6835,Z3124,Z3124⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),Z4684,(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1606,(R Z5233 u93 93),Z1606,Z1606⟩,⟨(R u126 Z2391 126),(R (R (R Z5865 u63 63) u117 117) u127 127),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3427,(R Z6980 u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u80 (R Z810 u76 76) 80),(R Z4851 u76 76),(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨(R u107 (R u99 Z1808 99) 107),(R (R Z5453 u63 63) u127 127),(R u107 (R u99 Z1808 99) 107),(R u107 (R u99 Z1808 99) 107)⟩,⟨(R Z2661 u116 116),Z6232,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3672,(R Z7283 u104 104),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z161,(R Z4012 u76 76),(R Z7730 u116 116),Z161⟩,⟨(R u7 Z1139 7),Z5002,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2054,(R (R Z5637 u63 63) u127 127),Z2054,Z2054⟩,⟨(R Z2926 u116 116),(R Z6704 u116 116),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R Z4408 u93 93) u117 117),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1370,(R (R (R Z5137 u63 63) u84 84) u127 127),Z1370,Z1370⟩,⟨Z2268,(R Z5743 u117 117),Z2268,Z2268⟩,⟨(R u126 Z3207 126),Z6859,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4728 u63 63) u127 127),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u1 Z1669 1),Z5258,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R Z2451 u127 127),Z5980,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3458,(R (R Z7029 u104 104) u116 116),Z3458,Z3458⟩⟩,⟨⟨(R u90 (R u82 Z899 82) 90),(R (R (R Z4888 u63 63) u76 76) u127 127),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨(R u99 Z1848 99),Z5488,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2682,(R Z6412 u28 28),Z2682,Z2682⟩,⟨Z3732,(R (R Z7357 u28 28) u104 104),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4124 u84 84),(R (R Z7764 u28 28) u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1175 71),Z5036,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2141,Z5660,Z2141,Z2141⟩,⟨(R u121 Z2957 121),(R Z6738 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z436,Z4476,Z436,Z436⟩,⟨(R u90 Z1433 90),(R Z5169 u84 84),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2306,Z5777,Z2306,Z2306⟩,⟨Z3328,Z6890,Z3328,Z3328⟩⟩,⟨⟨(R u80 Z689 80),(R (R Z4756 u76 76) u84 84),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1734,(R Z5294 u117 117),Z1734,Z1734⟩,⟨(R u57 Z2512 57),Z6040,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3531,Z7109,Z3531,Z3531⟩⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R Z4909 u84 84),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1919,(R Z5519 u93 93),Z1919,Z1919⟩,⟨(R u62 Z2774 62),Z6484,(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z3778,Z7584,Z3778,Z3778⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35426 ok35426)
