import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s40512 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244331) (lf 8191210137324945391642) (lf 90117)) (node (lf 35736342732817) (lf 112157702848523) (lf 35736342732817) (lf 35736342732817)) (node (lf 125907840311491) (lf 1035922479140831276) (lf 125907840311491) (lf 125907840311491)) (node (lf 1859779) (lf 936853181466918920) (lf 1859779) (lf 1859779))) (node (node (lf 1269899) (lf 3391835) (lf 891813892429758502) (lf 1269899)) (node (lf 10994520702000933650442) (lf 126450682888216) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 114912724082885) (lf 1116994970222854202) (lf 114912724082885) (lf 114912724082885)) (node (lf 108807751488355205487820872) (lf 7231844329804901122060) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 1204243) (lf 9060401163) (lf 1044949475108126800) (lf 1204243)) (node (lf 11879694508) (lf 85767678853148) (lf 11879694508) (lf 11879694508)) (node (lf 6107603027) (lf 8265123241897275113548) (lf 6107603027) (lf 6107603027)) (node (lf 974899) (lf 7231799298206673846292) (lf 974899) (lf 974899))) (node (node (lf 120409073885339) (lf 15033171979) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015911276699) (lf 136351925076026) (lf 105015911276699) (lf 105015911276699)) (node (lf 6241820749) (lf 1044912086343319560) (lf 6241820749) (lf 6241820749)) (node (lf 3326211) (lf 8191075027137100775446) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1597573) (lf 3440955) (lf 7674638256163890004000) (lf 1597573)) (node (lf 123156108116112) (lf 1008926172627337306) (lf 123156108116112) (lf 123156108116112)) (node (lf 98530627489893313900199942) (lf 981879284283686956) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1062977070778040516) (lf 1044949469739221000) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 7527046280383705464964) (lf 3424613) (lf 8781587019075087368230) (lf 7527046280383705464964)) (node (lf 90673421238059478307651620) (lf 1117018059967332376) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8117504253868195217548) (lf 5771952192) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040878251) (lf 8781397853597086302220) (lf 16040878251) (lf 16040878251))) (node (node (lf 14161240211) (lf 112155286503435) (lf 8560226106682844512324) (lf 14161240211)) (node (lf 12416606373) (lf 8265060165114212745244) (lf 12416606373) (lf 12416606373)) (node (lf 14832804051) (lf 1026937270790029396) (lf 14832804051) (lf 14832804051)) (node (lf 991351) (lf 7010483405318030360596) (lf 991351) (lf 991351))) (node (node (lf 51129505521685) (lf 918828887084204043) (lf 51129505521685) (lf 51129505521685)) (node (lf 35738356244527) (lf 15435874376) (lf 35738356244527) (lf 35738356244527)) (node (lf 53332690001999) (lf 101165136265224) (lf 53332690001999) (lf 53332690001999)) (node (lf 3260685) (lf 882806692101259286) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1409392645) (lf 3342661) (lf 8191237162221244547104) (lf 1409392645)) (node (lf 15235113123) (lf 11543085080) (lf 15235113123) (lf 15235113123)) (node (lf 57729796874309) (lf 918834384642506806) (lf 57729796874309) (lf 57729796874309)) (node (lf 131407277777123) (lf 7674512144379207122956) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1187975) (lf 3482023) (lf 891813893100847152) (lf 1187975)) (node (lf 1062944631225090188) (lf 6715389547731715719196) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14027448523) (lf 1026940568519524416) (lf 14027448523) (lf 14027448523)) (node (lf 1941709) (lf 8560081960708442816524) (lf 1941709) (lf 1941709))) (node (node (lf 1237015) (lf 837755296490422283) (lf 1237015) (lf 1237015)) (node (lf 11437512784544503480342) (lf 1026906484464451612) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 12618104419007622332438) (lf 127551201411080) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1693419988264583272) (lf 8560081965106489327636) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 990879889489084564) (lf 100063074762763) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 35738356260913) (lf 136353669906516) (lf 35738356260913) (lf 35738356260913)) (node (lf 1843297) (lf 909815090625380360) (lf 1843297) (lf 1843297)) (node (lf 3277079) (lf 8191246163922941165590) (lf 3277079) (lf 3277079)))) (node (node (node (lf 581639) (lf 3457357) (lf 7231916400593078714404) (lf 581639)) (node (lf 56628540203047) (lf 100059853537304) (lf 56628540203047) (lf 56628540203047)) (node (lf 13758980291) (lf 7822338321638029361206) (lf 13758980291) (lf 13758980291)) (node (lf 9076870068535266394278) (lf 6125012663782550487052) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 2214731789) (lf 3375485) (lf 891817192172601406) (lf 2214731789)) (node (lf 16040468655) (lf 8043600157037493141532) (lf 16040468655) (lf 16040468655)) (node (lf 62128917192777) (lf 126450683002952) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856946225) (lf 7453367388276404027404) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 13745439023113) (lf 12482723851) (lf 13745439023113) (lf 13745439023113)) (node (lf 135801968320663) (lf 112162400469046) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610245066907) (lf 104465953628222) (lf 122610245066907) (lf 122610245066907)) (node (lf 2105565) (lf 8560181044298291658772) (lf 2105565) (lf 2105565))) (node (node (lf 10805829783) (lf 119852807749643) (lf 10805829783) (lf 10805829783)) (node (lf 15235326147) (lf 16643981424) (lf 15235326147) (lf 15235326147)) (node (lf 123709890896033) (lf 891806189405683720) (lf 123709890896033) (lf 123709890896033)) (node (lf 3178785) (lf 6494019610548032061466) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 548871) (lf 3506477) (lf 7674755346455666966554) (lf 548871)) (node (lf 87045020344130017658339344) (lf 1026937269984591883) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 125907840311429) (lf 94563771940908) (lf 125907840311429) (lf 125907840311429)) (node (lf 107598678076773038304280644) (lf 909834881834975240) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 42334217805837) (lf 3539291) (lf 1044936279760633894) (lf 42334217805837)) (node (lf 12550774955) (lf 1008918473160097816) (lf 12550774955) (lf 12550774955)) (node (lf 130305886871749) (lf 8043699252721969889338) (lf 130305886871749) (lf 130305886871749)) (node (lf 136904835916005) (lf 8560009903114404757516) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 5570207763) (lf 1105944) (lf 7674728344649111994430) (lf 5570207763)) (node (lf 11879678096) (lf 1035913683047809052) (lf 11879678096) (lf 11879678096)) (node (lf 5839151123) (lf 8412724216084984234060) (lf 5839151123) (lf 5839151123)) (node (lf 13651122103079349665842) (lf 8559964871516177481748) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 8043492070650799079562) (lf 15436177510) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 104466155454618) (lf 14630469696) (lf 104466155454618) (lf 104466155454618)) (node (lf 14832853205) (lf 738671705165299720) (lf 14832853205) (lf 14832853205)) (node (lf 3514795) (lf 7305649325995941199894) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1204363) (lf 3244351) (lf 882806692772347936) (lf 1204363)) (node (lf 2886000675) (lf 123154362925152) (lf 2886000675) (lf 2886000675)) (node (lf 127007486173379) (lf 1026915280557473836) (lf 127007486173379) (lf 127007486173379)) (node (lf 1062977070777794724) (lf 5534689831825006821388) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 253969) (lf 3178857) (lf 7305703380186586021930) (lf 253969)) (node (lf 97318390292645) (lf 100066027552796) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854109071898083468) (lf 126450682888256) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 130857723248810) (lf 7453250294686092181516) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 10182728842672787832836) (lf 119855827861528) (lf 8191291226307494019142) (lf 10182728842672787832836)) (node (lf 12349489316) (lf 8043735265026314502172) (lf 12349489316) (lf 12349489316)) (node (lf 14832804037) (lf 1026943867054456918) (lf 14832804037) (lf 14832804037)) (node (lf 974951) (lf 8191075026037589147668) (lf 974951) (lf 974951))) (node (node (lf 85837127663781805736280076) (lf 981879282806915083) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4362592287) (lf 13690912844) (lf 4362592287) (lf 4362592287)) (node (lf 52232909938767) (lf 1044917583901540360) (lf 52232909938767) (lf 52232909938767)) (node (lf 3211535) (lf 1044936278686892054) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4630683653) (lf 3260743) (lf 8560181050895361425440) (lf 4630683653)) (node (lf 10773348923200854310916) (lf 589848) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12101532530700077023300) (lf 1026920777310011446) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 131407277777095) (lf 5682272791614206427148) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1302667) (lf 3424627) (lf 7453340386469849055280) (lf 1302667)) (node (lf 3288719399) (lf 7527046286976412385308) (lf 3288719399) (lf 3288719399)) (node (lf 13893198023) (lf 1026943867054456896) (lf 13893198023) (lf 13893198023)) (node (lf 15906480301) (lf 909828289194442764) (lf 15906480301) (lf 15906480301))) (node (node (lf 47830836387863) (lf 85770967367708) (lf 47830836387863) (lf 47830836387863)) (node (lf 105015777091751) (lf 11543314476) (lf 105015777091751) (lf 105015777091751)) (node (lf 2031828) (lf 1071933684980760588) (lf 2031828) (lf 2031828)) (node (lf 16712130793) (lf 7231979442191768993812) (lf 16712130793) (lf 16712130793))) (node (node (lf 1302559) (lf 954865381221548043) (lf 1302559) (lf 1302559)) (node (lf 11806208975238779502624) (lf 16643981398) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 1585320401457348688) (lf 765702099425329160) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3162395) (lf 8560226081394077073430) (lf 3162395) (lf 3162395)))) (node (node (node (lf 40133852209157) (lf 3244369) (lf 7231979450987862016036) (lf 40133852209157)) (node (lf 10847144912193109417990) (lf 102259413696536) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8043708269824413548682) (lf 8412697182392592056374) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9076870067985174806694) (lf 7010456379322219577356) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 3288473609) (lf 3473789) (lf 1071961177267748926) (lf 3288473609)) (node (lf 12819226791) (lf 837755297430192156) (lf 12819226791) (lf 12819226791)) (node (lf 101553901350691461298487312) (lf 119854284357704) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 62129722695761) (lf 8560181039900245147660) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1269787) (lf 1138752) (lf 1269787) (lf 1269787)) (node (lf 9076626847213796245654) (lf 125356540198966) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 999920078253867162) (lf 999906877268279364) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 7449862207) (lf 8560226080294565445652) (lf 7449862207) (lf 7449862207))) (node (node (lf 12819095707) (lf 136348502523968) (lf 12819095707) (lf 12819095707)) (node (lf 14161633475) (lf 8043600165833586163756) (lf 14161633475) (lf 14161633475)) (node (lf 141302345375905) (lf 891809487940616200) (lf 141302345375905) (lf 141302345375905)) (node (lf 3326241) (lf 8191120065332397817882) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 286739) (lf 3260721) (lf 8781650062872800903194) (lf 286739)) (node (lf 87046201075363972785569808) (lf 119852807929867) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 1026932878448541828) (lf 7822338316140471222316) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 107598678076773038304034852) (lf 909835981346619400) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 95118293082253) (lf 3342687) (lf 7305793449980110340134) (lf 95118293082253)) (node (lf 1417261) (lf 119852807929880) (lf 1417261) (lf 1417261)) (node (lf 121510062301381) (lf 954865383100809274) (lf 121510062301381) (lf 121510062301381)) (node (lf 136355080093924) (lf 7453223273088327909388) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 10134659219) (lf 100064886702104) (lf 7674737351848366751806) (lf 10134659219)) (node (lf 1532083) (lf 85767678918684) (lf 1532083) (lf 1532083)) (node (lf 14698569923) (lf 1026932872743518284) (lf 14698569923) (lf 14698569923)) (node (lf 1859795) (lf 7231817312605183361044) (lf 1859795) (lf 1859795))) (node (node (lf 1286173) (lf 16644104312) (lf 1286173) (lf 1286173)) (node (lf 4362575931) (lf 917568) (lf 4362575931) (lf 4362575931)) (node (lf 15101305037) (lf 882786895388639240) (lf 15101305037) (lf 15101305037)) (node (lf 3211529) (lf 7305658333195195957270) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597587) (lf 3408193) (lf 1044936279357980704) (lf 1597587)) (node (lf 11208532131) (lf 1117018061242564708) (lf 11208532131) (lf 11208532131)) (node (lf 126457663250566) (lf 7822257256844736544822) (lf 126457663250566) (lf 126457663250566)) (node (lf 57731273252903) (lf 6124985642184786214924) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 253963) (lf 3162479) (lf 7231979454286396899370) (lf 253963)) (node (lf 130303739125901) (lf 112160655638556) (lf 130303739125901) (lf 130303739125901)) (node (lf 6376005711) (lf 981896874993221696) (lf 6376005711) (lf 6376005711)) (node (lf 1941613) (lf 8781415867995595816972) (lf 1941613) (lf 1941613))) (node (node (lf 10537312403) (lf 125351036649483) (lf 8781650087062056714310) (lf 10537312403)) (node (lf 12349374612) (lf 1116978477548617756) (lf 12349374612) (lf 12349374612)) (node (lf 990909030104334484) (lf 8412724223781565628506) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 7986798647) (lf 7674584206371291693076) (lf 7986798647) (lf 7986798647))) (node (node (lf 121506840682651) (lf 94565516541963) (lf 121506840682651) (lf 121506840682651)) (node (lf 105015911309487) (lf 126457528238156) (lf 105015911309487) (lf 105015911309487)) (node (lf 123710025195727) (lf 891797393312530440) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326223) (lf 8560145016600784257046) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13221601413) (lf 3490121) (lf 8560289137286418513952) (lf 13221601413)) (node (lf 15369281699) (lf 14630469656) (lf 15369281699) (lf 15369281699)) (node (lf 1663051) (lf 918834384642572342) (lf 1663051) (lf 1663051)) (node (lf 131407143526599) (lf 828744804203675660) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1433735) (lf 3408249) (lf 8191237171017337569328) (lf 1433735)) (node (lf 4228243499) (lf 8412490002516081475612) (lf 4228243499) (lf 4228243499)) (node (lf 16040714439) (lf 1117004865827602504) (lf 16040714439) (lf 16040714439)) (node (lf 7584211023) (lf 1071957875780075532) (lf 7584211023) (lf 7584211023))) (node (node (lf 84023517546408279848181766) (lf 1035913685262712860) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 135802102669479) (lf 119858310889516) (lf 135802102669479) (lf 135802102669479)) (node (lf 52233044189211) (lf 909809595953266710) (lf 52233044189211) (lf 52233044189211)) (node (lf 17249018041) (lf 7305793440084505690132) (lf 17249018041) (lf 17249018041))) (node (node (lf 6375612447) (lf 102262098051083) (lf 6375612447) (lf 6375612447)) (node (lf 4765294659) (lf 14630649946) (lf 4765294659) (lf 4765294659)) (node (lf 123710025212113) (lf 936838887815544840) (lf 123710025212113) (lf 123710025212113)) (node (lf 3293467) (lf 6272613645666841002010) (lf 3293467) (lf 3293467)))) (node (node (node (lf 9740205138888510980100) (lf 3424597) (lf 7674737337554715590692) (lf 9740205138888510980100)) (node (lf 819750800901554310) (lf 4832362520) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 42336231399437) (lf 102259413745722) (lf 42336231399437) (lf 42336231399437)) (node (lf 57731273498697) (lf 7674539165976971395084) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 5436219409) (lf 3383707) (lf 999906881764573252) (lf 5436219409)) (node (lf 35737416622125) (lf 8043618171436002656284) (lf 35737416622125) (lf 35737416622125)) (node (lf 123159329751244) (lf 126451354222664) (lf 123159329751244) (lf 123159329751244)) (node (lf 13577312605488510992432) (lf 8560199054298754662412) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 85232590831888008332066826) (lf 1138760) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16644513974) (lf 12482773050) (lf 16644513974) (lf 16644513974)) (node (lf 1810525) (lf 738667307118723080) (lf 1810525) (lf 1810525)) (node (lf 17249018081) (lf 6272586621870053474326) (lf 17249018081) (lf 17249018081))) (node (node (lf 14966841503) (lf 112159246434380) (lf 14966841503) (lf 14966841503)) (node (lf 46734412161093) (lf 837764093523214380) (lf 46734412161093) (lf 46734412161093)) (node (lf 6913024067) (lf 107764488110088) (lf 6913024067) (lf 6913024067)) (node (lf 3162407) (lf 7305703371390492999706) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1106053) (lf 3424567) (lf 7674593220167616217120) (lf 1106053)) (node (lf 1008894837821505680) (lf 9060614230) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1630279) (lf 918828889500385324) (lf 1630279) (lf 1630279)) (node (lf 130307766132933) (lf 1071965570347876360) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 112710479093893) (lf 3514795) (lf 7453376409769309945894) (lf 112710479093893)) (node (lf 24741897609229) (lf 1026943867054456856) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306155323533) (lf 8486529196882861523002) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040960203) (lf 7305658327697637818380) (lf 16040960203) (lf 16040960203))) (node (node (lf 10403111059) (lf 4295163915) (lf 7674737355146901635140) (lf 10403111059)) (node (lf 12282388643) (lf 85769423749148) (lf 12282388643) (lf 12282388643)) (node (lf 12544308438262509879364) (lf 1035944469373567060) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 991349) (lf 6125039689778361270292) (lf 991349) (lf 991349))) (node (node (lf 51129505521691) (lf 837764092583575563) (lf 51129505521691) (lf 51129505521691)) (node (lf 4362575901) (lf 704584) (lf 4362575901) (lf 4362575901)) (node (lf 14832738461) (lf 999880487445102600) (lf 14832738461) (lf 14832738461)) (node (lf 3326217) (lf 7305703369191469744150) (lf 3326217) (lf 3326217)))) (node (node (node (lf 872488965) (lf 3522881) (lf 8191210140623480274976) (lf 872488965)) (node (lf 11476983971) (lf 85766739034136) (lf 11476983971) (lf 11476983971)) (node (lf 40136939708425) (lf 8486340043499488362550) (lf 40136939708425) (lf 40136939708425)) (node (lf 61029808136231) (lf 7010429357724455305228) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 647199) (lf 3342703) (lf 7453376411968333201450) (lf 647199)) (node (lf 130303739076749) (lf 125354795368476) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449731147) (lf 119852807929920) (lf 7449731147) (lf 7449731147)) (node (lf 7315693645) (lf 7305703363693911605260) (lf 7315693645) (lf 7315693645))) (node (node (lf 117108525670533) (lf 10469212171) (lf 8560289163674697580624) (lf 117108525670533)) (node (lf 65424633159703) (lf 9150566931048665137180) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232641372183) (lf 1026943867859796064) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577781943) (lf 7674593213570546450452) (lf 16577781943) (lf 16577781943))) (node (node (lf 121506840682645) (lf 100064886849590) (lf 121506840682645) (lf 121506840682645)) (node (lf 105015844192414) (lf 123159530176596) (lf 105015844192414) (lf 105015844192414)) (node (lf 123160269373598) (lf 792721498568917000) (lf 123160269373598) (lf 123160269373598)) (node (lf 3277077) (lf 8191237156723686408214) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1105927) (lf 3260747) (lf 7010528450110397169700) (lf 1105927)) (node (lf 15369281669) (lf 917528) (lf 15369281669) (lf 15369281669)) (node (lf 12175256455500754599946) (lf 1026920777310076982) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 135805726941351) (lf 7453160222693544607756) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1695919) (lf 3506553) (lf 8191291214212866113584) (lf 1695919)) (node (lf 7449600047) (lf 819740898383806492) (lf 7449600047) (lf 7449600047)) (node (lf 62127843434569) (lf 1117009263874179144) (lf 62127843434569) (lf 62127843434569)) (node (lf 16040911055) (lf 7674701295563557027852) (lf 16040911055) (lf 16040911055))) (node (node (lf 100065692762246) (lf 11543863340) (lf 100065692762246) (lf 100065692762246)) (node (lf 100617327796375) (lf 136350985551916) (lf 100617327796375) (lf 100617327796375)) (node (lf 12765570287955624935450) (lf 792723702222815268) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 892989) (lf 8560172037099036901396) (lf 892989) (lf 892989))) (node (node (lf 4228112407) (lf 112155286831115) (lf 4228112407) (lf 4228112407)) (node (lf 6644359235) (lf 15301738596) (lf 6644359235) (lf 6644359235)) (node (lf 141302345490641) (lf 936839987327189000) (lf 141302345490641) (lf 141302345490641)) (node (lf 3440925) (lf 7453205266386399789082) (lf 3440925) (lf 3440925)))) (node (node (node (lf 221195) (lf 3359063) (lf 828759099599880230) (lf 221195)) (node (lf 8486322024707295297670) (lf 5771952152) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 100344827939109294114947140) (lf 981886979388473402) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 66528037642341) (lf 6272613637970259607564) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11879587985) (lf 3506559) (lf 1044943977549987910) (lf 11879587985)) (node (lf 11216124826914795126800) (lf 837755300114546716) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 123159329751184) (lf 8486457149184428113996) (lf 123159329751184) (lf 123159329751184)) (node (lf 974965) (lf 8781650055176219508748) (lf 974965) (lf 974965))) (node (node (lf 102815008792731) (lf 1138774) (lf 102815008792731) (lf 102815008792731)) (node (lf 11584834534455804051482) (lf 119859250413626) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 6241869853) (lf 882782497342062600) (lf 6241869853) (lf 6241869853)) (node (lf 3195139) (lf 828750302432985110) (lf 3195139) (lf 3195139))) (node (node (lf 35736342749209) (lf 1008918473160097803) (lf 35736342749209) (lf 35736342749209)) (node (lf 55531042021381) (lf 94562832351276) (lf 55531042021381) (lf 55531042021381)) (node (lf 15369789603) (lf 127555697704968) (lf 15369789603) (lf 15369789603)) (node (lf 3309863) (lf 936849887898239002) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 155653) (lf 3309867) (lf 7305793443383040573466) (lf 155653)) (node (lf 53330676293661) (lf 116557292945492) (lf 53330676293661) (lf 53330676293661)) (node (lf 125908377182403) (lf 94565516705836) (lf 125908377182403) (lf 125908377182403)) (node (lf 1859747) (lf 999903577189629960) (lf 1859747) (lf 1859747))) (node (node (lf 1400971) (lf 3440987) (lf 909828290939273254) (lf 1400971)) (node (lf 11745468587) (lf 7516782616) (lf 11745468587) (lf 11745468587)) (node (lf 130306155323595) (lf 1026922976333332538) (lf 130306155323595) (lf 130306155323595)) (node (lf 13282160193960349040712) (lf 7305631306099873546252) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1543675923) (lf 85770966892568) (lf 1071984267011932264) (lf 1543675923)) (node (lf 97318457409680) (lf 981870486714056732) (lf 97318457409680) (lf 97318457409680)) (node (lf 5704933443) (lf 8412697194487219961932) (lf 5704933443) (lf 5704933443)) (node (lf 811091) (lf 7305586274501646270484) (lf 811091) (lf 811091))) (node (node (lf 120409073901723) (lf 15301640203) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015911211163) (lf 589888) (lf 105015911211163) (lf 105015911211163)) (node (lf 6241820701) (lf 675621309442588680) (lf 6241820701) (lf 6241820701)) (node (lf 3350935) (lf 8560009908611962896406) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1204359) (lf 3473723) (lf 8560081971703559094304) (lf 1204359)) (node (lf 1335331) (lf 1026940568519524363) (lf 1335331) (lf 1335331)) (node (lf 98531217785703672605851654) (lf 8412724198492798189612) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1062977070778040484) (lf 1071971067906097160) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 7527046286980976582794) (lf 3457381) (lf 8560289140584953397286) (lf 7527046286980976582794)) (node (lf 90673421238059478307651596) (lf 1117019159478976536) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707800064226900869260) (lf 119852807815232) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040681643) (lf 828755799320117260) (lf 16040681643) (lf 16040681643))) (node (node (lf 7748434236364146507923) (lf 116557292929048) (lf 8560289157077627813956) (lf 7748434236364146507923)) (node (lf 12416606357) (lf 8412634117704157593628) (lf 12416606357) (lf 12416606357)) (node (lf 14295916741) (lf 9150611997831264501844) (lf 14295916741) (lf 14295916741)) (node (lf 8121147495) (lf 7231844334202947633172) (lf 8121147495) (lf 8121147495))) (node (node (lf 33537319477261) (lf 954857684640038923) (lf 33537319477261) (lf 33537319477261)) (node (lf 4362592315) (lf 917576) (lf 4362592315) (lf 4362592315)) (node (lf 6510338135) (lf 882787994900283400) (lf 6510338135) (lf 6510338135)) (node (lf 3293453) (lf 891813891356016662) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483134469) (lf 3162439) (lf 8560172043696106668064) (lf 2483134469)) (node (lf 8338730055520019054755) (lf 12214255640) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535120437257) (lf 954863182198341686) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108608643271) (lf 8191020978444014092300) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1302673) (lf 3506545) (lf 936849889374634032) (lf 1302673)) (node (lf 1062946280693858444) (lf 6862963500321660567580) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14027448519) (lf 1035947767908483136) (lf 14027448519) (lf 14027448519)) (node (lf 1941677) (lf 8781442889593360089100) (lf 1941677) (lf 1941677))) (node (node (lf 30238247673875) (lf 837755301926486044) (lf 30238247673875) (lf 30238247673875)) (node (lf 105015777091763) (lf 100067101294636) (lf 105015777091763) (lf 105015777091763)) (node (lf 16711950549) (lf 666609718516678668) (lf 16711950549) (lf 16711950549)) (node (lf 206716307161204) (lf 855785094202769428) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 990879889489084556) (lf 102258876825611) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 35738356162593) (lf 14630469718) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332690051105) (lf 936836688792256520) (lf 53332690051105) (lf 53332690051105)) (node (lf 3293463) (lf 8560181045397803286550) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1237127) (lf 3490125) (lf 8560081973902582349860) (lf 1237127)) (node (lf 10846928735012479320070) (lf 100060390408216) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14698520779) (lf 8043699250522946633782) (lf 14698520779) (lf 14698520779)) (node (lf 8781695141208057757862) (lf 6272586616372495335436) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 3288473613) (lf 3391869) (lf 936853188446388286) (lf 3288473613)) (node (lf 11745452199) (lf 8412535038512355262492) (lf 11745452199) (lf 11745452199)) (node (lf 62127843385361) (lf 7516897352) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129856913489) (lf 7453376395475658784780) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 18143619768329) (lf 12483387450) (lf 18143619768329) (lf 18143619768329)) (node (lf 7010591510958326464662) (lf 116560447045686) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610245001371) (lf 114361558278224) (lf 122610245001371) (lf 122610245001371)) (node (lf 1941725) (lf 7674755343157132083220) (lf 1941725) (lf 1941725))) (node (node (lf 12819112095) (lf 123151745286155) (lf 12819112095) (lf 12819112095)) (node (lf 13624729795) (lf 6863008545114027376684) (lf 13624729795) (lf 13624729795)) (node (lf 17248821457) (lf 936842186350477320) (lf 17248821457) (lf 17248821457)) (node (lf 3211553) (lf 828755800259641370) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 155659) (lf 3178801) (lf 8191291202118238208026) (lf 155659)) (node (lf 87046200935750735069642768) (lf 1035944471588290644) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 125908377182341) (lf 981879282807144492) (lf 125908377182341) (lf 125908377182341)) (node (lf 107598678076773038304280612) (lf 936856480001851400) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 80999653353768227677749252) (lf 3244383) (lf 1071957877524906022) (lf 80999653353768227677749252)) (node (lf 11745452195) (lf 1026932871938015256) (lf 11745452195) (lf 11745452195)) (node (lf 112713566560397) (lf 8265060181606887161914) (lf 112713566560397) (lf 112713566560397)) (node (lf 136355080093924) (lf 8781370831999322030092) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1812127763) (lf 196619) (lf 8191237178713918963774) (lf 1812127763)) (node (lf 1466419) (lf 85769423683612) (lf 1466419) (lf 1466419)) (node (lf 14698586323) (lf 8486511192379956658252) (lf 14698586323) (lf 14698586323)) (node (lf 2023651) (lf 6125012668180596998164) (lf 2023651) (lf 2023651))) (node (node (lf 8043618172539944263818) (lf 917511) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 104466155389082) (lf 15033172032) (lf 104466155389082) (lf 104466155389082)) (node (lf 14832853197) (lf 747678904554258440) (lf 14832853197) (lf 14832853197)) (node (lf 3547567) (lf 7674584207470803320854) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335435) (lf 3309887) (lf 891813892027105312) (lf 1335435)) (node (lf 3422871587) (lf 123152819290123) (lf 3422871587) (lf 3422871587)) (node (lf 113263053914246) (lf 837769590544482358) (lf 113263053914246) (lf 113263053914246)) (node (lf 1892455) (lf 5682263784414951669772) (lf 1892455) (lf 1892455))) (node (node (lf 385041) (lf 3228009) (lf 8560081977201117233194) (lf 385041)) (node (lf 97318390292621) (lf 102265050841116) (lf 97318390292621) (lf 97318390292621)) (node (lf 1695823) (lf 7516782656) (lf 1695823) (lf 1695823)) (node (lf 130857723052202) (lf 7674611223571009454092) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 83418980732527781374738436) (lf 123154362794008) (lf 8560226107782356140102) (lf 83418980732527781374738436)) (node (lf 12349489300) (lf 8265096193911231774748) (lf 12349489300) (lf 12349489300)) (node (lf 14832803989) (lf 123152819290198) (lf 14832803989) (lf 14832803989)) (node (lf 974935) (lf 8560009907512451268628) (lf 974935) (lf 974935))) (node (node (lf 85837127663781805736230924) (lf 1008900883591462956) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 34638576148527) (lf 119860458373196) (lf 34638576148527) (lf 34638576148527)) (node (lf 6376087639) (lf 720660604922314760) (lf 6376087639) (lf 6376087639)) (node (lf 3244303) (lf 7231979443291280621590) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630814725) (lf 3293511) (lf 8191291205416773091360) (lf 4630814725)) (node (lf 1315106069256880132) (lf 13690830872) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 12101532526851584983048) (lf 1035927976698970166) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 131407277777063) (lf 6051207673089068548108) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1433739) (lf 3506547) (lf 8560145030894435418160) (lf 1433739)) (node (lf 4228259887) (lf 7822194192156302082076) (lf 4228259887) (lf 4228259887)) (node (lf 14966972619) (lf 125351842578496) (lf 14966972619) (lf 14966972619)) (node (lf 1957999) (lf 936849886958714892) (lf 1957999) (lf 1957999))) (node (node (lf 47832447000599) (lf 85767678558219) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015777091735) (lf 112161729380396) (lf 105015777091735) (lf 105015777091735)) (node (lf 2031840) (lf 909808496441638932) (lf 2031840) (lf 2031840)) (node (lf 16712130745) (lf 7453340371076686266388) (lf 16712130745) (lf 16712130745))) (node (node (lf 2214846491) (lf 102260353220619) (lf 2214846491) (lf 2214846491)) (node (lf 1441187619047604256) (lf 123159932829786) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1585320401457348640) (lf 792723697592205320) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3195163) (lf 8560289131788860375062) (lf 3195163) (lf 3195163)))) (node (node (node (lf 40133852274697) (lf 3342673) (lf 8191210142822503530532) (lf 40133852274697)) (node (lf 88859811120685952352403462) (lf 918836583665713176) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1679437) (lf 981884781841825846) (lf 1679437) (lf 1679437)) (node (lf 1908841) (lf 7231817308207136849932) (lf 1908841) (lf 1908841))) (node (node (lf 5435957257) (lf 3506557) (lf 891820490707484740) (lf 5435957257)) (node (lf 16040452263) (lf 7527109337371195686940) (lf 16040452263) (lf 16040452263)) (node (lf 101553901350691461298454544) (lf 1035953265466703944) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 62129722499121) (lf 8781541968785162420236) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 50031738724379) (lf 589831) (lf 50031738724379) (lf 50031738724379)) (node (lf 9076653869361651826838) (lf 126456051843126) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 999920078253801626) (lf 666609712007053320) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 210014640652382) (lf 8560289130689348747284) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 14966579355) (lf 9060401224) (lf 14966579355) (lf 14966579355)) (node (lf 15235375299) (lf 8486322023603420708908) (lf 15235375299) (lf 15235375299)) (node (lf 9445746397716005126304) (lf 936845484885409800) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3195173) (lf 8560054946807259938842) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 548883) (lf 3309873) (lf 8191093047033168429088) (lf 548883)) (node (lf 123705863954589) (lf 123151745466379) (lf 123705863954589) (lf 123705863954589)) (node (lf 1026937276495052932) (lf 8043699245025388494892) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 128108474425541) (lf 936857579513495560) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 112710479126669) (lf 3408225) (lf 7674728331454972461094) (lf 112710479126669)) (node (lf 26941055131685) (lf 123151745466392) (lf 26941055131685) (lf 26941055131685)) (node (lf 130306155323589) (lf 1026922976333447226) (lf 130306155323589) (lf 130306155323589)) (node (lf 16644907238) (lf 8560027917512914272268) (lf 16644907238) (lf 16644907238))) (node (node (lf 10403094675) (lf 102258473893899) (lf 8560181067388035842110) (lf 10403094675)) (node (lf 1466531) (lf 981870486714122268) (lf 1466531) (lf 1466531)) (node (lf 14698569875) (lf 9150611993433217990732) (lf 14698569875) (lf 14698569875)) (node (lf 1859763) (lf 7305604288900155785236) (lf 1859763) (lf 1859763))) (node (node (lf 18143888236565) (lf 16643981323) (lf 18143888236565) (lf 18143888236565)) (node (lf 4094124077) (lf 16643981376) (lf 4094124077) (lf 4094124077)) (node (lf 15101304989) (lf 891794094777597960) (lf 15101304989) (lf 15101304989)) (node (lf 3227913) (lf 7674593214670058078230) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597603) (lf 3440961) (lf 1071957877122252832) (lf 1597603)) (node (lf 11476967587) (lf 10469212184) (lf 11476967587) (lf 11476967587)) (node (lf 1035941177349128326) (lf 837769592020877366) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 61029808365639) (lf 6272559594774731063308) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 385035) (lf 3244399) (lf 7453340383171314171946) (lf 385035)) (node (lf 97318390243469) (lf 116558702215196) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449747535) (lf 112157702848576) (lf 7449747535) (lf 7449747535)) (node (lf 7584194661) (lf 828759097855049740) (lf 7584194661) (lf 7584194661))) (node (node (lf 117108525670547) (lf 126452897726488) (lf 8781695123058330501190) (lf 117108525670547)) (node (lf 1499191) (lf 8412697168098940895260) (lf 1499191) (lf 1499191)) (node (lf 52232641470535) (lf 1008926170815397978) (lf 52232641470535) (lf 52232641470535)) (node (lf 7986667575) (lf 8191093040436098662420) (lf 7986667575) (lf 7986667575))) (node (node (lf 86322065875085) (lf 837769590141796363) (lf 86322065875085) (lf 86322065875085)) (node (lf 105015911309471) (lf 13691125836) (lf 105015911309471) (lf 105015911309471)) (node (lf 123710025195679) (lf 936833390257324040) (lf 123710025195679) (lf 123710025195679)) (node (lf 3178773) (lf 7305793441184017317910) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11074183301) (lf 3162443) (lf 8781695102167609573408) (lf 11074183301)) (node (lf 11611185285) (lf 15033171992) (lf 11611185285) (lf 11611185285)) (node (lf 99739700883462732043010058) (lf 954863182198407222) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407143526567) (lf 7010438364923710062604) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1695879) (lf 3424633) (lf 8560172052492199690288) (lf 1695879)) (node (lf 7449468971) (lf 8486276978811053899804) (lf 7449468971) (lf 7449468971)) (node (lf 16040845519) (lf 981901273039798344) (lf 16040845519) (lf 16040845519)) (node (lf 7584210991) (lf 7231979437793722482700) (lf 7584210991) (lf 7584210991))) (node (node (lf 84023517546408279781031942) (lf 85769423388683) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135802102669463) (lf 125355869110316) (lf 135802102669463) (lf 135802102669463)) (node (lf 52232909840411) (lf 765696606900404250) (lf 52232909840411) (lf 52232909840411)) (node (lf 16712016057) (lf 7453367392674450538516) (lf 16712016057) (lf 16712016057))) (node (node (lf 2080595991) (lf 9060286528) (lf 2080595991) (lf 2080595991)) (node (lf 5033730115) (lf 136354072559706) (lf 5033730115) (lf 5033730115)) (node (lf 15101321425) (lf 101166210138120) (lf 15101321425) (lf 15101321425)) (node (lf 3326235) (lf 7010483408616565243930) (lf 3326235) (lf 3326235)))) (node (node (node (lf 9740205143287027277830) (lf 3473749) (lf 8191246171619522560036) (lf 9740205143287027277830)) (node (lf 1035923583015338118) (lf 125351036977176) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535388872717) (lf 918836583665762362) (lf 44535388872717) (lf 44535388872717)) (node (lf 66528037642343) (lf 8191048000041778364428) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10805715085) (lf 3408255) (lf 1044942878038360132) (lf 10805715085)) (node (lf 62126769446959) (lf 8264979100320919928860) (lf 62126769446959) (lf 62126769446959)) (node (lf 1008921229322190992) (lf 136347495825480) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 111225344864161882050265136) (lf 8781559983183671934988) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 85232590957989897477251082) (lf 13690830859) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1531963) (lf 12482838586) (lf 1531963) (lf 1531963)) (node (lf 6510321755) (lf 765688905285599240) (lf 6510321755) (lf 6510321755)) (node (lf 17249009888) (lf 7010456384819777716246) (lf 17249009888) (lf 17249009888))) (node (node (lf 8191210140627843104918) (lf 112155958018059) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 55530505183301) (lf 8043618180232095678508) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504023779) (lf 108863999754248) (lf 15504023779) (lf 15504023779)) (node (lf 3211559) (lf 7674638252865355120666) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1138821) (lf 3522871) (lf 8191120068630932701216) (lf 1138821)) (node (lf 123156108132508) (lf 7516897291) (lf 123156108132508) (lf 123156108132508)) (node (lf 47834058006599) (lf 8486457131592242069548) (lf 47834058006599) (lf 47834058006599)) (node (lf 130307766132901) (lf 936859778536783880) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 112711552966797) (lf 3539297) (lf 7674737338654227218470) (lf 112711552966797)) (node (lf 33538124898317) (lf 123152819290136) (lf 33538124898317) (lf 33538124898317)) (node (lf 121509793800333) (lf 1026922977138868282) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040960171) (lf 7453232280287582666764) (lf 16040960171) (lf 16040960171))) (node (node (lf 12013723795) (lf 9060286488) (lf 8191246189211708604484) (lf 12013723795)) (node (lf 12282388627) (lf 7822338307344378200092) (lf 12282388627) (lf 12282388627)) (node (lf 12544308438262509879316) (lf 8412697198885266473044) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 958565) (lf 6272613642368306118676) (lf 958565) (lf 958565))) (node (node (lf 15944730714125) (lf 837764098019508268) (lf 15944730714125) (lf 15944730714125)) (node (lf 4094009373) (lf 14630469704) (lf 4094009373) (lf 4094009373)) (node (lf 1826911) (lf 1044916484389896200) (lf 1826911) (lf 1826911)) (node (lf 3178765) (lf 7674638250666331865110) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1409359877) (lf 3547567) (lf 8560145022098342395936) (lf 1409359877)) (node (lf 12013854883) (lf 918820090991050776) (lf 12013854883) (lf 12013854883)) (node (lf 57729796874311) (lf 837769593765707830) (lf 57729796874311) (lf 57729796874311)) (node (lf 65427854647335) (lf 7231790286609372577804) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 647215) (lf 3375473) (lf 7674737340853250474026) (lf 647215)) (node (lf 792728653582860428) (lf 126454307012636) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6375989319) (lf 125351037157440) (lf 6375989319) (lf 6375989319)) (node (lf 7315693613) (lf 7453277316283856453644) (lf 7315693613) (lf 7315693613))) (node (node (lf 14295474325) (lf 10470121500) (lf 8781695128555888640080) (lf 14295474325)) (node (lf 11437260579116744491030) (lf 8412724189696705167388) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 65426780905495) (lf 1035953266137808996) (lf 65426780905495) (lf 65426780905495)) (node (lf 136356019617974) (lf 7305703368091958116372) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 121506840682637) (lf 100061329932299) (lf 121506840682637) (lf 121506840682637)) (node (lf 105015844126878) (lf 125358553464916) (lf 105015844126878) (lf 105015844126878)) (node (lf 1008928926708908190) (lf 101165807435784) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3162391) (lf 8560172038198548529174) (lf 3162391) (lf 3162391)))) (node (node (node (lf 73735) (lf 3342667) (lf 7231889378995314442276) (lf 73735)) (node (lf 1026915284114751620) (lf 16643981336) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 120410416455883) (lf 1035927976699035702) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407143297191) (lf 7674521151578461880332) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7600842271574581133446) (lf 3539321) (lf 8560226095687728234544) (lf 7600842271574581133446)) (node (lf 11879702699) (lf 819740898920677404) (lf 11879702699) (lf 11879702699)) (node (lf 53331750395977) (lf 119852807929928) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040911023) (lf 8191210129628363997196) (lf 16040911023) (lf 16040911023))) (node (node (lf 100066162565254) (lf 12214919222) (lf 100066162565254) (lf 100066162565254)) (node (lf 105015642742935) (lf 102266795671606) (lf 105015642742935) (lf 105015642742935)) (node (lf 12765561280206010400794) (lf 101166210785318) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 761917) (lf 7453376399873705295892) (lf 761917) (lf 761917))) (node (node (lf 6375596055) (lf 116553870213131) (lf 6375596055) (lf 6375596055)) (node (lf 13356277955) (lf 136354743648356) (lf 13356277955) (lf 13356277955)) (node (lf 123710025113761) (lf 1044926379994693640) (lf 123710025113761) (lf 123710025113761)) (node (lf 3473693) (lf 6272640667264605274138) (lf 3473693) (lf 3473693)))) (node (node (node (lf 352267) (lf 3424599) (lf 7305703377987562766374) (lf 352267)) (node (lf 1400875) (lf 119852807815192) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114947084) (lf 1026922976333267002) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129454227529) (lf 6493974566855176880140) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 14027071633) (lf 3539327) (lf 1071965575314260038) (lf 14027071633)) (node (lf 91882494649641645491191824) (lf 85766739329052) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 123159329734800) (lf 954875278705459276) (lf 123159329734800) (lf 123159329734800)) (node (lf 958547) (lf 8781695091172493295628) (lf 958547) (lf 958547))) (node (node (lf 120407194837147) (lf 14630469643) (lf 120407194837147) (lf 120407194837147)) (node (lf 11584834534455803985946) (lf 123157785346106) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 6510321749) (lf 891789696731021320) (lf 6510321749) (lf 6510321749)) (node (lf 3227907) (lf 7231844335302459260950) (lf 3227907) (lf 3227907))) (node (node (lf 53330676293663) (lf 1008918476045942860) (lf 53330676293663) (lf 53330676293663)) (node (lf 97926090784102505085681668) (lf 918828887084367916) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892579) (lf 130854232637448) (lf 1892579) (lf 1892579)) (node (lf 3326247) (lf 1044936278955327514) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 286725) (lf 3391789) (lf 7453376403172240179226) (lf 286725)) (node (lf 35736342700049) (lf 116554004594699) (lf 35736342700049) (lf 35736342700049)) (node (lf 125908377247941) (lf 918828887084433452) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876069) (lf 1044939574134423560) (lf 1876069) (lf 1876069))) (node (node (lf 1663115) (lf 3473755) (lf 936849888703545382) (lf 1663115)) (node (lf 102815948431523) (lf 954875276826345496) (lf 102815948431523) (lf 102815948431523)) (node (lf 114912724082829) (lf 7822338323837052616762) (lf 114912724082829) (lf 114912724082829)) (node (lf 13282196222757368004680) (lf 7453205258689818394636) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1812111379) (lf 85763786211339) (lf 7305793463174249873470) (lf 1812111379)) (node (lf 97318457409680) (lf 1008892084880932892) (lf 97318457409680) (lf 97318457409680)) (node (lf 6107619411) (lf 8486484170782192386124) (lf 6107619411) (lf 6107619411)) (node (lf 811059) (lf 7674521155976508391444) (lf 811059) (lf 811059))) (node (node (lf 120409073868947) (lf 15301959780) (lf 120409073868947) (lf 120409073868947)) (node (lf 102816351084699) (lf 13690830912) (lf 102816351084699) (lf 102816351084699)) (node (lf 6241755165) (lf 693635708220506120) (lf 6241755165) (lf 6241755165)) (node (lf 3449251) (lf 6272631657866327261206) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1335431) (lf 3506491) (lf 8781442900588476366880) (lf 1335431)) (node (lf 2617548835) (lf 119854284357643) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821735768226848774) (lf 1008900882047959084) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1044961022799544484) (lf 1044957166320730120) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 7527046286980775231620) (lf 3506533) (lf 8781650069469870669862) (lf 7527046286980775231620)) (node (lf 90673421238057828838834188) (lf 136347495825432) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8707854109071898132620) (lf 123151745351744) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15235375275) (lf 7010528436916257636364) (lf 15235375275) (lf 15235375275))) (node (node (lf 1220629) (lf 116553869885451) (lf 8781695121958818873412) (lf 1220629)) (node (lf 12013838485) (lf 8486421093999130017820) (lf 12013838485) (lf 12013838485)) (node (lf 14295916693) (lf 1026940568519524438) (lf 14295916693) (lf 14295916693)) (node (lf 8121147479) (lf 7305631310497920057364) (lf 8121147479) (lf 8121147479))) (node (node (lf 51129505521677) (lf 94567060389932) (lf 51129505521677) (lf 51129505521677)) (node (lf 4362592311) (lf 16643981384) (lf 4362592311) (lf 4362592311)) (node (lf 53332690001951) (lf 891795194289242120) (lf 53332690001951) (lf 53332690001951)) (node (lf 3326221) (lf 936849887629803542) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630618117) (lf 3211591) (lf 7674737335355692335136) (lf 4630618117)) (node (lf 1351717) (lf 12482723864) (lf 1351717) (lf 1351717)) (node (lf 57729259970569) (lf 100061330014262) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108608643239) (lf 8559955859918876213260) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1433745) (lf 3359091) (lf 1044936280431722544) (lf 1433745)) (node (lf 1433647) (lf 774704902110019612) (lf 1433647) (lf 1433647)) (node (lf 14966989007) (lf 119854284357696) (lf 14966989007) (lf 14966989007)) (node (lf 15906676941) (lf 882806691430170636) (lf 15906676941) (lf 15906676941))) (node (node (lf 47830433718291) (lf 85766202163211) (lf 47830433718291) (lf 47830433718291)) (node (lf 101717107957927) (lf 102266124582956) (lf 101717107957927) (lf 101717107957927)) (node (lf 1835220) (lf 792710508083281932) (lf 1835220) (lf 1835220)) (node (lf 17249018103) (lf 891813891221798932) (lf 17249018103) (lf 17249018103))) (node (node (lf 990878240020267148) (lf 918836583665713163) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1441187619047702576) (lf 15435874390) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 53332689952801) (lf 999887084514967560) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326231) (lf 7674755344256643710998) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1368199) (lf 3178833) (lf 891813892295540772) (lf 1368199)) (node (lf 10847144907794593103878) (lf 100063074762776) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14698537163) (lf 918834387058524214) (lf 14698537163) (lf 14698537163)) (node (lf 9076843046387410583718) (lf 6493947545257412608012) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 5435957261) (lf 3416479) (lf 999903583229689918) (lf 5435957261)) (node (lf 12819226795) (lf 819740901605031964) (lf 12819226795) (lf 12819226795)) (node (lf 101553310987325458780586000) (lf 1008926169741606984) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 62129856913457) (lf 7674737324360576057356) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 18143619751945) (lf 1105984) (lf 18143619751945) (lf 18143619751945)) (node (lf 9076653869361651925158) (lf 119858981978166) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 120410684874907) (lf 122058139672670) (lf 120410684874907) (lf 120410684874907)) (node (lf 17181802716) (lf 8191264177221939052564) (lf 17181802716) (lf 17181802716))) (node (node (lf 14966595743) (lf 125351036977163) (lf 14966595743) (lf 14966595743)) (node (lf 14161600707) (lf 819749694476828716) (lf 14161600707) (lf 14161600707)) (node (lf 15101206689) (lf 1044928579017981960) (lf 15101206689) (lf 15101206689)) (node (lf 3244321) (lf 7010528444612839030810) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 286731) (lf 3211569) (lf 8560226083593100328986) (lf 286731)) (node (lf 87046201075363972919820304) (lf 116555749425163) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1026937276964839618) (lf 1026915279751938092) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 107598678058756990325784612) (lf 999906875724562440) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 81000833945388945089052676) (lf 3277151) (lf 7231979452087373643814) (lf 81000833945388945089052676)) (node (lf 12550758563) (lf 112157702848536) (lf 12550758563) (lf 12550758563)) (node (lf 121509793849485) (lf 8486421110491804434490) (lf 121509793849485) (lf 121509793849485)) (node (lf 136355080093924) (lf 7010501415318493364236) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 3422740499) (lf 1138712) (lf 8560172060188781084734) (lf 3422740499)) (node (lf 3959873587) (lf 918820090991411228) (lf 3959873587) (lf 3959873587)) (node (lf 14295916739) (lf 1008918474234003532) (lf 14295916739) (lf 14295916739)) (node (lf 2023635) (lf 6272586620770541846548) (lf 2023635) (lf 2023635))) (node (node (lf 8043618171440365453450) (lf 917515) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 102816283967642) (lf 15301640256) (lf 102816283967642) (lf 102816283967642)) (node (lf 14832853149) (lf 792714901499052040) (lf 14832853149) (lf 14832853149)) (node (lf 3383707) (lf 828753600967917590) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597579) (lf 3350935) (lf 936849888300892192) (lf 1597579)) (node (lf 6644097059) (lf 125351842578443) (lf 6644097059) (lf 6644097059)) (node (lf 1035941177349128326) (lf 837769591081353270) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 61029942616135) (lf 5903624713299868942348) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 647185) (lf 3309929) (lf 936849888971980842) (lf 647185)) (node (lf 95119232770189) (lf 10469507100) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465227) (lf 136347495497792) (lf 5436465227) (lf 5436465227)) (node (lf 129757540335786) (lf 8191120057635816423436) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 10182981044251920580612) (lf 123151744958475) (lf 8781587036667273412678) (lf 10182981044251920580612)) (node (lf 101167016476820) (lf 8412670146501176623132) (lf 101167016476820) (lf 101167016476820)) (node (lf 14295802005) (lf 125351842578518) (lf 14295802005) (lf 14295802005)) (node (lf 974903) (lf 6493992585651732906004) (lf 974903) (lf 974903))) (node (node (lf 88521223397525) (lf 1008900880973791243) (lf 88521223397525) (lf 88521223397525)) (node (lf 4228341815) (lf 123158993305676) (lf 4228341815) (lf 4228341815)) (node (lf 6376087631) (lf 792718200033984520) (lf 6376087631) (lf 6376087631)) (node (lf 3260687) (lf 7305766419586253045782) (lf 3260687) (lf 3260687)))) (node (node (node (lf 10000375941) (lf 3342663) (lf 8560226086891635212320) (lf 10000375941)) (node (lf 11611185315) (lf 14227767320) (lf 11611185315) (lf 11611185315)) (node (lf 12101532530700077023240) (lf 100063074844726) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 135805324288199) (lf 6272568601973985820684) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1695883) (lf 3252619) (lf 7305793455477668479024) (lf 1695883)) (node (lf 7449485359) (lf 774704903586414620) (lf 7449485359) (lf 7449485359)) (node (lf 16040714443) (lf 954875276826345544) (lf 16040714443) (lf 16040714443)) (node (lf 7584211047) (lf 999900281742016524) (lf 7584211047) (lf 7584211047))) (node (node (lf 84022336846697872777953286) (lf 981870486713761803) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 135802505339063) (lf 116559775957036) (lf 135802505339063) (lf 135802505339063)) (node (lf 16644833492) (lf 936830094205911060) (lf 16644833492) (lf 16644833492)) (node (lf 17249018089) (lf 8191210134026410508308) (lf 17249018089) (lf 17249018089))) (node (node (lf 2214846487) (lf 981886979388424203) (lf 2214846487) (lf 2214846487)) (node (lf 1441187618913386528) (lf 125358956118106) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 1585320401323032608) (lf 101166075904008) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3244315) (lf 8781695096670051434518) (lf 3244315) (lf 3244315)))) (node (node (node (lf 9739988966106397196292) (lf 3375445) (lf 7305793448880598712356) (lf 9739988966106397196292)) (node (lf 127005875298467) (lf 102260353220632) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535388921925) (lf 1008906379606097974) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129454243941) (lf 7305604284502109274124) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 3288604689) (lf 3539325) (lf 909834889216999492) (lf 3288604689)) (node (lf 16040583343) (lf 7822257242551085383708) (lf 16040583343) (lf 16040583343)) (node (lf 123709085573325) (lf 125351842578504) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129454063665) (lf 7674755338759085572108) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 50031738740763) (lf 1105992) (lf 50031738740763) (lf 50031738740763)) (node (lf 9076653868811560468630) (lf 12214730806) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 990912328639266970) (lf 693631310173929480) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 210014640652350) (lf 8781695095570539806740) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 12819095703) (lf 123154362794056) (lf 12819095703) (lf 12819095703)) (node (lf 1613893) (lf 819749697698054188) (lf 1613893) (lf 1613893)) (node (lf 1859683) (lf 1044931877552914440) (lf 1859683) (lf 1859683)) (node (lf 3227941) (lf 8781415875692177211418) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 548899) (lf 3359031) (lf 828753601639006240) (lf 548899)) (node (lf 123705863938193) (lf 125353386082390) (lf 123705863938193) (lf 123705863938193)) (node (lf 8412670172895966150788) (lf 8412634126500250615852) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 128108474425509) (lf 999907975236206600) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 112711552868493) (lf 3440993) (lf 8191237165519779430438) (lf 112711552868493)) (node (lf 33538393350187) (lf 1008926169741606936) (lf 33538393350187) (lf 33538393350187)) (node (lf 114912724033677) (lf 102262098280506) (lf 114912724033677) (lf 114912724033677)) (node (lf 16644907236) (lf 6272640659568023879692) (lf 16644907236) (lf 16644907236))) (node (node (lf 12013707411) (lf 102263909990424) (lf 8560226103384309628990) (lf 12013707411)) (node (lf 1466515) (lf 1026906483658915868) (lf 1466515) (lf 1466515)) (node (lf 981901281160872082) (lf 1035940071998275660) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1728691) (lf 8191048004439824875540) (lf 1728691) (lf 1728691))) (node (node (lf 18143888236557) (lf 16644137080) (lf 18143888236557) (lf 18143888236557)) (node (lf 4094124061) (lf 13690830920) (lf 4094124061) (lf 4094124061)) (node (lf 14832804045) (lf 909808493555515400) (lf 14832804045) (lf 14832804045)) (node (lf 3260681) (lf 6494019608349008805910) (lf 3260681) (lf 3260681)))) (node (node (node (lf 7158066364012550996100) (lf 3473729) (lf 7231979448788838760480) (lf 7158066364012550996100)) (node (lf 12013838499) (lf 774704900767711256) (lf 12013838499) (lf 12013838499)) (node (lf 44535120453701) (lf 8043618185729653817398) (lf 44535120453701) (lf 44535120453701)) (node (lf 61029808365607) (lf 6493920523659648335884) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 647179) (lf 3285391) (lf 8191210146121038413866) (lf 647179)) (node (lf 130304007577765) (lf 119857237147676) (lf 130304007577765) (lf 130304007577765)) (node (lf 5302214727) (lf 116554004594752) (lf 5302214727) (lf 5302214727)) (node (lf 7584194637) (lf 7010555458514021908492) (lf 7584194637) (lf 7584194637))) (node (node (lf 14295408787) (lf 9060614168) (lf 8191291228506517274698) (lf 14295408787)) (node (lf 30239992635415) (lf 8486484144393913319452) (lf 30239992635415) (lf 30239992635415)) (node (lf 47834326425623) (lf 8486529214475047567450) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130791) (lf 828753600833699860) (lf 16712130791) (lf 16712130791))) (node (node (lf 121506572230797) (lf 100059853537291) (lf 121506572230797) (lf 121506572230797)) (node (lf 860289795624386718) (lf 136353133035596) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 123160269373646) (lf 738678302235164680) (lf 123160269373646) (lf 123160269373646)) (node (lf 3195157) (lf 7453367393773962166294) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13221666949) (lf 3195211) (lf 828753601907441700) (lf 13221666949)) (node (lf 15369347237) (lf 15301640216) (lf 15369347237) (lf 15369347237)) (node (lf 12175202411205714526218) (lf 981884780365283382) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 127008828350631) (lf 7231799293808627335180) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1433759) (lf 3449251) (lf 7674737344151785357360) (lf 1433759)) (node (lf 4228243495) (lf 774704905331245084) (lf 4228243495) (lf 4228243495)) (node (lf 1712209) (lf 1026937269984591944) (lf 1712209) (lf 1712209)) (node (lf 7449927727) (lf 7305766414088694906892) (lf 7449927727) (lf 7449927727))) (node (node (lf 819742003734659206) (lf 1116978478555529244) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015642841255) (lf 126455380754476) (lf 105015642841255) (lf 105015642841255)) (node (lf 12765570287955625001034) (lf 909811794976522266) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 1153058410315186360) (lf 7674728321559367811092) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 4228112411) (lf 4832362507) (lf 4228112411) (lf 4228112411)) (node (lf 5033746499) (lf 15033303136) (lf 5033746499) (lf 5033746499)) (node (lf 17248821471) (lf 882796790993436680) (lf 17248821471) (lf 17248821471)) (node (lf 3375389) (lf 7231844337501482516506) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1138699) (lf 3490133) (lf 8191291207615796346916) (lf 1138699)) (node (lf 1035927981061849222) (lf 112155286896664) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 51132727140365) (lf 954865381221597242) (lf 51132727140365) (lf 51132727140365)) (node (lf 62129454243913) (lf 8559982881516640485388) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 11879456909) (lf 3441023) (lf 936857586492899398) (lf 11879456909)) (node (lf 62126769446957) (lf 8412553052910864777244) (lf 62126769446957) (lf 62126769446957)) (node (lf 114912791199888) (lf 8043735291414593568844) (lf 114912791199888) (lf 114912791199888)) (node (lf 13577312605488510795824) (lf 8191291194421656813580) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 85232590957989897410068490) (lf 14227767307) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34638576050203) (lf 112162668904506) (lf 34638576050203) (lf 34638576050203)) (node (lf 6241869909) (lf 792710503452475400) (lf 6241869909) (lf 6241869909)) (node (lf 3162371) (lf 7305604289999667413014) (lf 3162371) (lf 3162371))) (node (node (lf 1318945) (lf 981896874993221643) (lf 1318945) (lf 1318945)) (node (lf 55531042054213) (lf 8412553061706957799468) (lf 55531042054213) (lf 55531042054213)) (node (lf 1876195) (lf 114361557975048) (lf 1876195) (lf 1876195)) (node (lf 3227943) (lf 8191147086930162090010) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1204357) (lf 3359035) (lf 828759099197227040) (lf 1204357)) (node (lf 1008894837821505680) (lf 136348502523990) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 56630151028807) (lf 1026915279752052780) (lf 56630151028807) (lf 56630151028807)) (node (lf 128108474179749) (lf 1044946171204288520) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 6346382602072256233604) (lf 3375461) (lf 8191246172719034187814) (lf 6346382602072256233604)) (node (lf 26941055082509) (lf 1035953265466703896) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886822541) (lf 112155286896704) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906463915) (lf 8191102043237306908684) (lf 15906463915) (lf 15906463915))) (node (node (lf 14161207443) (lf 4832034827) (lf 8560181070686570725444) (lf 14161207443)) (node (lf 12550824099) (lf 918820091662532636) (lf 12550824099) (lf 12550824099)) (node (lf 12544308434414017740820) (lf 8486484175180238897236) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 958549) (lf 6493974571253223391252) (lf 958549) (lf 958549))) (node (node (lf 18143888187405) (lf 94562295316491) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564735) (lf 15033172040) (lf 1564735) (lf 1564735)) (node (lf 53332690034775) (lf 1071938082556772360) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195149) (lf 8560081966206000955414) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2483101701) (lf 3195205) (lf 7305793446681575456800) (lf 2483101701)) (node (lf 15235080355) (lf 954848888546885656) (lf 15235080355) (lf 15235080355)) (node (lf 44535120453641) (lf 9150422830154240180278) (lf 44535120453641) (lf 44535120453641)) (node (lf 108203214782563847118798918) (lf 7305577262904345001996) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 81605370723245044590002182) (lf 3408241) (lf 8560181056392919564330) (lf 81605370723245044590002182)) (node (lf 1062946280693907620) (lf 10469900316) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 7449731143) (lf 136347495612480) (lf 7449731143) (lf 7449731143)) (node (lf 7315497005) (lf 7674638245168773726220) (lf 7315497005) (lf 7315497005))) (node (node (lf 14295408773) (lf 774704900767711243) (lf 8781695136252470034526) (lf 14295408773)) (node (lf 11437512784544503578662) (lf 1008892085954936860) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12618104422856248672326) (lf 81371712356360) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2039929) (lf 7453277320681902964756) (lf 2039929) (lf 2039929))) (node (node (lf 121506572181645) (lf 981884780365135883) (lf 121506572181645) (lf 121506572181645)) (node (lf 105015575691422) (lf 126458065109076) (lf 105015575691422) (lf 105015575691422)) (node (lf 123160269275294) (lf 882793492458504200) (lf 123160269275294) (lf 123160269275294)) (node (lf 3211543) (lf 7453376400973216923670) (lf 3211543) (lf 3211543)))) (node (node (node (lf 188423) (lf 3375437) (lf 8560054952304818077732) (lf 188423)) (node (lf 1368103) (lf 94562295316504) (lf 1368103) (lf 1368103)) (node (lf 13893214411) (lf 100063074910262) (lf 13893214411) (lf 13893214411)) (node (lf 135805189808295) (lf 8781325796003048243212) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1187857) (lf 3187075) (lf 8560289146082511536176) (lf 1187857)) (node (lf 11879702695) (lf 7527091322972686172188) (lf 11879702695) (lf 11879702695)) (node (lf 62127843418185) (lf 123151745466440) (lf 62127843418185) (lf 62127843418185)) (node (lf 131407076245678) (lf 8781505939988143390732) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 819742003734659206) (lf 12214255627) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 135802505322663) (lf 12214337590) (lf 135802505322663) (lf 135802505322663)) (node (lf 12765570287405265141786) (lf 101166881873968) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 1711431637323710524) (lf 7674737328758622568468) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 6375858207) (lf 9060401216) (lf 6375858207) (lf 6375858207)) (node (lf 13624713411) (lf 15435956326) (lf 13624713411) (lf 13624713411)) (node (lf 15101305041) (lf 792726996127137800) (lf 15101305041) (lf 15101305041)) (node (lf 3490077) (lf 828753601236353050) (lf 3490077) (lf 3490077)))) (node (node (node (lf 614411) (lf 3490135) (lf 855785095410728998) (lf 614411)) (node (lf 90067113590792198824411146) (lf 123151745351704) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 100344827939107644646129676) (lf 1035930175722225722) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 66527500738633) (lf 828750301761896460) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 14027202705) (lf 9059893259) (lf 936859785516154954) (lf 14027202705)) (node (lf 11216124835161333678096) (lf 918820090991345692) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1728595) (lf 9150539935839179931724) (lf 1728595) (lf 1728595)) (node (lf 974947) (lf 5682272796012252938260) (lf 974947) (lf 974947))) (node (node (lf 102814874558611) (lf 14630871130) (lf 102814874558611) (lf 102814874558611)) (node (lf 11584834533905444192282) (lf 125356808634426) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 6510321741) (lf 909804095508938760) (lf 6510321741) (lf 6510321741)) (node (lf 3252619) (lf 7305631311597431685142) (lf 3252619) (lf 3252619))) (node (node (lf 35736342732825) (lf 1026932871938015243) (lf 35736342732825) (lf 35736342732825)) (node (lf 97926681079912863791333380) (lf 954857684640202796) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15504007363) (lf 882809985133166600) (lf 15504007363) (lf 15504007363)) (node (lf 3162411) (lf 7453340374375221149722) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 548869) (lf 3457325) (lf 7674737332057157451802) (lf 548869)) (node (lf 53330676293657) (lf 981901273039798283) (lf 53330676293657) (lf 53330676293657)) (node (lf 117111747289221) (lf 954857684640268332) (lf 117111747289221) (lf 117111747289221)) (node (lf 57731139018789) (lf 891820483057057800) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1155085) (lf 3490139) (lf 999900283486847014) (lf 1155085)) (node (lf 11611234467) (lf 981896874993221656) (lf 11611234467) (lf 11611234467)) (node (lf 121509793849541) (lf 918836584336949306) (lf 121509793849541) (lf 121509793849541)) (node (lf 13282196226605860044872) (lf 8191075021639542636556) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 3422724115) (lf 85771235328024) (lf 7453367415764194721854) (lf 3422724115)) (node (lf 11879694480) (lf 1026906483658850332) (lf 11879694480) (lf 11879694480)) (node (lf 5839151171) (lf 981896876469731404) (lf 5839151171) (lf 5839151171)) (node (lf 679987) (lf 8191029990041315360788) (lf 679987) (lf 679987))) (node (node (lf 6862900449933387776138) (lf 15435874315) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 104466155454634) (lf 14227767360) (lf 104466155454634) (lf 104466155454634)) (node (lf 15101305051) (lf 720657306387382280) (lf 15101305051) (lf 15101305051)) (node (lf 3482023) (lf 6493992586751244533782) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597575) (lf 3522875) (lf 855785095008075808) (lf 1597575)) (node (lf 2885984291) (lf 1026943867054456843) (lf 2885984291) (lf 2885984291)) (node (lf 98531217821735768159698950) (lf 8486529189186280128556) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1062975421309026468) (lf 1071984262045827080) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 139275) (lf 3457383) (lf 7010555475006696325162) (lf 139275)) (node (lf 90673421238059478307602444) (lf 94568469331996) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8707854107422429315212) (lf 125351037042752) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 130857723248842) (lf 7305676342096147333132) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 46731190542357) (lf 9060401176) (lf 8191264204709729747014) (lf 46731190542357)) (node (lf 12416491669) (lf 918820093407363100) (lf 12416491669) (lf 12416491669)) (node (lf 117112149942421) (lf 119854284357718) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121147447) (lf 7674566191972782178324) (lf 8121147447) (lf 8121147447))) (node (node (lf 85837127663781805736280084) (lf 94563771711499) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4362592303) (lf 116561923440716) (lf 4362592303) (lf 4362592303)) (node (lf 6510338079) (lf 936831191234035720) (lf 6510338079) (lf 6510338079)) (node (lf 3162383) (lf 999900282413105174) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2483200005) (lf 3227975) (lf 8191246169420499304480) (lf 2483200005)) (node (lf 1315075282931302404) (lf 524312) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 57729796874249) (lf 981884780365217846) (lf 57729796874249) (lf 57729796874249)) (node (lf 135805726957799) (lf 8781316788803793485836) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1695889) (lf 3391859) (lf 7305766433879904206896) (lf 1695889)) (node (lf 3288719403) (lf 774704902646890524) (lf 3288719403) (lf 3288719403)) (node (lf 16040730831) (lf 1117012562409111616) (lf 16040730831) (lf 16040730831)) (node (lf 15906676909) (lf 891813890684928012) (lf 15906676909) (lf 15906676909))) (node (node (lf 30238650343447) (lf 918820090991050763) (lf 30238650343447) (lf 30238650343447)) (node (lf 101717107957911) (lf 11543248940) (lf 101717107957911) (lf 101717107957911)) (node (lf 16644833492) (lf 891789699885613068) (lf 16644833492) (lf 16644833492)) (node (lf 141303956299961) (lf 936849887495585812) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 990879889489035404) (lf 918836587893719098) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1441187619047702560) (lf 917590) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 53332555735073) (lf 1044923081459761160) (lf 53332555735073) (lf 53332555735073)) (node (lf 3490073) (lf 8191291199919214952470) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1630343) (lf 3211601) (lf 936849888569327652) (lf 1630343)) (node (lf 10847144912192639614982) (lf 102258876825624) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14698504387) (lf 1026920777310191670) (lf 14698504387) (lf 14698504387)) (node (lf 9076870068535266164902) (lf 828747003226963980) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 2214731785) (lf 3441021) (lf 1044939579503476798) (lf 2214731785)) (node (lf 16040452267) (lf 837755296893321244) (lf 16040452267) (lf 16040452267)) (node (lf 101553901283135817486237712) (lf 1035947767908483144) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 62129856716849) (lf 8191246158425383026700) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1261025489527668744) (lf 524299) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 9076653869361651925142) (lf 123157516910646) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 999920078253867210) (lf 909831586185822270) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 7986733119) (lf 8191291198819703324692) (lf 7986733119) (lf 7986733119))) (node (node (lf 10671579287) (lf 7516717067) (lf 10671579287) (lf 10671579287)) (node (lf 15235342531) (lf 819749695013699628) (lf 15235342531) (lf 15235342531)) (node (lf 17248821409) (lf 882802288551657480) (lf 17248821409) (lf 17248821409)) (node (lf 3277089) (lf 7674611231267590848538) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 548875) (lf 3244337) (lf 8781587012478017601562) (lf 548875)) (node (lf 87046201075363972919787536) (lf 119855827861590) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 954875284410613892) (lf 94565516771372) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 107598678076771388835266596) (lf 1044942872669356040) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 81000834017446539126980612) (lf 3318163) (lf 7305766428382346068006) (lf 81000834017446539126980612)) (node (lf 6862972516324592599178) (lf 116555749425176) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 130305886871693) (lf 918836586081779770) (lf 130305886871693) (lf 130305886871693)) (node (lf 15638249700) (lf 7231862344203410636812) (lf 15638249700) (lf 15638249700))) (node (node (lf 5570224147) (lf 94560952975371) (lf 7453376422963449479230) (lf 5570224147)) (node (lf 1499315) (lf 954848888547246108) (lf 1499315) (lf 1499315)) (node (lf 14295916691) (lf 8486529206778466173004) (lf 14295916691) (lf 14295916691)) (node (lf 2023603) (lf 7010456383720266088468) (lf 2023603) (lf 2023603))) (node (node (lf 8043618172539877081226) (lf 1138800) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 855786745484361882) (lf 15435874368) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101305045) (lf 101165002031112) (lf 15101305045) (lf 15101305045)) (node (lf 3178761) (lf 7231871356900223533078) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335443) (lf 3375425) (lf 999900283084193824) (lf 1335443)) (node (lf 3422904355) (lf 1117018060974129252) (lf 3422904355) (lf 3422904355)) (node (lf 126457193447558) (lf 7527109351664846848054) (lf 126457193447558) (lf 126457193447558)) (node (lf 61029942616103) (lf 6051198665889813790732) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 90119) (lf 3342697) (lf 1044936280029069354) (lf 90119)) (node (lf 130303739125925) (lf 10469572636) (lf 130303739125925) (lf 130303739125925)) (node (lf 5436465223) (lf 954875276826345536) (lf 5436465223) (lf 5436465223)) (node (lf 130857051963562) (lf 8560054939110678544396) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 10182981046451145187332) (lf 125353386082328) (lf 8560289158177139441734) (lf 10182981046451145187332)) (node (lf 11946721428) (lf 954848890426392604) (lf 11946721428) (lf 11946721428)) (node (lf 121510330671253) (lf 1117019159478976598) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986798679) (lf 7305649324896429572116) (lf 7986798679) (lf 7986798679))) (node (node (lf 88521223397517) (lf 1026915279751708683) (lf 88521223397517) (lf 88521223397517)) (node (lf 96111964126363120197550110) (lf 125358016593996) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 105784551419033653416149022) (lf 101165404733448) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3293455) (lf 8191210135125922136086) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11074117765) (lf 3457353) (lf 8781587015776552484896) (lf 11074117765)) (node (lf 125905692565667) (lf 704536) (lf 125905692565667) (lf 125905692565667)) (node (lf 12101532530700077006856) (lf 1116992771199598646) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 128108608413863) (lf 6493929530858903093260) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1302663) (lf 3375481) (lf 7674728336952530599984) (lf 1302663)) (node (lf 3154468903) (lf 8043555121041219354652) (lf 3154468903) (lf 3154468903)) (node (lf 14966972615) (lf 981896874993221704) (lf 14966972615) (lf 14966972615)) (node (lf 62129856897071) (lf 1044936278015803404) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 84023517438318590189256710) (lf 1008892084880637963) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 101717107859607) (lf 11543429164) (lf 101717107859607) (lf 101717107859607)) (node (lf 1794139) (lf 882787998188994582) (lf 1794139) (lf 1794139)) (node (lf 141303956185273) (lf 8560145015501272629268) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 4228128799) (lf 1026922976333217803) (lf 4228128799) (lf 4228128799)) (node (lf 1597507) (lf 126458467762266) (lf 1597507) (lf 1597507)) (node (lf 15101321437) (lf 891802890870751240) (lf 15101321437) (lf 15101321437)) (node (lf 3277083) (lf 6125039693076896153626) (lf 3277083) (lf 3277083)))) (node (node (node (lf 79791760533807327459983364) (lf 3391829) (lf 7674728330355460833316) (lf 79791760533807327459983364)) (node (lf 127005875364007) (lf 981886979388424216) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535388921869) (lf 1026920778115612726) (lf 44535388921869) (lf 44535388921869)) (node (lf 66527500755045) (lf 7453178237092054122508) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 5436088337) (lf 3359103) (lf 936856486981271620) (lf 5436088337)) (node (lf 1450033) (lf 837755298369716252) (lf 1450033) (lf 1450033)) (node (lf 123709085556881) (lf 1117018059967332424) (lf 123709085556881) (lf 123709085556881)) (node (lf 13577312605488510992464) (lf 8191264172823892541452) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 85231410240267290920763402) (lf 589835) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16711622839) (lf 136351656640566) (lf 16711622839) (lf 16711622839)) (node (lf 999919527894007962) (lf 720652908340805640) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 210014640521278) (lf 5903651740395191353366) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 14966579351) (lf 954875276826345483) (lf 14966579351) (lf 14966579351)) (node (lf 42336097181763) (lf 837764092986343468) (lf 42336097181763) (lf 42336097181763)) (node (lf 6913040483) (lf 104465953177608) (lf 6913040483) (lf 6913040483)) (node (lf 3309861) (lf 828759098794573850) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408183) (lf 7231871362397781671968) (lf 77978150488493595035746308)) (node (lf 88521290514576) (lf 125351037157387) (lf 88521290514576) (lf 88521290514576)) (node (lf 1026937276964839556) (lf 8486421102795223040044) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 125909316706469) (lf 1044943972181000200) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 95118293049477) (lf 3490145) (lf 8560172046994641551398) (lf 95118293049477)) (node (lf 26941055131661) (lf 1026940568519524376) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510062301325) (lf 981886980865081402) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040960227) (lf 828753600296828940) (lf 16040960227) (lf 16040960227))) (node (node (lf 14161191059) (lf 9060220952) (lf 8560289153779092930622) (lf 14161191059)) (node (lf 12550856883) (lf 1035913683047874588) (lf 12550856883) (lf 12550856883)) (node (lf 1744981) (lf 1026937269984608340) (lf 1744981) (lf 1744981)) (node (lf 135255098540210) (lf 6051252713483388846100) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 33537319477275) (lf 819749693805658123) (lf 33537319477275) (lf 33537319477275)) (node (lf 4362575917) (lf 14227767368) (lf 4362575917) (lf 4362575917)) (node (lf 14832803997) (lf 936830091722391560) (lf 14832803997) (lf 14832803997)) (node (lf 3293449) (lf 7305676347593705472022) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1089541) (lf 3506497) (lf 7453340377673756033056) (lf 1089541)) (node (lf 15235063971) (lf 85766202163224) (lf 15235063971) (lf 15235063971)) (node (lf 57729259987013) (lf 8412553067204515938358) (lf 57729259987013) (lf 57729259987013)) (node (lf 56631493189671) (lf 828743704692031500) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 385055) (lf 3309935) (lf 7305793452179133595690) (lf 385055)) (node (lf 130304007577741) (lf 123155772080156) (lf 130304007577741) (lf 130304007577741)) (node (lf 6375989323) (lf 981901273039798336) (lf 6375989323) (lf 6375989323)) (node (lf 7584194605) (lf 7231916387398939181068) (lf 7584194605) (lf 7584194605))) (node (node (lf 10537312389) (lf 136348502523928) (lf 8781695125257353756746) (lf 10537312389)) (node (lf 34638307581975) (lf 981870488190664732) (lf 34638307581975) (lf 34638307581975)) (node (lf 65427317907527) (lf 1035947768579670106) (lf 65427317907527) (lf 65427317907527)) (node (lf 16712130743) (lf 7305658332095684329492) (lf 16712130743) (lf 16712130743))) (node (node (lf 88521223348365) (lf 100064618414134) (lf 88521223348365) (lf 88521223348365)) (node (lf 105015844192430) (lf 119860995244116) (lf 105015844192430) (lf 105015844192430)) (node (lf 1008928926708908190) (lf 747685501624123400) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3227925) (lf 7674728322658879438870) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13221798021) (lf 3244363) (lf 7305658340891777351716) (lf 13221798021)) (node (lf 125905692565637) (lf 15435874328) (lf 125905692565637) (lf 125905692565637)) (node (lf 12175256455500821782538) (lf 1008906378532159542) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 135805726941383) (lf 7305586270103599759372) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1695903) (lf 3473785) (lf 8560181059691454447664) (lf 1695903)) (node (lf 7449468967) (lf 6863008536317934354460) (lf 7449468967) (lf 7449468967)) (node (lf 53331750412361) (lf 116555749425224) (lf 53331750412361) (lf 53331750412361)) (node (lf 13503521126143398363182) (lf 7453340366678639755276) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 86871553228934) (lf 11543085067) (lf 86871553228934) (lf 86871553228934)) (node (lf 105015642841239) (lf 11543642156) (lf 105015642841239) (lf 105015642841239)) (node (lf 12765570287955625000986) (lf 909815093511405600) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 893021) (lf 8191237155624174780436) (lf 893021) (lf 893021))) (node (node (lf 6375596059) (lf 112159246352448) (lf 6375596059) (lf 6375596059)) (node (lf 5570617411) (lf 126459138850916) (lf 5570617411) (lf 5570617411)) (node (lf 15101321377) (lf 891803990382395400) (lf 15101321377) (lf 15101321377)) (node (lf 3391773) (lf 7305631313796454940698) (lf 3391773) (lf 3391773)))) (node (node (node (lf 106507) (lf 3539285) (lf 828755801064947750) (lf 106507)) (node (lf 1035927981531652230) (lf 116553870278680) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 59928820162573) (lf 102260353269818) (lf 59928820162573) (lf 59928820162573)) (node (lf 66527500755017) (lf 8781343810401557757964) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 14026940557) (lf 3473791) (lf 999907981276201030) (lf 14026940557)) (node (lf 11215908654132681342992) (lf 8486340029205837201436) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1008921229322190992) (lf 8265096220299510841420) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 13577312604388730732592) (lf 8781587004781436207116) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 87421711769747) (lf 1106006) (lf 87421711769747) (lf 87421711769747)) (node (lf 11584834534455804051498) (lf 116560715481146) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 6241869901) (lf 101164465094664) (lf 6241869901) (lf 6241869901)) (node (lf 3187075) (lf 8191048005539336503318) (lf 3187075) (lf 3187075))) (node (node (lf 35736342749213) (lf 981896878281670732) (lf 35736342749213) (lf 35736342749213)) (node (lf 55531042086981) (lf 837764096207568940) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369789635) (lf 122058139484168) (lf 15369789635) (lf 15369789635)) (node (lf 3260711) (lf 909828290133966874) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1335429) (lf 3391803) (lf 7231916398394055458848) (lf 1335429)) (node (lf 123156108132496) (lf 1008926169741606923) (lf 123156108132496) (lf 123156108132496)) (node (lf 56630687899719) (lf 8486484153190006341676) (lf 56630687899719) (lf 56630687899719)) (node (lf 130307497435301) (lf 999913472794427400) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 7526974222789667537028) (lf 3391845) (lf 8560181054193896308774) (lf 7526974222789667537028)) (node (lf 33538393350157) (lf 125351842578456) (lf 33538393350157) (lf 33538393350157)) (node (lf 8707854109071898132676) (lf 116553870278720) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040878283) (lf 8560036924712169029644) (lf 16040878283) (lf 16040878283))) (node (node (lf 12013756563) (lf 112159246352408) (lf 8191291225207982391364) (lf 12013756563)) (node (lf 12550824083) (lf 8043699236229295472668) (lf 12550824083) (lf 12550824083)) (node (lf 12544308438262509764628) (lf 981901274516242516) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2023543) (lf 828750302298767380) (lf 2023543) (lf 2023543))) (node (node (lf 33537319477269) (lf 918828891043889196) (lf 33537319477269) (lf 33537319477269)) (node (lf 35738356244535) (lf 15301640264) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510338139) (lf 720658405899026440) (lf 6510338139) (lf 6510338139)) (node (lf 3244301) (lf 855785094336987158) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630585349) (lf 3227973) (lf 7674728328156437577760) (lf 4630585349)) (node (lf 12013887651) (lf 1026906483658555416) (lf 12013887651) (lf 12013887651)) (node (lf 57729259986953) (lf 100060390490166) (lf 57729259986953) (lf 57729259986953)) (node (lf 108203214782563847118798886) (lf 7453151215494289850380) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1187979) (lf 3457393) (lf 855785096081817648) (lf 1187979)) (node (lf 1062946280693907596) (lf 136349911810076) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7449862223) (lf 1008926169741606976) (lf 7449862223) (lf 7449862223)) (node (lf 1941733) (lf 8191147079233580695564) (lf 1941733) (lf 1941733))) (node (node (lf 954848892909928580) (lf 819740897712504843) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11437512784544503578646) (lf 8486529180390187106332) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12618104422856248672278) (lf 108859503460360) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1693419988264583272) (lf 7674638249566820237332) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 720662262378037388) (lf 1008906378532012043) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 860289795624386718) (lf 14227996756) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 122610177917086) (lf 891800691847462920) (lf 122610177917086) (lf 122610177917086)) (node (lf 3227927) (lf 7674737329858134196246) (lf 3227927) (lf 3227927)))) (node (node (node (lf 319495) (lf 3391821) (lf 7010555471708161441828) (lf 319495)) (node (lf 56628540137507) (lf 837769590141796376) (lf 56628540137507) (lf 56628540137507)) (node (lf 120410282221763) (lf 1116992771199664182) (lf 120410282221763) (lf 120410282221763)) (node (lf 9076870068535266394310) (lf 5903651734897633214476) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1140957193) (lf 3219847) (lf 882809992917844030) (lf 1140957193)) (node (lf 12819243183) (lf 7822239228152575868956) (lf 12819243183) (lf 12819243183)) (node (lf 62128917192781) (lf 125351037157448) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856946257) (lf 7305793435686459179020) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 18143619768341) (lf 12214951990) (lf 18143619768341) (lf 18143619768341)) (node (lf 135802505322647) (lf 12214403126) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610245066955) (lf 1044931878425788464) (lf 122610245066955) (lf 122610245066955)) (node (lf 2105581) (lf 8191246162823429537812) (lf 2105581) (lf 2105581))) (node (node (lf 10805829787) (lf 5771886603) (lf 10805829787) (lf 10805829787)) (node (lf 14161584323) (lf 136354877866086) (lf 14161584323) (lf 14161584323)) (node (lf 15101304993) (lf 101166478606344) (lf 15101304993) (lf 15101304993)) (node (lf 3522845) (lf 7305658335394219212826) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1155211) (lf 3359067) (lf 882806693175001126) (lf 1155211)) (node (lf 10994466657705893576714) (lf 125351037042712) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 100344827939109294114897932) (lf 102262098100282) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 66528037642313) (lf 7010483400919983849484) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 936845490254913676) (lf 1105931) (lf 999913478834339920) (lf 936845490254913676)) (node (lf 97318457409680) (lf 954848888547180572) (lf 97318457409680) (lf 97318457409680)) (node (lf 5839167571) (lf 1035940071327055948) (lf 5839167571) (lf 5839167571)) (node (lf 974931) (lf 828744804740546580) (lf 974931) (lf 974931))) (node (node (lf 120407060603027) (lf 15033491552) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015911276715) (lf 12483166266) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510321693) (lf 936825693675814920) (lf 6510321693) (lf 6510321693)) (node (lf 3318163) (lf 7674566193072293806102) (lf 3318163) (lf 3318163))) (node (node (lf 53328528777241) (lf 112159246647372) (lf 53328528777241) (lf 53328528777241)) (node (lf 117111747289283) (lf 1026915279751872556) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504007331) (lf 891817184522125320) (lf 15504007331) (lf 15504007331)) (node (lf 3195179) (lf 7674701303260138422298) (lf 3195179) (lf 3195179)))))))
set_option maxRecDepth 524288 in
private def p40512 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ce02d8072a55300f403652a782c6039c164920aa54b171450952a380b600fc222806ea5430f0c17e51ef81aa033c8f7529f8b8a13aa905c05b245a223c3fc826300220014905522d80b61e5c3e1922ca447488c134520d817a4834107529d81860354183529b875a270a94cc29105fd484600b80bd24221de2401c88f10054a5e03181ef02ad20fe466883e909b20b442647f18fe202f294ac7a90179484e1ba80bd242605ba8c2c0bd09d646143d352938076016c073819300de1ed63da8128a52349c41e6528fa49a082290cc23124314a3602d80df011601bc945c7930f3d4a26085814c84fb0dd413e52878ae614142ce8556a4d70194935528583d24a0e16f83baa50301ec13e52678e32499a93fc39107460f1293ec8f3103f239440f527b80b6039c0e68209029a489c3f2527990d620b43d2527790061e8e44787a2a4eb0b74183527381ea0acc17f523b80fe03d4159923aa4e3234c419477f8efe21aa937c245065d49b616e82708e831d043ae88d111ca238a3a1c7190e851e263c48874a4d70b748f7526989f6172a933c7210e81478e479888191ca220240ed25b103a23c48f148d391aa234a3d7c7af01794996092832aa4c721f444c88f8a35b1c6439087438e8614042ba88d10a3621be472886e8ffb1ff48d682f6a3b30f148ec881ca4c31cac2d1876ea4bf07a41df525d8cde45c292dc30d075a0de28f9c0f323e51ed63da88df0f21496626380daa4af134c2dd415580c607b40aa525584fe1ffe05e92110ffd494e46e87fca4a31a54330524f845218e413547f5919a1fd2926c7e50f2723343c9524180be4902925c1630411492602e80bd244a054a923c8f11039491607d85e5043d490e06b83be901b1ffc40682f8a48300ec036479d91be1e728fbd1f705f148fe477876ea2eb1c648f088ef8eba45d4477523da2ba227291dc04f013948c603d805f045248c413f87f32473237c3ff5223a4461fd290fc05f24611fc63d388dd0f351e0e426877f817a1e0c3d847778fe21fe43bb877f0f1e212c90f52378f5602f23bec0bd0f4e1eac3bb877d0f1e211c90fd21f00e148d64668846a4671fe4447884aa46308a4132522f87aa14e4213522d80da000c0a642fb85f602f2406c8df101948ae04292298982036a910d2210179489e46687bea44b1efc911c8cd0f5548863d691a502990bee3d782fb10271dfc409521f800e108a8f9c07f036e47ca3ddc8dd0f75487602e803d01ce058c90dc06d23eb02f48fa878ea4330ba4032834904e11f3e45a87cea40f481c3f8521783a6053290ac8dd0fe11f2e46f87ca9087237442152138f96484646f87a8a41f1f84105520da3ea1f820c5c08103151f063e088b50fed482e0a6806d24131eec903c8dd0f1d4816104812924071f8c900c8df0f6947fe3bf87f882ab0d2c0aa51fd81ea0c0a8fdc7f9017a1dfc3d7418f8102063a8fcc22904c5063e08c818ea3ef02f440591f591ba1e9a8f9c04d013947c603282e923df08c413851ed80ca0ba41188272a3d723dc45fc6f10f0f1e1c45f51e98e421db48af873ea2c702040c743b98e42458a1dbc3b901aa0eda40dc0d707751e2e3c5881aa3cf08ec11e87168f131e2446c51e58afe07fc2e551e3905e0f1a3c6c8cf0f1a23bc8f0c7210edd1e16469878510660f128efc30f0655477644b8789106e0f1a8edd19b006947663c6882ea3af08cc027825aa3ab1cb43b751d3905e20564788814a3a31c643a151cf8b161d928e6c14b067d232646487088fb31f64438c8d510e121fe43f88f10fa91f1e3c487c6a397221c44c8824a39323c443f51c78f0a206419f51c590da21e64788878a387166404982150385470639991bf829614fa8dec2e5051d46ee2ca86c5080a127a8dcc6c10b16118c24f48958ed61bbc47788f1117513ee46988d5112913c627880c709f546de39683a5067946d638e84ff0a3146ce00e8031081d46c62c8821a8bc30f8c2f051af8ee21a528d6c8dd101546ae06180c70b7546a606380d7043110ae033842aa34f21248d2c8b50f81468e321864d0e2d46861888328a33f03340698034a33b1acc38d861111431d7445088d511cd466e11a82370e2d466603384c90855465e3a9854ca32b134c06d4515822e14528c9c591094946460f285b6a31f12b4274518d822204fa110c5910951086e11080c30435462e3648764a3130c1c06a821ca30f03e4183518591ba21928c1c2e10db9178604284c908d117662f485e10ec917462ec85d10ec945fe04283dd22fd16e6261842d80ce0f6c21645b58b72035c2da518183ca176c26285baa2ff12042608468a2fb130c215517b8eba0f1447188e5106145e612c8251006945de2cc8764a2eb23c4470517384720a3a8b8c7190e82182c8b7c8d1113f239444f42a1854245b63ae8807118223a28b5c6c90b221d928b4c65b2289459e08b81210381459638c87210cca19a433586cb22c71d048b0c76d22bf233c8aec8f111dd456e38c87250e8545660908188a2af1c4438686650cbe0bac13851558e321c9c3a15153a2a60e441cc8af8a2a72c2c1ca8c7ea2a30e641cd8c02a29f2c2c1cb8ad4a29b14342878034a2971adc17a86f6a2930c341cf914787220dda8a2c23905c609e28a1c5730b3a450628285548893136c224513f85ea1adc150473f8e321cfa224c41f0891) (ReplayFast.packedGroup 6 0x1eca9b5c53902a5483e44c920ea5832264960536985da1b729b3c7e104194d96188838ca6c70a440505361a4a609fa9afc26305020ccc99c535d86964d6e0f6815aa6b318ac219535786e605ba9aac79300e14d4e268842ca6a30f44211534f893202829a6c6c305794d2e176934989a2036a9a3c1e3042d2036163880d04fd4d1617683baa6871b043b2534182360caa99fc6c522ed4cf630e84128e1321f4384533b8f76485a99cc37307694cde3cf87b702514cd63c98072a64f03dc24a80a0a6130f6c20952ff900609fa3fec07b0526089c3fe52e98eba4b6641c83c6a5a70f841ef8716a59b013c15c849d01414b260eb8898a58f01b49049216a5870bb41de52b78fda091a953c8e7112e1722950c28110024a7e3fa8262a527058c90b528d8ea61a4a1b5c1b7264d0d8e1b1870f06d5493e1349233a466108a3d5c0650f551ff616387fc8fe301dc3f848c780be231a911c05f244548c603e92c8a45f0b249614783896a1e0a3bbc0610eed48760e6921c84fb01ec13e51fb81d64b628d8c4b1253d462616592a0a2a301f4974514f85aa4b4a89fc061249d23c625b922e91db041494948eb80ee4a32474c5992361239607c918891c7073498448df80ce4bfa46ec1cd256d23560e692a6919b12bc96348c980ee4b32460c2cf246101c602d807080db016c036406f80b601ba306c71b0c19183e38d860e82df01e40b7426380be098a047c077011d09fe03d827e82e301e40b8417580f205d2211c0610845022e03b808a88ab01f422a442180c21082213c061084d1096030842482e701e40b9426780be099a135c05f04d5099602f826484d3017c134415380ba054a0a7c05d029d054602e8150829b01740a6445380fa114a22bc07d08ad023603b808c8a3b1c7428e451f8e3a147a28dc71d0a350a0603d828088b301f422c45198e3a146245cd151229d22de1cb913e8c231c6c30846098e361822305c71b0c1522d646a88c890f7235443d481991aa2062458c8e511c5217e472885e900b239440247d791ca1f5a3bdc8cd0ef522ae46688aa8fdb23343f647b7919a1eda44cc8dd23f51dd646e877490a72374458483b91ba214a41cc83b1071209e41d88268fbf20ec3ef48979132225a443c899110d21f644c887c90eb226443a48639132218a428c89910a11f7644c87dc914f2304453486191822182427c8c1109d228e46088a28f0323c43c0482d905a22e2457c82d115d2246416889090d720b44354841905a2102447c88f116d22b644788ac8fdf223c3f7488d916a22323f3c8b50fcd1de646f8778907b237c41e47eb91be1faa3aec8ed0eb9239e475875c91c7238c3ae48e191c21d72465c8e90eb92316473875c8e13232c3844781918a1c2200bc781002d1dee3bd80168ef31de400b47758eea005a947c0e700b64a3a8fcc05f23f1485e085805d242d4cc60e59330a5db130c976526d80ca49b28dec083237945f6033917c88d3021423440a580fe0292050c07f014145a6032916884e30194138427980ca09e213ac06504e909ce032827284ef019413b428f81060a3a8b9c08322e50576031815c813f01fc04f409d80fe0272051c07f0145055e0318156a2b302048ac4189810206220c3c081030d0636040818c885f019c217443180ce10c28ccc3e32331451603291448ffb1ff413f53338d8a1d92947d28f00d94cc603c8105032605ba997c60100694cb6088815980c60562995c49509e9201e4608806a48303a4920532983c2056e031815aa64f03cc10b5325859603b41e182f6a647031436e53218d92127a944c1d500be0cdc944531f8bca086a98ec5df2637179c3b2531983ca175c10c53178bae086a219c06708654c562eb931383ca16f2988c0c70b794c3e36182be9057223c415530d986a0e8c623485b905a216a3e4c8dd0f914c2e03b80e3053a010c04553098206057c0a65307810207ac97e530583c2036a3ffc23104b51e9e3ff8280817b02f437387a711ba202c17e53038cea2252980c5e504311eb63d680bca5ff03f426180daa5fb03f497dc4c501b51fc63f8808ea5f32b5c1d28ae6a5630b8418347bf82521ee645a87b88f57016c05e805b0f5623343df92b102994bde37384e6a5eb2d1c1d18b44a5e701ec92452f190861e3a3c1c05b00fa1e0c96252ef8f962112976c0650c9e10c2975c46b09e91ea605e88550f514ba61ea8458a447488c05e51f9859e47e2973c0fd25c54b96422885591be2152971c08305b6036a970c5a309d54b7e02d80bd0f4e23743c78071000a231a912c0bd244a053a423c0bd0f4e1eac46e88cd0f1e211c037800708414b7605e87a70f562374466878f108e10840038070a5b7019416e80daa5b3110c27252d383aa01e496952d791e61daa96ac33724154b4e08592d1866e4922967c0c7060d4b3601c808ea5971e4c40052c981d212d495652c5895a016c1ea92c4a58f016c962c43d08454b0e07484bb0c624ab295ed2bd01794b0643284e6a57f1fc404552bd8f561e4c03852bb81ae030c95cc5e509f11ec63d880bca56f016c0b1814ea56b030c959c0d506054ac61998270a30b17148c252af8f2621a2956c43f0efb016c3be527b82c649ea8fdc7a70179231e8fd82648ff3239446387088f471e8c3fc4b5b87462d6a619c3a518654aa602d92a8901f1e4c40752ab81ce)) (q (ReplayFast.packedGroup 6 0x1d0638c87409e1f3c3c0ce8e68aa63064c0ca8e38aa5f0b8c11c8272aa5b11143038b9eaa5748240a6552985ba547aa93c05101412eee5dd8ba707e62e5aa92c6fd0e0614f2a91c23f04821c5aa90c07b058e1ebaa8fc23104e5547625a83d5084e4b9422c551b81f20bfaa8cc4b907aa18e4213551782164892a8ac07d096e2262a89c2d503ba48da123c225048d54461ab815caa1f03d415580a0aa1b07a4a85c383030d5426394876caa0f03e4a82c1e301b5540e2c884890ec9540607c94ff83ca036aa7ec4d1086153ee26184f4a9f30b6c15494f784660a3aa6dc1e329b553d633e867919e152be35994aea9e719e4308916f0e7d53c602b939ea9df11bc2368e3aa9db0e5c17a917aa9d71bc4a74c78711ad505ea0b8420a9cf478c2ab54e58d5e1b0423454e390b6005aa14c0fb01e639021a0c4af087a50a4212433b86761c041a054e1807211bc04654df8aa6114a93bc297011649dc94054dd83a6042c0b754db85be0ed2a6cc2df0779535e95784e6a9ab225c47354d381060b9406d54d18bc2533e36086a8a99b040c0858e2aa9971264a4c54c9823e458aa63c7790f21489602e9224a5974b2c94054c584524a02a61c057006953062fe94bf8e721c5aa5ec2c7044e0a4c13f54bb897a18b421154b98dce0bf2a5bc1e702320572a5ac4cf08615276264949c86130e0c8de42b7856e03d405043018612031418054b38b32026c0e354b1a2ba1daa576caed073231d2a57c5ef0c1552b627f851aa94f13fca5354ab8b9652a644b88f8a94f498428d887111e952960898186a90b1ae4a4254a385ca0ef2a40c3912901528626986dca93f03dc27b549d87c610ca20bd4930a3d10362068021082d526e46587870ded526607b80a0a92f014424583dd081d52563898626a92721d447354918ee21d92a47c59f291b15cc2e5548b83024d92a44c86f113e18243818518a90f1604a42c3f708f915762d5855ca907142c298548187460deaa3fc255065d51f6188832ea8f71b2c3b55479861e0cb2a3bc4050c4d51d6188947385120e32a38c5f50d4d51be1ce8388a8db162c2318566a8d716340c08568a8d317e401a45598b3e1562a33c50111065196438851aa8c71c848e8546185ca0eea23dc4df0d6a11eaa2fc1390a6151762fc85f7006951162bf9444a8b7142c2b3543d8aea50f2a2cd271078d515e10a821301b551564699154a8a704ec19742a385ea0a8aa28c2890d51513e443855aa89b0a241c3544b851251261888386a88f01f403b84df08f5511603c80770732510e10181a8a883234c8e8543f861a0eb41be543d8a02156a92fc2e50706497aa1dc05f109648d48ff9439a46e0034132543780fa12e444c543580fe03cc06d54338b1615b2a18c3db08553dde028809e9ee73dcc0e994309ee73ddc7b981db20013dde0ec81d503ba3dda10ec0fb043950c60eb81d51f5d50be3ce88449d7b03ac06f80e91d7950b61ea843f2857108ca14d2f100e14bee0f280fb25f5509e02e853911e2469c0a954258f761e6aa11c19d01150ebe16583c3075d508601f80e9088a01c2a0fc5fb0d4d507616583c30f5e20ac1d7541b8b26071aa0cc03f0872108ca0bd2f100dd50562c385910312007404f541383ce04640c354118d92129aa07c6e30c5a1b5a45ac11f0622061a2f8c3c3039e4a3a281c1d9066e053214ac2cf0452016c03d803b2482040c3c787910eea4854929920123f2487c13f82810e620cd419b85f1052a0de409688210a0622d2a06c61d0821502e08981df035a061aa04c25b06260caaa03c0e5008a11cc04753978d7e4e5aa02c187031604842b3480d8526089c40654038a5a1522950c2cf04520dd419b92a0a803078410f53ff8bc61d921a3c159068e45f29fec1ed02ad4fee0f885bca7f303f4181532f8c064cba9fbc5d30caf13142de46518ca2195c38b53f580fe07129f9c5970ec94fc60889296868f0d1c1a993ef87ce0f9438b45d9a3e606dc15b85d88f4f01ec16887a70f6200544268420a42701ec16892128f4f01ec16883750f4d481e90382648bb3176410d53ed8bca13c29f5c2df27b94fa6969840ea7cf130c219534f856e4d3a9f2c59d04154f8e11292a927c3481c13153df861e0ca29eec0fd060d4f6e2678432a7b3065410453d78f1e4f562588898a7a7018c0f680daa7a300e403653cf8072110c239806f279b4a2c04653cb83de05729e4c6c10d594f1e3609176a78b17d4310535f859e08a403d805f246e1ebc3fa880326bd4f0e1708302a60b018c98253c19002489c94453bf81aa085a9dec2df230d4eee1699236843b176c10e53b98b2a1d929dbc37503aa05ba9dac3bb077a4ece18b838ca5fb0b7c0f892fca32b07c48ca53b1827e045419453af8dba4eb62fd86aca7570f4421053a98d860b029d3c82d0ff54e960ab93a3806210aa9d0c20b011a1e743f1539fa5a6104a9cec4d326d14e6e164862f27331b9436b519585da46529cbc5f50d594e563db879ea72717ec332539183da4e3e0888156a71b4934105538b87b64e26267842aa6db4db4094538788e602329c2cee30c623bc29c1c75306e14e061908716a6ff18749bec7530d294dee06280c30775125e15c8764837b03dc0de8497013d4de692388e0a6ef18ac349537587b6103a9b9c03308214dc68cd825aa6df001c210536d8f76) (q (ReplayFast.packedGroup 6 0x18dcb2243399a7a0ee219ac63905ae48dc91a842700260f641eb924906720cd4b22c73f0f02233ab21c5c12c29590621b8e0aac7f17cc311563d804600648bb813eac77214446c56398c721b7471156378d2a1a4c2f986268ef3034406086950d8e0c0a0a1c2c900b24a543d795d10ef247fc31d8637021a043c13187810286233c39f8936ac6b428c81f563390aa1fcab18c2d525a9199e27c8f688cc7199c3858662ac5f3e840b19028ac5b43d4b15c43921dd4cf6013801926795886832803d25520894b104fd7807202343cf8e838f2601b24b2c19d12c939b67368fd703363a0a736c19d032639b2b14c7bb0299589e0b1903cac4b1d9436289feac4718643b24f7d80ce018c7be81611e4958863c887eb0495587e47f8898ac3b1c843b5561b88c61a9ab0cc5630b75585e364809b0951585648d854aac270e8c8f055df87aa114aa8bc1d32a2d4e56067802322ee06226d5c91b0a9935b66b68d871ad606546c24d6d9ada35bc0cd8daa9adb06740c98d6c9f97033c060821f2421259604693950255256eb058df292372424aef891b0ea6256c4b280cf0182087c7e5820712fd3f2e0318f79029625da4f5c0671be610ec6fc49b780ce366c21d8d92923724247e5891b13d6052c4db4f818af6172a4f5cfcb13d5246e7e580cf0182087c48d80d3019e018c7c05609802a0014a154f818b7a3e027e5c0cf1f96034c2de9608ac23019c0318da908763692b07c0671b8e10ec6df560d88863eca4dbd5df136d57ee03395fb087a110c7a855fb80ce36466c984351b21484603195fa8287051c0a19210ac1710f422190eaa85f50bc046560980ce581c89784471c29581e21e843b1c4958163638764ac074aa43c782611131577e39b836f2bbd50661e89418ac03203c17c55ff82c624227e5d5f71f9557ee77f95fb1b1e018cafec15f1b4157ee0318dbb1dff57ec0b181651dfd57ee78f81611ef157e613587c102a525468bb8950abef034c06785bcabeb162c9a1513d82c23e92898c163205d3f2eafa890901a603043a990a31f9613e470f4fcb80ce3f2c0b19051208e10fc4b64fcb80ce018c7e58fc11f0210fc48d50a582c2058c79450a3819e030410f509da262428c84e862d214944c689e912f0c5e44c289ec6310c7244f2afad5d721fd57ce1e289ed907223ea4e9c58d0302070248dc9ed1236081c4e955f182c6059478255efa07e111482655edabb6104a499c9332bb624baaf5c0d101820c1aaf4c2a905fd579e2c68764abcb019c0318fa31be6058c81555e39266246c20f8926abc31b1c12a94950651577e0328063061e0da2aeec0631f4a37d40b1902cabb7019c03295d98be61992aebc0d3018213e2aeac795109210f4210800700dd574e35186a50cbd0ebe0e783aeaba30b2446347778eee0992ae7d1d3078d573638887150485572e18b8388ab93079c0ab55c78b1a071aae2c2252b870b5c13255c189ca4d569aa8868ab7f20fc42b55bd89a210caaddc64f2a3d56e606b80c7043d56de36c85fb0cbd56d624595b387ba11a2ad8c04305a6089c14c877b100209faad7c2cd01c648daad6c56122c556ae8f38270a4ef0dd414b95ab02de000c0089276ab571f443e788030f4209f4002808aab5302748bb80a0ab4f154c0ba5277858e49daad2c1d30216054aad1c05d03b61eba1f5c3eb0e2d568606080bf07ba015401a559f8ac61782acec2cf04d5566e0d994a4ab3307640a95553aaa61b5aacbd45924cd21c64388832ab2b515cac6559380ca09cc01580daab23234444f860890ff21fc0d4558f8e461cfaac6c5930bd5562e0f194d2a94f15eca53558587365612ac4c463094d561e43188a4ab0b1af4044847f9196218423f55838ec21d7c22e84a4ab030c5409a832eaaff15cc2cf8554aafb1b2404d82bea75b021404193acaaf7049419855799ba641fc21c9080a40f481c0385577a15e3b3c14b90c4aaeb160c09394acaae7188c3898328aae31374377556f810a02042c6856aaadb55b472d846d1ca955b623784711f6d55ae06680bf09f155a606680c9010a020438685bd0add559e38a832aaacb53542e55563a2ba1db2ab0c599094954fe06680cb010a020c3af953eaabf1b74357555d8d961db2aadc8b12ab323449335557810a020c9cb554180fe020c786c6c72a8139267868f2106ea3922aaac07f0102165c09d81c4aaa7223c3d754418e320eb41dc4e4980fe02047248f20a0bf51044624eb585320a4c75a4f1b819a032404280810b7a15aa746ce8d052e417a786c0831e1a554c0ca819b1e35554e786807f010638cc0c98e78aaa32314aa7c8d328c54736280851a9e17021404085891e151cce39991cc9edf00a400d813e9e17142c2b64efd8ec6070a724cf0b066e3bf47b7819d1c9155360a0833e9f9f190438b4f0b80fe02047e78f0b033a3982aa5c8cb2a931e1c37748bf917e232aaa3c8cb11461822786c07f010602047318fd1033a3c32aa2c2bf2a87032c05f8306a85b12d4a16554184aa0b02a9fd3af0d5554f6477876c8deb232c3c386f4aa631c4c19751c78cf2263a790c07f01023c3e7908f0e8f171c9c3c54f21aa623c840cd8e7e9fa7471c47a4f0f9e1e3f4aa9dc6b511cd1e2e19f91d10f16236aa9cc2290ee954de2cf8556aa6b1e2428d5533805203240ae5465a8ca2312a49d4930a31) (ReplayFast.packedGroup 6 0x14d60338df32bca14d481549e980ce1d842948e23141e27a47a24e238a521d844f48d8e941f1d8c01380190a52103c3b0858b272a121c248804b00c610f47d290fd1ff214e42a98a0e9c37034406783bc9bc703a41648899244a1e3c001806c92ef14e44bb4dd18a72373e50c867f143936ce11488c69b0b0b3c90f422d81a603041164d3f84f6452269ec1d925a928be3c6926693d3009c00c8d84934b16442074635853a47da20ec2c9044a0a743f8808f083a1e7c3fa8264877328644ee82f5134908b624984f48097585402585dd021f178c06980c1268613d2086c52d021d012e1dc9615045a043431a804b1c3e37dc71284350ea6500c706404b845a58541dc810d0c6a173c2ea804b086a009c00c89e91e6637c2087c10f2c7927a63b2810f1c1e25563a981458d7e1a52087c52d1ead012eb0a85d50b9e1d9408683b9045a58546fa86351c421d4c6cc810d077208b4b0a8df50c6a3884379852d1c160f440318da700ca376406080590032043c2a7813b064e027c6e88d7f0096089403b81451c36158c6d986990d3a042c71195b11bc5051603b83d100b212d4238891f13e2114c0a294e2913b386c2388d7e8ff30604ae546f38ea6152231ac027003210ec21b8e0b1c3e14b42078f570baa58f2086c3b92c2a08b403380270032384c70a85d5021a11047998e06821b04341dc8067021e3852283c5752399043e06980cf0b7d04361dc80671be6385c3a996151c2a175c6df80ef00c636940e680651bae34fc02c8a2f0a0e2874390926711a2233c8ae876f0ed60b5419b84b3249248dc008810d021e1fd43fc863504d5141e1dc806700c636940328dd7045a37ccb0a8e150bae36fc0e680ef1c2e1d4c37985490a0e27a40fe813b12a9141e1dc806700c636940328dd7045a37ccb0a8e150bae36fc0e680ef1c2e1d4c37985490a5a381c392873f119e457443c853d0a0e019c0328dd7113a0b5c3b5489d80ce018c6d28145045a019c70a8a2f01de1dac259889c945f019c03e80791c22158c6d8489d80ce018c6d281cd00ca375c6f98059246e0c9c6e7804b044a1dea379c05911fa24dc493872524ce233c8ae88790ede1dac29e82d5066e12cc284922087735854116964300ce019403183b90886111421c86f30a86163c292889d2252426c7df85d7208a039c0b181cd126e249c392873f119e4574b18876e913b019c03185d30bca178c7e0904702c624dc49387250e7e233c43c853d0a0a24a42b3876501a6030424184f48de710e422183ed01a6030403380630de6174c2f285dd0bc63f04823816312461d941fa84f50d8a24ba379c06700c6008c00c962d22523efc2eb813f208a0c9c0c880e702c6073469e90708a6b009c00c84130c0a039c0338065087a111c87c9081267a58821dcd6152c8608b451785d50ba6019c013801907723cccb0590ee877308b4b0a9643145e174c2eb85d51e2a173c44e8f5f0a8614b44938765126e1c6439288fd01ce019c032806300b21ac47b291191f6e424c21f841f083614d439f88d7119e1e1c11583b905ae0b2437989349ecb1ac4392843d088e1cfc46888cf113e21e4a9286090d7e24ba7afc0e700ce018c0118019027e0c9c0c887651eae3d9421e8fb31ebe41b27b2c0e700c63edc8378f5f839a34f27abc0270032104c362840e9e2b019c01380191e6635a681e843d207d28be0338027003235a478a843d145e3ca4799c52d1b0b104c6c2840e9e53447c2f29040945f179c2f18a2e9e2b019c01380192236411c2968413081e179c6c2c6c52c7935a644e806700c6008c00c80e71ad2446c87b8fc10a5a073409f8327032234f48394d6981ce2274032806300b210f421f8d850bba178c78a85430a5a249c47e89371f7235a48789095083e106c39285350e7e233c11583b905aa0b24793d10b27d6434278ac0d30182363489190f10ea61d94783c4f51b331b1434a4d8d804e00642099333081d361607380630046006488f8fc7227214b40e6933d027e41d40c88d3da71a4aa244ec06700c6009c0118019113a14b4209840f027e1b148bb85e70bc6175451781631f8210f47e34a2fa09610f4823489d80ce018c44e843d22363ecc2eb9626913b227488f8fb70bae058c81f489d8ba617947dc816320811e0639f94b1119d18ee1939636845b585411680671b263d7c0318f030bae0ce6aff8f24845b034c060822d087a10fc19c8f691ed618de2e984f88673590c4bf822d087210fc21e80630672174c7a387530bae3c9c07395f11a9a019479c8f4700c63c1402c892711fa24dc20f85350a76106c39f88cf04560ee416b82d523d10ce60318f671e0e3d5c2f285dd0bc63ca485280e707b211ac249848106723d9478a84b507aa4e542a7856708a6148c42b933d0f264aa479943d981a6030427a433981ce11ac24a8e43032a3f5a116cd992c2a01946c580631b06363c06980590bae361c0e685d31b2e57ec4db84af087610d407787530672107c29a853b045a0f5c1dc807700fa01e46b58d951b0a158cada43d780ca362c06880c105920c1c6c643b9839a1ebc8ff83b8845b363c3a980651b1634f4112822d0456362444e88cf0c3a183439f8a2e877309ac1998370845708b41158780867301946c580631b0634f402c8901143a0cd419c82d5066e48dc92492350026043408784270c76)))) (q (q (ReplayFast.packedGroup 6 0x164c09f8d829293012c08681430eca178c6c385391291361e0318da3143310d46d34a15887659024a4c10d0286012c48b87650bc6360c3a884bb03a228744ee8a190e42474433f88d70f0e28544a482209b0757ec6cb49498e32277448080d10182016449381fd040a252419a9617036647a418283b9229e36b250aca190cfe1c64480804b0976074402c89f109ba1ad449386ef040a0cd2333c75f0ec6199c2f54a03804600643a987710a86366c7078a03027e0fd41f88593142a4ccc4f8453380c6368c21a84371b4e14cc6d449178286043403380651bae374c6ea8435086e37646ed85338bba178c3a986670ec9050e48b81430a6625562f185dd0ec914ceaeb8143922e14cc22284430286043403390f51eba44ac19389549a9f0cdc46a4d4d82c626de9c6806c92ab1d4cb1b4917922e14cc221810d01a60304033962d0d8213d248bc533088a110c0a1806700c625547e1912b141e57fc824466781a603047834537853a023a299c143021a012c033806321d63d447d981db0a66446407584b1088e44743a985370cce40f42ef85e70eca26dc033806521221de486682c9122e4ddc13249b780ce01948488225064e41b248bc06700ca424416480590fea47fc91b952100ee42dc76f82b123e5199e03390eb223a1d4c88c80631f66058c49b95eb122e24d486686e7078647a229bc0672232111c88e85358ea6152a299c0d3018213e4033810d0286018c7d985e52bfe40f21ebc67f1269092e2f986208457213c49b88d724cd050e086806700c610e421e822b07ae092cb1681431f41092e21e843900960434031824b12ee3eda125c3d70bc6092c2c8843f0872043429987650872043421f83d70bca08ac0b190430ea63664125453380c63eec3a98d990ec90f5e115843d0872043403183d702c6575c7db43d7abae58d2115c10d087210f421f804b049608ac19cc539124d08ae25d80d3018201940318fa11f6e353c7c78fbb0ea623f449b84f9126a499c2c885e50bc6235c4678f7b0f0e039c0e895e30c56249c29b853304561d9435895d10ded092e0868439087a034c0608063049613d47db424b92ee012a0a1c1630bca40a2086c04b01a6030403180270032092c086840f0a5a050c19c843d087e3c247b4853909e6179449381631e550ce60138019081e14b406980c100c6360c4db8d9b0a72365c27985431b9d050e29a87530cd6009c00c810d081e14b4025824b0976034c060806500c601640a1843d09ea3c1479c8d4d03b614e44f88901143a249c50c926700d61ad446b83352a91050e00c8027021a103c296824b0096018c6c1853913e2034c06084f5143213746cb410d8a6a04340a1425f83b61072086c52d0219050e025824b0672097c2c883d70286199c21f8e231ed1199e23584bb00ca01646cb8d8b1b3612043188d9511e20f5442284e390aa11520a1c04b049614d419c825f07ae14e41f6866b0ea6050c227884f11ae499c50e41438a6a1d4c025824b0672097c1eb853903b612ec03295eb09c6199c24a848b1e72353479f8f6300fa0f540a1466780ca01647208e311c6a12042f28e3f1c5a01f40b18de289c712ec23583d703b61d4caf584e30902179406f803903b6019402c86950d26187431586671212058c78c841d1e2d199e02c8f1d1e7a3cb40b188f125e24aa2271c6671e7d0f5e2c880631c463c1212fc3390496012c031825f0a72575c782425f8672012c12584bb0a6a019403183d7087e138c3a995d71e0a3ce46a681db1b0e39042458f6307aa57ac79f807d02870b24074843f00b2378c91b8069246a050c213801104be49226c3d5d708d6199caf58f3e8ccf037c01c80651e72016400c8025059210743f88f310522187412d44e381a6030433343d781a6030427c8d968673012c12584bb0a6a10f421d8d9b067210141eb85c1232d0f5e78a861d1b1210141eb80631b06076c235805909c61dfc07280ef1ad6361c24d91970bce58923bfc77f09d1138e2718d9c9e2b01dc03e8d6b091636526cec0651b1608941eb80631b06076c46380d301a218ac36686dd1b390ce6125843d0a6a10ec9be8d9a849714d402580cf0182019c78a8f5f1eba092c2e085c5043e3c92125c0671b26111c7b08f3b0ea6018c78181db096203ac0328f3700b20ce47b292370fda1a54302861d1e5e00f4112824a8673019c6c980631e060ce42a780671b26111c7b08f3b0ea6018c78181db096203ac2cd80591eb648dc3d887f5112216bc2a4854b0b1e148c2f385672a06019c6c984471ec2018c78180651e6e009c00c8909281a052c797822504c53d6e0608067003201dc03e80791c7a3d6c78981af0916027a79dc06500ce3cdc16495eb1e753d96069806700ee01f471e95b51eb53d7e29a8027003214b4207810d821a1d442a44f458d9a18f2799c6cd074a542278ad5d70bba388a4f4c7650ea2153229ac53513d2034c06084f91c4708b49ff4a0f8bca575a29ac0670a6a14b46c78f45087a3d1a29ac04b00ca018c02c85350976283c7a38df51f4a421421f81db0a72440499e8e2320ce5774816803d01ce01b43c788430f76054446e800b0026580c2134a0f809614d44f4859b087a27ac6c78e23141e17ac3a68548941f3d5c50787648a6b019c7a28df321ea111c87c85351c47009c00c840f021a179c507c74d0a99) (q (ReplayFast.packedGroup 6 0x39c0b28143052a57ac26b80b7017207340e78fa31f223efc7cc8443088e16849208fb31f861e3c3c887950f321d4c90a92010fd61f9c43582111292145c0958011020e098c3c589369293018c03380651f22009c00c933d081e104c7c4846b0c0a089427482f50491135e086804b02ca019c03280631292426c7df90d524820b2447f84d692930434025816501ce00ec4db85a18b82280a26bc1cd02060594073803b00b21e3c3c887950f76226490087e711ba04ac10585170b8216846d5429582860434025816501ce033c060806700ca018c0118019032206740c9829521363efc7729007039a02740c3829106e6135c91d82ab20e242ec9548225059e4b2a26bc023019e061c1b9806300ce3efc032909b21aa360c92092d50f1e4444929950d298a42ea14ac04b033a0644086816501ce019c060806500c6016400c844312920a547c88e571f66027c04e848b052257ac7de8f991b0601f425692410f1e1e5c44c881303ee0bda14ac0230322033c025810d0886111c4a481870312067403380c100ca006414a8e992122427c04f809d2bd6122c24e907b213201f425684d713fe0e0c82b908f0596487226bcd890eca57ac06980cf057a4cf430e8523235e16f42b34295839a012c0c88023021a110c4a48193033a0594073806709ae351caf58eb91b064b5476a950d052a3a9a6c4c0270032162c6bdc529081d135e086804b2bd6135c6c180c10032027c0e6844302ca039c033848b219a235496a83331c36441226bcd830182006404f809d0d92033c01181890b1607340c3816501ce019c3b28d891af612c426b84ad09b2449c2ea8a289b1301ec03e90b907064b548874d8380ce008c16482d5059e431ca8690a89af707340b280e70076016490d49658f1e01b24a4c193032205940738067018201940318059003239b47ef8f752006027c0e6848b200a57ac03e84ad1fe2490416491f48287034c060814309f1240e94592408287050c333c5dd1291050e086804b02ca0494a0d8903019e06440118067009604340a18e6d0312161c0ce8ec727fe08b476f84451dd2174c3a98666828706440608019013e16444a4410d80ce012c0318da50206050c4b28dbf02be07340a792270fca04346c18e130bba36240708d7a9b1317742e0806700c636940e6815f041606746bdc9491af5360e2e0806700c636940e6810302be053c91387e50f8a224406780c100460064077820b032206740c98d7b1b62027c04e8189282a1b242a787650baa385425885ae94071714b0a49a5833a26924ffc0c100320ab404e49a581c202324b2d0a300ce018c6d2810301a217942eb8e131c2a24044b2806700c636940ed84b100ca375c06880cf059203c49248333066e0ef46ff4965a30e37a249ac0cf0182085a491c7b70f9908ae01380190b1e26920a1c0670456384c086804b00c636940818df3004e00640a1814b02be05246df85df0bce175c70a89230eca24d436486c708221a541ec4935896201940338dd701a203044b289ff059224d24ffc9ff00ca019c6eb80d100b200943d692370f9e1fd48fc8de1051e0dcc34e869b1c223864ad387691b620e0c6ff49ff80ce01ec03e8de10d3a38424b2c0d10182019c078893585fe37a2491c5e70bbe1d4c2a189648287019c115810d1be6012c09289230b1e150c49b872513fe175470a89350b56050c49483ed290527fe033822b1c261d94360891f09ba24d2491c54912461d4c3b8859112cb36341ec4933833a4e82115c10d00ce018c6d2804b0bca36fc0af822b00ce385c6f98965126e1d2c49a86750cf624ca491c92300ce009c00c891f081e0fc4703496580ce0f5c70b422b80ce04342f2822b1b7d113602080e112c908ae335804b00ce018c6d2815f09aa37cc3a9822b0899245e310844b8e2214c2086c10d0095050e33f873f2c76112a086c06700c6369406780c10a96246caeb8e13021a087c6df410d82be1714495404b81a6030402584f90286043403389171be637c421a8df4922f04340a183d9009614d23f8c0670c7736f46e184351b7d0f66033810f1c0e384c2208e16821f285470784351c41012e0a1810d00960344067806700c601642e08917021e0f646c4863b1c0e36fc6d28d930bca4c6c0ed8e1306d612c46bd8077008a039423991871bd20b243bf87f10dce0a5c70c869b1bc118ee6c480630c76368c6de85390bca4c6c50a8a03028a383a31dc63b0bca10dc6e387530bc636244ebc7650b36199a31dc3d1086a12ec06980d1019e01646c18d871b86076c29c836b1afe461c6f5863b109a109c31596388c7701dc16480e30f610f660878143021a019c6f98df11b7610d42f28df4821f245c0a1810d0096019c0e8810f1be637c425d843507a237d42ee83d90c7625246bb463b8f4a034c0608059004601dc07080450f620b5416784f51bde377c235808d03220654a868dae87b3019c6f980631b4214e425d80d301a22134213862b0c721b746fd410f8286043402580671b120f647038d931b16385c31d81f50b36043c0338d7b1c0e17ac709875f08e60c9c25495eb13fe275c1618de905ea267a31dc75303ea166c4a485eb0ebe18ea4a4c5e312921d926c5c0670882043c709494981a6030424c84f487b304340a1804b0b3607d46c489490ebe17ac36083d89b13008c00c85dd0b1e) (ReplayFast.packedGroup 6 0x97e025815f079601ac01380191256097c3a58543083b57b4af1425f8096057c49589370a920846108806b00ce019449384052bc614e429d892f0cc619f43658780842301ac0338065004e00642078543124e578c49b85390a76198c365876b22be4742023c0411265005e025801702be242200bc06b087a0f2c00b90a30a6a583a00bc25f00d610ec21e83cb009608ac00b85e7008e10746c0849d042110763a98765066b186434a40478bce08ac035843b087a009c00c8411008e121c6c040478182006405086c70421005e11584af087a03040328027003236dcb078d6f2bd636e407882c9002e104405086050c3218741488db50eca011c11285d5049237143f785391202568a00bc43d1ade122c0328db72c1e1d4c26a86952376005a12fc06b087a135402583cb0082039412f833509ae150c446960f1b8211bc20e91bb0d2910760328db700b2009c00c8411123e18746da841d2bd636e2446c529004e00642f385d7111a1044b11843b087a3874b03846f0a7227c2446c08709aa1b048c944d7a14610f401380192c1e1d4c26b84110c32223226bc4d5237626aa19ac04b00d60f2c12f8529066a135c4cf84050eca1d4485189ab887a1a54b07499f866a28a2446c019004e1044043960f0c3a57ac6da82c31b720a744d584db133d135e013801909120ee635f8410866b012c03583cb04be039403b843b095e10f4069806500b2009c2e085430772583c6ed8d410bae581c0ed8539143a0cd47138d8d08d2153c35185af1bca223416787ac8773012c03583cb04be14a41dc85e71b1a121e01384d68773012c03583cb04be009c2948087087a006424384110c3218743b285d52bd60ee46e2448784be10148d79502883b08941648537083a1e7c0a3929e87730b0c6dc85390771097e0728041010e10f40328059004e00642078f5708d6362c24389e91b264cf46c68db71b6a540c2ea95eb1b8a097c6dc4d93887a3d5c01380871b160064207848713d2583c6c6c5e72a05362e7ab80270032103c26a80cf0182362c8c985990a9a08643a9960e9b17009c00c840f1eae12926c4c78524cd005e0138019081e11ac257810300b23704b07807d07aa4cf46da8047044a005c42d84549b0753542e64d7b8ba6153c2db4a2980d628a44f885392c2928a626d84dd145134f62b1818893d7174c2de49dd839a03b491249b78666497a49ac0d127b91fb60e681030fda489c3f2820b033a4f7475b44d98b82073407380d10182006426c87ed244e46943f2879504164aa40c8809d060e125c83047ed8286140c793441b839a039c081924105921e3c3c987bb242a237420f841b287116a62ea87648797012c0928909242201ac03183cb1b4210f4507913c8797012c0928909242201ac06780c102c216a41e585391bee1f462eb821e8b53012c0928909242201ac6f88435141e37d226bc0192c4610421e5c909009605840929211141e37d4abd89090096058426b8d7700ee16a40328dd3024a48440fa806b019e030402c8027003212bc21d89eb01ca187499e841108d63f2c10b85d70a8606446fb89dd143a02340ed92670f36236c44c883905920b541e544d79212012c0929211019e030426b45a99212012c0b081252422033c06080410092011c6bb8df11b9a135e26b92cd0eca179c10f44d981a6030499544d7804e006424d8d7a852b120427a414383b6043629c814e80d7034c0608067021a050c03582952c16135a14ac10d00ce01ac0a180d301820a5487c844709af4ae487a42958096018c033806b1f46040c0868161028600ec50790f501d6135c3c787b325520a5483244d780d6043403180671f46050c50790f501d613642eb90f703b612c42f385df0b52430426b87648b53019c032908100b20b24b0f44d9821a01ac033804b0286018c7d18161141e43d4075806521020164afb90f703b612c4af590c105924904b0f878e852b4cf428b812c80d726dc025810d02860a5401d8067024a018c50785a926fe24240b0806b1f7e3e647c48d3d1f5a1f4472b893509b206bc0828f748fa3018c033806502c23e4401d80c100b201dc14e87d103224c641238fc10fda12c4a8947d1853a351c3cf87ed048d1366031806700ca3e441648a0f1f7e030402c8019126a06bc6c18f750fa21f3c03c81d510261eb426c84ad05f23ef4148848b0141360e031806701a200940c881af1eea07549db816f1f2e0dcc14782b1042134f6031806700ca3e449bf8f89044a0b2406780c1004e006469e82170666064413187f30f3a351c72b82110c3212742084d47853a022a69ec0d1019e24a6a3e83b48b530a5406880cf0182019c03280591a8e058408188fd1a7a428c10b85d70322360c223909b21aa44a416480e92482076c3c7920b0f761f2444c8333029e16a41da8171125206048034d8382c2019c0328059213e44ac86b912f059203ac92081db27ad34f66a3806700ca360c84f912b21ae444c16480eb1a79360e0338065088e426c86a9111059203a469e4d4780ce018c7df84471f8526de086804b0286283c4db8a0382c224224ffc2f5072e0f324dbc06700c658347df49499292110c222912a92934464223911c89af0344060802700320c1436486c708210a56068918684234c748514143809604340a181251efa24220a1c04b021a00ec033806500c6))) (q (ReplayFast.packedGroup 6 0x17bc33686b32a8d3c66a338f0684971a241254f178e521b343b54f158e6a197a783c5012afd3c168ae92609dcb16ac8724edf81e24b0275cc1270e853ade27d92668f1b1e348e84eb5a4c252a47c04e8d87ea46d272dc42b0cd1395e02b84a89cab51648aa4e238812095c3134e1d91a6499a70dc6cd2a11386620484a89b07080c6c14e118d661d72706c72122e137ee16d83069bcb234439f4a7383fe29ca6f0d27d0ed935360738d4c9bbf03acae04ddb859649da6ecc5852b09375e02b940c9bab0754909404b8cde012a023c0e1008d37463948f449b9f03acaea4dcd9d6a3a326e0c0772b5d36e607894b89b6f017ca89434181d60d026dac1db284d36c625e940e8f0703ac3c147a389aa1e8a0a2c6c3028936be07c94008a6f010c29b4a15887e28526d6c1d72b4d36ae2c59588848f00f41234da78cde53d26cfc0e5270d367607e94fa9b330b7ca834d958082508a2aec5050ab915662b985589b271ad4a234d8d81ca4f3a13ec2d104f9362e07791b09b0f03b48c44d81896a45426b7c2d3227d23c603088f091db059447648eb807223aa4f4c58d13d125fe2c4897e883b12b420e424983d609226b4c1eb1a79034e07a80d2934b01044d24d478b32585a6a0c1e102ad2c0608c95c895db19b4a574a8f874a4752514c1f1258508760f2821c943b03dc9a748e380ba238a464c0df1191283e35f94708b5307ac2d441bd809a06f2505c2e322e5280e2b9857d13e927c631c877693d306042b549d7830226ae2b487150719267e269899185ce036a3c4c78922b525fe0c0853492ef08c4138495185ba09da423c8470002003ca0b4937846209d249ac6b30c11099eb048266926717d435f8622925f5394354492b82c658c2493c6f729d2499a48fc0e90eed246e904806e92070c441c4490185264c923bbd6090eed23f6114959c911b2bb41c8839515fd213e1c8839516011fc62ba85830b022c7a3f7ca9f151a0fdc54746678cf6199a3f6c739085d1e8e21e89488f031ce42f9865e8ef32e943398ba08d172e7c333c67f17b516ee1fb83f5172916a609095ac8b43089416a82628a7708cc12d45358a1615a2299c1eb294913662ff803489af1c843c0444f87b645f220ec3d308da114a20dc38d077d0f6632495bc879704842b291628493132cb0c415582320552116c6c10c021184353422b807603a4036414585120af2087c2dd04e5034e155806b80a2027202cc6b90c11012e39185ef2b221cfa013c6b922e1006631c95c2802f018c00b806b028a006401390a31b3d009e06980c109f210f403190a31efd00660a28063002e01ac0258065045a00ec21e8165003211ac01395d71f26396caf589a512063e6a013c01901a6030427c846b02ca039c21e806301a6033c0328059021e3e4c24595eb1f8a3e6c03e84b507aa0b24920878f1076226422981d10a9e16ec7e3401982ca039c21f843d0076018c06980c100ca009c00c84f3021e3e4c7e484110c0a1874af58f8b1f36089495487910f3a1fac115824926c6396a19ac599038d08b600b8063028a575c6d385a112fd08ae0ce8d46828b005c035804b028a08ac21c803b0bba174c2f185e50b82018c06980c10eca199c1168f7b1f723954073816503a24bac499422b828a005c1e5806b12aa08b4299414580c6005c1e5806b021e05146d396110ea60cd4025806b0796005c087814500c6369cb088753045604943b291af06e20f5e30e8211861e0cba0a2c06b002e043c03183cb0096049401d843d087e3f240a28f7f2be224220a2c75300c601947c9822b004e00649bf85e71f160894af58f9b01d20b243b2861908221a2c235849d0c56396c13287a30a6d043e0318d87087210f47db401780d6019c00b810f087210f40a283d707b235a42eb82111e510f661eb83cb00d6043c21c843d087e005c0a291210ea60194849804b02c2016420d8211219e447c3bc85cf0b510f5e035810f009605841eb4145941e034c060814509f10ce62ca8530828b012c087816111fa01ac21c80170206034403280590b82178c2e985dd028a039c1089095083613643f642118096043c0b0833900d5051603280592082405c0ed84bb0a7224d46f1901e821f005c02583cb00d608440af810f089e051426a85e50bc6174c2ee841c828b012c03583cb002e08440af844f0fe2177c2f3876500d6012c108815f002e0f641e5810f0289121e0d7809e883b37146de843713ae1072227c54b021f1d4c08784d5141e107421b8dbc842301ac10883d7890e152a108c017079601ac10889370ea6043c49385d30a72383421b8e248423005c035804b024a019c032873d07ae249caf185490a7214ec2c785310e7e1c3438888cf0cd24574a3d40178096280c1e582110ea619ac00b83ed089e213c46b92671321097e2ba85010a31084600b83cb00d6012c12f821102c214d426b841d0fde22341168dc30a96175c6e88e1e8fdf034c06087ef214613e46e1488d82c214d429487648a6b009c00c8413081e3d5c44685352bb61d2c2a4488d8ea215343f7c5e30bce370a29ac065083a14d43188dd9141e36da29aca0b024e254226bc54312ee246a20ece21141e371a108c06b042210742a18486883b0f2c108874b00d6009c00c841c8423152449b82110a95097e12f85c10a96097c2e0804b02be01ac243c3391235) (q (ReplayFast.packedGroup 6 0x53aaebc3e908d157561b493fd06c93ece2fa8fb29e3315cc78c55d18d9647a2a44c0c3291134be3958d2eab930ba413955c3a21e15b2ae0c1770382078409155178a72545aad8c7192ab556be1c883a3078d435622f849ea19f0dd45224deb9bd6433c21c90d4ab5b45e4ab195ac989f1ce4aa88716987b30f462755ad82620caaad3c3a31859567601d806eaa930f6cab14b5baa922d6c5ae559186d2562608e8716ab0f44bcb039138ab0b10ec2238df2aaff188c38985f70bf20cbcabdc1310069558e1898315006932062018c80aaa30c64aa8532780a24c9a7d9cfb30d51554618d8034aa9f13142795549874a0eb45b8496d802e25b2aa3c2eb04e5458639091609bc7017c6f14c8182765492627cc81075a313aa9bc3a307221dbc93e837aaa4b560419783130069544e09d833089af166c26b550986620cbc1878370aa0f09541615147813655826f0c71506c930ce1d183911bc20dea54ac3a318652a4e1d1914695232a4454a85ab1525211e030884698eb06ec3b24c4398ea0eb46214c3d874a0e8c61e550398f216ac63b54f58b265242a73c115022e1c5aa72c59928211de63bc8ba2a9c716342b34fb38d8609547d954d58746386a7dbc4dd1f6d4ed628985689f6f1ad4a4d4fb385820af404892b0935717d436182890d523ecc0c0858d13560e2c17681f127693ece7d985f50d860a2435680850d52026c2cc8e232afa118416082e1049e0c1c06080f9006a05f40e14fb38bea1b0c14486a90d5a133423483dd04aa189a1e0c3c123d1368e7db8da3087a3ecaa62c1810ad952fe373877e9a5f1ca469754b9818a030c1de54b187b610baa57c67d0cf22e8a8dfc5ab237d52ae39c86609a3f347c2bb8cfa9973140427f8cb8a37f14148df4cd187ee3342a52c3710651528e4f6876ca92721544335489818e16fa477c3a511de386aa3dc5410c720cea668c3f519a151c67d087531f7513b627784ed01b513662fe84d8a8df41bc01a546983020e222abc5ab0aad519e1ff8530a8bf015c20894478066096a931c72b02962a3c801d2630a7d155e46888cf1102457480185568f1b1c843c654438af62edaa1cd2612a9e23d2a13c14b1ef1508e4028830a82b49e427247858cf20bd43c2540f90761e6aa06d53524cd500607886e7059a47da9ffc37106554fd61b891a0a7af106432f48bbaac622ea9bfc36f26fd4f3e1d283c4a7431cac28285ab29ce1dba9cacbad0aee2f2a428c85111494e1ea55876ea6ff04ec1954d278b3e168c6934a918b3e168c548514b85ea452c97883c4a6ef052c7ce53638276071a9a4c06726914d3e0b49286a1d70604875533d824a147a23cc4dd08f14cae17595aaa63721c428f5161a2c24742978c78710694b6608e8158a5af03ec10f92d581ae13da965c2f5170d450e1ce827b2891220e44191428e8704943a146f585ea0e5c37a529f85ea2e22948c39d120549de38c83972ab522fe17a88bea4bb0dbc8ef521f826e484e12c832e9187225c4615211a24e01440e252038a0a16748e051f587da097a8e6c3f119ed46ee1a48386a3630e34a5183888de30bd43785197846219928c4c8b125ad45ce1f891b49e63426ca748f30a27f17cc312513d87e2097a893c1c1038a03cc050511f803e00cc207511d8dfe33da88dc5f3297d446628095369c33166436280991c31443e26585bca1ef43041c350f182ae0d8a82fc71920bd43ae85b838921cb078c0e050d785b647f2868c3890716020c86050c78102020c1c550c1863a0c7c01a50bb81024fd285cc5f9048542de0e081c501e6087a854c12b2406082a852d5f30ed9428e2d5961ca13f53ac933509b8d9a19cc37750998cca198484ac4d10855424e79d83a52be542460b4855aa11f168c8f2507b883e3742441c87b110541d6026809ca0e71aec0254d258b3e3492838c3a524c141be39c85ff0e2d419e388870d20cd41b62b98ab4960b2c0c2b98b04a0cf09b43344d298b5634a2832c713070d415e93491d0a0970fb429850478112510a81fc7192aa1407e14282c0a02f0c5c1d88386a00f161455b50058b12142c02b80530a61400e8f0816928dd3fc61d2917a99f334742bb8cf89fbf0c5c39b87168f0b1e1439f4fd7862e0e3a7e5c6bb11613f1e1fb94889f8703cc04e4fc18a72390a3b5c5a30ed53ef62c088ca8c7b107c33b91d111ae229c31e4fb98bde1c8c92e4fad8c52188c20494689f371ce41b44eb58b463ad27ccc5650e2d3e5e07c93bf05fd33de38e94929657021c0d5460f88fa561c30740a5809e02924ebc58d13ad0fae1f483ea96373e5c67b8b1b0afa2caa67bc57f0b0a33da7cbc5810af6160c5904f93809e027a657ccaf0b0a2bfa7c8c20325d13e3e1d283c69f170bbc15e4f89a91255627c0c513030a15a27bfc6b900953df696c88fa9ef70c5c1d983869eeb0e1c0f48188914322843054ec39dee3b0c3768efa9ed7130427c4a99840607f454c4f67a9521722539ca73160d3d9606b83bc89f7172c27d873e9a4b168c6924f5f8b2a101ca2f4e55873e39527aec3a51ca93d6e1728f5783d20eea7a8c02f22c53d160b481c29e7f4a448e84f3d83ea0494a594f3b8e5a0e943b64f3991f21daa79bc875114938763398f171c3a23d2798c6732b1d3cbe366867323d13cb60f3811903113ca607d84f89e4f1a242f98f149e3b) (ReplayFast.packedGroup 6 0x3eb2b93c70f06515c96362862088971654202844b28ed5afe018851128665afc2b34b0b9616386c5844cbf85560b7c1c681e901b52c16582857f0af232fab91d0d1050a43da86ac3ff0bc64352868c035030a4342b90c3ff08be5042b8fc5f500620a2418f9451272e0e34266818508d15c7614481452e370b0407a809ea9470e8ca5195aeae334684af280532e095c5e1cd857f11611506395814b074a0f142a08832a2df13349b44aeda2de2bb28c8c563232153ce35994f2ae2b12547bb571381f20b0ab88c0eb1b9d5c3e1199688ae1b1c9ca2c40bd81e202f2b85c73906d95c2636197078bf61aa2b82c289051a096ab81d0891f520cdc8734f8b87220e7c8a483c504f63e2ab80c39122f55bfe1b2836903da56440ab4533a86614cc2b356fb8e2e19a48f396faadfb0a141c65373803e4dcab7dc2e906aa09c2b7cc39707895bde1898328adeb1b1c12a963eade71b1c311564b89a6592ab78c46313d13e261f885810d7219f47c456ef89a6132ca0f561783d6585ab75c0e92dd55bb66008e1b18055bae07680f11b855ba62e2820cadcf016c07482c70f59203e40792a8a00713fc39592610b46400ab72c19d0082038404586bd134942a608181cd215156fe2c3859303110ff61e984552b7e0ff2b71c04f29310dde1d6830d06ed3e667cc838cadc31b1431456df8226045c2b456dd8b2e14c244ac66d0d9a1ca444a4de18e1a37827f5c07b00f23faa625cc7d075a312a4f8c4bd13e153a606f8070a3b3130c218487ba2920e7c8ec405987e601622a0c81910f60cfc38385409fab1c742c188b09d0307bc2df4e6b9cd6066c0c98e809cd739ac0ce8fd49e273c4c71e5393a7261b72789cf25032a3c4a6d3cda717b62f843368bde8def53a437b4da79b4e2f643398bd6adb700f403748118fce2042b6cc27704e60d448f356d7805a1042b6ac03901155b4e085817085171b6c14586a8ada3548c14756cf8996158cad956cd83d20e0ca024f619ed210f47b056cb899656ca6a6c1cd1a995b262a78188ad8f548c8de480f901e0bda906c2cb24195b1601c806ead871adc3598c0cad83030c06b84f4ad730074b5c43b98062007436083b886f30c341bc56bf83d6061ab5ec1ef02b55aee03d80791cc502f616680bc8ffb38d471787fd1c655ae60188410a54338e47148e2b1c624a8471956b789660a74a0056b5858e0bf2021c195008602323d2c8410f495ace36194f4ad6308e41718270ad5f03540ae56ada16e5aae0f081c0ad5350ec21196a7801e5a9600a88c6ad470b849679182ad431adc36b566f8d7e59bab4fc75f05795a762319432ad370bac13b560181d25804038548d8b3a5232b4cc4ad09cd5a5e093851ea81b13fca0656958e361d0437e88a0ad2704ec8ef4f8f87323e3ab48c6cd0ce651029bfc30f26fd5a3e2338566a47b386c91e8aecad1b095450b568b872a22c2aadc7190b0a0e64aad568980ae5772a4fc485293d596eb2d9462ad0f018c868811900695a1631c862f21f1247e164891e9fa71cb47e991d4a453077c04080fb24515a0e0ef8186ad031b2418052f781e24bdab3fc1e3077559f60d98188a57b016c95e567ba3ce09d24acc08300fe0aec4ac56798c9e10b2b3bd5e5237959d601d81050326039c0b8963d00dd53461f194d10bf610cab39c4b507aa1082b38c105039605c2120c28f04821a9aa12c1191ad14dae0ed936a91c72694a1288e2acdf17d435445358b1214d2b36c0e900e159ae2fd9450a2631cac7e992609f4f15f445845098206142429f4df79f4e44c46fb50eb8b1a43aab34c4bd044a48cab33c4510d4d59960b59286a49b039c104924d00dd448621c9120a0af15ec82b54e9a9d21cfab31c1631c4d59860b0815f1b8d531ea638070aa6b54d439f433d861a0e7c19e565f862e5132b2ec7170a4a0cbab2dc8d110de46d2832d45105124192a28c6c328a1596632d95469b730b346dc541782be505aa72c09b29c953162c694c49c471b2471154778d8a51da29bc0e30a6d36ae3608daa9b2b03846ca4d938afa364a9dac58d2769580e0888d40a83b017cb0147a783aa1e9a18ec31d070d488602e92208947073ca0e44a189461d8c25052338c7248cc00c5417839a576a6e7c443007e01ba3fbc7f70f2a01b4002826491bb058c6e7843d234a23740098003282d3f2e38d8fcaacaf1c6c45856558aee2312b29c055236604fa8b9c58122e5594602a840eac9f0c54195564d848a1842a2cd4590e7d592e17095008b97080c2bf85caac93167c8ea564780fe021425356458e1a1c3c09156438bee100c3104ddb81c6376ab20c7130e160d9ab1ec7cb0f2134be3908d2eac77196438b4a5f8746297ab1cc1f1077558d639c86649903102c640562da8c2078c0f481c2ac4f045c0e2562583be458ab11c31b22c558860f181beac3f00d40be90d0ab5b0964ad6561d835a57f648181e323613bfe18794c09b1f3bfc6dd95fd1b1d5866201850d0a613d467a8828ea14f37348538ea5053a4162aeec0852bb9585e0f88388ac2b05f409881c497c70e941d18be2ac230e8c1bc560f8cae15aab06c0bf01960bfaaffc0f9043d57ee3869098abef466433153b582fe4ed2af6c0d92bd957ce16d82e10d5157c616d828eabdb031c17f4d9f808a367aaf2c3110655578e0f49162abbb0f7401a55db8206))))) (q (q (q (ReplayFast.packedGroup 6 0x196c71e864b1c8a037401e843f00e21e3c9298341297a38d21a0c0fd1c820d0425784b31c7a196c723434181f238b407e8e4101ba030c3dd8843007a18ac03d972d1c7a0d0446680132f3e02dc16882d31c72391c32986592f4a38a40b18539029a390c1998a28af4b0d6c0ae97a182365622bcfc05b243a226471481cb039e38ac71c835b296d5cb607e8e41018e00f43278e45088e5d7c31582450f1e1e5c90a88ad2f3638c432d864f1c8e391422386e30d0650c4b96579b844e0b3c13256db81fa3904bcf80dd1ad603f472080f91c5a5e6c71880c52db638f4bd08272adb703e47168d6b02c6073403d805b01fa390406e843d11ba14e4b6d8e430f1e1e4c44c978105a638e4bd1d39d1c8d5e8601980c708655e7e25684af2f3b38fca4e8e3caf3701ec0b181cd059e4f8c90e9631066612c42598e391c8628a4723579982c65d8abcbc2c705264ce494057958a725d8abc9c8432eb245a48a28e3d0c56192c212843f1c8946162589184af2307c4b97c6a32e5e16fa1aac3830b5207c417283bf2a5e1ce41aa86550e2d5e3e71b92191c5d5e3631586dcaf1710f4bc4c5d31c815e1e1b997858322061abc1c1cf05962262bc0c07b05a248da973c2c9059e38d49738e32aeff131c4f5577da7de45f2bbdd4292d9712bc2588e3d2d96390aa61d2d329855de603292a900da38bc01b8231007e00d49698e3aaeef0764bbace372ee70d3c71457718232055abb7c119252d5db65808e2aaed7031406386dcae87076c0eb97431c515da671a80f1059a1b9ca9782f9052638ca2d2c5a509d55d9ea148d6b1bae00f4baf5765807a50b2bb1c15d1c515d86118823b065d3f068ca8fc0aebf03ac038575d81e21bb42754dd7887a35aa429d7511c6208c4078885310ca22cc91a888f097a018421e84eb0b4a18aca97951f1c660ba4a908e3903b238a413a8db9869e38da2d2c43d097a233496284251b7238fc2d28dd71c855d6eb589759869238dababc05f0f62231c42d801508b136ce03d8db2aeab38cc92f8e2aaea707240e893f7a7ee390aba8d74d1ad55d3e00a8018ae9b03c416b843d13e11e363c68686ad431b9431782c92e9a0034b50574d8592017caa9415582aa38daba5ce410c560b2490392df095e5d268cc8e3ca40f00040069206ae8f01f425692dead97133c98a4dd7895e5b2c4598853246a219421192f7002a0f442358dd71c755b2e16686e7095e1b5a6ebc2cd0dce12bcb6585631c5607540e98e391c52375c71886392d431b5c9d3d3a704c9375e1ad97449b730f4471d800f079e07ec72282cd0dce03c425780610f621ebc960882d100611ac36b862b0c7238c46eb8e2f297a36c6a978e3283f75d1c6dc862d08760b3425781fb0846212c4478db083f71b9c16680f12e8e0be41cb862d087612bc030800f03f610944259235115a223c43492370d0e5a8497b84eb0752169c2be917483f7003c37382cd01e25d1c17c83970c5a10ec25780611a865d2443488b3246e4bdc27596a103f55d2600786e7059a03c4ba382f9072e18b421d84af00c2350c45586830d7636c441688530f62219497b84eb03f715f40fd85a52ac95d1e166880b10a636c2ba2c1c902b55d0ea5b8e2aae831da4721573f8c720f4425e84269f9f0acc99346478c8e3f3ab9ec091038d5cee19491df2497014c09f4f8787462dda61bcc3718920eb463d4c37874a0e8c61b4c4b98960e941d18c3897c72f8c5f283ad17dd393e073924a9c97392c14c82931c9d392e72582971f0d58beb178df09eab53bc7aa4f63ae763d8c2388e40ae7711cc2368e3eae730dd4140573785964af29aac0eb26aa5a62b9ac16302a15cce26896590cb600cc21957318206488220ac05708295a662369698ae570b5c96f53e583a646943e787e7029e4f940b85647aa5e54a41604d838732360aad3c013084129861c681e9070d297e52f8a60aa7f1af44584b8b971654faab4c57b0afe2aca5c5cb8b040e07fc5564b8b971607f455b553f94a6291c1018a32a9db047c0c353b3874a569a152c6bd05492ba61cc839115d1471e93f8b72980f301c2c18ac6a2530e5c1cc8ac6a04f10f421a8e0e9c3f387c21f9128944310ac32f49fb89be173249dd557127527de3628595080a591a4c2c98513f615cc4fb49858aee15f4510493b930a471c49d4f438b0e1d92790c6c327593c4e36491769dcb1c3c389865e94631accaab8a3092f31adca764969a04e058c7cf495f82c23d0a4a4c66b087e252249dc99512761cdc335836f2a7e1d5249dc93b25de258a49dc9791e2624ec4af8969019603241b9839f076a3b949d983271e414ece06480bf042d3b9606580c906e60ed44b4895f073e02fc7724f1392be25a406580c9017e39b49778327076a258c1cf8ee5860e5cc44ac4e6d80fe02040df80c9017e087c2c990ba92f303240658083010219ac1de953f0eaa1c3cab4838f019203342df80cb077a25a44af896312fa25e41cf8ee49b97032c064972a9b93020c04093b29aeb39b47894d719b92372c6b882931ae9372e14b82991b95360e2bf8d82ae6301fc04190a6ae5b38bc3038e3aaad30214040870d2e5a55a2b97c5bd2e5b161c2b6572ba5de0eeaaafc0cd01960214041955eae53065410553658a5a104a977c08301024d926eec8f125de36b26e4cd731b920a746ee4fad8d8a) (q (ReplayFast.packedGroup 6 0x13e23fbc20d068238a40f08e2d01ce079c715807903de390c0a78e3105aa017c0e487e10fce22643fb84bb0c56240471e420d868238a40f08e2d01ce079c715807903de390c0a78e3105aa02b472284d500be072406b80c31a8656ec7238e3709f21d4c2e097d11c7a12ec3d688990fce202c9568e35264a361c1e186b7041a06640cb954aa55b5b0406b80c309f24f0c36489548683035c061834102c60d1e95c8e2c8683053c718833705aa035c06180d5068e0d0471680e71a9e4f8c71a8e2f27f20ad42d0c95509f10d1e3e191ff029e38c419b81c901aa58c42d091f901d238bc7198e35021b0aa49fc40ad815a039c95d8e2c815b02b40a78e3103920d1c71e8631087e5aa416a8e39254604348f3d20900e50d1e0a78e31015a0724bea8e3f00fa479cadd8e47254638e49568e29212a00c41a38e36a55b0b5419b92230c5653f2951c1e303da38b40b18e28a3cf5f5471f892b1c8602b406b91e725464876a188e3aa3cf01f40a78e3100be072406b80c30f1e1e543c987bb0f9254543f38db7059e0b2471c81e303da07a411e8e2d1c5238ac27c94cd0aa617040ba820f10f70e4443d51a78bf61a8c33040ad815a24ac72184bb234e38f2495c14f1c6207240f781f103ca38a44958e38a34f12dcb9a50cf8d4638fa495c92b1c59240625b949d1c7d211e0748d6a821b07240f681e903e238a4a66810d1c850bf616682fc871f03a4954434183c2077c71492171c5508f60f181ed03d238b49568e28829f053c6dc91e684774fbc21541f3aeb238e20a8c64f04e5053e0a88e471c5235acadd814f03e5054671480d5047609c40a89659066638f46b581631c5a077c0f281e31c5653347218e39047a4daa11dc23b029e38a211dc231047238cc11d80c31c5a077c0f18e2b071e38e41ba92b11c6638bc71a82bb05262d1211ec7bd0f8a48e4426823d044608c411c8e2f1c6609f414882932a3638d211ec2732cb218ac3258e3d1c8a12ec21f93a883e738b40f18e3903ca390c0f981512f6907ce71681e31c72077c715823b0472433c719414f9ad6039c0b1823d1c8e054411882391c5e38cc01e806d0f1e1e5c3dd8813029e38e40f98901108d053e0e481e9068253340a7423d9ad6058c07381c92e7248748d38001000600f49108e2f059a0b4c11e8e352f9a38ca8d3c163243a039c0e491a700da002ca9551a7ab76016c0e480e7243a4b1c90d8e2b05b207a471c415181aa09cc3258e452cb238f413883330c5607246b5843f2fa6390c25d8db91c5214e49d491a702a15f4e0f781f103ca38a40f98e2ca19f0e3c86748479c8a211c71a55bbab76058c71481ed1c7207bcba057d1a86210ac2a5854907ca5d862c78530ae7312f425c8e3d2e6b466471f55bb9c5a078c71c81e52e814ea629c8424a43b0ccc8f3c0d52ec209c2423c0c30c964f0ca9793a8847b07cc7228d6b01ce38e406a82312b76547c71e864b1c8e0b6425e97d323cd07ce90e81f31c8e35ac0738e390392035402d823d066649ac717803d2d3609c4b58806d0cb6088c719878f0f2638f4168978124a612ec72181eb2e7238aa11ec1f31c8e35ac07381c9047a38bc01e92c700da38ac3c781eb0f76390cb9a85392e6638f211ec1f31c8e35ac0738e39108e38f421f823d00e6390c3c781eb0f764ab69498e2aa43b07cc7238d6b01ce38e40e480d701aa38d41e1880f066648b44158813075e4c941b9829114161b74719865b06ea38f43fe8e2b047a07ac721480f9ad638e41e182cb01ce25dc717803d101e0a4c7199169228a38f431586a3285a38fa0f9cd6b01ce38e40f991e79c5607acba04fc1ad6201ec719484781aa196ca8f423d81ce072406180d5087e14e425d884705960b4471a95e91c6507cebe881c91ad601e40f98e3d0c5a12f495641f383ea05040b481f300f25f4406b86cb1ad65f5c019823d046208e471784330cba48748f384b91f8238fabebd7d11ad65f4c25c97d51c7d0bf637282fcafab0f8c06b842aafa7042c03c81c901aa1eaabe8c0d7018603540678d6b01560b4c16c82cd1c6638e471a82392b1607b40f48e2d1c5238ac0b197cd1c5e00f496397cf866609c2be6d26b076653e29a5c0671276036ca6982c505d20b7c7198e311c6a08a49a582650ff620b49cd57cb85ae12ac26784c30992390c7208e3f088e03acba385a709d55b6e07592bc9f83157c4974341847238cc1188e2f00560094b6d865b06823f0471e56db847238cc1188e2f006600ac01295bd1c7a14e472184d3232a07c4b6d93152efe03fabe4c65b2b795f1e1698e47058e38d41a096daaecb5d94315969aaf8707b40ae576581565f0c71a926b2eca38babe1c2c72f815d6e49d97c31c725f14bad8e32af870b2c16c97c2af8b0b1c16997c39c6a391c07e84c725b5099e21f863104cd5f06b588e32af7f10f4baf57bd84e200bc0ac57bb81f24c12bdcc4ad07a61152bdbd7411c8d5ed63b48e46af671114bd8c43307b638ea9a5c93b0c6218bc71e934b1c8d5ebe31597ab1c820bac72397ad81b203543b489eb1c855eae1718e3300f60b7471a82eb1c8e017416280f109661b9caa957a983b2017419b95f9246e49243fa801104d557e6005800d2bf15e9e17497511c61569613587c12b493b7e3738edeaf4b0aec1498b48af3f07340e7972d9c520d6c71c43419ad6) (ReplayFast.packedGroup 6 0x50a46eb89f11ad55d06b5486dd015a046408d811d27b638e4ba08e3f0c561944ba28e3cae831a7c35197410e2d5d160148023015a5aa406d80dd27b638e46dc8e31023238ac97384b526b6072c71694291bae1ddc6b5535b80f2488c199935aae830d7c20d56a9ad525cbe05682611c8235ac07392451c595aa69ed8e392d5238dc1a59744ad5312ac6dc8e3100be0464715807925ce1ebc91b87b123fe48d442d91511c8e5aa426484c11c7a390431c974f119a35aab54c1191c5601e497384ab1b7238c402f87b110b6454471f8e47095601e4973805f0f62216c91b92350f5e223c50796a90aa6390c26784c51c7a390431c83d50dae108c26e8454ad5312ac018801d08b2115c1e9846b082238ea8a8c4ab09a2134c2668e3d1c86454471f53db9b7238c402f81191c5601e497381d527b656ecb5484ab09a2134c26687b11c7a390c71f885b22a3154c8a856a9a7b656ec08c8e2b03aa36e47188079023a046c97380ad2d5218ac3288e3d2e8238ccb9786a31c8638fc25d85532ead5d06973822906ea3614b99c7f32e5748e414056a98dba4f6aaddc023005202b406e826101b6131c72053db804600a40568e4727b6037413080db1c821314ba053db9c8e56ec9ed56a5ad4a109a9edd7412d5200c49ed8e3d2d7a36e47188639023238ac03c92e703aa0ccc91156a9897a12e4bce55bb815a56ec39c815aab77047408d954b8bf61c5a6dccdb92a95197632a865d0e2d4f0e056815aa5cf0b1401792e7278609c2ad2d4291c5a35ac0b1843f00e54f0eadd8e472b4a38f497380bb020200a4056833306365aa4315864b0db24f8c722811d0a2638a42df8e4326d636d43e28e3f109a1a8c9d48e3308764f0c72056a9a5ce0b14b1dc02f04e556ee97382c5005e09c416c95bb1c71569697395a503e64b9c01882d92f92391aaddd75925cd569697382c52a9700bc1384dad9b5a38fa9f2cdb51c514f8e329963aa5cf38c41678e3305aa38e49f2838327c60b5c72380ad25ce390ca77d7910a2616fa973ce31059e38cc16b8e470d4638fc16a8e3927ca0e0c715837327c6008c9738e41017604042a98dad0fa6216c22c845707aa53bca8dd4311c794f9671880ad05aa38e416794611c654f8e71882d51c720b1405683bb05ae391c2668e3f09a238f41ea84d31c860b3c71982d51c7202ec0808373070638ac2a98dad0fa6216c22c52e785ae391c05684c725cd4f0ebe282cf1c614c960ee9745069638e20aac1db03ae07747148e2b02aa38e296fc1571c514aee019842ea30b07448c2506f8c5e0b5c13287fb10d65f2a012c02f015a5d8c25982610c56017483780251c6208e43278e331c8a01ec16986e32aa500968378261044600ac01280ad05ae4aec03d807d1c6638fc16d8233099238bc06d8d6b01f238b41328163242a1e3c95452bb85ae01742598261044602b491b87f504d60cdca6c8e38a0df00ac01281db039a07647218e2d1c72133c6cc50678632419c83752ad85ae14e431c95a4a54712cc25e84b91c8238f471f808511bd4a3e0b181cd0202000ca669785251d004e0ec879300ba0984bc08e330f1e210c005801311320b547188d6b2a5e18ac32d88cd1c7936c60ec805d04c2058c93a92a30f1e1e4c42187bb029a002c00992591c8e5ccc71e84af119a5e043158db0a54709846e78e3b25a601bc21e84471c7a3914327842ea4eb076402e82610002001c001803d029a38bc3e292272a52213431588cd1c7a196c723925989660b6491b521d9c72433e0ec8e2903aa5db26a1c0ad02ad043616d810c92571b346c5491b85da240605683bc8dd30b8492c434185a609fa11ed2751c61053e8ff88fc815b35ac0a780ad1c820d0471e80d7088648720a7c0ad1c82053c2568e3f06825d220a7cd6b120238b40568e4104c2053c718823d00f200040058e2b03ce07a47148e3902c6246c281423d920238b40568e4104c208f40a78e310392350c8678e4512564b7c72182d50592171471c81ed03d24a8c7148e2b299a01cc3ca87990fce4f94435820f0332065c6c586e922f54a3643584e4a19f0d0471e90cf1c8e19248f3d28d1c6d433e0568e4104c208f40a78e3103925caa480c0ad1c82098411e814f1c6207240ef81e31ad638ac71c807905aa4b7a130c0eb1ad508f66b5862b068238f40e480d7047a10cca4e83db1c7e38ec03e803f257908f60a78e3105aa098471c92a323ce08f246ec07b00fa433c7194341829e38c41a08e2903da38e416a80ad1c82078471680ef1ad610f425787770c72391c06b80d52f19202e21a93aa868302b472084af029e38c40e483411c5a03bc40585391c8607c40f58e391c56533416a833700f248840b18d6a901702b472083411c5a12bc07787f791ba35aa1a0c0ad1c8212bc0a78e3103be07940f18d6b1c56390c71c80eb0a72453a056c0ad1ad5083625d83411c7902b60a78e3100be07240568e45041a38e40f181e903e24a8c7168e2b1c86039c03c87f71c7a0d049f5844f1c6a38ec164803f24350d0625f84b71c8e0d0471f47f7841a38e40f48e2b00f2078c71680e703e2390c0f68e29299a4a8c0a78e310392035425d85390286378ca8b91a51c6a0b3c3ca8e3325520434717420d81aa08349ee8e3486830f8c1ec420d841a0d0471481e11c5a039c0e480d701860f0c3fb820f0b82))) (q (ReplayFast.packedGroup 6 0x35ee71a880f1c72211c3298e471b7238a40e98079043a38f49738101249214e4497d39d1c85203e37988470ca6391c0878e311b7238a40e98079043a38f402e92e7004600a4056880f252a453c9ac88550a7238cc721915101b61a8c71f83d508b224062a79488901f087471e8db91c52008c01480ad095612bc06d94291ad6353c71646f3908e194c723810f1c6236e471481d3043a38f49738101015a0bb41738e391c660cdc1ba8e8126b205d425d84af0a9e390c72085d324ad194e0878e311b7238a40e9821d1c7a4b9c31c84bd0ca6203c71a88470de60cdcb5a8e38901f194c06c821d1c7a043c7188db91c52074c08080ad05b60b7c7198e3904520dd419b92ad1ade1bcc72187f304c21f2c7208d7b02e9194e10e8e3d021e38c431c8db91c5204040118029015a194c40780dd04c205bc06d8e41066e13142608e391c8638fc99c8ddc901f36e4714810f1c621bcc19b8e390ca62402379c21d1c7a12f46dc8e2903a64b9c03c810f1c6218e49114653843a38f425e810f1c6218e46dc8e2903a601e49738333244605be10e8e3d1b7238a40808023005202b406e826101b6390426284c11c8636d471f410f805e05bc3298847021e38d2329c16902de194c01786f305c60ba416e8e331c7238d4b5493588de705bcb1d4653843a38f46dc8023005200bc05684ab097a12ec7238e4305d609e406d831b0246144ca44416f805e05bc17482fbaeb209c20b7c16f04c2211c7208e3505ba4f720b7c6531c8a19146dc81692c8a00c400e8023005200bc0b78e3524da0c6c6278367229a1bca0b7cdb91c5218ac71c86531c8a192c7238645101e087471e84bd03a64b9c03c8101249224bc29c8e43005e4d64719816f06e60a3c14886c32dde087471e84bd1b7238a40e9807900ba4b9c05683a305f61b9cbc485bc82df087471e8db91c5201e40e9810125ce492429c8e4300ba4a543e584a302de38b40c89316a6b3087471e8db91c5201e40e9810125ce492429c8e4300ba4a543e593b706ea064425193171c5924be0e997ab2f5a3902407c21d1c7a391c25e8db91c52074c03c805d25ce0404018802f06664e6471a884704e25ac494a80d91c661f2c1ba81750a9e24ba329c169043a38f46dc8e29004600a4056866b26b60bacadd8653095612bc06d8e412852569407e8e2d0f1e38d46b587bb2526058c199880e8ca736e410e81690cd64d6c17595bb0ca638a40e980791c7a01749738101006200740118029005e02b43d691a526b24dac72184d30b7e144c6278270a6b75914772865f0e22048a970c4c31c8108766dc8e29006208740ed93891c8508766dc8e2925c2087471883371c724d6cb95862b06664b9c05683bd2d6b0b7c1728e351c66211c6d9421da6b65cac97083331b7238a402e802f0cb6193c93696b104e2391c7228e351c660ba437288471c72076410e9521073e204cb5a53c38cb64f0ababc337145238e2ba7ce3929a638ca97ecdb91c52008c01480ad25fa03f471c92db066e38c2ba2c6e72f455d0601f826126aa139c71f846b2b3d5cce1c18e32ae5700c421753a382c638b2970c031085e4e8c2678e431b7238a425581db09863904130810125ce132471f807d249201743d8886b0f5e47fc2688e470c5635ac9708e450c9e09a471852e1888e1b8c970554facf239129a5d34b00e14f6eb36934b800a098a903d20724451f063e088fc843b01ec6dc8e2925ce0404014802f015a076410e8e35269638c416e943325b603e46b58e2d02c64e6491092a31c8e196c139539985ba4d6601797cea69750cc9cc52a181f238b40b1920a843b36e471481d900f601749738031254238ac9a58e3f27b638c419b943326b220a491b83af095a12dc7168e411c8608740bf9180a7b74f6ca19c4cf09a25eda9edd2a11c56047c090865d27b54d2e9508e2b0242047c01884c928664d2c718543389924e666dc8e2925ce00c4114833726b2200414053598fea4d6447e52a19b7238a40ec839d04f604040b4943302ea153ca6893992541534626784c91c86154c71f5399a5ce36e471481d900ba09eca689521111e00c4aa78e4727b618ac32793991c895aa61998274a9a300c425594d12a9f196c21954d18956391c25c94d11c7d50ce6dc8e2903b201ec02e92e70f9e4d6c3d653c3ae72391a9adc4ab27453a063e687f504520cdc1314db99b723a0472382eb1c624d6c1738e3323f20ccc9e1535b9b723a0472382eb1c62046471582ed1c720b9c719837504524b9cb994e819b723a0471a82db05ba38cc718935b0fe650cc3158d84a8674d6c3f98db91d0238d416e8e3105b638cc1149433003238f2a19cdb901b24f6e0188432a6b704647158db91d0238d416f8e3905b638cc1ba82dd1c6208a4973972aa69719742194e819d0238c471b834f27853a060188e81096612f4720917d1c793a064238e81023238ac03c92e71b72036401880ad085638f431c92230666056a740cdb901b2031408c8e2b023a046c9738031004600a405480b903ae072c0ea8e431c5a38e48ca8d9905d2391c6b58e351c624d2c71e89f12e9a10e4bc58e411c76553c24094331d014d2e056934b1c8a468c2194db980625aa46dc842b1c7936e6ba08e470052008c05696a901b603749ed8e391b7238c408c8e2b25ce18e425e97451c5a072c9ad574581ba) (q (ReplayFast.packedGroup 6 0x27720f9c1f306ba38b20f9c21d1c7a07cc7188dd70052008c0a98e4702de390cb258e351ad6247c3158db91c524b9c02e8269029e09e446e92dd03b24e7471c435d829e05bc721827904d2087471e8db90fee38a20a9c16f1c86053c13c8269021e38ac10e8e3d1b7238a401181531c6a4c1c720835d0fee38b21aec14f02a6461c71a4153843a38f40f98e310c7205bc721814f04f209a46dc8e2925ce008c01483bf039a38b497d8d6b2e9a39020a7c26903e638c410e8e3d1b7238a4973835d029e16dc72386392f5238e416f82e51c6a38ccbd38d851c821fec42695192e7e38fc8bf8e3a829f036413481f31c6205bc721821d1c7a36e47148101015209844238e411c6a4bf417082db02a6391c71987c30c72053a2dbc26903e638c46dc8e2925ce040417682e71c7238cc0ec833725e50d7613481f31c6205bc721810f1c5636e471492e70202158c71f807d06ba16dc72382ed1c72076496845b7821e38ac0b78e430ac638fc2a7826903e638c410e8e3d0c7254721aec0d904d205bc7218db91c5204040548261108e390471a92fd02a61ef442a835c84d307cc718816f1c86087471e80ad04d2098442382791c8238d406c85d325fa0b8416d85b71c8e38cc31c88fd2c660d72134c21d1c7a36e471481f31c6205bc7218023005209a40e68e2d0bae1f046b58e470b7e4bec720974d1c6a56e4a8045bf81b24c52134c1f31c6209a4199891b1c72087471e816f1c8616fc0f98e31021e38ac9738db324be38ca2dfc62b0c725e8a134c16f1c8609a42df8e4711ba134cbc687aa9237087471e8db91c5207cc718805d25ce0cdc2df8e4711ba48dc3c987f50f56107c480d34b1ad51eae97381f3244638c22dfc26903e638c410e8e3d25ce18e4911816f1c86043c7158023005202b403e8e3f0996158ca4480da84d305bc721810f1c5602b406c826900fa38fc20dc5630b7d09a60f98e311b7238a402e92e7246e1fd41348e4705ce47e47194269843a38f4973863904d107ce0b78e4303e60b8c719807b25ce0b7471a88471b7238a402e82e91c7207643d8885b06ba036405685be86bb043c715821d1c7a153c2b18d811c7d07ce20d835d043a38f46dc8e29020200bc6b5843d2c7618ac2128849234a09c4199959903e5106e1ae816f1c86043c715821d1c7a36e471492e7005e106c0a48d6b02c638b42eb86f31c7e24043c1441b9ad636e4714835d02de390c13c92e7020200bc20d87ab03b238e401782fa8f83134c98a46f38996464220dc21d1c7a10f40b78e43021e38ac01880ad00fa000471f806f0996158c23487990b6e11ac43585c109c90d760b78e4304f2043c7158db91c524b9c0808023005200bc0568e4125f6131471681cd1ad6058c2e985b70ac638fc03e87aa84f3008c01480ad01ba098406d84c51c8105be017841b1c621bcc17497cf083638c437982e91b7238a40ed821d1c7a14e40878e2b0242047c9738101005e4dac3e2884d02de492403d807d001e38cc71f84270c5609e4352835d0e2d05be017816e8de7106c718802f1c721bcc3e088471c6a0b740b7c16f120318ac13947c19c72087471e81011b7238a437981db0a724b9c92488dd2f691bce20d8e31066636e471481db005e09d4bd78270883736e4714841b066e240471c441b883638d410e8e3d0de6391c31c87c11b7238a40ed853925ce04040b795f92491240620d8e35043a38f43798e470c721f04056880f86660ef23e0c21d1c7a36e4714810105b60b7c7198e39066e1f049b546f391ba106c71a82e12b7636e471481db043a38f429c92e7020249241998337123638e2329c639077d106e4238db91c52076c10e8e3d0a724b9c1df86390c62391c72288dd1b7238a497381db1c6e087471e8539020249241999382877f50ecb538426821f087471e8db91c520174973807903a6043c7188dad1c6a106c423862b077e390c29c84bb0f622134b5243bf901e38e40148dad1c6a1bcc01180ad108e35ec06d86531c8e043c7188db902d2087471e8e29006200741df84b5095e38fca148d6b1c5a23541998db4877f203c71c80291b5a38d43798023015a211c6bd80db1b7238a40e9807900ba4b9c08092950f96377419983bf06e624040ba4ddd80f2043c7188db91c52074c6d68e35108e106c31592e72445203e6d68e35021e38c46dc8e29066e203a6d6c6531c8e043c7188db91c52074c03c821d1c7a4b9c0808023005202b417095bb1af6036c07c80fd1ad638b47208163095e545c9108e4306665d5a6bdc6531c8e36e471481d300f2087471e805d25ce12ac26684d3098e1ec471f8e431c8221346bd441b8ca6391c6dc8e2903a601e410e8e3d00ba4b9c71a88471bba1ec4426841b099a134c2638e3f1c8639046bdc3d50a72375c210441b9c6a36e4714810f1c6235ec19b8e3906661bcc0b48031003a008c01480ad083636e471480ad02d2194c7238e350de635ec199810f1c620cdc71c8e811c86211c0e992e700f201746ee92950f96040405683bf0d460dcc6d64e818052008c018801d077e4304a77838c9bbb36e4714810f1c6235ec19b8e39066638d437986531c8e05a410e8e3d006200740118029015a12d471f8db58d46106e1df90c1083535ee71a86f3021e38c410e8e3d1b7238a40118029015a35ec25584af01b650a46b588d51c59) (ReplayFast.packedGroup 6 0xc7228d6b00b602b4719807b059e36143fa91ff11be1a1c06d84ab099e1ebc7218909a64a568c7144687810a1a1c4c448df9c6601ec1308d6b00b60b8416f8e471c72487492c46878c861924357435d9b5a38d21a0c03f08864d5211ece35015a000c722810d098608f4718806725c638cc11484f906ba08347238d9d004a0c04b4082910d0e1fcc91c83408d0f0c04bcd8e2f2922095434a423d85ba193cac9410d847a1a1c17d8e3d1ad6237c71f82951c7610e471e800305f61a1c46f8e3f052a38ec1e8820d021a391a46fc68705f635ac46f80e7068d043625e92332cd208a4717810d1c65237e03e80030d0e083472382d71c7a12f46b5805b27d60c1c18082db0522487471987af04524bfa343c2fb11be1a1c71948df91be38fc71e8e41047a00946b592c5108a48e411482cf0f064ac4723921d06820b7c94c48df9c7a39042578d6b04c20bec02d8023015a021496d8e310d0e38cc18392b105be391c71c921d2f021fd46b7880f86661eae19b97628d0f02b4214d5eb25c51096b58926b05810d663d58e2c804b0094718862b2562391c31c8e3d293a0d647208d9d0b72130c180835d28210ff6bcc8e2c86b3000c72292b11c8e009471886391c7a18aca4e8e3f1ad6034471d842d05f7036418340d189aa12e401f84431ec60ff4302868e804b18ac0018e4505ba54a4a97830305821b1c34740039ad6008c056893b000618ac0128e31123654a4b978e2f007a034471e862d087e391c03884cd09a61e3c71f8e43108659cc71b85392ee65e52068c2dd1ad61fdc9704025800624ec056862f0c62391c71e82e12691000e00180631c5203446b583591211000e0018e47127619ac6b580ad1b6a0094718866305ae203c97180db1c665cbc16f807b1b0a38e43fa82fb05fa38a40ec83372e72481a17dcd6b088a38ec9c597391b6e390a012cdb50006391c49d866b1ad602b496d84ab004a38f477284291c821304262975b1c7e390c343926b1c5e0bec21246879ad601f421f896305f61df2214cd6b087e24ec0118261084a38bc93582310e72530c71d8901007e21343cc975e804b12ac16e893b004602b446f84291c821a1c01b919f04da0092343cd6b05ba24ec05688df1c82111c37182612ebe1e5c3cc88ad10d61a1c275873d0b82152a6dac93b1ad602b46da8e3112360b74a948e2f2e5e109471e88df0fee3902212cd6b087e00f42558023015a50b40388e3f0f1e132c4218e43084a4ea46dcd7752f2936d60018e471ad602b416b880f25c638ccb978d85242a1e3c6da8e3d097a099a6dacd6b2f6635ac038803f2f61203e16b893b1ad602b406c84ab2e5e099c71e88df099e13247208e431c7e1b8c223974720de075c0ee82291c5638e4719838329f208947174267887e1dda001c93b1ad602b40a982e11c82036c13084ab09a213342698e3d1c7e390c962807d109648d48ff8003285a00f4717952904ce38c2001c0ad1276054c7208d6b099a38fc2688e3d258a21343cc884b23fe48d403e84d31c8612ac223826105c2099c718865900065d7a1acd1872745000e6b58023000600fc01e8e3b1c5e49ac11894c306660d649f242679ad602b46db8267101e38e26d8c3db07c638ec71f84412d3136b616d95e89b030b3491b43af875e061a6bdc07d2e69350e94b8e42920312bc21a9350884338f471882c900c209842558023015a5d4472384cd09a638fc721807d07aa375c0aa87af113248dc8ff878f246a1084bca8333120127ae72384cd1c7e134c721807d00c209842558231047238bc71982c713ba1ebc40194bc93bb5d0c4b1c1db03ba5cb23fbd5291c5e00f43fb84d10992391c71f89511c8a111c3719355296238ea4a8d2bb02a11fde3fb80ad2b25246e05687f725b50ebe1b983ae905323f4bcf83331c6a211c01180ad2eb238e41e1891b105238dc1a78351068a38a4bbc928f2a55246e71c8e33010238ac7eb837512c520a647e979f0666211c0118373062e0ebc414882b0f2648b4bbc83611c5123f60b197748fef254407c8e2d01fa39043d5ce3706660d3c1a48351068a38a46d88e38803348544218019002a52ea374c4d50592211c31597472e9638fa2dfce450c92391a276c5f50c4d08363748d6b09da38d472284c71c6e16fc3d58e31059238b44238023015a1fdc31586491c7a1d4c34a820d0eee10e471d861d1c5e089413292150f1e4aa40b192de841b083446ec14f1c851fde37484c726451eae062864b0db91ba62638e45015a1ba42768e350592391471b85bf1c5a211c2638023015a1d4c27c86930ba618ac3248e431c7a08340e883bf0a724b7a374ce3105d6192cac945bf81f6131c95c45b787b60f62276c2e127b90d7627a859109f10bf60118d4285f7039c71682611c8202b4922427985ba0bea134c6c3058508768b18e2a83e702b4032879710261e3c02d893b01b64b6c17582e91c6a391c71c8847286e0ea417e416f83a254520a9c0fd0dd1053e25580ad13d5043e17582ed1c62353c71c4023815a00a401180311b7238a410e8e3d021e38ac0a784ab097a12ec25a84af1c8e390c71f8e410ac611a48c082491c5a13b417582e105da38c471a8e391a9e35aa0a7c10f1c5636e471492e70202008c01480ad02de390c134814f02a6391c46e84d301b607cc7209429260e38b471a8d6b02c6)))) (q (q (ReplayFast.packedGroup 6 0xc6b580f906b102f617e8e291c72076400180dd1ad658c419982fd1c5238e40ec800301ba031c6b581631c5a50a407c8e35017a38eca188e3d087a07cc000800d27c259b205ec03f02aa110c95e878f001a4854131402585520c02008c00301ba35ac02d83bf03f6390421e92dd00025efa001c003015a0bf471481db039a390c3e88e2c8007053c720810f01a238f40338003004a38c41648d6b108e008c05680bd1c66004471d803f0886055495e878f00fa003490a8e3f04c6132419994d304c1004608780d11c7a000c0128e31059235ac423805b07b600446bd92368023034471e842b0fea35ac02d8003108e043c0128e310592034471e84c91c7e01f494a87cb01b202f471980ad02da38e41de946106660dcc1c182631c560044a68817482db0344a198e3c817b053c720810f01a238f400180251c620b246b5884700b602b403d82291b66548491b862b10061e4c0aa8e3b07b656f42198e4701b202f414083a326be38e20aac03f08865d7a0a7c0d11c7a130c0338d6b000600947188847015a099c0aa94d31c6605b431585b91c7600fc0a788570f261fd4036814723f1053e0688e3d098605b43158433079e053c71f810f25d611520b6c14f1c7e034471e84c3015a019c133815529a638cc0128e310452043c00182c9004636143f9923910aa0a041b984f508d6115c2a7816d0439099e0a78e3f00fa034471e84c3021e019c00180251c620b2442380ad05c636cc133974e85c7034471e862b23b1099e0878003004a38c41648847004602b4407922282ab38e426180ad03ba073c7218e2d0bb616f20a7c0d12e91043e17e8e290956034471e8067000635ac05697391c8e053c72184b1096e390471f922b021e0d1a0a7c0d11c7a4e2c71d8155029e39020aacd6b0172034471e8003004a38c425684431c7e1ba4a4e41478666008c05681472ec5052601180ad02924b7a068c0d11c82055401180ad2ea638b40ab8e2903b6390c262931482ab008c056815702a907ee31c8631041a391a0aac0d11c82000c0128e31059235ac42381550c5607ec723820d04ce12ec46e41fb800600947188e2901a239041648847015a12f4329853927ed05567148003004a38c41648d6b108e016c0aa8e470c7212f43298987118e488c44c8005029625920aac0d11c82000c0128e311ad60834318843f130e247c91788dc81a3106400180251c620b246b58847015a5d34210843d095e391c3bb862b01a238cc04182e701b6018c714815511fe07ce02d8899246e4af496e878f0fea0014039814b04c505560ec81f31c7103460128e311ad6000c16484af108e10f43bb862b2e9a391c20c84210046034471c82ed02aa07cc71493d3010238ac0eb8d4283e7076c4974155804a38c4114807b095e35ac21e80030592211c02d8023015a226491b92dd0f1e1fd4039826302964b7a068c0251c6208a403d84af1ad6000c164884700b6008c05690cf246e1fd44078262804b000c4238d6b004a0b1417582e31c8e38cc0aa8e4109661b9c0688e3d087a07cc717885303f618ac36b41fb800600941758e4702aa39040688e3d03f6479c72240d182aa390401282eb1c8e03646b5835d2cf2193c71d949d01a238fa1aec02505d6391c00181551c821b9c6b58e45047b111c5d141f3807a01c43c792532979055601282e31c660bac7238003108e055472286e503e6203471741f3800600941758e4702aa39143728d6b00ca008c11881f32d1238ec2228ba283e708c40018d6b004a0b8c17582c501b2032c03280231c7e07cca108e3b00ae00d41f086ae82ab009417182eb02aa38f432793e7293a0f9c3574155804a0b8c11e815505d238e406c8003108e0bbc1ae87fd07860d1a1aec61d126e4974348423d9ad638ec21c8155004a0b8c719800305de08f449b97a51c5d08f66b58e3b087200fc01282eb1c8e12f41718e3300f60ba471c82c50006211c6b597772579055601282eb1c8e12f417180d90006211c6b5862b0c8a055471f82951c7600fc1e884392855055622886ae804b019405680251c8248ac71f823d02aa38f211ec0251c82019405684c301b600b449d8e450c9e4f9a0aac0251c82019405681551c86131406d84c51ad613e4bc5897082ab009472080031ad6008c0568155087e0834723823d059a0f5425a807d108e35ac02d8023015a48dc91a835d11e236e4213435d859a211c03e8d6b00b61ec442d94370f1e008c056862b2a3e38bc954835d1c5a23f4bcc435d8bca13c4235845482ab12d403e80251c82019400188471ad605541068e47059a27743be92bd0c5600f4a8f8e2e847b258c0ed976282ab000c6b580ad1276036c2638e470c5a0b340aa9230804b00946b58e45088e000c086c6ed1745009600180251c7a0434315864b1c8e0b34373823d108e35acbdf8037000e00fc01e88cd1c7638bc425861d0462204c12d829105f108f637384af1ad610f4423878f0f32210c43585a4821b009471e800305de35ac056951f1c5e00f4bdf879710265da413989eb2b2500963278950800735ac71a80031c8a043411e8e41004a38c416e864f0fed09863d58e38804b08f472082611c6a04340338025015a38dc34392e306ba12ac26784c909a238bc7218e3f1c8e089403e95c505ae47fc48488c68d0f38dc11e8e4104c238d40868067004a) (q (ReplayFast.packedGroup 6 0x2e43c7933b1c55004e0128e31000a0bf47148003002638e405d8e332f8e38bc11882788177004c71c80251c620bf47148d6b002238b40b1800301ba008c0568239017238ac963803d1c5e486415496768027000c07e8e41004a38c417e8e291ad600447168163000a02ec05b80dd05b249d4723806d0f1e004cb1440b98706543418491630b1a5cf2012c2fd1c5235ac0088e2d02c6000c06e80251c5e4aa43c887eb000a0b2471a83010522091a012c005059238d416780251c650046002800301f238d41658e39058e38cc1668e47059238c405d82fd1c5235ac0058e3d00221e3cbc985390f82390a008c00301f238d40058e3d000a0b2c71c82c91c625d9cbc7400b800a0b2c71c82c71c660b3472382c91c625d648b4400580060014bbd80050022000c07f80b91c7e002cba440b9896e2372008c011000a02e417e8e29000603740628d6b015a03f407c92a31c8238b472384b1017a058c7218e31145258c471c4011800a02e417e8e29000603746b58333002238c495080050666004471880c109aa000cb6580fe81830bf471480031ad63904a1480fd1c5a235471a40118666002c71e80b905fa38a400180dd1ad6004471780bd1c8250a407e8e2d02c607ec9168829299a204c11c92ed1c8a0304b2c8e468183000c05e8e4101fa38d4a148e2d001638f437284bf1b0e390c1aa8e38817b002c71e84b10966390c723865b2969004600180c5001638f411893c304e5002e25784bb11ba3902002c0051c62002c00180c5015a38dc1a49219125100166b580ad000a38bc112800301ba031400580110f1e485413183330182494c05e8e352f2e38cc13282fd1c52034492f941d03a638aa060c0051c5e0894008878f242a098c005800301ba35ac02d814702a22262008c0051c5e35ac01e82fd1c52000c06e80c700da058c716942902aa5efca8d8e3a800b0bf47148003018235ac011814f02c638b4a14816d0f1e055471d80050ff61fd48ff884d002201ec03e8e332e1e38fa008cd6b00060bf471481631c5a50a40aa8e3b01ba016c91b95a30292390c9c58e3d087a4dbcbdf400580060bf47148d6b029e058c716942902da1e3c0aa8e3b00ae001443280f91c6a38dc06e826504c618ac199814702964e0c0088e451c7a5a843768db12b7a391a002cd6b02aa38ec00180c1017e008c1118005006a5efc1ed8e3c82db002c6b582fd1c52053c00180dd00b648540a88899028e074c8fc8e2b1c660e0c9bd415180f601e40068e331c5626dc131414f817a38d400582fd1c52000c0628d6b015a03440a781d303b607347158e431c5a50a40a8878f0f324854435816d1c7a5d347238a2906660eec8fc973282db000c17e8e29039a38b4a1481db1c86074c715800b018e030405f8d6b004605b40f98e3b2e821bb437385bf2e8907ce02b83db006a088c132862b085905b600182fd1c520734716942903b6390c6b58443271638ea0a8c00305fa38a40e68e2d2852076c72180dd1ad6373c0398e3b1bae4e2c71e414f817a38d417e8e29000603740638d6b00b6226491b921b1bc61e3c3fa800500e6099420f862b086238f2068c2fd1c52000c06e8d6b00f601e40588e331c5626dc90540bd80160bf4714800301ba35ac07c8e2d039a482c19980bd00f601e4baa40bd85fa38a400180f91c5a073407e8e4101ba031c6b5805b1132486c3c7803f00e638ec21e951a80170bf4714800301ba35ac71c81d9001638d407c8e2d02c6053cb188e308017000c06e8d6b00b60bf47148e3903b202f491b87f5244e22643f0878f0016031c0688e3b029e38c419b963124464f6c0f9862b00d25efc2168e3c829f002c6b5814f007a38bc1188003018a09c20a7c00b05fa38a471c81d91ad6016c00180dd017a22643c780d11c76031401180ad24365e64716942912ee053c71740d19ad600fc00180dd1ad6008c056815500da50a41fe40bd80160bf47148e39017a38c419b895c817b3f04005c2fd1c5238e40ec800301ba03046b58023066602f4718816d00f601f40058e331c7e08e40a88e3b2d1238bc06894291c5a058c0fd40d1804601ec719823900fa38fc00180c12d1238bc03c8e2b0016000419982fd1c52031c26a80d101fe053c3c787bb286238f49b58e43043b175c379414f9ad6000c06e80c700e25d9c0a741fb829a4824954415182da002c000833305fa38a40ec800301ba35ac0a88e3501fa03e47208e2d0886058ca95806e82a305b403c8e2b00fa38fc03d8e3300160ccc17e8e2903b2000c6b58023015a0544a148e2d02c60f0c0a6927b0f86064441583ae82a30bbc00180dd018e35ac26a844301fe08744218e37068a0d4413087970f32204c43581511c8a1bb4bae84e705f2170423582910436282c87586a52bae1c5a0a8c23900060314a97815103f509860aa8d6a843b35ac2218003018e1e3c43294211c8a54bc71b864b0c8a1ce41a28e470e2e4bdc2b2846b2bad05b619982fd1c52076400180dd1ad6016c44c92370f1e1f8491381f302da055471d41fb9c7a18ac48041f385fa38a40ec800301ba35ac02d8023015a3904a1480fd1c5a38d494983c3094638acbc38e4e82db0bf471481d91ad6016c00180dd11321e3c06380c1017e008c26a80d101fe38dc1a28351021e38bc01e9767257a053e71e84472a9d043e11894c281a3) (ReplayFast.packedGroup 6 0x2eca545ca8b0d662a3216ac6a50e2d0b4616a82d120ed0d0e1a183b6a417046cbe14187830e15b20c6c11f031914f628285ab0a7948261d69260a40f0eb48ea501f8396407a378c6b70de1391635c8e44a3ff081c4fd47f78cea1fda6b5c1cb1ad547e60f8977ea3d712ec9d4476b8e561daa813c43b204d479e22f96be912b1acc44a51db80f65b9a021c0e1008501ce0748072a3af12cc97b50d98e2243626edc1d51bb5473e25a95dea39b11b4bdc480b895e202a3bec13d0ef9470636491ce92530d6c49451bf8556435a8c8c2ad23ad46060f09244a2ff1654a33428b8bfe0a2a8b6c0df2d8945a601c94e8a2a30b7cb3f514f8982527a8a5c1932ce1451e2c4945a91bb06dc46e48df835a237a89cc6bf2789447e03b96ba831f079c0c7511981ee5c523d3c0610f4d0c6e18d9590a21f0e5c8a550eb8966500237ac6b70de9411e1cb90468c7b1c9431e460f8d72183a86ec7351cb5128e07684a2a1b31444afd50cf8e5646fa855c3912c2111ee2be847a99cb15d488c4cdb99b6168c672506fa332113c25249918d4e1ab42688990a0bb03cc7bb448781e6121a82dc05323b5407e0709728a00b0a5cb6a4ffb80a20f742458410852b130414a463581c618d27ebc1e929a538d616b8e3492b7256c87a427785d209da7e3d26f0c213ade75b91e493f756bc938946290a315f44fd444990a211227e0c39f1d253ed62d183ad247d3e56934915a832f4a1c0cb948c9f0b1b9c8194f39a09a1d4c81647bf8f7e1eb24f6c20313d91bbe35a86ee848709b41214e93861a1cca740c71d28c9393ea75873e9c9746649904e478d9a47a2722c5811f8d390e09395349c831b841e24e3f87361adc4624e3d8732231271dc1fd22b649c4ad7487d8e5613fc29e887d1e7127b654789ed1f1d38e6285900526e138de17a86730d9a3c5c35b91ea92d325a46f74e35897a18e49274e3383a2073c5174e31873602242c2916d054d335638d871d19a938be12a95089c5b118c2998513027e01540268daa9c571ab43538e2985ce1b72705c07b24a9382602a936494bf297c7258e4c9bc7168c8e04ddd851a090a6ebd0151f1a058c6e94dcfad6251241c682e903d20ef26dcc3b7217d36de1b793de9b6b4cb4a1344ed8d7e1c54286850f22f213b4293832e9b671d343b24db1a4ca146a6d6c6bf09d9367625784e68f4b01141fd87a5011936162f686fd2aba1aa26c0c2610e225a726bdc3a324c135be0e6820a9ad70594b3a42258bea098436284ed1b56013c15682249a87192cb4d4c4597762b141c88ac297770e5c1c98ae680cf019caa444178e3a105a0c3c187031a07ac2b34a679c1611bc7044989aada3ed22ddc5bb13122eba52fc0871c963e1414e8f949453039401c942f258927ae00f802f027d277606293be936f00bc019911f1f5a104a4c4cbbb0b760fc45cf4965826e04c426c496380aa4e7a4a8c29d052e416a2ddc5bb177524be028939e925307b417483b4923f12dca6f491b838601340e0490980a6013c0e2427d84524f0413e48ff861e3bfca3748fda8ba09541fe48f18226062246fc11303be062246ec0f311ab013404f48c786563e94429c31502b1212e9f7842e885b09543b1842d292a0cba423d3810ea920ae289851122f120a6ab18716901f2a54622480d8d5a0b0426695b48ffb1ff43368675173d1ff65d0867b17ad1fde3388bd88feb1b04b0d47f380660a3c173822c8fd7180c13047d1805e007412d47cf872a417a3e1c6c305120b02377c4df0ddd1f0612c947c8d0f04dc34347af826e51f23d5c39f03fa5c323c5d563065d1896a9886248efb1c549094407880e0ce23bbc1fd2b2d1bfe37f858328c91bce2c286b511891ba687390af06ea3fea343c25328f919661cc839115e1194e35a91cc8bb7160c5894293810a132ca7f40bd817a3b0474982931d5d16fe7d28f4702c237d22dcc5b922721b9486c45b98dc61b9c86e45a59a4e34ca2abc3172c4514be386871506cd115eaa386a888670354139410f8d9213d2032c065021d10b6201840b0a5e5492210c315026251fa1fec6c70c4d0efe365966e875f14142ab435d8d861a9a1acc6c10d4d0d5634a95f6868f0eb4186814b0f150c26387870d02765b7419782ff87da593217ec4ff07ee160428c42f9a8d65314b0b910e85c719f430842cf872e3f2a140c01d0262449a13cc6c305121ab2133c34d0779099601a8603051a0982131c13d200a51f2130c4632791091e18892ef2e421b2411c8035049a407a11cc253027a0cba112c09d01ee46e2106c035229a0ffcb6e41fb8ec21d7c24f84a703e703dc04e416d8d92451a0aac7130e160d920a8c4b103ba22620a7c2ed2a090526089967c828f03b46c040d194be0e941d68a66818312c4072846f0aa605c43e987cf10b61e842298007011902f605e90ab0532418a05ec29d052e417205dc761038d02b60f49620804b03bc9ea402385ba0bfa009c0512bb9004636e84cd0d59002e22e80058d82507a001c0130666009471882fd1c520014001800b24d638bcbe397c08017004c19980251c6235ac0088005000638d407f82cd058e002c7238e331c7a08348a297650cd61964ae98e3e8027009471882fd1c5235ac0088e2d02c6001400180dd004602b40098e3501fe0b3416382cb0016391c7198e391c7a083411c843f00e6))) (q (ReplayFast.packedGroup 6 0x17bc3368608a1871c545dd828d07190e2e144947307161c4c18b81f12586514278ec71b1e3942b62859158870b1c5c1c296d09dcb1e8c710912122551996389870f0e2a19949958ee4a04f015ca044e178d4e1ab417396d08f471e8c8138e16922f1b142028595122d401e8cc8a0e9f8b1ad4ab84fb18bf208c4311468b88de2322333c667295e1a2c5ec466797c2199c5d244b9896612fc25c91349f4b104c20786c52c7d3e6689c97048aaf158c2ab4e6f80ee01f47374b398abe132caeb45578aae0e1c8b14b31967216ac5984cc787322af265eccbd0b56331a7c2c4ad08de139493c808e9f070bd45534f47a29a14c276fcf831f620f0c7ce4ddb8a0a32da6b1c7171777144c2888034967b3e1480e4989aada262472c84731f892a161d2839925d1267e5f08b5905ea2e4a4afc4b30dce13aa494c5f5118f488c71548598a4e145224dc49b1eed1ee613c84cd28a11ede7cc91588f6715f4803477ba29658f403645bf8d86180c14386a88a07257c6f7442585124c3a1f7cb3d164e15fc6864123830a144c091427d8106267a11ac079259108ae0f4838129d908a62239746831b030c06b84f8825f45548af8f3a825b16142c08b0e8253161454240cfa2065a14844406389663b7a011c5870b6215aa00bcf4707de579401194131ff2041403c91df06620caca998315002e430c91d94f924d63b2c85690850452017c03192b502b9018e020831500c60a441299563079e1dec3cf8d95025d005e19583150046477c00b97c321c5005e19583150662477c7a383ef2bca008ca098ff9002e0634765819b1bb642b4b5794f6802f0cac18a91df07de579401194131ff23d1c00b815d03c240b44768df480470fbcaf28f471f4a04b4011807f01e604a486191df06620cac027818d1f261c4c11a8291055a0ae406790ad1ff237d42df822b04fa421413882eb0d5108ae16390e323e24214114924126c21e3a094c02307de48ec198402386623d1c7658041025a3e9408183ef2bca008c148832b062a5a0c7fc819b0252430c071822a825304b41f795e500460cac18a96831ff2477c1488fa5056a0aa421285bf215a42148a8827d21c5008e7a38ecb008204b47d2810307de57943d990c301f2008c84285bf22a2438c28187bd240204a40cd8ff903be1eda3d9cf471d9601047d295e50f6608cc50594f7237a421406a90e3066e1ee47fc819b0b7e040c9b692168f730fbc3dbc8b506551ece7658f47025a0fbcaf290ad0f66066c7fc9683023e0caa3d9c29701c63d1c0208fa5020608ae045879f0f6e16fc094418d87de013c0c6809c825b3d1c7d2902d02be0fbcaf291df06620cac38a870f025a3b2c03f804f031a027c0678ff9032628ca096c1cd02be040c6b18041033a038409492050f661edc3cf87e501160234b72820b05222eec2be812d22f506fe11581be87df0cc41f7902d23be06447a38df50076059407385f121c61ecc4638fa48f67073c0818129240a1ecc1e187bb2186140c93590848be357948ef83b6831b57947a380c5018603d407990c3205a37d401d81650f7206448ef85f103191ee6079902d1e8e37d40b2803b01ea430c06e95e510b23e94a098ff9020a064c0e58129240a1ee41e1879521c64904494908490b303cc8168f471bea059401d80f52186037406180c5039a3d1c08195e523be0cac45a8ff9032648141e1818d876a438a067d4ed031a033c2c591e72ac501b601d80e702ca01b21f7c8c71e8e37d401d833123be0644af28fa50b7e040c1f781291ff21ecc3dc87bb0f921e5442c90852512490487194db218521668f896b121c64edc85643ef9e8e00ec0c8810302521ee43ca87b70f3e1ecc02d832b0e1e1c5419891df2bca02040d78ecb00ee037c8b6808b011a0a440968859218643bca7c926b07de42b4a9c9084918f477c0a088c690b308d402b806704b643d430e843f220108aeae3818e825b040c071804102521ecc3db87bb0f3e022c14b90ad14165b1c842850321c5005e6fa801706560cc412991df2bca54ccab183cf062a08ac126812d0a2e09547a3803b10b243d421c90ef2bba103487e846b02da504c7fc812f1e8e04140c993cb025243fc3d9883b123d216601d80172ac60f3c18a8067296e0f8c0ae8d4121de3fe487e81ef205a0fc408290ff0326247c09487b910b108ae7a3822b1be904b67a38df5025a08ae0b285bf025f05740f0902c825b37d401d822b025e04b40c88103020a3e94a098ff884570a446fa803b0f6e1ee43cf879524be40b41158ecb01be022c0c8819b2d063fe2115cdf5056608ac861525f8f721e546fa803b01ce01b292cc07b058e48da92bc07b00ee3a9a92ad1cf25ca59ca929c2892cdd3df67be8e1aa49f1c3c389866080d71294035849e91c31aec35c8b4a8ce31ad447040598ce217bc02c524988c60012922c23b0cd148ce13d837aa397472c2ac481d873e207200dc01b2dad48c61d195969b0713846c1522f899a11a2916cc8f0d72326a915cae70af231e2911c6db283d487602b861d2611204690e92f885ef03b417b8811041d48761d183ad15b1486606f93d09f2315fc7c847018746238491f92470e0242aa59ec57d0b0a2cf2827c3070575409610395ae9e573cacb308f82a043409481086e5209d409637686e3204943a687190bf0dce43a2909cbaf0d66) (q (ReplayFast.packedGroup 6 0x2b6c673966b18160e5c9ac4adb919e45743598f3b0d962a3c97785ab15b64b1c2ba8b9695b70e5c60489d386221a1ca39817d25c926e68aa91b103e24a4a1e0c03718ba31649648c3f0d660f044e98c3f15b60e6493395b111ae15c462b926f0b0a1e1c1318c5113722f9c37886cb0d9a42424dcc9b9185a1b248c591e921aa0e7499149d395b60e6462e86b326c2314a1e0cc592592317401b8c5b07820be6285897f0622274c17c43c198aa1acc1e08721062204eca2995b1048a15dca798c5107da4cec19c4c5b98b24b2462e803718b6314c35983c122aa4d7c1ce936498bf0604188915524e207c48d84c5b806e317462c92c90d664d541e0c721187e0e5c5f38c2d0782393a616c6cb0d9a59ac62d4a7f87363f2a3d5c4670d4d1cce66d859f0b5633722a8c09b0b32070a1bcc14b061a0eb41bc8732844f0eb48ae9247044e47521bec14b22610de640b8fd3103e089e2cd822706f100de01b8ba4844f05a429a40378cce0df41138b73006e15246778551163233cc655455198e21acc9338a2f2b6223442cd881f06f205a42a885351626328c3d58a7a86fb089c01b8c5915b64b246388c3f14c607f462f42278cce2d7c2a4803716e6089c09d8c7106f920063b9917686fb1c9c2cb873f11a2207c1bc8169038207d472a8cab145e1acc2cd95b10a6a1544651422794fe316201bcae90a9230b43ac8c8316e60e441c98ba3075a0c34aaa813b0cf25a4493391e9145e234436586d30b36227c40f83091942337c2858535228e5b740b483dd07da0df43088fc7044e09fc97b8801006e4ada66fcc0b19be339a650c5ab1941337eb8485fb2d624942641cc8314ff29fc1a38cde985b30b41c88c3ea6cb3cbc8f486cb21214d569aa95b0a6c3160cad84cd38d96334a9afc5812b61360640f925b06ee05a413d8d80a123316c9248c5099a732749248ca8961f166484845db8bb6334c587535b86e2439a9acc2f5279d4d56629857518a94b8697096c319d9317e62f9597187d334e2c1857919a54d4636c86db01b531c69d98c71187d4b7e01e8d4c98e34ecc1d68c70a5bb1b64adb84c9283d21fe96f941e8ab721fc2ad4cf399e62a0c3d58c5c98af2b6c2bf8c56a4df2b6c2bc8c5499df2ba46418cef194e2c5453f87ab18b13cde2988f370a1e1434129824d00692ba657492dd18e14956b5c932a8c83192c32096fea1fb031c06b8216a1db154c92a4a67a1fa299c237846d1d89299e87684731d912276533889d08da11cc6be50fd9d9643f423890eea17749bc0e2420d8b2e026c0e2817d21761a1ca3e824d04194d2e09d95e49d270e7c10395cf1d254ac658096ac97e34ac4638839717e14cee09d933aa48b1c4438a9244a6930a745a450e583d2439299dc71527fd4ce64f5832ea187062447887d128f925b64b690c29e8f25b47a3427d92da09f26b1c96d1ac52eee4b68bbaa0b725b482d499192da2642276c96d09d93f5e4b68fd6885b25b4216478b92da1e2a415c96d105523f64b688fc852725b414949b792da26da997c96d2b2913664b684d892cb25b44b2482992da20a247fc96d11fd091e4b68246802725b4009532b92da530a992c96d2d11053e4b6814e841b25b41064cbf92da32fa991c96d2e45313e4b68c4ea1a325b4868531792da517287bc96d21ed48a64b69228a60f25b4b2552ff92da587a97ec96d2afd4bee4b695dca5f325b4ad652f792da558a640c96d19014bce4b69550a18325b48604fad92da3eb2978c96d2b1536664b68d98a5db25b4a1a52eb92da515a8cac96d232945e64b6917881b725b406d403592da00d28a6c96d2299455e4b69156a5cf2c041b352e5a5125142971c3712bc944a68948afb07362fe2970c6bb0d66303a96fd1990cd14b761c8839515f52c362c1858116193916a02856a9bcb39146f25091813653940e284512121176e2ba85daa5b709ec35452d18d92026c16052c998ba19e462f4cad995619e465652c78e4e1d02961c12523bd4aee7229558a5630e4c1c88bf89e3b0e4478e52ad809a013ca3e51fdabe647f2954d2a107065a72951c4d30b794a86360846304c21aac2fd939c99b351b4b78871119b14a4e2c6929293a704ec4e9529392da0604949946b026e430a66cc58b08c60984b66856a99a333646688ceea53325b45dd968f00694a4ea3e831103025bc44849473224d27a64f495e70d3a275a132c96d08225a740c28264a51f1c5c944c96d265d49ee5d1927985ea2d22938c68724e149d64ff92f10de10efe13d83be91871ff45d146ef91861bba8eed1dd0b990fa61428599013649d41ef83e9282149d64b6961f006a0e0cb13527192da275ca358285177549beb1281c6a4db077c0d6821683170e0c0c5526992da04dcabd415392da1b0c212828904f21aac3898a6102a537ee07c8dfaa4cb09b4a554d79af42055a533ca671af1497e1e883fa9d0313fc740520584aa1b1cab9455588da1552766c5c51d993cde902832e9d1b04eca2987152db924d61fa85ef1d1a3cdc49a52418b12520a7cac5a31f29481638a8530a4031b0c3b251e781361b2416151bd8d8e53d28dac3a51d6902a6054806e8f131e242c191b4860b0aac182515f83a2082a4e9c5d713a545561889468a2a304ecab396dca26b53d409f512bae0a5122890d2650a0d440e2bc968aa1ff1fd4388946c8cdb) (ReplayFast.packedGroup 6 0x2c1e97c92b6947f2c1c51f820716752bbe02a93b094bb593c0ac484f909e2bbc9b54a37946e0e6c52e536f95b20e6c5f2536d98560e5456c536b909e31da640d55519012ff65fe839b15fd49169228afd07362fea922c39707322b22891d12318e60e5457e512f8e1a4912891c39907222baa24fd199093d3896891912f087238929b2d1131c0a10e488653458e2a0c8c9a253618e2e4b4c2939650a6bf0e94873463580ee18d217fc2ff22a1412e1228327209618429acc5790e814d5638a9345a2fe376a561cac30af22fca6edc313181a101c97b4cb59bb632d299dc50d18194ce62148386a6671b2c9eb4b0f87da2c3a63dd33315ea0e6463d533387220e545834d298aea34a2683c13b1d1a5b7412c8d06a62f06048d84121824245e4988c03307ca455a965c59126652cae2bc8c6a8faf474479f88d105de1f5c59582c29a074b2c5a64b339666161468150a98b0228ea597d0a9165d4bc655c8585175d33ee3108b6c98cf1c943938c66965f33ec2c28b2ea5cf1c5438795ab249d34960fe8a84877b512453083bc995b349465652c98e7a0dc2114c0eb04514b061d396008307060c960856b0e2a585a960c1830ad948161b89204a1ab585c8d84c01835643545834b09a08e2ab41cb8aa6863f0c7c569839716110c7e1cc839b1801048e18f8122a56f0ca4198813725ed49de934832ea4df49a497b832a995f32bc2c1858115f91ece3d98bad0afe2ac2925c3a52871465e194832b0fa2492a679c313267131868cb915695bf33cc630858515bd33ce2c1858115b933be679858319dd424684895691771494655d85851761384e59f85851a1d381e0be92ff038a0e340e080910bce56e49784133880a04ca669ccd30579105e1f884169a0f09448a64b378d924ee250aca15164e15dc59b4a158b0a15e468349499292285470384411c254796ac28df5087e43d28dbc113236144c62c2857918c52cce5998577164543561cd8bfe9a0715e468150d18e421db263fcc7f07220e5c5fb4c7f98060e4c63f50a98b06160459350918b0615ec55b504787360e645a34fa796b61db27cac587030d3e4e1f88d109cab13643304cdb8c2e336a718c4012e4934c6a73813e99c7013c02981c698a317ccaec83db2131302e2018ce2922f1014b9241338b2e19ac36289172dc204cc628467799661af460146299776159a310c67719ce18842c78c0b127619ac2f986bf2272590c3148523189d188633b86210d7e302a694c5811a0d188639c8c0b0cd658fc128830f127617cc12c8d630c420fb4698867f172e2e6c6948b989a632f445df8bc71a5315d4b2d4cf3974e16145594cef8b022ac2676c6c72a0d1f3e2fb87ce99d719ac4994ce9818a036427b46778cee1cf43bc46778cfe19dc5ee4ce78e7a152a671c5f30816327a670d0fd0bd518a600e840b18a218a266fc5790b0a341266ecc0d0a613146335964312761884388870b18a1115ea978456994b32942bd857d174d32966528bb899b7148c38b4cd783d24d12669cf93057d18a649d866b0c52188c20593168f9f17e460641ab872e0e645684175a3a2236c41c88d9112e23443eb88d3040e1c642bf839923ca173479f83c7096203c40ee82cb23ee4b0494a86bd0112411c3e587cf2caa06ac082817498a71ae47d34c45988a314c1ca839b17dd3336019802104b532b66948d309957142c2c48187022615b2654c7110acd329e2ba8581175532962bd85811759328e061931095df0e645774ca18a161c5a64fd14d189d32761d883b301b5320e5808902981b04f46064c5d87b6425262dc5bd18b307ac2b64c5795de16ac5784c55862e4b9c1c4492f893e24bc2524c5387323112628d05b0a6130fe2d59612985b1af47184c0f8af20eba606c1350069302e39e86669813160c2ba8b32980f0c5c1c48b0106d93016136963497f30e743fc4be78596054258ccbbb11fd2c5e0888368962b080c7ca4b0d87323f5257dc113027d2b6e23081fa958f0e746c2412d961a04b466649b988ce09e21e0c1ff10a1097612e80370782329c6568cab0d662bec977871924ce23444dc912917f256c47ea97170ae216142bc8c9f194a32746518263158e0e74a2495f50d820a3486a90d0958f499c467915d23d2386c66949b993720e74a2543c18cce00dc1e0825d15b6499c46d8839158e2c647c781fd15052b1e93388db10720e94517859b23d21b2c46988d10e321acc3668b170eb615c49e782f517ce2c547c09147180e2b1c2c284631809301e13192ef25c92c5658a8ac70af2302a58acb150af259ac6734be78eb6301c58a8fd5172d2c5e4bc8e3d158e2c56b358b1695b733b458a83990cce0e9493391e911b61b2c366883919d64f3cb3582f5181926e693388cf22ba47a470d86cb2cd632a23a1c15f2151097601b92ef062209740c089b884bb199c01b83110e86514c122813b173e0f04393825d15b632aa12ec03706221d0ca298245027657945cf83c10e4e09746748adba9e60fb499d96dc84bb499c467915d151e16ac6719267119e20548ae88d1113e091409d87270d663ccca79830922e20fb42f687052dba46dc9be850d04ba426467047438cce00dc5cf83c10e4e2b6c6518c9f0e864b8a56dd267119e45749778f3b0d962b6c6748cd70aea274c9709277181d2b6e467915d1e761b2c46d88391e66)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42ea691cdbb277240a214cd0b120d20a647694d138142030c8b14c778302163428884670ad92a5606c8f648d4318043f98fa88d2f4a243508697019644ca407c80f075a2a5463b4cfd9c3e111cb038e149887381488a843d22250af6b8d82bc97fb2ff467e8d2295ff4f9457f4c3198860e8c1d28c3099fb0fc41fa8d1297fb0fcc1fa8cfc95af36b435f92fb1c2d2a962c38f8095472b5c5fe4aa1954a2a8c91e8aa0a9a31b0411054cd8c0e28faa37c7112abe45322a0c2f50a812a2e54586b50d722a7a56fc3a515bd4ee621c902a9a0315fc680536f8e6a152a51bc31125ee1fcc9b748a18e36228251aca35146d0ffe1ff8adb95b64ee2655c46719554dbe3898fa925ed1abe26884c90d5d44ce300945b233e1b727d4c4612791344630086ae9853570c2b44c199bf240c40b18fa8982b306435b86b50d66305260ccc1918521af46884c198d721aec60c50cda56e0934129926e9f27140c7cf4d219f2634827b1c71b2ac93d5630e86909be344cc6f88e269e57119c97b4f118a5a594a784d49d2b7a1aaa781c2dd2b553c0602b94349cd7413421e90489b533cac0b281631e1136462fa86bf132135d6a378da894334dbc5f0463b94323c0431d815f1b2135b66ba8d6d087239ac0018f03032a3c427a9d49d2b7a283a780c1611e023c0a6cbc443087a43326c8cd911b2d3c967b18f551ea53c8e5a494ab0d7a2e52781cf2308723c92780c16502c63c0421c8f02a2a300c42094bad8d824ee226dcbad09b613845d94bad97aa13745d64fbba086383c0b18fba9bb755546ed9150a98f168c5ce54c3898613e2a60c5970b321032a5dd6611b514fae9f58a5aa9572e545a48ba5155e1614637c39b2b6129d65418a7509be29f21a3cc9b153e31bc1a38d2ca93f17944a4546f9f92110c7dd4fbf8e2a1434606832e953713d44a44a8d8ec617aa544ca8d153613745444d43ad62350cb3744ed89da446a6d1d46f1ba528666d18fbf1431369612e8ba4943328646d2541da5ee5072546c4db09c22a32a4acafb0719520eb6d92bd01be3b2a87dd4830c5e18c487d5483a10218b48455477a20243cc2398ecea8df420421e9084a8cf3e641c6401180221aa2a32d1990c92283a641d35d19055176a2d9183002218048cf545b8d521aac0429288a8af2abc0938b96a8a30154698544780aa104aa1dc2ad0719490e8ec924322f950de06f80e71cf950d6a238412a86700c4010813ea85f1cf42a4542d8c9a08eaa15c4f12ad63eb2a14d2ef0622358a959d2b30431509e9f7919f0475490e32693ee9bd300ec01c80029bcf379c21a8de89dcb039c107494992923b927dfc44308723efa630c7110e1a31828f2c52d065d37c621e913a99ef33dc8f28447088237c28f2cdf9088643ca693d1e51a4d256e4ad92432c5637d26edc52d07fe376a693cdf9220210f487c45a59a4e16922fec7130bfa17fca0ecc0d06554fae5b7814b17914dbe33a8bde9a5721bcaba45a59a5616ac2d25243ac1610d46f8518d81b2490a877c0fb09ed34a6194832b00a6463268fc0551c1200c409f4d1b8eca186c3474cf7a20237d422290ee95df578412a8aef0661232e38e88cb11460fd4304870319ed337e6948d1e9823337c5924acb959616146084c13982616142bb8ace98272b242bc8c12996f32dc2c2857715e132de644857915d52bf69f58cb10af22bf2604cab50aea2aca57fcaff0af232da596cc091a3615e4596536d8af215dc5904ab7956e15e45e55131a982136462746f98df21d02570d13115ba15dc5704a7394e64db23e7c7cf26dd50461d68e1aa803020c03f9544a7ef06141c64b0f8a0e097c0928b0ea7cb160c9f253eb8b0a15dc58153e78e260c5418986270802102401a49859e162612669c2df19a54f962ba8b02997315e46614cb5997232d29f0d61922f110b6216954104aa23f4a3f961908164bda9edc38d14c223c27d6ce3122f23eb29ebc6c52c6e5b826edcddb065528d61cc839714694f5639e93f48a3f160428f5027a786409a9e9c27b06ed0bfe17f9512a7a34bdc19453cba9664f168f38dfb25a14d9e9c09366a7874544aaa8403160d4f0620192f6a77f0e643bb51f1a3e25ac4a2453b79a8e4bec0b65027aa2604ec8139150a76715fcad852fd887237e254cd5410d8e188c3898a98a153160c8544ad787320e5c5654ac182b652dc99696aa9533487c97e4a7387320e4456b47cf87320e5c560444ba8ee27dc3e7844a91fb560447e83fd0e2608e251fca3f153229cc6644ddb8e2a376a12ec73d04b9274e97789d2841b04ec1064e9387223a4a9d4c73d006d4a4eab79292a4e355bc938495f81e2257a29ec72b0a79401606f9004936f00ac4db538981664e22991c0ef26453eb67188fac99033204683d5551a0d49962ff9264831707a40c5466d8d6619b242cc3df10b138c62fb8e309cdf01e4737520b86ae482a8bfc50d22fd203640686a8a437016c90d4e2d80b6531a37fc58b1c591be637c86fe817307a405c42478b16091a9d1c30f2e754e66269979080c70b340314cbf80fe32fa514c46f145126de00f89b6a71302c4afc538181da5e0a012c1d1004903060eb80c0a6d71b0cb8e45338b1614ca4f8c2d713e14c8e0e896e8a5f3431cb434fb38d863eca276d55709d910b6aa0842c91fb550447e50f7a18e4c8a59dd0c721ed) (q (ReplayFast.packedGroup 6 0x2b462f7907a95972c8c5684ac9959616042c18ac8a07f09548954ddd8c06377270fc58d1c3d3646aab8d9092531afc49442438bfe090a7eac57326d92a6612a8a9891fb095447e4fa98c023ea2320c7390c811c061c887009f6b1cac7da4c5fa5de317a2adc5790ab53e160779184926b19ec49a4e2b9c564a627c1d2a919b124a606c8928997f03d465f4f758d6648b2722c28926d6108469c801d0042490472187131eea51ca721c2790f7211a23c5c03102621e2a647cb272d16323a3d7c3110f5e06044b6928e9c5f0b34a5f4e2b810202142b54e078b022e5a48ac58107e22452314d2fb0c5133e60728f8499031adc35a8bfa97ef16c423291469763340c5df44799f8a11e4577c6cb2ccd245638c88b111a2447439f481b81b2206a18cc597003a04e485d42438632090a406c7190e4254f23bbc1ef0a69188e2be949a8a3f43042cb80350a5a381a276c4630fea162c13c8e2b09a6035c722447d8512203217bc2cb07860bda210d36b00a21f0a1f4c58508f905b67218ae080d7118c3fa8e2b2ed6131c0354067873e17e439e806702da0c3c90f954109da0ff42108a9919021a4c39c88ff27d20fa4968416d873e019c18785f9243e550427683fd0e7a32040b68cf90e724fa20b6c30f243e550427684210b32026c8f3862325a24f140e182db27ba0c1c47f816d01860f2a033c5f90e7a0e7caa084ed294a2a641fe8693122a350c9ea8c8119d6499c468886f0e1e0fb4aa08777024a04dc0339165185e147c61847778e7a38ba2fccdad0bea1cf41cf950900aa1b1caa085f90eee112c9a98f0a8eef542457796530e72536a2fcc39f2de61cf4349451996962ec45fb8b8489db1c4c2fb85f924ed0e7e1cf8c81285d0e7e1cf8cf90e7213b428c94d328f914661cf8cf909da0c3c6758dad22360fb427e926711a2236c43788390eee14642c18aab155a2af47c1927e9f4f54bc8dd4f879faa2ab23bbcb871f0e1dda276c39f19f20c3c2764cf98e7a4d9265bccf9196d0e7e9ea873d2aae0e7c6d683ed0bea31142258ceb24ce2344467881f10de45743908b5b1f4e1b2ca6787f504f64b541bb837b207e2aa296acb7704be2de281fc16b16c92cce2c38568873f0e7ca528315187a0edc0ac837125a90e7e9dc903f188a4ee439094a50626542465593eb073e2cca9dcd4a52772152281fcc45182a33bc81f53eb988a305481f52d5a7d63e7a893c0c325a938e6a2992131c71344e89390bb009e344a4acc083127601fc4ac54db8d8a17cca288626a9a717d4a288daca09f020c03f80bf0196413aa5dc6c32512020c15e4959817a2562311c6c50d26188aa37d3e32a8d4f9605e8a40a7af2afc5da808916b14e5669c947c90ff17ec43f50c387323a02559c311071a2984861477795662a8c5268777170d245648a840127ad449e4849126850316340bf82809a132a2435a8d08a5fb4bf49ca521399024f0c683832119b520761c8881c9bb70dc46ed4c95a7ca32545ec51dd87220e645554c958d6a484a644c4e123b9321e14794f719e5319635b86b316a52bbe1b88aee926f09d449b96f695e31ae43598c6494db08e4194824d28390f06101881c832f065c5368c8707823252537ca6f19122bc41e08c96a7cb1ae490953c18b1e58629dcd557081636b2724ce4916ae1af45d953658d2624ca97ec5730afa2eaa604cc090af2160c5db4b0597fe2c143a048518cd644e2377c6ef10a1392635b86b5169537ae33d88ca89b31364b2e4de7818a13e245fc6b7117d365e6f58d971bcd334614493da97fb43e497e90f2922b1b1438992f70812189a488cbfd19a1005e26e8016920f24444838e4912294d4e14382bc984b560409e8c24a61b1aa4355860108d148ae1889223a8fa51cc0d987c29a734dac02687c29a1b07f45454a899a721ae46864a75951229d2899c03d2f7d3c2e2018c0c9c8732dc8a48afc99f30e8c57e47aba8b6020c94487ab006932ae6558c0c99371884ad84c259e1644ca601ccf90aea1604682463f8bde18fa5fbc6cd0de12cae5958ae497eb2fd435986bb17ed2fd65fa86b719350e7e57e8c13142a32dc570839f0f0929ae33c8de515d6390c53543ffa5de04f460686c107fd069e0fe81a695ab2b541018c2497ff2ffc35b86bb19952ffe60186b317fd3d8635c875c9b373d846cd51c3a93a52d48a35133a512328269fd5af294620c4365881f1a7e59ba61cc39705ea1bc493f93cf0d9a30e286ac39111621d7441888271f153c962cd86cb21fd26260c090d525250e26a5b91b103da0e2245fc397117d2276792889d02c2262288ac6c10b32030c04991c3094a118c7a84789902230c4407878918792b7e56f8cae9a3f14b468f5113a93a4d4c3534e059c0a44342219114a20b36a4068503b902215e498683a5075a48aa7a4cf491bfa059481a448392aa174c24185669b5336a4a5d8d9a9e9f381481d81651e9d2c8e35e8b22a1631ccc7015001a6ca40046fe843f2209400622284371bfd309635d86b31849380e7a69039200223b470146978c061a5a7c0c5431a3d102e20593c098e717944b44c418bf6488ca7b86ac844f089c4674c2f985e0eb41d28c72985f30bc1d18c409ed751bc2984f65a3523ca256ac6b30d762b52769cf6b094d1a5e94486970106516a70fd56f177615a270bc4451c2b111c8844d139a26) (ReplayFast.packedGroup 6 0x2344302868d14de4d6c50aca7310220e8c50a4a6f8e36311c6268c2b15b21acc8814985a2d61b0427687110f9f1754a36473b961205b439e873b0ee64d0c2b883512bea1c843028b052b620e9456a970c86a31f3c1a8473b8e7a181439d8a3f130a1cf4302868d076e29ac62289850e761c8439f88db1072233c8ae88d70f0e0d44595903b1872386c5f54a6b86e24d7a4c2c73b0e7a1c84302868d02da2ffc5ae8a3f06021cfc467915d188a0edc3a0903b130a250c8658579253e331239dc16d0d821644035871128da166c51785ed0e421cfc467915d11a2227c39d8a8f0f9e0d443ab860907da174c8dc473b873a05b4360873d0b2201ac388969d296e1cecb3d86050d1a2d741b897028cb329cc1cc83910cb20e94b248af294cb33449ff4a3f956628ee1b89718880f3a7c31c8ee884cb45fc2859241080e09924a1c7270e7e233c8ae8ae712862c2a50acc3b186a1acc3909358930b2fbcb7689438bf607da470cf3b1e4a2a3a407d0a3101e47a2446c289077920361468b3a8faf0a349ed47b3a4ce233c8ae83ad2c922f42381c721192e2be4648859f0a0e33940c9905687df56c435983ee8b630a24a2592a119b1135e55b857f20d90fbe6358ae518da167c75b8a6486a3499c4688fcb2b621acc5f643478a16089e3fa946d0d96135a0fbd26711a2207ca2083770d96065e13d94ce82db18140fb82270f66066412283ef0eb23ee43ad8605049a07dc0b6871b0e42499c8b888d1119e236444f888122ba225c30884fb07da0d1c790880d0e0616c41a8968b032d1c0e38d860502da07dc1f7926711a21ecc0cc82450eb21c848b888cf22ba13ec406875b191e1c0c3eb968b14d632123ebd267119e21e438187d6901b1d6c3ac8b212d16322a1f7c60503321ecc126824503ee05b440696951faa2c6c4c2872124ce0fbc8b888cf29e645741f684fb0b6234041a8480d8c0a32523d9c60503ee089c30281f702da1eca3ebca3b15ba378c58e47b395621ecc5a588e118dd1b6e144966b0db60ef20cbc19714dd16c6655924089f71b0c188944d05122b1a0b6c1f7044e07dc0cc824509f61b0c39092670b62203446888cf11b647a440f915d10721b2c44687d71f7245c46088d852cd609ec0b6488d83ee1acc5788b27196634347c7480d833213ec12682530b0e07dc361873d0b6247a451786cb0b361eac18a96df27fd1f5e0cc82450e4256c48b891230bda0cfa3dcc3f504bd16c6129839d207e30ba27dc199048a30540fb92452d2a15c4390926711a2227c27d85b115fa304c50a8ae1074a1e122d8c2450c220fb4666873d17ee142c825842b04ba1a545fe44fb995e2b245978adf0f090d4693388cf22ba2b7458f8aeb075a47542d58b1c868f2c94b458c8c83ef1ae41a386790cde07dc6638b90868f066435c824524ce234444f861107e6097219fc311051251cc7218a610062062215ed5e52e320c449ed419980ce06645d782bd00ce066463d939518010af6033819925e20cfc0cc806725e2019c0cc82bd18ce417a19fc621057a56c218fc743067d0af635e82bd068e0664033875706a20c3c31086b10eb21c8418f832f147e0494acb89fb0fae0e74a268af486a3188465d8cc90e4a168c51f84fa868f0af435a819900ce332c03383470b6230521a3c19900ce2d049168d2d1c762a2a18fc7570332019c5658c23162a307215ec6b50e7a4fd40cc8067068d06660cc8a8506a1066615e835103320c3c197880d0f720e641cb875b1a722b348ad83af155218ac18f42bd86a20664187832f101a1ee4427915b11a2233c440915d07220e644a1884f188a04f4ac0875b0d8652ec15e82871956196462b90a315de450218fd129063e0fcc7bf480d86a20664310880d272a4aec551480da57622323dcc80d06a114663928de486a32aac56793950f7206641a8862124ce56c446b8787156215e45d5947d027a5604977830f0a1644c428c8bb2959f0d44558819906a218845c28b75246207f45254aab83321ee43108cef2b611ee61a8819900ce1acc59387b9272a30523dcc62100ce1ee47ba8aab15151ee63598cb28b630c5c3e1936b28e651340a28cbf003a07a40c495bf0f7216c42328ca8955707f4918435186a21ecc5554351959e2aac5918acf0aee16140cc8ab528fa04f42c79581272a4bbc8d0830f0a16309489883511bba38ac2cd8aa7155a2af471b9250964715dc2c28199061e2c8c3618239065e560415e904f050e3efc6559131196e28547978b349647188493388d1113e15dc2c2830f0d721cf455a8b23009618242f68ca10e724942591c6b907e652aa567cacf03312aae5558198959f33bc555c6b919352aa618b8e45159e2b4c549c7390bf63282542d245272a448a0ccc1990e7a2a149fa91dc950b0664406caad072a411c9ca8b70840309ec549419984020664113c67917650666100822716c21c9c5c2873f11b620e4468881f15621cf4ad88f8f03324fd492d8b74844f08045b08727170a1cfc03386b1182a236c41c88d1103e4e547c58b7484031ae410086790cde07de11381f71721089e2c28abc83ef33ec55e898d131607da100c73d040233bc2c2857715522ad49fa87271556089c39f42018d7256c20fbc719150a0e948bd81f7040220348ba82cd097e554a544d09b086a374251ec6b3151104a685481291479))) (q (ReplayFast.packedGroup 6 0x9a23fbc3b7200230743fb8c4a984723bc3478301150251f42a2832f062a056460e8431085e036406390fd0042321c6d4809d27c930761db8949200217948824c13a8fa0edc6388cd50a8a304c8b5812d14c61b0c98e85bb1e91304e5249457150523be2a283710e961d44347812506464cb44f5884b04ea23bc4a485dd24021514425868f129217742f284d515022c1658293430b753006519858314992eb676f83c302c637b2582c30120863eeca388e0f21a6425c6a78a6891df151466a8a8322d604b49ca8ae917462d7c5c18ba1192a23ba541d12925c22abc5cb8b0517312a063fb87fd17b9135e1b8874b0ea229f4347854315020c9c190884b09ae25245d684f089af0f04920873309ae2cdc79b876305122234a2680c519a5135e89492e1173e2e2c5ce84d71ec52a061b8854314fa2a04920947d04361a3c541832f268a13c4545cb8b09b657bc6e14a83876e16d410d873318e23004835910b299a445a540c3710e960c8c09e8525026a4a3a531ca831472298c5408a711516304a60ac5912685304e1cc88ee980341048098dc52a5a41425ffd5b91e5129f653e83710ea61d443a586bf126609641908cdb0eca4fa42c8854497ef14b478892cb0a8922d606188b4902320440688127186129f61b88753227129a65208a47221e29621e0ca7d149105ae53d8a39078205ac53443fda8fe095438983fc97d72fac5244bf597462e0c93a8b4897db22745ca4a7d973a2d7c5c18b731d262e621e0ca6314fa29c453483c114712fae5238a4f148a294452c8a4b149a0e44282865296e33b1c6bb84391d892d062c987712d664d0c0504b35898e1b72546c70d15192cbe84084bb210d2cae31091e8964f518494182be964b1a243aa4b2396a60bd45ec4b21a042413482986e720452c7e52c8a4105ea291a58ec25527bd2c6e18787370866477c09a8ad527bd0a1614290b88ca716043294b17858237ec1614b15aa5e57241c34b0b83be57fa582c5831d0119de6408676893f127c6cb4b038e6e1dc43aa4afda96a527421783e50acd2be636285f500d52bde5f086b716b12bd60278fc28a0f47142834af399fa561a578c5f50fe917262d185c929523c5a576d1f522712bae366930288af08c422b4ae78802102497944a5a5f61292572d5f328b926e630089b919a129ce39c8a7295c3199c34a906295b31c6c6294aab84da2aaa219c30f15b2477c219824d27bd2b7e56f8bb90aea2f2a56fc57328852b7696891e707da0b6c9ee8d4695b30c3c5678acb065a1f4456ad5d523da547c1b380d502ad2b3e18793df23be04dc09887ff2ba92b361d18b72959727ac219c4332b922b2658b95d488670d9c1b28433271d2b1e76984f095871acc35d8b568893294c5278a57149211245254951881a16ec83089511d1d00be017801d0062327c2a24ab7a71e4ac2559cd2f0edd2ac65808c2895571cdc546c7110e2a5bfa3bbcb010eee1622230c46129c911261f9844900b121fe2fd86d90cd221fc26784c3151922ee45d86f095531acc6f541f3809e07ca253d19920de129a2c4c5890a1630a2542ca330af22942539cf9b02225752537cb8716123e1a535cdab23220982532c2870e7528fe142831c94771ce418793a31a52045c7cd83670c96193c32296fa942b372c3228154930b5c2435686d92bad213e06c82ed1cb502662cc80991cad12a60b6873d1bb6213c360816d130a12a42f39176930b213c360898502d912a639e8371109e05b4302825d0d2a12a46938cf701324c224c2c5e322ed25b614392d089531b042cc91930952506c230944692871b048c986a72792024c13e484f8d8205b439e8800901f118401a480d81361b042cc93c525a2479ca5981c305060a1c9ee8113060e5584ad084a88f670a242128fa91b322cea3c4d28b22d11a3636d87110d191cee2c693b51c551c0e8a6928e8db7118ca62468d8b32118c3fa96f103064a8a32cc1810b1a51ac48d896c87df203497f43558e225d821a8caed2b1d07de8f48f25145d05b6a57873d02da18141f781f706221b6c51f873d0bf628ec13041f78cb2499c467915d03ee29cc1a883990722315c547435183ee29cc1a8865907de05b41aa8a2f2a06213c1ca85ab16050d5693388cf22ba1cf430283ad18f20d54365880e83ef0d4493388cf22ba0fbc2fd816d0e7a181438181f716e21a3479d470386a2196493388d10e7a0fbc0b6860514de28548f4868d8d960d5600297092d620d521a8c6590e420fbc2fd816d0c0a31141a881f717ea56c481d8ac3145e315ca8185790f0a325a1a8cc450cb2499c468872106a229bc50a8b2b0f0a2d0a32cc3ef0bf61cf40b686050fea089c365850b23d230c43c483f527510fbe39e816d0d821cec346877323160fbc188944b0512223454a93690d560b7c246842487df1cec0b6873d0d1a1dcc8c58571166e4704390873f119e4574468888110de0fbc4a18659258e1acc5ea87b30e05250e346816d0e761cf43b991c1231615c41f787210e7e233c8ae898512850fbe53983ee8d1b1cec39e816d0d1a0c442d88a648d1b1c8439f88cf22ba2a143469153130a0e641c88f3315ed26168a98b5b1616386c1ca8c7c8d1b2a140b6873b130a1cf41db86050d1a29ac4a1c72102da2d6c4a191e917221acc3668cb90e812a160b6873b130a1cf41db87210e7e) (q (ReplayFast.packedGroup 6 0x20745b9429998e20edc1e04229856a0c020afc02306e204a439a832f0e2a1c4c9c1866502be0a6405e83710252008ca3e832f27061514a7a87510e2a39b439a8343045256ac06280d916b60c7419185e50932506a191ce051c2e38042208dfc863b13d42dd910d1c2a37f2114c5450b260cbc3329199062a1c54a3e924f09a24d0c2a285c102b2064431585bb063a084c2f285d725d6538c16291631ee62d6c88691071bfa4424114908c863b2d6c8348dfd1f564b7c81a4299817a0dc4094802328fa0cbc9c187510cca10641a182991e262fc45d18a4916be2e0c5cc854116910a66a3e8c71065e0c540ac83c0817b0dc43a981290ea202f42fd821586421cd442384d718c225dc06c823a825b07f452440bd817a0dc43a9802302521cd419787150e261994096815f87b650c484c80d92b5504b638a854328fa490419c815f09e2086c54540bd86e204a4011875302d615143a880bd0cca04b4011947d017a0c542a2871502520dc43a9866523323e540b58751042a51f42a28c15076e2fac2dd8b5b1e91085618a947d0a8a1c5433291991f2a10640ac90fd13ba17942ef842b25ce1d9401086cb0d864d0c5f58fc3113a2e9c5d48bab0b5621f20b5c7350c4a31444db827105d60364a188f26825b10349c59431089e164467040bd865e008e1b8812906460c9c996812d0ea61d4409b813b0e6a05ac14c871726223e942a2913f017a0c7428a96b129ea17040c88dcf076e008c2f2977d2002034461b8c312d661b041fa949917c63eec3a38a5f1ae24b7c4a840238046252205ec73502d604ecb5894f5026e258c6e783b718e2085426c96b30d822d24a4c80bc89b31cd40b58dcf02760a6438b93110a2a1364011d1990476133c011940b2b19136627e873505323c548ab82eb005656dc997859b14922d7c5c1926317310a663888965019656aa10ad5432d023c0c16e82b7060e031c10a80fd05324cba0b5c4d702d6259226bc7172622426214cc5a91df904b6193837109ae0c9c191837102521cd43a98751053204b4ac0813d09b104b668f873519e650cc2a2812d0e6645f48ab954a8e8f40f421f8dbc8e6750cc67989490856036487e827110fd0c7613a842b129209dc4aa4299864e2fdc89f427786024f7407e831c825b1514092812d146a2a0a096ccd5024a04b414c86b104ed0a662a294330e6a3d0c28a954a84ef09dc5388a7914ee430c51c40bd817a373414c427581b24b3a094c371025209d43998e6c84eb04a406492ef01960ed40148159005609d449d80bf06e2085c3a389070ea636a23a3c37102521cce19384d78ea605aeaa1895882bf086c6388ae909ae1ccc1db85b502d652dc7d78f4d02be40e226bcc71076e135a26dc447087637fa26bc21b0b6a42c21e0ca4916be2e642dd814b1f5509de5578b5f1a4a2e0a094ca7d06e21a3c09482770782015c224881128691126190824d0ea21d2c7899254878304a453e827706e20f0426b832f062a05642244489838e2c2c0e244498d1e52c426b832f062a1c54a3e8a8129821d443b284890a8a4d1426d84f11c423f246cd816108922952244d4c10a86103424e8489038e42ec2eb94e289af0c8c09d874b12c50f061b8874728fa0cbc18a815909ae4f2c20685430781135e18084d68e8f53041b88323265a04ec4b1840d0e8e1d94789968109af135c5244277825229f4347837104ee0c8419387f70ea21d2c42589491196230ea7a85e511860ae4a0d48cba78e13c2461d4f50bca506c24c96e28fef04a453e8277048a1fda3fec5971e6d1fde5cf8ba316be2e0c5d083a5247909de34783711d1a1ff42a2859304ee51f4197831502b21fdc218842f15fa031c0108b41217509de1b88e8d0a8a5acc13b431d81b2043a13bc7fd15023a34347837106464cb43a8874b0a8a212c4a485e511865ac413b8275063a40040688c31186e0fd47dd48c395023a342a2868f129217943d1859316091ff63fe8e8d06e25acc2a247fd94920c043fe832f062a056426b47fd94920c0499684d796921a3c5d18b5f17062e643fe82f526ed0a666b882992a5a4162094ca7d06e204a426b80570642230c3a5939e9187135c0948a7d0d1e0dc4461837100ae204612d82370ea21d2c291884689af29f426b8a81025252c43478d1f119624d40ac88111b5223ba51ac77122d52046a3e8811043524d600e915091df29346008a4f14ae295449a8a5890230edc2f28d9b1022310a465ca810d1e0dc42a1821b065e56049a2815909e236a453a8b8b1e71230e3a885292401135e5578ba314922d7c5c18ba1073207f41d28f7c825329f434783710ea21d2c26b854511de0c9c190884b11862524094815902b61f448b596c082531514347894912aa1ac42f28a811b5228d48b58129146629345238a550732232a51ac6b1150228d45268a551802232a461c321064e15141b887511186320ca5b96bd02b2056c9ae811d18e200743e880c303c22ccc8b5809f1e1e380c58985ab1621230e66a854515ea45ac0968a6317da230a609c3eb08d12fb62a285df24010b7e1c382df07792bd61228a4911862bd46388b9f174648f45d048c38d1e230c6d44af58a8a17942ef89dd15ea52441de86c10d3a2fb2477ca7d09ae23bc2a283710ea2304c611947d0d1e45ac197831502b21fdc218842f01b2031c0108307013e) (ReplayFast.packedGroup 6 0x422c6e9805b01f6405407b8e9701fa41e406e80c314c612d459790830ba647e4124907d1fba0f0c9ec4a638f1e01dc9c0907d23f2421c0af938f1f19297e35190829473374c07d9015018626aa507cdd702ca4fc479a4943925e250c07e9079059a374c02d80f71d2e00e403b80fb202a037406184bf03a237043c989f12af2486c07d80c701864e946eb49f19ba640544ebd16d1357375c4a8c16512a125de1c190769287113c84084bd01fa41e41668dd300b603dc74b803900ee03ec80a80dd0186250c6e08793243601b44b6cdd712a34e3c79a494381f640540e8892fa10e174c6514909934a3cd21aec72d0eda1b2c1ae48b398be22ae3fc9271073a166c477457b994a42442bd868d15bd15ee56f88b3194a15ec23186c10eb60eb445586cb21fe1aac2cd827b23aa49f41bb48b391662b7c2b89091194a3c6c45e86c111862002204c6890811230e39b836f061e4f7c8ef805311862b52398c731074a1b3485243c188c60f022bdcb7b0af62dda1c5c18105120e2a483d26724620e8c46888db03ea207c41c8551078a0bbc0b492332af923be3108a2e91870dbc187913115562c6245ec17f0a265a72459cb630af62d9a304c60b0c12091456e48af8d860b0c9a6809714c922ae396875b075a1db46c088f288131b1439b824b0be6102457387171ac63ec486c44338e6e0dbc21948a98e6a1522230c8a92966154408984610bea388caab854112da00d2230c40108c122a612a93c485431adc4bc9143054122361ce8b3a87170e2c4eb478b8b2e04ec79b46878d0e0c440be961528761e2a43fc7610ebe0244b89973c90fb4f4cb374847830a3eb240ec59f1e0e2bbc8c44811911a513417689d28ff717c47c947f781ce483a3dbd3ad26a11e0630e840c8eef0e945af43bd86220ef216fc31105bd1dae2d18f670ed51d2e1e98471123e503c04647478a46104a2e6c1ff0afe1732399c07b277513f627e8733087e10ec6e14733a08a111c6df47058dc6139a377c54f0b690f26359871b05ea0e5c167923f293620c42e283c88dbb5ac4b3746dba6fe008c9a5447d8e6a2c92210c6c70bea26ac1448dad08fa0984210468584aa019a341c3b720f91a061b780228ccb0c5c7d38c068ca70e74b2f464ba00e3c9a312c43d0a2917465918b8c8b7b49ec1e645a99ae63a9c21e8eaa8a83095c12780348a2b37a403744fd9cd6371a26cc7172336047c99244d797260e8c5c044bb85d65b649f1864b068a1992224c06100fa12d491b44418c425a5221bc747086e11146df441983061a32035c58b0d8213b403542018e0a08046c241838b1a1b0423186db2de2060c38885d112850f069cb892929ed0e0627f865286431c747de431d9162239c45e886308f10c6611b949308390ae6b7182b90ba10b5e027849704b504be32494fc802b038c92c4007802a001c3498695002a2e94003866b24ce236c41c85f3025e2d7c39c8b83063256bc5b989ab062e0a2413c871728e629843db412f802a2e9439080070cd6499c467915d17060c6479d8d3f0d96494c5b94007802a2e94818862116be199c00386cb025e2e0a00aca49002a2e7416b8aaf0afe2e642a285a30e5640bc9c385b5073a1ddc2858d8f063a59045c18fdf15990b5e00a8b9d05ae2e5c5248b990b4640bc2da87770276363a16bc517002a151215ac7891191005600a854316062e645248b9716be0c740a58f1f1ef2049c15a8b01155e1d8c0e0401585ae00543b8854314922e5c1908aaf024e3c7c7c090290b7645ac18c4321802a5acc18c4015973a00545cc42d785ae1a24335832086332e0c18c8ba286432e0c5d08ba30e521b348198bf529465a8c0a28b72863b2d7c5248db517310c661808b4905ea407216bc61b0c2a1d245cc8015173a150c5248b97056a3c7c02994e722690ad609394f5155d00562e082b5002a0c642de80d5174617042de8ca3031a0b5c8164319856a005406c80c7098a40b45d182d7860e2cf215ac2b509a6005215acba3002a1b2c3a485c10cd61bbc5ca85bd0b6a03540c681eb0b16118c36e969d0d821a2438a850b125d00562d1902e800f24cc89c8605206240cc803902b097a18b400386211b76005421f901d059a1b9436b8681115622ca00aca0f002a46648154019abee283a00ad033126644e43029031083210fc00383330f0254a480a80151c69001e8188dbb0c5a10fc00386830dca1b8c80e902d24d63f3c80a943713e1001e31684bd115222bc42187990846001c00c901524d636ecb36901c85331b8c67840158c0a0b5c8188621066618b400a826b0ff622bc6dd843f0d0908de256846d23f5085621a8d9c82d70e04a64415f8f76210c29c84bb2b4e050a094c03f00de5c44073901882430a0c160402386e204a439a8023017a39b40af92130be61a240b58321042a135c38b87610ee247bc09090b682d71a240b5415f80460dc405e8e6d0252057c3a9823728fa0a6211bc7531cda1cd419082b500ae112412d87ff046e135a15ad6dd0e221d4410a4299a8a63a34ac083130cca0f6c9c580352332451c028831882bf0dc4094815f06424e0c14c873523e217ec26b42998a8a0edc1b881290e6a057c19094f12706008c05e87710b26085438888c3056a0a645ad8322856b0564ae0815a85331c442c98735053228d49b88ce3121207d40b48b5f1706)))) (q (q (ReplayFast.packedGroup 6 0x31c007801521124e2c83f83d901ee421406e847300c641e407c8dd3021a0ad484580b723050ad62598704816f41fc07b908508e6021c00783d901ba194405b9083095a139414dc5c11945043680a886910ce1e4c3ce896d121102de2af8b3929a246aa031c00f01ee4214063801521120f640864015a85a52d2007c0f7210a031c06180c5210e12c400785c5202a4bb407c8dd31d2e41e400a908100c602dc0978431225e468a13fc3e3085502de1ec80f7210a037484491690dda535a031c00f002a420406180c5018e03dc84290870b8a40549768a391d2d005606180c5018e03dc84290870b8a40549768e971ba600e407c907907b202dc841806308d6137c239801520fe422cad982cd2c024214239907f20f20a7414b808920aa41dc02b82330e762af2031c0b72106030c06280c701ee42142e2901525da3a5c03b8dd300b603e483c83d904fe0a5c83b86a32116169c031427f8186031406380f7210a171480a92ed1d2e374c1ec82b4816f03dc84285c5202a030c06280c725da3a5c6e984b107aa03dc842846f07b2115453b8856801f421c05b9081001e3a5c14d901504fe29c4841427f9ba600e436980f7210a12c41ec8ddf002b03e483c8dd300ee018407b908509620f6406e80c308e61a8c83f9077058e005491c8803252a568c0eb8f8d2ee23f7200ac297058e018413f94bd044641549928a77002a075c0ed8fdd02323e3214dc07700c203dc84284b101ba074414d92370daa374a14dcdd303a21b4c36580f7210a12c41ec80dd018e356c01c86d50f3e21a444584e508d611bc23a847708e6420c83f95b30d46153c83b82d10b5e1caca9e829b0346022a36ac1f507b2030c3c989d68da7422c4af90791ba603e480a806107b203dc84289f10da6362c43486d507b2030c91a879323d645b44a88f8c93e3405403b80f7210a0f6406180250f1e27c24afc07700c203dc84284b107b20374166895f10ca226411a8a6583b61e0e7ee829f96023e32007c0b72102018484383d901ee421407a80f320f24054007908300fa0a7c84582cd0dce3e1214fd0831ba603dc842908707b21e0c14f907e8f0712c401f846d1bbd0a7e84180f3202a074407a90791ba603dc842829f20ee0b1c5328782853f014484180f520f2374c1ec80f7210a0a7c46682ad0a7618740869088919b374c8999054853f03dc842878f10862994962418b8d46422a007c0f3202a074407a907900c203dc84284b107b203740c584e52eba257c235908921161a8c83b82c724b2003c91a88cc801f03d483c806101ba003c1e8929520fe48e4028829e919b0f6407b908501ea41e44af908b1ba62334532c62b2ed5062e07990151ba6018407b908509620f6406e886514ca29e205bd0871506062c84180b71d2e299607a8a64816f421c54180b71ba5299683c82cd058e298e84586a320ed02de05b80f7210a12c41ec80dd14ca41e407c901514c63cd40b2819d271a45b2532c3d914ca21a453bc79322d1298e07b908509620f6406e80c712da1e644358a6292db0f640618a8b22d9062e07b908509620f640618a7710d2219c3c988550f3a062c83c80f501f23a5c80a8dd308de26944b6916c95174e3c6eb418b81ee421416582c720fa41dc5458e9703162aac83f418b883a367c2a785530322062c7ee4aab818e50c2545c3d901e6374c80a807300da375c9c88f3494ef0f6407b908501ba1394237846d1d2e41fc07a9079059a29da541c0f7210a421c25880091d2e03d4079907914ca374c02d901501ee421425883d901ba219453cca79046a375c53ecb011fb929e602d886910ca1e4c012800100dd29961ec80f7210a257cbae908b21121924bb5400981ee421484384b107b20374063807700123e3402e81db11322992004c0f7210a421c25883d901ba031c06280bf00124054bdd8dd320f200e40388ddf0f3211cc435907f12be29debae908b0b6e4222538cdd3007203dc84284b107b211bc6ef400980ee03dc8429087096229c441d802500124664841846f08a929c61ec80f7210a03740638a6590ca298e2728a3988e628e24a1cf35125e420a1ecc3d9018e250c51cd43120fd250e07b90850f03110c6e943d981ee368a178cfdd2ede3e3214fc3dd0d46104483b861d297a415207bc0f71d2e374c51c92191472250c8458dd301f6405407b8e9701fa41e426a80dd0f1e1e443c9883b0f3a0bc4532829f1e6a298c8438781089e41fc22290890c920f64a4e83cf210611c425b84548f03374c02d803900ee4204abc8b2f087e14b402a9381002a422483e90770f02415429b930b08d606440ca91b32a1a3f723c0c7810c3a11ac29d8291011d298e6e980390ba6298c8409579087e015484484f108d614dc047905505220a5c30e853b20ed298e9c5907f025e1114844492f832206547ee81131a790bc6531908305e224ba531c0dd09aa03f483c80f71d2e03ec80a8dd31286422c51c8a65053e3cd48cc8a6285e303ec80a89432116299406e84d501fa41e407b8e971ba628e414f8f350f2a1f9c3c7805b018605bc16582c720fa41dc1788209032206547ee81132a150bc607e907905e62e8a14fc7950fce1e443ce878f00b6356c0ce8d95134a5b941058209200a0a7c2be82f120ee1a8c953816f210529960e881cf210e47e483e4a63a1021e543f38a391286) (q (ReplayFast.packedGroup 6 0x42142e284b1001e1c4c387871501ba031411f828f070a0dfc7ee907d00f20f0c90640738026421c045901501ee42142e284b107b2037404784e510ce1e74039808d0072374a039c0931e6a022c80a8009018606440ca8072811f03dc8428473011e41fa049c0f7210a004c843808b202a171425883d901ba01040ce80ff20fe023ca0a808c811f002407b9085018e11ac23795b32105022e0099087001e031c06180c525da03e474b907901163cd404987cd011e0a4414b820920ee3f740eb823f051e066c0829356811f024c3cf80c3018a031c9768e971ba600e400480f7210a0374a03868b011e41fc841846b2b65024e0458f350186031406392ed1d2e374c00783d90f2645b40b0811a811700240099087001e237c7ee81d7064a030c06280c725da3a5c03b8dd3007203e483c80f7210a004c84384b107b241548b49483053a1e4416682c70f3a422c83b868b14bd0026009800f0e2a03dc842854f0012022c7ee85690ec6162c0498e97032a066c80a8f3501f241e4094805300aa4154161907f053a11cc5a54129801e153c004808b1fba024c74b819b1e6a004c29a81910e261c3c69840938026003c38a854f011615bc7ee8009017e03cc80a81931e6a0134795408b801e00240c888b4801303dc8428013210e003c1ec80dd01263a5c03b8009202a03e46e9907900b600e409480b71f1a0694b698fdd041205cc045907d17ce1e6a0d2ca770f9905ce07c90791ba6003c1ec822b041206b447581611e6904a60099087001e075c0ed81dd1fba3e3483e8357296d046e7c680b782363502004c0931d2e03dc8428013210e12c400783d901ba030c0fa85c503a2002483e80b71f1a03fc83f81290b5e22443f48dd7041504a60099087018e14e4a18908081ff11cca0a8d9e8013004c84381d101ee42142e281f501263a5c00780dd0186002410580b988ea375a004c013210e074407b90850b8a01dc25883d901ba1f843f4886b09ca1da4237908b21061a8c168800911320184840409381ee421400990870962003c06e80c301ea03cc6e99079202a016c04980b720fa0f0c16593230fc208d453e40b782365442049c0f7210a004c84380f3202a171406e8f8d1bae35bc3f287930349004e00783d901ee421406e8341202a0434009907f1ba60e84094803f0f1e1e443ca87c90f3a1f9c0498fdd016e367c926820b1d2e170407a91ab20f2153c1e1817120fa042c07f40b7a91202e474b8341202a024c7ee81931e6a0134007801320fe0e8405b83d901ee374c094878f1076421405f854f083a420c1f192f68127004c83f83d901ee0d041d08dd302521e3c41d8093001e4214061811f031235a415a40b9802641fc1ec80f706820e846e981290f1e20ec0499015001e4214061819501723f74841811f0312153c20e409381263f740c8801320fe003c1a09015021a0f6407b908501ba374c1d08129007e36343c78795249a3a5c3e487e701ea082c83c85c1078646ac83e854f241605c40858f8c81270644009907f001e0d0480a810d0e261c3c38a83d901ee421406e80c51ba60e8402d81291b1a1e4c74b80f5016e02440499079070a567c83b9083095a4962009c0131ba504360e781cd20fa03fe9058f8c8173067408640138682405423b8f8d039a0e8402d800f01ee421406e938b210212bc07f80f520f205cc3c9925920ee08fc05c807d00f2420c7ee811f002502e60078341202a4e2c84080ff01ea41e402d84771f1a073407b9085095e03741d081730f26496483b823f0e2a030c14d907d028e422c1bf9399023e566c05c4173801e0f6407b908501ba01bc466803b02e50a6e1a090152716420407f80f520f203dc84284af08ee3e340e683a100b60f0c9c087e105363b9223bc00f018611d608d830f02b90e861a0800f0e261c3c0618d791bad0d060639314856b153c15a4209801e1c4c3878715018a0a4414b8208856b10748414209870a41da0d2cdd307b24aaa0b9c3251e6904364978f3480e723c47ee4015a0f24154466928b0a6d003e0078073018e005484080ff262a405207fce971ba600e407b9085095e0f6406e81f50daa03fc031879f0f9a1f9442b886905de45b43c7810d20fe05cc272901f08d611bc0d1cfdd2d9e420a0b9c07701ee4214257806101ba356c2e085c72356153c0d1846f08ee420c2b18fdd032a072c104817311320e84b8041a381ba030c4d2808d239e250a086d16d0f2220f43c78843007212bc2398d8d280e202c4d284e724be068c0d286b71d0101ce00783d901ea03cc6e9907900c601cc07b9085001e005484080f3202a03d483c84af07b20374063878f0f2e1e64409886b021a13ac2e08d8727f641f2086c843001e00540798063016e41fc80a80f520f2374c07b9085210212bc03083d90dce1bb48459089021a41f49ce862b0c8e4b142919497210504361e189d5270102de079901501ea41e46e980f7210a4204257806107b2037401f941900de18ac3c787990f2620ec43580b70dce422c9ce907d039e5e048e68a5f20ed02de07b908501e6405407a9079095e01841ec80dd2d3213ac84185c104923f7403c81cb028e49645314063a02a283c6e94015801e166c1ec80f7210a031c9c5907f002a42240318e9701ea03cc6e99079202a508437687970682204c45690831b0e5274315878c80c7) (ReplayFast.packedGroup 6 0xca200ac015210a0304235808a81830054842852d20fe1e0428b800f1ba600fcb888791107a497c1fd908107a602e68cc9082811714b483f800908e63a5c09d88d480c742140078a74802b018c292852b002a022c8a3406380c6002405c4015801e16d400a40b9898213da045cc590cad018e2358517001e14b46e9907f007e018c04590812af2497c420879922da01bc74b80e90bb241e2045c4c31e51018e83f8dd30012405403194c32af1018e073803f001e01bc3c8883d24be0fec84083cf22f900565489086801f003c80a8015210a179410d800f202a005484285e500c63a5c6e9803901be00240c884f909e212ac26184c108d64204841808d07aa1e6c038c83b08a9018e007901500c606dc79a8dd302c23e3400a91812109018e00a9085001e405400493011ba6016c00a9085223241fc00790150392077c0f281e303c23f74843907d1f1a01e40b08f350bb2237483c846b090a03a4165908307a612dc3d4891e802b0024031800f202a01c410b800f202a07847c680151ba605842f38f3511ba45ac8f94071801e405410d8063802a003c80a8009036e3cd46e981611f1a078410f8015001e40546e980eb035e3f740dd8063210212bc03080090bae179c843876503ae01c483f8051259a127415b80a1119a41e4158879324b241da038c015001e40540d78fdd036e3cd46e985d7210e075c2e081611f1a078401d806309aa368c082807921020f4407584af00e24af46ef8e2d0f320b14236960910d64bb484184eb099a1b3c8454063802a135400790151ba6018c0458f3511ba06dc8f986c9011e12343b285e70435023e8f988dd11d24c82045cdd300c641fc007901502c23e340f08b011fba110c8cc93a51732420c26790870aa6168c18c4063802a003c80a800907b6018c79a81611f1a078405b815b151a4254a58908b2346422422386e31745018e0db821701ae50c200ac08b20fe02e406b94311d2e003c80a80b903be3f740f29087210213546d1808f1f1a14e4061908303c641f400a80c900c60394060907d1fba1a8c3d39076818711bc87640c18ed2422a05cc015011e3e3402e8e9701ca003c80a80091ba6058479a93bd20fa085caff926d032206e42eb85e71fba1d94843810b096203046ea90830d3a41da047c015011641fc007901500120784b018b01011e02e42a4854b0b1e071410b40b983c2055c018801d02b61d2418d8daf0c26150c209408f802a374c06184d51b46003c80a8e9703c2055c01480630012422404790830172422c87d86630531023e237808e8187003c80a96031e6a3a5c5808fdd033607840ab8101011641fc9c59199210e030484140b985c213349824015811641fc6e984d5001e405405c8f8d03c200542238da321120f6c05b842f02b62a348d14015802a064474b8dd3007241e4061905526164a2cbaf40c3802a064474b808b20fe374c83c805701ee420c04283dd22d21e443ce9005018641da07bc00f202a02e47c681e11d2e00246e9846f095a023a05cc01503223a5c045907f1ba600e483c80e5001e40540b08f3500aa06b47ee81d30172422449d84472ebe1e443ce930b29c2401482a908320ee0f74061c23324dd02e62968e970172374c02d907900ee16dc90e908b2d6e415205ccdd31d2e13548408da30172382434783dd0c5628a484140b9a0f23a5c30e861920aa0b0c9a44015811641fc6e990791d2e02e437386ed211642242db908101863e340b08f351e22347c235861d0029030e00790150012078410b40b9801e40540049319210e12c40619089011641fc6e9805b20f23a5c072807709aa02e46d185b721160b3410d85c101ee43ac31a877f05224154235861d28bd03de0eb8a64817300e4072975f0f3221ac05c84ea818708f46e940b98b82086a047c0392ebe1e443ce80e5011a377c0c885c10431022e3c08e9708e60fb426a800f202a022c05c93bd011d02e66e980b905221e24a0340b9801e40549de907d00c6374c02d80e500ee002405c81911b3e1e6c41d8303256a0b1416d889902a207640ea9087239a3e347ee90830232155ca5b40b9801e40549de907d00c6374c02d847301ca01dc00480b910ce219442a8303058a22640a881d903aa421c8e68f8d1fba509484140b9a3f61704959408fa0fa02040418085218e3f7483b84a106ea271a045cdd320f23a5c53b84730f3e215c43488c923ae0a5c84590770d465ee484140739a823e32031c4b30962422c9839086802711cc3d2400f9ba607d40b28dd71e6a0444007801302b2055c53980d70861004e00781f500c6421c0b28f351bae2cbc0098073011634a4296907f2af200fc0f6907d1fba01e40e880e700b6240c194808f24764ad4a7c8e9705220b440ca92be811f00fc03c81d101ce5cdc83c408b83da0354597908703a20444073805b065204ec04581590a8e1cdc1b2408b832241f47ee807903ea17042c981c324e641e41e1936680e707d44d5401383ea2c046eb400f83ea059479a8dd7061e4cb2004c0c3001e022c05c80731d2e374c02d80f520f2004c843808b202a074407b90850b8a0024258800f07b20374061809320ee023c14892ab05ee1e3c3ca879920fa1f9c435816b041e362c7ee82f30469024e02d81d1096249643c992aa811f01cc74b8dd300b603d483c8013210e022c80a81d101ee))) (q (ReplayFast.packedGroup 6 0x4574021908102be24047c68e1b2826194ca5b4043a10a0394021907e8203003c072814720fd03fe072907f086a0542046c009011a3a5c08084c1090a03fa09fc2d903160b42080d08502a2003c072907f1ba65c443cc886b0f1e210c3c980eb00b6023474b890102023e346a0819503c200747ee8079027e075c84384cb262904fe25780e520fe02140049237058a036c266908b0e661b3c1669077042a41e408bc46b2a1d04062578073001e039483f8dd32e221e3c3dd879301d6016c0048143210e175c12482931fba0b1403c81d3246d01ce00a8f350202040c039408d81ca02348cc9578811b00540728f35011a3f740cd8dd320fe0124007811b08d6045a046c077002a3cd400781951f1a040c10e908703b604fc91482c5233242045978539011a489209fc1951f1a087484380151e6a040c072907f001e421409f8151a332420209fc435095e050c29c87c5109a4eaa072c0151e6a003c0a88e972332420409f9085008203940ce819b202a3f746e98da30a2a1e3c0ca8f8d02be08748434195823235020b9c49109e6163c2064041802a3cd40b9908501ca005479a8041001e374c0ca9083266e53820cacdd3210a039400a8f350082021c007919921021ed43124173820604143c141518012122c7bb808507ba4334a93413f890203da08bc0151e6a3f740cd8dd3001e002483f8d8d210a130407fc5e509ed03de260800909e9037e4d28e96817314e414f4045a10a01141ed91992106024c6e980eb002a3cd401d85c1001e02e48c78e8310d102e6022908507b64254845842b01b2002437380e8812711ac237840f00a23a5a045c0151e6a003c0f781e503d63e3480a8fdd032635ba022d07f0b82421400780448087003c02140459ba6010e05c803fae224abc11b4039827e014c8d04015802a00fc049803920fe015429683db261259442c886c5094d00e604580151ba6024c74b803901be17040078045210a17942e99015210e074407b9083096e0f4c23880ff1fba05447728043022e215a021d0830086114c2a788f103d241f41e192b520f1054600787e5022f1e4c90c40ff832a1d2a061c00f22fa47641f383e50c9a3bfc38b8311018503de0229085007e130c13f40c381a21a0a060c00f1491011601f8dd3008a12b405c408b8116420c8cc803e8117030c8428291002a010c6e980931d2e00e401f85c1095a33e4022844720fe422429680c10115030e0048015007e130c08789548127002400a804320ea2354364809312aa4212049c0150012010c46a859120ea00fc26a80930a5a392a049c0150012010c46a859120ea374c049907f008a12c484385d52315024e0498043009a00fc1ed808b0826030c0608fa481270054004804311aa164483a86c9007e374c007923b055a045c24b907920ee255484385e72dd642142589015008a024c83f84470a5a4874844403f802a374c2e09081007e42146d184af01d6011483f852d01ee11ac27280ff10d1045e2e785d5092d03de022907f01d6010c00a85c1001e00247bb96511d2e0f748b690830f3211bc946403f834600542f290150ba6421c0e88dd301ce2cbc84080610b82003c21c803f00de1e3c3ca879302be1f9c7c68ee52722247483e83a7246d011602180150b82003c07b9711255e47ea021c0150b82003c0c880451d2e06dc0d990151fba072c021907f022e4214077820b028f1f943c997111ba5045e021907f008a3a5c0db901503663f740e580150322170400780091ba600fc073820b0fca1e4c0379579098613d424c89548087011474b81b7202a06cc7ee81cb009a064400a800900861254a7d8dd30b82003c073820b0fca1f9c3c9811720aa0e3c83c8a1d12a9045e99384951f9e0ab415c907920ee2cbc8ed4043808a3a5c0db901503663f740e58191002a1704007908501de082c3f287930086374c6d192aa8087374c0228e97036e40540d98fdd039600542e0800f03224214077820b0fca1e4c95583db008a3a5c0db901503663f740e580150b82003c0c8908501de082c3f3804d00fe054422390890a5a1754b28921d018215440218034808b00540c885c1008a41fc6e98147202a05cc7ee8081034a421408b8da307b62c1c704411781be003c8b681170f2a421c3f3915e834b01140d1d07f002a14b44aa84930d7e10320b9c147010e00542c98f4482a356349c58da2828f064400a81ad04263f740a396031f19051e2f28dd301be016c03b9085028e04a425784ad017242020a3d0851ba6037c007879b0f1e53848b690832332368a094c1d3001e1eec3e48899242e537416283ab06660dcc1da907c808b0114046c0df1ba5011600a81291f1a01141f681910b82003c0048dd31b1a42142f29015011a35ba094c04507da00540c885c1001e00240889297210e374c6c690850bca40540e8820b011b1f943f187930f3a45b4046957908d653ea08dd16d01be4f3208bc0ef001e00e48b687910f2a1e743f3808d29c2407c23581a2822b03bc007933510d1042e00481470596422c8ca907c81ff374c007933481ef0024235847311aa3a5a074c30720f1005600a854481870f6c7a940c1822e04541ed91a3085d022e7b7805501164c22021c7950f42039c02d807908d6003c0049055136e010c1c785b71d2e41e48458495292e0c0c25c82c50f59022e1ed92f722f2) (q (ReplayFast.packedGroup 6 0x11400290850b8a03bc0219083096e074403e800f1c5e422c02384e910d2489c024c14318ba4202023c0151e6a040c01f907f008a001484285c501de074400786ed05e6422410785b70fca42049138142807f001402290850b8a010c841800f007d0016036907f008a07440219083002a3cd4007809f00e2001474b8471134a011c3cf879d0b3a489c055941721023e3426181e72749001603680b9210255e400280151e6a01b483f8049008a07440219083001e022c224879301bd01c603880050086420c036907f07a6005479a8049008a12dc0e8800f01863a5c05c908101161124055879310aa114c1f880df80de374a05cc0090171030e1e98471134a503c22940b9a2fa008426185a10932043ca4c40ab800a010c8418045096e074403e806101164a5204fc0710086420c036907f07a6011400a8f351fba154c8a587d310b6247c1f880e480e3005479a806d20fe012402280432106003c0388fdd020a064c2a980ab025501c604580b900e2027c7c6404788e2011a04fc5dd0b82001400a8f3500da41fc02480432106011425b81d10b3601f40078dd300b61fdc91b81910f263cb403785672af214448be4071817217742f185c1000a005479a806d20fe01240219083008a12dc0e8807d001e0024081874300e248940c88e970a7242048be8021013e462c04e40b9800a010c841806d20fe0f4c00a8f350092011425b81d100fa002427884f908d6130c8408061011648dc41f957907f502ae491914a800b374c036907f0086002405584452af2422426184310c92001427a40ab80da005483f8045001202ac84084c322fa10c41f280df2ec222a406180b881bf13cc8bf85448173178cbb087550a9102ae00780ab058a010c84184b7283218ac59a908b0d9e2e8a036c045002a3cd405c8f8d01be505c8d2879500da374a06fc53901bd02e607b80b90086420c02284b703a201f40078dd300b6039c07f8fdd03ce0404844844f020e42042a783d51e5a063c08487f7089217042ce9235084e18ac349874d119504260408009058a036c263908b05b20b4c4bb907c820f113c84080ff1fba07d408380432106374c073805b0172011425b81d100fa003c3fb92950b8221548e7846b09e1041e08c81e70102005400482c501b6131c84582cd05b20b4c83c907d20ee0e0ca8691bf037d040621f80de81ff374c00a8f350086420c02285530ef503de05c80f71fba020407f81e71ba6010c8418045096e074400a8f35001e002402d803b01ce01bc3c78795108620ec0b787e7058a082c06d84c321020f54b39859d08b103fe02280151e6a003c7c68dd30076039c037878f02be037a07bc0450086420c00a8f350aa603966b58dd281bf113c84040b9802a3cd40c8819d22323a5a038c47108990116843804500e2368c843808d8012131431b4071a10e005479a800f001201c46e9803b01ce01bc3c8879d011a13142e984f308d6125406f408d801e005479a90871ba600ec073806f0f3221ac3c787c90f761e4c03880432106011484084b500c201f484280411d2e014405c8f8d020607340a68899011a07ac0f88fdd20fa0eac99840b9a10e01c40208e9700a201fc8428b99008a42040219083096a0f5400780151e6a374c01d80e700de1e3c42184230e5e1e64435879300c201f40048d5b03de02340e5810d039e3f7483e8119296e46541af908b25a618cc01a82230eea041c08487090a11023603f8043210612d41ea88430846018403e800911320b1408580db20f2134c84587330d9e41dc08b84e68083005479a819d0081022e0738dd280e3002403884c5011a13e2038c0432106011484084b507aa41fc046807110ce022c211806100fa4214077969901724a540e581cd05e102e631582c50d9e5284845408da0fe010c841800f0b82174c842803f807e374a045c0432106011484083d5096a211491a886900e217042e9908501de11b4272407190aa010c841800900e2421426284f308d61bbc229407190aa1bbc20e406380e21e3a022c009002a022c9c584cf08560f9403197610089018e04680090116018a051cc5b0b690236267842b00120054045917f008a1512045c4cf0c6d010e8cc80431d2e023480a80151e6a067402080e520fe012400780f708d6374cabc811a8087054404690150086121484280151e6a039483f800f01723f7403c81050396064c07f80a30116021400482c501b607c409f907c81ff12bc03080ef00921efa05cc0a30086123c24687650baa0922051c043090a4214072907f086a12bc046901501de11ac00a8f35001e421c08081d10b8a082c272819310d23f7491a80b91015022e0218485210a039483f8435095e023480a80ef08d6005479a800f0996116c843810103a2171410584e50322064c4328fdd02be3cb47c64043811a4054072907f001e03dc84280ef008612ac26484cb099a4204843908b086a374ca0c81151255010e0a88dd301ee421407f8043011a405400a8f350116170412488ed1fb9022e00780f7210a039483f97110f2a1f9c25780610086023480a80ef010a005479a80090116036c16280a308363f72051c0790396064c3fb4043811a405407b908501de039483f80151e6a003c0048d5b210e12c40e885c50202082c0c881930342067c0518fdd1ba6110cb8881151b1613943c786711086) (ReplayFast.packedGroup 6 0x1ce4a14828d048503a64cf80dd00262e9407a86950cce2f6c6af90c506e215245f092ef026a04f409d850b11fe4a2455f806b01d22ed207acaf717c2296c1cb899f01ba0c442a4813b0a162afc0fe89ff1062201407a93f522364d9207ac13b048a094415383ff27ad037606e837101ea1ce419383110bf61c5c2a4831125de514c3eb8fbe82072e8c93c8b8281eb037419380130d264d94333814501ea2f7c52d8be11726267c5ac87290d9a37b445d927502c60e740fa8c831dbd03d606e832700260dc419983111f4e05146ee93650cce049407a87230e7e234444f812506220dcc0258ba317b22f4402c91ad17662efca2983fe80971c8c39f88cf22ba235c3c388a70d9a319470e909b1c36393c25885d10bde012c31f8a8900be25bc2518bf481eb2f3c5c78bdd16aa46b463283972b622ef42bc9453157503762a480dd234203d4119805306224bbc99d81030bfa1c5cb8c825507fe3c2c35f91a104aa3e643359465020b3c8c4ad895526dd040e8d080f500a61a4c2968f9881f30d6c1b08c5481eb0c449ed80dd82761522009c31125de0c0494e827501ea57948d0812500a60acc1548255049a0e1c1c682df0d2a199c64e811302063b3c06e803522020f3c07c810511e20644b49840d21e651dc67b8911002646b46674105a342579402992ef049a044c01a8311030226e207cd5e506220e3408991a1049a014c9db8039048e4f6a07ac30104ea4a7418892ef06e2040c08280f901ea041c1c3838d073a0d341a58f0d0d2a199c0848245064e08a46d4810b066a16c48ac87170bda17ec086822106721532086caa107da499c468889f0c1a2a7c7238a9c82170c049778311253a09d41b8810501ea041c7868695070e0d2c084832704a609341148349069a0314085803527de0fac9c98d10821700c40918469275e4c32004cf6d1df6414c7e6800911c5042618092ef06224a7413a8371020a03d43e1410785120c02082cc9d2671040e13a929d01fa4f74214901681870e6c06141018d125bd200bc4f1002d03fe365864a81ef1b34339909e81df101c77d40eba092410c21c8dc681d313741f98dd881cb220c90140e18b921d5c57540df8d6a16141cc831c81a717dc31340cf897a18e4aa940c38b0a1af446240c18b6615aa05cc4050d2102de87d80ce815717d438a870f062a2b5a054c5fb25b5027e9a8966a813b35140528d588127150c5278a4922e62932046cc4309b6444421f8e0081170384071902280e7518c8b088d10d96207c43e40718bea09e412782572e3e119c01a406f874607da036d30d152a4192031c50b117a0d1c7af928880c305a41ce95ca80b7015c20840518b563302024c39d289630da023c501161d01162c89490808724dc00240418af63fc201fc2f5072e0a448d08301048a3574150403b874a4292012d4b72d7a4b642b44015989e56aa007d0a10c6244b2004d1251df611c489b40059ba6009400290150012003c83f80c10886421426192b8801f00941ed842b099e421c2279085212a52c46e98005202a010c841800f00e6005405b8b0126522a347ee91a30ade154c844844714f5005601284cf210e374c227908501d6422c25580150086420c03e800f1f1a076c01d9079059a1da4910907d066657948c6403b80120bea012c005202a009400a93411a8100967c690810086420c00a8f35001e374c01d8041004a00fcb394025802a3cd40128f8d0206010c841908107aa12d40078da3011a421c0a184e30f7901066e980251f1a420400290150a72421c0f285d70082195c6d14041802a3cd401d8043210642041ea84b5001e023484280eb00c601ba01fc849109a46943cc80a92bb500967c68025210a11ac00293ed2029009623580432106001480a800908de11b474b907f00a24174a93848703223f7401280eb1ba500960e980151e6a040c8408005202a010c84180250f7a489c3e5844902e20b142a9908703ca4bb4269908b059a0b4c83c82ab20ed009626a80151e6a040c0219083210212d40308005202a01f40078143210e07946e98da3007601bc094878e800b003c004804503a20014842804101de171474b803f20fe00942358f770322082c3f2808b008a001484285c501de010474b803f20fe0024012846b1eee064402880a100fe166c0fa80432106005479a83db0126104428b8597228e58140e080471f1a1d0c01d8dd2808f063c08c90c10a3e15041424025804a016c6e94025808a001484285c501de010c84184b703a201f400a8f35001e011c0129237252a483c3bf87e1244e48e40c881930342067c1078fdd011600140208e97007e41fc004849b00a2421402180450b36356c1ed806d1f1a012484594310dce1b7c06b907922f65014069888c80db002400280411d2e00fc83f8051013a0a4403f81191e5a504c01a90f706e60e0c111928120ed011e01f907f008e3e34038808b18ba422c166806d20f1022e0028da30f26001484280ef002a3cd4007959d1ba501c600280411d2e00fc83f805100fe011484285c501de07442cd80432106005479a800f00121f94434820b041e463c0c8819305e6027424d8fdd20f20aac15981191e5a18a4ae68566808f0b14004804701d1012600a8f35020600fc83f8045001e0122036c2c5000a010474b800905a60c1483b4047802a3cd4081803f20fe))))) (q (q (q (ReplayFast.packedGroup 6 0x3e45b9403f872e1cc201bc019006e36dc0118007003200dc6db8b5f174601845c1806323422dcc01f8b4908c246f43638b950af61ad486a403f806e001c19491a112e24adc0108033052202aa01bc019000e01845c1806312e2096412a825116920e5c039926f007e19ac01b861b1746040ca7a8b9d0af6050c45f8b950d9608b201fc97104a2001c12c807324de2e0c12a8b49072e00640308b9700c638c45ca85810d7a1d7441c8ba3020600fc8e340738d020062031c00700321c6c38e8b9f172e018634093c2800f01845af80071b6e0062030cb99155e01845ce8b83298e27b2030ca49003201842a18b9680c32abc0938583170607f41cc8b992aea21dc41c87df2b5e3e3c1e381a716e601845af4007800e00dc5cf86b3174500de12a8b490d6e2e8a003caaf003200dc335807300c62e5c3408b8317462abc1cc80190a86001c5cc8b9d11ca3d948d493130e56531c2bf85b91aca4622039c12d1705018e5c18aaf161a20c42c1871d073200647c792e92b5e2d7c1ce8b730e6e0dbc187890306ce0654003403797062abc0968aaf048a00dc12a8b9f0e362e0c1cc80190d86018c7c892e9173a15c4a48406397060e741d1944b16e500de5d18b83155e0e645a4803717ea16f436586cd10622e8440285fb032e22da01bcb49155e2e540448103060202746164019974a0064122806700c64fd401b4063970601cc5a483970032018c5d2824500ce2e7c3908b950d720664310830f0e82514c703407380c62e545d28019048a019c5cf86b903322e0c38c8073027e233c46d88d322ba20e40918b730722584c93f96550b360bbc4578b9a8247018c5d28019048a48ac0cc4073974a018c00c824500ce0664915803680332e9400c825d00e61b0c00c8b9f174a1c845c18063172a188409f802711a2233c40f915d09f62dcc1d1820080e72e945c18019173e018c5ca86b91f722e842fd8b49072e097418784410e7216042bb8717172e142c5cd4019974a1c845c1868500ce2d241cb81230cd618845af8779020601cc8f8803b0d960062039cb83174a1a145a4839716e60e8c0394123974a1a145a487211706045c5d14063974a04cc55780630246499c46b878711a62d245c187191746040c37886b71c7e03dc3658579174249245cd412380c62d240998b83174a1c644b8862109521ddc5cf885119d62e8c3bc840501ea176c4bc4063970604cc557839902462e745d2868500c62e7a099c123173a2e945c1813308c22e7c2548621027e2344467889f22ba2e8c03186b30722182427d8b7282672e0c5a4839702462e745d2871912e22e8c08180630d6e03dc5cf8ba1028e1884675813316be03d45cb8ff10aea2e6a0a3cba30d6e2e0c1cb872112e2499c37b909f028e236c26a86cb16e620e470c822d07de0e74b7c41238b822e745d28b8312d625bc524820702462abc10d8399000e0dc431092672b2e4ecc75b88d90ece225c0ba8f3f0dd61732091cba517062e74103946323fe23645b98897291e1a345cd4063974a18143338ba30d6656c40318b970aea160c5cd8aaf028e060c5b94063970618143338ba517461accad886951b4a018c557857917362e640918b731c762922091cba50c0a25c40914063a4ce233c8ae8ba312e24f1c3af8b9900c62e6c85186cb0d9a08b45d087390bf64b7451041479706499c46d8839120e040c93f414389be188a09fc62124cd04ae39b836f159d04a651d843282471cf4009826482370bbc212404790de220402341178e7e234446b88050f0e22dc1df86f0822b28f4684410b880a16548a68cdc82130e443ae88270e0242aca4085ad045e382a038c0710841041e148899f24ce234444f88d305ea263c1cb87191c922eccad89655018615c45e88abd020e019c140813b27c1041e2e8830f061238e2082c5ed0cd6091430a860b0ba103d623186c11882162c9248259146e20ac32388470ad903a66d4834b1e9d03762f28bfe814b35d40b08f6908863d62025cf9d1bda05847a0403d802651f434a82510f824bbc188832b06e21a4c88d914d0a91004e06e801306224bbc01e8145049a094c14494732916044c4dc8034807b03a406e92ef007a019c07a80531056094402c80a51e16012a052c0dd007a03d402c85f501d2019c128805328524bbc41586bf062244e442882250d26468c0824059a5de31dc583404baca62becb4e403d820e037400986950cce00f4193805304b65c64abb948b0fd6029201ec6670d2a041c074801300962e8c4b78b83173e4b840818721072e37b484f86f715c21e1436882d9007a0ea4b6d404ba3420dc4199866701d2037418883730216016452c804b14ad016618891a106e203740858fa71bba041c074946311a2227c0848bd917ba41cc02c83f517662efc086c13b07fd0426074946311b620e446891a106e20ccc3338695020e0374009831125de0dcc35b810900962e3c39c85fb1942539c3d78a6e82130e5c4ff82f51b1207d41ce8c831759041e07480dd06224bbc1b98b49168e2d5c33f81070d2a04248d083710666012c5aa810b8e7217ec650854882132d4c122832700a61ffc1a89719000a2304857410796ae19fc93388d70f0e019c2fa86bf00a620ac12882271c922d2c7e2955b0d962a9c09887aa81d32d640748b9281eb17d406e8371064e24cc6d6869300aa) (q (ReplayFast.packedGroup 6 0x38436d8a4d07ea0c441cb8a410eb61d6407f82450c22229443a815f24ba20420afc06114aa0fd499e40ff948e0e44522839914660c441cb9223148103865238391148a0c441cb8a41073228cc003875b00c2295452d867d1166499c52883af149d01860708061148e0e641cb83911466290452285930d8e2a64a48803c81c3038452d8089000e19fc527872500ce1a141228a41022e291a070c0e1149601843b88c1500c103860448a4f01c229341c0800681c3150c030c545149e294c0308a330afe02242a5800714a61384070876b01fe295a030c0610a950386270872b0b4603820a8d1d124ce1c9c3108a42821b10140868338828f15dc28285ab112a3c5c479889f11021554336414386de2c6a075c43701d5050626980a281771d7c58b80ba81132e44055808916d902ae5c88bc701562f540a18abd04060e640a38bd102820f1c782882e828305045f0873706de0c3c4c7839d06ca05341d18b7e829b0c3c1c389032bca4684119952f030a014c58c414781562f541018399291a224c44d888110724a1cb3283c702d24a445bf414381562f540a08be10e6e0dbc187898f26fe4f7c8ef8bbf0af6296409281370262081ca5695d515aa21bc1188893163252345e8414181562f545e385a3028204fc47788d1119e23641ce888122ba225c5c896130b962dfc55e915512064d3c5e84141978e2db40558bd524962e42055c025015501c6aab807082671b149f3412d80521a1a091c3df0e8d0486361812080e70e5c039411984a640fa060c5870181042e2ff8c04820f07a40b5400b8db2002a082c4ef2229040e36184ec81f3164424140738d6e0a8a031c57d2a7500de2fd8696804b29645c88025157a018c0fe803716fe2f1cad78543106234ac5df4037862e009439b836f23be150c5818a3b159500965c88073006e2efc52c802516da03e45f08bc70e5613fc081886d22ba21e40828bd10b561dbc29f839d0746050429796411fbe2dfa082c10310da457407c8be1172200dc5df8a59004a2db45e3872b0ee204145bf87f9073a1dbc2cd89e8820b040c43b883910da457443988a300e603e45f08bc70e562e4401b8bbf14b200945b68b030e6e26344c595af074649fc10281f90eda1dbc16684bf23ee53d48ef93df061e04dc14886b10c361ffc08296fe820703e45f08073172200dc5df8a59004a2db40038bc709fe1dc4961851d22e60fd45d9933f17b103e65c88a59006e2efc039802516da4b0c8d68bd1027e23444378621178e03e40818bb281f3160496194ac806f01cc5c88a59006e5a4c5b6407380e602ae5b68b91011300dc52c4073815602240398bbf06de2f8431080f90aea2f44081cb9100de060c5bf40f9827e233c8ae88d1061e2e445ab82cf17b20e7c5e380f916fe0f0461f8bd081f3060c1d78bd081572e440448b57072e01cc5df8bb31c9216041b78c9b17c102261b78be10d0a0dbc5f0862100e62efc5ec808925762eca044c36f17c2026c2c98b91131e2034900832704a652cc0fa85e913f6560c3d98b7e80e70dbc039898f17c21a145ec830f02761ff4a298bc707da09148ad88d1000e227c36182e3263a52cc64a40738b262e444c78b5706020dbc187813b17c22964a298bc70c42456c46888cf113e457443c807304b2094468393c1006a042c30e92110232041c0254073848a2f845e3859317b22b0c7dc860b20960c245ee85ed0a162f4429e90a30d2a4cca031cbe100e6018c5df407397c22af40448bd900e605b43108b9103fa0e64918801316fd02265f0808922b62f1a044c68516ae17e412882590e322af44c788d301862ecc362840515b6042a039c063177e1c8455e8bd902da188409f8b9111a2236c0fe83991072516491883cd073a2dfc177944928fa4644b82842504c62d5c5e88579059d018e3908abd024e160c75c946317a2234446c88db10de1f1c41c969707da018c5ec816d07ea29fc1fc8621172207f41cc93bf079a4b040b34063957a160c342885111721be41128e48806f2f1c0128bbf01122a3c47a88d300e6081c5ea915b00c500965e3802509fe498a012c089177e166c039820717aa07f455e859303ea0e94199898f178e052c2d58bd1004a00dc7cf8659076d00de19980368113166c03981fd157a2f1c2d58bd112fe2dfc1c8837880e72f1c1d2807317aa168c1be870724c501ce0398bd10a0a16ac9314073874a0ccc5e3814b00e602745bf80890b3616cc7e9830b262d0276ad791d31f8102260398bc702960ccc2c3802528d606044bf871523622efc1098f79006f00dc1b84073978e2af47c78831106621bc469957522b62efc031c54317c100de5c883a50666145c27f814b24c6400c2d58bd517a21dc42c38025006e2f7439a800700463e7c23e83b717b20c44af283f512c63e8201bc14b09fe2e441d2872d006e21b48ae881510f251ec79d40379722052c1d2900317aa55d455e94f5006e1afc5ec403785fa1b045d940198d021d52003c01900462e0c00c8777000e292401b8b970276165c2f8850315823e7a01bca4900322e0c3bb8037173a081c75a8b98806f29245c180190eee2d7c003859317322b0427f814b24c63e7c2cd85ab076e4a4c5cd4019806e001c00c873726fe0dbc92e8b97024a018c5cc8acf294e5acc5ce406380320c3c1b7873717060e741d1836506ce) (ReplayFast.packedGroup 6 0x9243af8091012e026c14880a7015e02c4059807500f2278c4fc8a2b022a289c38d8171143e15dc0848b7b02f2027c4c38147142505c64f1807900f64ed40c085650e76516c5bd919b0d961c7c6194145834e1d7c03a81710122025c04d838b02f205f41448145013e064c01b8ae482e3069c0dc914f1ff605c4018860108ce0f8c8b181bb0d4605d43a68f1483774a74b4f417180ea069c124875f012e026c0dd969f02e21cec13a846882e3024404d81710b7e05ec23287b7230506ee0d781b5012e0a1c352803522ce047c3a2871683731d3449941ada90227120bac68f02e9069e0da920082375acc08d41a58dce02220b4c9df142e272c4f98a1b140a0fdc2c08f1c82ab3a7477c86391dcd046ea7a86c1023653d42c9877100ee01ec00386812bca0cc419587150e1e0c4c18a87551a26186ca0482d719c617942eb94e323321a742d4411b82760494a7a86b10236001c4ab897312ea259c1cb8581082d04b621c800682371b04a7a40ef932e1cb4a9b40ab80e6508c4ff4095930e01dc03d809501563a5474c86a30c5a3a8204ac987012a01dc03d8eaf0d4603ba055c0770c5e18c477586a324ad025603e8077270a3a6a040c029006229b43e84025804a2f7c0a1802517be36dc92e873706de0c3c1288b15159100960408b55171e04fc46d8839072e00941ce8095078900965c7802500ce091409f88d1100a0c3c1c3827b116e02aa04ac2f5015502063108081012a0664122811b0e421cfc467915d025a13ec8b886b31a2904b63108081012a0664122811b0e421cfc467915d09f6009a08dc081012a1a145c78621034d02563428bd7027e236c41c88cf22ba1c843648081171e18846e4830f051213eca2585b11ef6405c1ce8cd116560cbc36582450d5645c422e875901b60f1404a811a8103020410688ab027e2f3c5de88d10aea011a040c68517ae0c3c310813f11a2227c342812d19fe1ae495d8d19034a038a012cbc5027e234444f8621061e04b40408025179e0ebc2d58757180615dc60888ef204e343c1ce83090cc90096040812d17ae009435c86bb182d009609f88d10e422e3c3108155072e339c7e5802524a22fe43c24155982e1464aad8c1b05f22b4a040c13f061e05a40d68bcf061e1b04231806b0e221c2c3018f83010219940aa41ad875e15e455d4169827e233c8ae88d111020c3c20c8bcf214616ac36588ef073a0e1c481952f02d2301c2ae870b08a20d62096c13f025a22cc5e788cf22ba428c36589d2825b04b409f830f0b6206b459f8c0f1a6906b609685b1027e233c8ae87210c421cf418784fb289633441ce832f156609142d591710d6634da096cb8f0c4204b40d681a7967e343c70983992b621ad469d412d861e188409f81b904a609341488dc91166069c0718597025a00d499283e104f1069e39e8c03075e34746828519034d06e61978199024a04ec4598c03075e503468e41ad827e233c8ae87210c421cf414484fb28961b0c1ce943915662cac2cd85ab0d96274c0cc824504a6009ca2d8d05154a342a0d3cbdf184e22cc69a41a587da04ec7e341a3a292230419e41a18b1a22bc671873a833f0c446e7419d862220420cdc371204d01a60348006832f555c363854126a600d20cac0fd09e21b245634193806605c63618603050e05c20c5c03521825bf2073c0e701da37b20c1cda900c105d64a48006810b021440741718d5248bc356408399ee001a040d52f28de1aaa03fc93b00fe020c04086e92aee266a0b7c6c3132105ae30e94f082cf124c278415f946a465a0a8cc93074632ea01cc113281606b401c40ff84aa0ca2078c40d00c216ecb1740e3aaaa1e2a070cebd01e2038c6bf40938b023eda037c24d0585018e12a8db680c3291c0af816714b6024c6db8a4302a203fc0378a5300c602240308a55101a290439683a50791024e0b38a5b02a203fc044806f14a6018c0308a550d66057c070871b048a595c47986c1148e239c450919d110e17b437e83ed14d629442cf881d151e024a0b3c15102ce02220a8c0ff00de294c0af80630b32018452a80890d6624342bd8573027629449aa832f0656142c82586811146296c46b81508127290c9bf8a4c80df024c52680630112057c0308a550d8253d45238a5b0cf2059c2ba8a51030601bc522409382be018c2cc808900c22954486813b26aa0cbc5278007065609143408a5b0e4a53cc1f6878b0d822c7c1808955093d018e0448a47149605bc0af80e100c2295438d809314a62b6403188f310ea05ac0ba902702e105d6070808900c2295438d806310ea2b64479815f121a4334300817514862a3c1d2835d0b3e119c528417582de057c0308a5526fe05c652682fd149d05ae523836f148641c4527409380c2295404486b30e360384525816b11ce21d4049816e82d705ac0b7c06114aa0224359815f01c21c6c52d867924ce2344469889f116259542b8858114a2293409d850b05fe412ca84416b8b02150c526415f80c22954044815f180229340708aa9000d059e0308a550d66038433c95b082bf28cc0308a550e36001c523815f0cfa05b4187926711ae234c45380890d6638f45428a4f15a22a4c52b415f94b6291c519806114aa022435980070e36360c2a18a5281c3038407fc00700c2295433d808881c3018452a8007148e0e4452283991466))) (q (ReplayFast.packedGroup 6 0x50c477080b1014632b4363824a816301dc03e807b1c523aa2051c07700fa01ec754800d016618ac32d86491d363bc419b860704d63a4490a94f90f1e3aeca108d7c80df02bc0374099800600dc02d8095015e01dc03e80d91cde063c72c8eef1eae3b5c04c84d1022a3b8a04cc07d00ee028a04ac0af006e000c02d8077012a036406b84cd09920eec0588099031e53241e586a50e2e1cdc39a80bb130e45140838154812b02bc01b800300b60254058911f01fa01dc03d8cd71d4a0484abe929d0211048603d8077223e063c7268ead0bc2495c08ac539012104268b180310226461ca59846881fb0b8498740b180b6447c01b80b1250a4c3a058c05b015e03f204ac0af006e000c02d80770d46025439b8735076e261ca4e9145013205540c780b0812b00dc00186a3012a518404c94c907960b5204cc0af00b601e403b8e73013239da04ac6a300b601d42df80950b3208b408492690389042611685bf00b601d40ef8177066a00d4029880c8163041c05d4095815e00dc001805b0bc211a460980310162063caf180bb021202544f14109828e05a2083c09100ee1da477585391cb902ee03b8edb1daa394c29c8a130b3e2842058c0af006e016c03c80771ce639dc3b48e690686399a057c0030b6900de02d807900ee01ec01b80b081331da47344037806e4f1c02d807700f602641c187511d45026651f817d00b600dc9e386c1015e351c9db809900aa02ea057c0af0b3212040ca8424815f1b0403a81532ac100de05780370006016ca2580ad0512447c08381091826109439b94d88213497454a40fd80ee01ec7588ead0ed23a92058c2891cc502be02d807700fa01ec1448ea881473bcc037c7691ddd00de02d807700f61f0c14483271d45000e1c580030d92016c01b817b164e01d403e807708c6027c5ad8ed6806f163403a8551038a39bc9e2845f006d004605789e6800700442c6805b00f201dc03d806f0146000c0e18e632c5a39a4057818b1cde01e403b84df08ca43bc73840af87462742051c57b00f201ec4fc8b7b177228ac35a839129021c749bc409587462dea037c9e7022a278a001c6c30b1a016c03a806f1946000c388860129c61a94057400380de328c06380c50b1a4804361817f02f6004402d807500ee028ca718467156202bc14386a30006502c0d080fd012a1cd486e87172b560d146bb8ecb1cfa39440b18ecd12590256361949d2c8e0252001c46700ea016c2c686c3015e1a8c06380c5240201dcb9e8003091221fc96b8541082a02c4a4e8457012b1d3404a40b18e6a437438b95ab068a35dc7658ec51ca23b4475981610dce1fba057c2c1057e00dc24440a380b605ec3618b270b1a01f403b870d0e2a159476b8eef01222adc03e80771cb214e411d8ee28123277c1d189ca80df016c0bd86c300ea01f403b807b00de1c442b085651d523bbc4c886a705063b8c3db8b351dda2c0410f8e591d0a14e4952406f8d8605fc0bd858d00b601d410f81c700de338c01b824d1c561eac233814080df1b0c1618121060d00de19390cc8023163402d8075012205ec008821f26c5004628580a329c6163490086c3012205fc06280112dba122443f806f2649004628594e308ce1b0c2c681391c5600dc14382c100221cd482d40a38d8602440bf817b0a16163465182490146134c10f85bf038e04e43d540918b1a070c29a81e50b11016e02d809b0522029c05780b1016601e403e807b012205c40ba814713c627e450f8b7b0d6a15dca408109104a1beca27414780f201f403b807b028a21740a3417580b651d20b8c07900fa28ac4f38a2502d215642cf888711f22a3c4e0831728e5024602d8091013616340b8817513ce01e403d838b13a2520441388fb1af6286a0bac09b00f201ec1c5811502ea064c7f38fff055a0aac1729639115d064e03c807b09be2714a40882711f635ec4f94175813605d426f818b874627120bac07900fa01ec8048fe705620aac35195e71fe6403c3728ff90e9e40320b8d14f224e583a08ac07500f201ec4ec89c31b262174923809f287e26d204fd25d0262230a048c05b012e026c4fc8a2b0d6a0e2c2c6809113c601d403c807b16f60e44a4083a3104e23eca6a898708ce17ec04f8e1f1776166c6279207137d027e361807900f60a1c1458d531fca58e43ae85350af502464f1807500f201f46aa856d0ad6144c28585110b3615ec0c5870116f5016e0d3875f00b6027c0bd817f0122025c01b86a70d5a0a1c13e873a813f016c0d781b301360a440c8807900fa01dc03d809f031e04540a2885d02d2051e23d89d9138a051c4fa416980f201f403d89e713a228940a3d1cb2901051603c807b248e05144f09481139905168e4807900fa156208ac0a7000202bc05880b300f201f44f189f91456287c5bd86b50aee042438e8d571aa21d0c6a5409f80b6069c3af809702fa00dc13c405b828a069c124809700b6159439d87452335016e08a81a7028a0ab47d981b3036a025c04d809f140601e402d89e5139e288c50b83a32741016e0c982ad0ebe01d402d89870e6a17ec4c284d91e8e151202dc2450c56051c7b583dd00b5051e3948a0300f201ec0b481470b462764a9b89c4813f024404b807502f205f404f92e522de512a0a3c07d00ee17bc30783f7141a28140a38a06822b069c0a282ad1f66) (q (ReplayFast.packedGroup 6 0x259a04ac07d00ee1ae41fb832110c20fa2038c09500f201ec04c83990afe51143ea87df248e520404f80a11402028c4e880711459028e38d8f608143027c03c807b012a0264a2287d5248e52042d889d0813f01e403d8095013251143ea9247290245743ed88610fbe15fc1cc8993000201d403e807708f6027c05085b111c2273c4d985f50812040a050c9c500e227f204fc71b1c21026604a800100fa01dc04c85b1128e254c23d885d22ba512c1ce800124c2252a04cc09500022504042881f106256bc1038904812b1b0c4c989810ee23d0a048c07900f62744a4089e6810b000403c807b128252044a2406f9326276451a89e2802301e403d94808003264c08d8000801f0e94006c07900fa15648f1964880070e944de4001801e000403b807b0622000c39b925d06de31541d9800d071a0524751400d8e6e0dbc62a807900fa0e0c0088ff68007000418880030d020caa001c001000605e4188800f001a58740a4807d00ee01ec2da89811216081c73c8e871d0a0e0c3518e7f0ed23a2a001c00106220034001807900fa01dc48195fd071a46c4a5c828d00de04c409b890b01223f6472f808501410246103898080df439405687630ec24ab4ad4400f800201d404f8036801b0004006800f13c200de1888988801f00344da89e300fa246407289de801b278c000807d0e6e0dbc00689e12bca4dfc0928f1913b5003618b807500f201f403b858d28d206041d983b11fee399c1c6846525da0a34352891b1ac50006000836f0002003403c807d00ee3b240488ff680030034001807d00ee01ec1db800f000226644d983a521663b5c4e882f521ae4322000c003001a003c1db807900fa01dc03d94810746208c4138ffd21663b5c6b3880711f606cc0d78f4b206e0004903806f006d000603c807b2902209c47d8001137e35ec4dd400180f201eca40882711f6208c403882110320e8c0c8872d1e761b2c00089ad20e2269a000c30d0722029c000807700f601cc04a857b0b86145c18f40958eba1ac435d8241125228b2007c079133a270c4f189b50726496c41388fb2412277a006c00300f200342cd800f012a26744e189b50726496c93e9206812b003c006859b000601e403b807b006e2584a40953710461cb4403806f80e6270201bc07900f603bc4cc400f801e003412480118e6e01d403c807724ba04c41b7830f1b6e399c1f591792321003e006824900f201ec007801106de3f8a008c9c300f201ec1db89b5075a3f92007c00d049225842cd807900f654dc1d187290e5a1cac7f283b703e20eec1748fe31fb60d2c9c48f70801b000c01b807b001e004400680771d5a06bc80d806f1386081c489406f80f60044007800d00ee3ab40d9806f24ba0edc4da83ad216901be0018011001a01dc03d800f1d5a06bc80d8095074601ba04ac9ad133a081c4874011800601e403d8011135a26744cc9481103e20c4812890e802301dc03d801116f6270c2cf89cd13a201cc40488631b26118c4e24011800600dc008859f00f201ec1c9837b1046218403789e113ce118c6c989d880df01e403d839306f6208c403807700b701cc0444011801e0034037801100b602460d9925c802301bc008805a80df0e9494d405b936a0e8c4d9401180ee01ec1b78ea2801f003400186a31416003c008805b2bee261ca4e909c80b71a740da8db28023000c351800f00b600347ad80771db63be477a80110dce0c0475f405b8d4a1a8c00684c100060634278805b09f1003e001800d001e01bc0c684c10796024439a8de72da102464c380370d9a0242037c06f001e1a74001800d0602000c01b8f5b00ee02542e280990dce1b8c73d8ec1036236ca04cc091006d025603b87691db101be34e8003001a06d43b286a314161d343a88745234e261ca4e80b6801f003c006405b818a1fd47a8400f80ee000c01b869d0d46003c6a4805b09aa01bc74585c30122168c4d386f513bd01be001869d006e003c02d84c10d4a1a8c5058077036248a4b168ce91dba1fcc3fa90dd031e5274083405b8d4601dc77b85c51d1606c40ef876507961d343a280912a4657c4761400f800600dc352869d0d46282c0da81af229e1d948fe809100b617143a687452276469c4c3949d001d016e3a68b20801b016c351805b000601e403b807b0d3a1a940068e732022453c80591fd1fea1b9c4f389d12a6e1cac50d400d80b6000c505806f001a0b6c9fc400d812a453c00680b5016601e403b8e611cee39d4732939b0c5e4e9a04ad14f00f201dc3a98e6680df016c352869d000601e403b806f1ce2403c04a809123fa3fcc372900d00f21d4c7fc4095800600da037c05b0d4a000c01b806f0123168c50d406f8b8a137c048806f13b2167c3fa89e0812326843fa859f135101be03b807b0155016e02d807b00f23fb488f8003229e0c047f381a51fc1016e03c807b1fd2447c00184cd0d3e016c8a78fe70ebe447c03a807900f600dc8fe85c51fc23f44079874d029e3fac7f286ed0021016e88f800300f201ec34c8c751fa200dc2e2914f1fcd00de03c807700f6278c5bd89ad2902208c40380731455000e04c805b012a39bc03b807d00f63aa401b80031dae4dec7eb400380fa025403b805b000601bc779400380b601dc03e8095006e39bc66b8ed70132000c0c78e59015e3bbc04885391dc6) (ReplayFast.packedGroup 6 0x499460683548013000c40d842a800710ac06b807106de1fb42a4854b000635e49c7835480070004038836f0a9617042a4842b0956035c06380cd233210bc84a917d0fda0c3c199836d0c9e19741368323229a149402d877d2bda199c6ba805d03b23efc0278003042e064400480e1163e029444e8e211c5e389a004d0db21a63b046f6804b1b19000e00081d9000636a40048b1f05b25cc47a040758cce03a40304071a2fa01c2039c0c7085501c62178cf70fda0c3c8d186430c9e0c6c6f093fd1f3501be39b864d0d2501b6b838bde80c74a7c5a8405b84724532007c6b704065c5c0074027855e14ea008c5230a91003e41889fe8007039c0458e888003000400188d100dd000e4b3807900f6207c001948112c1000e0078003033a0042001c00300d90046000800f0d0a05b44c140038006003e402896700ee01ec044807312ad000e00882890006000439e807528960c44a39823914c2003c9fa922b234256041a690ad251d003e0088003049a016caf28075062208e48a6824528e6512c1ce80010512233c8ae888100c6061403887170bf6261c007807d0cde000403a8239049a453438b85fb130e1c8c2f68245004e47844fa85ab13e501f6000868500f201f4b46855d1445003e03a8239229a1c5c2fd89870bda0004342889f0e7a01ec19c800f07da02e4310860d173e212c85e841f142d01c61a6800e80c7016caf282890622298411c944b00ea4b9438182ed04cd016e1888075027626e4606401192c2207c008400fa5920002006c34d251d000e000800f0006016c0068685141100460088966801b00044b3805b001e27bc25488cf22ba000c40f807900f61c84a40830f13925134144839d001a283202dc8cf22ba003c001888100f201f4a1e805b00c601c44bd80010e7a01d4126825323822eec3e7877280e3207c4b3800100f201ec3909481138a0a2408c839d001a2802031c07d00f22204a1e881f12ce000403d8063033227d41c581ac80c701f403c8881287a207c4b3800100f6018c51194810952273418b828924564f6ca3e40638b62203403187150dfe0cba031c4630b165a740c38533023e0cba02dc0030d0a0002001c88100ea01e403e80630bea000c4ba943d00b626844d4858b15e2098417394f7083203d457c405b900a259c03b807b00b5018e4ba8063100a259c03b807b00b601f403c8881287a207c4b3807b134226a4a408999083226c449e86b31619018e402896700ee01ec4d780731459003e467915d0002259c38c8063010a1604048800f00ce26bc1cb953e801f20141228071135e01f403c8881287a20141228071135211ac40f896700f652044cc800f127a2c3435a89b0801f01d4007409180fa01e44408085287a11ac40f809112ce000403c807b00ce0664511838b2902273a048c07d00f22204042943d103e02444b3800100ea01e403d868504a6012451190d129021b2c4e792e505120c449fb409180f2207c4b3800100f61a143909481139e0a24b2f839d001a28b2042c80500022824033824500e21a144d1407192ce01dc03d83970549018e42f806312e901be8e88721000101b609f800080c701f403b86b9290d003e1408c7722f100363b68e1b0d965c244c3400380ce00064b3800d0006000448781fd0732264c03c8077001e26b42a189a3134e160c09384ff0a361f640d4400f80060004487800d288a1f7c44d908f134d0006006800103fa242a000c00d0732264c03c8077000251140d489810b060252000c7dd106e00044ae8f8f0019000600683990006264c000807500f201dc03d873701120bd40398301100e20d41e2839d06de0c3c7f7836706ca504c0a68f2c801b000449c4003800601c403c807d001e287c00687d523921574509400d8006003c038800d143e15e44f1839900f201dc0d481fd1259003e0388993000201e403e800f0bea01b44f089e700de50f444388f900c628d4080833f136a261ca0889c280df264c2a189da80db003c006808500de01b404840958a8625d2048c9930ee248042c78a0480db264c0428579073217d43b88071000201e403e80770e3a50f428088892392156c41381fd259601b4338833f01210216038897a801f0034038800f144601c44f083990d86264c3b89201008a163c4fa8095140d003e4c98771001a000c03c807d00ee003c04289df07320264900858f141214042ad81fd126102661cc857900f201dc04a80a30fbe06a490081fd0b1e2492042c57913261dc403c807d00ee157444288612402163c03789e5290a276a037c07900fa141403b83990ab607f4030400f80de15e403c80770732003c44487df035207f4036c6c313260114490400f80f201f4a1e86c313261dc490080450b1e27ba006c00f110e0034036400f80e20004007894c80db000449f86c30006253c4a280711326209447c80851e760a24365804500d900360388001129a003c443800c801f01e403e855d12950036412800c800701c4000807900fa000c4a2894d0ab2003c444893f104e003604280711326000404c400380e2264c0008003072a0e644e189e10622512c668839d24ba00344da40038afe01c403c807d00ee000c4f0855911121f7c0d481ff1231000e0388993000201e403e944504061f543ee91c9028a20dc2ac80030133018c1b782bc8007000c1e3407180e2)))) (q (q (ReplayFast.packedGroup 6 0x2c00189490d2a58dc03386c7133e0c046cb401b802a00441b7800b00060c3c00d8029003a25544a4937d07fa0964128911b0be60c046cb8b1f00421d942f3863b023a055c2a480c90a1a327a010c58f0a910076008836f0d7e1a54001800b002a006c01486bf0ec61d7c358801106de007412289490216179413b82d7004203aca0d84c70cce00bcb1a93930e2217b406282ed05ce5d8427a810f289203e40168c451c1a2cb4ad8402f869e060a016c02d00c100a6008801b002a0dbc00580030a92163c298850d0a1e00bc3488029129209341298f3712aa467c05f810e805f09641289179233e1a4c05f89f7153500a6017801106de0054004800b0a9249042c7801b00061a444a4949f12aa03ac13b806101d236a40c781c103e635b401483c3155900be008836f002a002400585490b1e14c4287850d003a006c00192ef0cca45e479b839d0d221e8ca4f80e914d10076386801c805b267c33380299e8205946f64025a6d240040448c6509ae4bd449382f51e622e3a010c65f0e220076bb08548803700441b79508802b00441b7854a8023002c001895b002203746914011a7be477c029800b0006256c00a8b71037a0074008801b03e500469ef800b0006256c8ef801516e2008404d80108043014c0de84f1003b178c4aa84972995005600e801523be0074008808703ea164c0e1813b160215240958a3501e100768ef8011003704ec2a240119716004400ac00b0006256c35f89548023000c00591df00222c0c2a1812880231a543338bfc80170054001830f00221ce400d85f3003a0dbc1a795d90cd2187430c911b25a6019c01e802126c2149ca2884611002265493482430d460b9c005810501b6079c06088588043006c00880030e72005400e834f07ae576200ec5f30e720c3c88d91df061e4b4c58e852728a24f7c583861d25de372cb06807e8037004439c801500060c3c00e801b004251e402a811112c6149c38b8a1522610086010801c8037006c010c36f0d29006e02b8739061e4b4c0b586410102419c00d8034803b00440018015061e1ce4969801d069e17ecb1a401d9c120caa008c01102860c3ca01832f061e00443478015003a0d4c969834b28060fb4001824500ae53c400d84110b2a0084126805b166e1b2497c8b010e2e1dcc2f385d512aa17b4b4e81c109fa2bcc04680290ed20092014c061197a07f459840259502518c46888db113e20e4306815100a218f41e1927f1931008602b802e803b500c8ef4011803a0054010802506a60c3c2fa80110e2d0096187832b003a0054a01802180060dbc5818d272856044492e401d8d2618746db4015802a0c3c8f28020802b00741b78327002a1ce40128da71eaa1524294854b0052060c2f393428053369c7aa818328be179c90040258052187c00e836f002a1ce47aa834d0e160c9c001802d011a1524294854b0eca179c0258025009e060a025c4d70c42060a016d76b166a131c14a88c68053187c00e836f002a1ce47aa834d00061524294854b0eca25542ea8af3001200b200ac01d002a0dbc014854904a2185c02b830f0806012c1b6951f01964534414404b84a20c3c6e5914d0e2d00a600a801d06de015c1938029005f048c9b84029861e015c96984111b4e3d54364854b263a060a00ac057061e00a49cf8029003a000c00a805706de096c34a810a802b0074014801b00ae0c9c187824d24aa0c3c02d8015073a0dbc2a586c9166e4c748d78074802b0dbc2a5917f0d92000c187970b04de005459b84bb12aa19142ea866715e600b604687691be1006e02b802b0036096c364940080530c3c66d8021803a0dbc2a4401d861e007439c8f9b06ce09b46e5832900ca00a4010893502d6185c581802e805309b439c830f00ca1524010c30f1816020200ec003061e00741b383630e6e54bcb9380571eaa547c06280d905d60084b3787fe803b0074349830f00510076187801d00531cdc1b491ed1b6d00761878329003a004caf2401d861e015c0018d271b964dec40d802100c200a4128801d006249bc9a394031b1d00a66d38f0118325a4c9a340219a4e03fc08781730eca178c2a5401d9f5a13d2004c6211431000e001802d009600741ed87ed061e509c02b8008803b0f6c01087ed061e00a400e94312962206c1b683670caa0dbc64f85488097000c1ed87ed061e0174ac4804a80bb000c2fd94b0805b000c1ed802d0bfe10ba025d43101ae055a016c3db085600ac06380d7099236444c886c126e50086010860328620a343574021a5de0f6c3f68021003a0ee40169113193e50c40059374805b0ee400e83db0bf617d478489352e0a5602010d2ef061e00d4995800980aa0842001c30f000600cc016803100420f9400493ef22621cdc21880d70096240c2a4854b2386163c7a3813b0311012e00183e700420c3c016803307c600c41f291310862035c06380d9009605bc147404b800600cc018830f005a0f9401083e3001244c421880d904e6035c87880c723b252d49f7873700960c8c2a4854b0b1e3d1c09d8217064e17ac183969f03f6066426b404b80060c3c03793ee8013000c1f28021006200b4187800927de44c48ec806f19ed0026187834d27dd000e039807106de002401e80031b96002464e84d100e20d241b7804a809f19d4044404b8fda10bc2a4854b2132) (q (ReplayFast.packedGroup 6 0x32d457f8db0805f17d4035869315da000a010d12100050066390800b170e1cfc46b878711a221bc42f92c90d0a001c33b8b850d7e17d4342913d0b020fc448a800308f222e402c8c7e802f499c467915d048a045c5a18a8f0b562d3a005c00b09521cf434a816d000e19f493388d1113e005c09d837105fe4d2c2f886b9185e439a00bc007001619f493388d110de12a439e869502da103400c8ba707ea1ee40018037076e005a00cc67d24ce234444f873d0d720fcc7c4861121e60914a528311068630c48864017881a30bc886400b802e1cf433380190d86012400585972aaa04ec9f980e30042179c3b940218d8652cc0e396b9012e3fec94495d10d4d0066005873d0336005a005c00b16d1005e00b802118920e5c1c8839900322b8a010c01700162e341cb839100332d4c0ce8b7c802f01845b4946311b620e400b8b8d16464f3a00bcb8d0016001ca3188db1072233c43c915d11a221bc9e78f3b1eba2a3c1d282ef0d9607d42cd85bf0342000c8678d170aea097c01780471a4100560308b5b12d1000e0018b88801b256c0034003800600345e6400f8e6a1dc400c400d801e0034080873d16a20e5c00a400d80122d9400b8bcf01123ccc36688f70f0e0034018803f16a10036006846115322eac3358fc5000d005e5e68003800e005c0018b64802f01041cb801700620084022800f0e363fc402892fc8083005c5a84021801a005c022800f0e361b04a7a9177006200841cb804b00810086007800d29ea013c365801700620ccc3028c210d9a307c39a85fb2e0e507c13d96b110f6469c5f9874f0041013e00b800f001a2d4479d88f3009e0b3a00bc089002e003c006805b00ba005c1d2800d17962edc5e18bab236a3cf4a53405d801e003435983a50666001c33d805d151e23cc44f868105fd01762cb813b0d022b043fd8a9080b71dc47898baa802f003c006846b00b615f42c0805d176e11ac09d80070d02150c00b405d801e337c2a18d3280b72f0c35c800f0e36003402d8b7907223ed4b598bca80b70034199819c80a3329c2a18bb6809f15ec025c681204d011635d86b31841003e5e9800916ca1c9c5c48089008a1a140338b51048a003c08b404581122f340228031253e2f4c00486790e421cfc46888cf103e457440a8b8916ca3cec79986cb0346013a022cbd3179a19e45e98009179a1c843598e4f0e7e1b2c46888db113e20e402280f7009649fc027cb792cd62f3a025c6c3001a00245e98721095232c466185fb2e12507cb5885e10cd20c246f28b86808b2e245b28bd30e421cfc46d8839074a5be45a84011a4ce234440f944100220dda011c009004500d636586cd00d900be38c88d1119e236c458915d1072390486840118d9602a2007c67f000d00360178bd3001e0024003800d156a2f345c48bb718122d9403081fd07ea049c98d8f8e801f004418080310d02357455a8b5101122e240078543179500c60318bd08023018400680110012001c2a1821b0d0216d401a8df7195a19ec2d2401180220034018803b8a86086a018c009006200d63408159062a0204ac040318d023062008c97d0012003400886c90d1e1a0439a85fd0a86086c030803114ba363a018c5b504360024003932d1e22149438b8311076e37dc4b4962f195a0fcc6174011802214ac6d94011801a004401a8253049a150c10d85430012001c340874d283a57942f885b5006205643b28d8f0a522a5c54380d115220fcc88540118d02004201ac74d166d0046198852b0e9a4802006c03504aa1b1c006842d08965604008813d032d0036044803504aa550401d813306520024006810106e1003601a803b0d8e012c022857b0012001c0068b8916ca2f2c5c583a51911012e0048693240900ee01a803b000e0024027805100962eda028c6b51755013e33586752dea2f3a025c71d001a22c44798035009604040278d0518c63ccc658404f8e3a13741f8809308fe0bbc0438cec809700bc5e9403b8fe233d42c28b28806b00bc006801580122f4c0448b651712018c398872d00762f3c36586890e6a0052017c02f001205b2017c0890e42001c004867f005e31a462380670d0a091408b8be8805f001c33f87210016019c34282451712045c5a8400d97120e6455a400b866605b45c6800b001a02241d286e522c10036199800d07324f3ca2a8832801b05b455c400b805e0e94199816d0e4e1c6439f91e9145e234446788db11a61b2c40a883900160f140d58c7b073259ac59f400b95720b342cd84bf0d960e941cc8f8f03a203b400586d70dc21bcc00e8baf21fe2f32005c82d111e002c006805f067500be1d28f2f011100b60fe809c805307f4aba88711f1d009697783112bca46842fe896500a6009ca4a402180120c446e7971923420ef4a248ccd109d00762bc88b08037023400340158be61b7433040118806034a000c001019d003600095a2801700043d84009800e000e008836f002a0084004801b003a25542f2800b00061a4c00980eb0d7e1b0c012806100520034b318fcc8053005400d801d12aa1b04b60938e801b00441b780030016005400d8327003a255413b802100121a4c2f285d31c4a1afc03089590d820c3c7dd87690b764004292813d026a0032012c4d5098e0092010c01b0e7200441b783270bf60c3cb2e8548803b004400d832706de) (ReplayFast.packedGroup 6 0x4cb42a1896918e645ac46e80050015003600187d102b200347c9800f963e42fa006c003199a382403080030fa205646398089001a020c09790e8800746840048b5b0012003c8d083b700c200546398f93000607d48cc801107b6023c53384a117522d845c2809d16e9004621580cd256e43f2007c159265a0c5419640038002006400491a1076e150c03080151f26461c00189eb27620134134800e8007000400491a1076e004439a854300c23e4c0928019002a461c2ef85d72816004c19494f5036e1c543898269000619a434d90a7002d00660008013001246841db80110e6a018406580c501aa056c00a8f9313ba25949a886688027000400491a1076e004439a854300c25ac4009801901aa056c00a8f932816175c2ef812506d60ca415d90a70e2a005c001401984e256acbde801f005600cc7c992b70059004e16e91872f7a25a2008c0010a8600248d08b5b000200248d083b70ee2004c008832929ea1c3c3aa86bf0d1d005e5a78b4d002e2d0a009c32d062a05647c98060802300248d083b713d650cc7b7932d085e005498f801b27a2013402a800f2bc21a3a007c9dd00c20edc7cb828f214e2d3c5538b47169a00a45a1400b8b76437a003c0010d0257941888009000e002cafe80fb24d9002e003801100021a04007800b00260c4400e80190eaa1c2cb9280210a86057a010c00b17150066000800b00310076000800f0016008400cc7711715004600086812bca003c005801d00260c449778009009e0174010848109221dc40c691b10cae044c7d696c900220062010c49309221d92007c0010d02003a003c0010d0200740098021000e43e2010c0010d02004c010800700021a0400e8df280430004340801d007e014487a400fabca003c005801d1e220032007c0010016004c18886810652579402984f10a863c4457d946680170004030831100120e2436d8191003a004c340800b183215142e0800f008600846d08df30c622f140a58b6a804300fc034805e803b008c00083110652579402980130012067c977801d0e6a52c48ec8082803b4fbc425823b212a035c8db8e5480270004188875306525794029874900264bbc0048021003a00b438b91a30bfa00940068afb12aa06348d8401d80020084344875306220ca4af28749003a1d34004819f25de1b6c4b28717005e1d9401383bd28920364176912e804300043a9831106521d3401086db1a3600be2c9854480430084347402d8e221494698402180020c443a983292bca014c3a4874d0c3618543b287170a4234c200ec0010012002c36d803a802714b40b5400180020074009954111fa102c01180fe80270024023830100260dc40258db8803b004c00483b70d2a199c025802321cd005e28390ce800300b40048001002600f2000c031005e005c00080390b020082000c30d07220dcc1db8045000201841b88d6111624ba440b81f50e5a55344b4401786e60edc022801708c20dc434a866721cd005e02380890722424c43d827b0d8200d2000c08900021ad401c400180821acc000804908c209542fa8e23003a005c9e8400780b600fc0038df480b7016c6fc402799c6009a02fd02b1a9a3e8a02ec05d208a413401f8dc280bb017402c80071b8d01766df80512091016e02c9100800f10ec0034059887a001a02bc443000d01462238006807f10fc0034037888a001a001c569000500962f9802480230f7c008402d80260024030803d007e00dc018802d005d013e0758006800300045ed4035800200d2025c00109ad01260008af6808f00044cf4045800230f2020c001146100fe0008abe807b00045c0403980022ed201bc001179100c60008b92805f00045b7402180022f0200ec6c50802034a00cc5670005004e004801325c5005e00480bc8023149ca23400b8622579401c95fc800b103402b89350b221b2425240018012002c002800100ce005c30e8d0704b2555c128914d0d0a1cf4349808900321c8439f88d3003a2f945628011007a3112008c68500ce094435f87190de600445fd810d17dd0076390873f11a2234c34280670c3a341c2fa87190d6e2c2455686f3003a2e141a380028033002c002808900ce091400c8721022d006600580050002005c39e869300ce187468386bf0d0a2c245a18011007a2d1200bc0050002002c03386bf0bea555c0039139122e590c1f691790d0a019c390873f11ae1e1c468885f11a6091435f85f50e3202247248019002e2d1c5c280c308f22ab42bb82810005005e04487210e7e233c40a915d11a2207c12286bf0bea1c6408b8017151e3ccc5a581a301be000c2cd8b4512fe2a9a00ccb5d022e2d0a002c0070cfe0222000c0012592002c033873d003200140108692800b096435f89550009008600580190d7e2554005806728ca1874964800c8033002c00092c900ce096439e800709e2001430e869328ca256a002c00722724dd4693400180161a14aab87210e7e234443792c9060200840008bb12189000639e800b0d0a555c964803700321c8439f88d110de00845518d430d260014a32803d00be1cfc46d8839076e30c48709459078a03b468182c922c238cc00040218e7a1a140338259146e00dc01780f500410066964800b00ce555c342873d0e421cfc468886f003200c401bcb070d4200f4718403184b228dc5c3802f01ea))) (q (ReplayFast.packedGroup 2 0x438c028805921ce4384097943104ea43a2001c003001700240038b5a800700240018005800e0eda001c0610002000c00480050ee2002c99689690bbe08a43b240058002000c3b8800504aa003c005932d12d231cc2ef87650c36187c041400580c20014005c32b10a63e4a002c00100c20034001824d0ee2) (q (ReplayFast.packedGroup 1 0x224006844f09e2059c8708491007e36cc8734007800a002c6f78007000604b402b803721c2438c87392430986063418a8f2902ba0052006c00b1bde) (ReplayFast.packedGroup 0 0x868100120014005800721be00040058def0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40512 : (runProg 6 (evenMask 217) (s40512,get4 s40512 0) p40512).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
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
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 54] [57] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 36] [57] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6201 := (m.poolC false [10, 33] [57] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6617 := (m.poolC false [33, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h63 h64 h68 h76 h84 h90 h94 h96 h100 h107 h108 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s40512 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3521,Z7367,(R u1 Z4 1)⟩,⟨Z772,(R Z4543 u120 120),Z772,Z772⟩,⟨Z1744,(R Z5242 u96 96),Z1744,Z1744⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6851 u68 68),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3735,(R Z7590 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1049 u53 53),(R (R Z4844 u76 76) u100 100),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1951,(R Z5519 u96 96),Z1951,Z1951⟩,⟨Z2687,Z6938,Z2687,Z2687⟩⟩,⟨⟨Z387,(R Z3939 u107 107),(R Z7761 u28 28),Z387⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R Z4982 u96 96) u107 107),(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨(R u57 Z2089 57),Z5725,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2941 57),Z7045,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z635,(R (R Z4163 u20 20) u84 84),Z635,Z635⟩,⟨Z1485,(R (R Z5113 u20 20) u84 84),Z1485,Z1485⟩,⟨(R u62 Z2365 62),(R Z6729 u68 68),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3327,Z7199,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3593,Z7439,(R u65 Z23 65)⟩,⟨(R (R Z810 u76 76) u96 96),Z4624,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1787,(R Z5289 u120 120),Z1787,Z1787⟩,⟨(R Z2607 u122 122),(R Z6876 u68 68),(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨Z296,Z3778,Z7626,Z296⟩,⟨Z1098,(R Z4892 u76 76),Z1098,Z1098⟩,⟨Z1972,(R (R (R Z5589 u96 96) u100 100) u107 107),Z1972,Z1972⟩,⟨(R u117 Z2758 117),Z6970,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4007 u76 76),Z7810,(R u65 Z431 65)⟩,⟨(R u90 Z1316 90),Z5005,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u108 Z2163 108),(R Z5776 u120 120),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7073,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z665,Z4211,Z665,Z665⟩,⟨Z1555,(R (R (R Z5133 u20 20) u84 84) u100 100),Z1555,Z1555⟩,⟨Z2406,(R (R Z6754 u28 28) u68 68),Z2406,Z2406⟩,⟨Z3376,(R Z7249 u28 28),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3641,Z7465,(R u1 Z40 1)⟩,⟨(R u65 Z856 65),(R (R (R Z4751 u20 20) u76 76) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1830,(R Z5432 u96 96),Z1830,Z1830⟩,⟨Z2640,Z6896,Z2640,Z2640⟩⟩,⟨⟨(R u71 Z319 71),Z3830,(R Z7690 u28 28),(R u71 Z319 71)⟩,⟨(R Z1127 u94 94),Z4922,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2007 71),(R Z5626 u96 96),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z6990,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨Z493,Z4067,Z493,Z493⟩,⟨(R Z1366 u28 28),(R Z5044 u120 120),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2213 u44 44),(R Z6021 u68 68),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7126,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R Z701 u94 94),(R Z4359 u120 120),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1608,(R (R Z5155 u20 20) u84 84),Z1608,Z1608⟩,⟨Z2454,(R Z6787 u68 68),Z2454,Z2454⟩,⟨Z3427,Z7275,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3675,Z7514,(R u7 (R u1 Z101 1) 7)⟩,⟨Z935,(R (R Z4800 u76 76) u96 96),Z935,Z935⟩,⟨(R u117 Z1903 117),Z5454,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2661,Z6919,Z2661,Z2661⟩⟩,⟨⟨(R u7 Z336 7),Z3873,(R Z7734 u28 28),(R u7 Z336 7)⟩,⟨(R u71 Z1165 71),Z4958,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2047,(R (R Z5675 u100 100) u107 107),Z2047,Z2047⟩,⟨Z2882,Z7010,Z2882,Z2882⟩⟩,⟨⟨Z548,(R (R Z4135 u20 20) u84 84),Z548,Z548⟩,⟨Z1387,(R (R Z5091 u20 20) u84 84),Z1387,Z1387⟩,⟨Z2334,(R Z6533 u28 28),Z2334,Z2334⟩,⟨(R u126 Z3202 126),Z7156,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4439 u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1695 65),(R (R (R Z5190 u20 20) u84 84) u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2495,(R Z6822 u68 68),Z2495,Z2495⟩,⟨Z3469,Z7332,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3533,Z7383,(R u1 Z11 1)⟩,⟨Z779,Z4567,Z779,Z779⟩,⟨Z1757,(R (R Z5249 u100 100) u107 107),Z1757,Z1757⟩,⟨Z2581,(R Z6857 u68 68),Z2581,Z2581⟩⟩,⟨⟨Z267,Z3741,(R Z7595 u28 28),Z267⟩,⟨(R u117 Z1058 117),(R Z4852 u76 76),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1956,Z5534,Z1956,Z1956⟩,⟨Z2694,Z6944,Z2694,Z2694⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z3978 u20 20) u76 76) u84 84),Z7771,(R u1 Z396 1)⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),(R Z4986 u96 96),(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨(R u57 Z2099 57),Z5732,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7051,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z647,(R (R Z4172 u20 20) u84 84),Z647,Z647⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R (R Z5119 u20 20) u84 84) u96 96),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u126 Z2380 126),(R Z6734 u68 68),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3337,Z7208,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3609,(R Z7445 u28 28),(R u65 Z28 65)⟩,⟨(R u1 Z823 1),(R Z4662 u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1803,(R Z5300 u120 120),Z1803,Z1803⟩,⟨(R Z2612 u122 122),Z6884,(R Z2612 u122 122),(R Z2612 u122 122)⟩⟩,⟨⟨(R u7 Z304 7),Z3793,Z7636,(R u7 Z304 7)⟩,⟨Z1103,(R (R Z4906 u20 20) u84 84),Z1103,Z1103⟩,⟨Z1976,(R (R Z5593 u96 96) u100 100),Z1976,Z1976⟩,⟨(R (R u117 Z2767 117) u125 125),Z6976,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R Z461 u26 26),(R Z4018 u76 76),Z7824,(R Z461 u26 26)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5013,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u108 Z2173 108),(R Z5796 u107 107),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7079,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z676,Z4223,Z676,Z676⟩,⟨(R u63 Z1563 63),(R (R (R Z5139 u20 20) u84 84) u107 107),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2412,(R Z6762 u68 68),Z2412,Z2412⟩,⟨Z3384,(R Z7255 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3647,Z7472,(R u1 Z44 1)⟩,⟨(R Z887 u20 20),(R (R (R (R Z4756 u20 20) u76 76) u84 84) u100 100),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1839 u44 44),(R Z5437 u96 96),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2645,Z6901,Z2645,Z2645⟩⟩,⟨⟨(R u71 Z324 71),Z3837,Z7699,(R u71 Z324 71)⟩,⟨(R u7 Z1135 7),Z4926,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2016 71),(R Z5632 u96 96),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z2818 126),(R Z6995 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z500,(R Z4086 u107 107),Z500,Z500⟩,⟨Z1372,(R (R (R Z5061 u20 20) u84 84) u100 100),Z1372,Z1372⟩,⟨(R u108 (R (R (R Z2292 u76 76) u100 100) u107 107) 108),Z6097,(R u108 (R (R (R Z2292 u76 76) u100 100) u107 107) 108),(R u108 (R (R (R Z2292 u76 76) u100 100) u107 107) 108)⟩,⟨(R u108 Z3105 108),Z7137,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z705,Z4383,Z705,Z705⟩,⟨(R Z1630 u64 64),(R (R (R Z5163 u20 20) u84 84) u107 107),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z6794 u68 68),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3441,Z7285,Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z156,Z3691,Z7531,Z156⟩,⟨(R Z942 u20 20),(R (R Z4814 u76 76) u100 100),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1919,Z5482,Z1919,Z1919⟩,⟨Z2665,Z6923,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z340 7),Z3877,(R Z7740 u28 28),(R u7 Z340 7)⟩,⟨(R u71 Z1172 71),(R Z4967 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2054,(R (R Z5684 u100 100) u120 120),Z2054,Z2054⟩,⟨Z2890,Z7020,Z2890,Z2890⟩⟩,⟨⟨Z599,(R (R (R Z4140 u20 20) u84 84) u96 96),Z599,Z599⟩,⟨Z1391,(R (R Z5096 u20 20) u84 84),Z1391,Z1391⟩,⟨(R Z2344 u125 125),Z6617,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R u63 Z3231 63),Z7165,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4462 u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1703 65),Z5214,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2500,(R Z6832 u68 68),Z2500,Z2500⟩,⟨Z3475,Z7340,Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3548,Z7396,(R u1 Z15 1)⟩,⟨Z784,(R Z4591 u107 107),Z784,Z784⟩,⟨(R Z1761 u100 100),Z5258,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2586,(R Z6863 u68 68),Z2586,Z2586⟩⟩,⟨⟨Z287,Z3757,Z7605,Z287⟩,⟨Z1076,(R (R Z4868 u76 76) u107 107),Z1076,Z1076⟩,⟨Z1961,(R Z5548 u120 120),Z1961,Z1961⟩,⟨(R (R Z2716 u84 84) u100 100),Z6953,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩⟩,⟨⟨(R u65 Z415 65),(R Z3992 u76 76),Z7777,(R u65 Z415 65)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R (R Z4993 u100 100) u107 107),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u121 Z2126 121),(R Z5740 u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2961 121),Z7060,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z652,(R (R Z4182 u20 20) u84 84),Z652,Z652⟩,⟨(R u62 Z1504 62),(R (R (R (R Z5124 u20 20) u84 84) u96 96) u120 120),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u126 Z2388 126),(R Z6740 u68 68),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3352,Z7220,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3615,(R Z7451 u28 28),(R u65 Z32 65)⟩,⟨(R u65 Z840 65),Z4688,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1816 u100 100) u107 107),Z5421,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2623,Z6888,Z2623,Z2623⟩⟩,⟨⟨(R u7 Z308 7),Z3818,Z7652,(R u7 Z308 7)⟩,⟨Z1112,(R (R Z4910 u20 20) u84 84),Z1112,Z1112⟩,⟨(R u7 Z1986 7),(R Z5600 u96 96),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2772,Z6981,Z2772,Z2772⟩⟩,⟨⟨(R u90 Z472 90),(R Z4027 u76 76),Z7831,(R u90 Z472 90)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5027 u107 107),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R Z2187 u122 122),Z5817,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u57 Z3033 57),Z7090,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z682,(R Z4243 u120 120),Z682,Z682⟩,⟨Z1590,(R (R Z5143 u20 20) u84 84),Z1590,Z1590⟩,⟨Z2429,(R Z6772 u68 68),Z2429,Z2429⟩,⟨Z3390,Z7263,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3658,Z7486,(R u65 Z68 65)⟩,⟨(R u90 Z899 90),(R (R (R Z4760 u20 20) u76 76) u84 84),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1871,(R Z5443 u100 100),Z1871,Z1871⟩,⟨Z2651,(R Z6907 u28 28),Z2651,Z2651⟩⟩,⟨⟨(R u71 Z328 71),Z3859,Z7709,(R u71 Z328 71)⟩,⟨(R u7 Z1143 7),Z4931,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2022 71),(R Z5661 u100 100),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u63 Z2833 63),(R Z7000 u28 28),(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨Z518,Z4102,Z518,Z518⟩,⟨Z1376,(R (R Z5065 u20 20) u84 84),Z1376,Z1376⟩,⟨Z2299,Z6209,Z2299,Z2299⟩,⟨(R u108 Z3116 108),Z7145,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4411 u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1663 1),(R (R (R Z5169 u20 20) u84 84) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2482,(R Z6801 u68 68),Z2482,Z2482⟩,⟨Z3447,Z7295,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3710,Z7547,(R Z164 u20 20)⟩,⟨(R Z964 u84 84),(R (R (R Z4826 u76 76) u96 96) u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1931,(R (R Z5509 u96 96) u100 100),Z1931,Z1931⟩,⟨Z2669,Z6927,Z2669,Z2669⟩⟩,⟨⟨(R u7 Z344 7),Z3881,(R Z7745 u28 28),(R u7 Z344 7)⟩,⟨Z1184,Z4971,Z1184,Z1184⟩,⟨(R (R Z2077 u100 100) u120 120),(R (R Z5699 u100 100) u120 120),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨(R Z2900 u64 64),Z7025,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨Z621,(R (R (R Z4144 u20 20) u84 84) u100 100),Z621,Z621⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z5102 u20 20) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2348,(R Z6717 u68 68),Z2348,Z2348⟩,⟨(R u126 Z3302 126),Z7176,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4518 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1723,(R Z5223 u100 100),Z1723,Z1723⟩,⟨(R u57 Z2521 57),(R (R Z6840 u28 28) u68 68),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3498,Z7346,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3575,Z7418,(R u65 Z19 65)⟩,⟨(R Z806 u76 76),(R (R Z4610 u107 107) u120 120),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1765,(R Z5265 u120 120),Z1765,Z1765⟩,⟨Z2598,(R Z6868 u68 68),Z2598,Z2598⟩⟩,⟨⟨Z291,Z3763,Z7612,Z291⟩,⟨Z1082,(R Z4883 u76 76),Z1082,Z1082⟩,⟨Z1966,Z5572,Z1966,Z1966⟩,⟨(R u117 Z2748 117),Z6964,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z3999 u76 76) u96 96),Z7798,(R u65 Z424 65)⟩,⟨(R u121 Z1276 121),(R (R Z4999 u100 100) u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2157 u44 44),(R Z5756 u107 107),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7069,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z656,Z4199,Z656,Z656⟩,⟨(R u62 Z1516 62),(R (R (R (R Z5129 u20 20) u84 84) u100 100) u107 107),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u126 Z2394 126),(R Z6745 u68 68),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3359,Z7241,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3619,Z7458,(R u1 Z36 1)⟩,⟨(R u65 Z849 65),(R (R Z4739 u76 76) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1822,Z5426,Z1822,Z1822⟩,⟨Z2632,Z6892,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z315 7),Z3825,Z7667,(R u7 Z315 7)⟩,⟨Z1121,(R (R Z4915 u20 20) u84 84),Z1121,Z1121⟩,⟨(R u7 Z1993 7),(R (R Z5617 u96 96) u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 Z2789 62),Z6985,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z484,(R (R Z4051 u20 20) u84 84),Z7846,Z484⟩,⟨Z1361,Z5034,Z1361,Z1361⟩,⟨Z2207,(R Z5840 u120 120),Z2207,Z2207⟩,⟨(R u121 Z3059 121),Z7102,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z691,(R Z4324 u100 100),Z691,Z691⟩,⟨(R (R Z1602 u96 96) u127 127),(R (R Z5150 u20 20) u84 84),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z6782 u68 68),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3417,Z7269,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z88,Z3666,Z7503,Z88⟩,⟨(R u90 Z910 90),(R (R (R (R Z4765 u20 20) u76 76) u84 84) u120 120),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R Z1897 u53 53),(R Z5448 u100 100),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2657,Z6911,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z332 71),Z3863,Z7724,(R u71 Z332 71)⟩,⟨(R u7 Z1149 7),(R Z4953 u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2036,(R Z5670 u100 100),Z2036,Z2036⟩,⟨(R u117 Z2863 117),Z7004,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z4124 u20 20) u84 84),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1381,(R (R Z5071 u20 20) u84 84),Z1381,Z1381⟩,⟨(R Z2319 u61 61),Z6357,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R u62 Z3192 62),Z7150,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4427 u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1675 1),(R (R (R Z5180 u20 20) u84 84) u120 120),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2488,(R Z6813 u68 68),Z2488,Z2488⟩,⟨Z3454,Z7301,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3716,(R Z7578 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z969,(R (R (R Z4840 u76 76) u100 100) u107 107),Z969,Z969⟩,⟨Z1945,(R Z5513 u96 96),Z1945,Z1945⟩,⟨Z2677,Z6934,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z368 71),Z3885,(R Z7752 u28 28),(R u71 Z368 71)⟩,⟨(R Z1205 u20 20),(R Z4976 u120 120),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z2081 u100 100) u120 120),Z5712,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u57 Z2933 57),Z7035,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z628,(R (R (R Z4156 u20 20) u84 84) u107 107),Z628,Z628⟩,⟨(R Z1470 u61 61),(R (R Z5107 u20 20) u84 84),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u62 Z2358 62),(R Z6723 u68 68),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3319,(R Z7192 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z764,Z4527,Z764,Z764⟩,⟨Z1732,(R (R Z5235 u96 96) u100 100),Z1732,Z1732⟩,⟨(R u121 Z2542 121),(R (R Z6846 u28 28) u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3505,(R Z7357 u28 28),Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3524,Z7370,(R u1 Z5 1)⟩,⟨Z774,(R Z4554 u107 107),Z774,Z774⟩,⟨Z1746,(R (R Z5244 u96 96) u120 120),Z1746,Z1746⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6853 u68 68),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3737,(R Z7591 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u117 Z1053 117),(R (R (R Z4846 u76 76) u100 100) u120 120),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1953,(R Z5526 u100 100),Z1953,Z1953⟩,⟨(R Z2689 u20 20),Z6939,(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R u1 Z389 1),(R Z3974 u76 76),(R Z7768 u28 28),(R u1 Z389 1)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z4983 u96 96),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u57 Z2091 57),Z5726,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2945 57),Z7046,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z641,(R (R Z4167 u20 20) u84 84),Z641,Z641⟩,⟨Z1487,(R (R (R (R Z5115 u20 20) u84 84) u96 96) u100 100),Z1487,Z1487⟩,⟨(R u62 Z2367 62),(R Z6731 u68 68),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3328,Z7200,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3594,Z7442,(R u65 Z25 65)⟩,⟨Z811,Z4627,Z811,Z811⟩,⟨Z1788,Z5292,Z1788,Z1788⟩,⟨(R Z2608 u122 122),(R Z6877 u68 68),(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨Z297,Z3780,Z7630,Z297⟩,⟨Z1100,(R Z4896 u76 76),Z1100,Z1100⟩,⟨Z1973,(R (R Z5590 u96 96) u100 100),Z1973,Z1973⟩,⟨(R u117 Z2761 117),(R Z6972 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z436,(R Z4010 u76 76),Z7815,Z436⟩,⟨(R u90 Z1317 90),Z5006,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u108 Z2164 108),Z5777,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u57 Z3020 57),Z7074,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z666,Z4215,Z666,Z666⟩,⟨(R u63 Z1557 63),(R (R (R (R Z5135 u20 20) u84 84) u100 100) u120 120),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u63 Z2407 63),(R Z6756 u68 68),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3378,(R Z7250 u28 28),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3642,Z7466,(R u1 Z41 1)⟩,⟨Z859,(R (R (R Z4753 u20 20) u76 76) u84 84),Z859,Z859⟩,⟨Z1831,(R Z5433 u96 96),Z1831,Z1831⟩,⟨Z2642,Z6898,Z2642,Z2642⟩⟩,⟨⟨(R u71 Z320 71),Z3831,(R Z7692 u28 28),(R u71 Z320 71)⟩,⟨(R Z1128 u94 94),Z4923,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2010 71),(R Z5627 u96 96),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z6991,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨Z496,Z4068,Z496,Z496⟩,⟨Z1368,(R (R Z5058 u20 20) u84 84),Z1368,Z1368⟩,⟨(R u108 Z2280 108),Z6029,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7128 u28 28),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R Z702 u94 94),(R Z4371 u96 96),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1614,(R (R (R Z5157 u20 20) u84 84) u107 107),Z1614,Z1614⟩,⟨Z2458,(R Z6788 u68 68),Z2458,Z2458⟩,⟨Z3428,Z7276,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3677,Z7520,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z938 u20 20),(R (R Z4801 u76 76) u100 100),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u117 Z1905 117),Z5456,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2662,Z6920,Z2662,Z2662⟩⟩,⟨⟨(R u7 Z337 7),Z3874,(R Z7736 u28 28),(R u7 Z337 7)⟩,⟨(R u71 Z1167 71),Z4960,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2049,(R (R (R Z5677 u100 100) u107 107) u120 120),Z2049,Z2049⟩,⟨Z2884,Z7016,Z2884,Z2884⟩⟩,⟨⟨Z551,(R (R Z4136 u20 20) u84 84),Z551,Z551⟩,⟨Z1388,(R (R Z5092 u20 20) u84 84),Z1388,Z1388⟩,⟨Z2336,(R Z6549 u28 28),Z2336,Z2336⟩,⟨(R u126 Z3207 126),Z7158,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4443 u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1698 65),Z5208,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u108 Z2497 108),(R Z6824 u68 68),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3470,(R Z7333 u28 28),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3545,Z7389,(R u1 Z12 1)⟩,⟨Z780,Z4570,Z780,Z780⟩,⟨Z1758,(R Z5250 u100 100),Z1758,Z1758⟩,⟨Z2582,(R Z6858 u68 68),Z2582,Z2582⟩⟩,⟨⟨Z268,Z3753,(R Z7596 u28 28),Z268⟩,⟨(R u117 Z1062 117),(R Z4853 u76 76),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1957,Z5535,Z1957,Z1957⟩,⟨(R (R Z2713 u100 100) u120 120),Z6945,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z3979 u20 20) u76 76) u84 84),Z7773,(R u1 Z398 1)⟩,⟨Z1235,(R (R Z4988 u96 96) u120 120),Z1235,Z1235⟩,⟨(R u121 Z2115 121),Z5733,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2955 121),Z7055,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z649,(R (R (R Z4177 u20 20) u84 84) u120 120),Z649,Z649⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R (R Z5120 u20 20) u84 84) u96 96),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u126 Z2382 126),(R Z6735 u68 68),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3339,Z7210,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3611,(R Z7446 u28 28),(R u65 Z29 65)⟩,⟨(R u1 Z825 1),(R Z4663 u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5418 u96 96),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2613,Z6885,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z305 7),Z3795,Z7641,(R u7 Z305 7)⟩,⟨Z1105,(R (R Z4907 u20 20) u84 84),Z1105,Z1105⟩,⟨Z1977,(R (R (R Z5595 u96 96) u100 100) u120 120),Z1977,Z1977⟩,⟨(R (R u117 Z2769 117) u125 125),Z6977,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨Z462,(R Z4022 u76 76),Z7825,Z462⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5014,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u108 Z2175 108),(R (R Z5799 u107 107) u120 120),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7080,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z678,Z4226,Z678,Z678⟩,⟨Z1564,(R (R Z5140 u20 20) u84 84),Z1564,Z1564⟩,⟨(R u63 Z2413 63),(R Z6764 u68 68),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3385,Z7257,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3649,Z7480,(R u1 Z45 1)⟩,⟨(R (R Z888 u20 20) u26 26),(R (R (R Z4757 u20 20) u76 76) u84 84),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R Z1842 u44 44),(R Z5438 u96 96),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2646,Z6903,Z2646,Z2646⟩⟩,⟨⟨(R u71 Z325 71),Z3840,Z7703,(R u71 Z325 71)⟩,⟨(R u7 Z1137 7),Z4927,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2018 71),(R (R Z5640 u96 96) u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2825,(R Z6996 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z503,(R Z4087 u107 107),Z503,Z503⟩,⟨Z1373,(R (R Z5062 u20 20) u84 84),Z1373,Z1373⟩,⟨(R u108 (R (R (R Z2293 u76 76) u100 100) u107 107) 108),Z6145,(R u108 (R (R (R Z2293 u76 76) u100 100) u107 107) 108),(R u108 (R (R (R Z2293 u76 76) u100 100) u107 107) 108)⟩,⟨(R u108 Z3107 108),Z7139,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4387 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5165 u20 20) u84 84),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R (R Z2477 u44 44) u64 64),(R Z6795 u68 68),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3443,Z7290,Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z159,Z3696,Z7536,Z159⟩,⟨Z943,(R Z4815 u76 76),Z943,Z943⟩,⟨Z1924,(R Z5485 u120 120),Z1924,Z1924⟩,⟨Z2666,Z6924,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z341 7),Z3878,(R Z7741 u28 28),(R u7 Z341 7)⟩,⟨(R u71 Z1174 71),Z4968,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2055,(R Z5693 u100 100),Z2055,Z2055⟩,⟨Z2894,Z7021,Z2894,Z2894⟩⟩,⟨⟨Z609,(R (R (R Z4141 u20 20) u84 84) u100 100),Z609,Z609⟩,⟨Z1392,(R (R Z5097 u20 20) u84 84),Z1392,Z1392⟩,⟨(R Z2345 u125 125),(R Z6713 u68 68),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7170,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4478 u100 100) u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1704 65),Z5217,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2504,(R Z6834 u68 68),Z2504,Z2504⟩,⟨Z3489,Z7341,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3550,Z7408,(R u1 Z16 1)⟩,⟨Z788,(R Z4595 u107 107),Z788,Z788⟩,⟨(R Z1762 u100 100),Z5260,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2589,(R Z6864 u68 68),Z2589,Z2589⟩⟩,⟨⟨Z288,Z3759,Z7607,Z288⟩,⟨Z1077,(R (R Z4869 u76 76) u107 107),Z1077,Z1077⟩,⟨Z1962,(R Z5553 u107 107),Z1962,Z1962⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),Z6957,(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u65 Z418 65),(R Z3995 u76 76),Z7780,(R u65 Z418 65)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z4994 u100 100),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u121 Z2128 121),Z5741,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2962 121),Z7061,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z653,(R (R Z4183 u20 20) u84 84),Z653,Z653⟩,⟨(R u62 Z1509 62),(R (R (R Z5125 u20 20) u84 84) u96 96),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u126 Z2390 126),(R Z6741 u68 68),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3353,Z7222,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3616,(R Z7452 u28 28),(R u65 Z33 65)⟩,⟨(R u65 Z843 65),(R (R (R Z4733 u20 20) u76 76) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1817 u107 107),(R Z5422 u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2625,Z6889,Z2625,Z2625⟩⟩,⟨⟨(R u7 Z309 7),Z3821,Z7654,(R u7 Z309 7)⟩,⟨Z1114,(R (R Z4911 u20 20) u84 84),Z1114,Z1114⟩,⟨(R u7 Z1987 7),(R (R Z5605 u96 96) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 Z2783 62),(R Z6982 u28 28),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z473,(R Z4030 u76 76),Z7832,Z473⟩,⟨Z1341,Z5030,Z1341,Z1341⟩,⟨Z2200,(R Z5820 u120 120),Z2200,Z2200⟩,⟨(R u57 Z3034 57),Z7092,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z683,Z4315,Z683,Z683⟩,⟨Z1591,(R (R (R Z5145 u20 20) u84 84) u120 120),Z1591,Z1591⟩,⟨Z2431,(R Z6774 u68 68),Z2431,Z2431⟩,⟨Z3412,Z7265,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3661,Z7488,(R u65 Z69 65)⟩,⟨(R u90 Z907 90),(R (R (R Z4761 u20 20) u76 76) u84 84),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1893,(R Z5444 u100 100),Z1893,Z1893⟩,⟨Z2652,Z6908,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z329 71),Z3860,Z7710,(R u71 Z329 71)⟩,⟨(R u7 Z1145 7),Z4932,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2023 71),(R Z5664 u100 100),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u63 Z2834 63),Z7001,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨Z519,(R Z4111 u120 120),Z519,Z519⟩,⟨Z1377,(R (R Z5067 u20 20) u84 84),Z1377,Z1377⟩,⟨Z2310,Z6245,Z2310,Z2310⟩,⟨(R u108 Z3117 108),Z7146,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4422 u96 96) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1666 1),(R (R Z5170 u20 20) u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u108 Z2485 108),(R (R Z6808 u28 28) u68 68),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3449,Z7298,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3712,Z7549,(R Z166 u20 20)⟩,⟨(R Z966 u84 84),(R (R Z4832 u76 76) u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1937,(R Z5510 u96 96),Z1937,Z1937⟩,⟨Z2671,Z6929,Z2671,Z2671⟩⟩,⟨⟨(R u71 Z362 71),Z3882,(R Z7746 u28 28),(R u71 Z362 71)⟩,⟨Z1191,Z4972,Z1191,Z1191⟩,⟨(R Z2078 u100 100),(R (R Z5705 u100 100) u120 120),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z2901,Z7026,Z2901,Z2901⟩⟩,⟨⟨Z623,(R (R Z4147 u20 20) u84 84),Z623,Z623⟩,⟨Z1447,(R (R (R Z5103 u20 20) u84 84) u100 100),Z1447,Z1447⟩,⟨(R u62 Z2351 62),(R Z6719 u68 68),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R (R (R Z3315 u96 96) u120 120) u127 127),Z7179,(R (R (R Z3315 u96 96) u120 120) u127 127),(R (R (R Z3315 u96 96) u120 120) u127 127)⟩⟩,⟨⟨Z754,(R Z4519 u107 107),Z754,Z754⟩,⟨Z1724,Z5227,Z1724,Z1724⟩,⟨(R u121 Z2535 121),(R (R Z6841 u28 28) u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3500,Z7348,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3579,Z7431,(R u65 Z20 65)⟩,⟨(R (R Z807 u76 76) u96 96),(R (R Z4611 u107 107) u120 120),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨Z1770,Z5272,Z1770,Z1770⟩,⟨Z2599,(R Z6869 u68 68),Z2599,Z2599⟩⟩,⟨⟨Z293,Z3764,Z7613,Z293⟩,⟨Z1084,(R (R Z4886 u76 76) u120 120),Z1084,Z1084⟩,⟨Z1968,(R Z5574 u120 120),Z1968,Z1968⟩,⟨(R u117 Z2749 117),Z6965,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4002 u76 76) u100 100),Z7800,(R u65 Z427 65)⟩,⟨(R u121 Z1277 121),Z5002,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2159 u44 44),Z5762,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7070,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z657,Z4200,Z657,Z657⟩,⟨(R u62 Z1520 62),(R (R (R Z5130 u20 20) u84 84) u100 100),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2401,(R Z6746 u68 68),Z2401,Z2401⟩,⟨Z3372,Z7243,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3620,Z7459,(R u1 Z37 1)⟩,⟨(R u65 Z851 65),(R Z4740 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1824,(R Z5428 u120 120),Z1824,Z1824⟩,⟨Z2633,Z6893,Z2633,Z2633⟩⟩,⟨⟨(R u7 Z316 7),Z3826,Z7668,(R u7 Z316 7)⟩,⟨(R Z1123 u94 94),(R (R Z4916 u20 20) u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1995 7),(R (R Z5619 u96 96) u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 Z2790 62),Z6986,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u90 Z485 90),(R (R Z4052 u20 20) u84 84),Z7848,(R u90 Z485 90)⟩,⟨(R Z1362 u28 28),Z5036,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2209,(R Z5854 u120 120),Z2209,Z2209⟩,⟨(R (R Z3069 u107 107) u127 127),Z7121,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z693,(R Z4335 u107 107),Z693,Z693⟩,⟨(R (R Z1603 u96 96) u127 127),(R (R Z5151 u20 20) u84 84),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R Z2451 u127 127),(R (R Z6783 u28 28) u68 68),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3422,Z7270,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3670,Z7504,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z913 u84 84),(R (R (R Z4766 u20 20) u76 76) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1899,(R Z5449 u100 100),Z1899,Z1899⟩,⟨Z2658,Z6912,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z333 71),Z3864,Z7725,(R u71 Z333 71)⟩,⟨(R u71 Z1158 71),(R Z4954 u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2041,(R (R Z5672 u100 100) u107 107),Z2041,Z2041⟩,⟨(R u117 Z2864 117),Z7006,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z4130 u20 20) u84 84),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1384,(R (R Z5088 u20 20) u84 84),Z1384,Z1384⟩,⟨(R Z2320 u61 61),(R Z6409 u28 28),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R u62 Z3193 62),Z7152,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4431 u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1689 65),(R (R Z5181 u20 20) u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2489,(R Z6816 u68 68),Z2489,Z2489⟩,⟨Z3455,Z7320,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3719,Z7581,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1023,(R (R Z4841 u76 76) u100 100),Z1023,Z1023⟩,⟨Z1948,(R Z5515 u96 96),Z1948,Z1948⟩,⟨Z2678,Z6935,Z2678,Z2678⟩⟩,⟨⟨(R u71 Z369 71),Z3886,(R Z7753 u28 28),(R u71 Z369 71)⟩,⟨Z1206,(R (R Z4979 u96 96) u100 100),Z1206,Z1206⟩,⟨(R (R Z2082 u100 100) u120 120),(R Z5714 u120 120),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R u57 Z2936 57),Z7036,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z629,(R (R Z4159 u20 20) u84 84),Z629,Z629⟩,⟨(R Z1471 u61 61),(R (R Z5108 u20 20) u84 84),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u62 Z2360 62),(R Z6724 u68 68),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3321,Z7194,Z3321,Z3321⟩⟩,⟨⟨Z768,Z4528,Z768,Z768⟩,⟨Z1734,(R Z5236 u96 96),Z1734,Z1734⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6847 u28 28) u68 68),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3506,(R Z7360 u28 28),Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3528,Z7377,(R u1 Z6 1)⟩,⟨Z775,(R Z4555 u107 107),Z775,Z775⟩,⟨Z1755,(R Z5247 u100 100),Z1755,Z1755⟩,⟨Z2560,(R Z6854 u68 68),Z2560,Z2560⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3738,(R Z7592 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1054,(R Z4849 u76 76),Z1054,Z1054⟩,⟨Z1954,Z5532,Z1954,Z1954⟩,⟨(R Z2690 u20 20),Z6940,(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨(R u1 Z392 1),(R Z3975 u76 76),Z7769,(R u1 Z392 1)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z4984 u96 96),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R u57 Z2095 57),Z5727,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2946 57),Z7048,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z644,(R (R Z4168 u20 20) u84 84),Z644,Z644⟩,⟨Z1490,(R (R (R Z5116 u20 20) u84 84) u96 96),Z1490,Z1490⟩,⟨(R u62 Z2368 62),(R Z6732 u68 68),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3333,Z7203,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3595,Z7443,(R u65 Z26 65)⟩,⟨(R u1 Z814 1),(R Z4639 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1790,(R Z5295 u120 120),Z1790,Z1790⟩,⟨(R Z2610 u122 122),(R Z6881 u68 68),(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨Z298,Z3782,Z7631,Z298⟩,⟨Z1101,(R (R Z4901 u76 76) u120 120),Z1101,Z1101⟩,⟨Z1974,(R (R Z5591 u96 96) u100 100),Z1974,Z1974⟩,⟨(R u117 Z2764 117),Z6973,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z440,(R Z4011 u76 76),Z7817,Z440⟩,⟨(R u90 Z1322 90),Z5007,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u108 Z2166 108),(R Z5790 u107 107),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u57 Z3021 57),Z7075,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z667,(R Z4218 u107 107),Z667,Z667⟩,⟨(R u63 Z1560 63),(R (R (R Z5136 u20 20) u84 84) u100 100),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2408,(R Z6757 u68 68),Z2408,Z2408⟩,⟨Z3380,(R Z7252 u28 28),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3644,Z7469,(R u1 Z42 1)⟩,⟨Z864,(R (R (R Z4754 u20 20) u76 76) u84 84),Z864,Z864⟩,⟨Z1834,(R (R Z5434 u96 96) u107 107),Z1834,Z1834⟩,⟨Z2643,Z6899,Z2643,Z2643⟩⟩,⟨⟨(R u71 Z321 71),Z3833,(R Z7695 u28 28),(R u71 Z321 71)⟩,⟨Z1129,(R Z4924 u96 96),Z1129,Z1129⟩,⟨(R u71 Z2012 71),(R (R Z5629 u96 96) u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z2815 126),(R Z6993 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z497,(R Z4071 u96 96),Z497,Z497⟩,⟨Z1369,(R (R Z5059 u20 20) u84 84),Z1369,Z1369⟩,⟨(R u108 (R (R (R Z2290 u76 76) u100 100) u107 107) 108),Z6057,(R u108 (R (R (R Z2290 u76 76) u100 100) u107 107) 108),(R u108 (R (R (R Z2290 u76 76) u100 100) u107 107) 108)⟩,⟨(R u108 Z3103 108),(R Z7130 u28 28),(R u108 Z3103 108),(R u108 Z3103 108)⟩⟩,⟨⟨(R Z703 u94 94),Z4379,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R (R Z5160 u20 20) u84 84) u107 107),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2463,(R Z6790 u68 68),Z2463,Z2463⟩,⟨Z3430,Z7278,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3689,(R Z7524 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z940 u20 20),(R (R Z4810 u76 76) u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u117 Z1911 117),(R Z5461 u120 120),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2663,Z6921,Z2663,Z2663⟩⟩,⟨⟨(R u7 Z338 7),Z3875,(R Z7738 u28 28),(R u7 Z338 7)⟩,⟨(R u71 Z1169 71),(R Z4963 u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2052,(R Z5680 u100 100),Z2052,Z2052⟩,⟨Z2885,Z7017,Z2885,Z2885⟩⟩,⟨⟨Z557,(R (R (R Z4138 u20 20) u84 84) u96 96),Z557,Z557⟩,⟨Z1389,(R (R Z5094 u20 20) u84 84),Z1389,Z1389⟩,⟨Z2339,(R Z6557 u28 28),Z2339,Z2339⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),Z7160,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4447 u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1700 65),(R Z5209 u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u108 Z2498 108),(R Z6827 u68 68),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3471,Z7334,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3546,Z7390,(R u1 Z13 1)⟩,⟨Z782,(R Z4579 u120 120),Z782,Z782⟩,⟨(R Z1759 u100 100),(R Z5252 u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2584,(R Z6860 u68 68),Z2584,Z2584⟩⟩,⟨⟨Z269,Z3754,Z7597,Z269⟩,⟨(R u117 Z1067 117),(R (R Z4856 u76 76) u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1959,Z5537,Z1959,Z1959⟩,⟨(R (R Z2714 u84 84) u120 120),Z6950,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u1 Z401 1),(R (R (R Z3980 u20 20) u76 76) u84 84),Z7774,(R u1 Z401 1)⟩,⟨(R u57 Z1248 57),(R Z4991 u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2117 121),(R Z5735 u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2956 121),Z7056,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z650,(R (R (R Z4179 u20 20) u84 84) u120 120),Z650,Z650⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R (R Z5121 u20 20) u84 84) u96 96),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u126 Z2384 126),(R Z6737 u68 68),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3341,(R Z7217 u28 28),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3613,(R Z7448 u28 28),(R u65 Z30 65)⟩,⟨(R u1 Z827 1),(R Z4683 u120 120),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1814 u100 100),(R Z5419 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2619,Z6886,Z2619,Z2619⟩⟩,⟨⟨(R u7 Z306 7),Z3799,(R Z7647 u28 28),(R u7 Z306 7)⟩,⟨Z1108,(R (R (R Z4908 u20 20) u84 84) u96 96),Z1108,Z1108⟩,⟨(R u7 Z1981 7),(R (R Z5596 u96 96) u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u117 Z2770 117) u125 125),Z6979,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R Z464 u26 26),(R Z4023 u76 76),Z7826,(R Z464 u26 26)⟩,⟨(R (R u90 Z1338 90) u122 122),Z5015,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u108 Z2177 108),(R (R Z5804 u107 107) u120 120),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7084,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z679,Z4227,Z679,Z679⟩,⟨(R u63 Z1566 63),(R (R Z5141 u20 20) u84 84),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u63 Z2415 63),(R Z6768 u68 68),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3386,Z7258,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3651,Z7481,(R u65 Z66 65)⟩,⟨(R u90 Z895 90),(R (R (R Z4758 u20 20) u76 76) u84 84),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R Z1843 u44 44),(R (R Z5440 u96 96) u120 120),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2647,Z6905,Z2647,Z2647⟩⟩,⟨⟨(R u71 Z326 71),Z3854,Z7705,(R u71 Z326 71)⟩,⟨(R u7 Z1139 7),(R Z4928 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2019 71),(R Z5653 u100 100),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u63 Z2830 63),(R Z6998 u28 28),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z514,Z4091,Z514,Z514⟩,⟨Z1374,(R (R Z5063 u20 20) u84 84),Z1374,Z1374⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z6149,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨(R u108 Z3114 108),Z7142,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u7 Z710 7),Z4391,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R Z5166 u20 20) u84 84),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R (R Z2480 u44 44) u64 64),(R (R Z6796 u28 28) u68 68),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3445,Z7292,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3707,Z7539,(R Z162 u20 20)⟩,⟨Z958,(R (R Z4817 u76 76) u107 107),Z958,Z958⟩,⟨Z1925,(R Z5491 u120 120),Z1925,Z1925⟩,⟨Z2667,Z6925,Z2667,Z2667⟩⟩,⟨⟨(R u7 Z342 7),Z3879,(R Z7742 u28 28),(R u7 Z342 7)⟩,⟨(R u71 Z1175 71),Z4969,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2058,(R (R Z5695 u100 100) u120 120),Z2058,Z2058⟩,⟨Z2897,Z7022,Z2897,Z2897⟩⟩,⟨⟨Z615,(R (R (R Z4142 u20 20) u84 84) u100 100),Z615,Z615⟩,⟨Z1393,(R (R (R Z5099 u20 20) u84 84) u120 120),Z1393,Z1393⟩,⟨(R Z2346 u125 125),(R Z6715 u68 68),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7172,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4486 u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1712,(R Z5219 u120 120),Z1712,Z1712⟩,⟨Z2507,(R Z6837 u68 68),Z2507,Z2507⟩,⟨Z3491,Z7342,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3572,(R Z7413 u28 28),(R u1 Z17 1)⟩,⟨Z799,(R Z4598 u107 107),Z799,Z799⟩,⟨Z1763,Z5262,Z1763,Z1763⟩,⟨Z2590,(R Z6866 u68 68),Z2590,Z2590⟩⟩,⟨⟨Z289,Z3760,Z7609,Z289⟩,⟨Z1078,(R Z4876 u76 76),Z1078,Z1078⟩,⟨Z1963,(R (R Z5556 u107 107) u120 120),Z1963,Z1963⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),Z6959,(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u65 Z421 65),(R Z3996 u76 76),Z7789,(R u65 Z421 65)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z4996 u100 100),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R Z2131 u107 107),(R Z5744 u120 120),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u121 Z2963 121),Z7065,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z654,(R (R Z4184 u20 20) u84 84),Z654,Z654⟩,⟨(R u62 Z1510 62),(R (R (R Z5127 u20 20) u84 84) u100 100),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u126 Z2391 126),(R Z6742 u68 68),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3355,Z7227,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3617,Z7453,(R u65 Z34 65)⟩,⟨(R u65 Z845 65),(R Z4734 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1819,Z5423,Z1819,Z1819⟩,⟨Z2626,Z6890,Z2626,Z2626⟩⟩,⟨⟨(R u7 Z310 7),Z3823,Z7657,(R u7 Z310 7)⟩,⟨Z1115,(R (R Z4913 u20 20) u84 84),Z1115,Z1115⟩,⟨(R u7 Z1990 7),(R (R Z5608 u96 96) u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z2786 62),Z6983,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u90 Z476 90),(R (R Z4038 u76 76) u120 120),Z7834,(R u90 Z476 90)⟩,⟨Z1355,Z5031,Z1355,Z1355⟩,⟨Z2204,Z5823,Z2204,Z2204⟩,⟨(R u121 Z3046 121),(R Z7097 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z687,(R Z4319 u96 96),Z687,Z687⟩,⟨(R Z1600 u96 96),(R (R Z5146 u20 20) u84 84),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z6779 u68 68),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3413,Z7266,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3663,(R Z7491 u28 28),(R u65 Z70 65)⟩,⟨(R u90 Z908 90),(R (R (R Z4762 u20 20) u76 76) u84 84),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R Z1894 u53 53),(R Z5446 u100 100),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2655,Z6909,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z330 71),Z3861,Z7713,(R u71 Z330 71)⟩,⟨(R u7 Z1146 7),(R Z4934 u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2030,(R Z5666 u100 100),Z2030,Z2030⟩,⟨(R u63 Z2843 63),Z7002,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R Z540 u76 76),Z4114,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1378,(R (R Z5068 u20 20) u84 84),Z1378,Z1378⟩,⟨(R Z2316 u61 61),Z6269,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R Z3119 u122 122),Z7147,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4423 u96 96) u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1672 1),(R (R (R Z5175 u20 20) u84 84) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u108 Z2486 108),(R Z6810 u68 68),(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3451,Z7299,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z194,Z3713,Z7558,Z194⟩,⟨(R Z967 u84 84),(R (R Z4838 u76 76) u100 100),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1939,(R Z5511 u96 96),Z1939,Z1939⟩,⟨Z2672,Z6930,Z2672,Z2672⟩⟩,⟨⟨(R u71 Z363 71),Z3883,(R Z7749 u28 28),(R u71 Z363 71)⟩,⟨Z1197,Z4973,Z1197,Z1197⟩,⟨(R (R Z2079 u100 100) u120 120),Z5709,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R Z2902 u64 64),Z7028,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨Z625,(R (R Z4151 u20 20) u84 84),Z625,Z625⟩,⟨Z1461,(R (R Z5104 u20 20) u84 84),Z1461,Z1461⟩,⟨(R u62 Z2354 62),(R Z6720 u68 68),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3317,Z7181,Z3317,Z3317⟩⟩,⟨⟨Z758,Z4523,Z758,Z758⟩,⟨Z1726,Z5229,Z1726,Z1726⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6843 u28 28) u68 68),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3501,Z7350,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3589,(R Z7434 u28 28),(R u65 Z21 65)⟩,⟨(R Z808 u96 96),(R Z4614 u107 107),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1771,(R Z5279 u107 107),Z1771,Z1771⟩,⟨Z2602,(R Z6872 u68 68),Z2602,Z2602⟩⟩,⟨⟨Z294,Z3775,Z7615,Z294⟩,⟨Z1088,(R Z4889 u76 76),Z1088,Z1088⟩,⟨Z1969,(R (R Z5587 u96 96) u100 100),Z1969,Z1969⟩,⟨(R u117 Z2755 117),Z6968,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4003 u76 76) u100 100),Z7801,(R u65 Z428 65)⟩,⟨(R u121 Z1279 121),(R Z5003 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2160 u44 44),Z5763,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7071,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z663,(R Z4203 u96 96),Z663,Z663⟩,⟨Z1553,(R (R (R Z5131 u20 20) u84 84) u100 100),Z1553,Z1553⟩,⟨Z2402,(R Z6747 u68 68),Z2402,Z2402⟩,⟨Z3373,Z7246,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3633,Z7461,(R u1 Z38 1)⟩,⟨(R u65 Z853 65),(R Z4741 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1825,Z5429,Z1825,Z1825⟩,⟨Z2634,Z6894,Z2634,Z2634⟩⟩,⟨⟨(R u7 Z317 7),Z3827,Z7671,(R u7 Z317 7)⟩,⟨(R Z1124 u94 94),(R (R (R Z4918 u20 20) u84 84) u120 120),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1996 7),(R (R Z5623 u96 96) u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z2792 62),Z6987,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u90 Z486 90),Z4055,Z7852,(R u90 Z486 90)⟩,⟨(R Z1363 u28 28),(R Z5039 u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2210 u44 44),(R Z5957 u68 68),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3071,Z7122,Z3071,Z3071⟩⟩,⟨⟨Z696,Z4339,Z696,Z696⟩,⟨(R (R Z1604 u96 96) u127 127),(R (R Z5152 u20 20) u84 84),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6785 u68 68),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3424,Z7272,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3671,Z7510,(R u7 (R u1 Z99 1) 7)⟩,⟨Z917,(R (R Z4771 u76 76) u96 96),Z917,Z917⟩,⟨(R u117 Z1900 117),(R (R Z5451 u100 100) u120 120),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2659,Z6916,Z2659,Z2659⟩⟩,⟨⟨Z334,Z3866,Z7730,Z334⟩,⟨(R u71 Z1161 71),Z4955,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2042,(R (R Z5673 u100 100) u107 107),Z2042,Z2042⟩,⟨(R (R Z2876 u120 120) u127 127),Z7008,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4131 u20 20) u84 84),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1385,(R (R (R Z5089 u20 20) u84 84) u96 96),Z1385,Z1385⟩,⟨(R Z2321 u61 61),(R Z6493 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7153,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4434 u96 96) u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1692 65),(R (R (R Z5184 u20 20) u84 84) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u108 Z2491 108),(R Z6818 u68 68),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3456,(R Z7322 u28 28),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3722,(R Z7588 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1044,(R (R Z4842 u76 76) u100 100),Z1044,Z1044⟩,⟨Z1949,(R Z5516 u96 96),Z1949,Z1949⟩,⟨Z2680,(R Z6936 u28 28),Z2680,Z2680⟩⟩,⟨⟨(R u71 Z370 71),(R Z3895 u76 76),(R Z7754 u28 28),(R u71 Z370 71)⟩,⟨(R Z1207 u20 20),(R Z4980 u96 96),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2083,Z5715,Z2083,Z2083⟩,⟨(R u57 Z2939 57),Z7037,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z631,(R (R Z4160 u20 20) u84 84),Z631,Z631⟩,⟨(R Z1473 u61 61),(R (R Z5109 u20 20) u84 84),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u62 Z2362 62),(R Z6725 u68 68),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3322,Z7195,Z3322,Z3322⟩⟩,⟨⟨Z770,Z4531,Z770,Z770⟩,⟨Z1735,(R Z5237 u96 96),Z1735,Z1735⟩,⟨(R u121 Z2547 121),(R Z6848 u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3517,Z7364,Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3531,Z7378,(R u1 Z7 1)⟩,⟨Z777,Z4559,Z777,Z777⟩,⟨Z1756,(R Z5248 u100 100),Z1756,Z1756⟩,⟨Z2576,(R Z6856 u68 68),Z2576,Z2576⟩⟩,⟨⟨Z247,Z3739,(R Z7594 u28 28),Z247⟩,⟨(R u117 Z1056 117),(R Z4851 u76 76),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1955,(R Z5533 u107 107),Z1955,Z1955⟩,⟨(R Z2691 u20 20),Z6943,(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R u1 Z395 1),(R Z3976 u76 76),Z7770,(R u1 Z395 1)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),(R Z4985 u96 96),(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨(R u57 Z2097 57),(R Z5729 u120 120),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2947 57),Z7050,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z646,(R (R Z4171 u20 20) u84 84),Z646,Z646⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R (R Z5117 u20 20) u84 84) u96 96),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u126 Z2377 126),(R Z6733 u68 68),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3335,Z7204,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3596,(R Z7444 u28 28),(R u65 Z27 65)⟩,⟨(R u1 Z817 1),Z4651,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1791,Z5298,Z1791,Z1791⟩,⟨(R Z2611 u122 122),(R Z6883 u68 68),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u7 Z302 7),Z3789,Z7634,(R u7 Z302 7)⟩,⟨Z1102,(R (R Z4904 u20 20) u84 84),Z1102,Z1102⟩,⟨Z1975,(R (R Z5592 u96 96) u100 100),Z1975,Z1975⟩,⟨(R (R u117 Z2766 117) u125 125),Z6975,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨Z453,(R (R Z4014 u76 76) u107 107),Z7820,Z453⟩,⟨(R u90 Z1328 90),(R Z5009 u120 120),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2171,(R (R Z5793 u107 107) u120 120),Z2171,Z2171⟩,⟨(R u57 Z3022 57),Z7077,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z675,(R Z4219 u107 107),Z675,Z675⟩,⟨(R u63 Z1562 63),(R (R Z5138 u20 20) u84 84),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u63 Z2411 63),(R Z6759 u68 68),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3382,(R Z7254 u28 28),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3645,Z7471,(R u1 Z43 1)⟩,⟨(R (R Z885 u20 20) u26 26),(R (R (R (R Z4755 u20 20) u76 76) u84 84) u96 96),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1837,(R Z5435 u96 96),Z1837,Z1837⟩,⟨Z2644,Z6900,Z2644,Z2644⟩⟩,⟨⟨(R u71 Z322 71),Z3835,Z7698,(R u71 Z322 71)⟩,⟨(R u7 Z1132 7),(R Z4925 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2013 71),(R Z5630 u96 96),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z2816 126),(R Z6994 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z499,Z4079,Z499,Z499⟩,⟨Z1370,(R (R (R Z5060 u20 20) u84 84) u96 96),Z1370,Z1370⟩,⟨(R u108 (R (R Z2291 u76 76) u107 107) 108),Z6073,(R u108 (R (R Z2291 u76 76) u107 107) 108),(R u108 (R (R Z2291 u76 76) u107 107) 108)⟩,⟨Z3104,(R Z7132 u28 28),Z3104,Z3104⟩⟩,⟨⟨(R Z704 u94 94),Z4380,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R Z1629 u28 28) u64 64),(R (R (R (R Z5162 u20 20) u84 84) u107 107) u120 120),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2469,(R Z6791 u68 68),Z2469,Z2469⟩,⟨Z3437,Z7284,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3690,(R Z7526 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z941 u20 20),(R (R Z4813 u76 76) u96 96),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u117 Z1914 117),(R Z5475 u107 107),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2664,(R Z6922 u28 28),Z2664,Z2664⟩⟩,⟨⟨(R u7 Z339 7),Z3876,(R Z7739 u28 28),(R u7 Z339 7)⟩,⟨(R u71 Z1171 71),(R Z4966 u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2053,(R Z5682 u100 100),Z2053,Z2053⟩,⟨Z2888,Z7019,Z2888,Z2888⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R (R Z4139 u20 20) u84 84) u96 96),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1390,(R (R Z5095 u20 20) u84 84),Z1390,Z1390⟩,⟨(R Z2342 u125 125),Z6577,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R u63 Z3230 63),Z7164,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4459 u96 96) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1701 65),(R Z5210 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u108 Z2499 108),(R Z6831 u68 68),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3472,Z7338,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3547,Z7391,(R u1 Z14 1)⟩,⟨Z783,(R Z4590 u107 107),Z783,Z783⟩,⟨(R Z1760 u100 100),(R (R Z5255 u100 100) u120 120),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2585,(R Z6861 u68 68),Z2585,Z2585⟩⟩,⟨⟨Z270,Z3756,Z7598,Z270⟩,⟨Z1070,(R (R Z4865 u76 76) u120 120),Z1070,Z1070⟩,⟨Z1960,(R Z5539 u120 120),Z1960,Z1960⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),Z6951,(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u1 Z402 1),(R Z3983 u76 76),Z7776,(R u1 Z402 1)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z4992 u100 100),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u121 Z2119 121),Z5738,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2957 121),Z7059,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z651,(R (R (R Z4180 u20 20) u84 84) u120 120),Z651,Z651⟩,⟨(R Z1499 u125 125),(R (R (R Z5122 u20 20) u84 84) u96 96),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u126 Z2386 126),(R (R Z6738 u28 28) u68 68),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3351,Z7219,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3614,(R Z7450 u28 28),(R u65 Z31 65)⟩,⟨(R u1 Z828 1),Z4686,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R Z1815 u100 100) u107 107),Z5420,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2620,Z6887,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z307 7),Z3800,(R Z7650 u28 28),(R u7 Z307 7)⟩,⟨Z1109,(R (R (R Z4909 u20 20) u84 84) u100 100),Z1109,Z1109⟩,⟨(R u7 Z1984 7),(R Z5598 u96 96),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R u117 Z2771 117) u125 125),Z6980,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R Z466 u26 26),(R Z4026 u76 76),Z7830,(R Z466 u26 26)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5018 u120 120),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2180,(R Z5809 u107 107),Z2180,Z2180⟩,⟨(R u57 Z3032 57),Z7088,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z680,Z4231,Z680,Z680⟩,⟨Z1574,(R (R Z5142 u20 20) u84 84),Z1574,Z1574⟩,⟨Z2423,(R (R Z6769 u28 28) u68 68),Z2423,Z2423⟩,⟨Z3388,Z7262,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3656,Z7482,(R u65 Z67 65)⟩,⟨Z897,(R (R (R (R Z4759 u20 20) u76 76) u84 84) u107 107),Z897,Z897⟩,⟨(R Z1844 u44 44),(R Z5441 u96 96),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2649,Z6906,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z327 71),Z3858,Z7707,(R u71 Z327 71)⟩,⟨(R u7 Z1141 7),Z4929,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2021 71),(R Z5655 u100 100),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2832,(R Z6999 u28 28),Z2832,Z2832⟩⟩,⟨⟨Z515,Z4095,Z515,Z515⟩,⟨Z1375,(R (R (R Z5064 u20 20) u84 84) u107 107),Z1375,Z1375⟩,⟨Z2295,Z6201,Z2295,Z2295⟩,⟨Z3115,Z7143,Z3115,Z3115⟩⟩,⟨⟨(R u7 Z713 7),Z4399,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1659,(R (R Z5167 u20 20) u84 84),Z1659,Z1659⟩,⟨(R u108 Z2481 108),(R Z6799 u68 68),(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3446,Z7294,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z163,Z3708,Z7541,Z163⟩,⟨Z961,(R Z4818 u76 76),Z961,Z961⟩,⟨Z1928,(R Z5496 u120 120),Z1928,Z1928⟩,⟨Z2668,Z6926,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z343 7),Z3880,(R Z7743 u28 28),(R u7 Z343 7)⟩,⟨Z1182,(R Z4970 u107 107),Z1182,Z1182⟩,⟨Z2071,(R Z5696 u100 100),Z2071,Z2071⟩,⟨(R Z2899 u64 64),Z7024,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨Z620,(R (R (R Z4143 u20 20) u84 84) u100 100),Z620,Z620⟩,⟨(R u90 Z1424 90),(R (R Z5100 u20 20) u84 84),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2347 u125 125),(R Z6716 u68 68),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7173,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z749 71),Z4515,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1713,(R Z5222 u96 96),Z1713,Z1713⟩,⟨(R u57 Z2509 57),(R (R Z6839 u28 28) u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3495,(R Z7343 u28 28),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3574,Z7415,(R u1 Z18 1)⟩,⟨(R (R Z805 u76 76) u96 96),(R Z4599 u107 107),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R Z1764 u100 100),Z5263,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2596,(R Z6867 u68 68),Z2596,Z2596⟩⟩,⟨⟨Z290,Z3762,Z7610,Z290⟩,⟨Z1079,(R Z4877 u76 76),Z1079,Z1079⟩,⟨Z1965,(R Z5563 u120 120),Z1965,Z1965⟩,⟨(R u117 Z2746 117),(R Z6961 u28 28),(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z3998 u76 76) u96 96),Z7794,(R u65 Z422 65)⟩,⟨(R u121 Z1274 121),(R Z4997 u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2136,(R Z5755 u107 107),Z2136,Z2136⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7068,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z655,Z4195,Z655,Z655⟩,⟨(R u62 Z1515 62),(R (R (R Z5128 u20 20) u84 84) u100 100),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u126 Z2393 126),(R Z6743 u68 68),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3357,Z7231,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z35,Z3618,Z7455,Z35⟩,⟨(R u65 Z847 65),(R (R Z4738 u76 76) u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1821,Z5425,Z1821,Z1821⟩,⟨Z2629,(R Z6891 u28 28),Z2629,Z2629⟩⟩,⟨⟨(R u7 Z314 7),Z3824,Z7660,(R u7 Z314 7)⟩,⟨Z1118,(R (R Z4914 u20 20) u84 84),Z1118,Z1118⟩,⟨(R u7 Z1992 7),(R Z5609 u96 96),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 Z2787 62),Z6984,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u90 Z483 90),(R Z4042 u76 76),Z7842,(R u90 Z483 90)⟩,⟨Z1358,(R Z5033 u120 120),Z1358,Z1358⟩,⟨Z2206,(R Z5829 u120 120),Z2206,Z2206⟩,⟨(R u121 Z3048 121),Z7100,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z689,(R Z4322 u100 100),Z689,Z689⟩,⟨(R (R Z1601 u96 96) u127 127),(R (R Z5149 u20 20) u84 84),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R Z2449 u107 107),(R Z6780 u68 68),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3415,Z7267,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3665,Z7494,(R u65 Z71 65)⟩,⟨Z909,(R (R (R Z4763 u20 20) u76 76) u84 84),Z909,Z909⟩,⟨(R Z1895 u53 53),(R Z5447 u100 100),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨Z2656,Z6910,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z331 71),Z3862,Z7716,(R u71 Z331 71)⟩,⟨(R u7 Z1148 7),Z4952,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2035,(R (R Z5669 u100 100) u120 120),Z2035,Z2035⟩,⟨(R Z2848 u53 53),Z7003,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4123 u20 20) u84 84),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1379,(R (R (R Z5070 u20 20) u84 84) u120 120),Z1379,Z1379⟩,⟨(R Z2318 u61 61),Z6325,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R u62 Z3191 62),Z7149,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4426 u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1674 1),(R (R Z5178 u20 20) u84 84),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u108 Z2487 108),(R Z6811 u68 68),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3452,Z7300,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3715,(R Z7568 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z968 u84 84),(R (R Z4839 u76 76) u100 100),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1940,(R (R Z5512 u96 96) u107 107),Z1940,Z1940⟩,⟨Z2674,Z6931,Z2674,Z2674⟩⟩,⟨⟨(R u71 Z364 71),Z3884,(R Z7751 u28 28),(R u71 Z364 71)⟩,⟨(R Z1203 u20 20),Z4974,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2080 u120 120),Z5710,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R Z2904 u64 64),Z7030,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨Z626,(R (R (R Z4154 u20 20) u84 84) u107 107),Z626,Z626⟩,⟨(R Z1469 u61 61),(R (R Z5105 u20 20) u84 84),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u62 Z2356 62),(R (R Z6721 u28 28) u68 68),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3318,Z7185,Z3318,Z3318⟩⟩,⟨⟨Z761,Z4524,Z761,Z761⟩,⟨Z1729,(R Z5232 u120 120),Z1729,Z1729⟩,⟨(R u121 Z2541 121),(R (R Z6845 u28 28) u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3503,(R Z7356 u28 28),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3591,Z7436,(R u65 Z22 65)⟩,⟨(R (R Z809 u76 76) u96 96),Z4623,(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨Z1773,Z5287,Z1773,Z1773⟩,⟨Z2605,(R Z6875 u68 68),Z2605,Z2605⟩⟩,⟨⟨Z295,Z3776,Z7616,Z295⟩,⟨Z1090,(R (R Z4891 u76 76) u120 120),Z1090,Z1090⟩,⟨Z1971,(R (R Z5588 u96 96) u100 100),Z1971,Z1971⟩,⟨(R u117 Z2757 117),Z6969,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4006 u76 76),Z7809,(R u65 Z430 65)⟩,⟨(R u121 Z1280 121),Z5004,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2162 u44 44),(R Z5765 u120 120),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3018,(R Z7072 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z664,Z4210,Z664,Z664⟩,⟨Z1554,(R (R (R Z5132 u20 20) u84 84) u100 100),Z1554,Z1554⟩,⟨(R u63 Z2404 63),(R Z6749 u68 68),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3375,(R Z7248 u28 28),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3635,Z7463,(R u1 Z39 1)⟩,⟨(R u65 Z854 65),(R Z4745 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1828,(R (R Z5431 u96 96) u100 100),Z1828,Z1828⟩,⟨Z2635,Z6895,Z2635,Z2635⟩⟩,⟨⟨(R u71 Z318 71),Z3829,(R Z7688 u28 28),(R u71 Z318 71)⟩,⟨(R Z1126 u94 94),(R (R Z4919 u20 20) u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1997 7),(R Z5625 u96 96),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u117 Z2803 117) 126),Z6989,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R Z488 u76 76),Z4063,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1364 u28 28),Z5042,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2212 u44 44),(R Z6001 u68 68),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R Z3092 u44 44) u64 64),Z7123,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R Z699 u94 94),Z4343,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1605 u127 127),(R (R (R Z5154 u20 20) u84 84) u120 120),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6786 u68 68),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3425,Z7273,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3672,Z7513,(R u7 (R u1 Z100 1) 7)⟩,⟨Z932,(R Z4799 u76 76),Z932,Z932⟩,⟨Z1902,(R Z5452 u100 100),Z1902,Z1902⟩,⟨Z2660,Z6917,Z2660,Z2660⟩⟩,⟨⟨(R u7 Z335 7),Z3868,(R Z7733 u28 28),(R u7 Z335 7)⟩,⟨(R u71 Z1163 71),Z4956,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2044,(R (R Z5674 u100 100) u107 107),Z2044,Z2044⟩,⟨Z2881,Z7009,Z2881,Z2881⟩⟩,⟨⟨Z547,(R (R Z4132 u20 20) u84 84),Z547,Z547⟩,⟨Z1386,(R (R (R Z5090 u20 20) u84 84) u100 100),Z1386,Z1386⟩,⟨Z2332,Z6525,Z2332,Z2332⟩,⟨(R u126 Z3201 126),Z7155,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4435 u96 96) u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1694 65),(R (R Z5185 u20 20) u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u108 Z2493 108),(R (R Z6819 u28 28) u68 68),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3458,Z7325,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3733,(R Z7589 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1046 u53 53),(R (R Z4843 u76 76) u100 100),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1950,(R (R Z5518 u96 96) u120 120),Z1950,Z1950⟩,⟨Z2683,Z6937,Z2683,Z2683⟩⟩,⟨⟨(R Z386 u68 68),(R (R Z3903 u20 20) u84 84),(R Z7760 u28 28),(R Z386 u68 68)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z4981 u96 96),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u57 Z2086 57),(R Z5720 u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2940 57),(R Z7043 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z632,(R (R Z4162 u20 20) u84 84),Z632,Z632⟩,⟨Z1484,(R (R (R Z5112 u20 20) u84 84) u120 120),Z1484,Z1484⟩,⟨(R u62 Z2364 62),(R Z6726 u68 68),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3326,Z7197,Z3326,Z3326⟩⟩,⟨⟨Z771,(R Z4542 u120 120),Z771,Z771⟩,⟨Z1743,(R Z5241 u96 96),Z1743,Z1743⟩,⟨(R u121 Z2548 121),(R Z6849 u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3519,Z7365,Z3519,Z3519⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40512 ok40512)
