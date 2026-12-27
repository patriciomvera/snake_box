import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s39076 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506533) (lf 7674737338654227218470) (lf 90117)) (node (lf 2617548835) (lf 136347495612440) (lf 2617548835) (lf 2617548835)) (node (lf 1663051) (lf 1026920777310109750) (lf 1663051) (lf 1663051)) (node (lf 1630363545429098570) (lf 104462731952136) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1269899) (lf 85771235524636) (lf 7969930293024530235454) (lf 1269899)) (node (lf 101166882259080) (lf 8855392004271011168284) (lf 101166882259080) (lf 101166882259080)) (node (lf 5839151123) (lf 1144037459110920256) (lf 5839151123) (lf 5839151123)) (node (lf 132507191877809) (lf 104463000387596) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10134659219) (lf 9328836672) (lf 10134659219) (lf 10134659219)) (node (lf 16174686381) (lf 8265096202707324796972) (lf 16174686381) (lf 16174686381)) (node (lf 16644776148) (lf 9150639019429028773972) (lf 16644776148) (lf 16644776148)) (node (lf 1720444884026638398) (lf 8191291198819703324692) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 120407060603027) (lf 1116978477548142616) (lf 120407060603027) (lf 120407060603027)) (node (lf 17114325151) (lf 125351037075508) (lf 17114325151) (lf 17114325151)) (node (lf 123710025179297) (lf 1103490770423824406) (lf 123710025179297) (lf 123710025179297)) (node (lf 3260711) (lf 882806692369694746) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1204363) (lf 3457393) (lf 114360618450986) (lf 1204363)) (node (lf 1351717) (lf 774704901304713244) (lf 1351717) (lf 1351717)) (node (lf 42336231399437) (lf 8486529194683838267446) (lf 42336231399437) (lf 42336231399437)) (node (lf 1062978719843958954) (lf 122054918258696) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 774704907278172292) (lf 1116987274916986924) (lf 114362363281476) (lf 774704907278172292)) (node (lf 3020251149) (lf 8855464061865049227292) (lf 3020251149) (lf 3020251149)) (node (lf 119311307530437) (lf 1053958868151468108) (lf 119311307530437) (lf 119311307530437)) (node (lf 2007251) (lf 7674521155976508391444) (lf 2007251) (lf 2007251))) (node (node (lf 29138736029701) (lf 119852807847947) (lf 29138736029701) (lf 29138736029701)) (node (lf 3557072917) (lf 8855419034664868462636) (lf 3557072917) (lf 3557072917)) (node (lf 122610245001371) (lf 1144039658134208598) (lf 122610245001371) (lf 122610245001371)) (node (lf 3449251) (lf 828753600967917590) (lf 3449251) (lf 3449251))) (node (node (lf 121506572230797) (lf 5100699672) (lf 121506572230797) (lf 121506572230797)) (node (lf 13624729795) (lf 123151745466420) (lf 13624729795) (lf 13624729795)) (node (lf 7181492323) (lf 7674476113383164837896) (lf 7181492323) (lf 7181492323)) (node (lf 3522871) (lf 909828290536620064) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630814725) (lf 3187075) (lf 972881985465417790) (lf 4630814725)) (node (lf 15369347237) (lf 1026906483658752028) (lf 15369347237) (lf 15369347237)) (node (lf 7449731143) (lf 131948912148544) (lf 7449731143) (lf 7449731143)) (node (lf 110621361578709332299202606) (lf 82472767504396) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1695903) (lf 123154631229492) (lf 118760544075846) (lf 1695903)) (node (lf 1062944631225090188) (lf 1116987273641361452) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 47834326425623) (lf 1053965465221333068) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121147447) (lf 6272631656766815633428) (lf 8121147447) (lf 8121147447))) (node (node (lf 30238650343447) (lf 139646433148939) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015642841255) (lf 9371981911925203976236) (lf 105015642841255) (lf 105015642841255)) (node (lf 69825498701911) (lf 9371981937213971415130) (lf 69825498701911) (lf 69825498701911)) (node (lf 3211535) (lf 7674701301061115166742) (lf 3211535) (lf 3211535))) (node (node (lf 4228112407) (lf 5771886616) (lf 4228112407) (lf 4228112407)) (node (lf 125908377182341) (lf 1053965465221333044) (lf 125908377182341) (lf 125908377182341)) (node (lf 1603336999258325028) (lf 7305586267904576503816) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3440973) (lf 111061412429856) (lf 3440973) (lf 3440973)))) (node (node (node (lf 581639) (lf 100064618266648) (lf 13557497930) (lf 581639)) (node (lf 15503646887) (lf 1053928081825726492) (lf 15503646887) (lf 15503646887)) (node (lf 62128917192781) (lf 128649974693952) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203773452495) (lf 8191102043237306908684) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 11879456909) (lf 100059853537291) (lf 11879456909) (lf 11879456909)) (node (lf 11745452199) (lf 1035922479140831276) (lf 11745452199) (lf 11745452199)) (node (lf 8120901719) (lf 1026937269984608340) (lf 8120901719) (lf 8120901719)) (node (lf 206716307161176) (lf 7674701299961603538964) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 48929945346057) (lf 1080992560946429963) (lf 48929945346057) (lf 48929945346057)) (node (lf 532525) (lf 1144014369366392884) (lf 532525) (lf 532525)) (node (lf 1144037465621381278) (lf 9371981942711529554020) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3522841) (lf 8191291199919214952470) (lf 3522841) (lf 3522841))) (node (node (lf 53328528777241) (lf 139646433067032) (lf 53328528777241) (lf 53328528777241)) (node (lf 126457193447558) (lf 1117024657037197364) (lf 126457193447558) (lf 126457193447558)) (node (lf 13208400242012121219142) (lf 828753600028393480) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3473755) (lf 107763145932836) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 286731) (lf 3457383) (lf 8191291208715307974694) (lf 286731)) (node (lf 3422871587) (lf 1144034160575987736) (lf 3422871587) (lf 3422871587)) (node (lf 99739700883462732043010058) (lf 981884780365398070) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13355938164155175485482) (lf 7969876220142187741192) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 42334217707533) (lf 981870490002604060) (lf 118760007204926) (lf 42334217707533)) (node (lf 11745468587) (lf 1026906483659030556) (lf 11745468587) (lf 11745468587)) (node (lf 14295916691) (lf 1117018059967332416) (lf 14295916691) (lf 14295916691)) (node (lf 1085498367919390896) (lf 108861046964236) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10403111059) (lf 125351036977159) (lf 10403111059) (lf 10403111059)) (node (lf 1466419) (lf 9371900847131911159852) (lf 1466419) (lf 1466419)) (node (lf 52232909840411) (lf 9372062998708729348180) (lf 52232909840411) (lf 52232909840411)) (node (lf 140203773386943) (lf 130851816718356) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 8043492070650799079562) (lf 94562295316504) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4362592305) (lf 136347495530548) (lf 4362592305) (lf 4362592305)) (node (lf 123709890896033) (lf 1103500669249847366) (lf 123709890896033) (lf 123709890896033)) (node (lf 3309867) (lf 107762474844186) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597587) (lf 3391859) (lf 104465416306736) (lf 1597587)) (node (lf 55528357404677) (lf 8264916049926136627228) (lf 55528357404677) (lf 55528357404677)) (node (lf 1495239061920104460) (lf 8855473083357955145782) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 15906726061) (lf 7453151215494289850380) (lf 15906726061) (lf 15906726061))) (node (node (lf 1187979) (lf 9060220980) (lf 8781623064364780814404) (lf 1187979)) (node (lf 97318390292645) (lf 9150666010240467468316) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510599237781) (lf 119852807929932) (lf 121510599237781) (lf 121510599237781)) (node (lf 2023603) (lf 7305604288900155785236) (lf 2023603) (lf 2023603))) (node (node (lf 83417800140907063963435012) (lf 131948912148491) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 34638307581975) (lf 8486511174787770613804) (lf 34638307581975) (lf 34638307581975)) (node (lf 999920078253801626) (lf 1117021358502264918) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3383707) (lf 7674638250666331865110) (lf 3383707) (lf 3383707))) (node (node (lf 990879889489084564) (lf 123151745187864) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 15235375299) (lf 131948912230452) (lf 15235375299) (lf 15235375299)) (node (lf 15369789635) (lf 5903624711100845686792) (lf 15369789635) (lf 15369789635)) (node (lf 3162439) (lf 1071957877122252832) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221568645) (lf 3383707) (lf 936856486981271620) (lf 13221568645)) (node (lf 1368103) (lf 1116978477548339228) (lf 1368103) (lf 1368103)) (node (lf 14966989007) (lf 981901273039798336) (lf 14966989007) (lf 14966989007)) (node (lf 132507192090831) (lf 7453178237092054122508) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1140957193) (lf 128649974415367) (lf 8191291228506517274698) (lf 1140957193)) (node (lf 3288719399) (lf 7822239236948668891180) (lf 3288719399) (lf 3288719399)) (node (lf 103367511432038939215151126) (lf 1053967664244621388) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986798679) (lf 6494019607249497178132) (lf 7986798679) (lf 7986798679))) (node (node (lf 84023517546408279848181766) (lf 1080983764853276683) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 16711622839) (lf 9372026947921477763116) (lf 16711622839) (lf 16711622839)) (node (lf 105785658228184424395685918) (lf 8634103170363527299168) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3326223) (lf 7453367393773962166294) (lf 3326223) (lf 3326223))) (node (node (lf 10805829783) (lf 126450682822680) (lf 10805829783) (lf 10805829783)) (node (lf 1026937276495052932) (lf 1035953265466703924) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 130307497435301) (lf 5903651732698609958920) (lf 130307497435301) (lf 130307497435301)) (node (lf 3391829) (lf 118757993938976) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1630343) (lf 9060319256) (lf 999917876880851032) (lf 1630343)) (node (lf 12416508069) (lf 954848888547278876) (lf 12416508069) (lf 12416508069)) (node (lf 132506252353681) (lf 1008926169741606976) (lf 132506252353681) (lf 132506252353681)) (node (lf 8855513644349823500462) (lf 8191120057635816423436) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14026940553) (lf 1008906378532012043) (lf 14026940553) (lf 14026940553)) (node (lf 16040452263) (lf 1144008871808335916) (lf 16040452263) (lf 16040452263)) (node (lf 66526963769429) (lf 8634058127770183745620) (lf 66526963769429) (lf 66526963769429)) (node (lf 136905708437688) (lf 7969876226739257507860) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 48930482233353) (lf 85765396856856) (lf 48930482233353) (lf 48930482233353)) (node (lf 368669) (lf 119852807749684) (lf 368669) (lf 368669)) (node (lf 53332690018337) (lf 9372026978707803340900) (lf 53332690018337) (lf 53332690018337)) (node (lf 3293467) (lf 130851950936086) (lf 3293467) (lf 3293467))) (node (node (lf 87045020344130017658339344) (lf 1026937269984591896) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 5973270597) (lf 954863182198341686) (lf 5973270597) (lf 5973270597)) (node (lf 127008828350631) (lf 7453277314084833198088) (lf 127008828350631) (lf 127008828350631)) (node (lf 3342687) (lf 8191291207615796346916) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 1106053) (lf 3441003) (lf 96768432144426) (lf 1106053)) (node (lf 12013838499) (lf 1080987063388209176) (lf 12013838499) (lf 12013838499)) (node (lf 129207314768067) (lf 1080963973643943990) (lf 129207314768067) (lf 129207314768067)) (node (lf 130307900137643) (lf 8191246156226359771144) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 86321394720901) (lf 94562295316491) (lf 7969885260326791331908) (lf 86321394720901)) (node (lf 15772016811) (lf 9371927859933582409756) (lf 15772016811) (lf 15772016811)) (node (lf 1744981) (lf 1117019159478976576) (lf 1744981) (lf 1744981)) (node (lf 974931) (lf 8781559983183671934988) (lf 974931) (lf 974931))) (node (node (lf 14161240211) (lf 128649974513671) (lf 14161240211) (lf 14161240211)) (node (lf 1499315) (lf 1053936877918928940) (lf 1499315) (lf 1499315)) (node (lf 1558297154224209946) (lf 1080983764853276758) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 140203706269886) (lf 7969714098252183502870) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 15944730714125) (lf 981879282806915096) (lf 15944730714125) (lf 15944730714125)) (node (lf 1597507) (lf 1008922871206674484) (lf 1597507) (lf 1597507)) (node (lf 1013431976714698912) (lf 5460866824533992112136) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3260721) (lf 118757591285786) (lf 3260721) (lf 3260721)))) (node (node (node (lf 872488965) (lf 3252619) (lf 8191291214212866113584) (lf 872488965)) (node (lf 10773348923200854310916) (lf 9371720694350722990108) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5436465227) (lf 9372062982216054931510) (lf 5436465227) (lf 5436465227)) (node (lf 1080994218402152620) (lf 6051207673089068548108) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1695889) (lf 116553870114827) (lf 8191264204709729747014) (lf 1695889)) (node (lf 130303739125925) (lf 954857684640104492) (lf 130303739125925) (lf 130303739125925)) (node (lf 9003002018649834406036) (lf 131948912230476) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1108019663920054450) (lf 828750302298767380) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 117108525670533) (lf 1035944471856726100) (lf 117108525670533) (lf 117108525670533)) (node (lf 11437512780695877238806) (lf 9371954890327439704108) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14832853205) (lf 1144050653250650198) (lf 14832853205) (lf 14832853205)) (node (lf 3260681) (lf 891813891356016662) (lf 3260681) (lf 3260681))) (node (node (lf 1302559) (lf 131948911951896) (lf 1302559) (lf 1302559)) (node (lf 6778560579) (lf 1026940568519524404) (lf 6778560579) (lf 6778560579)) (node (lf 15504007331) (lf 7305577260705321746440) (lf 15504007331) (lf 15504007331)) (node (lf 3424585) (lf 8191237162221244547104) (lf 3424585) (lf 3424585)))) (node (node (node (lf 11074183301) (lf 3506559) (lf 1071964475802632260) (lf 11074183301)) (node (lf 56628540203047) (lf 8264961085922410414108) (lf 56628540203047) (lf 56628540203047)) (node (lf 16040714443) (lf 1053958868151468096) (lf 16040714443) (lf 16040714443)) (node (lf 132507192058031) (lf 7231844329804901122060) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 2214731785) (lf 131948911951883) (lf 130855440597066) (lf 2214731785)) (node (lf 7449468971) (lf 8855256905078282829868) (lf 7449468971) (lf 7449468971)) (node (lf 1777753) (lf 1117019159478976588) (lf 1777753) (lf 1777753)) (node (lf 16712130791) (lf 855785094202769428) (lf 16712130791) (lf 16712130791))) (node (node (lf 100065692762246) (lf 1053965465221333003) (lf 100065692762246) (lf 100065692762246)) (node (lf 12819194011) (lf 100061329932340) (lf 12819194011) (lf 12819194011)) (node (lf 140202833862863) (lf 9150639026026098540640) (lf 140202833862863) (lf 140202833862863)) (node (lf 3162391) (lf 7674737329858134196246) (lf 3162391) (lf 3162391))) (node (node (lf 12819095707) (lf 139646432968728) (lf 12819095707) (lf 12819095707)) (node (lf 5839052867) (lf 1144039658134208564) (lf 5839052867) (lf 5839052867)) (node (lf 9003074083391570215076) (lf 7305631303900850290696) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3539285) (lf 93469494558756) (lf 3539285) (lf 3539285)))) (node (node (node (lf 9731907717) (lf 123154362794008) (lf 15973417070) (lf 9731907717)) (node (lf 11879620745) (lf 1053928081825824796) (lf 11879620745) (lf 11879620745)) (node (lf 1080987069898670224) (lf 1080983764853276736) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1974385) (lf 96766418878476) (lf 1974385) (lf 1974385))) (node (node (lf 7674638256168252833928) (lf 5100797963) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 62126769446957) (lf 1008900880974053420) (lf 62126769446957) (lf 62126769446957)) (node (lf 66526426865689) (lf 9150593983432754987092) (lf 66526426865689) (lf 66526426865689)) (node (lf 2007277) (lf 7969885233938512265236) (lf 2007277) (lf 2007277))) (node (node (lf 10330573015638421454856) (lf 954848888546885656) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 69823216672815) (lf 128649974513716) (lf 69823216672815) (lf 69823216672815)) (node (lf 1585320401457315872) (lf 9372026979807314968678) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3244321) (lf 7453205266386399789082) (lf 3244321) (lf 3244321))) (node (node (lf 123705863938193) (lf 1117009263874179096) (lf 123705863938193) (lf 123705863938193)) (node (lf 5973270537) (lf 1026920777310011446) (lf 5973270537) (lf 5973270537)) (node (lf 1108016365720846534) (lf 891813890416492552) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3473761) (lf 972878685722574886) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1597573) (lf 3309935) (lf 7453367404769078444074) (lf 1597573)) (node (lf 15235080355) (lf 1053968763756265496) (lf 15235080355) (lf 15235080355)) (node (lf 1053962173196812426) (lf 8412724203990356328502) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 129207851638955) (lf 7969930263337716285448) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 6346382602072256233604) (lf 1053936879865249836) (lf 8191264203610218119236) (lf 6346382602072256233604)) (node (lf 26941055131685) (lf 8855446047466539712540) (lf 26941055131685) (lf 26941055131685)) (node (lf 1531272257522515988) (lf 1144042956669141056) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 679987) (lf 5903633724897170210836) (lf 679987) (lf 679987))) (node (node (lf 46730922074131) (lf 136348770959424) (lf 46730922074131) (lf 46730922074131)) (node (lf 1466515) (lf 8265123224305089069100) (lf 1466515) (lf 1466515)) (node (lf 122610379350171) (lf 1080987063388209238) (lf 122610379350171) (lf 122610379350171)) (node (lf 3227907) (lf 6493992586751244533782) (lf 3227907) (lf 3227907))) (node (node (lf 88521223397517) (lf 1116987273641295896) (lf 88521223397517) (lf 88521223397517)) (node (lf 13356277955) (lf 1080980466318344244) (lf 13356277955) (lf 13356277955)) (node (lf 6913040483) (lf 6272523563778688778248) (lf 6913040483) (lf 6913040483)) (node (lf 3522869) (lf 91270202834976) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1409392645) (lf 3449251) (lf 122057602613296) (lf 1409392645)) (node (lf 11611185315) (lf 954848888547082268) (lf 11611185315) (lf 11611185315)) (node (lf 5302214727) (lf 123151745384512) (lf 5302214727) (lf 5302214727)) (node (lf 62129856929871) (lf 7231799293808627335180) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1302663) (lf 119852807651339) (lf 8191291226307494019142) (lf 1302663)) (node (lf 130303739076749) (lf 1026915279751774252) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232775721031) (lf 1035947767908483148) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023543) (lf 7969714097152671875092) (lf 2023543) (lf 2023543))) (node (node (lf 116558232961156) (lf 123154362794070) (lf 116558232961156) (lf 116558232961156)) (node (lf 105015777091751) (lf 9150611975841031946284) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832803997) (lf 9371954915616207143002) (lf 14832803997) (lf 14832803997)) (node (lf 3244301) (lf 999900282413105174) (lf 3244301) (lf 3244301))) (node (node (lf 6375612447) (lf 954863182198259736) (lf 6375612447) (lf 6375612447)) (node (lf 6778626117) (lf 1117012562409111604) (lf 6778626117) (lf 6778626117)) (node (lf 1876069) (lf 81372987424776) (lf 1876069) (lf 1876069)) (node (lf 3195211) (lf 7969885240535582031904) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1105927) (lf 85770966892568) (lf 13289062470) (lf 1105927)) (node (lf 12282290339) (lf 981870486714056732) (lf 12282290339) (lf 12282290339)) (node (lf 1712209) (lf 119852807929920) (lf 1712209) (lf 1712209)) (node (lf 131407411994831) (lf 8191075021639542636556) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 5436088337) (lf 136348770959412) (lf 130855843250256) (lf 5436088337)) (node (lf 11879702699) (lf 94563771875372) (lf 11879702699) (lf 11879702699)) (node (lf 48934106603545) (lf 1144046255204073548) (lf 48934106603545) (lf 48934106603545)) (node (lf 16577781943) (lf 999900282278887444) (lf 16577781943) (lf 16577781943))) (node (node (lf 13745439023113) (lf 1053967664244621323) (lf 13745439023113) (lf 13745439023113)) (node (lf 12752076954) (lf 1035927976698888244) (lf 12752076954) (lf 12752076954)) (node (lf 1144037465621479630) (lf 9372063005305799114848) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3326231) (lf 7674755344256643710998) (lf 3326231) (lf 3326231))) (node (node (lf 14966841503) (lf 125351037075480) (lf 14966841503) (lf 14966841503)) (node (lf 98531217821735768159698950) (lf 1144040757645852724) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61029808365607) (lf 87970057289736) (lf 61029808365607) (lf 61029808365607)) (node (lf 3490135) (lf 104464611000356) (lf 3490135) (lf 3490135)))) (node (node (node (lf 221195) (lf 136348502523928) (lf 7969885257028256448574) (lf 221195)) (node (lf 101166882275492) (lf 8043735265026314502172) (lf 101166882275492) (lf 101166882275492)) (node (lf 5839167571) (lf 1035951066443415616) (lf 5839167571) (lf 5839167571)) (node (lf 1657386792661942320) (lf 936849886958714892) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1812127763) (lf 116557561364544) (lf 1812127763) (lf 1812127763)) (node (lf 11879702701) (lf 1116987273641558060) (lf 11879702701) (lf 11879702701)) (node (lf 8120901657) (lf 8855473099850629562452) (lf 8120901657) (lf 8120901657)) (node (lf 69826438225983) (lf 8191264177221939052564) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 85232590831888008332066826) (lf 1026906483658555416) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819292335) (lf 116553870311476) (lf 12819292335) (lf 12819292335)) (node (lf 123710025212121) (lf 9372063014101892137072) (lf 123710025212121) (lf 123710025212121)) (node (lf 3309861) (lf 7453250302382673575962) (lf 3309861) (lf 3309861))) (node (node (lf 1008894837821505680) (lf 125351037157400) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 5973352457) (lf 1116992771199598646) (lf 5973352457) (lf 5973352457)) (node (lf 1108016365720617126) (lf 999900281473581064) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3375461) (lf 7674728331454972461094) (lf 3375461) (lf 3375461)))))) (node (node (node (node (node (lf 155653) (lf 3359079) (lf 8191246172719034187814) (lf 155653)) (node (lf 2885984291) (lf 139646433148952) (lf 2885984291) (lf 2885984291)) (node (lf 58829979623499) (lf 1080963973643862070) (lf 58829979623499) (lf 58829979623499)) (node (lf 1630363545429098538) (lf 7305793433487435923464) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1400971) (lf 85770967187484) (lf 8191291221909447508030) (lf 1400971)) (node (lf 1400875) (lf 9150539909450900865052) (lf 1400875) (lf 1400875)) (node (lf 6107586579) (lf 1035953265466703936) (lf 6107586579) (lf 6107586579)) (node (lf 132507057660081) (lf 107761535320076) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10403094675) (lf 119852807749643) (lf 10403094675) (lf 10403094675)) (node (lf 132503030833297) (lf 8634031084182186917932) (lf 132503030833297) (lf 132503030833297)) (node (lf 16644833497) (lf 9371999948313946046548) (lf 16644833497) (lf 16644833497)) (node (lf 140204310388959) (lf 114359142055956) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 14698127515) (lf 1144000075715018776) (lf 14698127515) (lf 14698127515)) (node (lf 140200551833775) (lf 126450682921012) (lf 140200551833775) (lf 140200551833775)) (node (lf 123710025113761) (lf 2007224) (lf 123710025113761) (lf 123710025113761)) (node (lf 3309863) (lf 972878684917268506) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335435) (lf 3482023) (lf 122057199960106) (lf 1335435)) (node (lf 55528357404707) (lf 774704902110019612) (lf 55528357404707) (lf 55528357404707)) (node (lf 44535388872717) (lf 8855464076158700388406) (lf 44535388872717) (lf 44535388872717)) (node (lf 1071985919098699946) (lf 130851011411976) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 139275) (lf 100059182432267) (lf 8781587035567761784900) (lf 139275)) (node (lf 3288703013) (lf 9150611967044938924060) (lf 3288703013) (lf 3288703013)) (node (lf 119311307530389) (lf 1080980466318344268) (lf 119311307530389) (lf 119311307530389)) (node (lf 2007219) (lf 7969669061156398088212) (lf 2007219) (lf 2007219))) (node (node (lf 46730922074117) (lf 123151745384459) (lf 46730922074117) (lf 46730922074117)) (node (lf 1387137825643986964) (lf 9150566939844758159404) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 120410684874907) (lf 1080990361923141718) (lf 120410684874907) (lf 120410684874907)) (node (lf 3482023) (lf 7674593214670058078230) (lf 3482023) (lf 3482023))) (node (node (lf 121506840682645) (lf 116553870114840) (lf 121506840682645) (lf 121506840682645)) (node (lf 14161600707) (lf 125351037157428) (lf 14161600707) (lf 14161600707)) (node (lf 7181459523) (lf 76974940848136) (lf 7181459523) (lf 7181459523)) (node (lf 3309887) (lf 936849888300892192) (lf 3309887) (lf 3309887)))) (node (node (node (lf 9463472261) (lf 3219847) (lf 12752191550) (lf 9463472261)) (node (lf 15369281669) (lf 1035913683047710748) (lf 15369281669) (lf 15369281669)) (node (lf 7449862223) (lf 136347495530560) (lf 7449862223) (lf 7449862223)) (node (lf 110621361574202983892762670) (lf 6272586616372495335436) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1695919) (lf 125351036878859) (lf 122059079008326) (lf 1695919)) (node (lf 1062946280693858444) (lf 1144008871808237612) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 52232641372183) (lf 1080987063388209228) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523800679) (lf 6493992585651732906004) (lf 8523800679) (lf 8523800679))) (node (node (lf 47832447000599) (lf 1008926169741606923) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653869361651925158) (lf 9150638997438796218412) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 69825364451415) (lf 9371999951612480929882) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244303) (lf 7969849206241004863510) (lf 3244303) (lf 3244303))) (node (node (lf 6375596055) (lf 119852807749656) (lf 6375596055) (lf 6375596055)) (node (lf 125358554259650) (lf 1080987063388209204) (lf 125358554259650) (lf 125358554259650)) (node (lf 195719848296484) (lf 7674521149379438624776) (lf 195719848296484) (lf 195719848296484)) (node (lf 3457357) (lf 8191291205416773091360) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1122439) (lf 4295163911) (lf 972891881070067792) (lf 1122439)) (node (lf 127005875364007) (lf 1080949679992602652) (lf 127005875364007) (lf 127005875364007)) (node (lf 7584096337) (lf 131948912230464) (lf 7584096337) (lf 7584096337)) (node (lf 140203773452463) (lf 7010528436916257636364) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14026940557) (lf 100060658843659) (lf 14026940557) (lf 14026940557)) (node (lf 12819226795) (lf 1053936877918748716) (lf 12819226795) (lf 12819226795)) (node (lf 5973401625) (lf 1053958868151484500) (lf 5973401625) (lf 5973401625)) (node (lf 25233924184) (lf 7305793440084505690132) (lf 25233924184) (lf 25233924184))) (node (node (lf 18143619751945) (lf 1117021359777448042) (lf 18143619751945) (lf 18143619751945)) (node (lf 532509) (lf 5100798004) (lf 532509) (lf 532509)) (node (lf 1144036915530023070) (lf 8855491123045232099428) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3195163) (lf 114359276273686) (lf 3195163) (lf 3195163))) (node (node (lf 53330676293661) (lf 116554004594712) (lf 53330676293661) (lf 53330676293661)) (node (lf 126457663250566) (lf 1144046255204073524) (lf 126457663250566) (lf 126457663250566)) (node (lf 13208400242012121219110) (lf 91268592222216) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3490139) (lf 8781532974780047196196) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 286739) (lf 3539303) (lf 114360350015526) (lf 286739)) (node (lf 6644097059) (lf 1026943867054456856) (lf 6644097059) (lf 6644097059)) (node (lf 99740291233317385788735498) (lf 1008906378532274230) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407546245347) (lf 107761266884616) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 42334217805837) (lf 1116978478823964700) (lf 122058542137406) (lf 42334217805837)) (node (lf 11611234467) (lf 1116978477548617756) (lf 11611234467) (lf 11611234467)) (node (lf 14698569923) (lf 1144039658134208576) (lf 14698569923) (lf 14698569923)) (node (lf 132507124760752) (lf 7674755338759085572108) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 12013723795) (lf 125351036977163) (lf 12013723795) (lf 12013723795)) (node (lf 3691421747) (lf 981879282807259180) (lf 3691421747) (lf 3691421747)) (node (lf 50033349713947) (lf 1026940568519524438) (lf 50033349713947) (lf 50033349713947)) (node (lf 140204243271902) (lf 6493974572352735019030) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 1286173) (lf 94563100622872) (lf 1286173) (lf 1286173)) (node (lf 4362592289) (lf 139646433067060) (lf 4362592289) (lf 4362592289)) (node (lf 123709622460577) (lf 16443293766) (lf 123709622460577) (lf 123709622460577)) (node (lf 3178801) (lf 108861986488346) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597603) (lf 3424627) (lf 7674728336952530599984) (lf 1597603)) (node (lf 55528894275589) (lf 8633850931400998748188) (lf 55528894275589) (lf 55528894275589)) (node (lf 1495237412451287052) (lf 9150639002936354357302) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16175177957) (lf 7674512144379207122956) (lf 16175177957) (lf 16175177957))) (node (node (lf 1187975) (lf 4295393291) (lf 122058944790596) (lf 1187975)) (node (lf 97318390292621) (lf 819749693805723692) (lf 97318390292621) (lf 97318390292621)) (node (lf 119311307415701) (lf 123151745466444) (lf 119311307415701) (lf 119311307415701)) (node (lf 1859795) (lf 7674539170375017906196) (lf 1859795) (lf 1859795))) (node (node (lf 83418980732527781374738436) (lf 136348770959436) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11437260579116744491030) (lf 8634085127377715462188) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 990912328639266970) (lf 1144042956669141078) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3178761) (lf 96767089967126) (lf 3178761) (lf 3178761))) (node (node (lf 990879889489084556) (lf 125351036878872) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8338874188302428700867) (lf 136347495612468) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15369789603) (lf 6493920521460625080328) (lf 15369789603) (lf 15369789603)) (node (lf 3211591) (lf 7674701306558673305632) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10000375941) (lf 3408255) (lf 972885284000301124) (lf 10000375941)) (node (lf 30239724199971) (lf 1144000075715215388) (lf 30239724199971) (lf 30239724199971)) (node (lf 16040730831) (lf 1008922871206674496) (lf 16040730831) (lf 16040730831)) (node (lf 132507192090799) (lf 7674539165976971395084) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 2214731789) (lf 128651921014836) (lf 114362765934666) (lf 2214731789)) (node (lf 4228259887) (lf 8043600165833586163756) (lf 4228259887) (lf 4228259887)) (node (lf 103367511405016791359471638) (lf 1080989262411497548) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7986798647) (lf 828755799856988180) (lf 7986798647) (lf 7986798647))) (node (node (lf 84023517546408279781031942) (lf 1117012563684425818) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16644513974) (lf 100059853537332) (lf 16644513974) (lf 16644513974)) (node (lf 123710025195727) (lf 9150612004428334268512) (lf 123710025195727) (lf 123710025195727)) (node (lf 3178773) (lf 7674728322658879438870) (lf 3178773) (lf 3178773))) (node (node (lf 12819112095) (lf 128649974513688) (lf 12819112095) (lf 12819112095)) (node (lf 1026937276495052932) (lf 1053967664244621364) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1099008066820260036) (lf 84671522357256) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3424597) (lf 122056528871456) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1122313) (lf 9060401176) (lf 14497022040) (lf 1122313)) (node (lf 12416589991) (lf 85767678951452) (lf 12416589991) (lf 12416589991)) (node (lf 131956429430990) (lf 1026940568519524416) (lf 131956429430990) (lf 131956429430990)) (node (lf 9372026984762365821102) (lf 93467883945996) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 11879587985) (lf 1053942375476805643) (lf 11879587985) (lf 11879587985)) (node (lf 16040583343) (lf 954857684640301100) (lf 16040583343) (lf 16040583343)) (node (lf 53332287332377) (lf 9150566961834990714964) (lf 53332287332377) (lf 53332287332377)) (node (lf 1121531563521802424) (lf 8191237155624174780436) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 84628054144109948558278664) (lf 819740897712504856) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1564735) (lf 123151745286196) (lf 1564735) (lf 1564735)) (node (lf 53332689952801) (lf 9150639029324633423974) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326235) (lf 6272613645666841002010) (lf 3326235) (lf 3326235))) (node (node (lf 87046200935750735069642768) (lf 1035944469373550616) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 4765294601) (lf 100061330014262) (lf 4765294601) (lf 4765294601)) (node (lf 135805726941383) (lf 96766150443016) (lf 135805726941383) (lf 135805726941383)) (node (lf 3375457) (lf 114360215797796) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1138821) (lf 3457387) (lf 972878685991010346) (lf 1138821)) (node (lf 15235063971) (lf 1117015860944044056) (lf 15235063971) (lf 15235063971)) (node (lf 981897982089117834) (lf 1116992771199778870) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 131407411962059) (lf 108860778528776) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 95117487743109) (lf 94563100622859) (lf 8191246189211708604484) (lf 95117487743109)) (node (lf 15771984035) (lf 8412724189696705167388) (lf 15771984035) (lf 15771984035)) (node (lf 48933972369477) (lf 1144040757645852736) (lf 48933972369477) (lf 48933972369477)) (node (lf 974899) (lf 114358605185036) (lf 974899) (lf 974899))) (node (node (lf 7748434236364146507923) (lf 128649974513675) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388643) (lf 1080958476085805100) (lf 12282388643) (lf 12282388643)) (node (lf 1558295504352788506) (lf 1117012562409111638) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 1148553160883421374) (lf 8191075027137100775446) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1946378261) (lf 1008900880973791256) (lf 1946378261) (lf 1946378261)) (node (lf 4765294659) (lf 1026937269984591924) (lf 4765294659) (lf 4765294659)) (node (lf 1013431976446263456) (lf 5682227753418909384712) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3309875) (lf 122056126218266) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1409359877) (lf 3375481) (lf 114361021104176) (lf 1409359877)) (node (lf 10773348927598900822020) (lf 819740897712701468) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 5436465223) (lf 116553870311488) (lf 5436465223) (lf 5436465223)) (node (lf 1957999) (lf 6272568601973985820684) (lf 1957999) (lf 1957999))) (node (node (lf 1302667) (lf 116557561364532) (lf 111063962566726) (lf 1302667)) (node (lf 130303739125901) (lf 94563771777068) (lf 130303739125901) (lf 130303739125901)) (node (lf 9002984002601856041108) (lf 136347495612492) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2040053) (lf 7231844334202947633172) (lf 2040053) (lf 2040053))) (node (node (lf 85771907383428) (lf 1053958868151468043) (lf 85771907383428) (lf 85771907383428)) (node (lf 11437512784544503480342) (lf 8486529189186280128556) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14832853149) (lf 8486511200076538052698) (lf 14832853149) (lf 14832853149)) (node (lf 3293449) (lf 909828289865531414) (lf 3293449) (lf 3293449))) (node (node (lf 2214846491) (lf 136347495333912) (lf 2214846491) (lf 2214846491)) (node (lf 55530505150531) (lf 1035947767908483124) (lf 55530505150531) (lf 55530505150531)) (node (lf 15772442819) (lf 7453151213295266594824) (lf 15772442819) (lf 15772442819)) (node (lf 3457353) (lf 107762877497376) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13221666949) (lf 9059893259) (lf 936857586492899398) (lf 13221666949)) (node (lf 10846928735012479320070) (lf 85767007764508) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14966972615) (lf 1080980466318344256) (lf 14966972615) (lf 14966972615)) (node (lf 140203907735759) (lf 7305631306099873546252) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 3288473609) (lf 131950724382772) (lf 8191327260602071187536) (lf 3288473609)) (node (lf 4228243495) (lf 9371765739143089799212) (lf 4228243495) (lf 4228243495)) (node (lf 53332287348821) (lf 1117021358502264908) (lf 53332287348821) (lf 53332287348821)) (node (lf 16712130743) (lf 891813891221798932) (lf 16712130743) (lf 16712130743))) (node (node (lf 100066162565254) (lf 1080987063388209163) (lf 100066162565254) (lf 100066162565254)) (node (lf 12013887643) (lf 981884780365135924) (lf 12013887643) (lf 12013887643)) (node (lf 140202833862815) (lf 9371999954911015813216) (lf 140202833862815) (lf 140202833862815)) (node (lf 3227927) (lf 7969885235038023893014) (lf 3227927) (lf 3227927))) (node (node (lf 14966579355) (lf 116553870311448) (lf 14966579355) (lf 14966579355)) (node (lf 5839118407) (lf 1053968763756265524) (lf 5839118407) (lf 5839118407)) (node (lf 1099008066820014244) (lf 7453205256490795139080) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3359063) (lf 96768029491236) (lf 3359063) (lf 3359063)))) (node (node (node (lf 79174032212100) (lf 123151744958475) (lf 7674728344649111994430) (lf 79174032212100)) (node (lf 12416491657) (lf 1080949679992700956) (lf 12416491657) (lf 12416491657)) (node (lf 1080987069898670224) (lf 1117012562409111616) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 62129856716849) (lf 882806691430170636) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1543675923) (lf 116553870213127) (lf 1543675923) (lf 1543675923)) (node (lf 62125695672337) (lf 1035922479140929580) (lf 62125695672337) (lf 62125695672337)) (node (lf 8120967257) (lf 8855464092651374805076) (lf 8120967257) (lf 8120967257)) (node (lf 1941725) (lf 108861583835156) (lf 1941725) (lf 1941725))) (node (node (lf 10330573015638421438472) (lf 85767678558232) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 69823216672799) (lf 131948912050228) (lf 69823216672799) (lf 69823216672799)) (node (lf 1585320401457250336) (lf 9372063008604333998182) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3277089) (lf 7674566195271317061658) (lf 3277089) (lf 3277089))) (node (node (lf 88521290514576) (lf 1144030862041055256) (lf 88521290514576) (lf 88521290514576)) (node (lf 5973352517) (lf 1035927976698970166) (lf 5973352517) (lf 5973352517)) (node (lf 1108016365720846502) (lf 909828288926007304) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3490145) (lf 12349390886) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1204359) (lf 3375473) (lf 107763548586026) (lf 1204359)) (node (lf 12013887651) (lf 1144040757645852696) (lf 12013887651) (lf 12013887651)) (node (lf 8634058124478159274122) (lf 8486511180285328752694) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1071986469458690250) (lf 8191291192222633558024) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 702640716170477700) (lf 1053936877918584843) (lf 111063828348996) (lf 702640716170477700)) (node (lf 26941055131661) (lf 9371954881531346681884) (lf 26941055131661) (lf 26941055131661)) (node (lf 1531270608053633044) (lf 1117024657037197376) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1666396739890462770) (lf 6493929535256949604372) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 46732801122323) (lf 139646432968711) (lf 46732801122323) (lf 46732801122323)) (node (lf 3557187621) (lf 8412697176895033917484) (lf 3557187621) (lf 3557187621)) (node (lf 121510733373595) (lf 1117015860944044118) (lf 121510733373595) (lf 121510733373595)) (node (lf 3260675) (lf 7231862349700968775702) (lf 3260675) (lf 3260675))) (node (node (lf 121506840682651) (lf 1144008871808172056) (lf 121506840682651) (lf 121506840682651)) (node (lf 13624713411) (lf 1117009263874179124) (lf 13624713411) (lf 13624713411)) (node (lf 7181475939) (lf 6493884492663606050824) (lf 7181475939) (lf 7181475939)) (node (lf 3359031) (lf 96767761055776) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483134469) (lf 3473785) (lf 882809992917844030) (lf 2483134469)) (node (lf 15369281699) (lf 85767678754844) (lf 15369281699) (lf 15369281699)) (node (lf 6375989323) (lf 125351037075520) (lf 6375989323) (lf 6375989323)) (node (lf 62129856929839) (lf 7453160222693544607756) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1433735) (lf 119856096297012) (lf 114362497499206) (lf 1433735)) (node (lf 792728653582860428) (lf 1035922479140732972) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 52232775720983) (lf 1053962166686400588) (lf 52232775720983) (lf 52232775720983)) (node (lf 8523817079) (lf 8191075026037589147668) (lf 8523817079) (lf 8523817079))) (node (node (lf 116558702747780) (lf 128649974693899) (lf 116558702747780) (lf 116558702747780)) (node (lf 105015777091735) (lf 9371972904725949218860) (lf 105015777091735) (lf 105015777091735)) (node (lf 1826911) (lf 8634103167064992415834) (lf 1826911) (lf 1826911)) (node (lf 3260685) (lf 12349259798) (lf 3260685) (lf 3260685))) (node (node (lf 2080595991) (lf 1008906378532012056) (lf 2080595991) (lf 2080595991)) (node (lf 6778691653) (lf 1144034160575987764) (lf 6778691653) (lf 6778691653)) (node (lf 55531981545509) (lf 5903633718300100444168) (lf 55531981545509) (lf 55531981545509)) (node (lf 3342667) (lf 8191246169420499304480) (lf 3342667) (lf 3342667)))) (node (node (node (lf 73735) (lf 94567328481304) (lf 1071965575314260038) (lf 73735)) (node (lf 15503515811) (lf 1008892084880932892) (lf 15503515811) (lf 15503515811)) (node (lf 7583965263) (lf 123151745466432) (lf 7583965263) (lf 7583965263)) (node (lf 131407411994799) (lf 87970325725196) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 5436219409) (lf 139646432870411) (lf 122060286967896) (lf 5436219409)) (node (lf 11879702695) (lf 981879282807078956) (lf 11879702695) (lf 11879702695)) (node (lf 6510288983) (lf 1144050653250650188) (lf 6510288983) (lf 6510288983)) (node (lf 2039929) (lf 12349243412) (lf 2039929) (lf 2039929))) (node (node (lf 48929945346069) (lf 1080989262411497483) (lf 48929945346069) (lf 48929945346069)) (node (lf 11946770586) (lf 1053942375476805684) (lf 11946770586) (lf 11946770586)) (node (lf 1008928926708908190) (lf 8634112179761805312100) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3408153) (lf 7969903249436533407766) (lf 3408153) (lf 3408153))) (node (node (lf 1318945) (lf 126450682920984) (lf 1318945) (lf 1318945)) (node (lf 127007486173379) (lf 1080992560946430004) (lf 127007486173379) (lf 127007486173379)) (node (lf 56631493189671) (lf 6272631650169745866760) (lf 56631493189671) (lf 56631493189671)) (node (lf 3359067) (lf 7305793448880598712356) (lf 3359067) (lf 3359067)))) (node (node (node (lf 352267) (lf 139647037456408) (lf 8191246185913173721150) (lf 352267)) (node (lf 96768164659336) (lf 8412670146501176623132) (lf 96768164659336) (lf 96768164659336)) (node (lf 6107603027) (lf 1053965465221333056) (lf 6107603027) (lf 6107603027)) (node (lf 202317723467824) (lf 972878683977744396) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 3422740499) (lf 5771886599) (lf 3422740499) (lf 3422740499)) (node (lf 132503030849709) (lf 1144008871808434220) (lf 132503030849709) (lf 132503030849709)) (node (lf 136904298930389) (lf 9150621005030519259220) (lf 136904298930389) (lf 136904298930389)) (node (lf 1720444884563640414) (lf 111060607123476) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10671595675) (lf 1035913683047514136) (lf 10671595675) (lf 10671595675)) (node (lf 12819292319) (lf 5771984948) (lf 12819292319) (lf 12819292319)) (node (lf 123710025212113) (lf 1103463281693196296) (lf 123710025212113) (lf 123710025212113)) (node (lf 3162407) (lf 7674611231267590848538) (lf 3162407) (lf 3162407))) (node (node (lf 123156108132496) (lf 126450683002904) (lf 123156108132496) (lf 123156108132496)) (node (lf 1477229061658427460) (lf 1144014369366474806) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 9076870067985174806694) (lf 12349145096) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391845) (lf 7969876236634862157862) (lf 3391845) (lf 3391845)))))) (node (node (node (node (node (lf 286725) (lf 3408231) (lf 108862791794726) (lf 286725)) (node (lf 3422855203) (lf 1008926169741606936) (lf 3422855203) (lf 3422855203)) (node (lf 58829979639883) (lf 1116992771199696950) (lf 58829979639883) (lf 58829979639883)) (node (lf 1630363545428901930) (lf 7453367386077380771848) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1663115) (lf 85766202163211) (lf 114361960628286) (lf 1663115)) (node (lf 10994466657705893576714) (lf 9371900838335818137628) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14698586323) (lf 1053967664244621376) (lf 14698586323) (lf 14698586323)) (node (lf 132507124990160) (lf 7674737324360576057356) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 12013707411) (lf 119856096297024) (lf 12013707411) (lf 12013707411)) (node (lf 16174686353) (lf 8855392013067104190508) (lf 16174686353) (lf 16174686353)) (node (lf 136354476007636) (lf 9150666041026793046100) (lf 136354476007636) (lf 136354476007636)) (node (lf 140204310388927) (lf 118757188632596) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 14698143899) (lf 94561490010136) (lf 14698143899) (lf 14698143899)) (node (lf 140200551833759) (lf 128649974612020) (lf 140200551833759) (lf 140200551833759)) (node (lf 123709890961617) (lf 1103500669115629636) (lf 123709890961617) (lf 123709890961617)) (node (lf 3195179) (lf 12349292570) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1597579) (lf 3506545) (lf 972878686393663536) (lf 1597579)) (node (lf 55528894275619) (lf 774704902915325980) (lf 55528894275619) (lf 55528894275619)) (node (lf 1495239061920104516) (lf 9150611981338590085174) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16175177963) (lf 7231790286609372577804) (lf 16175177963) (lf 16175177963))) (node (node (lf 385035) (lf 100064886702132) (lf 8191327254005001420868) (lf 385035)) (node (lf 26941055082509) (lf 9150638988642703196188) (lf 26941055082509) (lf 26941055082509)) (node (lf 117112149942421) (lf 1117009263874179148) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023651) (lf 82473304375316) (lf 2023651) (lf 2023651))) (node (node (lf 46732801155093) (lf 125351037075467) (lf 46732801155093) (lf 46732801155093)) (node (lf 1499191) (lf 9371927868729675431980) (lf 1499191) (lf 1499191)) (node (lf 999920078253867210) (lf 1144040757645852758) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3514795) (lf 91269531746326) (lf 3514795) (lf 3514795))) (node (node (lf 121506840682637) (lf 5771788312) (lf 121506840682637) (lf 121506840682637)) (node (lf 15235342531) (lf 126450683002932) (lf 15235342531) (lf 15235342531)) (node (lf 15504023779) (lf 5534689829625983565832) (lf 15504023779) (lf 15504023779)) (node (lf 3350935) (lf 972878685319921696) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000343173) (lf 3416479) (lf 891820490707484740) (lf 10000343173)) (node (lf 125905692565637) (lf 1053928081825628188) (lf 125905692565637) (lf 125905692565637)) (node (lf 14027448523) (lf 139646433067072) (lf 14027448523) (lf 14027448523)) (node (lf 132507192090855) (lf 7231817308207136849932) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 7600842271574581133446) (lf 125353654517812) (lf 8781650087062056714310) (lf 7600842271574581133446)) (node (lf 1433647) (lf 819749694476828716) (lf 1433647) (lf 1433647)) (node (lf 65426780905495) (lf 1117015860944044108) (lf 65426780905495) (lf 65426780905495)) (node (lf 8523800663) (lf 7231862348601457147924) (lf 8523800663) (lf 8523800663))) (node (node (lf 84022336846697872777953286) (lf 1026940568519524363) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9076653869361651925142) (lf 9371999926323713490988) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 69825364418639) (lf 9372063002007264231514) (lf 69825364418639) (lf 69825364418639)) (node (lf 3260687) (lf 8191210135125922136086) (lf 3260687) (lf 3260687))) (node (node (lf 6375858207) (lf 123151745286168) (lf 6375858207) (lf 6375858207)) (node (lf 116561454579844) (lf 1117015860944044084) (lf 116561454579844) (lf 116561454579844)) (node (lf 130307497681093) (lf 7969669054559328321544) (lf 130307497681093) (lf 130307497681093)) (node (lf 3490125) (lf 114359947362336) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1237127) (lf 9060220952) (lf 999913478834339920) (lf 1237127)) (node (lf 8486322024707295297670) (lf 1116978477548437532) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 62128917192721) (lf 136347495612480) (lf 62128917192721) (lf 62128917192721)) (node (lf 9372026984762366017742) (lf 7453250294686092181516) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10805715081) (lf 954863182198259723) (lf 10805715081) (lf 10805715081)) (node (lf 16040452267) (lf 1080958476085624876) (lf 16040452267) (lf 16040452267)) (node (lf 66526426882073) (lf 1117009263874195540) (lf 66526426882073) (lf 66526426882073)) (node (lf 136905775325369) (lf 7453367392674450538516) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 48930482233365) (lf 1144046255204073483) (lf 48930482233365) (lf 48930482233365)) (node (lf 434221) (lf 116553870213172) (lf 434221) (lf 434221)) (node (lf 1843297) (lf 9150639028225121796196) (lf 1843297) (lf 1843297)) (node (lf 3244315) (lf 118757322850326) (lf 3244315) (lf 3244315))) (node (node (lf 53328528744465) (lf 981901273039798296) (lf 53328528744465) (lf 53328528744465)) (node (lf 1035941177349128326) (lf 1144050653250650164) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13208400238163494748198) (lf 6494019600652427411464) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3277151) (lf 108862657576996) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 548883) (lf 3359083) (lf 118758396592166) (lf 548883)) (node (lf 11208532131) (lf 1035951066443415576) (lf 11208532131) (lf 11208532131)) (node (lf 120410416439491) (lf 1026920777310191670) (lf 120410416439491) (lf 120410416439491)) (node (lf 131407546245323) (lf 7674737322161552801800) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 80999653353768227677749252) (lf 94561490010123) (lf 130854635290686) (lf 80999653353768227677749252)) (node (lf 129204227498147) (lf 1144000075715493916) (lf 129204227498147) (lf 129204227498147)) (node (lf 14698569875) (lf 1053968763756265536) (lf 14698569875) (lf 14698569875)) (node (lf 132506990543024) (lf 8191264172823892541452) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 14161207443) (lf 126452897726528) (lf 14161207443) (lf 14161207443)) (node (lf 3691405347) (lf 1008900880974135340) (lf 3691405347) (lf 3691405347)) (node (lf 1558297154224275530) (lf 1035947767908483158) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 140204243271870) (lf 828750302432985110) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 18143888236565) (lf 954857684640038936) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356162593) (lf 116554004594740) (lf 35738356162593) (lf 35738356162593)) (node (lf 1013431976714764496) (lf 1103503968455868496) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3211569) (lf 7674755346455666966554) (lf 3211569) (lf 3211569)))) (node (node (node (lf 7158066364012550996100) (lf 3473779) (lf 107763951239216) (lf 7158066364012550996100)) (node (lf 10773132750418740527108) (lf 8855211860285916020764) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1495239061920055308) (lf 9150666024534118629430) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 16175177901) (lf 81373255860236) (lf 16175177901) (lf 16175177901))) (node (node (lf 1302673) (lf 5100699659) (lf 130855037943876) (lf 1302673)) (node (lf 130304007577771) (lf 94562295382060) (lf 130304007577771) (lf 130304007577771)) (node (lf 121510330671253) (lf 125351037157452) (lf 121510330671253) (lf 121510330671253)) (node (lf 1859763) (lf 84672327663636) (lf 1859763) (lf 1859763))) (node (node (lf 83418980840616371454885892) (lf 139646433067019) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11437512784544503578662) (lf 8855446056262632734764) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 999919527894007962) (lf 1117024657037197398) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3211529) (lf 855785094336987158) (lf 3211529) (lf 3211529))) (node (node (lf 990878240020267148) (lf 126450682724376) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1613893) (lf 139646433148980) (lf 1613893) (lf 1613893)) (node (lf 15772475619) (lf 828743704423596040) (lf 15772475619) (lf 15772475619)) (node (lf 3342663) (lf 7453367399271520305184) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11074117765) (lf 3441023) (lf 999906881764573252) (lf 11074117765)) (node (lf 56628003266595) (lf 819740898383806492) (lf 56628003266595) (lf 56628003266595)) (node (lf 13893198023) (lf 1026937269984591936) (lf 13893198023) (lf 13893198023)) (node (lf 140203907735783) (lf 84671790792716) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 3288473613) (lf 128649974415371) (lf 118760812511306) (lf 3288473613)) (node (lf 7449485359) (lf 8264961094718503436332) (lf 7449485359) (lf 7449485359)) (node (lf 103367511432038939215052822) (lf 1117018059967332428) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986667575) (lf 828759098391920660) (lf 7986667575) (lf 7986667575))) (node (node (lf 819742003734659206) (lf 1144034160575987723) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12819259563) (lf 100060658843700) (lf 12819259563) (lf 12819259563)) (node (lf 140202833862875) (lf 9371972933313251541088) (lf 140202833862875) (lf 140202833862875)) (node (lf 3195157) (lf 7969876227838769135638) (lf 3195157) (lf 3195157))) (node (node (lf 14966595743) (lf 131948912050200) (lf 14966595743) (lf 14966595743)) (node (lf 125358554259588) (lf 1080989262411497524) (lf 125358554259588) (lf 125358554259588)) (node (lf 1099008066820260004) (lf 6493974564656153624584) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3473749) (lf 130852622024736) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1677860873) (lf 5771558923) (lf 1071975470918910040) (lf 1677860873)) (node (lf 12416508041) (lf 1008892084881031196) (lf 12416508041) (lf 12416508041)) (node (lf 123159329751184) (lf 1035947767908483136) (lf 123159329751184) (lf 123159329751184)) (node (lf 9372026984762097385646) (lf 8781415867995595816972) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 14027071633) (lf 1080963973643681803) (lf 14027071633) (lf 14027071633)) (node (lf 8781505959783715651750) (lf 94563771973676) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8120901717) (lf 9371927890719907987540) (lf 8120901717) (lf 8120901717)) (node (lf 1121531563521802424) (lf 107762072190996) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10330573015638421454868) (lf 85766202163224) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 69823350956087) (lf 125351036977204) (lf 69823350956087) (lf 69823350956087)) (node (lf 53332287299617) (lf 9371999958209550696550) (lf 53332287299617) (lf 53332287299617)) (node (lf 3178785) (lf 7231844337501482516506) (lf 3178785) (lf 3178785))) (node (node (lf 87046201075363972919820304) (lf 1053958868151468056) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 5973352519) (lf 981884780365217846) (lf 5973352519) (lf 5973352519)) (node (lf 131407143297191) (lf 855785093397463048) (lf 131407143297191) (lf 131407143297191)) (node (lf 3408225) (lf 122056797306916) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1204357) (lf 3506539) (lf 12349423658) (lf 1204357)) (node (lf 11476983971) (lf 1144037459110920216) (lf 11476983971) (lf 11476983971)) (node (lf 1053955576127045770) (lf 1144014369366655030) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 131407411962027) (lf 7674755336560062316552) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 95118293082253) (lf 94563771711499) (lf 108864805060676) (lf 95118293082253)) (node (lf 8633859947400709554314) (lf 8486511165991677591580) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 46734814781461) (lf 1080992560946430016) (lf 46734814781461) (lf 46734814781461)) (node (lf 811091) (lf 122055186694156) (lf 811091) (lf 811091))) (node (node (lf 1220629) (lf 131948912050187) (lf 1220629) (lf 1220629)) (node (lf 12282388627) (lf 1116987273641639980) (lf 12282388627) (lf 12282388627)) (node (lf 12765570287405265141786) (lf 1026943867054456918) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3162371) (lf 87970996813846) (lf 3162371) (lf 3162371))) (node (node (lf 18143888187405) (lf 1035922479140667416) (lf 18143888187405) (lf 18143888187405)) (node (lf 5033730115) (lf 1035944469373550644) (lf 5033730115) (lf 5033730115)) (node (lf 1013430876934635680) (lf 5903588682303826657288) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3391797) (lf 90170691190816) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2483101701) (lf 3408249) (lf 8191327243009885143088) (lf 2483101701)) (node (lf 88255274414894044026257412) (lf 85766202359836) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 6376005711) (lf 5771984960) (lf 6376005711) (lf 6376005711)) (node (lf 62129856929895) (lf 6493929530858903093260) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1433739) (lf 5771788295) (lf 8781560015069509140550) (lf 1433739)) (node (lf 130304007577765) (lf 981879282806980652) (lf 130304007577765) (lf 130304007577765)) (node (lf 9003002017000365523092) (lf 139646433149004) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007269) (lf 7305631310497920057364) (lf 2007269) (lf 2007269))) (node (node (lf 954848892909928580) (lf 1053958870366240852) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015777091763) (lf 8634103141776224976940) (lf 105015777091763) (lf 105015777091763)) (node (lf 15101305045) (lf 8634085152666482901082) (lf 15101305045) (lf 15101305045)) (node (lf 3178765) (lf 936849887629803542) (lf 3178765) (lf 3178765))) (node (node (lf 2214846487) (lf 139646432870424) (lf 2214846487) (lf 2214846487)) (node (lf 55531042021443) (lf 1053962166686400564) (lf 55531042021443) (lf 55531042021443)) (node (lf 15772442787) (lf 7674512142180183867400) (lf 15772442787) (lf 15772442787)) (node (lf 3490121) (lf 7453376406470775062560) (lf 3490121) (lf 3490121)))) (node (node (node (lf 13221798021) (lf 9060122635) (lf 972886383511928902) (lf 13221798021)) (node (lf 10847144907794593103878) (lf 954848888547180572) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 16040714439) (lf 1117009263874179136) (lf 16040714439) (lf 16040714439)) (node (lf 140203907735727) (lf 7453205258689818394636) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 5435957257) (lf 136348502523956) (lf 118761215164496) (lf 5435957257)) (node (lf 7449468967) (lf 94563100786732) (lf 7449468967) (lf 7449468967)) (node (lf 5973401685) (lf 1144042956669141068) (lf 5973401685) (lf 5973401685)) (node (lf 17114783975) (lf 936849887495585812) (lf 17114783975) (lf 17114783975))) (node (node (lf 819742003734659206) (lf 1117015861950873696) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12752142506) (lf 1008906378532012084) (lf 12752142506) (lf 12752142506)) (node (lf 140202699612367) (lf 9150666047623862812768) (lf 140202699612367) (lf 140202699612367)) (node (lf 3277079) (lf 8191246163922941165590) (lf 3277079) (lf 3277079))) (node (node (lf 12819095703) (lf 5771984920) (lf 12819095703) (lf 12819095703)) (node (lf 6912860231) (lf 1080990361923141684) (lf 6912860231) (lf 6912860231)) (node (lf 1892455) (lf 7674566185375712411656) (lf 1892455) (lf 1892455)) (node (lf 3408215) (lf 972878685588357156) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1138699) (lf 126452897726488) (lf 8191237178713918963774) (lf 1138699)) (node (lf 12416589961) (lf 1116978477548535836) (lf 12416589961) (lf 12416589961)) (node (lf 131956429430928) (lf 1144034160575987776) (lf 131956429430928) (lf 131956429430928)) (node (lf 202317723713616) (lf 891813890684928012) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1812111379) (lf 116557292929088) (lf 1812111379) (lf 1812111379)) (node (lf 11215908654132681342992) (lf 1053936877918847020) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6510288921) (lf 9150611997831264501844) (lf 6510288921) (lf 6510288921)) (node (lf 16376496348) (lf 7674755343157132083220) (lf 16376496348) (lf 16376496348))) (node (node (lf 1269787) (lf 981870486713761816) (lf 1269787) (lf 1269787)) (node (lf 11732417495893667069982) (lf 136347495432244) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 12986944728738332016672) (lf 9150666053121420951658) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3195173) (lf 87971265249306) (lf 3195173) (lf 3195173))) (node (node (lf 1008894837821505680) (lf 119852807929880) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 5436383241) (lf 1053942375476887606) (lf 5436383241) (lf 5436383241)) (node (lf 1071983720075411622) (lf 936849886690279432) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3514795) (lf 7674701309857208188966) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335431) (lf 3408241) (lf 111062083518506) (lf 1335431)) (node (lf 15235113123) (lf 1117021358502264856) (lf 15235113123) (lf 15235113123)) (node (lf 44535388921925) (lf 9150593966940080570422) (lf 44535388921925) (lf 44535388921925)) (node (lf 1071986469458690218) (lf 114358336749576) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 774698310208405636) (lf 1080958476085461003) (lf 7969930296323065118788) (lf 774698310208405636)) (node (lf 3020251173) (lf 8486529180390187106332) (lf 3020251173) (lf 3020251173)) (node (lf 1531272257522401300) (lf 1144050653250650176) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2023669) (lf 828744804740546580) (lf 2023669) (lf 2023669))) (node (node (lf 29139004497941) (lf 139646432968715) (lf 29139004497941) (lf 29139004497941)) (node (lf 3557187605) (lf 8486484153190006341676) (lf 3557187605) (lf 3557187605)) (node (lf 122610245066955) (lf 1053967664244621398) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293443) (lf 7674584207470803320854) (lf 3293443) (lf 3293443))) (node (node (lf 86322065875085) (lf 100059182432280) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161584323) (lf 1144030862041055284) (lf 14161584323) (lf 14161584323)) (node (lf 6778806339) (lf 7231754255613330292744) (lf 6778806339) (lf 6778806339)) (node (lf 3408183) (lf 882806692772347936) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630618117) (lf 3506553) (lf 891817192172601406) (lf 4630618117)) (node (lf 125905692565667) (lf 981870486713958428) (lf 125905692565667) (lf 125905692565667)) (node (lf 7449731147) (lf 126450682921024) (lf 7449731147) (lf 7449731147)) (node (lf 69826572574823) (lf 7674521151578461880332) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1695879) (lf 123154362794036) (lf 8781587036667273412678) (lf 1695879)) (node (lf 1062946280693907620) (lf 1053936877918650412) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 48934106488855) (lf 1117012562409111628) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147495) (lf 87970862596116) (lf 8121147495) (lf 8121147495))) (node (node (lf 1237015) (lf 131948912230411) (lf 1237015) (lf 1237015)) (node (lf 135802505339063) (lf 8634112148975479734316) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332690034775) (lf 8855464095949909688410) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293453) (lf 1071957876451164182) (lf 3293453) (lf 3293453))) (node (node (lf 4228112411) (lf 5100797976) (lf 4228112411) (lf 4228112411)) (node (lf 55531042086981) (lf 1026943867054456884) (lf 55531042086981) (lf 55531042086981)) (node (lf 195719848542276) (lf 6493929528659879837704) (lf 195719848542276) (lf 195719848542276)) (node (lf 3375437) (lf 108862389141536) (lf 3375437) (lf 3375437)))) (node (node (node (lf 188423) (lf 9060122648) (lf 936859785516154954) (lf 188423)) (node (lf 12282355879) (lf 1026906483658850332) (lf 12282355879) (lf 12282355879)) (node (lf 6510223437) (lf 125351037157440) (lf 6510223437) (lf 6510223437)) (node (lf 140203773485263) (lf 7231862344203410636812) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 9731940489) (lf 100059853537287) (lf 130856782774366) (lf 9731940489)) (node (lf 12819243183) (lf 1008900880973955116) (lf 12819243183) (lf 12819243183)) (node (lf 66526963769431) (lf 981901273039814740) (lf 66526963769431) (lf 66526963769431)) (node (lf 206716307161176) (lf 1071957876316946452) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 18143619768329) (lf 1117018060974129252) (lf 18143619768329) (lf 18143619768329)) (node (lf 104465551409306) (lf 1080963973643681844) (lf 104465551409306) (lf 104465551409306)) (node (lf 1144037465621479582) (lf 8855473108646722584676) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3424537) (lf 111060741341206) (lf 3424537) (lf 3424537))) (node (node (lf 53328528793625) (lf 131948912148504) (lf 53328528793625) (lf 53328528793625)) (node (lf 113263053914246) (lf 1117021358502264884) (lf 113263053914246) (lf 113263053914246)) (node (lf 61029808136231) (lf 6493992579054663139336) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391835) (lf 7674728330355460833316) (lf 3391835) (lf 3391835)))) (node (node (node (lf 614411) (lf 85770967089180) (lf 108864402407486) (lf 614411)) (node (lf 101166211170440) (lf 8486457122796149047324) (lf 101166211170440) (lf 101166211170440)) (node (lf 6107619411) (lf 1080987063388209216) (lf 6107619411) (lf 6107619411)) (node (lf 132507192107217) (lf 12349177868) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 5570224147) (lf 9060401216) (lf 5570224147) (lf 5570224147)) (node (lf 16174686383) (lf 954857684774584364) (lf 16174686383) (lf 16174686383)) (node (lf 136354476007636) (lf 9371981933915436531796) (lf 136354476007636) (lf 136354476007636)) (node (lf 1720444884563640382) (lf 8781559987581718446100) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 120407194837147) (lf 1053928081825431576) (lf 120407194837147) (lf 120407194837147)) (node (lf 17114325175) (lf 119852807847988) (lf 17114325175) (lf 17114325175)) (node (lf 123710025212065) (lf 16442785800) (lf 123710025212065) (lf 123710025212065)) (node (lf 3211559) (lf 8191120065332397817882) (lf 3211559) (lf 3211559))) (node (node (lf 123156108116112) (lf 128649974693912) (lf 123156108116112) (lf 123156108116112)) (node (lf 1477229060987322376) (lf 954863182198439990) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 1925227) (lf 1071957875511640072) (lf 1925227) (lf 1925227)) (node (lf 3424613) (lf 107763280150566) (lf 3424613) (lf 3424613)))))) (node (node (node (node (node (lf 548869) (lf 3424615) (lf 111061815083046) (lf 548869)) (node (lf 2886000675) (lf 1035947767908483096) (lf 2886000675) (lf 2886000675)) (node (lf 58829979607107) (lf 9150539923744552026166) (lf 58829979607107) (lf 58829979607107)) (node (lf 1630361895557480490) (lf 7674728314962298044424) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1155085) (lf 85767007469579) (lf 8191327250706466537534) (lf 1155085)) (node (lf 90068884478223274941366282) (lf 1008892084881113116) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14295916739) (lf 1080989262411497536) (lf 14295916739) (lf 14295916739)) (node (lf 132507124990128) (lf 8191246158425383026700) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 14161191059) (lf 123151745286155) (lf 14161191059) (lf 14161191059)) (node (lf 1080961229026328720) (lf 9150539918246993887276) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1794139) (lf 9372026969911710318676) (lf 1794139) (lf 1794139)) (node (lf 140204310257855) (lf 122055723565076) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 14698111123) (lf 819749693805658136) (lf 14698111123) (lf 14698111123)) (node (lf 1144019320927797406) (lf 131948912148532) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 123709890961569) (lf 16443277380) (lf 123709890961569) (lf 123709890961569)) (node (lf 3244331) (lf 7674701303260138422298) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1335443) (lf 3359091) (lf 12349472816) (lf 1335443)) (node (lf 55528894341157) (lf 7822194192156302082076) (lf 55528894341157) (lf 55528894341157)) (node (lf 12248998395249496195084) (lf 9371972910223507357750) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 15906726117) (lf 7305577262904345001996) (lf 15906726117) (lf 15906726117))) (node (node (lf 81605370723245044590002182) (lf 4295393287) (lf 118760409858116) (lf 81605370723245044590002182)) (node (lf 3020201997) (lf 9371999917527620468764) (lf 3020201997) (lf 3020201997)) (node (lf 121510599237829) (lf 1144030862041055308) (lf 121510599237829) (lf 121510599237829)) (node (lf 2023635) (lf 7231817312605183361044) (lf 2023635) (lf 2023635))) (node (node (lf 46732801187861) (lf 128649974611979) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638307680279) (lf 8412724198492798189612) (lf 34638307680279) (lf 34638307680279)) (node (lf 999920078253867162) (lf 1080992560946430038) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3547567) (lf 6494019608349008805910) (lf 3547567) (lf 3547567))) (node (node (lf 720662262378037388) (lf 119852807651352) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14161633475) (lf 128649974693940) (lf 14161633475) (lf 14161633475)) (node (lf 15772459235) (lf 5682263782215928414216) (lf 15772459235) (lf 15772459235)) (node (lf 3547567) (lf 12349341728) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074084997) (lf 3359103) (lf 909834889216999492) (lf 11074084997)) (node (lf 1026915284114751620) (lf 1080949679992504348) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14027448519) (lf 116554004594752) (lf 14027448519) (lf 14027448519)) (node (lf 140203907735787) (lf 7305604284502109274124) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1187857) (lf 126450682724363) (lf 130855172161606) (lf 1187857)) (node (lf 3288719403) (lf 819749695282135084) (lf 3288719403) (lf 3288719403)) (node (lf 103367511432038939215151174) (lf 1144037459110920268) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8523800631) (lf 91269397528596) (lf 8523800631) (lf 8523800631))) (node (node (lf 84023517438318590189256710) (lf 1053962166686400523) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9076653868811560468630) (lf 9150666019036560490540) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 105784551419033653416149022) (lf 8486529217773582450784) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3293455) (lf 104463671476246) (lf 3293455) (lf 3293455))) (node (node (lf 10805829787) (lf 125351036977176) (lf 10805829787) (lf 10805829787)) (node (lf 125357547602052) (lf 1144037459110920244) (lf 125357547602052) (lf 125357547602052)) (node (lf 125909316706469) (lf 82472499068936) (lf 125909316706469) (lf 125909316706469)) (node (lf 3375445) (lf 8191327234213792120864) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1368199) (lf 9328656408) (lf 13960151120) (lf 1368199)) (node (lf 11879637157) (lf 1144000075715313692) (lf 11879637157) (lf 11879637157)) (node (lf 132506252353743) (lf 139646433148992) (lf 132506252353743) (lf 132506252353743)) (node (lf 9372026984762366017710) (lf 7674611223571009454092) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 11879456905) (lf 1008906381149601846) (lf 11879456905) (lf 11879456905)) (node (lf 12819226791) (lf 1116987273641459756) (lf 12819226791) (lf 12819226791)) (node (lf 6510288981) (lf 8265123246295321624660) (lf 6510288981) (lf 6510288981)) (node (lf 136905708437720) (lf 7674728321559367811092) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 48929945329673) (lf 774704900767711256) (lf 48929945329673) (lf 48929945329673)) (node (lf 434205) (lf 5771886644) (lf 434205) (lf 434205)) (node (lf 53332690018385) (lf 9371999957110039068772) (lf 53332690018385) (lf 53332690018385)) (node (lf 3277083) (lf 122055857782806) (lf 3277083) (lf 3277083))) (node (node (lf 53330676293657) (lf 1008922871206674456) (lf 53330676293657) (lf 53330676293657)) (node (lf 5436399685) (lf 100060658925622) (lf 5436399685) (lf 5436399685)) (node (lf 131407143526599) (lf 93467615510536) (lf 131407143526599) (lf 131407143526599)) (node (lf 3318163) (lf 7674755351953225105444) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391851) (lf 122056931524646) (lf 77978150488493595035746308)) (node (lf 11476967587) (lf 1053965465221333016) (lf 11476967587) (lf 11476967587)) (node (lf 129207314800843) (lf 1035927976699150390) (lf 129207314800843) (lf 129207314800843)) (node (lf 131407546245291) (lf 7969885227341442498568) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 81000833945388945089052676) (lf 94562295316487) (lf 7674737355146901635140) (lf 81000833945388945089052676)) (node (lf 15772000427) (lf 9150566931048665137180) (lf 15772000427) (lf 15772000427)) (node (lf 981901281160872082) (lf 1080990361923141696) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 974947) (lf 111060070252556) (lf 974947) (lf 974947))) (node (node (lf 12013756563) (lf 126450682822667) (lf 12013756563) (lf 12013756563)) (node (lf 11289650596080848748562) (lf 1026915279752052780) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 1558297154224275482) (lf 1053962166686400598) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 140204243140798) (lf 7674566193072293806102) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 18143888236557) (lf 94563771711512) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362477601) (lf 981901273039798324) (lf 4362477601) (lf 4362477601)) (node (lf 1013431976714764448) (lf 16443441240) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3244337) (lf 114359544709146) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1089541) (lf 3506547) (lf 108863462883376) (lf 1089541)) (node (lf 10773348927599370608674) (lf 9150359765465805717532) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1695823) (lf 9372026953419035902006) (lf 1695823) (lf 1695823)) (node (lf 15906676909) (lf 5903633720499123699724) (lf 15906676909) (lf 15906676909))) (node (node (lf 1433745) (lf 9328754740) (lf 7674755370644922777670) (lf 1433745)) (node (lf 95119232770189) (lf 94563100688428) (lf 95119232770189) (lf 95119232770189)) (node (lf 9003002018649834406084) (lf 128649974693964) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1728691) (lf 6493974571253223391252) (lf 1728691) (lf 1728691))) (node (node (lf 117108525670547) (lf 116557292945492) (lf 117108525670547) (lf 117108525670547)) (node (lf 11437512784544503578646) (lf 9150593961442522431532) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101305051) (lf 1144046255204073558) (lf 15101305051) (lf 15101305051)) (node (lf 3227913) (lf 882806692101259286) (lf 3227913) (lf 3227913))) (node (node (lf 990879889489035404) (lf 128649974415384) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 5704818755) (lf 1008926169741606964) (lf 5704818755) (lf 5704818755)) (node (lf 15504007363) (lf 7231790284410349322248) (lf 15504007363) (lf 15504007363)) (node (lf 3408201) (lf 7674728328156437577760) (lf 3408201) (lf 3408201)))) (node (node (node (lf 13221601413) (lf 3473791) (lf 13154844740) (lf 13221601413)) (node (lf 56628540137507) (lf 7822239228152575868956) (lf 56628540137507) (lf 56628540137507)) (node (lf 14966972619) (lf 1035944469373550656) (lf 14966972619) (lf 14966972619)) (node (lf 132507192058063) (lf 6272613637970259607564) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 5435957261) (lf 128652189450292) (lf 122059347443786) (lf 5435957261)) (node (lf 3154468903) (lf 8633895976193365557292) (lf 3154468903) (lf 3154468903)) (node (lf 103367511432038389123694614) (lf 1144039658134208588) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17114800375) (lf 96766955749396) (lf 17114800375) (lf 17114800375))) (node (node (lf 86871553228934) (lf 1035951068658057312) (lf 86871553228934) (lf 86871553228934)) (node (lf 12819259547) (lf 954863182198259764) (lf 12819259547) (lf 12819259547)) (node (lf 123710025195679) (lf 9371981940512506298464) (lf 123710025195679) (lf 123710025195679)) (node (lf 3227925) (lf 107762206408726) (lf 3227925) (lf 3227925))) (node (node (lf 10671579287) (lf 136347495432216) (lf 10671579287) (lf 10671579287)) (node (lf 1630279) (lf 1117018059967332404) (lf 1630279) (lf 1630279)) (node (lf 1099004218327990436) (lf 828750301493461000) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3490133) (lf 7231889378995314442276) (lf 3490133) (lf 3490133)))) (node (node (node (lf 9739988966106397196292) (lf 119855827861528) (lf 14899675230) (lf 9739988966106397196292)) (node (lf 12416589989) (lf 1026906483658948636) (lf 12416589989) (lf 12416589989)) (node (lf 131955422773392) (lf 1053962166686400576) (lf 131955422773392) (lf 131955422773392)) (node (lf 9372022478413690945710) (lf 7453277316283856453644) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14027202705) (lf 5100797959) (lf 14027202705) (lf 14027202705)) (node (lf 1450033) (lf 981879282807177260) (lf 1450033) (lf 1450033)) (node (lf 5973385241) (lf 8412724220483030745172) (lf 5973385241) (lf 5973385241)) (node (lf 136905573990584) (lf 7674737328758622568468) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 10330573011789929414664) (lf 85767007469592) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 69823350956079) (lf 126450682822708) (lf 69823350956079) (lf 69823350956079)) (node (lf 1585320401457315920) (lf 9150666050922397696102) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3211553) (lf 7305631313796454940698) (lf 3211553) (lf 3211553))) (node (node (lf 123705863954589) (lf 1080980466318344216) (lf 123705863954589) (lf 123705863954589)) (node (lf 5436399625) (lf 1008906378532094006) (lf 5436399625) (lf 5436399625)) (node (lf 135805189808295) (lf 882806691161735176) (lf 135805189808295) (lf 135805189808295)) (node (lf 3440993) (lf 936849888703545382) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 8781505956480817807402) (lf 1335429)) (node (lf 12013854883) (lf 1144039658134208536) (lf 12013854883) (lf 12013854883)) (node (lf 1053962173398212746) (lf 9150566945342316298294) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 131407411765419) (lf 111059801817096) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 95118293049477) (lf 1026915279751708683) (lf 7969903274725300846660) (lf 95118293049477)) (node (lf 1417261) (lf 8634085118581622439964) (lf 1417261) (lf 1417261)) (node (lf 1531272257522516036) (lf 1117021358502264896) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 811059) (lf 8781650055176219508748) (lf 811059) (lf 811059))) (node (node (lf 29138736029715) (lf 136347495432203) (lf 29138736029715) (lf 29138736029715)) (node (lf 1466531) (lf 1144008871808516140) (lf 1466531) (lf 1466531)) (node (lf 122610379350219) (lf 1035951066443415638) (lf 122610379350219) (lf 122610379350219)) (node (lf 3195139) (lf 6272631657866327261206) (lf 3195139) (lf 3195139))) (node (node (lf 88521223397525) (lf 1053936877918584856) (lf 88521223397525) (lf 88521223397525)) (node (lf 5033746499) (lf 1053958868151468084) (lf 5033746499) (lf 5033746499)) (node (lf 1859683) (lf 6051162634893771505672) (lf 1859683) (lf 1859683)) (node (lf 3473717) (lf 828753601639006240) (lf 3473717) (lf 3473717)))) (node (node (node (lf 4630585349) (lf 3424633) (lf 118759067680816) (lf 4630585349)) (node (lf 10773348927599370608644) (lf 85767007666204) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 7449747535) (lf 119852807848000) (lf 7449747535) (lf 7449747535)) (node (lf 69826572574827) (lf 828744804203675660) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1695883) (lf 5771788299) (lf 7969930297422576746566) (lf 1695883)) (node (lf 130304007577741) (lf 1008900880973856812) (lf 130304007577741) (lf 130304007577741)) (node (lf 9003002018649834291348) (lf 1008926169741606988) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2007253) (lf 7674566191972782178324) (lf 2007253) (lf 2007253))) (node (node (lf 116558702747794) (lf 1144030862041055239) (lf 116558702747794) (lf 116558702747794)) (node (lf 101717107957911) (lf 8855464070661142249516) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101304989) (lf 9150593986731289870426) (lf 15101304989) (lf 15101304989)) (node (lf 3195149) (lf 972878684648833046) (lf 3195149) (lf 3195149))) (node (node (lf 4228128799) (lf 100059853537304) (lf 4228128799) (lf 4228128799)) (node (lf 5704884293) (lf 1080983764853276724) (lf 5704884293) (lf 5704884293)) (node (lf 8634112179769926238370) (lf 7969660047360073564168) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3162443) (lf 7674737335355692335136) (lf 3162443) (lf 3162443)))) (node (node (node (lf 7231862348606289805445) (lf 9060401163) (lf 999907981276201030) (lf 7231862348606289805445)) (node (lf 10847144912193109417990) (lf 85767678853148) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 16040845519) (lf 1144030862041055296) (lf 16040845519) (lf 16040845519)) (node (lf 140203773485287) (lf 7674566187574735667212) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 3288604689) (lf 136347495333899) (lf 122059750096976) (lf 3288604689)) (node (lf 7449600047) (lf 954857684640202796) (lf 7449600047) (lf 7449600047)) (node (lf 66526426882133) (lf 1117024657037197388) (lf 66526426882133) (lf 66526426882133)) (node (lf 17114783927) (lf 972878684514615316) (lf 17114783927) (lf 17114783927))) (node (node (lf 18143619768341) (lf 1144037459110920203) (lf 18143619768341) (lf 18143619768341)) (node (lf 12752142490) (lf 1026920777309929524) (lf 12752142490) (lf 12752142490)) (node (lf 140202699612319) (lf 9372026976508780085344) (lf 140202699612319) (lf 140202699612319)) (node (lf 3293463) (lf 108861718052886) (lf 3293463) (lf 3293463))) (node (node (lf 14966579351) (lf 123151745384472) (lf 14966579351) (lf 14966579351)) (node (lf 6912925767) (lf 1117019159478976564) (lf 6912925767) (lf 6912925767)) (node (lf 61029808365639) (lf 7969714090555602108424) (lf 61029808365639) (lf 61029808365639)) (node (lf 3424599) (lf 7674701308757696561188) (lf 3424599) (lf 3424599)))) (node (node (node (lf 106507) (lf 131950455947288) (lf 107764890763326) (lf 106507)) (node (lf 828759099600830600) (lf 1144000075715411996) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1728595) (lf 1026943867054456896) (lf 1728595) (lf 1728595)) (node (lf 202317723713584) (lf 909828289194442764) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 3422724115) (lf 116553870213131) (lf 3422724115) (lf 3422724115)) (node (lf 11216124826914795126800) (lf 1080958476085723180) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 66526963769369) (lf 8634112170965712289876) (lf 66526963769369) (lf 66526963769369)) (node (lf 2089087) (lf 7969903248337021779988) (lf 2089087) (lf 2089087))) (node (node (lf 10404098780955983101962) (lf 1008892084880637976) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 11732696719620923834398) (lf 139646432968756) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 1585320401054597152) (lf 9372063010803357253738) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3227941) (lf 7453223280784909303834) (lf 3227941) (lf 3227941))) (node (node (lf 123156108132508) (lf 123151745466392) (lf 123156108132508) (lf 123156108132508)) (node (lf 5973254153) (lf 1080963973643763766) (lf 5973254153) (lf 5973254153)) (node (lf 1108012517094375590) (lf 972878683709308936) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3539297) (lf 104464745218086) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1597575) (lf 3441009) (lf 8191291210914331230250) (lf 1597575)) (node (lf 8338730055520019054755) (lf 1144042956669141016) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535388921869) (lf 9371954895824997842998) (lf 44535388921869) (lf 44535388921869)) (node (lf 1071986469458493610) (lf 118756383326216) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 774704907479523466) (lf 1116987274648551468) (lf 8191291225207982391364) (lf 774704907479523466)) (node (lf 24741897609229) (lf 8634103132980131954716) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510599237843) (lf 1035944469373550668) (lf 121510599237843) (lf 121510599237843)) (node (lf 2007267) (lf 7231799298206673846292) (lf 2007267) (lf 2007267))) (node (node (lf 46731190542357) (lf 9060401228) (lf 46731190542357) (lf 46731190542357)) (node (lf 29140480991253) (lf 8634058105779951190060) (lf 29140480991253) (lf 29140480991253)) (node (lf 122610245066907) (lf 1117018059967332438) (lf 122610245066907) (lf 122610245066907)) (node (lf 3318163) (lf 90170020102166) (lf 3318163) (lf 3318163))) (node (node (lf 121506572230805) (lf 4295393304) (lf 121506572230805) (lf 121506572230805)) (node (lf 15235326147) (lf 119852807929908) (lf 15235326147) (lf 15235326147)) (node (lf 6778806307) (lf 7453115184498247565320) (lf 6778806307) (lf 6778806307)) (node (lf 3424567) (lf 891813892027105312) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630683653) (lf 3539321) (lf 936853188446388286) (lf 4630683653)) (node (lf 11611185285) (lf 1008892084880834588) (lf 11611185285) (lf 11611185285)) (node (lf 6375989319) (lf 128649974612032) (lf 6375989319) (lf 6375989319)) (node (lf 69826438324327) (lf 7969669056758351577100) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1433759) (lf 123151745187851) (lf 8191327255104513048646) (lf 1433759)) (node (lf 1062946280693907596) (lf 1080958476085526572) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 52232641470487) (lf 1144034160575987788) (lf 52232641470487) (lf 52232641470487)) (node (lf 8121147479) (lf 8781370836397368541204) (lf 8121147479) (lf 8121147479))) (node (node (lf 30238247673875) (lf 136348502523990) (lf 30238247673875) (lf 30238247673875)) (node (lf 101717107859607) (lf 8855473077860397006892) (lf 101717107859607) (lf 101717107859607)) (node (lf 69825498701915) (lf 8634112174264247173210) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162383) (lf 7305766419586253045782) (lf 3162383) (lf 3162383))) (node (node (lf 6375596059) (lf 116553870213144) (lf 6375596059) (lf 6375596059)) (node (lf 125908377182403) (lf 1035951066443415604) (lf 125908377182403) (lf 125908377182403)) (node (lf 195719848542244) (lf 828744803935240200) (lf 195719848542244) (lf 195719848542244)) (node (lf 3391821) (lf 7674755349754201849888) (lf 3391821) (lf 3391821)))) (node (node (node (lf 319495) (lf 9328558104) (lf 972888582535184458) (lf 319495)) (node (lf 15503581351) (lf 1035913683047809052) (lf 15503581351) (lf 15503581351)) (node (lf 7583965261) (lf 126450683002944) (lf 7583965261) (lf 7583965261)) (node (lf 140203773485231) (lf 90169349013516) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10805715085) (lf 100064618348598) (lf 10805715085) (lf 10805715085)) (node (lf 16040468655) (lf 1026915279751872556) (lf 16040468655) (lf 16040468655)) (node (lf 53332287348761) (lf 1008922871206690900) (lf 53332287348761) (lf 53332287348761)) (node (lf 25233924214) (lf 7453340371076686266388) (lf 25233924214) (lf 25233924214))) (node (node (lf 48930482233367) (lf 1144039658134208523) (lf 48930482233367) (lf 48930482233367)) (node (lf 532533) (lf 1116992771199516724) (lf 532533) (lf 532533)) (node (lf 9371954918371161129118) (lf 9150621013826612281444) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3490073) (lf 7969930271034297679894) (lf 3490073) (lf 3490073))) (node (node (lf 35736342732825) (lf 136347495530520) (lf 35736342732825) (lf 35736342732825)) (node (lf 1035941177349128326) (lf 1144042956669141044) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 65427854647335) (lf 90169080578056) (lf 65427854647335) (lf 65427854647335)) (node (lf 3440987) (lf 8191237164420267802660) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1155211) (lf 85765396856843) (lf 8781541996272953114686) (lf 1155211)) (node (lf 101166882275464) (lf 8634031075386093895708) (lf 101166882275464) (lf 101166882275464)) (node (lf 5839151171) (lf 1117015860944044096) (lf 5839151171) (lf 5839151171)) (node (lf 132507192107185) (lf 7453340366678639755276) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 3422773267) (lf 5771886603) (lf 3422773267) (lf 3422773267)) (node (lf 11879686289) (lf 8043735273822407524396) (lf 11879686289) (lf 11879686289)) (node (lf 15034163412) (lf 8855491114249139077204) (lf 15034163412) (lf 15034163412)) (node (lf 1720444884563509310) (lf 7969930269934786052116) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10537361555) (lf 1080949679992307736) (lf 10537361555) (lf 10537361555)) (node (lf 17114325167) (lf 123151745384500) (lf 17114325167) (lf 17114325167)) (node (lf 123710025179345) (lf 1103489670912180246) (lf 123710025179345) (lf 123710025179345)) (node (lf 3227943) (lf 7453277323980437848090) (lf 3227943) (lf 3227943))) (node (node (lf 1335331) (lf 131948912230424) (lf 1335331) (lf 1335331)) (node (lf 1477229061658411016) (lf 100061330112566) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 61030076604459) (lf 7674701293364533772296) (lf 61030076604459) (lf 61030076604459)) (node (lf 3457381) (lf 8781532975879558823974) (lf 3457381) (lf 3457381)))))))
set_option maxRecDepth 524288 in
private def p39076 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ffe41187fe8e3b212438e47e9909220323f3c84910051e963d287e8861f1f9c18748178fce20623bcc7e70ef11f9640b87e48ee7205c3b9471790861c5a3bac8430ee91a6e417869a8f2720b434d471d904e1a6a187c793061d003e38e800e8e371c6c00747198e32003a38bc717001d1c5638a800ea34b034402d91a48f73017c3dc51db8366476a8c9c1cb232544fe041913e85c3020c17046ed8d661bb2882c0692209444e07691128827021420940a180fe028204ec07f0139173635a85cca1f7019c87d4415810a105220cc085083109960338264852b020c14a44b18d6e12c20aac06502a9027e03f809e829f01940a745cb8d6a172a2e9c6b50ba5173e35a85ce8ba31ad42e844b78d6e12da259c6b7096512be35b84ae896b1adc25a46eb8d661baa878c08121e10626040818887c301a41f043e380d20f8a8f0c6d10dcd44761d0911ca3bf012488a50e980ce43a28eec77103d146968d2806ea3b701e407a818d02ed47662d9802ca3af04040a8c06502a11e2e069878aa3ab189434651d38392054e0328152813701fc04d51d18596035c1c682f480e7010c0318072a39f162c0fb51cd8b0e1bd21f2c06907c9472e2c091c9839a15828e3c629057d47163238710a38703b423747a38fce1e8a8e0c6a70e1d46fe2a08b0a8f771e943dd519f80ee0334152803b01191e0e007919f0f0546f6079815702890f2e01583caa213012488451bb85ca19ba3a2c4530bf5095602f8254814f1d1405351b981de1124062517185fa03123dcc2cf22e11eae3d588430f7146de04182d90189105e042841686070c0c062517f814e45fc0a3441b810a106a8dac06705b603128d9c22d06be0bd28d8c4490ac51cce19487328e931d24053473f8e7e029a8b9d17304a920a642288290d35461602d9184a35f1cbc3c75185806a01ba8bdc15d01a20b24399475780b62082399c05b0e661f9c3c18253001600148bd473380b61ccc3ab91848ea71d4c3b2517d801e029c8be87168f131f9c3c451ad85be19ba8d5c0c308e546a603281d7029d1eb63d287ac8e831d0405351a785be1a128d2d19103d1468e3978738a34311f429e850e850b01ec1424a7f8f121f9c39e49ed93da26bc5cb811f148927b64f6811d024a29fa4f6c9ed024e25f28cfc7e70e3945ae23d84f122d51c9639287ce88eb11d42b8519d8d761b7a8cdc84b0fbb21143ee4837907220da3a3c747014d46663ec87f510a11f2642287c8a32f1b142a086fe908f21244239164a32b112c062409981ba02620a6c06503aa0cec0a6519381ca07ca3bfc8310efd46463b8872f90621cba3c5c05f0f15052e02e80a722fe052a8c7c0ed0b1607ea3c5c03300dd1cde421873685ef1e2c17b518da1e61fe28c4c5bf22ef1a6c8bb87f88f0b01ec02f820723120a1c3be88430f09026603f80430131462e021804503591d0e3a180a6a313081c12a5187808a44528c2c06f000605123c6c08d05ea1cdc421878ca30702148c0c44501891d4e4188752a2ff1d4c41887428ea321043a8482180de029c410872a8ecf205c3b3477b8ef60bd23b1c8430ec51ea642087a8a2fb210c3a0476d8eda07aa3c0c0d703d2029c410876c8eab1d5440b8780a2f7051403791798ea22104395474d90861d328bbc849104d1c7e38f8782a2eb212c407c845101d45ce3c180a70e3e1d1a8b8c20704a545be17a878b814e1e2c410c8410e7d1c8e391882080e70374039516d8d761ca437e50f78d7643da3d0c64d0e191c9e27984632265086639387a0842f085c10c86b0a2d712648b4c7cf0dc21c96392883c8e531ca442351678d7a1b728b2c6bb0dfd458e41a8795908a1e52394c72910661b828b0c0ed03f1457e36483d7098d457606185608dd31acc37446e78d661b9a8adc6bb0dc145663e58498a2af1b1c37f51558fd615c23cdc8490f35454e2b791518f9221143f6514f88fa143a8a6c143065d20ae415869a8f9720e43e5514b8d9e1c323afc7250ebd45263e387db90921f6a390c7210f3e0cba8a3c69b0fbe20e44155145898e450e3e387d390921f4a8a0c35706b20c5c14a45b7804e00a42db513f843a0b9414a513d8d9a137c89dc14309910b861708294a2731a9434f84fb0dcd44de37d8675226b211c424881aa2671b742b78475906e20e43f7446b88d602c423a513189aa44be23c8496a25b005401483c484230844107835aa2570d5c1ad8083041e0b8c14a510d87424432894c085089a0e8420d477b8ef621043c55127815a02c42ad512587da384a1eec06907b9448e40b8754a24302dc05e802ca23f084410986b0a23b01a422683dca2371a1434682df2233115c0625117820e123a376c6d10dd9445607281fd80c601ca0fbc1fd015a07da377c6b30ddd444e2c1844908e544460758306a21f0b7c336510d810a1134209510b8b121bd2883c57b0de91576042839b220d0f7e223806907320f7a2acc55d01821562884c06301d201ca883c4450825441622383dca207100c30251018dbe16fc87fc8350ff721143fd50fd8806144a87dc5ed21d143e60838111035143de36f86fd21eb20cc879c849108d43c60888188a1df1b0437050ed890e122401650eb85e219ea874c21505c20992873c53d08fa143286fc4db08ba437a872c4e109e6316a871cc6509b631fa870c45f08c6331286fc3d707f5) (ReplayFast.packedGroup 6 0x20f4877535d8a7e143a725c195031a392a9adc7fd10994d66027809c8437086c10e86b0a6af1ac410e835aa6ab439c26e853d26a71f743f685708f5701ec1638746881710e41cb83d90f56102a9a8c0ef08e11d0e03e843b0e7d15b616981c50e8515a62b4856d1c354d3e07082ab01394d3636186fca69703ac9a4c1cb01894d1e0759345839a03129a1c45507c5211e4238832a6832d0c99fc361192d4cf623d850ea677170c99cd0ff0dbd4cb69968c72a66f2c1c99ac36118a94cce2cd85c0a6634c64062808106b5389620f841d1c494cbe628836116054cb61b08b22a65749cc30153298cee4c9e391883aa64b2d6c1af8bf4a6470d7c4ce4333a336143a195c32b0d260cca990c509081129fe14d8a7ea63f0fe41fa8f4ca62f056498b531d80a204e253fc08d14fe0a1290dc1bb2435468e8d1808ca637160c236531981060b8c062517f80ba45fa98bc0f303221d4e0dd81770ea6051a98ac05500594c4e2d793118db21ac2987c1cf0212055296dc44d25b54c36301930b86d60a0c1aa53098fc621443f088090c6e180434786faa60f0d3c3b75305856e038404e530386220d52980d2f90a824bfe3e392fda1e61bea97dc5990b7d4be623c84d309314bde3f387f8a5db11e497651898b32462297ac4d325e715048cb92f18ae24bbe3f98850a5db134c8cb849925d71f2c42652e98a6a1bd209dc535095d04de09d8015026d4b9e31b86fca5cb0b8c1c352e38a961052970c485095d4b7e27d92caa5bb189437a52db87420f9296cc62f0de94b5e2de92d58f7e20421e6c62b0d190f0e1e1801907994b4e1cd83c4a5a31b9c35285cca59f1f843e1842aa59b14fc2b852cb8a62121425852c98f921fec2de8695092d4b1e1de842aa58b11e43e48496a587121425a52c18d6a1bd295fc18303594af63db87eca5774a9c95752b986160db419752b78f96125a95ac6ab0b9a172c02a839d07894ace147835aa56313442c652af8c6e1812956c5a70c354aae35186f4a55314cc95052a78fd21ef2952c7c90a824a8e3f6856ea543060c293529f8a7e144294ec47b22b345643ef529b8c521bd294cc8350dc14a5e0f38576a52b16ac2d4802ca527121429252918d4e1492947c07d00f61812181c2fb06054a3634e86f4a517195432980c5250a4a262348590a50f1954062528583e207bc0625283902a1f1422f8428a5031a7c30d527f851e187293ec5a70b99243e1478354918f231c1af890ea4f71f0c3f05279841e0a5293bc07d00ee49c293ac07d00f64992939c837102149c62308428a4df1c1c1ab526da34249ae3ef9269906e1b82933c44908d20312932c59b0c0d498e23d8512a41301fc06f80c483d307a4904808ca4c3013c04d521d81da487292fc03900ba032c92f88190ea21cd292fc195011949762d6861aa4b714dc0d74fad9caa108c7d64dd3a4b6374c0648e54a4b703440658d9ea4b3010c04d525785be1a0492ac44b0cd1494e04085510a9a031400d8188a4a3147c878524f8b5a19aa1dac62707694936061846ea497442c0fb42338e9e1ddc38c8233025949260e581faa48f161437a51d98b6a4762922c5070ab5490e2248560a15f490c21a843f215d490e8648433216117ae2f385eb0d61490635b86f4a47f14e437a523d85ba0c1a91dc1cb03e51ee61d283a30d61051619480f30f721d540a25239908a0f120d2c1a50de948de3fe87df0a1948d6329870aa46711ec28652318e5610d439f522f87324412916c58303f548ae0eb8154a4531974385476d8ea21db2913c5a70b95489631292238c8e187a341c6830de94886061846ca43f03ac236846f0d06442a90ec58303f1486e07c81768edf0e1c188835a8ec71d8c3b781e8a43318b4160521785ba07648dc511983b2446290ac0e703f9484e336866b242316b4310520f8c920312906c14f00520f72905c1eb011e482639b876ea40f21141e4520588a60f9288cc2eb2231480e22983e2876b169c3104233876a08ca900c5ad0bed47fe3128620a3fb03a423651fb8202053a8c8d19103d547e61cc91f788a60f72143c03101920a1a891c14722461c6a8fac39907b947ce2e486f4a3e30e641e251ef80560f1a8f6c6b30de947ae19d91e983aa054a8f3c2b90de9479688f8246a3c71acc1a551bd808e07f28bdc10102a945e638482eb070d45ce3ec869aa24b1cbc03750e587320f1a871c0e301390a1e0468a7f050d21268bc806e908b0e7c1ce86b09087013415c809c90831fcc2b74839827214e40d54831819a00ec152878c905f03b4236482d876e125a3c6c0770f1920ae02f9172904f01140fe4823a1ca438a40cc1b52379204e0da917a8f0b0b3c3c2480d87f24492037c05b00dd05de03c817684a7017c129428780f60a1a0bcc07902f1023603b808c87b301841ec425780be095a0a3c05d028d052602e8148828b01740a2440980fa1022047c077011d201e2308424881701f420547fd907220aa3fac839100d1f5e41c87d68f6320e43d8479f90721e7a3aec8390eb91efe41c87fc8f6f21143df471990621c623bbc8310eed1d3e418874e8e7f210439f471590821c523d3c8410f6d1e663d387988ec31e9c3b047f38fea1fca3f1c7f50fc51f663fa87d88f9f1fd43e747c58fea1f123dac7f50f69202641188129007208c40447c390461f0a3d9c8230f65)) (q (ReplayFast.packedGroup 6 0x50a4105495581fa2174a128954a85302f4055806900c6007c008846d078a12aca159429284e3832a15c0bd015611b400f8011078a12ac0348063284e383aa14c06900c62032a13d0bb07f24302105c20b284550962708938a84701a4779420b817a02ac46f83ef07e23c147818f070afe11b2104c20b04121c72a0fc71d10654f5625e886a9b4f36dc1f68db481fb159407e45df8dc621e209fc5a50b9903f605e80ab1b4e11b4031893f1c3903ee16480590e821d1c9ea87170e3e177c2ed80fb01fa094c38e813f10661b7443c473385a61cca2fcc0bd01560fc486a90db0bf211ca6d3c93f1b4e507aa10c46d216d507e03493f92175369e49f80bd01560fac6d3846d2141369e1f8885d283e369c05e80ab127e11b486a541f927e02f4055846d1e0517e605e80b91b2615822fac5f90d4a17d2a0ec0b9015607eaa0dd06b07e241627cecf2f02ba3e72a0cd04f07d641627b7c0ab0022026a723ce471ede06447294e47832a06347234d958dc61c94898493f927e0fe46ca885d00d2140c86054179eb61b8aa09c6bb0df524fe42e941309e6136c49f541380d23654031895d1c1d4fb610093d49b2b21746ca4dc9803e004431583c69b4f12ac2824d9580c60fbc1f685031c3d364e36a93ec92bb217428148d58a621bd244fc89f11aa089c4ae4d919b2636a46c8818f1b4d364e6c98d95032237226c9c195031a364aa04c7f30ae14fdea058df0a7df018c6fd48df80c636e2430c34911f9217605c80ab10ba07ec430940927ee1ba4a0993f327de50540a1834911bd505603280631b8d504e034806507de3d5c0ae8fbca82318ac2e5540f8b3216f2a06c47922bd5006034940107de0fd4771540180d2018c6d883e71b5d05060328063280104fe0a0813f22f9502e1f783f52089502603480632186501e1f78e20a80b139c26a8938a7ff0dac1a353f7817a02e49fb524f8bee493c2fc53f78d9e1582430c86127fe4fdaa00ceb1280236b403280632807055c6df540180ca3ac40318dce9d633ac40ae81631d393ac675881591e19370e6e181571b694ffe05e80b90ac14ff63138414a7f7056479a53f7817202ac0fd885d00c64fdc9fc8e1aa7ef4fdc0ae8fcaa7f302ac05e846ca7ef01947b34df99bf23ce40ac8ed8a7eb403c86185dd21b94fa697e87ea921b1bfc420c84110a123f636986e890c3218442e48e78a66060c0d44861a7ea21849ef834911be239c0f386cf017a02ac034806500c624e40a18dc31b8211cc1eb93ed129d239e9ef834927ea237c43088e7121a01a4032806311fa050c9f448e7a7be1b3c1a493f511be4fb405e80ab00ca23f423981431ec5237e47381e711bd4fd643080b9015607ec9f9c0631bb121969eb913c90bb21941af885ca7e305740b18ea090c302ac36793df069202f42368860a7df24e40f388fca7db01a4033864d0bf1218605c80ab03f601a4033806521ae402c85d8f631f8a05744308875065217e43849084a7d74f941e453e987ae37029f3c5330de921d643a83d710d54f96034806727c716942fb53e187d641229efc6cf0dd14f769d992a2a7b71b248b9915ea7b311e48af856f27af1f4c3f546198c2e18642f853d5859220aa9e9c31106ad073e0e7814ea7a30b5412a53cf8a7212ba9e6c019003e009401590ed09654f2e22a83e4a79319642d685f094ff0e6c20941778dae1c32046c29b011a05dc001800b14fd02363b487670f121cec1428005011929fe1638a7ea78f0ea43585103815602a41cd80530059348e02983c69a23114430983a90829304635f86c10d7230446918d110a9a0df43874d238d7e1b04608837d1a45349e94291629a471afc34886b90d821af46918c110e1a18cc32b83111a4e0d541ab828302ea32c487e9103278b20243f053c3829e0d1a53dd3c3278a25e40928a7aa78b047409389e8a78726ac520811f17253d6e41a87fb0b7938fe27281431c7e3d7c20f8f5aa7831b3c37353bf8c9a4ef636a870a8dd71b4c1a486ea8f330eec24e87cd0fa21ffc3cc85c10d2e0c8a9ddc3bb2773166c2de51638a6e16423cbc3b90b791a4e34987ff0b7e1a3c34b86df22c60c8a349c79710760c8c34986dea76b14fc9da86950d224ede30091750df54ed629f930927514ece27393b187764b229d7c6f3035606a4025809ca75b16642de842527571f1440052d38b9a172c02a92d2a5af166c96b8600a75314fc28653a78c6a168430053a5809e0282908c085010648429d1c2ef0ced4e863df881ea73f0454191539d8fa613229cdc11f26dd1e8636a87a0a733045424c539788be19d29cac085010214cc2944e39a72a38f420e8e38a72b107c2108f4aa7271b443745391872e45f29c7c0b70166021404086a70d9e1584296538da1e61bf2911c62524454e2e1de93898d364e1e3e78496a70b18cc37e53838c8a1a1a9bcc52f26f14e063609100a6ff1bcc15f537d887a190632088170e8d4dee2cd85bea6f30214040854d0a514dde2018600a6eb100c286537388f612629b8c085010214c49b4514d8d9a45329b7c47909b212629b6c6cd0286136408f84c9228612629b5c4030c0d20e603f80210026020441c81a6a6d3121429553678de606aa2b9c8510fe615ca9b2c62d057d4d8e3ff85bca44702140419222a6c31b049b047218e4221329b0c32f107f1b8410c883ea6bf) (q (ReplayFast.packedGroup 6 0x70c3a147338006255407d8daf017604ac0ac8853283a16040ac806900ce016480290bb205e430c16480d50f16070c918473181f6255403490b91b5e1d22392c58b08d902ee05d87250e6102ee03487331b5e02ec3a4d09507ea42ea05dc0bb0156007c0088dc9060e18bc1e3473380d2510ca13473180d2045405e80ab003e00443989427217211b41e283c70b1212c4355826f0b991cc68e6941c8e4b01a46c540fd83821cca07dc0fb00d23ef207dc0fb0172255407e800301a200cc392812a8173159405c412b80d201947ab40fb81fa03ec4aa800300ca01a47a881b501e6058c068803310de01bc398872d0aca1d34095849109fd1c960da8730872706d4068873081f70e4c0da806500d206e47aa8d8112aa000c0b1811527f215ec07e80fb035e21621c9c0bd015611b44aa800302c603440198393224a1dc21c9c56512aa000c0b180d103d603f6034800301fa065474440fd83163dba05cc56b127d00f6095874f0ec9002e00f80110a6a0f12001c0bd0156002c2368725000601a40318e130037382c1f38e1c8017000c39280b900d2018c0058e1300c6382c031801b0b16376200dc3e71c29002e00180631bf6000c03480631c2602e4001803d0e4a006c07e853b03b6164400580fb817a02aca16846e8017000c031800b1b45006e00d80110b0a14d429b813500c650046da403d80c6006c00886b7027235ea01bd3270ce9002e00180b900c6006c008800b09f604e46dc400b8e4a000c0318e0b019601dc07e80b9000636c40dc9415098610fc268806300b20e4c01e803704de37ac164874901f61eb4005403787ce02f4055806700c635f46dc8e1d04f600dc341846e9b63000c03380631bc524e619488128e6305748c8806e806f006c00884a9026a14dc28240038006508c49c803707ea000c05c80fd00d2019400d80111eae42ec0e193f91b5e15947de80d102ba01bc398877303d6062c0994daf8b164fe26d3c62b1b1316942e549398e4a000c0349094925f20ec37148df898621aa001c3ef07d603f421f8725017202f4055806700ca01648508d871e9e3ff4236846f0386130c2c585851f66057442980030d0640b2392c0b901fa02f40558065003e004439283c50956237c1f78ea51e06130c236858b10d6057475e48df803e00441e284ab11bd052e253943880170f64005824f0295215e6e486f48e4b01a43928ef28f4b080412947598332026a392d4210171152631e85e0841718f41b6934c83eb4fe42c2942483471d643d285488173082c00f801b002202e429b8535078a07d409a81a28ad31afc37045678e4a125a0fac01b002204d4034806303ea36c41fb8ee283eb0fc41f48dae81734fe405c41a380d2018c6db8ef107d63ba205cc20b01fa01a400f80111b4e159c05c921f0ad2068c85b83f5213e42420d1c06900ca50141fb83f9211e3d4425684bb125d02e605c80ab034607d22b3c01b002214dc29a8134841703f41058857243e01a4031853b00ca38347078dc10ace12ec2c6893890af511ca1d420b80ca50cc6c483f11eca03f4105943327f236241f583f11f7236148539037287e215c885815d1f913ee603394251ff5362603480651eae50cc9fc8069287a05840ae8d891f72510c885543d81fa50f403490c0a88750fc85c4857887e01640e184c310ae000e06982c90e7e45fc395800300dd50f625d886aa867018c70f9433287e50cca1cd4290de95096a1494428417018c1058db90416508c1f88f049b4f01a46d394251de20fe4777542587e20fbc77f4da780d2018c6d38db0a43f018ca2394388417082c07e50b9a12a0fdc860420ba172082a7dbc3eb07e2429a105c53b0416163c6e8d3f910dd15a629d806900ca018c6e88e0f0ad2370425d893890df01a4031886f101a3edca1d8e0c9f6f0fc470e486fa85e5114a1d420b817a02e405581fb243e163207ec20b01fa21bc7db943d07de0fac1f89449284a42942bd909ca8933edca1e886f2891512e103882aa8930fac1f88d852892511a6c2d4291b0951261f883eb0dea50fc853544787e251161f790d4a87b21bc7db8069284e21bc03490c11f6e0fdc07e943d0af601a484a8d8b288750fc37a54418e664012a1fc0bd01563724237543d80d2430aa1dc069284d3ede437806900c63edc70980632873387c03183ed1c3950de423919c9f6f03f44378fb7285e50cca149435815602f42378dc9220d50ce03480632863384c1f48e0aa85f018c70f542d8022438ca15c62d0de950a600f80110d6e1ad41e45425803e004484fc4ad07893ede0318e2090df03f4031886f1f6e15fc7104fb7841621bc7db909f07ce018c70594218956253a85cc01b00221adc09c509f90de38560318e1c9b4338542108da0a003060c9e94fb790de255603180691c2521be26880fd041601a4033806512aa0fd41f5909f09f6508485c90011ea216047db80d102ba06d443c886b0d7e1b7441990f30fa6131c23e886f0a9a21ec39986fea84301a42bf90c292ab082c07e89550afe427c25590a100d20fbc84a509f8036004409c495da13e162c7d8495592aa12ac8554955a156253e00f8011078917e68c8918481fb2574a1080fd12aa0fbca1285f9129d255603189551c3d50961eb8938a84325740348063284225547075421a84a02f4055806912aa42441fa9420a84b) (ReplayFast.packedGroup 6 0x46465ea863f17c5220e1b3835f110545f61af836714c145e6172866a9153000c062487d90fa0d8c454408d859602323c6c0cd0f1915263618548a27f0ee49d6456d80be15b2892c6c5260142e60e99252828b07040a250a581d2209a3c5c4590f1508ce31482329f6f3edc85c509f8c6e4ed27fdc2dd26953fbe23c936c8ea703e43a94d818a66360246fc53111bd199e0e986668acf074c2b34fb98392053a0e7c109039d3e8e1b691569edf07648bc4f5b839a48727a6c62b24f9206602e88189e6b189c95648cd83a6494244bc615227d21ee316862510aa21ec058809f013a35fc00c841890f718b43128855082e10546bf80190141215644b8db50139181630288cd10aa1894314887a9de301341234ee3882e10542428e15873612d26e8c417082a0e9c9504dbf84ea1a2a6dac017003236c614a80c3082936be379870b0e221a9c1a885269b0b1a542894d81830614a26bfc6f3113b060c29386af06b5225e05780b1052a00ac20a4855919a2154302486f88ae0b94062485586ca35fc437807d00ee360444e862b10aa225a6c0c86f00fa01dc317862d10aa256a6bfc9610c5a226a6bdc4610add233630288cd0c5225561af836511212336466835f1225253e03e893b21ce251a49fc6dd106e1f02466c35f06ca23343178890923f20dc36f48cd86be21bc03e807700f62334941860691bf060c39f48cd8b36242a45fc6e90be617c422991f504d2173a43dc36511390d0e188834290eb04949b7486f86be23c2302c87511a21814437888d05e222aa437c07d00ee18bc314886e90f31b1437d4877a4d6439a43ac07d00ee21d2302c07d00ee181446888758c4a18ac437c8cd115a230c42ad275102a1f141dc842a8c0b215403a807d00ee01ec43b88cd10de231c43a8605255e49d4303863311b6230c2cb86d5277a18bc2f985f10e1a097c170845303b2031480880e11cd521d643788c710ee233403c807d102a203c3f1881d0cee18cc31b88db277a14ec28888b90a9a22fc43a88ac90df21dc466807d0c6a21bc9d348778c5222341b088aa90eb118493b867b0f8a2092438c6a70dcd21be407881d0ced21ae35685f690d3169c31385cc90b319ec99386e290af038c04f4853877a4cca424c36706d22b02406c53509611eb636486bf0d8a35ca3d5c0ef01d6164a3c5c3ef0e911e263c48e1d101a387a3c4d447284d1d367418e0b0e5b00c4396425384020b4c129474381ba496239fc4850a4d1cce35888450e6316c401640b98d7602e2170c21505c11cb606491a300dd199e22785210abd199629b942a8bbf07541c3420d841a09921e8c6650186199a119c28f057907d63ba877c829701e407c81bb22f9050601f823281f7136426f84e519e102ee02481fc80d31af42cc8f5b0dbd0196a0f86de803717749e840038036000c05d8065282a0fc41f58f4d07de03ec7af401b8036000c05d806907de019405e80ab08da3d8a00dc0030176006c03483eb0282161403286f5287e3d3a0a0c065285235fa034c0032829006e00194150176000c032800b87de3d8a001c0bb00360fac1f7800b214205046d780030036056405d814103ea000c00d815901760fac019800b028203cc2bf83d11f65006e00180bb0282002c0a5815700c6006c22c80688297050405d814b03eb1cc4281414b8016050405d8063003621ac2bf84c31c41016623d84968017002c0a08003029601640ac806980c638746d78dd880b3050405d806900b213ec398405980b2050403486e50176007c008872c80d3052c005814109a201a443885df03ea20f20a5c14102961594281814b0aca000c0ab80bb0e63237c42e472da7d621d20a5c00302ae21c4034c14109a202ec0348067003e00441e283c709f621ac43a8879098613142fa93e50c661b5443d80b98e521bea005d4290006052c0ab80b910e2002c434845f10ae21da0a5c0bb07de05040a594290156018c00f8011078a0f1c25386f50c5e02746d1414b81760fbc0a0814b0e5a4fcc2c083ef00c6385ca03841f0986247a396d41d07de4fca0a5c72d0282052c4a7472d817a007c00893fd078d1c7e38f82548e4b06bc0c445678a4206221e9c2850f121eaa0f4c0cb03d10f4606880fb109204ac85540fba85203ea1cbc47b0acd092e24786b0828302ec90f814101760fac1f890a701763744001814102b2237c12583f107d63614a1a424b81760fc41f58d8501f642920fac7f30aed0506001942f0176056c9ea40598006018c02c814103ea05640ad8df683eb050405d806500c636fc1f88f368283000c08a80590282018c05d806503ea36fc1f78daf27f507d602c800302b24fba02cc05927dd03eea1f80bd015611b400586f480b302ec05e80ab00d20fbc02c80d12836419c3928fa680b3000c019806f01760fbc05e80ab00d25064a0d90670e4a1cac3a8872d000600cc05d83f1022a019c032805910a6092c0fa8fa51e6e3fc43a68819036a03cc82f8439072e03ea125c00300ca214c39587510e5a02ec1f7803300ce01647d18f351fde20640da80f3028e0f441e980fb81f61c5a095c1c30986051a07dc24b0e7d02ee034905901f625540018069017640bc399873101f6000c4aa812b02b2034c08a80bd015601a40338059284e1d3480290b305921e2c395931b0e86430a3a6c01f0022157496583c48e87)))) (q (q (ReplayFast.packedGroup 6 0x2ab2aa9c5410df555463798db11afd553e1b48a40aa930f5c2709548aa9b06141c091c10a4d5526aa486e0aa971f9c41955499076200c2f055478b321af4880554586161b2c38e5543860a1a32aa0c6bd16b154fe2d0863f283d469e8d3868ca35b46b434654478fe61f643e786c508f21504a23553d89fe1b9a291c5230d6154ee05f81f2aa732b9c1b28b74aa6f0d7c5205535860a0312a99c36515bd54c61b08b70aa5f0d8455c552d85ca0d52a95c1430fa254a63b0816ca2e30c148b855278d9e1c2aa92c3651445548e21593ab0b81548635e86deaa072ae455794d71575468e02680a0945f0d94517421da346087444e95032a2e0d94a8fc35f1445545e510836114692276299889caa170d9ca8553c7874e4f1aa87c13f0bea099c3455509aa0a1052a80c5a10c7e1802116c777045936d61b195009b6336c46da88552a1d08768d195092a2e0874a64951d86ca289aa8dc35f2a330d9456b421da34636c410e828308022de45cb8b930b364994a718810aa2f0d9c8d1950906d22ac2a8ac811102a1efc3e28853054e10aa515ca4506ca28aaa88c45101890d0e36c8342aa170da455e5509aa06468c6d8821d1b6a215414184012a165444a84951386ca2b8aa84c36515aa2b7ca848a22aa2328d4299950f830604e40d6550baa06468c6d8821d10aa0a0c1af84012a1654361b08abcaa170d8455c8aaf144254261de92650a66060c0d688110a4e04543e584770935541e29791ecaa0b11142288684aa07468c1b183672a030da45564db1804e00a46d8421d9b6a51e420a9121043a083ca7fc3c50ba153f6026809aa9f70c0415e54f996ea2dac5b68b6316de13a41de943d22cd53de1af8a3ea347468ca64830129eb0af415f868d047e038c04d54f38b7a43fc8ad54f18f9e1272a77c853275610aa980d2c92601468e8d18301284a10541d492d2a9db0d9c54154eb86be297aa74ca3706c62d8aa73c52f0de950962229424a9cb12340c38526a9c71efc3cb54e188ba44faa6fc6330d0d53762a08ba6a9b7111420a54d980d23232a6bc3bd00d153561be94d38dae1c3a8d1d4c924a2468c14194c90802220c1af836714ba294c93283bd102220543df87c510a610ac110808729215346180868ca88b352c2698d1ea3470a0ca64840124a2468c8f6852f1106496493288110f965114a68836316c651ac5b354d1946e28eca35c3bd225d468e20094c905064944a35888329a20d8c5b18b6d23462d9aa68ca37148228ec8d1c3bd24ca11e426b91a2a99f0c449895471a8e22f7aa66c3a1089a1052a65c6af06ad532629993fd83064ff2a63c3a926370e6c98d54c583121dbaa61c31106f60d52a60c35b297f0d540e88188a97b21fc1b188aaa9770d7c44254b989c21b72505c1e303be282aa5bc08521da12bc258839b025e00b2a5ac5430a1952cea36946a9c2b021401681331c2952c6180868aa5074a0c52e54af81820e1aa56c1e312f952ae29e8726a953150468554a78d7649a2a52c8110f7e4ee2a51c1030265451e6398c9118fe31945fc847b228d4a8e3ee92a2a94300a4a4fc019027152761af8c52a9370d7c635549986be322a644c35f1911525e1858322817b007c05e549586be3132a44c47b291145ae092916aa9270d7c639549186020b0aa47c6c706da1bf2a46c5431741522e0e58356a9131b8441a87c90fba1264931811502ea06b2a43c68f0db902f605e841aa8fb0df4a3e548581da06aaa41c7e310a21beaa40c3030d1151fe22c867480cb168435e8064a8fb1b5c389547b8f9e2002a3cc3a90736172a67fcb8f19fe2e5a935c6bb09d249aca24547794860d8c5b75475a8b64f469e8884ca8e716942f8547186da2d6a8a3d0e7061616848a3546f8d321262a36c36706be2992a35ca4906c62dd2a2ad45527f551a61b38aa499ff33fc5ce491f923e2042a33cbb9213e2f92a32c8350dc5514ea2993eaa8c70daca30c17506ad4a762d29458a2fb4a74a244883a2fa220aa2fc80f28bb207433a545b8d8618f437d4cff9732427c5c84cf799ee33faa2cc6d10be1515e13a82c2a8ab0d9c1af8a6299ef18f467b545386ce0d7c5334cf98c6e18fc67c54518a7e150466e544f824e04944c1531789864c5aa26c6370c7e2f52a24c47b2751511e24b84c707ce15baa22c4e709aa2e82a21c6cf2469452623d914924c550fe5da8bc117ba2f7c23d84e9275245268a48496a51b4a3491a4d178a86345aa1ed2c9106950ee093812512d950e629f9436a86b0df49e954338d520d5aa17d0f31f4550b61b18a3ea85315d4a13c7db0fd550962288688a84713a424e5421817e07ea67ec63519f9211e42386e0a83f0f5c2f0541d8b4218fc304541b8a8215c2a0cc20f0ba150568ad86dd0d7e2eb2a02c3bb226150063e7883d22b54ff629386a10de945b631b916c8e531ca48cb53fb948e0d8c5b953f9a32e2e9a9f9d2af0c6e4fbe404884f0df94fae525836316ed4f5612285d0a7a320dc8ce53b58a0216329d6c63d26994db60e380c4a69727041eb89c8a63709042e85301906a456a95bc2410ba54ab635d9100a5430904161528383c2271a93ec2e50d1549ce93992aea4b32db4929c36314814946918836706be2952918ca3906c62d92441ca4506c62dc243ec88310f9487e0f38968a43b0b9434351cd8d9e1c3a8d1d2b71021) (q (ReplayFast.packedGroup 6 0xd94a588ad6a5630d7c20d5093870e0d5248fc6bb123e54027e7c31106b9363699c93b890ef137443b441b823608745cd8d8d0836046c9df8b950b4208745c784012a4220d440792650c020a0c319870b0d522e3423e8b792a4220d43ee90fd02ea0d6a6c6c11b043a106c08d8b9d043a36349818b9b171e44a4200841708322de406180c108a20ea41cd9093172a4ac47e7854317194ac636c85f0a28f0ee4a795093aa02204492888370a6e4ac48b34d8d82362e6c10e8b8f08022e446c693bf21262e5220dc41b1725424ea9088350fba439c5c64d8d843a046c5c78b91173a14fc6c6862b2252100420b844508a2543c43d8b949b1b046c5c8821d171e2e7429f8401172621ec6c68b94a0eb0d845584d8d843a046c5c78b9d0a7e105c20c8b790186030422283a707363f3c188931308ba36327e7cb9d16ca2d3c1c3836d077241d243dd50122ea562a08dc21d0836046c10e8fcf10f53f8e1af8fdfaa622af27edc30b271521ee43d811b277e3f6c64b8c85187e0ef4a6c4fdb82364efc43d835f17962f745c294d717a521ee08d821d1fb6106c43d4fdb843a3f3ea2184169e370eec775d3bb16674e1c400487b843a21ec981811b082e106406180b1005600a400c955b013a0a545994ec588f6332623c8d12966748d435c86a9018210047758ec50de616341ad84d102ea06246648b329d8b3b1459c4eeba46a1aa49df84012a063bac379858d06b613440ba836116da2da472e8b629dd72bd4762c537251921ee43d821d083718ac20d4db595ea2ce61af83672a492bd66da951690f7046ca6a93bf043a100420b84190186030491a9443005600a435486b915ea547c379862d10f60a541ad817503122ce47628cc909d2135c1b28b0c9d8b0d7c8a34cc986ca332441a86dd15f2562472ec3bd229133263ee92632b3d2ce659984ed28892cce1b28b3929122c6a594c35f13112bd620b94f929620d84a81411b843a44a4a8f862d0c0a21ec31584170832030c060842f088a1144015802900320ea41cd8247052a568ca2c8139029e2bd4ac68b3316520eec08d8227163e265c58881250a863baa08dcec51f9e3f7c7ed8e5d1e363f747f1811b024a0b4406781c3098645fa594cd3b199234746ad83b716512cce5da8bcb17a62e9c1dd8b298a860f5c8494af5843a547c57a95a316520d94200821d2252547c379862d10f618ac20b80c30182111420c8029003200ac57a83a908a2568ca2c8b292ace163426882952b2e2c6ca0e8b329653105c20c844522520ea422894590c5a030c0158295080218b431586f30b1a1344ab18b28ab470874a8f86f315ea105c22293b4ab2f28ac09c81ad02ea0d94aba9149077a2cee1af8ad4966b0d7c5744b2997162f445618bbb077a565a57ad51f0c5a087420b84190c560ea4228912908022ca4a2c8b3b2b2a2cd457a83651656538459e4af586ca2bd259ac36516692cee10e951f08320ea420b845122522ca4a2c862d018600ac14a84011676558caba941d2b430d941af8ae0ab3f0d7c56d559d96fa2ebca708bb2aac755bca0e943f96de0d8455d4b3b88320ea420b845122525164316862b0802531420c83a9082e1144894945908022cec5a0c36516812ca610e951f0c5618b42008b292b1a563cab18bcb077650fa594c21d2a3e18b420b84510832030cab580c10de200ac14a83a9074e44a4594959ba99e0e1c1aa95998d5217c2acbc47b092e54543e692650ffe0a74429559597962f045c294e117a5564e0928498a83316aca0c5563aac656461b28b2aab1f2c7c1b28bb4ab1b2f7c1b28b44aac749ac1b28b42a98f531c20c4b4196622d04a708afaa83b11ec2d0863f0d865404a0e881110961ff4ab186fcaabb0d7c61c54c5978e2f445c594e117b14c0e222841695cf0d7c5734b298802563c59494932b1a5582594c4012b1e4c0caae83650d762ca4a0e8835233950762d0847b0fba203c4149263298a5072981d26b09d20d9435d8adb163a168431f86e1106a20cc40790f30c12523c37e828315960dac981558faade2adca24853f24d61f8c5eb88512b152ade55b8b6aab1b512429f87e310a2562c1af8c90ab1718fc36186faab130d945915587861656164149298ab070d9458c55818ff64eeaabfc3bd25910d0e1308342aafb166c8ad88350ff6203c2df829d24c955ee1b28b3096770d9459d557986ca2c92573c36515cd55de1b28adcaaeb0d7cab9c36515b555c61b08ac0956f0d8455b556f96d255b61b08ab4aad75594ab3c35f2acd55a63b79140aacf0d94574556595860d845bb556386d60c241aa556186be31faaafc35f18ed55761af8c68aab7087420b94b1888a1144a5854c58506531220dd4792a0a106a569cad3162e050c4cd555582ea0d62aa8c11f1369547e10e9505082d53160ba8dd186120d6a515c189298a0d6210ecdd1043a18b4aa88a2b2a3e18b4a8e551f86ce374610e862d2aa228ac6d7cab106d228e26bfc6f31afe37442288daeaa170d845ba5503aa062b02a77c28324c928ae10e862d2aa253bc515862d2a1553bea77836529de087431695512aaa0874316951eaab30494a78d4f1100155561b394eeaa9f0d9c51254ef843a18b4aa8862b08025554aa79559077a545493282a1053a53baa8ac3bd2a2955661b48a36aaaf0d845b15555843a18b4aa88a2106c6) (ReplayFast.packedGroup 6 0x16942f955a18a823162abdc40310f52c36586957aab0718ac8f64b0d961a560aac8c6a709421b9a586d591167e0d945968af108062c3243cc54310f156760ba90fcab2b150ca095329a6524672a82c63d0ce938562fb85f3168f11541ee4b3f8a722cd631592c0817b021405e844f0cce157c598c0bf03b24502569c5a52a0902f65a0811b080214e446f912916620d9405e8417083203042228451074e0ea41cd929d096a4e1c8bd8b3516922c9458b8ad315f614f42308f60966b2cd45858e1516392cd629f909f10f62cfa05ec365166a0d9459888df017a14e45a0811b168e2c8c59086bb0c6e1064577802b00321184a5b957789a200dc37055318e4619d25a3c8df017a14e4200909f168e1aec20c802b003252dc26886e1106a1f748738b129663237c5a0811b08020d9458c8b2d16622c36586951788fa150c984850caa27150c37d550f86ca0d7c56e5505a53a17dc22882e90cd553e623e94b4a9c31b4c18894c786aa0d5c170817b02fe4f0aa62c11503b606a2a58c175286952a6141946d86220df41aa53eb8752172a9aac5331b622272981c02d062e1cca946c3d70a9130663ef87d72279302e1cd84189673131c57ac7d70fbd046e042811b0d6e2ce405e8af5167244a41548401082e106422883a918163064a3682a918162ce420b93550c5a2f045da8419003200ac05e811b27d62f7c981928ca7d72dc435d853f110614e4a5b84d127d626ba60ccc1926a951b65ee94592b294d5660582a91fbd4c0e29c888298172ce420b94b1181530663168b39298d302e1548b4186be544a154c11b05522d0429a84fb0b1a11149818415090a0e6c09d4b4196720aa420b8419074e1114228841b2a0a18b41d4912928b24e1ca21840118322d049aa94c52b3a14fc43d943e96832d0460595a110f614fcaba4c0b981651b41af8c78a8db50641b69576983351b460c9499295221ec1af8c82a95314fca54546d97a22ef45e48e1517454d565e38b6b16aa4d545df4d4786da465a60ccd4d18ee351c60c935586da5062605cc1b2a62302a70ac54110f50aa608d86b7010a2ce405e82a915eb14d49818591082e106406180c1005600a400c83a70736385425a81970dea18b414a959f22821dbc354923485530aa459c840108324d549df8af517122f145eb821d29c22f3a9aacb3908320e6c1d483a7082e1144154912902361adc2008af517722f145f2853f10f62f5c6d394cf0be22f3c5af86a91756439c3f087e310122144932930b22ad2bd659c8419003200ac05e811b2b4a2bd26afc5a11abd4966ab88b7495eb0aa4a36491f8a8614fc68d42a99672046ca8784170832111401583a70736247c9df92350d520aa429a859129f212d40cb959f0c5a4a32154c419003200a40158417017a1adc20082a90b362bd429c94b70dea1344316943f22ce20d455b87fb0fba203c2df9265053a2ad48738ab295eb0304200818906b60a0c9329477102220dca9042a98d6e100415485390dea18ac4d58bbd17622db45d181e726a90aa61cd83a9005203040c48af50c5a0d6ca1282a90ba2496248fcb3908320e6c1d3802b082e111406080c302361adc04295172a1e2ce420c8019005602f408d86b7123e569629c8503296d50ce35d8b6f177e2ecc4d6853f27d7079caad491f88320ea41d38029082e114406080c3225210040c493eb123e50cca3b55a385c20d52accd5992b3f0d6c1ab82e3052955a641a87fb0f2d543e59c80bd02360d9c20b8419018611140158019074e0e6ca8792350d5255a429a859129f212d40cb835b251a18b414a5569a46a1ae420095690a7252dc94684d10c5a0d7cacdc6e1106a0d943ee8add15b6439c56c556988020d7c52d8a5910ee295aa87cb3908320e6c1d3802b082e111406080c302361adc042950f2a2f14d42c894f9096a065c37a862d052a55a2a87cb3908320ea41d380190056105c22880c101860d9c05e912902361adc200950f0b36567c29c94b709a20d7ca8b86bb123e4a642cd86b7101e4994141959b0ff61e5c61e5517aa2e1ae436086b106222feaa8bc6e1106a1feca8b559f80521adc0c4835f14ce247c52f9433a99e0e1ca1985f0aa1f2ce420c839b07520064015841708a211141b380bd2252046cacf8539296e13441af95a30c5a5694ad1839b07521004ad386bb0dc220d441e8837101e1fcca8083a90802543c6358c832b325112a87c62d2a1e30f4636853f2b5311742b755a78c5a172c64555a58b9631daad1c21d2a65567e20b8451088a44a4200835f14b629745338a590c56543c29f887b14bd565e1b28ae0a9f3030429a94f8ab13150c68a55638d5a0d52aadc4750dc121264248a48945f0d9c51755318d8a166c31f950107ae20443fa85e0aa4b43fc36e551f87723632a81c39b1a4553ce2d5823b0b992ce6a79811b11be2ce4a8155178f2e3112a81d4f30236237c57a54f9816211140f98590a7db035c9f654f382361adc31688d4a9b320443fa85e2a9af14c4242948980aa518e02884b4a88b14fc3ef884d253e5076a319164843b18aca3c411b82360874aad932ea83318fca8091752699106e3158684843b087420b841b288610641d484512252516408d84012962546c5c78b9d172a2e342a1887aa70f1acc18886d30d614ce6a0c8294a56311f457e441b843a046c20d92b1082e))) (q (ReplayFast.packedGroup 6 0x55947ef95f508065122a13c7cb00b20edcafa4cff817a2de45ce8b8f172e2e44201853f08ba33fcafe9426a4d749ac573560b835206b406f809cabfb05d431595fcac1311ec87e560788c2581631b8674a6734ce414a95e5802e00ac1e2526ba4d650d40ba95e506ca0d7ca878b4115aa2b6c2748403076e4522b01c37d29aa05dcb00c6530ab557fe024827aabfb410489585cca6231ad42d29310a4d75794ab3836506be543c5a08ad515b6100c935558b8a76562a9aec47b26b957a612185d2abcb02f4a8d532ba6561b7aae9cae724b156d662a835f173551f6a8d93e5a0ea2d92869c3651601419629f9136a0831ab42d5959ea04b13cc6254ff18272577a7a8c6bd17b133c66788bc509ce2e6a678c4f309da2e42598c0b3166122f6ae5835481f722f427384f313e203ec67248bd99e213b445e4cf199be13846784ad387ba17d249fc0810046567a45ec4d51a35171679b8ff11bee40947d28939208105ae9878155017e450205ec539127e560c0b583bf27ca0f0405e86b515a61b3c37a85c5278256449c384d1162e57a445e4ad382d614e449f958308d64f941e083bf017a1564af28ad32bc6118c42e90c921a6128425595c52ba62c5c3729064917b230445e95d2927f05ac29c93e5166a11ac1d680bd127e140c7a895fd08c6435249fcbaf17422dfc5e08bc51786100c35f84e108be24fc21253e58a72121446f81830a564f0e22795789ea313cca3e416ba7ca4f0c29c8b3508d6568c05e95b5090a4dc446f81830aae12bc25a853b0a5645ec26881150802533442a8709253a5804a1995ff08c215bc3f687ef0f6e203c3ae88070852021c0d581db2c0658140b58143174e4e9c5d2416b82d60fac7a85605935e4e9c4d6560396b64e9c5ac55ff96f626845a68b8308c6050caff560188d62e845bf8bc316aa26a45df814308be57fe1eb8f50ab6b4f9429c93c32b462cd405e95f92b6a4324af4d5fd2bea1184af5956f0a7a56bc2b784030fde1f5caf455fd97522e1c5db8bdb08061174ad752a3a34214f495155fb88061174a1355b588d614e45d78ba116fe2f045e18b551352100c0a1845f1eb256d40a8812f096957e620b95f3889e1144a9355b5890e122420c81511eb14f0e29c93c3090a56d29e1c0bd2be64f0aaf4cba7135e2d6caf4847d227957de20195f5aaae2abaaf9d5e1178a51f65d584df13654f0e29c93e5166a02f49e1947d156d57b62d086350c0551f6af68bdd17722f845c4947d175557b6af894332bda1c9aaf8c6c10d7e2d42af7c3611555509e2b794270a2157b6af5853d2add57ae559836116cd57a65da95b38a7a2e9a9f2c5392b664f92abdc44f0ac144a62fb85f104be19aa864c4f509b62692569d5e32af64324368912915a543265c38bb717b6100c86453e5817a14e49f295832bca578c2ac846b2bd2118c86b55e3abc62eec29e8bacaaf72ea45c38bb717b62f8c5ea853d2af557a65d48b87176e2f8c2a1845d21ad578e2a0853f173d00de22f8036a7cb14e4af193e4abcf2df429e8b7aa7cb14e49f295b4abcb2ebc5d08b7f17822f1c5e195178806545aaf1c6af2b694f9635593e50b9e05d489555e1abc2519e4d484e5174150ce55f836116e54f9623b80bd167e50cca3393e52bc313dcacdc4dd13494f9605e8b3f08ee50cca3390bd106a575435586a727ca173aa19cbaf17422dfc5e08bc7178650cc2018543261150ce5d78b7f21fa2f029f2d43327ca08ecacd5433a2ce50cc5ec55dfab560d5caeec1cb0351519e5f08bdd17722e242019466ab37090c87650bd8fba42f41b08b7116c643f45b450bd957a2abc87e8ab4817b14e405e90bd2b36121446f81830aaa55e429555db86ae0d6404195caabb31afca5555d78102020c1ac55d5815202cc0fd8838aba7572c01695d182fe567aad1d43502fe568aae7c4f909c227daad1d4352b4657360bd814eab970c5c18c802cab8b020403f81aca17b14e405e8b352a1e566c242937111be060c2ab84af0a7614aca1a94cd10aa3dbcae2846b253a0d7c1b28b4115aa2b9456c8ae108c20f5c31a90bcab8b1344a1a8b3506be571457395c98dc2571e36086bf17d5571641e87f306ca15bc56a846115c921568a08359015e21540fd81aaab8701342e755c18a7256d2adfc46321d5566e05e950f0a722cd4acd93c109a20d7c1b28b4115b62b54572947d15b156f64fe840313a9566e57380bd278614e459a950f06be566c26e84f7138156ae0d481ad01be07eaacdd5bd0d820d945a0959b2b562b6aadecbed17ce2fac5fb8bf528fb118c20195aea7871ad4188837d0dae50d41aa817b28fa0a5410d93c329a951f61be831106aa030c172855b28f956ee16c8294ab730b9438655a386220df436b95a3068d56de22b870ca787122435786a706fa50d41aa81d305c24f0a44bc355112e1ac2adac503095d02f629c80bd2b6712149b888df030614ac2278b310ac155e61cd8414968b18dca0940bd8ab202f258bc6b5062e16ac3584b0d8806427a05ec0bd161a55e45a2836509b62c5a5a2c365168a2bec201845d2b5e2c5aad8c2690dd156be29e92a321cd56b601b915aa61b168431f930d2699569e21292bd0add02f6aba8b0d017a2cfc1af83651682569c84f95ab88062b52aaac2832aa9569e57b840315ee14fc23590c988ba4322ad2c6d904c2) (q (ReplayFast.packedGroup 6 0x5a6629f854113e9568629f95a0a7df4fbcb4bc59b0c053fc638c96950d5e12147f85357a6ae567a6d8c533030636c429456958a66060c954852b166255ea7f8c53303063fc2b49cac325da2acab48c35f190d5a3e1dd8058ad1b0d9457247f78ec21fda9eec46327b9599618b834d2cc95a2e172914aad13452c22b91cc9fe33fc4acf5687802e009c09c568595ea1322b41c44f0ab55a066358361163559fe9e28600ab4f00ac2475533893651ec9dc47198e3244fe05e952e9fc70d7ca994719a93e3f8c05e87192b4e59c41af83b908ba0d84ab78ab1030614cc24288df227e57aaad3d67f2b4d4da629c818326d159fea8d83650a722b6c56a8183090a237c22e83b915b244fe295853b227d4af695e8424ab4f2d945b48b630a72121446f818308ba0ee4295853b16ce44fe20084db2b4d1c6638c967108ba0ee420184250f7a1f6c1b090e706be2aca38cd13f0e3159f626d92a2acf7100c212513f86ca2b544c4845d080613d4ad78ad88e331acc5b28b630a7211741dc84030dea44fc212863116de1f0c8f093bf0fe21c62a97d67b06be54bab3dd53316d9527e5a08fde9fc71244a4f8fe32cf3570c9354799824a089c3cc557386be2ad2935d57316d13f8e93596712c063f8a935d26b16822dc2935d26b2c060d9456a567790021ed41ff56758306577aa77c403077a01648a487cd02ea2024a77835aab870d7cab7549f830614ccae19663255214acacf85550aae0c6420a949f2b55599e1139666ace754645b2567186be57d2b37cad506ca2d8ab36c53d0ae1306623e8c188437567c1ad80270435306629e8c19234159ae3ed87f8843700ac247821aacd351ec2e15667877a214c40087cf092e11e4b184eeb877a3baab32d14b05ca0a52b31c017004e58aab2dc45f0849560e0d481ab27cb012c09c526bac062d8a820c6c903d311e49c440bd83d249ac05e93e483d307a49358ab6905b58540fd41e983d2596c935904109ce20b2820c1830a6602f4820482d8a66560c35a86f52cc614ecb328361155e2afc4168ab2accb2d8c5b98b67105b118423c856f0fda1f2441656638a66060c6bf8528acc30edc24e565f98c20d8458848f586c223d2936c6bf24d95976060846cacb702f49358ab72cb63f7a38cc4d10e31596e9f2965b2add22fe2d288beacb7580cafa56598c6614eca935657821a0542b10d6210add2196432856eacab1b54386565381da07ecb28c0c108e1593e57a90e6ac9b14f44ff564b889e105ab24c6372651591e2009262ac8b05d4b04564395f259061b08c42ac7f2c241b08c56ac7b203c879930cac772bec1b08c44ac73135427789f6ac6f136c27a89e2ac6b31241b08afeac67139c952d2a5226158c662c8361161558be27f86eeac5b105400c962b8272582ab14c53f2c4f0edc22e84e72c4b454c02c56238fbe1f2c02c5617827e585c37456218fe62092935c1e9017a49acb0fc4ff2781570e0c185332b855876379961bac16559602781aca67311f429e913ca4d702f4b0d85330306410693590411662559497286af063214ac227841500320e6c99c960aaacb060c0f48533017a41041889565270d586ea8781e9017a0d941af95672a362d0456d853f15aa100ca24909f10f61f7c5728ae10f9647846d384d1075a0162b0cc637291d585e02a85a5078a0e6413485f6a5cb0d6c9728356ac270bc433b4ff1802e009c7f855fd853e10aaae1c6af2acb1234acf80171fe14ce698e85cea4d30df4a7052598fce206a2b9c2d906a907a69349259017a07a40c195fd24d2410429996130ae64f9427493390a7650ccafa84610ade57ac3f684790f92126424b8115075a582cae181aca673060c29985270a521abc6bf93388ae7584c05e81e9030657f493485330d6a49ac29d86f52c2e076cab28fdf2bea50cc23085731689585e59893af2c2b02c42b05613a4d22adab08c6370d8e1bea393c6bb0e4d583e9e88b44a4d349a4573560d870e4502afec5331669508e2278414a6730d6c1ab82e3267149a60f481830a6602f459a950f2a3613a41af836515aa2b9456c84610d7e1b8493488350fde1f242bb94c525f14d7e1db9130a6ab02bc9d7526b830614cc9aa8528a2d314ec6c04787aa0a4c9c8b347198a7615ba142c2030e321e1c14250d38b4a173a6e8c2831ba133fe315813e964718ac2e941e983d202f46788cff1646434c5c48b9b17722f7423d95fca1a707a405e8cff164633c4869916916fa2d4c1db90ef106a1f248988b9ea2d357d423d83b72846016420187cf26be2d6a869c1e9017a33fc5918cf116f22e3c22e8b97080656bc5c64b2399e22dfc5aa8bc5172245a45d741e999fe062c869926b06ca07a45918b4315f2580e23d84032bf7139ca11c3b708ba57ea0f4c35f06ca13a4b018aef15961b041db845d0dc220d441e87b70f921fcc21694230ade15dc01c8125037207a2b01c4e906be0d9456a916908f62b3cafec3b708ba100cafdc497084a509e3e187cca4d70d945978af1159a2c642769169876e1b048b450d3817a434c1b28b0315fe2bac583840309e61174ad78afca2d345a402c471b8ece1c6a85ec3b700b133fe93580bd19e233fca1a817502f6580ca6a853b284e2adcab7847b217a1fb42b784632865509e5bc8b8f172e57ec5c84cff817a49ac678831119fe2adcab794270fbe) (ReplayFast.packedGroup 6 0x2b3605e85370a9a36046bf93fc8e334f1487e40bd817a44fa14ec36d2d6d02f614e8b2b053a1c6405e8acd06ca13e44c94acd817a1c6414e9466817b2b9c38c859b053a02f41888365159a1b0437088350ff61e5c5784ae78e320a7405e831116aa1b0437088350ff6166c9ff47198e324be414ec29d16820a747ef48558f2e2bea423c79717150a76423829d15ce166c05e83112989211e05e831115ce0a7442a95f10b360c24ac388472bd611f4ac254c5aaea0d9427995f690ab2ad455984dd29890a7605e950b0d5e060cb4a92a90a6614ac188829d0aae4dc4573830906ca0d7c56c8ac5131213740a1885506d64d8214ec0bd06221abcb4a8ae72be2578405e950b0d5e060c95485330a5610042ab853b26e22b9c18b86ad10aa53343849599287e459cb668835107a203c3f992650ae20a7455681e713095b5e30093c50a215b5631b8463226d5b4e35584871c291cc62d78730a7ff1e5c5bf413d8fa643cc23e854309921bfc09e93feada3060c1ab541d8a865072394c6bb030614cc1ab835b06d60a0c39456938a761c4205ec0bd156d568e36281431f4603fe8cc84c8817b2b9c27980bd168203fa05ec0ff017a2b9cad1835f0a7e0d9456c847d283a456aad1c0ff017a2b9c2cd83652bee568cab555f7ab9a11f4232835f158957361af8ad8ab0311eca0ec83510661f74879941d0a1d03fe573884701fd529e1b0899e908f1374af540ff81fe3f7a3b4c6bb108d0c3eac08b6481ff02f457394a72b460c942cd85072bc655ac35d95eb2b9a11f40c596b7232e05d4425884d2b3e20a43eb81ff01fe132418787692435529e05e8ae7294e5312ae6c36b06ae05d493654c595662aac29e847d21de20cc3e9913d1309529eaf8836116ce57dc43b51bf8f2e2df28b2caff15962c2c7f8c47908c936c68cb94a710991ca637088351066203c879926522ca100429d8528817b36c457395d1017a1aec39496d1298a46fc58f8b0b09ba1b8441a8833101e43cc9869165163a0dac36c826106ae57341a34729817a3fc4aba8ae703060d5c1b583650e5213742748afc8e531aec1af872915b153161b28ff1ada63fc29ced39d10653fc6b6a956f0dee2b9c0c1853306ae0dac7f88ab31562137497994c52d253fc60c1835706d614cc1b095eb1fe22d926d8d6d92dae5b6405e86f71b6255d2b6cd6d3017a1bdcab78db183060d6c9728b311b6102f6b6a80bd2daf5b44aba56d5817a5b4eb68956ea927524c5dc56d183060d5c35b848511be5a543839356a4db137493656a9870e5a9617582e70be902f605e956aaa2b0c2c36387fc95cf1c645739514aa1702f4357969495cf1c64573950aac2314fc9ae919b22ad45d631b961122ea180a0a5c477255102f60a580bd2d5202f40a583612d495b3e1af8b56ad4b0d945b655c995c62b6c562859b08f61192ac3c3612d4954565738ac08f4f19349df8687242e1a1239ac7a70e6924be3ff892e85430d842cd8c731886100c1de95150c0e0a741505381844e166c9c0557186c259caa9cd4a52d2d43fe87f86e2aa1b14ec319871287a70b1c1e942f781b619cc16682f6a5f32cbc1b28bc488cb1b04ac34407850618cc3014405ad421f7a0a5c14b156d088e36693888297052c1af947d0296088cad1950d2be210141b08ab5156621dc2019670880b0d7c2748183286a0d845558ab321de11e441a87c9092e0ef4afa422382961c64573957082975b44a3e953909d2052cb6796d3044508a641a95c884472dc4af88b6716d221dc2018b628297568c274814b06ca2b6457186bf25f20c84b66414b89d22ab44538b7116e657c45b38b6908f214f443b96cd0dba1014203829d0452088c1518835107620cc3ee880f0e461f4c28796970cf6132431d846502955b460c1943528fa54e427496d12da70d9456c8ae3158a2b5435f84790b363f6ab68cb7116ce2d8c23c8eeaaa731c64a9c56cf86fa1b5ca1a94d50e1a05ecb0056cd8dba43fe87f937aac631b34b6052f989d21b8441a87c925f2126423d9630ad97311c1b08afcad9330cc62796c7877201a2b62c6310de95b0e1b08ac8acd759ac99956c182865a12b5fc6cd06161a6ab42d6850a1d5af6a3d9332ad7749ec21241e98d9a07a2b5ccb3310a54e369c6881a96572cac1b28bc08fcb0dacb5b4547814e1f942a342a18542548ab5bc6c508fa150c19986fead6b212c3e4936eaba3009cae84cab9956150c66356b38a8632aab57d1cd2d12156aa87c14309c60f5c7a94ab7aa1e2ada38cd6af0e32543ab57c719156d1d8e8ed81b301b21d8ab50c30b0d9a1ff29eec4e727b91ed63da8800a5e34bc437f566389a651aa97ad6632b3d3fc697a94c525d91c06b4b91750e011c6689f87192d423fc2b51c3bb194d5a86b5096af2d4614fc1af83611fbe57ac201887b21ce2aec3f187dd23c221443f684d12d63465c1c58570ad5f59c4b50d6a10a7e59bcb578ad915c6100c43d90e715c21f748f087ed09a256a2b57c3651fbe57ac2cd84030d8a11f487387df0fc21f8c3fe880910a20c24303930b232d3fc67f89678ad5b079c2758570ad571a4428756a99fc62ae2a19c35f28655a9e1d685c0ad1b5a345b956a586ca2da2b51c3612ace2b0ab50d56716ed5a7e362863727d34fa42b84c0d8d8a1b1c606569d86be2f428dfc53f237d5a6e36286c716a1))))) (q (q (q (ReplayFast.packedGroup 6 0x7435786a9062e0c4425881310dce091c1a58fd5113e4594a5b905f0e3624fc5a1822717b924fe201932c8e37060c295401daba602f400e8ab5127e004438d887110191c6e05e81ff143a218438d4a1d817a14dc2c785951662119c2b1493f8b8a574a0ffc0bd090a060cacf802b03fd1c6e0f7819725c9171605e85370c6247b2150d66b21f907fe29b88df25c614aa0b5c0af015a0e1a048c2e704ed007600886b7017a14dc37a8ab5012207fc00e86af0d520c5c25882a10e1a0a5433e932f06b1007605e85370d6e1bd40ff93c1127e57441ab83551fbe05ac170801d0d4e12c425781970696165434191090b8900761aa893f017a14dc150870f0e1a0a542a8867d003a4be20ffc6b7017a14dc37a837d07024f040ff86af0d520c641a692b1266a05542a88f6f082e28720ffc38106fe02f429b86b70dea24fc0ff871b09622b340cb858f0b2a37249334acd87020dfc05e85372b3e4d5c00e87071592163238dc1ff017a14dc1be83812ba2055456686b727821bd43538487094a4cd420c8f6f0e360d4450ec34b1e6e41b482f90130bfe30ac694814314391c6e05e85372b3e005cb0541ff817a14dc1be83812ba20554566893f06fe1adc37a84af096e1a9c2438419266a1b9c1a58f3720be412c03e839503fe065c2ca800324cd07fe02e818b2256567c7c18fd503fe486c07c80410e354cd62c6867d0e154cbe0cb8594a5eb0eacae5516595f2089c5c44cdd87320f82564c46708d24cc255ac011017a13ecae947e58b361802187c27f237a09e209ec6c50279024600880bd0d6e02420f4c54303d10046a4f947d0b360c3c1888309002233743f2835f0b361f94afa83bd06c22ad4555847b0d824e223f2c7e506ca57223f2cb6916962d8c23d86c127151ca60a18f36861f527c39487e5061e2b24ab994ef228f0d7c5574ac986c20c3e39487e5061e2b6c23d8f1a861f0044564956b0d761b841b2830f10691ca656480110b361ca41b08b09228e2baa394cc5715ae30cc3948c49080655f289dc2dd070d2b260088ac9293e3f7c566859b22764594a7783612bee57d28b2c59b06c2459455a513b9fbe2b3489d95c9155944ee7ef8acd227653bc1b295f4a2772da49c08bec95934cbc7ef80112ae22b227efc6d706fa531a592d3bf0f422c941bf92669593166c5758ac92ad243ba592d3bf0c9a1e842a8868b06fe54d2573d30b2d2d088ea19968c843711ec23c8c5883d311f489d401184360044ae940918a6e5b12008c1e9168202f429b91ed0c6207a4008951b19ba0c4418c8b2508f60244ac1836502ea0d7c1114091aa3611ec05e86a90a6e0c4418c81ef20320d941af86e70446463c0ba809084472ba456c8ac515ce2622048c3112669004605e86af256257e4354853723da18c415083c306321ab400890192b060d3c0bd87a122964734b4492030cfe19f41d58003018a572c048807101e1004635486e70a6e0c6480c86a90b024bd48e68011069e58aa0f4cfdf017a14dc8f68631078607a466e83110612166ca3e8b2508f6088cb4d933f87764e22111cb8b175a2d841de8222a66b583417e868b05d60b941ac4cdd86321abc05e853703064aa4295854b2c5907a618883190d520c2435780bd0a6e599495895f903d22e145d388cf172e232c5ad83bd08f21b349c4859917a647843d092f511330d3cac141e98d5e4ac418883090b3633740f493c1000611ec35485370632406497a958302ea0d3c8e6853b11314bd60f785812515406600981392b8907a65cf8b53077607a266ec59b16f22e345a78ab1171e1b34201847d07721c7480c87f90f7a3372958c54d25513f6e31a941e99db0d7c5ce4cddabfa4cca654c7fb28b91016b5e80588437086c20293370fca4cb4b2194ef26811f9605e853703064bd2202d2b102ea060c202958f265e5634b2f847b0a86143c3ef87cb00b20ef4b388c3e880b4ac40c18b25080a5b2ca77967118691016958817508fa32a42a18899080a1f94a7044058a8611f4202850f0fc621447d196c2880b10145b24ca9ac7e53bcb1d4b25964a33745858ca92cce2e7a592c59b164a58d443084790d8a570c61b8bed1fb62da2592ccbf164a33b45dd83bd08f2089cb5c52b1817a14dc97a4b3182f62cc2934c6c501fe1bea58fc4790d9a050cb1884c902ea1f540d487c927312c1e36286c718252b9e2a19630959f0a0cb4b43338d8a150c23e83330df523d60588562880b30cc6288be9188e43f42cd84049133143c3ef87cb2d1d0a861bf86550e19086e566821b0d9e2b9c47a8acd0d9e4cfc150933484372c7c10d889911eb2c1c5a194ef15f1226658f821b267e2c7c10d933529de590210dc21b06ca2d0444c94ef167522661af8ad6843702f429b91ed0c621acc9348acd04364c3c0bd8175127e23d489f92b111322b3c588928b0d9a265c29d96c0a5630f0c9348acd2bf24ac4a778aaea5632b2457e8aeb0772100c4c681431e9123d67ef88f508f611f41b08c4691eb02f429b91ed0c622b34359821b02f605d4934893f11ea53bcaab48f5a56214ec47a928aa5630d845f48c470d9a5a140a189be963f2b349968acd24d24ac41b28b1f15962bfc5858aef0b360c2c366847927154be69428594a5632b34ab7528b8a6e4a2c385513f88f64ac26bfc47b08fa3392595c37f2b720d52573c6cf2659) (q (ReplayFast.packedGroup 6 0x5be63628721232d5bde0c194caa4df1aa4353818324de4aa2b7ac0f309021322b3ac5332ce95bce200861aade350ac05e44c788f2131ab77c3eb2141556e274955aab0314fcac056ed84424beab75c677264f4c9c36f56e982b2055c6ec483f861620fc19856e78c8e3cd2962d2c5106949fe3c1828f2ac51e0e314927e84a708043c18252828f055c0a3563f8c4a58fa38dc5330e354ade31792b6830314cc0c056678c5e599a970c53125c15b960808fb8a6fb01f49be45f981a217e245fc6d1117d051e0da8146adc7412c05e51ad8a5e46b209ac053225a04d2b70c6cf0e160bac8e656df8daa1b9ab6ec57f0dcd5b6e31596d98f4e1e82b66c6330ce95b2e02983c4ad8b154c2c856c381da4652b60c28906b12cae38682e516560d640878188ad7b18ac2e652878ca64a1a98bc2df268d46b62a685908ae3078c2b85055a35a1a127c1c53f22ad39ee82a8f371cf637dc7c18ed7262e41a2b5cc04f00a6069ab4cc0af016219aab4ac0bf018219aab47c62b2d1b1ad482556859f6e387a9c5c08100fe02a4059938aabd309d43c4534185fa1944345401f8c561ad400f8241060204fc2e685a72681573e2d295c98db2098470a558581ba0272abec5a9077e172a046c0cd01194d3e2e985cd0b520f1248cc8d906be24626dec16302ae36f22d5c62b078257a2189c5ab04760964189821ea683412cabe4fc788f6126a3a9c6d90bed007e31586b5247e007a1cbd5cb2b9d007e31586b5209602f42d385cd0486172c9698621003e56149a7868c803f1ad4315904b017a169c9698f350c9218cc2e585cd0486572437a904b017a18841e28399003e44b42998505286603ec2ac87532ae61a3405680ed01d2053c0d38db706a24d041cb8a03142a282429e8fc6a68303ec2828a051f8e02e49a0475384de1d4a8dbc0e904fd1d4e0c5830504e246dc0bd81a7039a072407d8f3720aa41a476b8df71f0605642618752ab9f14e4ae7802caccf16ac11e85ccaccb02bca105451835e06ac081931c9a6f247ca288d36acbf072c0d34ea38b563a8ab2ec02d02fe576a996d60d0abd1eb63d6932cac472e4402c8baea8930d440d3540383964b92758d6232891373e325861c9b5b3ac46e794031b59590e1eb8d30ac830efc24384b4ac7f191430e563b8102020c1ad4ea38c563a8a828d03b209a1be48285637a5a63cd2788c0851e2158d60ec8356ac631a9c70a5335a23a17d20c0c181266958b62b08528ac570b6416f861cac1b02b4b2e557daae655f434355fd80aa172aa7fc05918d13c461cd802c9d7310642d4839b0ba13a8e00b802b29fd36de7888eb91b6e0574751414781e6051a788cdd71b8a058c7884dd782ae05646eb54c7874e104a97ac6af0d5a4bd247ac0ad11e940de175866e90273f2470f90371eca204c80652b98d8e4ae281ac4111e693f1e7e39087071a40d21cbd4c7072d5746299848d03025744afbd4230a55574629993990a4e10540c09120999335fc6648cea82fb05f429355cf825e05fcaef55c98c8a3cd2ab9c68d2ae61a1aadcc6d9062a1ac2accc4f32b9d563608686b0a80f430ca0390d69633016458c431586260c52ac2c04f21c555f605780b10cdd55ce225846c862b0c5401655718cde1a2aab4cdc70986384aaabc1e72a154f469e895aaaa1711742bb54518a82344a673d45119cd34e666384031a713f7e44f8fdea9df139c26d8b8ca9c314e4876802d025e12c29a0d34118fd531e62283b718ad40968128c5509ce31fa812c4ed20494d06a0f9340872f32746498c5718ea0e5c8b34ce799be150c6734a05ad3228142a189f6a98b139cb1b54679412517629e8a02a867014c09c541f98e614fc63f4cd988ba3362a0ac79f10994ffe29b91ec820b041408386b0960f1aec58353fd816203040fd53d1839a06a29ccc5330a494e2e0fd81a6a7030db45a65355820606aa9a0cc4318e6589c62a5335891a149a997cb690a862d9a996c6bd1a493d4636f919d1ea14c6e22e8b86a5f30db4b0852e3a7a2504a8dfc095057d44ae314912b22cb1ad49f3512b851e169c31486210c3a114498d8412a0db18a4825c5370de93f7e7ef8c54913f227c26b889f09e2270280cd2a91b02404e245841495cf13845d4484795ce4b9a09ec84709de04f27efcc6509b2273a7eac4e1174d37261b690f6985f13e44d14c2b89da13e44f14b3189c213e44c74af380424062566c35f1719287627684e115f9227e2708c46908f339427189f0827b1354500401d8d9a11f4201854303d22bd42864011802202f429b801d027a1abc188889f096212bc0988a1d078e0e6c38d8846943b04f400e83111439227e09e83110d5e007400886b7017a14dc37a889f108e287244fc0bd03064dc446f92b1166216049aa960c8553592c154485597ea272c0a18c60827b04f4008801d159a07fc423949f0dc620cc8798835101e1fec2cd937b044e215435d930d113e1b64a63836b0dfe1e5c577854315d92b3609e801d00223f7c0ff88478dc620d43fd949f0b364dec3cb822715de2bb4563847d08c904f6008801d159a07fc50e949f282a20cc8798835101e1fec2cd8847237e1e5c9868b7b17061b6409e4acd9fbe287255ac59b0f2d2876a4f95f10dba20d43fd859b0f2e57d209ec261027924fe35d86c1185d227e3cb8af2803b004405e8537156a) (ReplayFast.packedGroup 6 0x7441aa474992f629f40928a4281ab1acc42e80d50c4a441c3a4544fa89e5544525562d844208ca8acc47b22b21432af4c3eb1f6554d62af962d0189510623c95a2a5d71894b15864b0d0d1d26224960d0ac11926975805881ab1894342868d0c8a480c32480d50e92129c8f647498c4a1a1432292030d1a192435986f50af213fa06ac6250d0a191490180d50e92469c85083eb1c39469e1f783e71c151d26312868d0d0a191490180d504ea419c1f3904e8c9357a437740d5800618943428649234e1a34bec87891c261d24a2080d52a69510600980252f7e37741e440d5a1765f6470980d50c4a1a340d881d703b207347ab907d1f7a057482c826b28815f66312868d04ea4162bccd2d307850f2e00b83ca90bb18949e092230c8e5e64a9386850a7615fc42e57cd8b4a193436a97cd0be15f5e042808323fd5cb635586a72e5924d623085769263020c49a91b312615f5623c84d70931486603f808324315f4e00980232fa30c04123567f880659fc286562d816e02cc04280812c593b0e14f829b1d855f3e1808686af9b02dc01283dca42318a490853918d521ab42f85213a426187a768c1591da1391e05a80b3010602046f2838706b1389e923868c9bbb02dc059937109f6156a6cdc439272136667238e269b2f36646ee8d970532366a6eec29b053e3772ad8c5a50da217dcad8813e90d71aa443557cb8152004c0fe538f810a0204353938f0a5e14aa7e7c08301020df47e74de5862258ea6edc02500260f1a6cccd991bb60a946f2578d8daa16b4bc656a788ee1a54b53976eaf9309ec03982c2af8f18b48f657c588fa100cb5088110c01549635f952527715f0e31792c0af83169c014828f06321e0c1da835b08a2061c20957bf810602141da53d58c5e0f049ea57bd851e08cc16097bb81c2026abdcc3530d615ede1de93b8af635ec45cd57b581ca46f24dcc99d1372049c4b557b388c62ea2bd8c3bd17115ebe3fd85c2af5b111423757ab86be26fabd4c3212a8d45de8bb85bcaf4f0b2412a5561aac22f12aafd55f17792b365668c469b9f2e841af8c5a8de31a7c3788dce99df13b42798cee95072a0c0928a4897af0d7c5eb57a586be2fe2bd1c6550d0d519e98b868493c726944b9812713c52816502946714295e8636c8346adaf100cb6b579f8c525e762d6861caf33189432397990d095e6e315841b2f335e0434357979fe63cec1949042a657168431a932aae3b18d4b8e93a6af2b0254161523f8d6e48fabc9d2c925315e46145835aaf1f0d7c4e2578d8cae17c28f7c01723dd5e2e1dc845f21415e2612097878c5e173245fc8bf2a4d5e1622f867aa62f115c98b57838cae549a980c3b7260158d60e996349e271ad40d2862f26b106ce0dd81b3037e3c4a6e0c05b00ba01846e051af86b60c6409c5185a35e461246ac6b711a95e06a93921722955dfe35f853d226503fe36280ff0dfd5df623c86c5232e150426980feab0b14bc29b81888087010cac2577b809a438abbcc6bb1b195dde9dd84ed2a495dd602984aea28b44bc23c9144a6eb11f49ba57738c6e180a291c52306b558fe314828f06b20d54356810f0ace18828d9c5ad2c7d1dd63be877f0eea1e3c8d957718206041c293576f8a7212d2bb6c64524b9095e1698256aed70f4433484570e1d5da622383e2ad5714fc87987db2d561bea868c79f0fae0cbc803c69909953db62c680ed0b1d3aa627d86e69ca3401c85985dd21a139167228191031a3942722ce45032a3db2713cea91c4d480633592010cd93aa675a818f1d511e4675e8e2d031e3ab23bcc19503223dd23b9d3270cf51cf63bc873c83db07b43b987908d07112434152418a6a490207cc0f902f15d9e78183ef1de55d962278a7eaec70574752575faebe3a92bb0c5350afe075c2588489029d5d7e78384c31de55d762838188aeb70fc47ab439f873e0f1a8d7d1af05e95d661e3802902651a0e34180ef08dd5d5e05680c108dd5d3e22295789d370054ba74dbd83ae054a6d5ce9b1b7a36aabaac055005a0efcb95575380f601e472157518b8e5caaba7c029078d5d3631785caae9718a49ff4a95952a25ec0f38a5eae9326a44d2854113695d1ead59745839206a2ba1c04502715d0607281faae7f054c0a880ad002a07f2b9ec5412e775cec0f381e312e55cee4e081e114ad260e4c18c8113a20784533498393062a6c0ef8a149307079c0f18982ae73110c21b856eae07189cb8146438886190ab9bc05d00be0cc2b9ac07304ed5cce297854d0a4d5cc63e48874ae5f0bbc33d572d8c9a17c2b95c055048d451e8a38ad49b6313746d85729823e1272b93c53b0a49500623c84d728021262b92c6ab0a4e14ac1d49422a6b74d6c37f57238a6647b2b90c44f08255c7e22f83b9274319d49d085bcae3b107433a571b8b5a17caa12d4250c92186ab8cc803109d5c5e39185bd0a920f9c33a4a6d88be29b2b8ac4110a495c4e0e283712e1d5c469d6918da31a4beab87c0db086a45baa2fd45f0c015c3602a8f10a84f134c4039427225d5c2e26b92c522b55c262ee9058ae0f1fec3e485c30642126a390c6c70e42455ab82c291051202f28c0c1c7010203b48c04857888a215c04d8019009a08cc20a4e9b82c6057474d57038b4e1872b80c6470d0d5bfe323861c8e7f14c439f56fd8f921ebab7dc5ad0f05))) (q (ReplayFast.packedGroup 6 0x4bf46b788cb119e600ac00c6331af22f746b788cb119e14d45cb8ba709ae6004c01c5532a864a1ac00cbdd0a764bf605c8bde99bf233c4658d6f19be16527d4cd6f248135e66b7853b1196233c5d38d790afe13ec5cb8fa92db21a145ef863325fa1f1ca02913117960eb46d352fd8d8a4bf27d4cba71af213ec5cb847909a214ec5e9915f0faa1f249af8b849c1f16642f04d799af24f045ef4d79a3c22e9c6b786f7240635e45e592d10dde383c2338fa904de1a1a7d4c6e70da647845e983d7206e26bc5b884e328e241e2707c41b08ae41526bccba7170a47845e985991ade1e5c40087cf26be5aac5cb4d6f8c5a527a6b5ce0f216d1ea655e8369017a29123a8c54d2a4d1cae3958d6f0c7e35d2395c6370c7a35aa1eccd731af218d46bb41499f523cf40ae8dfc801b0324018806f0e561d443d4807700b6070c21f812b09862084006814904a20f623bac201054a033401d8774ae33168431f85e2ac7314cc0c1960aa98b1664a2d97190a9132a631b8ca92771519e310861b05ca19b29c6d38d0ce93c5e31e93a0985713846154cdfa8ce1a324f3d4c52c72279c2718cde9c6712ac7934e319e2e38c471957ff82860cc2bfec293043d3e5e02984ab225a04e2790c1832b3d37867cb8f2102ba3782bfdc2e704c95f8e27d86eead5714d48f6471988061c64300553b8b324d12a60c2212a8d50a631397e2a64f4c9c33a53858b2e1a3c9c2861ca6ab13742b453218a7206ba8ffd1d923fd481e1dd83b919453ed633f86f49f6304740928a549f5b1b542a886610e153816703841f1c093d2671c8f489e4f014ca5083c89e2f021c7188f17054a3c9a75dc7b907b9366e057953a9aaf014c90349eb8da201cc8c38ea9026e5d0c29b93548e931d244f5811f024e26b24f5c9eb023a2e526a9c6372d2d350e36a870e9a7311142094d2b88764c82663c1ab009606a265fc051009a06b260fc07d1b352bd605480b303f12a9e14797c122565302546d1bb206e0d5250fc62923d9285e72d84211f6528267df84211cad278608181c7031115d62ba8a8d06ce2eb22baca8d095214c429a85590aea32fc663853d198e27840f08b8b023a07dc75d4575943e2a34298849f0a6a134435b8a171412140c553840308fa15d429e8d4f0b420f5c3648af50a2605d46958c1f0286132c3ea87d9101e181c141835b06121a6a695c6d306224e1c4c181f72fde3ed466ac7b907c12bd636483d70fbe1f5c265814310c2307a2bac47d26ea1f7c3ee87d70fda457c6a7845d03c215d2504c4d11412281450d847d26ea2bd48af4a17943e2a3425385310a6a1bcc66a8a1508ba36245048a05142e0ee49d14cd589a2362466a8d391a9a0ee469584250856116422f80871aae1a140fb864f082e260c7d64d2b8b36538c3e04cd588ba078455384030a7a50a48734a1f951a129c29885350de613446a98cd51a86287c2ac8d2b08ba078429e847d0aea1fbc3eb915f1ada36246b381f707723ec2553c36717752a46640835f178d2a365538a770a6a2a6c22e85311522100c26895af15194fa629f93e8a6a714fc9a9850ea2ab14fcb559154af675ecc5d057f98c42114453f54098c4a18a41834d599a6e356295ec45d257a542a934c54f02f94496362955324d24494428815728115fde0ec87a0afeb4a542e757f38c520a3c16057f188c219d2bf7c3a908315fb63128f4d00aa489aa48c62d047e5242bf5c6470e195e8e24395c8ad771894bb691b3221a1862b41c2fd2f45544632296faa41f192c9075345877a16f2738c6e302da1d7c41e4e6b805200640994a819502047c0928a4695032a0408e8b9894f3397c53c811d171d397e08f81251479019e042806705d25442699c085089e4d1214dc29b1ce2397c14c8e6a9a3314fc68c4d0d9a1a15046995159824e4562abdc029082553660e99682a83b54042d094d890630b344184e0f9c120fd470753098c5a11ba288c403261214429d0c59927414e8e20196bb26e90e7e3128f35073e186a8e8c2cf23a14d2631a8674a0230c443aa500d88fa50727e8d00d06523d9240cc32f0976455a3ddc4d728d51dae314979f057a18cc9d14755a5521c6cb1a957a8e7707642b044098c520a3c310429f8c5e090409f425785d64d220bcc1371b59033e19488190eaa095a003c435019e107c28481790ed61d9c3dd873b0812001c047429b8536404414f8fd285370a9414d8fd0acbf0744b2f57e985be1a0418357e787a219b42288620afcb130c78057e38b4e1742bf0c629058546560779194afbf11242bf855a8bdf042c1ab45e98bd217bc35857dd8e161a9430d519585be4652bedc01903f95f6629a84b4ab1b07540aa40e782165632031c06301ce0312a25c7b922094c564229314a3a301eca25478585321e120f6d1d1071a06dc0f657d3812a06ba84ec0c5250e48d422486889c135f4c70483ef21395f4e1f383eb1c313c6627684f909e6279a74cc20d0501309e8778c269c6b16642f2416782c2059c0b48e989c6338c414f82991c6938c6718829b1e313e7615d8db493e7513c4f94a279f3a5f4c513812514415f4e08e811f15613e764c68967024e26120bec53302f93bd62f693429dcf11f4b3f4e2b9f3a37ba712ce251dcd38a67148ef5084238aa714c423083a38a2b8dc55124695546be982c094fb1914b8d497b86b6) (q (ReplayFast.packedGroup 6 0x4bc39849af935e07840f38a60935f52b44e548cf877a13a4bc9410189e656a43f687ef0ff620dca438796811304045ee8089178213cc46786e3107a1fcca858b84919f02245e08b7103ce26ba412d43d0dc51ea631995a4820302245e087a9110620945e988cf02022e5c5c2923f0c5e2f2c2cc83b9174e1e5c3dac7b521bd233e4128bd3119e2f6c0448bc108c62f7c361863d29ba44da080c8cf17b604040448bc1226a2ed45c29627076e14ec02c95270f9a18cc39197f0919f220c04487a9178218b4b918b85247e2ed45cb95b32c4d232e2cc966328f64d12412c88301121ea45e088cb119e20945ed862d2e462e14b6c923f176a2f7cb148b96904b2dc444180890f5204045e090bd170a11848b38b970a7248fc3178bcb07722e9c5ad8bb526d22094200867b071e4af25adc08916e22e141dc8bc108c20d841b181010a7a4a8c23e856f02ea1fb43f794350f6e1ec43eb8b5b085a0ffc89e872ca2cf02245e090bd170a118408083b7226a2ed4b1380590a761f34a9387232d9944d604486b311062e141db87a9178214cc37a8ba70c5e509c5e5840122d24f7285ec08917822f7c85e8b9708c62e141db9633174d42f60448bc108c62f7c85e810101122f045b8856f0fe21fac39190f30cf60e249fc50bd910602245e0853b0a7e237c5da50a98a665bc2486c541121938fe316923e820304045d34825877202245e08461103a20943db93b10fe6201c5cb856f08021214b93474f828639c223ac4750ad11bae2aa9234845b1b1c29f890c83271e5c1dc967682531b4409f826927c5036623c86bf09d21b84aad8835106620f43e487d30fe65f5489784c92dea15bc01f81b502ae04a406c874f23b9040604484db178102264418ba7045a1bac5ef854d176a0224080853703262f7429d886127823aa45ad84d1135e2c7c5cb46eb8112064c5ee822d0a7621843738ea916b62dc42688b97288226ba044c19317ba08b40448bdb0d9e1b445ef83d117a6480c31e83d7218d04060c98bdd045a16044d786eb0da61b4408046eb845a16040c986e717b904065ad8bd3045a2e9c08092032a1d0406441822d03ae04040a981930dd62f72080c537045a16040e791a9020206a255ec4fb029e0404086880c948b4e7436e425d84ba09843344193910608b429d90a917be15345da8ba708fa1afca4f86df106a1f74287817503262e5c35b85350dea154420b8b850aa6232c467943516b629140d581ad0b0616048bd8e3f135d291604a82b3018a1eee1bf835883272e1411690a917be15345da8ba708fa1afc29d84d70dc220d43e487dd26e61eec2878bcb03261ad45228537157a1bd2854c08917b608b429d92e30c7a2f4ca1b836b0dee2dc4a388e0f8db209846bcc311068e1e1e0e783568e7318f487b459f87ce383a116c22d16e10b16bbd9450845b527c1628d790b3e1ce40448bdb17be13445ee86bb0f0e2f4c14f8bcb170a1344370883b0e4602245ed867b052e20d43db87fb04592af6a4f862f170a55fc5e547398b3e35e40448bdb058a2f7c27d8b97174e2dc45c283b726be1f34441949f0f861c8c9ff862f084a0f0c2008d810cf62ed41c7854312b919e637e91350cf1167e5b8808917b60b145ef90bd17ba1aec36f883b0e4635e433d90eb106a1edc3fd90a9170a2af414f8bcb17ba08b61b183b90f2e10b499d859f233e00ec1168738a17b4784854cd79058a2f7c5e990bd21522f7285ec08917b61b0c36f883b0e465412854c08917b62f7c31e86c3271a1baca384fd58c7a1b0c9c64d6f89da42f2162c2c501122f6c6b78bdd09f6549c5cb8633174e35e45c2935f2a621f3279ec29f293d35be6b78d7981122f6c22f8b849adf35bca6a8b5a9adf0b146b786330d820224abb8bda9adf0b142688711277a2f4c8b388330f361f4c4d78ba706d61b0419286db028647a4195914d0d32132c2ee834b1e790b16162858d08b202246b782c50b1a163c7b688cb119e3ea46bc952717b935e646788cb058a3db42c7858d1af23ea622582569af31b6c162858f03961c2c36b8ba716b626bc1a581530e5313943944d6f97b64734387871117ba1ae43199326858b14dc4414089858a35bc04493c117b902266b78089058a4efc5e98d790b1a2e9cbb484e107ae43026b7cd6f1f522e5a6b7c9af09a2022416293bf17a62e146b78bdd174e11e49af86c907ae1f1c3e984cb028621845ad4d6f89221b6c28042c5935e35bc1628bdf170a13bc7ea8bdd2602220c00f8bca9fab35bc359904b110535e604485350a5e2e5c5c28bb509da0edc02c87cf107a459c5e993bf22b62f7a66fc599077a51aca3d85bc919308ecbfa42c5a4822e5a044cd7917ba2e147d48b97076e02242a982c481132e147d48b97076e35e45ee8089176a1534162cbdf2e162e9a044c8cf19be119c465808906062e147d48b97076e3f546bc8bdd1ade14ec02c87c721e60b145ef94df28250b1666f88cf08ce232c044830308d235bc94386868113233c66f88cb24ce0b145c28fa9172e0edc7ea857f08d211646bc8bdd0a7619c44648abd25fa1bdc2a69287176a2e9c23e80590d7e1f343e391450f861f6c3e983d7085a109428784c917a602240dd96db26fa0f0c85452fd97ba2f7c98083691796007c5224fd59af23f545ee4cdf9ade1a146bc8bdd0a7618ccc008cdf09a2) (ReplayFast.packedGroup 6 0x7342c6464ba5fa519a291c5a10c6a59fa28bc70f0b1e3ea42c6440786fa51b4203870c818b1af499540ab9b6a18a405580c50b5a145c9fd86472f9d03160558db5051e1e0c829865710ad02ae6da80ab015a0314180953129fa08ca062cdb5051e207c3c1864b081218a49fd876b2fcd02ae6da881f0f06192c2918a2b08120a3c440887d070e03141aa8359063202ac0c4464b8cb6192c42bc51727f5207e2918db5051e18a435685ad06aa25ec28b838727f60bac17d861f2a62215c34445239b6a0a3c314888110fa0c44a61835506f2148c11997f301c2031451585b30b5a145c9fd920f103e187a515c40908a21e0a291cdb5051e0c441aa8379298621f429184090f0611449988db5051e02acabd4523844236d4147831106aa0daca2986290b4e16b45208a430d86148c30f8633231a1bf2291c5ad0c26218452194b30a2e4fec6da828f0c52220443e861f2e061e0c52086ad0d4a16cc1aa897b0a4628cca3683792982207e147862904660c0c20797bd002a28aa291c3252a8e0884119830305f6113c91a83868a2f290c6da828f0c52220443e86710a461ab42d392b306aa25ec52085172966207c319863d0c3e514c1bf9547044208ccbf980e1018a103cbde80150311207ea598db50d7a5bac2b3d54705de58b228bc6710a4636d414785b30d3e290c31485670c6618f430f94532be6549c37a85170825159e6da828f0d5a0d541b585a7148225ec2cb8a431102159c33b82ef04660884b8892fb28a61fe4a3687e714661b2c2f08a4307ae28ea2b3c36b1b6a0a3c314887d103a206c3fd90f325f64d34110945304660dfc17f80c52be6197430f4523946a36d4204878308a218cc521828f0c524fec440887d2b6629042918677103a207c3fd883725f6088411997f32c56443c07080c5070225eca908359296606142b345239b6a102443e82ef2a6208cc02682212a8e52cca7485230822572a3b5cdb5146a0a3cb7d86570c66514cae883111466523c42787230ed628d46da96fb0cae514c31995d1062228cca47884d106e1b1c18c85ad146a02146da887d0dbe4af4a5984110a4557466da96fb0cae514c31985ad051e0d54a74836b21ee52caad9cdb5048252d611997f32852038493045239b6a53a4184836306be148c51987830c6610241478629147a159c1ac8f6f296a5e0c52186cb2b660064bde8a3b044211f48c48a97148156ce6da95a58f064c9c20454b586c60d7c51e8a330802514ca47884b0fba52d451f90e7147552d61b1835f147a10048f6853524a211eca5a8a3a8acf0d8c1af8a3d063205d41a78567239a514c1998a3aa9d3148c359878308120a3c31492b306aa25ec17586f5070e146c36790f10d61148e3598409051e4e1c36983112986148c87892b2941f53a41af8a0e945728ac0608412ab130ee4b2d40ab85fe54c40498233015602a420892bd2b96061c959557b816202b4057957b145555de234868889ef13dc23a55699bd619cc70e555baad23882aa9c6290b6a0a3430e554d8afe11aa768ced11bd954c614791c68227061c246811290df020c437482181a6016c16684411041543e0569650a91b52345e34d4dab123532a85c41d0c0143d687790f5291d537e08d8e08a9bb42b480d85ff213553660dc81c31e2952de02e805f1e4941c60a18a3a9fe741c4b848ff2a95b15349de497f950225fc09389b09d873b0c7165317ab964b92395c70d262e1c3a037c03301a2058c03743d98e560f62729c0d10192394aa43c28f2e053cfe1de94f1268912e625c84bb1e7d51c635486ad0be5513e7358ee2a88f135489896fd07f551062d09388a87b16643cb54258dae153438753db89b611f429e93daa8271b0c29f86fea67f166499f53f9a7f213d42778b90a7f326a427389a2a7ef118433d539d889611ca726c65724b91de63bc8e5b031a39329bec55d0c354c9e2288412a60309041808b23079a364c1614da582be3692542c07f057527cea2789f3150a04745ce52fd8cb6497295ec239047e00b253cca7913ca049c4d34f6d9eda07cc2c74a838f924dca4f8c9f11506047c08e8b9a93e327c44c0812713654a8e75e96e91e292a5e2d39788941f0d9c52949af935e31ec54b81df141d4a4e50889cd03c625fa916cd110a49489e1208b22982b1b0435d8c14a3bb2c1c3668c30a2f70d7c044516988fa2ce49ba51678a7a11749d14d459a6e351265bc46308be32da8a0d5d722813ea60768fa8a27b1b0cb8c513589aa511a2bac5390ae9437e36295529c6b1af471a50bd839a48b242bc0e310ad30ae312942497bf009c61547a78d562f7a008c5b9002106f63d387a0811b06f40464b5b8d3e2d6a848c0ef2fd1084e1099750a0a71894b7f47ad8db61eb2704c531252527860cb89e09c0f189c9134e038c4a5db26ebc0772ea5364e0719260963f136458f4b2b86fe2caa17bc43705ed35ae35f954898570054ae84bdf891658c20f4c6c503d11e9e6c987a697bb14e4a5b415b82b6375a3d6c6bb0f5904f6615813c97b7155caa64bd387320e8c25a4bcb9d3209fa3acc0df0eb12f0629094d8976b04cc09b805325c12e9e0e893188c83071437c8640972f2e5c70483f107da0fa47034b97972e2e9c1fb83f31c192e9e84783f91c052e5e6b59090970b4fdc8294b718a6a13ec2c64b5b8d4a1ab466a4a618262)))) (q (q (ReplayFast.packedGroup 6 0x2e961af8ba4ac2b02b4b0a584f809e06bac26c6b7090a1ac2c25c37906f622a22bdc6f30af61a12c24c56103a614aac23c5390d5629842585289915256149445775aeea12c2c22c6bb0a7e44cac21c6f30d0d57fe02a95feb083046c2924c2f89da30bac1fc64d277e60f62f985f50b5e47dac1dc363147560e61af89cc81b3150406c549da93a2e62c1bc35f17512a861b18aa0ae0314bcb805835b0522972a4ad495172560ce4d5983186be271a1a3c311286a0df40e78346b05f0dac6d8582d8cc61984454582b825e00b2a9bd53714b960a61b1836716d92a761b18a9cadf318a491f55d1aba2237a92ec1432df1196e0a185430e41196632c865b115100d601a8392889b19649e4844d24b9513ea279422b04f0c440e98356b04b3a6c0015823a3c24efc6ee81bcb0431b3c754581f8d9e191cbf5952703b218b432392232fd65bc41719266acef38fc35b85392ced4c1626e8474a49b191c342505daed61c32824c7f90fd25a5a73cc6f30585145e28b870a9cef02bc9264e7385f20bfc4544da19bd60e346ec4423816203040f94341868209da20fc1af009e4c12203c6d7080d107673c8423083e10747394423a08e108c73b4d9d9b3a368420e84231b3d39e673c905d08424122c0ec5530e1d530e29c818326d2530c9558ee2b037121495852158d9e145ca93427984fa485413c45ed8bda09eaba3c1cf2e8d5e8e35597a280c709e4031827cb033349c94288a901c6496ac0bc073056e09eaaeec1d12bb96056057846e964b4efc2a98b24b01f038404f4f49817a36d2001c0031e9121be001886ea31b000c8c64a418006290243ec00310f9145e00185168e57000c39552bd80064af298bc003262d29860018a609f53000c7d44ba780062e9a8b8c00322e147fe00191fe9a67000c6994d278006349a398c0030e61483e001920ea307000c8c1531580064c52b86c0032e194656001919484af000c12b509d80064272adcc0032b714a560019294aa6b000ca9a56db80065b6abc0c0032f015e6e001979aaeab000cbaa48bd800622f2b61c0032d8546060019180a50f000c943565d8006597297ac00325e90e5e00183969e23000c78854e180065382592c00316494a2e001928a9593000c564431580060c52ae5c0032b95576e00195daa607000c9814bdd80062f72399c0030e654d1e0019346a633000c98c533180064cc27fdc0031ff50c0e0018302a413000c904528580064a1288cc0032231485e0019216a373000c8dc511b8006446a016c003005943b600190eca44b191c147980ea12f100c84b4bc18c8e1e0c14786ad0d4a48941ad8bc10e15580636b837d29aa4004b00870cb02710748995811901e2012c07d6f10e15603629b866525ba004280cc54d2031602e0c19434b0131534b8c4345a86a073c1a25807a3b21e0a23ac53d08e9404e2a69733202614a2c02c647238a1c2c35386a50a4e0d448295291a5225bf2c01c6470a9a5bf430991c50d4e414c1a89732b0031a549a25659877a4b243f6881d1af65964bf84b33863620a2467c3bd119e1a3c3488b330b794a66abf9298a9031004701526780065c6c9339480afeb18b4be757e981c206aab78d2252de2414abeec40325ad5f5600186250c8e1a14b7592232fba186c90b86a52fd55e4e18096eaaeff100c1de847b2782134402c87cd0f8e20243ed87e52cb21432a3fc0030daa4ef47d6870f0c660baca3f8d26ab4f11ac85054c7804e569aa32d57f28c948a635394c70a3a48a2bbdc5ad0cae188a84dd0ab21365db62848f88aea71adc96e5563851e558c204575181424e9402584b4ae4f1adc0c1936927ce18441ac56f7adee1c6ab90c6af0e355746ae892caae2b000c43e97150059184e297854d0d561a9429286132df95c666c094c90c222272b88d1d90d615c2e367853109f65c028ecc00323b15c06001854d26f2145cb7e45478986151ab7fc6572df55bf62a6870aadeb0dfc32f870cade316ccb9056ef812a54c2b75c6252e015b662a6858e9193000c46451b580062274954828b10f93f6e32b93bc806f00dc36e4e0581de46d2073c0e7029d36767028d9c8e9f16847ed44e589ca1d3ab66c4dd2efd59de96e80bcacc718a430e565189b244ba961c531258558c675484fb0d4e2032af1d5e303e5584e31a9612ac5b141c20956278c5e48fab04c1431e8d3d1635e86352dd512f625e8f44abc718bc9ff5363a6c61f326cac4d71b294d8e2cc9362aba31604473557b88fa1322ab2c5350b193d0e25e8f42aa170a4c1ad54e980a65592955c62925564aca878c48521e128b65168367157d530e2aa873ea9831e2c70e96ef2175469e20090e68f171e2c8d38e12a91b195c45f54679b7a47a48e6536da1b24d0c85d532b8c72116c33a52fd8a7212da92fd50b0ce9395e1be97ea8323395c0c8818f1d6d395e716818d1cad4636040936ca10f2e4c1db8b80811b063c0465079abc652345d74f599f8a3a4c92f8f029c93022c7164d3da14e43041f390d499e701dc03e8e488a3b147422794c69997358c69e8cf32c12332a50bca171f81305635f8c149e9343b425a4f2b877a4cea25ec4bd098612ec83c44bda0f612f48434e399e2a3d1c1c68f2a948711f46244a418d6221f6246887c910314dc0d4487d891600b242bce391e9238ec2118f58903f1c342b1476b8b2a) (q (ReplayFast.packedGroup 6 0xa0c2f182ef05760924b9a4279801e303c36e883b100609e44678a9f0b3f0d9c04442798db6003c1a58c0f0dba20ec40188350ff6220c9bd82210b3e51dcc1b83d71c6a416412483e1003209e22cfc6dd106a1fec9dc883b0e46200c2cf947692232944505928318ed23be1f083a3095d233e4678c83190e01b462e48cf981e1b7441d880330aa2a840368a9c8b3f18d42cf9348917b4de4c5548af86f6609a41fd3952369206627488ce8f1b1afc8ee47758d5250fa3afc533257d1d3e16e91108e975f34b6d471f81da42f238ac02917bd167603c8cf289cb1b1440c447585921dd2129d7f90c39017e02f825288b7018460f43b18c7e507213bc36b2aa9095636690d083db02fc59541bf81ae07b2003c1bf000d089631497bc840b1384a9240d381a64612090c0df1e2503deaeb88bc80db1b243a7400fb16e14e40078b350d6e003cc5b86db069641ac28186653139003e036829f001e03dc1af811786ca2b1207bc6db06960a7c111835f06ca262456c8ad50286117c79d90672eae054a007c06d053e1b8c41d8723001e2d2c5ae8b4d31722aaa007d5f10db60d2c036906b0a060a7c00798b7022e088c22f803720ce18cc31b954d277a55aa036c00f0dc620cc3cd883b0e4620d43db98b70baa03dc1af83652b8e04b47f19833314662246438143265601b4090830b229a0cc408a82d3031630ec22f80370cf618dc3c68c8b0852530c2018c6a80db050c1af890b0dc620f43af88330f36625418d84e5229a20fc0b781b705a60804036882a825b0d7cae38835101e1fec419859b26f62ad493a822b063620a45f389bd186a23bc12a40f78dc620cc3e9883b0e4614e4af8812d022a03dcae28bcd315e2d5c4d58ba316da11d40a18225177904b6af886e3107a1d7c41987d30f3604b45e68b5713562e8c5b6814309ca0e2c0b7838f0efa0fbc42c412d8dc620d43fd8ab5169a2dec5b18117134213940f38b7e81ef045441987d3106a203c3fd84910316166c9dc937b24ea0ec41d680412ede11dc38e820501ee04b43a5871500ba018426588b4844b51fcc0d853b2af62ec208bc6e310661f4c41d8723134257c45c398b3115e2dec80c947f02862df429d957a801f3cf404486e310661e6c41a87fb316e1b6c1a585d506be571c64a8855190a272c5fa891307620c2c1988117022a0c8409096a70412003a08bc30b26c20b4c12486e3107a1d7c41d8723106a1e54a4b8e7102de088411281b700d601b4415827708b65cba007c6e310661e6cae3885513962fd4489891126c20cc408b800f05a61c7a1d8c3b10b3a16f2528ca5d12f2079c549496b94a2079c4b5521f947e28d44cf81e116d528fe1b1921f147d62dec5b8db4b173117c87558b7853e220c37188350ff654dc55a8a0eb15f2f445ab8bcd315e2db2c5ad04f20b20f9c83358b3970e2d8c5a698af17155ddebbb86911e35290e27c8a42b16318b4920589787561a9c2fb585d87723282849c97b2125565e85590c307d63882a1fc6af312e5cca998d2850351401e1dd83b913a5290e27089c08903140c8354255890209523bec143200e453238bc38106fe4cc22d1c3812c6a350a27bca43188d096ec2e9597287d087e12d821e88eb0d7c0f38ba309ee11d429d88df176111fe31b90de84ab1e6c0a1914d0662080416982550efa1c5c2d1847f0e3940667d69018b15f18dc87a58a98daa62a2c56c18325c962ae2a68fad277a198c693495b92c249d44ad5191a3220222406c15123ae1224406421f8516087ac54c6630be55c0636a9700b14f14f48b458a5877a3652a75cbc309d22e626b0c6371ac151dea3b836729d560e6c1c89b0b06f60dc63158a397460d7c62e58a1871636c2c14c097292154dec149536b0a30614c285541823614a268bc34b179534363609540981f1af46074ae99a1a14fc68b4a3194622ba2089c3190225627e135868ab13b0044a97589b8e6217da518c36314612ba6533836915d128c61b08a308c83110c320551d86ce5472c4cc36512cd48b6b0696c2981f1afc3608c0e9daf14bc91642bd9dae0af2980c62d260148b6352922cb12f1534c4b493f982224fac4bc34f0e1d625637088350f2a0d7ca4b8bf0b1270d2c0398280b12318ac920588f9b6e281486d5875826e38b2c36c059176d28b6516987530d953f6316897b057a0afc351866529f962369af8c3ab1170d7c5c95889ad9e2fc2c43c7310be562160eb870eb0ef1ad4c3b58638d6a171cc3158838846164a916c6ab0a9a48b4b7e588181620c1a902d3cb240a1c2ac3fc261068d61f6130865521a561eeb8183b50cba104ac3cc04d00a206ba32ac5a527c60e6470a4383870619540bb5877a99e573ac3ac365145961ce43e8524b0e318bc825586f86224c32c35d86b157e02f4c36c369148d61ae1b280bd145961a6121823b005951be37088350f921e54a378322ad334c74a1985cea35702bc8d5539dad324e72c33c52f0a9e1642c32c10306ad49f619b923885b30a5416c927c84c71b6432882630be5283654a81df03c62832c31c4a10d616186a11811aa2c358348b04ed7a9fa0afa6fbcdf71dae058c7d2581d8a7a353a0fcc0b1018207e22dbc5b702090e1636b83853039617e1af8b80b0bb0d7ca1f585b8c6605dac2cc4490d09615e1af9252b0ab0d8c544585386be2f62c28c87d0a59) (ReplayFast.packedGroup 6 0x18d46b04d259bf63e9c0ae8f3a95d32ba46a0853d1a4935165748d4e9a6f34dc6ac8d450a7a34c2772c53d19693b467a783e71ead368e7688f2c8d071654341858e800f36e470e8da31b96364470b80f5000d3ad62848e169d673f141f78fbc9d4f4a8c0b197629c8b1e248f883f69c533edcb424e25aaf6371a6e2cd991b220fac7228e2d1b8a063c7534e1f9c5238947724dc59d660fac75a42999bbe37ac14c8de687ef387c6e283f707e638726e2ce0b07f2428239ecfb31c1605747a742359ebe4c7c6e2403b80760a948cf873d0469429e1dd96329c3f429c86a83f51c3d57de29c83c29fa35ba46e34813a1123f44409557b9ec60fd47a749d7aaf6284422f89d6ab8b18441ad559ba23a4d0c79a559982b23cc2abdc45d08c62772500d5991401555635383aa9bc30524b848de0aaa33374a92554bafce1872a4bd017221e5f9c2d99120a02f187430f808523b13d967e48e1f02ba3d9216ac3eb20090b3e16782d505a6405aa18c7b922423aea9f0c463292d3ede7db94309c4711242c74df584d238526f7d5691c4517fe86e90230bfe433a5c2d0671bf60fd48274a13970a37bc9f08df49403284c27a84db1401284e50984e31a35552610084752f4d54966fd906707de4162a7bd2032686549a8f4d1e91b7a1c3a0c9c45f0325404e2979012a9e30eeca7893baa9871b14973884b0f925942a05c45d19ad37bea0583e71bdd525eb10867aa7af4f5c99c5447877659a4a0247f78fee05caa1fc45f283950ee22f83b7288d3cfe2cc8f3ea83b0edc1eb9446a733552c36f536186fa50929a4c6d72df925ce2428973073614aa989d3130e6256e2995c62d25f94c8e35f86bb17594bf618082612f914afe61c83bd18954a563e4935ea5070ba4386521f8a5e5b6290cc53303065c928eed8012e0d1e0623097f1126a35ec33d9739059a06e43c051b589da4a628c8c2210b7d4616041807f058145965b4836714b14446316808300fe554415f50d198a631046b78c70a17b30cc02c8c36a0334864181979511510b463179164850b49d43f2926505a20a127f1c5372f853ec63159829269d3e963ba86b09e7b18dc9cb4f37802600941e244f7880610aa10dc21b09ed3c4e2cd91769ce314c459a4cf3853e51f25f9d88d18b925ce24295f70e7d003e0078bf322f6272a007cbf3001e4c8c4db400f92e62fcc0078c0f86c20d7c4c24973801e2fcc232400f981e2fcc679800f06c625ca4eac4e113a925ce27089729c6b0d8c1af89689ad70d8ca7b4cf3801e1b6c1a58c0f17e633cc6b584ed134535ae1af8c0e99e71b0435b8cf306be35acc3889aa9ad71b7c41a87dd09a236341d692fd02764b848eb89a5090e269c20c89a126ea100c25d8f3299e70d7cacd89a8983f0d7c5c84c0f9486003a5f9c4f9001d2f7e0f08adc9707077c5054b1382862c4a595d43b1f6226fa549c131025e4a5208bca93022e2d2a562c46315e127be6198403189125fe4bf8a8113dd2a862319348953f42941f58dfa8bdf054498791e90bdd2a766cd920895270d7caf74a5186be2d324b5c35f169d0b6e16d8264919f0254454485586c22612007c00f0db6140436d834b20d507267b2815323ae5cfc0e486959e0a387c0b18fc8896712ccb9f8728899b054c98791d72e8912ce394815323ae07246fb4465933e0d944c4433186be09e61b18a32825b2d9c1b38a5680cb0d7cc1d400f80ca003c60786dd1076200c36d834b025a09e419884b317d601b41eb846517ed12ce032812d04f2003c60786dd1076200c36d834b06620d7c5a8806d07ae2d74232c62b2afa0f8482c4331981e1b7441a87fb06620d7c25943318ff62d5c55a8b4c84f30194992412d80ca003c5ac835f17e5019603282790a72003c607812d0d2a096c0be989d166a1b7441d8803066105f656c836516cd04b613c853908ca2cd4096817d00ca003c60786dd1076200c1988c0f0dba20ec1af872310062ea4b09896a88cb0194c4e8278866301b4111417d80ca003c12d412da93e019613c8e3f0db6003c60786dd04f2119434a834b10661f4c41d880315260c2c096806508ee0cc403683d708fa27346388143099a14ec9cc817d030244740a78f308663233c631412d801e303c36e883b1006119434a86db15260c2c1a588330f361c8c4e48c5f191e050c1988249025a320c120862f187a117c33d82ef2e6a0b0a34acc0f0dba20cc3e9879b139621546308c8d07ae1df426584cd06d61a5429d95490c661be43888c9888cb09e471f800f181e1b7441d880322f62a74232835f14a1119654e86db001e303c36e917b06962a7c1af85a110661f4c3cd883b100601b41eb8d6b02861df4266863308ca464254fd837119f168436e883b0e46200c31a9349119e178401b822104820f9c99d8cac953b003c60786dd106a1fec13c917b0a721adc1af8b83156a4b645e4427984f236d2549cb6716de01b45b94a51936201b44d2496b956601b455f44b397e22ad45f3446586d65a4a13cc6db04f218b418084650482624c1614465801e303c36e88350ff61b6c1a58a5103ee140c7d289af1222487c2cd93b9075a11941b3896b1499119623284770966475c1b3835f1e6e295c0a1896c94a362c413c4a0b94c6079c54c42798db60d2c13c800f181e220ca2a82410dba20ec4019477119f168406286351e8a))) (q (ReplayFast.packedGroup 6 0x18dcb8f528d978e2e7440c8b8a93d3166494649d993b20edc4f4568d9556050c55954ff89625dd4bac84aea9fb14d4ba954e18b6a5ff297bc53325ed25ce2988972843f16c410f48c9802e23223bec6cd0ef94a260409288a89f113ca2753318a6e4cc2a5fc0ad29f90ae615c98168c830b5c32042538c52094aa14c0b330a1087e18b821ea76b0c64c3243478dae0d1a974c7ad2e29232601188c8921b1b1448643b18d860ec2808d80b2021497e1dc96a2959f2b3c0444d6da772503c6b651dd8a5e4ed26e6c59b2cfd08961478225310a373400a80192586569435694bf2565388e3fd8e229f631adc7d851278c520a3c3c1897b0cb2552a868c63724bd2b261a68ac89f6318a49744f45a87a102e27995a908ba0ee455a853f0a82109420583fa9c470ef48ee4c2f877a170a58cc4f32b5129e60749572943b28741b28c2e8f5b0204042852884b32c64c2282588ba33c44c39425994f2174412c87ad1c462c6436b837d28da5c1482e45d194f21744580ce3f1f612166893886e8ba309647118f4884b329e43d68b192852169c31386d70d6a0c44c058259225a17423d6ce2314f21eb442c85392f8602f242cca792c461eb671187ad1e9218bc2e98e230db61eb47a480fb10b21a94bc348598db6388c371883b0e4620d43e48b19062229e400f8f4905a218bc35a83ad2472025c16182ef16023d1433b885906be0eac23194fe960361b41af90d08f5b29e48958e230db603ec3d686dd28520eb43138a79003e1ad49f38b009c475384b468e2331262c6292ac70b24aa458aa70ca790a6e5f0c58c968d0f5a1b7c188956b106643cc41a880f293e4c3412d4e23ad1e29e218ace230b290966bdf9429077e0f0418a85a722560964a70568d8c4e5a3453c565ba72e596c31996f294f3623458c8a793166624e36b83112a5b0df40bb952d20b929e658c988d0dae29e435a97bf2852169c1e083bf062a1ac4c2690ed05264fc2c46d45316326234c494e5f89c213e45014a799cbe29e2c49d8bb2339397e276925094f32c64c59988d110651dc37188351066203c879989328da0a0c062945492eb127402c8e5f14f225d2c5dc8351066203c8799892b1674c046da58939106514cc379476b0fb48a430d4a938d562a4cbb74f4581123d14b248bd8b08b1b64c3e425984b25ff24eac4f913a9588e313923e96430a0c0624b19801e624c8959845312621a405e4b01906a1f24b118b2106ca2c645804b2186ca2c82b11c8350f92588cc59987b30d9538629c83c1077e538401684ab317305fcb0d58b7b1722e2ac22c00f0c4e5a34c4957358c4e5a325a4c46330892c865968af716421174c228b48963361ecb9a8aea96032c64580586db0da2e625c8cb9116fe0edcb11587b90761c8c41a87b730f562ce5bc805916f962be3239702b157162c7d3551d88be2e2a6d7d89709e254746d75897b12e0d9cc4c5897930a0da44b458958c4e4b02539c45d14e5624e007988da85236d4c42c225009e5fcac40c62708eb1ad4a73401b840211d400d587b900e5fc420086331e6961c62768058b0ab38840ae8f66a90b0254a4245eb8bd65302a63c3b72289291635f8a44a4cf531c10b5049a0924dea912c62d0e0e1c249335053851e414c9124c739886325c2018c728cbb197c32e88a8a2e71b348b950198c5a4062c13c6353037100ca2f58018806548a17dc62d015e0bec17182bca2e745cc99c57f981de11b2ac6c1552b1a6212bf3c3052aed174612585d09d8b3b1424d4a9fa0b2413c54f98b4aa87550c13d57cd8faa132abe4d6e10cd133e61eb8cf899f733941eb8cfa941328247d757bd88a21c2a536c46314d94fc6c3d839b0769370e9f88dc2a5070994bfd9282a45734e434242a1877a0a82829c6a520a53abe9158eaeaf4f072c3874f0b8c3a187c2d984129d5f05343874dcd844a012cbf94dab9b563abc6e681591e153b067618ec0849721141254a7d8db2098453e5795815255cabb3d20f0c3929be1db83bb14dd099e1338686a3ff00b420891feaec7319c26b8c569453079c0ef8a28ae8b5d9c6dc573580b22bbab97c5052e130f8471457078a6a04ecbba90e4add302fc14a897aadb34c3c97281d506ad4ede31993b6ad4f49e484956939c3e36740ac8856a0ef380483b83f5210948f60618264963f150c58f457381de48f42b983069fa314045cb4d979c6205646cb4ea79d4e3f446dc5685a6865da434256699c122812b10c3bd14e9584e8de82712aab11a4346554380924424aa181fca95f1dac0f985948c2b16d430a5395a61e36f439f4615a3b218540419016a5ef4e5443e8526a397060c299848b082214aa6b0c1cb2e8133f606194ae99f316642f092f70b7d33de9fe91ca875733f467c8cf6846f16bcaaa85f0845f1a9c35283aa800b08bc00282369a8b02bc058866c8c2b0f448ec86150c1602d46b04d3d8b5e625a683c2df060d33f66838cfd1a052ba65748d4487d334f41f490a107da42521f9c4fd1c510fa61f983e9217555ee1e194c0aa13380484283ef20f94c7e68286371a11333698f8ccd19e90b6e14082db04f933361db83bb19994c7e1dc83bb194932d629794e48a5b149c29686f32a112ffe65a8bff06da30d2951c0c33101435605f80ad060d3ede50689c89abf1f946af86009ac316cc80b91210cd935662d986229a83) (q (ReplayFast.packedGroup 6 0x14e40d681c72d862b4eba094c0952b1a9c7548a7fabaa2bd219ac33506952986883932c8a3702143158a6128f2146c20c841301620304b77452d9d66376228dc62b0a5a146c960452d8c5614b42e68a7f0a5b18aca3c86ab0b4e508c2964a7f8c5651e4a0880552bb529863158a0d0b4e381c2228a7f1ce25e62087c6b1223e043cb864a0da9b65d3c9f54a0b85921e92417c1af0356040cba147538de6515a30bca95141a078463c4481a3aa55c21f9ca0b03c22e0c63e4215842a003c36c83f288cf379498943f3842a003c35b83f308ce120430b976f0262533c35b95b88c2f0854bd1800e89030854007826107e617cc10a800f04c20fcc3a985390d6e16e48728fb52bfd119e10a800f04c20fcc2f9864d1c8d0fce356963b0d5614e453084b5075a611c2688597282d0e7e530976e842b29f431282150d6e1b6c825834b0901085626886451c0646cc1cf821517b90e7e29c81312eea4b2c35396ba842b085499a42e5873e5f520afc15f02c23762148c4ff01f639ea023c20f052214dc59a8db7003201540238051009a61e43af81f103de0fcc170927905b2030c172858b15a65c221f9c0830c4a4b741cf920f25010a4605e862505220fcc00f8b350b4e5f5429c92d287e702f4148820f1b6e5cacc628ef10032011c3af83f30a720e7c701972e87e7083c05e8ef1318a1d7c6db804700320a44b959705010661e465f81c707e6119c32293cb2981119e1078db7008e1a2c137972b17090fceb9586251a7220bcb61861b088e1aaca3183f2873f189430b922a8523119c31586b32dc6381c148827122120f32148c4670c561accb718291247e4ad42d3938725a6381cbf6839f225a035442e904b2e46020ca19962f09fe09bc1e689e702a25834b61988e88cf36dc00c8055008e01440268dbb224a119c92d81ef231e0f7471451259b7621846db8051008e005405e96770c4a58340aa962f04de55cc0768ea708cb303c2324dbb8d66083c16c862523aa09bc82596772c5d36de10782469b534acc35684089b4b134c2a08479224930066678c0106da30ea0b3c1cb039a47320b2d3fd1a8a5084336415b9b6e059c6d2815b02ca36ea6d2c1671b4a36a24ddca1513760db44e25205b15a158a25ec7b9240912e625c84bcb1ef5cec4fb57818d025e02c7ad3c729b563ce4c8898b0806265ac78d3fd105d620e90183e32ed2620aa01d40306ad63be9e38412b1db5ba40c4959ea44302bc9104f0f85ba452a6eac71f0b12145a6ccceb71baa05647874d919b22392c1f78d98afb70f8c1f080b12fb5286e5e983e09407286c1eb8a02965b073c0d34af7a4064d0c3854ac5958a117422f8b2c958b2b1457b58eb8896549abe4c44b0cd947ce35a91f2acff14d42c8474588ae1d12a5cc97f13e618f43a453d58d7e52e29e6cfc51f9a19cc7cd52cd92de0d9c4d04eabaf92549a725c1911ee606447258eaa9eb33d647b151a38d564f5487651539cd64f328a8c53f22a64dca724d2cd22a24dca4efc53d2cfd26661eb94c681330264c0791a3050126064cc89df026e27c404f8e491301552e2d3954ab1d3604430158e58db263946d358e788d642dac72c2610ca9638e04498e1875a381a8a1d14326e5637e2a098dab1bb2d6c66e85cab1b715bc977945ab1b3077c5435463848e5caca3157678c7a359aa4bd62b292d5bbe312920f0d094d4e23d9352aaff55fc3f69556aab35564a074ec98772596a588c3d716213b0e7168ec3054a3b225e9ce6b17a5449e18883010c5a54c448792b3051e02541bd85b32ecd0de6188890f2c864acc1bc85b3224e0bfcb7751fba3f65d1a2d9c5b302fe476495e80972fe5635e9e38418b1ab14e409894e92edd33e61138cf8b1a70eec5bc58d188fa48da3dac3b90f6a50f2c67c4852021633626a90409e3711e426a8f1ab1970c44487552d8622590ca9658c7b18e2a82a62c5412989324627386c307ae15048a24bd797ae3242c64cc9b06be2f82c63d25900d9572666d83bd1a11502e01595c8a1c34384a058d54ac870c441be890e9ae7590c6b958c580a2091ac61c6590be50d1636b831106fa0d12989c31126256306a268088b17f405c310845104ad62f61dd83b9186562ee351904ab16702fc060866e950b020c542520b8196482abdec17f06b54ba6299818125d1570669997bc92e7060c24289732b81092612483cf0be9624e110836b270a16fac46c83d0fe620ec39188350f6e49dc3c040f781ee5972c42c3570632560a97ad2f506b55716ae8818323964da409895cb2b8961f636d80fb276161ce83e85dd1fed09e613c8b4a8de30a3ca1586f10d46424ac38c28f212503de14980f6b0cb46341ab4a9b8c665bea40bcc8106c62a6a321c8170c8561461dd9870b08b283cc22835f30a102ae1b180aab08b61141b39850b0af47bcb955851840a0884af89850b08b61141028221001e299caa38a5f2dfe36d2c28d8350dbd61161028221233a60d641a87fb302f0ee42e157fd88024ea2a70c31729c13b9e355987c9b2b43cc3cd84e4840b081412c985704b260d4102ca0f1b2a0d7c1b1820514753656102812c844b150c77342059b6a0ee41028d9511060894928449b877a126a72bc6d71cad3e9635b84851dae3e92bacc50722195d4e1859176a70718949c1408b8116100c74757158a763f6ab79c59b2d47) (ReplayFast.packedGroup 6 0x2368218f851f4e4054813808d1cf924e681790051eae3ef483e89391c251bae14a95bb24391a8e31681830a6650aca1a926f0d460c0437594c92da21c5c7b794850d112b9e0c186371aa61f941418401157f5c841ad4a47a5de1bf2516c4df0a825a7a3afc6592df515a64f8987489bb047c08e8b4e831b06ac66380e30319135e039882e819b032c0668f9a8173135c26e80b9152e022226bc4dd01720224313840b00a21ad4516904b29d61b8c41a87c931c261b205cc40b017253ac2fe86e3106a1f740078311178601445db8b992b022f8c5c39645286902e65b984dd044618bc26e86b52096291a028c4dd0ad22f0c29780510d6a4b62028c569178614bc028840b1732137412c8183042232fc97b8ba90a76153426b8be3280202e408a98c1053e58e22b4c05109ba09642b2824130d50146028988109b9014626e825911a614842b483b5041e014443e871b1459014626e825900a201343af8a2c8ad310042058bc317322e1c5d484792bf514862d38409047a0914be08411005913765e68ba908162e6426b8569106a1f24a02440ba8aa102c5e6962308162f342908bdd30d5102e5d48b87077214845e184dd0ad220f43f9883b0f6620d43db87fb0d7e2e1c034893f17aa102c58c971517c514865738520927f36340444521a81a2edc877893f18222f8c65a836b157e148439f853b25c663045b99727148d2afe24298768a4330445f1915b106643cc41a880f21de0964a068bb717aa148431980b90a76237c9fd4a4786c6291a290c5211e6a3824ac580888a43535c20085212a020224b81820f25d2291c1b48fb1157d32d66088be3281a2edc877825929ae234c87b94370c6614ec70490353182104465a9702a06b43bc49f8c1117c61ea487b493fa81a2edc5ae893f206a2f8c76b854d272a2ea470489b1223a050c36e88330f361f4ca0b836b229a1df418483d7309a1b545ea54179a862f5487ac3d71ead40d6a068bb721de0964a6b8b5d11a62dcc00790f506da189c2d386330ed2187481a853b196b083c65a802ca1df50345db8485179a505c5ae800f308a2dcc877883321e660245f18fa30a764aa2a0bcbcd0dc620d43fd940d176e2e1c3cb85970b322f5436c8311309950362838c1117c6456ca068311201a2ea2a06cbe316ba003c5b9822321ea18a414786331e1633f493f52d9a5b228b2608cc110a6a1b8441a940d179a5f0c111540d901e2dcc35b8361157e4a6c044800f0b36101a0cec6372b59012e0258103033a04ca9f5ce35133d4d561b5836d26a94e664d990f71b920dac9aad8cb13391e964d187a50cae022478d89a4a66b16944cf9789181d4cae2d285cb23ea04a23d2c9a5117e26ac4d194050f9a1ffc3d2913da7760d8c04489692e96303a3d2c4ff23c10dbe607899e800b267c607919d106643cc41a880f0ff6003c044831103ea00149bd89ab053e4c344d641f58b3616844d5829f135900161108297001e0c448ce883b100620d440783250112267c99a836b06de0d54141977313624cac4d6863f227a5a5c3d281f500094cd68ce883321e61aec04492e721ee26c431f932b13594cb620d89aaa62713acb2c52df87ae2a2a2f1c6bd2732178a965c02b0032091a962c097057d312e36896171b11307e60f8c4a84cf14cc949420d841a0ba413351dba58a4d52871d28521b31534b7e82eb0e1d1cd635e8734a06f402c86c85dd217527d622b8709206d063698490e2821361242ac40f582123ee201ec0f5031a00f48ed41a38a0e1572095c0f30986068c095418f808a04ca047c18f011d1db6ade89f4828f06543b68146a56b0884434529383064aaa8ffc16703f5443e2f985f708aa45e27dbc6d32a7921be368850087e70fcc94946178c2e3eda26ac4d52819207e98c886f103d440eb1582bc9e87100420485b31b513a8e88782bc9c8b061c8ff46498c923e0a695c6c50c6e544a418c55d2f5a11ac8f783c31d36440c96f47ab906210b239ac6cb0d8630c2209c4511a22104ca08802b00325f42210c58d0de614dc21082050f56559439a80551c891cd62c686f30a6e108410287ab07ed108621087350b1a1bcc346884184de1bba3d5c2710d191cd62c68537296512e625c8f428843163429785370de6559439a8869164617347519301225a108239ac58d0a6e164c39a82df0f562104373842303e61aa48c6948a9083163429b95650786333409b89f11dd91cd62c686f30d19108635698ec806300c401c8db8872b150442090de811f0e542108d2b0e6a023a940c4ab28653b467688f62a46f0c94915c143245508d6bed8cdd07c25da40148151046948ae91597db19ba0f84bb4802902a23892915cf5723a6475cb9f8fbd1de6058c70951d589b2134c4d45125817a07da88fcb6f135a079c5df43c989420f22872d67709fd277e23e89de9d8715fcabd4d979b2e3b067618ec09f6b141c2ac4cd199a2335ca2d8cda945f04c487645198a321562424ca2f10913bc679a80889d67076498c4e7b8c6643da701c47d0a8648da6ddd12b296934e62d286d11be92f761208258970b003ca5480c497073cd42d3862b0836381c06a8687088a15748b892d3030a1cfa1a1c34906852bd62d68e03223a516254ac6a70dce1a9c75493fd152a121c35786ab0d6e128470a8ebb0be20ba43538ea927fa1abc35b8ebb03ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5d244d483b908ba0e54ad486330fda2bd43fd87b7011210b48b39333134e0a9c29897c71309104e4d58005136626841ea89ab27d626a42099629134d104e00289b30a665f1c1b743d5882626b44d58253136a269436289a10d660f54a1e89a30ff214d43f389e92a7e26c496e8088882726944d586d107aa3aa44d143d59342267c9af87cd0ffe44f21d8c9a5219224321c8c0051366094c00289b3133e0e44b6f81f5935a26840fa8c0e872326a4338899f09a24fac0c583911342275c4d283b11af614ec29e88df134d0ec61dc87ed0fde1fc43db87b10e4610b41ff95bf0e590e4626889a9000a26cc4d196591341001636d800506de0e444da83b11362590c1ea43b187620e444da980317810ec61d889b10722414c4da43918db60e421d8c3b107ab1b6c00783d513410ec61d886db00090f561ea841287631b6c1d88413936a0e441b743d593660f54b6389ac87ab26cc1ea89a3314a26921eac9b3133e0f544d385311c6a303c0c194352526003a1eac413135211844d9899f08760f54b7d8c0e887718cc32b80890b36606a209c6b7133e001429a929b181d094e12989ad133e1e9427d96de84a717544d0899f287a1ffc3fd883b103a104c12986b3294e26c44c286651c69104ea9089b284a7117c875825313090ec64cf964310a900164d9800f076226b400289b50db261fa1eac00f06fa5952002c00513650ec64d9952110761c8c41a880f0112166c35e9101044224fc1b783b12e3a26821d8c9b1134208141de8e3f13450e464cf89a107620e444d643b1851e5e7c319939887235b1c4d94253935a07d622f81f5152e26ac1dc943d10021fec3e2881d0cf610b417780872a6107d622f808903ea18d4a2f971f080626ac4d382d127d509364cf824d06d64d541b68089133a3cf41a18311103a206cb1e89ac849b117c4cf86711faa26b414f89ab077232a404485ad06c625a4ba5846b214257dc147929304a508369ba8088829b083441d8723029908369ea89a4829b268422f82590cf6267c17882411309051e1eb8d28811b380483e83f1211100d631584750069022e045843b088642d2045d0b1087a431202dc861041900d60a683cf0c5600d404c8c110af6302c1d68413011a022c2c486b50aca051c02d9631078a0e442e384bb07623a9c126955b07ae0fbc50c8a0713b64e8c20184c31eb90ec6896815111fa1b4c93e424d80c23a9c3b689fb13fa21b48678fc11c2e3d741ea81b900660344079917f02560ec41269122897744b46058efb1db61b9491c83371d4e12ea19bc33702a1171e2bd8413011a051c02d9631225a05341e78c111816022c2c4858f0dce14dc369815102b60cfc77d84bbaebe1db219fc74907ae278a0a6c62b182215ec6058413011a022c2c481472d0a016c8598fbd1c263bccb188163225a1db40a686e721821b4c0a884ba829b30442bd8c0b082618ac01a8099011a051cb4290b30b123ef402d8ef31c26058c3b6963120b20eb435a86e524720c24825874913da4b342d08403319a27920a3c62b23c213ec625405b8af6022c2c48f970b1e14dc29a8136806b15ec2099139225a00d44308150806b016c2bd841322721ad435686a52472013c2d496cb0b4a2d6c2e3808d0116162460885650069032672980d1019239642618e2e806b3a9c3b6955b2ebe051c7e58e951ece00d47f64147a9b2051c2618e891f7a3f9401ac1950069051e7208f151e3e06542fc405b88261a94374857b22721ad43569239009e44b42d496cb0b4a2d6c6088c0b011a022c2c486710aca374c02d8efb219e3f048598e8f1d4e3d74a6c814680b7013c6e9814f039e05340a896b90b3a473419f98b31ca21d2477c8db31dbe3bf402d8640828f130c0a3457b882618ac35a85cb0d4a1b9c923857a8e975eac4d14695937a0d7c4d0459f87ae48da2bdc62b1b4e5a1404694c0882730442bd858901161a548b1859f182218ac34a86850d1a104c2c4808b22c615ec2c885350e95104e3158eb91816104a34ad68f0af6222c608859f8d2a22842cf840306ce2e22450c3671771222e3158c11141a15ecc48874b93e204f409b85011ded1a565528a8f080629d22bdc25904823044045857b0d075354007457b8c56007c2bd801f011a162434198910a0236bc34a4683803e625a2bdd241026d04d618598cc813357f42e6408d8116162431596130b9a2c8c2d48049221259fc1e2408b9822592c4a581350aa2154c9e0968f2602023404c9171301e09bc12c808a813318ac35a91070799023631594f3182204d4b4793010dd65a0c3a58589013215ec1e6868708d227d485c808c8af73044b25894b026a5a3c98080990c5615442a993c10d6a45c4045825904e2441c4454135929630443158683026a007c37792d123c209bc49541358c561a0c4a581350af51a0e45080b70ac515ee3158c110b121ad4c5986870af61a0a09ac8f518224c04315894b0b1233fc6d391e131ca003c1a59241026a46f409e8df71301252e2bc8b34925762cc34348a191ea46c488d488ba0ce37ec1fc906a8117228444589631256022c4a544bbaab65d6c1f884bb218517862d098e90bc11a2636186c91a61162631586b5221618ac20d8b19258115f605a80b70cdd10862c4857d08421a2265ace0107e241f2608cb350a6e56ca5c3c2411b692c662c3857d0841) (q (ReplayFast.packedGroup 6 0x18c9ef80670d664de436a94ad0cc646b476b8fad0a9a3f6c80988a901c603ac6a187750d620d443d382691f3905367608d97266a043e1b08b2a81d703ac07791ac80cf018c2a693bf02ce5d5cc334063a6f2153403391ad086e018c08786cf239a5b840a6867d0d0211a484e81d1031d053608780670a5e15348d682c72e164de421b8eab029a5d5cb7088a901d212ec35986cf01ce53dcc0c929b0a8e15a651383611d4e2cac4cf454787860ba225dc62723d90d06c4c800485d336e477683eb1de5053603391ad086e1a943098546821f018c03391ad086e0b1c90f93790a9a05341c286d7284a465486c8ed7115203a428086b7090a1cfc70492c3309a043c19a8340829b018c1638067235a487c9bc854d06960534174850109764b0c8ca91091d31053603391ad058e487c2a6814d097702b4280873f1c124b0c0e8974f238a5eb20a6c34b00c6019c8d6843726f246540a691b71151053603182c700ce46b490f854d0a5e436432f86a70a4a5d3cbec850080c7019c8d6843726f21534297952726925bf438886a70a4a5ccc96d81d1069615a47f98bd7001e6014c0a854d0e224d24b7e86a72e660d443529527069614bc29292db26f2019c8d6843703a215a47f98bd7001e598c25d82c7243e018cc0c850130ae05322b4ce0505ce460c0748bca89771534a9387112dfa1a9cb9983510a5e149403391ad086e0b1c90f97030c82140221bc54d0a5e11142259290858f0b1c21b8485026d10de21b86130eea12ec35986cf0d6112ee2978569086e15341638067235a4de45ed91950cbe4d8490f90a52ee24a0425d8133029a005c132827a8ad314bc2a68437300a184c3ba8067235a4294a9393492dfa1c44353973306a2598c1bf85731a2d151e86c86692df910de163852f0a9a5dc403391ad0a8e5bf422584372025151e8d6854d0a5e1a9c29284759cd6536a21bc0670a9a1c3c86c96fd03a24a2433442c7a4de019c8d690a50a5e1534bb890d92dfa112c16385252e6649a4944925525b61044306904b24825b2c6be8d8b07d6361a163c1830d42019c8d696fd089643642a6852f0a52063c92a860d2095063ec01901280cf4de42a6852f00ce063c0f881972e6614a435390d92b82438a0c7c0670a5e1534bb88bb50a5e153416386a70a4a4b6c033936101be5dc40c7858b06964a0450942c780ce3e9409b40dfae1604da033c54d29aa4de42a6852f08ea019c06f92152e16510c3a891cd29ee162c12b80e52af5037e03380df058e072c03393790ca60bac9438ffb01ca345a06fd8030a9a14bc06f96fc858f019cc01854d0a5e1c3c06fc6a73081019e23a80df058e15348e687110e1e1a9cb9981c726f21974007852f0a4a019c98784010c6610dc1a59796886f2f5c9928c2d182601b4c088d5e858f037c2a6870f0d4e14bc29292db239a03b4072834b2a49037e23a85890a9a14bc0e585c7015e02c406381f101da039406f94e502aa0b1cb8594f72af50b1e2a6852f0aca141c1a585472dfa1a9c35285252e664b6c1a88dc11b6a1e0c0078ee30ad227c403b8ed51d963b3474e8ed91da63b7421b82c68a8f19a4a988db4858f0b1c0e185468b8f072c9bc854d0bf2171c12b45f983960dfcb7e86a72e664de42fc88a88b134de4075858903963fec3b696fd24de07ca3b6c1cb0a9a171e2288d8103e51626075854d0a5e1c3c38886a705be149422885c688eb00d42a6852f08ea14a429286a70e1e4364b7e835103060ed4211866888eb153423a87112dfa1a9cb99858906fe4602322c199153916262a684750e225bf4353973306a25c0c2fc85890c8355e496145f98306108a2c4c54d08ea549c8ee4475806a11442c486690c1a11d22e5cb2b1469171e9bc854d231a095c8e097328b1314bcbe1854d2dc2197c00795d28af757a47de44bb8a02487a209cfbd1f660fac6ec420d977208345d54391a7ae59b21b7c65d300d08361068b8885af593c99c42a7a34e186a129c367000907d61af800581a607d44d58005072226c2002c0d303ea26ac00289b304a6217415382d683eb07d44d9825904820dba0fac85f01a607d44d896db135a00d44d4862b13422174bcd808905ae18cc2d089a513be23544d341f5a66a07d44cf414d890a149c96194d72945034e4da814d082626b499a80d31355104e4da8413136205344d48463134a4324c6f43d58da23aa2126c63d13d2496433a414d87aa26844da841313620534126836e829b26cc209814d136110f6a02947b2879104e20989a08877191457a4413882626a401a83d5935600141ea89b2882726d48648413135611744d29335072a24344d6863306d618fc28d8ef085af10ec16b89b48877268c04489a9134210ec4d5843d2c06269a21ec62b0d664f9c9f5443b8112268435989a32efe269c4cf90a91c690ec6168930085af0b5c4d189a523aa1bdcba489a909fe44d441e83b122b626ca1d8d13510a2437c31991e1135a32449ec83bb08b24cb216bc9a3134a475437b9749135226c416b89ab08c6636c99a89ac85af26c437b974913464f744d442a7933e59dc71a40d39352268437b83b908ba104c4d889a52e9243241d883951af64f8416b87ed0fde0e243fd87b70f62170c21683ff054e034a209c9a10b72104c4d687b51349104e37b89ab134200144d991e109a2104c4d184fb134a) (ReplayFast.packedGroup 6 0x4fdc1788b76901b264c0ee80d91c8e0a5c05e87b10db60d9483c943706d62034453835706220d2a453c29701b20d940c981dd1c8e02f43d881752bd649b4ab7480d852e03641b281dd1c8e02f43d890790ab21b6caf0850320d11ec624291cb03061d54c6a95ca8c871ec496140d983ba0a5cab5836906ca064c14b83612bd60364a3e42a3956e51f440c95f483bb0d944c98969101a1b8c41e87f310761c8c37b8369052e1b6c1b08f491156229c2fe95f510322d9435b853925ba1d44bf887811af64fdc49a82cd2e7207740f282a30e8e551c32149958cea54342b74993852e36d2406c4f312d108d627d880d046a3d4a4c6cbcd17462e4ca1f8b8090ff0d8c43f40b58106021405a80b72425262e159835881bb461c0fe80dd0355261e6e18d988fd343cc3f486fd2d2e35da4c2d4b30b6b6114a9b428d805618a42da828d0c3900b601695cb2f21035e06880d71bd5260685590d707ea3882310d3470355187630e93270c411e2601695d50265057e7b2815f0f1125a61b281928f1b2c1c3c68d3092cf595c19b86b0897b1acc36784bc8f13371c0b48f1489bb26e426e8a4f024a28ca1fbc78919ba0fda4b1c599077663324a5c3e107c600ac91e492f823e0012495cbd307b91cae7fd872a90b309bc34544f994860d7c27c80048a171b5ca1a837d28da53540e988590e190b5e60c82d70a1645ca47ec5532f4e5b1216fc2df1e1d23d60b3918e919b059cba041e3919a259c4c481e3132523365148bdf1445232602a91e4918318b4a6848bd86be064a450c5a72cc6552c6a2910290cb137c432488baf8e046c299964a90ef060c55f486da6f6022242dcc89179d19163228199084517e62fc93ac88d316e4234885b0c4a262c4cb859b10c2261c185898f0d9a21dc9af886d131a13ec1ea93c1132a26244cd943d07ae0db48608d950ff121de3e687c70ffe1c74a1e8479132a0f544c6486d93164d7c4c684fb2e0e47841d183e090b711a48f6885b0de614dc29a852f200e262c4b38a27131a26447e387cd0ffe50f44ca86d123c206f4b5d84d1133663cc4c7854322b110862c3842088d318b4b5586b30cca18b42dc83c306021a3423497c70b0a4784c418e2900e652440fe45898b4a162242fca7b07720eec8038a69023a2de2269c54109a65ac242ac6d10dca6374a9247f587ae42da3f8c46331bd1f9e3e796be8f6314e424293692552060c1cd94232556586a25dd7bf097519160e3864487930e741e447ad8d7e21da3d3c4f52aad1e96031981e866f042c19b46898d7a1a223bac5a52f0d03e60dd80f884731894926421f8472087a3b6c02711911d4605c8be08d43154c91245d18f5a174230ac5ad0c291a0e92e86992b4503ae3158da701d60efc625465fa602184e1208b008c1b306c6a7836d18f1171e2d093768ae7129c1e1454d8e461f0c3ff87970772165cb2d42d188d63d8a0c9c60d17862dfc32f808903262f1c31b85c70a9a2ef20c9c2d1177e2adc14f857305a22efc36a8bbd0dce134400286e90cbe02242cd86130c1a2f0c5bf845f08d60ee40c990a11c663a6c7818eaf0cd305647b1461390c215ce1688bbf0cbe022455b8bc5001e15cc309465f96d635ac3208c1f0c1a2f0c5bf845f08d60edc2e383c321411906b7c8ab68c270a7c5de460d956e0b445df951105a22efc5b588c1011218345e28613183e33c4bbb86408c2718341688bbf16d623043098641977a5b6c00f8d6a8c2718345e282d1177e2dac10a8d6a8c1b2dac6b58ab70c5a5c8c306923f183d18360448b7f175e2adc31682d1177e47842688491076e2e443e687c32cf61164a6845c785a22efc14f8ab685a317545b582d1178e171c5e28f51106643cc3068b55291e3e8c319853b156e003c314828f290e49fc3c18bbd19fa1aacc2292a91e1517e62cc863d1096213442787fb0fea5c5a2e3c86117420f5c5aa85d50b8d0b461688bc3156e5e4c30680890b422dfc1688bc30bf22ef43cb87f90fd22adc31697f5060218cc34695732d2e038c14182be8bf317e436782d117862adc31685d52cce4a0c12092270602550a306c8610bf32adc5e286bd0bf2307c36f88350ff62dfca9d8bdd177917e61688bc316d62adc71f8d6a85a32adc1688bbd16fe109e2cc845f077250f4b8f88010ff618cc31a87c5103a022433d8629051e0bbc30f95310802021c21342d1956e2dac5bf845f152e2adc04485a10c6a517c2018baf05a250b22f5c6cf2a59171e91589a8889b1b44313844d2655162636886550b9d15ce430859b16fe2f14af0892f0f2d15362cd971e8a8f2334bdc44bb8a4236ea23ac58b2ca510de78182c787ea3bb20c7c3e519ba16a4a08414da81e1fec40e87f921e618f49d68f1728b6082cb89867681d74e4c69c813e80cf18f499440638a9a018c7ed868300cd037e77797e51d41019e03394b301be018c36a93791f5a438c47340df8a5e1534bb880632e0252b494080eb029a1dd40998137008a1adc24280df0bd50536075806700c65c0445e80df090a1402075c52f0a9a38242948183026d037e031854d1fb64ac423a406790c2018c7d693790a5e1b54359818f21c61dd475d94ad0cc6019c45480e5241215346a18fa901d65c2c7ed93bf01be519c9ef8ed7202617dc1a8826923da0aec318814d144e5d120c7c0631f5a15347ed90130306))) (q (ReplayFast.packedGroup 6 0x244c17a890b085620d43ee823d8002003c0d0888500ea01e403e80bd06222cfc47b825924c608f4122890310fa1a8c3aa442b80020e3627c86e285eb4dec96a9274853b241c0d0888500020a74485810101b222441888e5704ce243c48e890306d650e214ec8ab034222148958954846314f4873847d0d920f5c26d8b38800308c400094bc84630d9c00094ba834b22140d0c3671155067e54d88c68003000446b800106be245a000c6050001066e185865a8147049460f40018002028c052c36112aa2232051c00111220d9445540098c5e3622000c99700021acc05280090d9e57ccafc98ef051e028c1a78dd680130294004899700021acc03b807b0336067cb2f81a11bae39a41a781a5082e63bca9886d32275069600080771c5a01ec22293fd1cce06bc727856b0a72307c4398125032506861a8828f034e4ff420b419f8002265c052819b221a01dc0048e2d0d66028cbf78c0b0832105c4d183a708a24ff428e9387034e067c1a998d70da2231c874899f140a339c0929078833f01dc03d8e6d1cd21be473140a380ea54c4147927f1bae1144051419b80f201dc03d964b0cce0a3c72140a5800201dc004899700fa01ec732859d06a205ec73f96af014a4ff40d78e550a3a066c28c8e8c833701f403b86f91d22112c745856b0716241a052c00100ee01f42ce807b1cca0d4473f817b051e265c03a855f03423a34be383030a3a066c7378e55071a240c29f89068013265c000807d00ee01ec0048e650b3a0d44147817b033e39fcbe380a52d5e068603b807d00f639948bc855f1d223a3437c87bc814b00042ce807d00ee265c03d8e6506a205fc0bd80b12d1201f403b859d13c239540a785591c763a34502815d104e367a004c9970002002405295f303425fbc20c83a7270e06940d58539294106964cb819f2f8e26944ce829d1299068603a828f145616cc6eb40a580ea105ca98828f1bae028e0bd8e72801301e403b807b13c24ff4721828f082d000621581a1012a025c14b86b30146002400080a500ea01e403e807b11c620fcafc8f7905660abc155848d034a3ddc7bf85b91ee208c43bb878f071e0bd2246c0750d660684215883f091a23a241fc095012e14cc5ed93e7107e0acc2aa835906fe22a2246c075012e025447186b300f201f403d95f91ef20acc91f81a50919238e959828f06320d641c0836e891b01e403e807b2bf23de47b882ab1efe0e3c478890311ee5dfc489442b834201e403e848d0c5a38fcb91851d11d610ac492892311e2248494f853f0fc21f8c404885124ea3e8c49388e306224aca215c42b11d123ae71f862d012e01e403e807b2256222c7bc82af269d10ae03c807d00ee10ac4a18c1f24c60ef4967442b8856240c472c35f117110ae03c807d00ee4a7c29f87e10fc61f0c4048851085649d41de88f712663e8c959831111c923a648588db86be230a28ec8db12391236246851d0f7b255c4a6892c8a3b0684246851d012a025c3de88bd120d1ef603a807900f61ef49598629051e1ab418c846b202e3dec1ac98bf22323dac2b58f7c8f7b01f449e8921213e249a28ec07900fa254c48a896512924a7c29f87e10fc620244288fa311da0c449e9835b25660dac157895b28261dd4463448d8342123428e89151252259422e87bd06d60db49e988ec8f7b14cc2358095012e01e403e807b1f1a3dec7c382e3107e113c0ec95348a3b025c299807504ce20fc38a97250a7600b424593870a3a23c4489899b1239147646d807d00f6147449388e30d8e0db49f9451da4ee266c3de942f11d5123629981a1012e01f403d890712a6255c2468267107e5c944a8851d0c6e4abc9c3880911d2213ca47448d80ea14ac246848b0059185630a840891a30d7c468494d80f201f403b8965129a2504938927b23410a7649e829d122924f603e807724e2266c3de87db129d0a7603c894911da0a7449e48db86be236a146c095012e099c0bd817f051e08cc3af828d0c2a525a4d2c6b300fa01ec483895112a6255c9578809109e586447481830da60c44c6b499d80fa24a44968927213e060c49041a1834226724d1d76f2586121c20c49a180c657e24cfce611d2e177474346058c0a4ffa4cec60523d9266e03e807700f64aec93849978d6618149f3499392062474031890692d318acb7180472e050406c22800f03ba1adc29c929b156e25a408b86c1020214ec00789930dbe20d441d883d0ff61edc3d987f31e8a55aa4c9c3b900d23f6c12d496981b261140ee896915e2264c29d88df15de14f45764993b08a03640078969158e2bc40ee86c109e614e435b913325ba2b124b4d84503ba14e435b929b001d229e3558485090e5692212caaf04ce2df20eec1dd001e036436d9025114e25a46198ad717d20ee431486c108ba01a43708c4f106a20ec3db854d084a52046294969b17a2092453c6db204a4afc4128c1e8f5b099c61b82a3a4da229c87341dd86be003cc228193054607745bd826716fa49b43d688a782ea10046d441dd86be57c436f883321e6003cc228819171a2d3c1338d47173a5bfc82981dc901b20640c9456786be2e520eec00f0db634343a8846110321dcc2b38b9481b320340ee829714620364b3b896903ba229c1b28f5092d303640ee8215114e0d9499186de914f20ec3918969101a07741b28b8b17c6) (q (ReplayFast.packedGroup 6 0x17e000805e8a3b0004b8742f780020bda0a0c00102811466000856c814f0004053451580021d0226dc0010e8d12ee000882a891b00048b7442b9a8a0f44be4844b2f5a192a161c46326350a762a8881e83af5e745eb41d38772634a010c6cf0dee0a7416181d705ea1b9c26886e910ba09d418294f703a64734a9383810d024a1c00880810026008403f813303e6364444441d38dee0a740eb82f529ee1b3c16186e710ba074c27d8f4883a71b3c2dc81d70dd21b9c13a8ec303a50bd69c9826b0919075e17a81d7085650f45be442b90021fcc3e782c305ea2da437b829d0d9e1acc373800509a22df41dc87a7156e13ecc068975171d0bd6161957483af0bd436786e703ae1bdc14e93bf0c9a5f7c34542f58586096a0ebc6f7053a109c1c786f7053a109c4308381229618cc16184bb03ae2d4c60486c919f1075e17a86f7053a109c4308381239a075c0b3842b1c720d7c0a18b9e89772644565859f1615109ebfb93be83a71bdc21341d183a2074c8e6448d8d9e60fa161c6f7053a230437b82c3084e1b3cb6e86f7053a1e94359862d0d9e4efca9392571c4e1b9a161c2c330425832161c6f7053a18b4c1197691c7e1b3c35986e711ea5f7c27d97f506022174a21846d0c6650ac07480e3094e4dfc1618413050608844d7969725aa4bec24683b91971123699992fb1a7d109eb0f820e871f2ecc1af8c6c85eb123400242d18d9e1b9c37493bf0c9a15fcc4f983c853b0bd414e82f505a20e3c1fdc35f171d0e3e17a835f05ea0b4425d820f000a13bc45d83bb2b8616e41b1838f259228f43d7881d16fa0f0cabf845f084e064c1ff83fb17660f3cb6f947f0b0215ea25dc3bb000a13bc964881d0cf6117c5be42f5a4d631c416882f516d10d0e2f5837d06850bd6624820f138613bc092836714b230dcb2c94f118d25d2c63742d185ea0b44246c35f13850bd600282d1841e0b4415782f509f655bc5be84272dbe2eca17ac19308c613d45b486b306c655bc94b8a3d0fda14e494d8b7d0ff62ad404442d1841e4f7c17a848d06920abc168814306be2fb2168c20f0d9e47a465b82d0891b0d241ea835f085731645f6859f18d90bd61af8c58855f0a7463842a3806a3d2214ec35f176d097636b837d2c8653546bc81770aa20972131c35f22c908f61dd830b0b324102107cc7506be2eea0d2c1630349070e8f18966834b065401c81b90e5a0d848d240ff8d3203fa0d0c2b11b6d04ae8078f251f324014763900b038615ac095419f8e06186a0a6c6cf24de212206bc28f1c8a4aca066c3b92b124eac2de40c5a4f643f2052c001029901f60fa89ce80f74f149b5407782be204c49c8cb507e236849a5407581ae033472d4001833e0d840008075106a1b7c35f889500f601dcb21800100ea20d436f86bf233a250203dc07d00f6067a03ec075106a000436086de80f70d7c4514075814a123403a87dd00ee067c000807b032621fc13388b7054622e203dcfb100ed01e625d8aa680eb01ec03a80c500fa01e43ee926300ee2484456836704ce221a062c19f06c2224a03ac0c5014a01f403c87dd00f6498c03a8077000209641028267128901d60cf835f0fba01dc03a88c30a4208f2062c7b705ea01ee0cf835f116101de03b8001018a01ec93a40c5a2f6067a03bc00100ee256412c819f06c2090444d4077800201dc03dc811106e0e3203bc0c50002003c0d288c700ee068494787a912bd01de0cf81a5118e0a7446d8001001e1b6403e807700f61ad42d28cff04c60c4410798d7203a3a3c1579278841f18ac2d280991b4e33fc35a8001001e1b6403a807d00f60c444228a4130c2083c80e429d91a2067a0d2c07d00f61462062c001001e0df428a84db118e10ac41a880f000201ec14e80c503490a7614e807d00f6258428cc5a10c0d0a76000800f006a534c0bb88af0c665804441807d00f60a7228ac4db118e10ac41a880f0002003c03e807b12b216841be985b0c11136e2158835033e236c000800f09b650d4000819f001e0c4498884770fba01e403e85190a76147c28a88e48a330004a69800e89b700041be800e891b0d7c0cf40a5814a067a17ac07d00ee4b1a14ec5a10c1108f603c807d047906963ee87b700fa01dc14e894700c6069214ec07900fa144c23e893a834b06944a84245851e228211ec8b124c622e20d2d271124d067e4558955033e06920d0c00100fa01ec939919c833f08f40d08915000201f403d8245106a20cc40790f3053a2474957891331960dac87b93ad033d0a761228835101e1f7411e81a1122a000403a807900fa0c44b21946d3016244c5c2828b120649d44639263121623dc8d19310848b000436f86bf11fd08f645589550002003c11e890b22560d9c442423d80022384360800f00f201f4c2286df106a1f7413389030a2611f447f41a1800201e403e81a1110a08f42b28035121622ac4788365112238fc12288f71326227c72e424580021bdc11e8245001e068444285370de10916455823d0342221429b8075048a18941b28891253662ec34f8301185654c4487809530950916455823d006a242c2b281a1110a000403c807d12260d9493a88911022205471f88370fc623dc8ce9263132508f60008245047a4ad4485810101b222440d0888500ea449a11ec913085620d43ee880f24ea08f44854245853a) (ReplayFast.packedGroup 6 0x90c10e862b0546218417e830529e6197c1e684a72d4e4b4c5c19429241d032602d862b054601dc01a8f4d29be13fa03bc05b10c2087403b851b19fa0c1401a846d031d01de0fc821d0c562184075968500ee53cc02d82fd04ca0a8c182865f006a13fc2d581fd031e42442ad80c92c1a054a064c271140a26ec7088f551f76400c04e923f2e76032407e427184e22ba46f0826f0ba60d762558ea684e338447aa815d1f75063e02d8305006a18ac15184ff0b5607f410e886101d65a1420d827104de3d342e998b30956054c0c7427180b600d431582a309fe1ba43529411094e2cd20fcc1f900b60c14315865f05460f7c13786e90d4a50441ae827110a90d76848937c83f3016c182862b05fa0f7c137865f006a1ad41ae96e303f1156e83f907b30e62ba21aec65f0c5653cc37586e90d5246341ae43df843a03ac01a862b1e9a4ff4236905480ef18ac32f80350d6a01dc1ef8f4d2dc607da28dc1cb22750f7e02d865f0c5609bc3748271054601dc42a80350d6a42444b4916085472104968421d8cbe087203bc05b0cbe00d403b826f1e9a3d220c7d4071d4e281203bc0350dde13fc02d86e90d4a5af413894110dde0f3c43080eb006a12ac03b8dad02a65834a924077800a0d7c9a5405b806a18ac3468a7900b618ac3468687089648bc6d3818e80b718acad8865f006a016c7038f4880b701dc315803500b61b941ef8869054613fa02dc27f00b60a021efc62b0d1a1a1c225865f006a488410e866e80ef01dc01a865f1e9101de37386a525d618ac34691e128220f7c9e086870a364b44377826904e6218401a95732c1a48b40b5815300ed152680d902107ea379a1d8c3b12f110f36a7285d087634c0435683b12c7616a4b3398292cb90ec616a8035076233f498096771f6e007a1d8c5a505aa1ab4546862f2f9d0b5631783b12f121ab4352963b05aa152438783810e2e0c0c1e680e32541152601a96350ab5146ebdf857c876b18bc2d3828f25a60ed2222cba518bd0dd66808bd70b420dd221acb7901124dac5c74375994a34049b58cea85cb019c6279673053e00769288c4d18660bcc62a8c470d7e0074a8f8c50803b1114b39801d2c86315a00ed673003a099c624401d85e631541c6883321e65654b398067189e007462986330c6e0b92179c8610889019ea3e801d18a6019c31e8c570c6a3144b21844480cf1114033886118a9019e28d8c57088a0c9400e8c5311e60e3487b883b06d61c8c188806715ae243c1aa8b2118a1019ea3a81c500ce541416582f3086a15b41ba451b8a923154a3e851b17ba313228dc445064a0074629859916ca182462a838d2a8e0d9441d87230a36178c33b867501b6282c164877a8a37146c62b8b65003a314c222836515ae18d4b218c508a9300742ea84450bd651f228cc63d0b320c941c685e328ea019caa390f71076282c40187230efe1524a82843301b6146228dc599003a314c31e869e888b11146278be90a3626fa2a6c00f28fa15343298c4c8a9b11146278be90d961b7c41a87fb317a503a222d673003a314c3258c4d088a31545f486c118661b7c41d800f0c521532325c29f2ce51116679864b088a4f7a325c01d18a6192c60f846317d2315c363867b18a200746298b6506ca2b5c92896fb04ce18cc8328c488cf72fa4363801d18a619ecb6a464b99e6192c62b86d1088a1ba2325c01d18a633cc626864b18a2166c31b869fae3e30ca325cc4717d226fc0a186d10dd22d9467985ad0386192cba5813716563a92325cb65189a2b5c1138f1f259637d2172d6fb18a100761728c4d003a313c2cc864b18aa548441a87fb0f2e30ca325c01d0c12313a172c69f0c961bc462a865f10ba0b9462846f197ba087234fc01d189e315c361864b183e1a7ca3e88c12fea116431986fb10a21fcc2b789bf09be311a34fcc570c96307c33dc541188d194e89592508c97192c62a8035189a0074b64464b8d6659cc01a8c4d0cca2d941e198bd026e2cac776401d96ca546400e8c550c9600d462688f90c5a0c040de938318ae3144c5e9778803b192c8f0843b09a2314443082d118ae194c4df8c4717d230cc00e95071891192e47c864b037a194e316947c8c972d943258c512a225462325d47d0bfa315c316829f189a166c3298c550c96003c11092fc8ca70a7c626862d0bfa315c5b28c1f0d662304bfa844b06ce2954b91888b18660f0c62489ef14c20ee429f90988c974ab462a460990c22fa44df85d50a35157613685888a37167c6234445937e1b3c623834917d247a40a18c4d078662f47a742e58bfa3d2216ac65330b248d2151c3c10c5655f401a986304de5e54ae5421d808e0a8a089cffd05aa378a023c0472dce0874c578e7105c9011ec57811310d2011c09b4113adce087432396e70b4e5efc434841b0aba5bacc348445022645c40ea851a8abb50442ae841a8c0f322c8b68c848b7b09840e797a080a3014453e8db52432502c7904051943a36d4304838d106a1f24028860706be2ae45588ab3314a2aba028d00106d6602c1c6883b0e460d9402885bd22da1da4044853b2e31182618886b50db20984ae787b927c5181e56a8ad726be2b62302c6af06124e7c25a45bdb16e2dda2cecac31e7a2aba2bdd0eb2c0a2dda2b6c7a309b5000600087808ad70004410452180024fb228fc0010ead)))) (q (q (ReplayFast.packedGroup 6 0x54da03cc1470ab6011c0a3869d00f2189c8258db480f307e409a8079046354bcafa98a52bd508a61b08aae83f304d403c86d50d9e2f5c0fc8b89175610f45e741f98d9e04d436a8079008e2f5c5d58b89006a50fc3a84135826a01e427681470ab607e409a80790dae1b5435c82292a5e089c94c882515da2b1c2dd8ff0845351bca9797a904b507e60a380470d3a189c8258135033f2e1c12c41358daa051c09a80470d9e189c01a8bd700f21a74825836715162aa453a92df287504d60cf86cf0daa2f5c03c86d707ae33341e19131212a1f349a1894b0ffe42b47fe940f0bb204d20cfc6cf008e018c66486d517ae01e436b86b91826347c18585990e3a1fe49a28cb2828f1b5c0078147033e1b3c36a8bd70bd6011c0318cc900f21ae4666813503f245dc185831f288e304a09acc25026a347a0cfc6cf0dae003c0a3819f00f107e6031800f07763b14a9987c72a8a4c920cfcbab0ada2f3a0a3c047006a01e403186cf0dae1b545eb8cc9028e35d43a88c2d1a5a1684aa287c726be335a0a3c147008e1b3c0cf808916863f8ca34419f8d9e011c031814719921b545eb86d70d72018c0cf97a50b420c2c3c9880904624e9a0cfcac11fc652ca0a3c6cf052e574a03cd47d00f22f743678b9b008e01e47f194ec80f3011c03186cf0dae1b5435c807917ae33245cd8ce5180e33d42cc830b10521a6c3c9879d0fc620240cf81471a022e6c1858ceb00fa32941ba914d04ee43f20cfc6cf00f24cda0a3c6cf008e01e45cd869d20da53b203cc079008e1b5c00798450a6e1a7494d947c80f31b5cc45854c808f051c36b80790a9a0d7c1e681470d9e01e435c86e10dae153460f81dd001e1a945c980470ea22de441d872308c261ec87583ad2e9a2ac203cc6d7028e077436a82290ce201e40cf898d1791067e0a386d703ba01e4aaf83cd028e1b5c0ee80790d721b8441a87dd0f9207e402c835f033d07e60a386d703ba01e41b381f91a1649bc54441f9828e1b5c0ee80790d720f343708835252a0d7c61d40798d720f340a382290dc220d43e486d70d520a9c9b9831d22d6049c20d80792956557203cc8330fa6003c1b2849506be07e403c431d8d721b8436b800f03260c742be42a78d720f340a382290dc21b5c15384fd032515f63528b7b16c6476c1b083ad2e9a2aba27ec00f063a2d8c507836108490c761db987a854f051c35c83cd04521b84419879b106a1f743e486d7001e1aa415384992b26049c20d835f06ca0c7427e84952e6e623403cc07915b913f661c8a530f5a2b5224ac35f11ba62345f7441b9b9e0d7c61a88fb31190a9e12c822108f251bc24a8dcf06be61ec61a42298dae051c0ee800f079a0a9c20d822908f213f4023983689fb11e4c51441b8dae003c05c804717622db4937925284530f340a386d703ba0a9c1af86d704521f2424c812717e61b5c007804718e249bc53142a78dae003c36786b9054e011c12c875104421b84a37836710661f4c1af8c7d18c607e45fb42a788f61b5c00786cf0d721b8441a87c90fba125caaf819f054e18941af8750854f1a941af80b91746191c153419f9876317429e981321cd011e20d8046829b526c5d84147833e1b3c36b86a5028e301c602814d09fa30920a6c6cf0dae304c36a843d17ad051e36786d517ae0f340a38c1f1a3633140a68cdf1a95053635297890ba5051e0cf857d028e1b3c34e835f06ce053431693e714c9051e2e8857d0616067c36786d517ae0f340a385e3029a49bc2ad85eb06ce4104b108aa28bc71b3cada455b8d4a1aa42ad44fdaf1205320a3c6d50d9e0f340a38ca51a0a118435284fd0ba705340cf44fdae9a337427e8cfb31cd051e2e8857d0616067c36786d5079a1ae435284790ba60534ba68a9717ae13f423590e119ba42dca2081468ba7067c35283ad2e9a05322e8c57d033e1b3c1b3926f1515067e2be86cf0daa2f5c1e686d70d721a94664819f1a3633946898cb3076e1744b0184971a521f3431385d30f861c8cb2d8d2c833f1b3c36a8bd7079a1b5c35c819f180e307460b8c050a7a26620cfc6cf0daa2f5c304819f0bc61ed465e45e38d9e1b545eb819f0b3218242f1857c84630d7c639419f8c121b3c66483cd033e33ac67a8ca50a7a1b3c36a8bd70d7233ec118915f314e10043eb8d012dce1fbc6bd8d04833f182436786d517ae067c65e845d2839067e2be86cf19121b3c2be86090a7a0c2c36a8bd7079a1ae40cf93db0b42334c0a394c6833f182431386cf0daa2f5c1e684fd2b36067a304c57d0d9e332436a8bd7079a1ae43528c1f198a18242cc85a11a9635442e984fd2b3611ac87087f48c130c2c1db93888bd716642d08d648bc70c2c9ed419f87ae1a9429e82310802067c85f45d3af12011a2e8cc131a3e0c2c99f45aba3121f1c19084988afb1b3c36a8bd703262eac5cd857d179e232c5c445a9a6c644ba2bec6a52f121b3cae9456d9e3602222adc90f0e0a1e0a25cc647290e011a20dcbc107610f7e35286a904660a3c4bd8a2b1ce50f3636780fa8547499c9414271aa9e2aba132c50308d643845009062843b3c0c3348e1c83f34c1493693390ec65b320c7d0cd21b614247c840fdab6e1c3a075c005146e047c5bc405b80b6197c01a80d51e91032625c844500ef61cc846405b80b6032413786e90d4a504403b938f0d52) (q (ReplayFast.packedGroup 6 0x2b3a021c13d0cc9007616197f28007098ca498003003a083c0218b3f1c7e5a0400e949304c6000c10780431c7e49aca4980d90d7a1b7c41a87fb287a0a3206cc263000600741079493008638fc11f8215163a0d945d9401d8006098c37b80d9003a0a5c00f9680803b036400e949b041607b200ec1ed01b2524c00e800f04c644ac5d841ed81b21bdc0018263003e2c6a06cc13d29260074007800304c6040429b92dc803b561c00181ed01b217f41d8831129260e3441990f3106a203c06c930d003a0e3a0a6c38b283500760a680d929260e3441a87fb0006098c10a801d2f6e30dc146c35f16f900761fd801c83db04f406c85fd29260e3441990f3106a203c3fd800304c60c44b71862b15de4c3458d97b7163a085457f40d983da563c09e826303da524c37b80030c4a412c00f828d01b25a02146d5c315b507b609e82630416000c3169493071a0a3482581ed107a1fcca498d3509f2343cc50941a851b04f4146800304c614e496e8c6e855f0dac73d428d8416524c1c68835051a07b465d85bd011107b600181ed04c50a3600182632222449c69d420b97ba524a001d4932cf22f74105949300060e3441a87fb01122ec455a8b7c8417524c001838d106a1fec1af8c6b18de2ad461b4003855e524c00185d304160d942e88adb0bc60a3487b87390c665bec636428d920a1bdca49836b0519178e131820b06ca174456d890506f117461af820ba926174c8ce883321e62da4ab785e316a6372410586330ba1178eab788bb0bd5174e10785d316d255b41b782628ba7098c107836506be0dbc56d423f8ba60532001c2630442178c29c94930ba618241af890518d61a4caa38365022a31b456d85ad043e1024314823f051e000c1cd861c8c1308842e98bb129262df41dc933b0d7e2e7a2f1c5d3292604d410786bb0bc60d7c5d88b8f1e562df22f5c37904c5178ea498135041e1aec2e98c6b05ca4cec1de8c368ba7524c5ee85d324d5176611d85392c82000cc5c98688ba7524c5ee95c28ba35bec5d945bd9c4633a20ebc6330c7a075a131c26306ce0d8c5b4426384c628f22dac20504420e3441a87fb1b6a54dcaa3937b28ee544444143458b6a08141a38269068915f619285b4851b003c147862906b25fcc146820483cb036c0f285768adb07645d393168ab7097c454454da63e3402285d5e505b504f635986b7027a14046c744d589aa18fc31a8d6889fb356c6a08d5c89ab5d9c6b1407b80f64d7225cc6d1077e572c69c98630dd9106e29f841a892b204421ec47b2a2909168958244883711ec9ad43cd82ce578c8ff431f82865864a0a92b88587025404b98cb0622612c9598a2b02fe4762148c2c30325077631b81dc842301cc413925a83db444489341dd9022213442341479fa609d46ef41358086051c09a81dd071a20d43fd93bb110507760219250826b010ca9b86f1008651540a381350086220c5c29476828f1b6c0218147008656ca09ac07903ba04d432b8f35223a51ca09ac1dd026a0a7c7a441dd808654dc0219251071a20d409a987c828f2614b218db4821b0c5ca854043883607b409a831f0706003c03c83cd028e08440ee86b50b4e090c21e8043005204341d68f111e6a18cc78c82230dc620d441d87c90e464e5cb3890bc821b07b40078e0703b9010e03c813503da003c1c183cd028e106c10881dd0d6a169c121843d2dea189c36d965d30d2572c1c081050d6204349148ee71c9a19749e587090522010c0708d168523069c072834b052110f68e595cb148110d6121825888370f340f6800f010205fc0c1807903ba61a470386b5108a0d4c9f841dd83da04d40ee83832a5d0f360f6813503ba0e0c12c952e8707003c1b7c28f0c520dd4160953105fe08fc1b78da9010a238a1b7c28f0c520dd4160823f2a620bfc040836e86eb01fc04a809711c60dbe0bf817b06dd0c7e0f6800f03f204d40ee800f097254ba0fcc26720a507b60f6964303f204d4a3e952f04632adc06c8819228d07e60f6946d052650d40bf8fcf062201e435a8259262a381a0f6c1ed17ba07e20f6c38d107a1fcc41d8723106a1f7409a8079046251b41be943530160a0c0ba81ed1996557ca4a84e9132a118418ed85f187507b61c68835101e04d40f682e506be02242cd843483db07b41c688350fba064c4068b7d2bce4cf20f6c38d106a1f241af8e23187207b461f84e926e60c8487f42a7ad2202e2118c1f9026a08c213bc3010c5a46fc84e42318d46142a0fcc1351e9107b663493b318d504d60f6813503f214dc007929b0db60d2c6c141ed83f207b412e421b8a6e2bca0fcc1f9001e04d4b9a947d0436091cc52823106ca2cea123d5eb06ca573210dc13503f2003cb9a952e83f30df4188943529aa14ec031838d106a1f243ee817503f205d41c688330fa620d43ee806306c20b9410d850f18b213542de8c6c83f307e457f8b0b26be2bba0fcd13f0a1d07b609a807903f207b41c1838500f25c6c01a853720324444945928511521a84c3c97d3276a04e20fcd71b0a6e018c00786472fd618943858f0b0aa60d4440f81f12fd255da0f6c035026a13e472b989c826b04d46da41478046004cbdf8246826b04d4b218147026a018c03c837d062250d40f6870d0b7a5daa0a3c035222218b409a838300f25c6c1c283032aaa22a209ad84517ba) (ReplayFast.packedGroup 6 0x2184166423fa78213ec0398343029608fa1a1c0630d9e218414f82cd827a09ea11fc13700e60f0ca60911d046608d413d82b31dea05f40fcc4371b7105f642f94dd13d9052e2bf80e331d611ba096c363019904a62468d22819b2d9c0948c61059a033402d8c5d02fa18b461a836714ae194c2e88e3f0006316c1728403077a5dfc633853f1d6221ec26891e1088904a6066817d0c5a30d45b3836714ae194c2e881f91c7e000c62d8c672c520b92066c12d047e31840be82cd019a2fac25c834318cd03360948c5d047e31842cd8c63186a052c62d84b918ce018c0018403019912e60948c5d0b36318cb518c3482972d9c0948c5d047e31842cd8c6302fa30d416684b90c860b9435b82830d72319c5739175102214ec0a595148d7305f40948c5d186a0b34631864305ca4c4c4e046b7913a14ec9ee44b9986a318c230856518c20b340018b0d0806319cafc846b219508fe631817d186a0b34480974b18b61184147826706de0de46338beb047e568436386ad2cc618cc89b412982fa04a4895812c82531adc09640998c5e16943ba8d89013212e48f881288d6f1adc61a8c6318b61184630817d0c5e0a7c22285a1304e194c00146b782fa18bc9ff82cc8d6b189c9ff42cd859a3192221c80f0ff6166c86893b8859b1b6c2218c5d059a0b947ef838d276220d2166c443059a3172221cb6706ca2f7456c42cd8db61ad45b340219af65fc49fb8443059a008235acc650d6a31841c688350ff64ee41dc8c348d6b04b429c83650d3a2b62321c4850ce2190c38d826711be4f0c97084ab09f611acbc542a380c6000a09ec13d05451ace09e88c88d6304f492545b7827a16da2a3c13d0a8d119e09e84668d4304f4a25469f827a63d234ec13d25351a6e09e906c8d2704f4a73467b827a5c42125c13d049519e609e93c68cef04f466a466f827a389a334c13d2861199609e91e48caf04f48544653827a4f9a073c13d01cd192e09e980c8c5704f4bdc461d827a2902304c13d1d7517ae09e8d568bd304f496e45e3827a17a22ecc13d2629174e09e9238820b04f408245d1827a412a2e1c13d112d16f609e93568b3f04f4a15457d827a4c0a2acc13d299d140e09e8732842f04f410b44f3827a1ee2259c13d23cd123609e8844885b04f435844298d9a5ffa08ecbab023a2a2a212c35f05c9098e6da8537105d093612680370482098c6da43fb888e24aa1c1c29106ce0c765368a731531098e01b800f0c4e0934131831d29e60bce1e097bf05e50c7601b8e07001d0bcebaa812f0bb1098e5ee8036849b096401b4235827a1bd20cec463033903661af8b8a806f08d406c8037027a0404c22800f20da045c3609671236a51f211ac03704c659c413180d9049a08d48ce88330fa600dcc22800f052e2754528835f000a2dec0f4842484c703641268235233a20d43fd88330f3620ec39187b70d7600dcc2281010a6e0ee403487970b86165c34b813d001e0d7c96e840b2cb6117c3148773085a045c1c495490659093609e80d9006e0404c22800f00c641b4001836106be091c08b8c0f2bea2cc423e8143077201a4522971504b508d606c8037046a397c371883510761edc391813d308a040429b800f06be55ac96e823f1716102c31486ad1d9108d600780d9308a04040f2d3712b8a235201bc0d9027a0404ae398450316003c8368a430dba20d43fd87b72cde0ee42e1980d044600dc22f87ab0ee5036606c8c5d01b22fc40f28c7709e6271c36d834b0a0612ca0f2d52f027a03645f8857d20da003a06cd6cf06c207942be81c30db6036411a812f06be05441a5850317461ca400242358afa59dc1c18643164e2c3c59b95d90005083e323870a841704f4a4491e483cb04f42be800f20da54ba0e1d52f2a6e5b3c60a800f03860db4b4e41c38dbe20cc879835f3146099c5e880030a86455a06cc6db026a003ca4a89852a5e13b413380d9000620d43e48d6f063903668ad8c26804335ec49a81e503721232001c0d9000631b44e1820b17da167c62c400381b2000c14f926a8007008400180d918d6098c4e1820f05e6070c6388c3708ba31a40218adb09de03643cc8b68838703640e18020841f008406c823518e2070e22f8c368043036463581c318e204f406c80030042083c13189c318b208d427182f3214e60346344235841603645f689c318b2050c2718003049a0f5411a83d718d90936b3b82628387000c06c8c6b0042083c1058bed049a31b43688c5907f60eb46548c6f0b5a270c1e1814307aa31a42ac95a120de070c7b343fb81b20934636867100060fec1798c3707720f54ad343fb81b2000c010820f077632a4637867104c62da41b28adb2e96569a126c0030042083c06c824d18b10e3eb3b846a858311e43f3887481b30d7c06c8bb105820a7cab742c186be2e7c002820b16a6167c5d9428d8c520a3cc6582c331260b0206cc35f01b22d4c105c861000503661af956d06be03645db826300060084107836d0d8e0c945be820b2e960a3c0c98461047e1ab43c184090c661004a47867910960bbc3db91c7010e10a211fc28f0c520d548498cfd05d63c2a105c35f16fa03645db80030042083cb79808883db18dc04440d98006098cae197c70c5a48fc010820f06be2304bfa8301171e2df422c8633077a523c42587b7101e10b4043937f2a62))) (q (ReplayFast.packedGroup 6 0xc08785d128da0df41a382e10c1e05da089c1011b6a091c08998cf0005044e55b8101021e52c4936410faad646742dc8247201a0c4401b40eba8920afa045d0af0872022a070cd01194a15346e640cf8b6e5d0a050c47d21be0ccc42581750fba5ff46d4408f823e4e6c26c952a804f009cc12403f91ce000a018c5b3081100963168652801b0dd4bf94009a09a411c2848f80800f023c01880eb298203ac01893c1001a16042a88553011e13ec00380630aca480c8fb920d0baa00ac01494a127be07e40048e0721a622fc13487090cc641dc8a082950312062c7538025007e38942a481451f320e4c6f140259c4a3ecc0678ffc8013001c9e084fb011e003401880eb0012480c2a891f72942009459281f9223a4b2c13d84371dea5dec31893ff02f900260758031001a023ca608009004a47da004c2df001a154c2a888a901c203ac01893c10b02023c27d8007298247dc9068029294200240d380a081d74f04039800d0b0213ec003826280df40cc7f582a51d2500c60758073000e4f0427d95e5078600c435a80eb26b202bc14a80c70d9e013c2e980e103163cdc006912d23523e5c031976523f216042a8808f0aca5d142968ea727fe1724998834f2a1206dc0f587710e5e01bc14c81bf31e637a2075c03127823e5c27d912d001a160400481a6814304dc050856903f1029e1b28ea70009028609b91f92e8a3a9c002835f1655003605381131c0e4f0436794d528ce5b84a93808f09f6001c4d0800d29822bdc5a38455004a0064a508d2703f20284513810f266a5a4c075400d800e029c089876d2dc2381c14a93df0d9e016c9e094d528ce549c319808f09f6018c001807304ea09cc86985cf29ee1aac2cb86ad1da216f40ba829b001a04ac5898ad0825744fc8a3845f0e3242ec5888b3c8227029c9ef93c129aa519c04784fb000e044c37985370b0e312c8968f97274a0024a7b812b009209cc9a7412b9d4e36441a04113814e4f04367805b29aa1c3cb70808f09f6001c031859111fa1d3c8ef912d1f2e044c09e8fad0b4a4824125834f035a36d2089d1f304f5029e9e096e10d9e1c3c04784fb014e5c6c9df94f7078606eca60868d2f961bcc69391930b21039eaff827b07921992053d3c12a4e023c27d8007006214dc8b181f115e6059c32e85c4811f023c03180a7278213eca509117026e15fca93844b0d9e1c3c2c2858b000e4ffc0c6834f085a182c75585a50c61029e9e0857f2a4e00c4053867d0ba1029e9e0858b0062052c92d408fa78215fca9385850cfa47b2018c0071b69003659480048013018c0e895850e49001e9e08007001209cc9ef4009800e090427d80070012162c2c284b328a20f0c36780090afe1c3c00393df04d2018c27d858b0b0a00c4259808f09f604dc367857f0e1e4f7c8f5858b02263a9cacb885f1c163d3c84a800d1d05023e27d813700c6001c004857f0b161614367870f05d200c6a93844b0c6612cc00186cf29ee48bc88e91050d42179cbc193bf29420d3cba6945108de031c0538e2d1e0e3af477d8ead1dda00c404740a794f6217c4f692d72eda42aa004c0e729ee3eb48fa8009000e039ca7b8fad0d9e182435680a709f60f74a508029004a47d4110806300065bfc9ef81f904d209bca3898a90c6604ac37982b911fa22a407881f10b0229ec42f89ed03124b5c7c48509130104ae27d84d100c6000c9ff823514f6217c4f685870e7a5f7420289d281cf13ecabd8241000d029e3679467070a039a003c0a705fe4f04053823f053a15e4a9384fb0b0e1614367870f059a1154af98fad085e0304367870f0a6e04dc37986f727be218429694c1280e5d148f5826b24c20f0c89681b90e921374753934f2b0a04ac19f802f000e0944729851e859b1bcc8c282df070222a214ec2cd016e154414e42cd89f60b3400980252f960f741e294c10afe11bc3409526859b0b7c4548553053b5b84a9386cf0e1e08d4be1829d1152095c98496c4853b549c2258455037706ec11fc27527bd06ee27d957a814f1b3c542823f057639e405381910a2e1c3ca9384fb0376112c22a859106a2108c1e681ad0786209ca6041bb950a08fc36782bb014e0644387838105a1064603185530539029e9e084fb00c608fc16680e91cf203942c88343256e2304038806b09a20aec14b82350c52135c4d093df10c209b4a3392510d9e04dc29d8283000611ec05383fd0376392c0c883510a8e143c8a585970fbe1f8431987cb1012180c4f6937287fb04dc4bf8e1f180627747f78cb08377117c50740a7800611ec05786cf0a76031c53784970f9a1f1c3d987db0a1e48cc0ba80a720ba576c69e83cf07f9029e3678709069a60f425e8ed100ba06ec90d8767014e423c8158faf1fba428c7fc903708821482053c431205a029c17b82c91ffd0d0e03884fb078618bc9a742cda78213ec058823f05760d0c21b83c3059910de367860910c20d3413d90fb22950b3611f8e79278213ec1a182cd0576018c00186cf298215fc2c5870f06a2521409b8dc5086e2184bc694671d4e25f44bc89712efe25ba21bc0b1143e3aaa11fc23f27810b4645493192d1508fe11f85792a4e161429b87430a6a0d0c1e194c10bda53da11fca850d9e4f0427d807306860f0c166814b047e23f4a60809529ee08d47d6855b05710b3603186cf05a2) (q (ReplayFast.packedGroup 6 0x4f607b85a70c4e04f41c688350f9213b40a583ad00b2125c00184772f321c6c6da414b9c0e03da09ed51b0171007607b801d2e6a189c0a5813d0172467441a836706ca1f243498a251ade000a00ec14b0d7603dc01a80b9233a20ec419872321e60d941af82231682223c00e414b817204d4ab3413d85ca0d7c05c40f7802254ba05cc0b901ee0044a9b40f797ba02e46da40d785260c4a05cc135017204f45ee956a817304f406b8bdd029602e40a680bd086a064c459817701ee0dac6d88b8c82ef064c8e580032bc22d220a6c13d17ba052c55880d7017205dc044964905e20b920a5c14d029604f406b97350172022427c916d2c92583c1c4932e829b052c09e80d70172053429d960f011205deb9a813c829b02e40bb808909da456c41990f30d7617f4973836b2002003a0a5c13d01ae02e40c984e90296000c0a6853b02ee06740444177886a4ba411d8258829b02e43938192829713a45a4413d81ae04d40088bd1027a23145b6952f06f2070a09ec0b90022022431b964921ee0e245b640d781ae14dc2cf801101ae00d4a9740d7826a064c00880d717262f445b684e922b620cc41e90f30fe6134cc5140d9840e0a1a06bc6db003d01a6b4e8c8a808320dc008900d288a32b42018d1c806f0044aaf4025826a590c126402188c24a5c010401d968a4b9cb24813d2c0900461c688350ff60104c0b8069003a009400888a7006e0222034c38d106a1fec55a8040806f007435780250022229c01b838d090a000c034835f05060334a36900d193101a60208037071a009400e8485000600444538835101e20cc357847700d2166c2cc808906be03340a6900d06fa3262034d36b01120d7c18d80cd0d7e1c7200ec0370022035c06c8205003a0e3441a87fb004a004406b8205008201a404b982931aa2ad4a1e808902960bbc15d835106be05367078c8c82970e3441d872306be5e1464a4069804a035c10280692ede04bc1c688350ff6010455a943d02960222034c38d106a1fec1d693b9011201a42dc8e9b02970d7c2338c8c81b3004406b91850c52379400740d780820884c1a838c80a34b0c001404180820144007838d062220d441b880f01ae166c0db840701b23112095c39f0859040690c984c81af05dc028c025002218a40288c3506c648fc535405180a200443149241004901460088629004a0404b21831131964acc1b588d5247e05d400196b724da205a020c0250022010402880d7308a08141c68221106a1fec9bd8c413162311461a8c3f187260bcc6540d7808231040128e3f002101060208051804a062400885b91c7e0d12020c0d9004a004402098b10311010602084f9233a20f43f980511962330c0a6812a80a3003c8ce883321e620d440786f7004a16e406b814b286e014429d986f1c1216d410a8ae88297009400780d7062213e48ce883d0fe620cc8798835101e1f743fd836b27a60d540ba828302964decc37969704421be41028215030611148a78002829732bc66091a10a82000c2b8936914e1035e37b80d706d64f4c333811a81af50dc29d811a80a332bc6d88cc080830094008804131960daca1b90f70c66554c7d8812b00a2000ca1c96b280a30c446f2805101ae535c102412b996236c4661404180220404c58835f0171009601280378b7200da012c13500220e3441a87fb004a01040958629016a052c6178221003a08120a5c12b0082052c0088629071a20cc87988350fba1fec18898cb051e4acc1b5817521ee4e14319861f0802498c0018267232208120a5c12b004a04d40088629016a01041c688350fba052c18892b302ea0d8c53b82670062591c001412b804a0e3409a8041025620dc1888177031206dc06c814a836f1aec0ee418981720d7c6204177a2f630fa095c38d106a1fec9a2868f0255052e09a8041188a5d8ca32412b871a20d41de8e23127d010602080250256328a09ec2cb038a1472095c135194e146464f86bb071a20dc008831103ba3284c6582af2df50106012949d24a204f4020800305ca45ec1728135071a20d44078ae719d90106928813d062204d41c68835101e1f743fd8011052e04ac0a589371a06166c9dc840326d601041d98283050a0d6c241959c82970c441c6883b0e4620d4221900d19c504ae928812b027b0c440088de5071a20d43ee87fb2566007413381750062088400184011b0a16fa012c011027a010c928813d071a20d43fd8025044200446178043141d04f61c688350ff60094110814b185e0e3441a87fb26f620cc87980110b72283c09e9111051a21b41af8c3e82970e3441a87fb004a08849bd8011106643cc17292fb24a204f41af8931051a0222012c38d106a1f24012800330a20b940a58c1f02ee05f61af8b7882ef0e3441e87f310761ecc41a87b70ff63d1409e414b8022010c102402580220094102413d826a052c1af82e5027a31120a5c135251905160018715027259d209ec38d106a388c406412b871a20d4bd783bb0ff64decc2e97ae82271494001410f8e7e000a028d80b0f6100462dc80371b6a043c09a956b0d7651f41c688350ff60144008949f0b364ee4bdb937b2bea124c5994051871a20d43e481131b6a14dc08781352ad651f42f482230a32096c02898510005014618880508227043c118947c821f044c2dc80371b6a091c270801103ca) (ReplayFast.packedGroup 6 0x67c1b5948f319606720a6c45f2e3e1a3c9c6413984ce091a076d77326164b9a075c1bb026a150486f847f059a18ccb7d80e081c709741e890c680cf12d4379957280835f5c9074035808200d44604041806a08e40a64035808200d4b064041806a488401a81390322053431682d50b3e06f4ab9868701c618cc9b28e7905060884020806701c241241794067844207ac01a86572d5d01062cf862d006a55cc0718e7904424d9414186870c6603b416a80410e0a0df40f5967701d616dc03341eb83d6220a0fdce9b0bb107ae8249536837b01048dc92572f02011c3884191add65f540779182829b00d47a44139806a488c7a482d52221033e41384b509fd019e98e80cf0272019c13d40fb842e4a0a033c01725050106326804100ce18b43434067808200d49c18f488083109c9df8067008215548b8404180ce109c8b893bf01f61894b25862d0de61e8403392172db614ec36a803508a65cb417a800301c20d1c17983b908060534b01916708ba08fc10380410416089c7f3414d832605341ba82272cd503ee0de80678c9a00d405480b708da1a1491180350c5a3d2201ac007006a0794033836503d5019e0038043048d00d603380fb00f2001c01a82f300c6000c070859b08060a140c8870b0a761434a7187de8323001c031800301c2100c01a82f30c6619343f282d110221efca1e40fb800e4904316824c80cf191c312806329fa01e410796f12fce0642023c04705f60de2023c0fb0c5a53ec07d82fb00ce0e041bf804717820ec4123911104ed019e07d82fb06d607ec1da838d23660b44179859904421b0c117835f037e019c1de85c1048e1fe413390f304a21bfa117c5990526064c2e082470ff2099c8799413000507ee11080fb03f60dac07083b105e6091c11782d1051a05d40c182a100050a3607082a900060e34a0c840306860a32154c59b10ee14cc20081ab2832021c09a82b92a4508be12380fb045e060c43b889d06b653340ec83112d5108be11080e107620bcc001822f02ea0a86153834708f60a82117c0fb045e0d6a131c3192f7908be00180e107620bcc2cd82fb044203ec1b5862d06120c4418082bf010e08bc001826304b20ba49ad422f8b3604d415c980081f7091c07d800306a207ec299822f035503ee14783b105f6038428382a9048e59dc14383c301f6141484b8346845f0a3c1d8834d05160d44171808305f6486435185330e2a025404b96772a8200b430e83c303b254d42278453045d0bee18083850c5a174417d94f515921a321c2c3010c5a1a4c001803505e662c42cf838106f652fc141828f01c21a3422c8287308618ccb4b881510121f14427967b037e07b4a47813483f70c040e5862d070a07ec076868c871b02e41c4c35f02890e1631684210b3d0de6b3b824686eb084c9ba81b6868f07941a2c35f037d0d0e1af81e4867b03841dc916712e6000a18dc8df00050c4e1b6890c83030a7c16840e1a2f60602007c00f01c10bce007885a83af003c0eb411d801e0472132c00f04c901f6007807c85d3003c3c642df801e1fa2106c00f04190b460078bd6859b003c66842cb801e35ca15cc00f2b910abe00798c8854f003cada429d801e558214cc00f12310a4e00797b0851b003c6394287801e3332142c00f1991098e0078d3684bb003c1ec4259801e35fa128c00f283d093600795d28497003c48f4247801e52ca121c00f11b108fe0078ce48463003c6964215801e304a109c00f1a35081e0078baa840b003c63f41ff801e326a0fcc00f194907b60078c0483d7003c57c41e5801e2e220e1c00f196506fe0078c428377003c66b41b7801e33120cfc00f16e906760078b5e8313003c5cd4181801e325a0bbc00f17f105360078b2e8297003c6aa4145801e327209ac00f19b504060078d3081ef003c61840d7801e342205cc00f17c901a60078c2c8083003c58a4037801e2922012d6c1115100460078be503da1d42007c00f0022067ca9b40218302000a00fc4d509f900762428002801f003c126801d003e1b5c01082592f7e169c21a823b21da0102010c01f003a009407b401f803a391c007824d027a03dc12c80d705e6381a00ec01f001e0074242824d0622404480093692ba2040419e94cd2a062a7a00fc01d0e2a003c9b8838d106a1e5429c8bdd04b22cfc110823b2eaa007c010860503fd0086007838d10761c8c20580892bea117c2bd859c803f0074007980b0499007636d801d00421bc400f4021803a003c0088e3f2a5d007600e800f1bca093200ec00f049a007412c823b048643b4010803700830c442164037803a2f74007824d071a20cc8798835101e1aa436b86d904b655ac986949e8043003c12c8bdd04262a4a00ec0030022003c126838d0622628c806801d02ea50d4034401d801e09341c6883500220c44a9798a3201a11f43ee926d0a26557c12e8ccf0806359a007c01d17ba02e40089831006e0044a9b80b90d7601048b5800309e2008400e81350022010c1338183001e4f4c1b5835f0c0e321a020c011292900860088037004254da01bc0b9026a0044a4c4021803a004405c86bb0042099c001916b2929008601b801119de456c41e87f310761c8c00e829701720d7c153955f187624240104037803a60a4007801119de456c01b83110082051209ed12706f1007609e801d1e91))))) (q (q (q (ReplayFast.packedGroup 6 0xc40cf869c806300c40508069051e0d6402382ae80d300c41fe818105e603840348047001a38fc1e6800d06b20a0c9e9859b076a49940bb849505c901a60c082f301c2028401883fd029606ec20180eb00d20c441ad828324ca20543f182c281d706ec201818105e6166c0c6869906124ea41ab87e306d621447c140a187fa00c405080e101d606dca8b821281d703840c082f30b362c340e18b0d0ce211f436280eb1096203c4148dd12ee502861fe8629051e075c006838d01420a12018c3fd02ea101c018814b036e092c0708629051e075c19982128497092c288418d8376100c0c682308063102c01887dd0fda0ff4203853f001a0abc1af88231af500c6205817501020ff494f8405080200c4070440b87fa14fc2038175038603ac8cd914e880f05d41fe8407036e06fc29f967703f24cf43ee87ed2d5a01f2203c04707fa060417983b5040a101c070859b080a1f7c3f0880926d60a0c1aa800d1c7e0c44153843d02ed101e29f80472a22558c93f98cb05a21004319873529064a7a202c403253e53e410942ef851e098c314867527ee18cc17792c5300d0ff60a283b586be00320c0c29f03010896157835f0c6e05120c0c3b50302184c006912b01c20b4412e83450b420d7c0a2822501990fe6b6b834487b30d6c1ac81d9260d0f26228824283030ed40c094d52256184c070800d07920ed21e6c40306890f261a2835f053e0b442d081ff02ee18d41d8d7c501990606b1383b103010f1620182af054e48cc3f0829d0f86201a1d8c6130a7644ac07083b1055e096429143b5833e5f0a1d9c635055d0ec61a2800c8753060c0cf8238873f040cbae438d86be08120f2d6570005066e0f281ed026a066c0e1438589de59821bcd00713b10dd609b8eda81ff03fc3904147828e3fac1f78fe485eb15fc88982f4868706ec31b813485f7388475a8dca85eb14d425b85950b1e4424bb0815a85c73c0c76786731e110b568e69689031202fc92242cd80b611aa161c14b21ce08c2154c19d02250a863e1967a851b137c2a0836d0d05069e12a884c823b05ac67e847281eb03d48848dfb023a41ac1f8922f20b104768848dfb054262aa07ad067023a37ec1fc83ef20d6416407a8cdc823b02ec0728fa700e6419cbf1807d051a41641f6906b01ea12ac1688edb07ae055c08e8b2d1e7503d614997e3095601f476d80f50afe47e42c0906720b23e9c1f781571bf63cec03981cf034e091a07ac293055237ec07a82a1223a3e9c82c858b057f0fbc83342a98a6a477c8848590851b33748fa911d23f202c414680bb1bf603d607a8fa705260a86bf184ab00fa058c76d40f5a0de41842c382932fc61284255807d02263b6c28481591f0a03d479d42938a0221bc374428d8162419c83583f9017637ea0b4c1cd2489058682f8df302d205847d096e51e650a161af80cc84ef112492242678a0e158a128c507091d0916283855e8487141c20b423f8a0e1062001c527000508e62948002845f14ac0014227881e000a0c2c1850005085e2088002841f1034001420d8a96000a103c54f000507ae2ab800283bb15540014187830e000a0c1c183000506f62458002833f14cc001419d8a62000a0c8c52f000506363628e02831300d482e414d80b647ba055c35f015504f603f82c28273001c46640b9a4221d7a036c00723fd018e01a8eaa80831bcc0c64037806a1202008c58b1ba9003600680e1002200d43a881e500c6064c23080370006100c10395af09be01f201bc037040e018c0c9804105e6079400880350ea201b40c48293284d01b6031800d12e6091a01bc011006a1d440f280630326118400680e10802100c001819f06c600dc38d8d81301611dc29d819d040e219403e406380820bcc0f2800d01c2004401a875100c6000c201806d05a218d41dc92d680db079400680e100220104179859b006a1d4403686332e3d01b6008800d01c200d43a8804105e60794031800308064ef429d820d0fc21f0cac44041830218bc0f28011006a1d4400680e10082062403681932c06000c05c93a72bda10041418877048d02e600680e1002200d43a8862f00da064c407881d154101b62e882468083004401a8751001a03843179241040e631c0c9401180221d44006804080230794338806d05e60034008814c80f7166c24b93890f960c240ee406d8cbe1d4414f862f017219c412282d101c2168431e81e5040e0894001806d0f9a213ca2d853b00f64d7c0c4407b9c12100422f945e80db200c0364041848e067c01a80b90c5a011c2e8819306f2062402096f7000601ec1ac835502ea0c4497c819c80f7011c02096f7000600d40cf862d0ba20de40c4819301c20ec4179859b01720a0c03d819d0d8e0db420d96110612518203dc04700825bdc00180350c5a17441bc8189032603841d882f30b3602e49e9817500f60792020c0470c5a174407083b105e6166c01a80b90802618408d83a9074214ec333887b06ae4f4c16886a9033a17c436393b6801b090c147800d0ea2011c123956324fe0d642288d1102f60c0c020809526c90036123824302723d0c0064139833e04e41b780b88273212c314828f0486075ca47813d0339003609c80030ff61f7400681910171003689582f32dfe0034b7682d0832353e4103414d88be02e49cb881b21e60ee465480e1029a) (q (ReplayFast.packedGroup 6 0x5352008c009006a00441a58264805b01fc4674011801200c4008837f005a154414c9284805b0024018818106fe0e04008834b1b7a01f42a885370e0e20e445480952fa606ac1a7812900f100460088009030200b4018838100fa0d2c0a9804700f30bcc79d904f077207b40a181c2808f0d2c07a4011801200340c0802d0ba20a8c018838106fe0bcc00785fd043601e4385863307920d2c02381f1250a0044c16845505a20d142e388110f7e021c1d6940e810f107404b875905664bd2023c009069601f401680790e1614dc2e881810b22112c14383c309ae01049878e2a805b002400785fd001a00d40c08047010e060c0cf8003075200840de8085005a10549fe8cc6810f0bcc1a3840306be07fc10282e508f60ef440387c10f7e1f2c42983210935011e0c082f3001e003418d80d706be0a7429e80cc8063575c0c082f3001e0024006803500620a2402382ad0556174407080870a7603ac07180910305038e0048031008e575c14482ab01c2021c29d818105e6003c00680d7033e038a075c53b001e0024006818105e614e406b818301c7077431040e18062011c1568009247e01e2043c70f0011011e0078009001a0604023808701c2060c1ab86a90e19038601a80e10e261b541d982d081c30bcc29d80d78b360d7c0bb81bf019a0c2c20186cd31a102461af81bf05ca0ef41e2408783020bcc007859b00620a0c30188110bfa0024006835f02ee06fc06697c52d420a8c23c829d067a0b92023c18105e6003c2cd800d0c66021c0238182810f0604179800f006218cc14495d70bfa002400683570d521c3c0c48087033e07ac11a982d05660ac49b380e506960a02043c59b008f0d7c023406985664d9a023c177076206fa018c18105e6003c2cd8009001a0d641aa817503061aa438780258e1a14ec31983f8801f00241b780e080130034142800f06d600240c1817506be5adc0a2400f8012060c007847d076a0332007c0310012060c0ba804303020bcc012835506120c44174800f0d360382007c59b0ffa1f7c42690fd001d00960188009030605d4021818105e60a0c14780e10b36052c40a88090fc6213c87e81c3026a34ac0dd400f826a0d0c0df948f03d90026018804303020bcc012800906b24f4c1ab8283051e0c24070859b02962044404884f05d21ff423e810104620334b0c8214801300c40048069030214dc955804303b20dac0128e47001e1a9c35586af06b64b94141828b21da099c07582610e89003e018800900d206041798537255603842cd80430a760dac0128e47008e098c043800d0506052c03e881110121f2c427800f0d2211ec37f80d6801f003c092849b068901a60ec8e470a6e025c65f8cc7231653a408381f10b02160c972984b08a62e5a023c0310a6e002495580e103b214ec1b58025008606041798267018633f422983d908ce038c141825d0e020b2a004c36b004a00c4723804303020bcc02380f700d2635403e80870122038400483b9026a06ec0cd85f908ce0b42048ce47051e601c175876e801300c4021804700d2391cc6a8181010e01f407b836b004a14dc2fe809101ba04f4188833519fa066c121840302c24a04004413d8bfa0bcc1ad92e50506119c12e9538820f0c441a6913b0575024601880f70a6e06b4039823509660acc15b835b0ede0cd404840878a6e04bc013406983020a1c0188181004a010c179806906220d6c959828301c2166ca52814a80d300c403481f101ee0094723818125ca33f41a586ad069a095cb31824307860022034c0f706d600c429b8cc7035606a408a8107010e4b9418c8068810f021c0188181004a010c1798311027a0d6c07082830b36052c40888150f961f147e384f703f1052e301936b0685041e0c0828681ef0dac0188537015a03040f7837b03aa5774018802500860604179846f042201f41a5859303363e5c1dc8e2a80d30ba40c080251c8e0bcc12c80692566601c184800d0c660e2437e884b0f2a1f2441483230b763f1c1534069804a096417480310086060417980e10b3601a41848829001a212c157835f25ce0512034c18105e603842cd802504b20ba4018804306b60a0c00680690c064fbc40881012d4203da034c22501c1011e1b580250062010c723853703021a9c357835b25660a0c14580692d2a07bcaee8cc721f228bc023802d0bd603ac279823680d31abc959835b05061aac353836b004a00c4021818125ca011c034839d090e03ac14380090672443a075c0e105e60b4412e868905be4fbc3fc82b91ad901a601286af0062391c1ad828b0a6e01a4159823480d314dc0d68a2f020e0942023c3a7047d00960188537004a06b402383a90042043c0019433263a5d0c35386af2fe61a7ca668fd0808f00c47238537004a06ac03481f1008d01a629b835906ae0a243579285041a000a012c0311c8e14dc04b809500d208340758207004903ae01885371c8e025c0348095008d01a60108003037a00b2023c031001a14dc955820d1d6601a41c440318062067c0c18235008e0d641ab82b30d5e06ac050c22f0006113c8e44047808e00c40cf818307fa0dac03482b3069a06aca0181cb014220b41d440a181c21004a0c82d10db219e49fe841480d30dac070819f03060d6c35786a90d5a0c441178003080253341ec8f6f28320b9c2fd82d0808f) (ReplayFast.packedGroup 6 0xec2b286f7000a06fc091819f026a4f440014135833e159435795de8247159437b853f026a048a0dfc00920ce0d2467e41239e023d840ab81591f86358470d4021800a002405081150076159437b9067294204dc27a8349023205ac67e819f0306391c9248cc72b0646bc2b68020814300ec00284f50012419c1a481370076045408c819f2d0e52842b286f71c8e59740c18357198e1abc0504119a2a22d3c12b822c81bf060c1ac405f8fee15da01dc19300120a6483383490076001412b84ef03b2133402f8f5f0b2a16340f880df1dfe056470c81fd017600648fb83e881bf209c0df405f80120a2c833834900762d2c0ec8299099a001402f916309ae261ca5091f7071614b202fc00920ce0d2414c81d9051600ec2668b5104ae0dac0028581053a037c02f85430049017e08c81230b02076c8338f6102b2386c8ef97b504da25747f49009075e017a14ec58103b62294a5081972d0e59741ab801500a61abc356969900062d5c2a183bb12b9037e78080df0a8644741d441d980120a2c833834916a20a645a5803b000a04dc0ec8a3309ba0a1c0ef8eb70b02108c04380de85330024833834905162d2c01d80050a6e04dc0ec8a3309ba161c0ef8eb68517002483383490076095c002836d019a0a2c0c885370a863fbc51a428b8012419c002803b06da0d240668143050e3d8a012c18300490a1e6de91d30b21095e172836d169d07660028137246213bc77f811f09ba0db42e5403b83b200ea0f2c00906924c3c6de81e4807700248338137050e00141a486f704ae47ac0b5923b130e09d4039827304da02ec01d8f03000a047c83884dc80773a847948e3d1e3a3c8c7a5811f04020eec01d42578012419c09b8005050e13bc1a48ee1023e137451d81431e8203fc98781532cae150c07641d9a10a00248338005050e13bc14c86e50a6e0d2437b816b19fa391c0ec85911a4e07bc12b82e70516182497296a5206e05d40c196b708890a2e00486f720ce0d2467e80050d5e0c241a7947100060f8c81b8b590cb611120ecccfd02d614dc0ec85811d660a2c13188988533002429b906706921bdc840858d0ed60a2c35486e6851733f490242878012419c0028349169e2e340a1824d09c628e407f85370a76150c2c880211f723d8a140cb8d29de2432133c3d70c7a4db20c0d615033e060c0c0988484cb0b2422d401f803e0eec1d5406f80de3d6210ac46319b1063606080b10186112410a4161a3f20632006c00d017901a629c801d03060c6c117816107b2113c8e4806884c3023466e88ee825b0d8c004812d16ee001c0fb8009000a001c0c981e110c2002406680050d9e2d2c8f481431e2906ee21181cd04cd04b60048261025a13ec29a800504ca06ecbab8f6d157a0bd47ad90a502bd06ee0dd800884cb002427d85350b2a52bc07283f684c300241ea812d832643241308a0f08ba04b41ca86332fea36d2130c193000a07840fb825d88d60a447e24087a3ea44741ee801907464454043811284b30d24004425190c20022126c36305c9092e3bc8790812f067c04b42478d861b14222418183023ed40cf818306ae1abc117424588a64912121c365131d08de0e9908684630ffc96487ae8147028c0c942258a8614fc543421b9bde058c1714217ac9a284210ad18302ed084e7f08feb07ce3f92043d11d07ba01f401480868423261c0ad90d6841b1aac2e1407d85f6426c1fa807c840f060c117420583060d5a0ffcba916e62f8c1468b5c83f34e4c00441ed99ba5da481d83f5207d056e0ad945d1429056e2a1815a8017002c7ab41e9832e07da048c0912b3d06f626f84d9183d056e29f89f6811b056c00485390dce1a9c04686ee82b714e46da408d837a002429a8349095a067437393c10d521a9436881ed245e44246c981a3011a0c04bfa937f089610248dd408d80124f047da81f72a1e46ac1c381532f92056c002808d06aa07a44dd90e927ea14fca2941ed83ae06fa0f4c35f1391075e3a182730ea506f600484af279e072c8a981bd0dce1b44b8487430ea5072e3778008837b002413981bc83870b3400441bf80121b9c36883f6837b4784b8441bb80b621c4a7f419b8a6a5f0c0cd81b79d5200220cdc0090a6a13ec35394fe808f0204023418da23a05da0c4d5cb0cf506060b08d3282ef00741544161817e45720aac6c525fe4dba0a5c3b7225d051626c914303d104fe23c86c50e3900260048246827b139c324413583b20912088c11104a104a6201967b254e1f92086d0d32c3a04fa085c2a10f99041e1db84e700b103f692280fd1f6904061f795991da503de2228543303903d615f8dfa81db0644103800281d71ab435485f308aa21aa071c22f2846000a05cc1910b3d024e147927f2ac611441ac8629016a024c05c818501360064b1640b9851e49fcab184510c5202e47514093851e0d5418c83592ac602b4049975d042e572a070c81d1036203c87980ec81af5b640858154812f060c0014091add25d72043c1c72eb901f67c790d70a12432a03ccfc31f7e14247b94047810a08ba018c58f062a099a007c183003a635429c8183001e0434c15960a801300241264025a996000a008d7050f75003e0de8217045d0036aea853903060074117810d31aa085c1cb400980120044a1a818302ea1b5c1be818105e6003c2cd800d004a))) (q (ReplayFast.packedGroup 6 0xf5c2a08d472332131a0b2c19f0b3d040600f805501de307c080816512d60b920b2c2e506da10941408459118241d2080c0ef00aa007c60f81f903961344566838d0fe2527207ac35f136d015602a810101de07e400f80f502ca03344e489cd138a0f5ca624165820207d207ac1013065015607a8101000a03bc0fc801f2f1e3e9c02a81652cee185a02ac00520de01542a085390b3e090a0b2d20320b20f5cb3b973a81eb07e400f93fd07c607dcb32810102ca0894833819500d603d44eb4195803e08940fc93fd07c654920b2c1cb1c66461cc788a128203072c07786f703f2007c0ca93fd068a0f8c11281011c66461c5094101a0ce072c9fe83e303ee1bdc67b9665020203d40b2823b23be0e8c828423b9bf2368c37c8dfc81eb0f8c0df80370d4e0c14bb783ad017603d41a54225803e63c20cacfa71a4a08ec85280ef0dee007c88480511f6a01cc1268e371d3a3ce40ca932104490936692823b214a055c76d423b83f23494bed906720b208560e583e71e763e9c827815709563b6a0f6c035050a5eca077c29d01dd0686548846b042a419a077c0ef06be068407781f9003e2d840028a9103ce2eb41eb81431e623c349fe83e2834303bc0fa80ef03f2614c07781f9088a0d7c01a801f03962d6488f834702863c3417a906681df033407789d1006a007c01c4179806a11aa093c1cb09a20eec2d440ef803e03bc5f78bfb006a2fdc231838881df07e400f81cb028603bc01a84ff057e3cc41eb8b6f069a0d9c833838f14bd03be0a18c9319022ddc645830b06ce166453382d7033e0b04172801d07ae0d0c798406581de0c1a02ac29d1f4e41bcb9e8982807311ac4eb906680670d9c1af8a4c803f0a4c02a8007003e5f6c1f18cfd03da37b200fc1cb02a2007c0d0800700aa159401c806502f2034c19f8df1207a00cc0b5923b1f3e0e4c093824c82f3072c0a8801f026e001c0bc8da302d648ea032c0390342015400f81cb02a2001c7988f2d067e05ac91d81788073072c0a8801f03420154032801f0396054400385651e6201cc035903d1cea05ac01c923b06963e7c0ab8195036a25c41db920a80cb1d241eb8065019906860e58151003e0dd202ac1cb02a2007c09b80071db600ae4f984dd06da2cac2e5892f05c9007e00f83a70526072c0a8850b074e007c01581cb072a162c0a88055047609f202ac01f00aa06fc35485d106aa17240d0427d852614dc003816b2ff6174420f830e80573e5c0e5401f8526072c1d3853702a200ac0a481bf0f16284c352801f056a09f46d69687318a0b6a15ac2c50b9d09f60e582b5209d007e0e58149142615fc29b81510b3e3f8c34d827d003e0de20a4d7692406458a00fc1cb02a2001c1e8801f02910ad60a8837884fb001c7158f2f208a41342618a03088a27e478b89fe80570e9c0e5858b20ce0a4c003878b0056030e67e83e28057072c2c5906703e20a4c0df878b0d520f841f1894b0056030c187827d0ba20d54a0482b505290e9e0e580730a6e05441d391df105d0e9e0e582932fb601cc29b8151105e162cc5a42938396054414943a387ce41621cecaaf024a2baa1cac1cb02a20a4caa8438d8ace0b921c4c46b20cd0df61af8b5c86f70d3430684631ae20db4614434d991e118c63c434ba08a02ec6f84349a0ae416c37c903c868f064c2318bd4868b05ac9244343a23a480c089433d888a59f4306433b81825d7219cc1d527c500c60188182847708ec1e54335825a28d2193c53d0a862a42191c445274227e2190c4530d5e182216ac2e507760edc61d400985aa00220a6c14d0011001e003800881330264004431bab62002202dc05b001107460e8800885eb23d4004413982720022179c44d00110bae2c4800885d311a400442e7a91a002216fcc4b00110b464188008859b2a54004406d80da0022165c43b00110b0e69c800880c7018c004416782ce002215fd4f700110ae6b188008856f2dc400442b393d6002206ac0d500110abe6ee8008855757cc00442a9ab220022153d52700110a8ea2c800885434734004429da7be002214cd3c100110a2e8a5800884f34784004422d8dce0022100c6e500110766369800883ab1b4400441c78d9e00220dfc6e90011054627d80088283346469741359a4214fc68a40f9801209cc2ae405d801209ac13785888043002483383490007002401d800304ae0084b4d805d169603342a0839508f215bc31987ed0fde1f243eb8497098e13241e783270ffa175c5b7929d07762db202ec0092d3600ec001825700420db45a88541072a11e42b786330fda1fbc3e487d7092e131c1e783d707762d6494e8b56804313ac0024003826a000c010803b1dc23d04002805d01e61594833815902ae37fc7d591df04e609b40fb974120e63f5c7fa818b039a071c100814121063e1c3b2853f01f104d637b96d906320542001d06700061bdc19d81d501ad048e0c1835a800700ec0108003026a048c0ba836b03065adc5c641238aca00140df93fd0246060a0dfc00506a2419c4c381bf03ce01cc139827505762ab476081571c6106fe27581750aee1fb43ee935d0305000e0018135a462008401d8565000a07dc09a81bf146a078408f8eb6837f00ec918800509d600842b28a3f252e3adc13c80ab1b6a1fac04488c121e65864540413580120d2483340038042) (q (ReplayFast.packedGroup 6 0x20144058829043211dc23e832d0852067437c81c50686430c06a89ca839717a457141c586d6325493f8ae48383111c96d83e5074a186a0d6c365035906ee119927f0f060a3c89d86ad12f506b631f863d0c660d7c0d68c872fea2b7a0d6c05b192a2a5c57240a389d6028a02bc0571955007e0eb801e81f303e400f405d80ba007a0ccc1e5003d051e0a3801e8133026400f419785e6007a0c7c337003d05f63a9801e82e747ac00f416784da007a0acc201003d044e13a801e81bf09ac00f409d84de007a04ac273003d0216134801e80a7014c04a8085077e461c252800f013a0fdc38f81a300c90276046989501c502560cb94a2810f07dc0dd82b6810b461c252808d2a0653fc0cb822f010a1c7c032c18f05f60fc40324085a30e003c1fb406d83aa493a02bc53f1dc9003e04e81d5001e07dc0db83c3003e09e400781f7239e108c2c38581010e366ca60826d232603944359864801f027413c81d50baa003c0db806d010a015c159801f0d3601cc2c381ad04ea09cc15d835104da162c46082970b02020412c8287000e0a24942809508aa044410980df1ffa3a0caa4902c812b007c139827504da01cc04a81119fee3a047ec95492051025604a80df86f2037c1db83b92929037e00f82d504b22ffc600920703a60eec92f8ca1063e2ff204ad0a1215642b481694b7038a0bda02bc01f010a09e40ea800f0b02162c2c3806d010207bc12c8287000e027426881db2982447401c8175032e066410f817f012a037c1ed9121257a015a06fc1d52982447400383a9052e06dc0c58d271ce6097c14482ed0c6605cc1bc874c812b33f41a78608810b007c036800f03de09e42c581d5000e0964042911d29825aa413685f50bee21ac106408580da09e400785870b1616041d4808501be445403e4085803e003c2e8808504f207542c0858b0b0e01b4040809d032e06640bf863126824a143278dbf0d1621641358057310d021600f827903aa003c2c0858b0b0e01b404081f103de06dc2d6865903f217c4136825f223a4a1431183a907b601f4088862a8103020404297cb007101b60ea800f036e02741e1400f84f24ff40ea84ff0a7263c4007806d02fa02540f491870241025616684b480db13fc29c93fd19ee073409c94c1248a44741908206801f09e427f8539001e4ff4abc84a100da0734922820680db09e49fe84ff0942003cabc809d1bb647bc25582150a720754089815900da059c39582a1224a0254ad5834f06a207ec15d4159803e09e49fe966531e2477c8fa809d1d36376c27f84ab04b2474c0ea83450cd644a42fa873104d600bc0e0815902b6072c0a04159801643748458e2102b23c1a0e0c32700164374aad975f2116056681c90c3038205642b54215a1ca09e2052c0a521ad05f6322807302430154a6040dfa31601f2007c27927fa13fc29c869d024201b406f80a9001d04860ed827909a24ff427f86410a721a742d681d51c8e003c090817503d2066416684b523ea17c431991552ad5048600f827909fe48fc9fe91c904b20d1429c82cb08ea16b41ab83590d5e183cc6a82a3222a0152086c28f06b1037e0b392451fb5027614f809d000e0b9c892409d803e016c13c84750b4a075410a85810b0e0bcc04e8423010e44a204ec01f04f209640ea8215036e0b7c07c805d05e6016c23a8587050e0a7c2d284d103b607bc0f8809d1c2a0b0c12f82e121a65b2c086838701be0eb4090817508ca365c118823b15fa2c1458195171611027600f80f900ba0a7c12c81d50032528404e960b02ea060c0be90d305d60eb48f882e128e618cc2328d97046208e411dd1490806527a11ccafd06662c220bec01f01f20a7c2d281d504d2172419c85f3223a18cc0b980050d2a1d2c1db914908062d020b9d69302e605f4172417388f605cc0928b8b06662dea0b9cf0309321f443b082c702e508c65638afb15da2bac1ce8144842b007c14f81f705e602f20fcc1d50b5a630a0fac17526a6060a0e5c2e3001605646f7400b8016371a0dfc66108a60a9a0d0c00701fa0a820cac44b054d049e06698f72e766362080c3bb046103be1938140803f094400f40a585f60fbc032d0b3218614247c54055a23a47d401cc07d0471007e2f781f900aa0294120805b003e00e4077952523560192077c055014a090402d894b07c64a8c13f40398396007c27f80a500aa0a7402d97b52fb646f40748d4502d6585483381a1007208541a440a580aa02942e686a5037d029602a8869003e18bc7a4406580ca2f2a02ac1f901de040402a8127019a1114c1b98a306be0d841dd8b51116a0292093c01f01de015408081f9048e049c45e8127039613442a081950fe20f5c8a284c707761f6461188511a8d06560e584d1032a35746108463062506560e584d107764a941af8346824f072c2688127032a0d3464183bb254906562a087f107ae07d4643412798f2049c63b4055820207e407781cb048e007c02a84d1032a033411d824318f231dc11e8bee84870b542a092a5228a11641b283d711822b8211dc1cb09a2064c5b78b6d0a820f5c0fac3bb2289065608081f901de091c00f819507760d7c0c981f516a20db409e8225abd60d8c2cf819f147507d60e584d10a824a948a2845906c20f5c4608aba832b5b3c08081f901de072c123801f09a20d7c0c98bc91746) (ReplayFast.packedGroup 6 0x747e593cd01dd002600e80130022019401c8159001219dc15f9769223a33741f0934324060f8c18c831100fa030467e894b2eba0d4c83b818b0a725dbc6ac804b017a0a5cbe18069064e015c0168141026a0ee422f8fae80d3403c81185ff1d2a388416780d8805b0c9c0e540098072004400e8069298212ac0048fb5280e056c7538173031e1e1a004c069298200e40ac80650022004c12880fb23d20234037802d015a0e04043828b001258fc68380e6811b00e403494c10956007475384a70a5a056403280130782590458b89d7011a049c30b83d721750236aea8396805b0194128803902b247a400980fb00d25304008806f248a02c401680878956129c00e923f083e06bc421827a80df0194128803902b247a403494c109560074753800b075a0044a0382a7042e18cc4eb90bb09860c8a034c06508d500e60088013011a0a64bba84b107ee3ed401c838f29450196b3b808700de004401a8fb5003a073c03280691f96056c1ae815e810f5a143798a1a80df004401a8fb500de5da488e8cdd00f901be00880351f6a007403280690a5a068c7e58fc10a123dd2034c011006a3ed4b3b81270c2e0c9c1eb90c280cb59dc01a8011008f00740e04039811a09840088013095e0fdc0348064802300440bb800d033a00e4023805380a639ac20a85e908d501a60e1950280a7004c25a81c32e9e17a41684047807200440bb92db021e061c0068013033a011c00e94c1280e14b41fb81590956073c09386171d4e0f5c034806f00a600d44eb406f9e0638340d28e8480d30e6c009804f031255e2029c3f7002205dc96d801d0a5a00344c1810f039e53042558ea7280e5cf40ce897713ae0da42cf81e2807300440bb92db021e003400e818d041e089c15594c10a5a0fdcc3084ab07e6073c09389830c2e3a9c4eb82668023003400e801108a606340ee84570a5a049c4c1861707ae02ac8634011801a00440c381850ac2071c01a825105325634016d203003a553429694c1024e185c2558ea707ae275c85d4011833a08d40068013045e004439d83590c22513a008c19d002608bc96d800d003a00d412882991b7a0044aa6852d2982078c25580a680234aaca27400d833a0074009923f012e00340c18069035600440f581dd00590076009800f003a00e429c805302a24ff41c783e3298212ac037809703064f42037c03900a6054453f801327fa056491f8539003a003c0b4806f04a21cac07d806304f60dbc313820a80df00e40298151071e007400793fd07c605a4a038539298212acba3967700ae056c193814108be0872029c0390a72003c00980528073003c009803900de014e25784b119ba014a037c15103ed00e629a81f6803b04e400e86f30a7206743588086803b03940099187017612d2009c6a70d5e0aa40db822d0946127c009800f03ee19dcaef838f02f62b4a009c6a7045a127c0db801d0552004c03780b300720fec0e040cb947e0cd201cc0b300de007435381b700263ed4116849f09120aa435794c1223a182419d8038816701bc00e86a7036e004c7da822d093e128cb3b838f2e8e022e10880819d4e275a037c6a7045a127c2518073035e01bc1b3812c80df1a9c03781672da602fc06080130226020401b866d003a06dc7da86af0c12121cb16808b03620aa404a8073063a084c09e900b206640dc29040818d4e01bc038c1b72c1901be353822d00e6128c99090f100261abc011c25125c9004e353822d094606dc00e86ab006a09448f48081004601cc04a8167022617dc0389321002643c405882ab049607f401780a9063a3d8c7e2900b21763a4c8198f0300de432c07981b50196185c1278264815309dc0ca40718d5e07441c0835680271aac353808102ce17dc04a8013036e00740d0924506fe018c45494e100e243b2040c6a70d5e0afc0df860880471a9c01a81b705520732009c6a7045a127c25181b7003a122415486af0046004c05480b3016e0abcbe5938b0cd207cc04081c1006a11ca0e6c46b2981072e1c580cc818b0314b3d41c589c62eb20e0cfb50826049c193959682c700740ce911d038205da052cfb5014a0bec0b1815a8383114c88e8108835b14d40a88594827b3ed47e58a1700ad035614d81e2815704f405582510c7a0df412880ab0c66035209ec0ab0c7a18cc1288bf701ab5fd408b40d384a226da055c0ab035a18f45b9863f0112189419285d50dee18cc06a80d30d0a1a1c0e082fd0226037c9fa86f930e644ec28d85df1d4e057cb0681510ba204da055c3610c6618f431f81ad06da0c9437b8089015604f4bfa86290156234c93f828f0f06098c35691d930e20b74962413d8446016c31285e90ba248fca9795f5033e064c55883bd027906b61af81c50bba06b42cc830b064a1b0c2ea81cb0df20ca40e688290faa133c06641cd839a0b9423c80cc839b11dc066847d033a0d0c7ab8dbd2185072e1af81ad03961e7442586c3061616640e682e5019a166418586c308f2139409f85aa839b455c19780cd229a465c25f854322ee00740ce83ad095e05444e241cb86be0d940d6859906160c9431f863d0d861bdc31987fb1052503c97d8221039a03341dd847d05ca0674bfa81ca839b32540dd8ae4838b0d7c0d6830b038a0b944b180cc838b06b41b28599061618fc31e86c30baa18cc06683d70bca)))) (q (q (ReplayFast.packedGroup 6 0xa6c0b381e30a5900e600a802d0c6208d2014c00903aa004c02480410a0500560168023001a00240ea822d036e0074009819d094e00e401494c100e602540be8041085a16bc2d885ad047e024400a81fd015e0a54018804504e22b145044045a9820254039829a808300240b3886a8063003400481d5036e0352014c029001a0254039817d1b6900a60ce8031001244740ea822d094e00b40118011001a06dc00e802900fa0a9c0e78383042100e600481d5045a129c0ce802d004600440db801d0226530488e802900620a9c03e81cf011500deb498056806300240ea81b7048900a6004802303aa08b425394c1223a067400681b7168e115401492452eba01f2016c023001a00240ea822d036e016c01a82cb005a1bcc0ce85730d1a1a147da83c90226193c03e94c10c120c64bae402d804600b402d8011001a00240ea801d002612d42cf8e9b23de376c01880370d16193c328892b115203c40248167313500de00482cb001a19fc06f85f528e202440b0403180120754011805b0026004425a8e9b029e0b2c01a800d036e007434686850226193c49585612af23a9cb349406805b003400481d5045a00b4253859f274900b6039807f004600440068013096a5304379868d0d0a603c22a8302804700240ea822d036e070c01685730062008c008800903aa06dc00980e90226019a018c00903aa06dc016822d004600d4165857503861bcc921811b02ee116400684d1002600c41e79105088e1564bfc86870c6600e401b8911181a4fa46a68d1522d2352201cc00d141d00de00683b90252220a018c00903aa06dc016822d004600d416581c30ae6490c08d8177001a011a016c023001207540db803524860b2c08d81770022070c006822d003a004c25a859f2212364c74d975d029e092c1ae8340804700240ea81b708d50046006800903aa08b40db84a909560044a518045004653040168031073e00dc921805302ed00de00481d5045a12ac00680112946011401194c1036e05e2018c00d00120754116801129460114255802300e25302016c00d001207541168011294601142558023298203041cf818c804700440068e6b223a0f748fb817701820e7a00dc00d001207540db80ca802300240ea822d095206dc009801b063204142d685bd0b3e11ac01180b1104e0042011c0130012075400d8319020a16b42de800d045a39ac25480e3036e167c235835b046a0ab414185a5095624aca6081670bea18cc01c800d001207540db8911135e54e41dc8a0e803700240ea822d0952003425581b70266011400d892b298211ac11a800903aa004c2cf867d0c4a4e442de401b801a00240ea8133008a39ac0db80c1002244140c680a908964e440114011801200340ea822d1cd612ac0db94c1223a06fc8fb807d02c5003600e8539001a06a4097802c801b14e400481d5045a06dc00d80c123f657541c7800d003a004c0bf801101d60d3c0b381a101fa00b4bb781af009e15f41ed940706ba056a016c00903aa08b4008801b01d6059c18b81b7071e04c4255878907b6530200dc00903aa06dc006801b005a05fc0bd8011069e0682016c01b001207540db838f001a48fc29c822d003a06a466381ab01ba12aca608055248a02b41c0898b275d006e00481d5036e0e3c0068539045a00747da801b0352331c06e84ab0241006e00481d5036e00347da801d002605d40e7817f00220c441a7835300365dbc025802d006200dcc2a8fca806f00240ea81b7071e530488e800d2cee007419380570282367442b845f02ba2822018c00903aa06dc0068fb5071e59dc07c8031064e015c09a978b028100c600481d5036e044c04a82bb017a17f40b3838f2cee1754018829b158900c680f90311fd21e14804402d801207540db800d1f6a59dc1c7815b000a275c84189bb2cfa0a1200dc00903aa08b40bf80110d5a073c0db800d1f6a0e3c00e91f5095617dc0b38ea702b6501a008c00903aa08b40db95d50a720074009812b0956613c2814009803a0024003853502a206dc0d6858f062a1aa4008923f008258d40184011803a00240db81d90572475c0a881ad002604ec884815f03361192004c02d001247f40898009012a01cc01683e30022006c09386170d920f5c7f28e89205e0a940f197e11cf20aec2cf89af05060fcc31a85e08037002404a8073005a0f8c00e8fc51f7a3e6c7ca8e5b07ce3ecc05d8167015e3e6401b801b2a923f341eb81ed0cd900e604a8073003a3f147de8f9b1f2a396c7ba806107da0f9c21980db1f923ecc25580bb04a2059c12580ad2e7e3e648cf924505921cdc0d98514805b0044004801d0026124405880c103fa02ec4138073002a00bc0288113029e5d74033824b08d60c747818f8f1ec63f140ab803c802300240088cdd22120034b3b923f0a72007403980bb035e4d9c1288167015a02c425591d702ea491414c8d4502d6032401693f5206e0c9c02b845f02810046aea800d002614e400484af2ede0564067804501ba040c05680b1248a00440d08063069e19ea008c0130a7212bc00480cf015a003405892452ede011406e817502ce0944bed80950096044cb3b8d4502d600449fa8111005b0dec19e40118012004c29c84af02265dbc85297db019e02b400680b1248a59dc6a2801104a205ac0b380f7005a01da008c00d2cee) (q (ReplayFast.packedGroup 6 0xdb45b940318012002c009802f0112064c00a8017006207dc09b94530c6e3afc231939d1e05005e0c98251007613ac1b58089002e00cc724803717c500ee0048257173900de128836b0066022400b819308c600da01cd381171500de00481930aee04643f68a83173900ce00482050d5e060404b40178012064c0ed81e716e62ddc019803f002e081418c93e48067064c5868b62802b09440058033068a047400480130326002c00a829129420084b658b9d16ee2e2c0f383b71f5d00ce0048013001600dca508291006600240c984f500be079c5bb846b014100ce004806b2d9600ca01bc013002b0a4400a403388d641da018c1e703c228d2017c009003618a400580b504a2004c01782f901be027417f98712fe606ec1ef86af0d5a0c64515840927ca39cc9009759030a03b423882911e0500be00d828f0c520944005953100621a6c0174031803608cc04a9531009a0a3c314800b016a00c413192bd0c2a0e6c1d081cc806354c4147862904a200be049816b057900b600482368037088c0048013001600b4951801b03264d4423180212ad5006e128800b005a435489d92a30226006c0a9952f0016004c01784ef077600c47828eed1d4e47d42c5974480630024a508f2707ba1cf48e194c0805f00245a78b9d04ae58245c6402d801251f400d952f0012006c1e183bb00263bb4816825123ae3d3c01482f12d1900a61288b4b0286033200dc00b2ad6004c111801b0052117c11440298012002c009822304a2006c0148565007600bc0448009005a51f2017c0090016189c2d382df085658da016c36115562accb5a9618805300240c989e708c64a5c3f687eb0f9243cc1b08aab15622b0cb0c98e30939006e00480130016088c5bb801b0326118c235802080370024009800b16ee0b9455682511696088c2b280cd028605140c8819900322dbc16f862716c6022422f83b706d2530c01d8a3506d639dc0c191408033175405583d71ed24d0c7ab401384a2002400c835f0036033436282e509b211e40098bf7022e00cc34d8bf51fc62f9c5f88027877a01ea00dc35f0032004c00d802704a22fdc004825105ca00cc014819f030600b41b58205021a1abc3568bf5045e5e2431b840117e20eec96b402d80120b9497680cc8053002417284eb22a211845f3402780260076128811680370d7c009825117dd00661af8013001609445fd40138012002c185835f05ca004c48d80cd02861b3423c84d92e621d6c3ce87d502da05bc8a684290992132c0dc80d105a610fc26d87a306ed004e00987c700120d7c172936f0199004e00486c706be0b94185879b0fa6004c066813f0286453421484792e6213241b983710412132c3ad85450bb605b40b780d10975005e0c1819f035500562358f02802700241af801189de0b92006c1250849002e0048299000e13fa004c01d001207540db800d0022002c05680c1002a004c1ee86090032063cb06809b002e006c0e88027130e392c011c005003f0d7c4b6401b802e002c00880090182004c8fa81d5036e5834304818f00a2005400e8fb50115005e00481d50016030400981b7002247d4b06800d00a2007401a88c11f6a007c7e580170035007e00580ad00220024060801323ea00341ee8019013607540db960d0c12063c028911d002a00dc0ad40138016030405f8009003e004c06f806d10d6168a009c01500160304006800903aa08b40db801d002600d4165960d298214b42539579024e04240bb8327280d007e00f802300120b2c02d8015001602b400681d5036e0074009960d013e5304296814d0d66078c16c829a8047002c056800903aa06dc3169572803f005400581b1015a0044006800903aa08b40db801d2a1e530429683ad094e006c1f9801f2f861a749308911135e01d40148283004654e411586332ad218ec31c821b0a3d00a600a800903aa06dc005950f298202b4006801f24c225ec15d808510d5008e00481d5036e003400a801d0a5a08b4a6084a70d3a26bcbe18911046a0eb414182b12a723fac3398146803f005400e800903aa06dc005950f0a5a006c006801786ca078a00ac00b018202b405f8011001a00240ea81b70026044c05d81fd096a005c00c8067003e059c1ee806d10d65e34b74400b802200240ea8013002a12d400591f5073202dc01186550782572c2f14023801207540098011002a12d400591f5016202ec00681bf073205848fc911d005a008c0db801d09223a6c1e3814f2eba00bc01380791e06261c01e815b1f25009e008800903aa06dc00e80808017004c0088015096a0eb40168023001a00240ea81b7003a00a403f80732ea2013c93080990a5a0a5c34e84b3004e5eec39880c7122226bc0a782a300163a9c6e08633036a275ca9c92d721763fac819820308720f4a014c0130022005425a83ad005a008c006800903aa06dc00e8031052e5f0c34e8e9b1bb6053c0148ea70a5a00144eb8127122226bc85d8f631eb2166c26284c12ea500c60098011002a12d4011800903aa06dc00e80410062020c0228e9b007200a4bc685ad27921864ba2852d0ac218ac0528176808b0024175819705c101060098011096a00240ea820b0b920c6a018c0130022005425a80230012075400e80411d36376c01c80290b5a14b42fb80df00610106006800903aa06dc00e82eb01be) (ReplayFast.packedGroup 6 0x3464c401180120b940038c932c661112007c00f0016322a007c9c7000230eca978009000e320c1658c8505ca13bc0028125001e0d9c52e400f801218b41728165080645f42e88c76800f00240028425002200141dd800709de5562003c011000a001c1dd83650b321b2c00082e9001e1194002830b06ce4e2423d81650045004600480030026004427784e319c1004e0028003306100460048005084a0014003835f019a1b2c23c814307ae5cc4be6400784a2000cc448009000a10940038001000a007414b800f09de0ba2007c00913cd001e002800704a203d2003c3bb2ab1001600480070002016c01a80050026064c9fc801500222f441dd8b8b08ba4a5c3f687c9001e55aa008c0130022000200ac009002a001c00280130326079c9fc8251000200d45ce8b4f04ae1b1c1b092f1156214fc0b240158012001c00280130326079c0fb81371d7a00249188007000a004c0c993f9000200d412889f309ba047c01583610d8e288446097f508b218cc52392968027004c6da8013000a0094000805b0c9654ba009c001008600240028251000200d4003923100262d845d68a4b03be023a009c00730760024000923100b600b4bfa8633000a59443e390f310f202e2008c009000e00140c981e704a25a6c0088b51171a0db427592f10a7e0892008c009000e00140c98251051a2d3c6d283610c665fd4555400f801200d45ce80592e52059452540078002002400282e509de00441288b4b001e064c0038b7700062db406680290c9628d409b811f028a06440cc83c31d3d00460048003317a2db2007c00900062db417283bb001e11745b1400f80120b94002800316da0944000803516ee008400484eb0aca040403583c32c1a63c406b873c801b14fcb12400380b60006001800506be00040058003000a27444e6800f0c5e004c3639789152e0d9c2cb86ad139625b4070800d138a00444de40138006034a006c235019a00340c8400f80061192006d51713790006001800500160034007835f04a2062c00289d1136e271c4de830b0d8e004c4e2800905ca218c71187ed103a139c000401380120b941de80cd08f20d9478989890d36272a008c86708c2581c17789ca801f000cc1c400d8006001400f825300070024001800d0025000e00180130016003c12880090036064c1b58115005600ec0ff8011002a2eb41b680cc802b064c23c801516ee15042318864802b064c0f3801507224ff48e4801680232d845a58b5103ce28b40fa808906b20a3caf7400f8012000c0058013001e09440158b4f16a2136423c811700122d3c5a5869b1fc6022401c8eeb16ad003e00480030026002c192802b0a6e13340088019175a050c0078bd9004e0f5c0e48f570b165f6c66e8e24804f052487a400f8012002c1928003002600ac29b84cd022a003c01340198012002c0018325002600ac29b84cd007604541b680cd005200645b7800f163e00fa008c1c506da0024008401b8012028c0de8b8c802b079c1c8803e80070024001800b00260454012801b005e050c00a897f17c603fc2a1803e802b00240178015004a006c0058013022a00c45ce89f308f200cc0048537173a2ddc1b08ac30d3606a40448b8b2a3a05d41db80c4806700244f98115007d00c60048003005e050c00a80250036004c08a80ff0a8606440cc8019007e48c43a4811f0b9600c453d83bb07863d3a018c009022a03e414f805d1b560bc4513402f80120054012801b002604545c6811f147614dc01781cf110100be004802789ae3a9a012c00909de138c5c6401b80060c948e9800f0016006c5ec8bad02860f5c7a380c31ead006e004800b00060054007801b00260094a5c80ab31821a6c12d402580121b1c00781db0dfa212c42687c90eba00945ca84450286095489783eb02e10096363832523a600949c6845f16f500960a1801880372f8c5ea8ba901560f5c0a181a72699005600183250016064c00a83452ca607fc2319084802b064c009800b002a079c12e40158012279c0c982e516ee006c066400380160054128800280375df40ab92f280072d745b080090326118c2358002802b007400d801504a22d4200dc00b04a22d8200ac009002a09445a740158012004c00d80890d36005200dc6c500364b9c1288b5c80371364009811f10961f2400d8251169a51ac7f18b568037052c51b401584a21372009c0090016004c00d8251005e022400a8025004e5a6c0188b5d169e2d44b5a92e68063002400a82510026002c00d802f01120094013969b00622e649188b8d0c6e4b9c425884d101e1e7c8a68697061218043018b7908060a0c0914031802a0944009800b003600bc0448025004e5a6c01884d902864dbc3e390f30f361f4c37e832b0efa18cc124944c8063005412880130016006c0178089004a009cb4d8ba925ce212c3e4838516f5009e5f18b61175a00240a18b9d08f21364366936f28a61f343e387d10ba220243cd87d30ec218bc5c5914d06561df4264816d02de2f44186843f0372034479f84bb23a218ecb4b4025811200ec0128b6116ee2eb426c8479028612643e8838b2a51009601d969b006600945a580cd16c613640a2847903225f0c0138b6c804b18dc01d836b06da00e45a881552a2e0cc429d8017833e009200ac013001600bc1288015002e514c018803396ba))) (q (ReplayFast.packedGroup 2 0xb2c4608f488017002400782e50776001c002800b18f230e413c82cb09a231ec7a4836714b6059408580588017002400782e50776002c006800905ca004c622400d8012003c00582e5077600441658f49000a0d9c00482e507760044165800d02ca299c009d6330199003600482e509ce041c3e687c32cf6) (q (ReplayFast.packedGroup 1 0x24316800506022cac09b866f1dd10036007864b000f0024172800709a213bc13c89c88017001c000800b08b2004422e800d187900460038c79001b) (ReplayFast.packedGroup 0 0x600141af800b000200241e1800f05ca0eec003800d1b6a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39076 : (runProg 6 (evenMask 217) (s39076,get4 s39076 0) p39076).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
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
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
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
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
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
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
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
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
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
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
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
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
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
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 36, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h52 h64 h76 h84 h90 h93 h96 h100 h102 h107 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s39076 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3782,Z7613,(R u1 Z4 1)⟩,⟨(R u1 Z814 1),(R (R Z4874 u76 76) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1871,(R Z5458 u102 102),Z1871,Z1871⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z6854 u52 52) u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4060 u90 90),Z7787,(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5018,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u57 Z2099 57),(R Z5637 u96 96),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2914,(R (R Z7007 u52 52) u116 116),Z2914,Z2914⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4436 u96 96) u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1221 84),Z5270,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),Z5784,(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7164,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z632,(R Z4749 u76 76),Z632,Z632⟩,⟨(R u93 Z1595 93),(R (R Z5367 u90 90) u102 102),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2487,Z6206,Z2487,Z2487⟩,⟨Z3503,(R Z7354 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3829,(R (R Z7680 u52 52) u116 116),(R u65 Z28 65)⟩,⟨Z864,(R Z4921 u90 90),Z864,Z864⟩,⟨Z1931,Z5494,Z1931,Z1931⟩,⟨(R Z2770 u125 125),(R (R Z6881 u52 52) u116 116),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R Z298 u102 102),Z4248,(R (R Z7810 u52 52) u116 116),(R Z298 u102 102)⟩,⟨(R u30 Z1084 30),Z5044,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z2164,(R Z5713 u102 102),Z2164,Z2164⟩,⟨(R u121 Z2952 121),Z7048,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z454,(R Z4523 u102 102),Z454,Z454⟩,⟨(R u30 Z1305 30),Z5289,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2336,(R Z5806 u107 107),Z2336,Z2336⟩,⟨Z3333,(R Z7217 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z687,(R (R (R Z4788 u76 76) u90 90) u102 102),Z687,Z687⟩,⟨(R u65 Z1698 65),(R (R Z5383 u90 90) u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2518 57),Z6726,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3579,(R Z7447 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3866,(R Z7737 u28 28),(R u1 Z45 1)⟩,⟨(R u84 Z903 84),(R Z4946 u90 90),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u7 Z1996 7),(R (R Z5605 u96 96) u102 102),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2850,(R (R Z6915 u52 52) u116 116),Z2850,Z2850⟩⟩,⟨⟨(R u71 Z331 71),(R Z4288 u90 90),(R (R Z7828 u52 52) u116 116),(R u71 Z331 71)⟩,⟨(R Z1127 u94 94),(R Z5206 u90 90),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2204,(R Z5734 u102 102),Z2204,Z2204⟩,⟨(R u57 Z3022 57),Z7083,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z499,(R Z4619 u107 107),Z499,Z499⟩,⟨Z1378,Z5306,Z1378,Z1378⟩,⟨Z2407,Z5831,Z2407,Z2407⟩,⟨Z3384,Z7260,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4829 u76 76) u96 96) u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1758,(R Z5399 u90 90),Z1758,Z1758⟩,⟨(R (R Z2585 u54 54) u58 58),Z6757,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3674,(R (R Z7477 u52 52) u116 116),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3990 u76 76),(R (R (R Z7757 u28 28) u52 52) u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z952 84),(R Z4987 u96 96),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2044,(R (R Z5621 u96 96) u107 107),Z2044,Z2044⟩,⟨Z2868,Z6968,Z2868,Z2868⟩⟩,⟨⟨(R u71 Z363 71),(R Z4319 u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1167 71),(R Z5242 u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u36 Z2250 36),(R Z5755 u107 107),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7140,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z555,Z4711,Z555,Z555⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5326 u90 90),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R Z2452 u107 107),Z5856,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3439,Z7284,Z3439,Z3439⟩⟩,⟨⟨Z771,(R (R Z4858 u76 76) u102 102),Z771,Z771⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5415 u90 90),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R Z2634 u52 52),(R Z6808 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3738,(R (R Z7544 u52 52) u116 116),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3789,Z7624,(R u1 Z13 1)⟩,⟨(R u1 Z825 1),(R Z4882 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1893,(R Z5473 u107 107),Z1893,Z1893⟩,⟨(R Z2745 u61 61),Z6859,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z263,Z4092,(R (R Z7792 u52 52) u116 116),Z263⟩,⟨(R u93 Z1051 93),(R Z5023 u107 107),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u121 Z2119 121),(R Z5641 u96 96),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z2928 u128 128),(R (R Z7020 u52 52) u116 116),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4445 u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1235,Z5276,Z1235,Z1235⟩,⟨Z2310,Z5788,Z2310,Z2310⟩,⟨Z3257,(R (R Z7172 u52 52) u116 116),Z3257,Z3257⟩⟩,⟨⟨Z647,(R (R Z4771 u76 76) u96 96),Z647,Z647⟩,⟨(R u30 Z1608 30),(R (R Z5371 u90 90) u102 102),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2495,Z6638,Z2495,Z2495⟩,⟨Z3524,(R (R Z7375 u52 52) u116 116),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3835,(R (R Z7703 u52 52) u116 116),(R u65 Z32 65)⟩,⟨Z883,Z4930,Z883,Z883⟩,⟨(R (R Z1948 u46 46) u54 54),Z5500,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u126 Z2807 126),Z6895,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4262 u90 90) u96 96),Z7814,(R u71 Z318 71)⟩,⟨Z1103,Z5054,Z1103,Z1103⟩,⟨Z2175,(R (R Z5717 u102 102) u107 107),Z2175,Z2175⟩,⟨(R u121 Z2957 121),Z7061,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z461,(R Z4543 u102 102),Z461,Z461⟩,⟨Z1358,Z5293,Z1358,Z1358⟩,⟨(R Z2345 u125 125),(R Z5812 u107 107),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3341,Z7243,Z3341,Z3341⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z4792 u76 76) u90 90),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u65 Z1704 65),(R (R Z5387 u90 90) u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2541 121),Z6733,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3642,(R Z7452 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3881,(R Z7743 u28 28),(R u65 Z65 65)⟩,⟨Z917,(R Z4950 u90 90),Z917,Z917⟩,⟨(R u71 Z2012 71),(R Z5609 u96 96),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2854,Z6926,Z2854,Z2854⟩⟩,⟨⟨(R u7 Z335 7),(R Z4297 u90 90),Z7834,(R u7 Z335 7)⟩,⟨(R u7 Z1135 7),Z5212,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2212,(R Z5739 u102 102),Z2212,Z2212⟩,⟨(R u57 Z3032 57),Z7107,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z518,Z4639,Z518,Z518⟩,⟨(R u84 Z1429 84),Z5311,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2426,Z5839,Z2426,Z2426⟩,⟨Z3390,Z7266,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4833 u76 76) u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1762 u100 100),(R Z5403 u90 90),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2605,Z6764,Z2605,Z2605⟩,⟨Z3708,(R (R Z7484 u52 52) u116 116),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4006 u76 76) u102 102),(R Z7763 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z998 84),(R Z5002 u102 102),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z2076,(R Z5625 u96 96),Z2076,Z2076⟩,⟨Z2874,Z6979,Z2874,Z2874⟩⟩,⟨⟨(R u71 Z367 71),Z4343,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1174 71),(R Z5246 u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2254,Z5764,Z2254,Z2254⟩,⟨(R (R Z3119 u116 116) u128 128),Z7148,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z564,(R (R Z4735 u76 76) u90 90),Z564,Z564⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z5344 u90 90) u96 96),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2461,Z5861,Z2461,Z2461⟩,⟨Z3447,(R (R Z7292 u52 52) u116 116),Z3447,Z3447⟩⟩,⟨⟨Z779,(R Z4862 u76 76),Z779,Z779⟩,⟨(R u36 Z1820 36),(R Z5433 u96 96),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2655,Z6833,Z2655,Z2655⟩,⟨Z3757,Z7558,Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3805,(R (R Z7641 u52 52) u116 116),(R u65 Z19 65)⟩,⟨(R u65 Z845 65),(R Z4886 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1914,(R Z5478 u107 107),Z1914,Z1914⟩,⟨Z2755,Z6866,Z2755,Z2755⟩⟩,⟨⟨Z284,(R Z4203 u96 96),Z7799,Z284⟩,⟨(R u93 Z1064 93),Z5035,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z2136,(R Z5645 u96 96),Z2136,Z2136⟩,⟨(R u57 Z2940 57),Z7026,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4453 u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5281 u107 107),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5793 u107 107),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7198,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z657,(R Z4776 u76 76),Z657,Z657⟩,⟨Z1659,(R Z5375 u90 90),Z1659,Z1659⟩,⟨(R Z2504 u128 128),Z6713,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3548,(R (R Z7393 u52 52) u116 116),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3854,Z7724,(R u1 Z36 1)⟩,⟨(R Z887 u20 20),Z4936,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u7 Z1981 7),Z5508,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2821 u102 102),Z6903,(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4275 u90 90),Z7820,(R u71 Z322 71)⟩,⟨Z1109,(R Z5198 u90 90),Z1109,Z1109⟩,⟨Z2185,(R (R Z5722 u102 102) u107 107),Z2185,Z2185⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7072 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z484,Z4572,Z484,Z484⟩,⟨(R Z1365 u28 28),Z5297,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2380 126),(R Z5816 u107 107),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3355,(R Z7250 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z705,(R (R Z4796 u76 76) u90 90),Z705,Z705⟩,⟨(R u36 Z1715 36),(R Z5391 u90 90),(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨(R u121 Z2548 121),Z6741,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3654,Z7465,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3885,(R Z7747 u28 28),(R u65 Z69 65)⟩,⟨Z935,Z4959,Z935,Z935⟩,⟨(R u71 Z2019 71),(R Z5613 u96 96),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2858,Z6938,Z2858,Z2858⟩⟩,⟨⟨(R u7 Z339 7),(R Z4303 u90 90),(R (R Z7842 u52 52) u116 116),(R u7 Z339 7)⟩,⟨(R u7 Z1145 7),Z5219,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2242,(R Z5745 u102 102),Z2242,Z2242⟩,⟨(R u121 Z3046 121),(R Z7128 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4659,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u93 Z1487 93),(R (R Z5318 u90 90) u107 107),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2435,Z5848,Z2435,Z2435⟩,⟨Z3422,Z7273,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4837 u76 76) u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u36 Z1767 36),(R Z5407 u90 90),(R u36 Z1767 36),(R u36 Z1767 36)⟩,⟨Z2611,Z6786,Z2611,Z2611⟩,⟨Z3715,(R (R Z7510 u52 52) u116 116),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4022 u76 76),(R (R (R Z7768 u28 28) u52 52) u116 116),(R u84 Z179 84)⟩,⟨(R u84 Z1008 84),(R Z5008 u102 102),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z2080 u102 102),(R Z5629 u96 96),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z2878,(R (R Z6990 u52 52) u116 116),Z2878,Z2878⟩⟩,⟨⟨Z386,(R (R Z4427 u96 96) u102 102),Z386,Z386⟩,⟨Z1197,(R Z5261 u102 102),Z1197,Z1197⟩,⟨Z2258,Z5772,Z2258,Z2258⟩,⟨(R u126 Z3204 126),Z7154,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z571 u28 28),(R Z4741 u76 76),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1571,(R (R Z5348 u90 90) u96 96),Z1571,Z1571⟩,⟨(R (R Z2477 u46 46) u64 64),Z5867,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3471,Z7301,Z3471,Z3471⟩⟩,⟨⟨Z799,(R Z4866 u76 76),Z799,Z799⟩,⟨(R u36 Z1827 36),(R Z5437 u96 96),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R Z2660 u116 116),(R Z6841 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3761,(R Z7593 u28 28),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3824,Z7661,(R u65 Z23 65)⟩,⟨(R u65 Z853 65),(R Z4894 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1922 u102 102),Z5488,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2764,Z6874,Z2764,Z2764⟩⟩,⟨⟨Z294,Z4238,Z7805,Z294⟩,⟨Z1077,Z5039,Z1077,Z1077⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5649 u96 96),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z2947 57),Z7038,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z444,(R Z4464 u96 96),Z444,Z444⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5285,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2325,(R Z5799 u107 107),Z2325,Z2325⟩,⟨Z3321,Z7204,Z3321,Z3321⟩⟩,⟨⟨Z680,(R Z4782 u76 76),Z680,Z680⟩,⟨(R u65 Z1689 65),(R Z5379 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2509 57),Z6719,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3570,(R (R Z7421 u52 52) u116 116),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3861,(R (R Z7730 u52 52) u116 116),(R u1 Z40 1)⟩,⟨(R u84 Z891 84),(R Z4942 u90 90),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u7 Z1990 7),(R (R Z5601 u96 96) u102 102),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2828,Z6909,Z2828,Z2828⟩⟩,⟨⟨(R u71 Z327 71),(R Z4283 u90 90),Z7824,(R u71 Z327 71)⟩,⟨Z1121,(R Z5202 u90 90),Z1121,Z1121⟩,⟨Z2194,(R Z5727 u102 102),Z2194,Z2194⟩,⟨Z3018,Z7078,Z3018,Z3018⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4594 u107 107),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1372,Z5301,Z1372,Z1372⟩,⟨(R u126 Z2393 126),Z5822,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3375,(R Z7254 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z714 7),(R Z4803 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u36 Z1724 36),(R Z5395 u90 90),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2560,(R (R Z6746 u52 52) u116 116),Z2560,Z2560⟩,⟨Z3663,Z7470,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z88,(R Z3974 u76 76),(R (R (R Z7752 u28 28) u52 52) u116 116),Z88⟩,⟨(R u84 Z945 84),(R Z4983 u96 96),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z2030,(R (R Z5617 u96 96) u107 107),Z2030,Z2030⟩,⟨Z2863,Z6943,Z2863,Z2863⟩⟩,⟨⟨(R u7 Z343 7),(R Z4308 u90 90),(R (R Z7848 u52 52) u116 116),(R u7 Z343 7)⟩,⟨(R u71 Z1158 71),(R (R Z5238 u96 96) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2246,(R Z5751 u102 102),Z2246,Z2246⟩,⟨(R u121 Z3059 121),(R Z7134 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z548,Z4679,Z548,Z548⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5322 u90 90),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R Z2448 u107 107),Z5852,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3430,Z7278,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4853 u76 76) u102 102),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1791,(R Z5411 u90 90),Z1791,Z1791⟩,⟨Z2626,(R (R Z6791 u52 52) u116 116),Z2626,Z2626⟩,⟨Z3722,(R (R Z7537 u52 52) u116 116),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4042 u76 76),Z7778,(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5013,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u57 Z2086 57),(R Z5633 u96 96),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z6996 u28 28),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4432 u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1209 84),(R Z5266 u102 102),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u36 Z2262 36),Z5780,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3231,Z7160,Z3231,Z3231⟩⟩,⟨⟨Z621,(R Z4745 u76 76),Z621,Z621⟩,⟨(R u93 Z1590 93),(R (R Z5363 u90 90) u102 102),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2481,Z5872,Z2481,Z2481⟩,⟨Z3495,Z7337,Z3495,Z3495⟩⟩,⟨⟨(R Z808 u96 96),(R (R Z4870 u76 76) u107 107),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u36 Z1836 36),(R Z5441 u96 96),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R Z2664 u116 116),(R Z6845 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3775,Z7607,Z3775,Z3775⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3784,Z7615,(R u1 Z5 1)⟩,⟨(R u1 Z817 1),(R (R Z4875 u76 76) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1879,(R Z5461 u102 102),Z1879,Z1879⟩,⟨(R (R Z2741 u54 54) u61 61),Z6856,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4070 u96 96),Z7788,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1023,Z5019,Z1023,Z1023⟩,⟨(R u57 Z2102 57),(R Z5638 u96 96),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2920,(R (R Z7014 u52 52) u116 116),Z2920,Z2920⟩⟩,⟨⟨(R u65 Z418 65),(R Z4439 u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1224,Z5273,Z1224,Z1224⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),Z5785,(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨Z3254,(R (R Z7165 u52 52) u116 116),Z3254,Z3254⟩⟩,⟨⟨(R u93 Z635 93),(R Z4750 u76 76),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1597,(R (R Z5368 u90 90) u102 102),Z1597,Z1597⟩,⟨Z2489,(R (R (R Z6562 u28 28) u52 52) u116 116),Z2489,Z2489⟩,⟨Z3505,(R Z7358 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3830,(R (R Z7685 u52 52) u116 116),(R u65 Z29 65)⟩,⟨Z871,(R Z4924 u96 96),Z871,Z871⟩,⟨Z1937,Z5496,Z1937,Z1937⟩,⟨(R Z2771 u125 125),(R (R Z6883 u52 52) u116 116),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4255 u90 90),Z7811,(R u7 Z302 7)⟩,⟨(R u30 Z1087 30),Z5045,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2166,(R Z5714 u102 102),Z2166,Z2166⟩,⟨(R u121 Z2953 121),Z7049,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z455,(R Z4527 u102 102),Z455,Z455⟩,⟨(R (R Z1312 u28 28) u58 58),Z5290,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2339,(R Z5808 u107 107),Z2339,Z2339⟩,⟨Z3335,Z7222,Z3335,Z3335⟩⟩,⟨⟨Z691,(R (R Z4789 u76 76) u90 90),Z691,Z691⟩,⟨(R u65 Z1700 65),(R (R Z5384 u90 90) u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2524 57),(R (R Z6729 u52 52) u116 116),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3611,(R Z7448 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3868,(R (R (R Z7739 u28 28) u52 52) u116 116),(R u65 Z62 65)⟩,⟨(R u84 Z906 84),(R Z4947 u90 90),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u7 Z1997 7),(R (R Z5606 u96 96) u102 102),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2851,Z6920,Z2851,Z2851⟩⟩,⟨⟨(R u71 Z332 71),(R Z4291 u90 90),(R (R Z7830 u52 52) u116 116),(R u71 Z332 71)⟩,⟨(R Z1128 u94 94),(R Z5207 u90 90),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2207,(R Z5735 u102 102),Z2207,Z2207⟩,⟨(R u57 Z3029 57),Z7084,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z503,Z4623,Z503,Z503⟩,⟨Z1389,Z5308,Z1389,Z1389⟩,⟨Z2413,Z5834,Z2413,Z2413⟩,⟨Z3385,Z7261,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4830 u76 76) u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5400 u90 90),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6759,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3675,Z7480,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z3997 u76 76) u96 96),(R Z7759 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z961,(R Z4988 u96 96),Z961,Z961⟩,⟨(R u36 Z2047 36),(R (R Z5622 u96 96) u107 107),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2869,Z6973,Z2869,Z2869⟩⟩,⟨⟨(R u71 Z364 71),(R Z4327 u102 102),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1169 71),(R Z5243 u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u36 Z2251 36),(R Z5757 u107 107),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7145,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z557,Z4716,Z557,Z557⟩,⟨(R u62 (R u30 Z1516 30) 62),(R (R (R Z5341 u90 90) u96 96) u102 102),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R Z2453 u107 107),Z5857,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3443,(R (R Z7285 u52 52) u116 116),Z3443,Z3443⟩⟩,⟨⟨Z774,(R (R Z4859 u76 76) u107 107),Z774,Z774⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5416 u90 90),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R Z2635 u52 52),(R (R Z6816 u52 52) u116 116),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3739,Z7545,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3792,(R (R Z7625 u52 52) u116 116),(R u1 Z15 1)⟩,⟨(R u1 Z827 1),(R Z4883 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1897,(R Z5474 u107 107),Z1897,Z1897⟩,⟨Z2746,(R (R Z6861 u52 52) u116 116),Z2746,Z2746⟩⟩,⟨⟨Z267,Z4116,(R (R Z7794 u52 52) u116 116),Z267⟩,⟨(R u93 Z1054 93),(R Z5027 u107 107),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u121 Z2126 121),(R Z5642 u96 96),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z2929 u116 116) u128 128),Z7022,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4447 u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1239 57),(R Z5277 u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2313,(R Z5790 u107 107),Z2313,Z2313⟩,⟨(R (R Z3258 u125 125) u128 128),Z7191,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z652,(R (R Z4773 u76 76) u102 102),Z652,Z652⟩,⟨(R u30 Z1609 30),(R (R Z5372 u90 90) u102 102),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2498,(R (R Z6646 u52 52) u116 116),Z2498,Z2498⟩,⟨Z3545,(R (R Z7381 u52 52) u116 116),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3837,Z7707,(R u65 Z33 65)⟩,⟨Z884,Z4933,Z884,Z884⟩,⟨(R (R Z1949 u46 46) u54 54),Z5504,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 Z2809 126),Z6896,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4263 u90 90) u96 96),(R (R Z7815 u52 52) u116 116),(R u71 Z319 71)⟩,⟨Z1105,(R Z5193 u90 90),Z1105,Z1105⟩,⟨Z2177,(R (R Z5718 u102 102) u107 107),Z2177,Z2177⟩,⟨(R u121 Z2961 121),Z7063,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z462,(R Z4548 u102 102),Z462,Z462⟩,⟨(R Z1362 u28 28),Z5294,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2346 u125 125),(R Z5813 u107 107),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3351,(R (R Z7246 u52 52) u116 116),Z3351,Z3351⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4793 u76 76) u90 90),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1706,(R (R Z5388 u90 90) u107 107),Z1706,Z1706⟩,⟨(R u121 Z2542 121),Z6737,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3644,Z7456,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3882,(R Z7744 u28 28),(R u65 Z66 65)⟩,⟨Z928,(R Z4951 u90 90),Z928,Z928⟩,⟨(R u71 Z2013 71),(R Z5610 u96 96),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2855,Z6927,Z2855,Z2855⟩⟩,⟨⟨(R u7 Z336 7),(R Z4298 u90 90),(R (R Z7835 u52 52) u116 116),(R u7 Z336 7)⟩,⟨(R u7 Z1137 7),Z5214,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2213,(R Z5740 u102 102),Z2213,Z2213⟩,⟨(R u57 Z3033 57),(R Z7108 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z519,Z4644,Z519,Z519⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R Z5314 u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨Z2429,Z5841,Z2429,Z2429⟩,⟨Z3412,Z7267,Z3412,Z3412⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4834 u76 76) u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1763 u102 102),(R Z5404 u90 90),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2607 u116 116),(R (R Z6777 u52 52) u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3710,(R (R Z7486 u52 52) u116 116),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4014 u76 76) u107 107),(R (R (R Z7764 u28 28) u52 52) u116 116),Z141⟩,⟨(R u84 Z1001 84),(R (R Z5003 u102 102) u107 107),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z5626 u96 96),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨Z2875,(R (R Z6980 u52 52) u116 116),Z2875,Z2875⟩⟩,⟨⟨(R u71 Z368 71),Z4355,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1175 71),(R Z5258 u102 102),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2255,Z5766,Z2255,Z2255⟩,⟨(R Z3120 u128 128),Z7149,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z568,(R Z4736 u76 76),Z568,Z568⟩,⟨Z1553,(R (R Z5345 u90 90) u96 96),Z1553,Z1553⟩,⟨Z2463,Z5864,Z2463,Z2463⟩,⟨Z3449,Z7295,Z3449,Z3449⟩⟩,⟨⟨Z780,(R Z4863 u76 76),Z780,Z780⟩,⟨(R u36 Z1822 36),(R (R Z5434 u96 96) u107 107),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2656,(R (R Z6837 u52 52) u116 116),Z2656,Z2656⟩,⟨Z3758,(R (R Z7559 u52 52) u116 116),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3806,(R Z7648 u28 28),(R u65 Z20 65)⟩,⟨(R u65 Z847 65),(R Z4887 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1919 u102 102),(R Z5479 u107 107),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2757,(R (R Z6867 u52 52) u116 116),Z2757,Z2757⟩⟩,⟨⟨Z285,(R Z4211 u102 102),Z7800,Z285⟩,⟨(R u93 Z1067 93),Z5036,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z2138,(R Z5646 u96 96),Z2138,Z2138⟩,⟨(R u57 Z2941 57),(R (R Z7029 u52 52) u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z436,(R Z4455 u96 96),Z436,Z436⟩,⟨(R u121 Z1276 121),(R Z5282 u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5794 u107 107),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R Z3263 u125 125),Z7199,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u30 Z658 30),(R Z4777 u76 76),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u1 Z1663 1),(R Z5376 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2505 u128 128),Z6715,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3560,(R (R Z7395 u52 52) u116 116),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3858,(R (R Z7725 u52 52) u116 116),(R u1 Z37 1)⟩,⟨(R Z888 u20 20),(R Z4937 u90 90),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u7 Z1984 7),(R (R Z5598 u96 96) u102 102),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2825,Z6905,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z324 71),(R Z4276 u90 90),(R (R Z7821 u52 52) u116 116),(R u71 Z324 71)⟩,⟨Z1112,(R (R Z5199 u90 90) u107 107),Z1112,Z1112⟩,⟨Z2186,(R (R Z5723 u102 102) u107 107),Z2186,Z2186⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7074,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4575,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R Z1366 u28 28),Z5298,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u126 Z2384 126),Z5818,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3357,(R Z7251 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4797 u76 76) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1718,(R Z5392 u90 90),Z1718,Z1718⟩,⟨(R u121 Z2550 121),Z6742,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3656,(R (R Z7466 u52 52) u116 116),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3895 u76 76),(R Z7749 u28 28),(R u65 Z70 65)⟩,⟨(R Z938 u20 20),(R (R Z4980 u96 96) u102 102),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u71 Z2021 71),(R Z5614 u96 96),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2859,Z6939,Z2859,Z2859⟩⟩,⟨⟨(R u7 Z340 7),(R Z4304 u90 90),Z7843,(R u7 Z340 7)⟩,⟨(R u7 Z1146 7),Z5221,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2243,(R Z5748 u102 102),Z2243,Z2243⟩,⟨(R u121 Z3048 121),(R Z7130 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4663,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u93 Z1490 93),(R Z5319 u90 90),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2437,Z5849,Z2437,Z2437⟩,⟨Z3425,Z7274,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4849 u76 76) u102 102),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u36 Z1770 36),(R Z5408 u90 90),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R Z2612 u116 116),Z6787,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3716,(R (R Z7520 u52 52) u116 116),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4023 u76 76),Z7771,(R (R Z189 u76 76) u100 100)⟩,⟨(R u84 Z1010 84),(R Z5009 u102 102),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z2081 u100 100),(R Z5630 u96 96),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2888,(R Z6993 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u1 Z389 1),(R Z4429 u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1198,(R Z5263 u102 102),Z1198,Z1198⟩,⟨(R u36 Z2259 36),Z5776,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R u126 Z3207 126),(R (R Z7156 u52 52) u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z572 u28 28),(R (R Z4742 u76 76) u107 107),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1572,(R (R Z5349 u90 90) u96 96),Z1572,Z1572⟩,⟨(R (R Z2478 u46 46) u64 64),Z5868,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3472,Z7302,Z3472,Z3472⟩⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R Z4867 u76 76),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R u36 Z1829 36),(R Z5438 u96 96),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R Z2661 u116 116),(R Z6842 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3762,(R (R (R Z7595 u28 28) u52 52) u116 116),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3826,(R (R Z7665 u52 52) u116 116),(R u65 Z25 65)⟩,⟨(R u65 Z854 65),(R Z4897 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1923,Z5489,Z1923,Z1923⟩,⟨(R Z2766 u125 125),Z6875,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R Z295 u102 102),Z4239,(R (R Z7806 u52 52) u116 116),(R Z295 u102 102)⟩,⟨Z1079,Z5041,Z1079,Z1079⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5650 u96 96),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7042,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z450,(R Z4465 u96 96),Z450,Z450⟩,⟨(R u30 Z1293 30),Z5286,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2330,(R Z5800 u107 107),Z2330,Z2330⟩,⟨Z3323,Z7207,Z3323,Z3323⟩⟩,⟨⟨Z682,(R Z4783 u76 76),Z682,Z682⟩,⟨(R u65 Z1692 65),(R Z5380 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2512 57),Z6720,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3572,(R (R Z7442 u52 52) u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3862,(R Z7733 u28 28),(R u1 Z41 1)⟩,⟨(R u84 Z894 84),(R (R Z4943 u90 90) u107 107),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u7 Z1992 7),(R (R Z5602 u96 96) u102 102),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2829,Z6911,Z2829,Z2829⟩⟩,⟨⟨(R u71 Z328 71),(R Z4284 u90 90),(R (R Z7825 u52 52) u116 116),(R u71 Z328 71)⟩,⟨(R Z1123 u94 94),(R Z5203 u90 90),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2196,(R Z5728 u102 102),Z2196,Z2196⟩,⟨(R u57 Z3019 57),Z7079,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4607 u107 107),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1373,Z5302,Z1373,Z1373⟩,⟨Z2401,Z5824,Z2401,Z2401⟩,⟨Z3376,(R (R (R Z7255 u28 28) u52 52) u116 116),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z716 7),(R Z4806 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u36 Z1726 36),(R Z5396 u90 90),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2570,Z6749,Z2570,Z2570⟩,⟨Z3670,Z7471,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3984 u76 76),(R Z7753 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z947 84),(R Z4984 u96 96),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u36 Z2036 36),(R (R Z5618 u96 96) u107 107),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2864,(R (R Z6944 u52 52) u116 116),Z2864,Z2864⟩⟩,⟨⟨(R u7 Z344 7),(R Z4311 u90 90),(R (R Z7849 u52 52) u116 116),(R u7 Z344 7)⟩,⟨(R u71 Z1161 71),(R Z5239 u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u36 Z2247 36),(R Z5752 u102 102),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3071,(R (R (R Z7135 u28 28) u52 52) u116 116),Z3071,Z3071⟩⟩,⟨⟨Z550,Z4683,Z550,Z550⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5323 u90 90),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R Z2449 u107 107),Z5853,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3433,Z7279,Z3433,Z3433⟩⟩,⟨⟨Z758,(R (R Z4854 u76 76) u102 102),Z758,Z758⟩,⟨Z1803,(R Z5412 u90 90),Z1803,Z1803⟩,⟨Z2629,Z6794,Z2629,Z2629⟩,⟨Z3733,Z7539,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4046 u76 76),Z7779,(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5015,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u57 Z2089 57),(R Z5634 u96 96),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z6997 u28 28),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4433 u96 96) u107 107),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1212,(R Z5267 u102 102),Z1212,Z1212⟩,⟨Z2280,Z5781,Z2280,Z2280⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7161 u52 52) u116 116),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u93 Z628 93),(R Z4746 u76 76),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u93 Z1591 93),(R (R (R Z5364 u90 90) u102 102) u107 107),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2482,Z5958,Z2482,Z2482⟩,⟨Z3498,Z7338,Z3498,Z3498⟩⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R (R Z4871 u76 76) u107 107),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R (R u36 Z1839 36) u52 52),(R Z5442 u96 96),(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨Z2665,(R (R (R Z6846 u28 28) u52 52) u116 116),Z2665,Z2665⟩,⟨Z3776,Z7608,Z3776,Z3776⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3786,(R (R Z7616 u52 52) u116 116),(R u1 Z6 1)⟩,⟨(R u1 Z819 1),(R Z4876 u76 76),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1885,(R Z5462 u102 102),Z1885,Z1885⟩,⟨(R (R Z2743 u54 54) u61 61),Z6857,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4071 u96 96),(R (R Z7789 u52 52) u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1044 u29 29),Z5020,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u121 Z2115 121),(R Z5639 u96 96),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z2925 u116 116) u128 128),Z7017,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4440 u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1227 84),Z5274,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R Z2294 u76 76) u100 100),Z5786,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3255,(R (R Z7168 u52 52) u116 116),Z3255,Z3255⟩⟩,⟨⟨(R u93 Z641 93),(R (R Z4768 u76 76) u90 90),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1598,(R (R Z5369 u90 90) u102 102),Z1598,Z1598⟩,⟨Z2491,Z6614,Z2491,Z2491⟩,⟨Z3519,(R (R (R Z7360 u28 28) u52 52) u116 116),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3831,(R Z7693 u28 28),(R u65 Z30 65)⟩,⟨Z873,(R Z4926 u102 102),Z873,Z873⟩,⟨(R (R Z1945 u46 46) u54 54),Z5497,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u126 Z2800 126),Z6893,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4256 u90 90),Z7812,(R u7 Z309 7)⟩,⟨Z1088,Z5052,Z1088,Z1088⟩,⟨Z2171,(R Z5715 u102 102),Z2171,Z2171⟩,⟨(R u121 Z2955 121),(R (R Z7051 u52 52) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z456,(R Z4531 u102 102),Z456,Z456⟩,⟨Z1341,Z5291,Z1341,Z1341⟩,⟨(R Z2342 u125 125),(R Z5810 u107 107),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3337,(R (R Z7225 u52 52) u116 116),Z3337,Z3337⟩⟩,⟨⟨Z693,(R (R (R Z4790 u76 76) u90 90) u107 107),Z693,Z693⟩,⟨(R u65 Z1701 65),(R (R Z5385 u90 90) u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2535 121),Z6731,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3613,(R Z7449 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3875,(R Z7741 u28 28),(R u65 Z63 65)⟩,⟨Z909,(R Z4948 u90 90),Z909,Z909⟩,⟨(R u71 Z2007 71),(R (R Z5607 u96 96) u102 102),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2852,Z6924,Z2852,Z2852⟩⟩,⟨⟨(R u71 Z333 71),(R Z4292 u90 90),Z7831,(R u71 Z333 71)⟩,⟨Z1129,(R Z5209 u96 96),Z1129,Z1129⟩,⟨Z2209,(R Z5736 u102 102),Z2209,Z2209⟩,⟨(R u57 Z3030 57),Z7087,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z514,Z4627,Z514,Z514⟩,⟨Z1390,Z5309,Z1390,Z1390⟩,⟨Z2418,Z5837,Z2418,Z2418⟩,⟨Z3386,Z7262,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4831 u76 76) u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5401 u90 90),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2592,Z6760,Z2592,Z2592⟩,⟨Z3677,(R (R Z7481 u52 52) u116 116),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3998 u76 76) u96 96),(R Z7760 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z969,(R Z4989 u96 96),Z969,Z969⟩,⟨Z2050,(R (R Z5623 u96 96) u107 107),Z2050,Z2050⟩,⟨Z2872,Z6976,Z2872,Z2872⟩⟩,⟨⟨(R u71 Z365 71),Z4331,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1171 71),(R Z5244 u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2252,(R Z5759 u107 107),Z2252,Z2252⟩,⟨Z3107,Z7146,Z3107,Z3107⟩⟩,⟨⟨Z559,Z4727,Z559,Z559⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z5342 u90 90) u96 96),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2454,Z5858,Z2454,Z2454⟩,⟨Z3445,(R (R Z7288 u52 52) u116 116),Z3445,Z3445⟩⟩,⟨⟨Z776,(R Z4860 u76 76),Z776,Z776⟩,⟨(R Z1817 u107 107),(R Z5417 u90 90),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2637 u52 52),Z6818,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3754,(R (R Z7550 u52 52) u116 116),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3801,(R (R Z7628 u52 52) u116 116),(R u1 Z16 1)⟩,⟨(R u65 Z840 65),(R Z4884 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1908,(R Z5475 u107 107),Z1908,Z1908⟩,⟨Z2748,Z6864,Z2748,Z2748⟩⟩,⟨⟨Z268,(R Z4191 u90 90),(R (R Z7796 u52 52) u116 116),Z268⟩,⟨Z1056,(R Z5028 u107 107),Z1056,Z1056⟩,⟨(R u121 Z2128 121),(R Z5643 u96 96),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z2930 u116 116) u128 128),Z7024,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4450 u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1250 57),(R Z5278 u107 107),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5791 u107 107),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7192 u28 28),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z653,(R Z4774 u76 76),Z653,Z653⟩,⟨Z1614,(R (R Z5373 u90 90) u107 107),Z1614,Z1614⟩,⟨(R Z2501 u128 128),Z6678,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3546,Z7383,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3839,(R (R Z7710 u52 52) u116 116),(R u65 Z34 65)⟩,⟨(R Z885 u20 20),Z4934,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5506,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u126 Z2813 126),(R (R Z6899 u52 52) u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4271 u90 90) u102 102),(R (R Z7817 u52 52) u116 116),(R u71 Z320 71)⟩,⟨Z1106,(R (R Z5195 u90 90) u96 96),Z1106,Z1106⟩,⟨Z2180,(R (R Z5719 u102 102) u107 107),Z2180,Z2180⟩,⟨(R u121 Z2962 121),(R (R Z7066 u52 52) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z465,(R Z4551 u102 102),Z465,Z465⟩,⟨(R Z1363 u28 28),Z5295,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2347 u125 125),(R Z5814 u107 107),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3352,(R Z7248 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4794 u76 76) u90 90),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1712,(R (R Z5389 u90 90) u107 107),Z1712,Z1712⟩,⟨(R u121 Z2544 121),(R Z6738 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3651,Z7462,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3883,(R Z7745 u28 28),(R u65 Z67 65)⟩,⟨Z930,(R Z4953 u96 96),Z930,Z930⟩,⟨(R u71 Z2016 71),(R Z5611 u96 96),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2856,(R (R Z6930 u52 52) u116 116),Z2856,Z2856⟩⟩,⟨⟨(R u7 Z337 7),(R Z4299 u90 90),(R (R Z7838 u52 52) u116 116),(R u7 Z337 7)⟩,⟨(R u7 Z1139 7),Z5215,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2214,(R Z5741 u102 102),Z2214,Z2214⟩,⟨(R u57 Z3034 57),(R Z7118 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z540 u76 76),Z4647,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u93 Z1484 93),(R (R Z5316 u90 90) u102 102),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2430,Z5842,Z2430,Z2430⟩,⟨Z3413,Z7268,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4835 u76 76) u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1764 u100 100) u102 102),(R Z5405 u90 90),(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨(R Z2608 u116 116),Z6782,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3712,(R (R Z7488 u52 52) u116 116),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),(R (R Z4015 u76 76) u107 107),(R Z7765 u28 28),(R u36 Z159 36)⟩,⟨(R u84 Z1004 84),(R Z5005 u102 102),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z5627 u96 96),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨Z2876,Z6981,Z2876,Z2876⟩⟩,⟨⟨(R u71 Z369 71),Z4359,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1177,(R (R Z5259 u102 102) u107 107),Z1177,Z1177⟩,⟨(R u36 Z2256 36),Z5767,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R Z3121 u116 116),(R (R Z7150 u52 52) u116 116),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R Z569 u28 28),(R (R Z4738 u76 76) u96 96),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1560,(R (R Z5346 u90 90) u96 96),Z1560,Z1560⟩,⟨Z2472,Z5865,Z2472,Z2472⟩,⟨Z3469,Z7299,Z3469,Z3469⟩⟩,⟨⟨Z782,(R Z4864 u76 76),Z782,Z782⟩,⟨(R u36 Z1823 36),(R Z5435 u96 96),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2658,(R Z6839 u28 28),Z2658,Z2658⟩,⟨Z3759,(R (R Z7564 u52 52) u116 116),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3808,(R (R (R Z7650 u28 28) u52 52) u116 116),(R u65 Z21 65)⟩,⟨(R u65 Z849 65),(R Z4888 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1920 u102 102),(R Z5480 u107 107),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2758,Z6869,Z2758,Z2758⟩⟩,⟨⟨Z287,(R Z4219 u107 107),(R (R Z7801 u52 52) u116 116),Z287⟩,⟨Z1072,Z5037,Z1072,Z1072⟩,⟨Z2145,(R Z5647 u96 96),Z2145,Z2145⟩,⟨(R u57 Z2945 57),(R (R Z7034 u52 52) u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z440,(R Z4459 u96 96),Z440,Z440⟩,⟨(R u121 Z1277 121),(R Z5283 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2321 u61 61),(R Z5796 u107 107),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3317,(R (R Z7200 u52 52) u116 116),Z3317,Z3317⟩⟩,⟨⟨Z663,(R Z4779 u76 76),Z663,Z663⟩,⟨(R u1 Z1666 1),(R Z5377 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2506 u128 128),Z6716,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3564,(R (R Z7409 u52 52) u116 116),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3859,Z7727,(R u1 Z38 1)⟩,⟨Z889,(R (R Z4939 u90 90) u96 96),Z889,Z889⟩,⟨(R u7 Z1986 7),(R (R (R Z5599 u96 96) u102 102) u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2826,Z6906,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4277 u90 90) u107 107),Z7822,(R u71 Z325 71)⟩,⟨Z1115,(R Z5200 u90 90),Z1115,Z1115⟩,⟨Z2187,(R (R Z5724 u102 102) u107 107),Z2187,Z2187⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7075,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z488 u76 76),Z4576,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1368,Z5299,Z1368,Z1368⟩,⟨(R u126 Z2386 126),Z5819,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3372,(R Z7252 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4798 u76 76) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1720,(R Z5393 u90 90),Z1720,Z1720⟩,⟨(R u121 Z2551 121),Z6743,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3658,Z7468,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3911 u90 90),(R Z7750 u28 28),(R u65 Z71 65)⟩,⟨(R Z940 u20 20),(R Z4981 u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u71 Z2022 71),(R Z5615 u96 96),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2860,Z6940,Z2860,Z2860⟩⟩,⟨⟨(R u7 Z341 7),(R Z4306 u90 90),(R (R Z7844 u52 52) u116 116),(R u7 Z341 7)⟩,⟨(R u7 Z1148 7),(R (R Z5236 u96 96) u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u36 Z2244 36),(R Z5749 u102 102),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u121 Z3055 121),(R Z7132 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z545 u107 107),Z4666,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z5320 u90 90),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2441,Z5850,Z2441,Z2441⟩,⟨Z3427,Z7275,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4850 u76 76) u102 102) u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u36 Z1771 36),(R Z5409 u90 90),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2613,Z6788,Z2613,Z2613⟩,⟨Z3718,(R Z7527 u28 28),Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z194,(R Z4030 u76 76),Z7773,Z194⟩,⟨(R u84 Z1013 84),(R Z5010 u102 102),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R Z2082 u100 100) u102 102),(R Z5631 u96 96),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z6994 u28 28),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4430 u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1203 u20 20),(R Z5264 u102 102),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u36 Z2260 36),Z5777,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z7158,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨Z599,(R Z4743 u76 76),Z599,Z599⟩,⟨(R Z1574 u29 29),(R (R Z5350 u90 90) u96 96),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R Z2479 u64 64),Z5869,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3489,(R (R Z7305 u52 52) u116 116),Z3489,Z3489⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z4868 u76 76) u107 107),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u36 Z1831 36),(R Z5439 u96 96),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R Z2662 u116 116),(R Z6843 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3763,Z7600,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3827,(R (R Z7676 u52 52) u116 116),(R u65 Z26 65)⟩,⟨(R u65 Z856 65),(R Z4899 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1925,Z5492,Z1925,Z1925⟩,⟨(R Z2767 u125 125),(R (R Z6876 u52 52) u116 116),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R Z296 u102 102),Z4243,Z7808,(R Z296 u102 102)⟩,⟨(R u30 Z1081 30),Z5042,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5652 u96 96),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z2949 121),(R Z7043 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z452,(R Z4467 u96 96),Z452,Z452⟩,⟨(R u30 Z1294 30),Z5287,(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2332,(R Z5803 u107 107),Z2332,Z2332⟩,⟨Z3325,Z7210,Z3325,Z3325⟩⟩,⟨⟨Z683,(R (R Z4784 u76 76) u90 90),Z683,Z683⟩,⟨(R u65 Z1694 65),(R Z5381 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2515 57),Z6723,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3574,(R Z7445 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3863,(R Z7734 u28 28),(R u1 Z42 1)⟩,⟨Z897,(R Z4944 u90 90),Z897,Z897⟩,⟨(R u7 Z1993 7),(R (R Z5603 u96 96) u102 102),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2830,Z6912,Z2830,Z2830⟩⟩,⟨⟨(R u71 Z329 71),(R Z4286 u90 90),Z7826,(R u71 Z329 71)⟩,⟨(R Z1124 u94 94),(R Z5204 u90 90),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2198,(R Z5730 u102 102),Z2198,Z2198⟩,⟨(R u57 Z3020 57),(R (R Z7080 u52 52) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z493,(R Z4611 u107 107),Z493,Z493⟩,⟨Z1374,Z5303,Z1374,Z1374⟩,⟨Z2402,Z5825,Z2402,Z2402⟩,⟨Z3378,(R Z7256 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4827 u76 76) u96 96) u102 102),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1729,(R Z5397 u90 90),Z1729,Z1729⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6753,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3671,(R (R Z7472 u52 52) u116 116),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3986 u76 76) u90 90),(R Z7754 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z948 84),(R Z4985 u96 96),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u36 Z2041 36),(R (R Z5619 u96 96) u107 107),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z2865,Z6951,Z2865,Z2865⟩⟩,⟨⟨(R u71 Z361 71),(R Z4317 u96 96),(R (R Z7852 u52 52) u116 116),(R u71 Z361 71)⟩,⟨(R u71 Z1163 71),(R Z5240 u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2248,(R Z5753 u107 107),Z2248,Z2248⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7136 u28 28),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z551,Z4686,Z551,Z551⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5324 u90 90),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R Z2450 u107 107),Z5854,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3434,(R (R Z7281 u52 52) u116 116),Z3434,Z3434⟩⟩,⟨⟨Z765,(R (R Z4856 u76 76) u102 102),Z765,Z765⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5413 u90 90),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2632,Z6795,Z2632,Z2632⟩,⟨Z3735,Z7541,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4058 u90 90),(R (R Z7780 u52 52) u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5016,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u57 Z2095 57),(R Z5635 u96 96),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2907,(R (R (R Z6999 u28 28) u52 52) u116 116),Z2907,Z2907⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4434 u96 96) u107 107),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u84 Z1215 84),(R Z5268 u107 107),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R Z2289 u100 100) u107 107),Z5782,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7162,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z629,(R Z4747 u76 76),Z629,Z629⟩,⟨(R u93 Z1592 93),(R (R Z5365 u90 90) u102 102),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2484,(R (R Z6022 u52 52) u116 116),Z2484,Z2484⟩,⟨Z3500,Z7340,Z3500,Z3500⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R (R Z4872 u76 76) u107 107),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R (R u36 Z1842 36) u52 52),(R Z5454 u102 102),(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,⟨Z2719,(R Z6847 u28 28),Z2719,Z2719⟩,⟨Z3778,(R (R Z7610 u52 52) u116 116),Z3778,Z3778⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3787,(R (R Z7621 u52 52) u116 116),(R u1 Z7 1)⟩,⟨(R u1 Z823 1),(R Z4878 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1888,Z5471,Z1888,Z1888⟩,⟨(R (R Z2744 u54 54) u61 61),Z6858,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z247,(R Z4079 u102 102),Z7791,Z247⟩,⟨Z1046,(R Z5022 u107 107),Z1046,Z1046⟩,⟨(R u121 Z2117 121),(R Z5640 u96 96),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z2926 u116 116) u128 128),Z7019,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4443 u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1232 u96 96),Z5275,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2295,Z5787,Z2295,Z2295⟩,⟨Z3256,(R (R Z7170 u52 52) u116 116),Z3256,Z3256⟩⟩,⟨⟨(R u93 Z644 93),(R Z4769 u76 76),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R Z1604 u96 96),(R (R Z5370 u90 90) u102 102),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2493,(R (R Z6622 u52 52) u116 116),Z2493,Z2493⟩,⟨Z3521,Z7365,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3833,(R (R (R Z7695 u28 28) u52 52) u116 116),(R u65 Z31 65)⟩,⟨Z882,Z4927,Z882,Z882⟩,⟨(R Z1947 u54 54),Z5498,(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R u126 Z2803 126),Z6894,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4261 u90 90) u96 96),(R (R Z7813 u52 52) u116 116),(R u7 Z317 7)⟩,⟨(R u30 Z1093 30),Z5053,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2173,(R Z5716 u102 102),Z2173,Z2173⟩,⟨(R u121 Z2956 121),Z7060,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z459,(R Z4539 u102 102),Z459,Z459⟩,⟨Z1353,Z5292,Z1353,Z1353⟩,⟨(R Z2344 u125 125),(R Z5811 u107 107),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3339,Z7227,Z3339,Z3339⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4791 u76 76) u90 90),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1703 65),(R (R Z5386 u90 90) u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2538 121),Z6732,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3620,(R (R (R Z7451 u28 28) u52 52) u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3880,(R Z7742 u28 28),(R u65 Z64 65)⟩,⟨(R Z915 u90 90),(R Z4949 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u71 Z2010 71),(R (R Z5608 u96 96) u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2853,Z6925,Z2853,Z2853⟩⟩,⟨⟨Z334,(R Z4295 u90 90),(R (R Z7832 u52 52) u116 116),Z334⟩,⟨(R u7 Z1132 7),(R Z5211 u102 102),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2210,(R Z5737 u102 102),Z2210,Z2210⟩,⟨(R u57 Z3031 57),(R (R Z7105 u52 52) u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z515,Z4635,Z515,Z515⟩,⟨Z1393,Z5310,Z1393,Z1393⟩,⟨Z2423,Z5838,Z2423,Z2423⟩,⟨Z3388,(R (R Z7263 u52 52) u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4832 u76 76) u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5402 u90 90),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2596,(R (R Z6762 u52 52) u116 116),Z2596,Z2596⟩,⟨Z3707,Z7483,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4000 u76 76) u96 96),(R (R (R Z7761 u28 28) u52 52) u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z997 84),(R Z4990 u96 96),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z2064,(R (R Z5624 u96 96) u107 107),Z2064,Z2064⟩,⟨Z2873,Z6977,Z2873,Z2873⟩⟩,⟨⟨(R u71 Z366 71),Z4342,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1172 71),(R Z5245 u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u36 Z2253 36),Z5761,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R (R Z3118 u116 116) u128 128),Z7147,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z561,(R Z4734 u76 76),Z561,Z561⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R (R Z5343 u90 90) u96 96) u107 107),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2459,Z5859,Z2459,Z2459⟩,⟨Z3446,(R (R Z7290 u52 52) u116 116),Z3446,Z3446⟩⟩,⟨⟨Z777,(R Z4861 u76 76),Z777,Z777⟩,⟨(R u36 Z1819 36),(R (R Z5432 u96 96) u102 102),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2651,(R (R Z6827 u52 52) u116 116),Z2651,Z2651⟩,⟨Z3756,Z7552,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3803,(R (R Z7630 u52 52) u116 116),(R u1 Z18 1)⟩,⟨(R u65 Z843 65),(R Z4885 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1911,(R Z5476 u107 107),Z1911,Z1911⟩,⟨Z2749,Z6865,Z2749,Z2749⟩⟩,⟨⟨Z269,(R Z4201 u96 96),Z7798,Z269⟩,⟨(R u93 Z1058 93),Z5034,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R Z2131 u107 107),(R Z5644 u96 96),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u57 Z2939 57),(R (R Z7025 u52 52) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4451 u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1256 u29 29),(R Z5279 u107 107),(R Z1256 u29 29),(R Z1256 u29 29)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5792 u107 107),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7197,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z654,(R (R Z4775 u76 76) u107 107),Z654,Z654⟩,⟨(R u30 Z1620 30),(R Z5374 u90 90),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R Z2503 u128 128),(R (R Z6694 u52 52) u116 116),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3547,(R (R Z7390 u52 52) u116 116),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z35,Z3840,(R (R Z7716 u52 52) u116 116),Z35⟩,⟨(R Z886 u20 20),Z4935,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1977,Z5507,Z1977,Z1977⟩,⟨(R u126 Z2816 126),Z6902,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4272 u90 90) u102 102),Z7818,(R u71 Z321 71)⟩,⟨Z1108,(R (R Z5197 u90 90) u102 102),Z1108,Z1108⟩,⟨Z2183,(R (R Z5721 u102 102) u107 107),Z2183,Z2183⟩,⟨(R u121 Z2963 121),Z7071,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z473,(R Z4554 u107 107),Z473,Z473⟩,⟨(R Z1364 u28 28),Z5296,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2377 126),(R Z5815 u107 107),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3353,(R Z7249 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z4795 u76 76) u90 90),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u36 Z1714 36),(R Z5390 u90 90),(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨(R u121 Z2547 121),Z6740,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3653,Z7463,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3884,(R (R (R Z7746 u28 28) u52 52) u116 116),(R u65 Z68 65)⟩,⟨Z932,Z4956,Z932,Z932⟩,⟨(R u71 Z2018 71),(R Z5612 u96 96),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2857,Z6934,Z2857,Z2857⟩⟩,⟨⟨(R u7 Z338 7),(R Z4300 u90 90),(R (R Z7840 u52 52) u116 116),(R u7 Z338 7)⟩,⟨(R u7 Z1141 7),Z5218,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2215,(R Z5742 u102 102),Z2215,Z2215⟩,⟨(R u121 Z3045 121),(R (R Z7126 u52 52) u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4654,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u93 Z1485 93),(R Z5317 u90 90),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2431,Z5846,Z2431,Z2431⟩,⟨Z3415,(R (R Z7270 u52 52) u116 116),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4836 u76 76) u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1765,(R Z5406 u90 90),Z1765,Z1765⟩,⟨(R Z2610 u116 116),(R Z6783 u28 28),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3713,Z7504,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4018 u76 76),(R (R (R Z7766 u28 28) u52 52) u116 116),(R Z162 u20 20)⟩,⟨(R u84 Z1007 84),(R Z5006 u102 102),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z5628 u96 96),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z2877,Z6986,Z2877,Z2877⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4425 u96 96) u102 102),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1182,(R Z5260 u102 102),Z1182,Z1182⟩,⟨(R u36 Z2257 36),Z5768,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨(R (R Z3123 u116 116) u128 128),Z7153,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R Z570 u28 28),(R (R Z4740 u76 76) u102 102),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1562,(R (R Z5347 u90 90) u96 96),Z1562,Z1562⟩,⟨(R (R Z2475 u46 46) u64 64),Z5866,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3470,Z7300,Z3470,Z3470⟩⟩,⟨⟨Z788,(R Z4865 u76 76),Z788,Z788⟩,⟨(R u36 Z1825 36),(R Z5436 u96 96),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2659,(R Z6840 u28 28),Z2659,Z2659⟩,⟨Z3760,(R Z7592 u28 28),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3823,Z7659,(R u65 Z22 65)⟩,⟨(R u65 Z851 65),(R Z4893 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1921 u102 102),Z5486,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2761,(R (R Z6872 u52 52) u116 116),Z2761,Z2761⟩⟩,⟨⟨Z290,Z4231,Z7804,Z290⟩,⟨Z1076,Z5038,Z1076,Z1076⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5648 u96 96),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z2946 57),Z7035,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z443,(R Z4463 u96 96),Z443,Z443⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5284 u107 107),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2323,(R Z5797 u107 107),Z2323,Z2323⟩,⟨Z3319,Z7203,Z3319,Z3319⟩⟩,⟨⟨Z679,(R Z4780 u76 76),Z679,Z679⟩,⟨(R u1 Z1672 1),(R Z5378 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2507,Z6717,Z2507,Z2507⟩,⟨Z3568,(R Z7413 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3860,(R (R Z7728 u52 52) u116 116),(R u1 Z39 1)⟩,⟨(R Z890 u20 20),(R (R Z4941 u90 90) u102 102),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨(R u7 Z1987 7),(R (R Z5600 u96 96) u102 102),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2827,(R Z6907 u28 28),Z2827,Z2827⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4279 u90 90) u107 107),Z7823,(R u71 Z326 71)⟩,⟨Z1118,(R Z5201 u90 90),Z1118,Z1118⟩,⟨Z2188,(R Z5725 u102 102),Z2188,Z2188⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7077,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4585,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1370,Z5300,Z1370,Z1370⟩,⟨(R u126 Z2390 126),Z5821,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3373,(R Z7253 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4800 u76 76) u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u36 Z1723 36),(R Z5394 u90 90),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2556,Z6744,Z2556,Z2556⟩,⟨Z3661,Z7469,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z87,(R Z3939 u107 107),(R Z7751 u28 28),Z87⟩,⟨(R Z942 u20 20),(R (R Z4982 u96 96) u107 107),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u71 Z2023 71),(R Z5616 u96 96),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2862,Z6941,Z2862,Z2862⟩⟩,⟨⟨(R u7 Z342 7),(R Z4307 u90 90),(R (R Z7846 u52 52) u116 116),(R u7 Z342 7)⟩,⟨(R u7 Z1149 7),(R Z5237 u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2245,(R Z5750 u102 102),Z2245,Z2245⟩,⟨(R u121 Z3057 121),(R Z7133 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z547,Z4671,Z547,Z547⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5321 u90 90),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2443,Z5851,Z2443,Z2443⟩,⟨Z3428,(R (R Z7276 u52 52) u116 116),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4852 u76 76) u102 102),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u36 Z1773 36),(R Z5410 u90 90),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2625,Z6789,Z2625,Z2625⟩,⟨Z3719,Z7534,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4038 u76 76),(R (R Z7774 u52 52) u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1017 84),(R Z5011 u102 102),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z2083,(R Z5632 u96 96),Z2083,Z2083⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z6995 u28 28),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4431 u96 96),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1205 u20 20),(R Z5265 u102 102),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2261,Z5779,Z2261,Z2261⟩,⟨Z3211,Z7159,Z3211,Z3211⟩⟩,⟨⟨(R Z620 u29 29),(R Z4744 u76 76),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R Z1577 u29 29),(R (R Z5351 u90 90) u96 96),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R (R Z2480 u46 46) u64 64),Z5871,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3491,Z7314,Z3491,Z3491⟩⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R (R Z4869 u76 76) u107 107),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨(R u36 Z1833 36),(R Z5440 u96 96),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R Z2663 u116 116),(R Z6844 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3764,(R (R Z7603 u52 52) u116 116),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3828,Z7679,(R u65 Z27 65)⟩,⟨Z859,(R Z4900 u76 76),Z859,Z859⟩,⟨Z1928,Z5493,Z1928,Z1928⟩,⟨(R Z2769 u125 125),(R (R Z6879 u52 52) u116 116),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R Z297 u102 102),Z4246,Z7809,(R Z297 u102 102)⟩,⟨Z1082,Z5043,Z1082,Z1082⟩,⟨Z2163,(R Z5712 u102 102),Z2163,Z2163⟩,⟨(R u121 Z2951 121),Z7045,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z453,(R (R Z4518 u102 102) u107 107),Z453,Z453⟩,⟨Z1296,Z5288,Z1296,Z1296⟩,⟨Z2334,(R Z5805 u107 107),Z2334,Z2334⟩,⟨Z3326,(R (R Z7213 u52 52) u116 116),Z3326,Z3326⟩⟩,⟨⟨Z685,(R (R (R Z4786 u76 76) u90 90) u96 96),Z685,Z685⟩,⟨(R u65 Z1695 65),(R (R Z5382 u90 90) u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2516 57),Z6725,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3575,(R Z7446 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3864,(R Z7736 u28 28),(R u1 Z44 1)⟩,⟨(R u84 Z902 84),(R Z4945 u90 90),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u7 Z1995 7),(R (R Z5604 u96 96) u102 102),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2836,Z6913,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z330 71),(R Z4287 u90 90),Z7827,(R u71 Z330 71)⟩,⟨(R Z1126 u94 94),(R Z5205 u90 90),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2202,(R Z5731 u102 102),Z2202,Z2202⟩,⟨(R u57 Z3021 57),Z7081,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z496,(R Z4614 u107 107),Z496,Z496⟩,⟨Z1375,Z5304,Z1375,Z1375⟩,⟨Z2404,Z5828,Z2404,Z2404⟩,⟨Z3382,Z7258,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4828 u76 76) u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1746,(R Z5398 u90 90),Z1746,Z1746⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6754 u28 28),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3672,Z7474,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3988 u76 76) u90 90),(R Z7755 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z950 84),(R Z4986 u96 96),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u36 Z2042 36),(R (R Z5620 u96 96) u107 107),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z2866,(R (R Z6957 u52 52) u116 116),Z2866,Z2866⟩⟩,⟨⟨(R u71 Z362 71),(R Z4318 u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1165 71),(R Z5241 u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2249,(R Z5754 u107 107),Z2249,Z2249⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7139,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z553,Z4691,Z553,Z553⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5325 u90 90),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2451,Z5855,Z2451,Z2451⟩,⟨Z3437,Z7283,Z3437,Z3437⟩⟩,⟨⟨Z770,(R (R Z4857 u76 76) u102 102),Z770,Z770⟩,⟨(R Z1814 u100 100),(R Z5414 u90 90),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2633,(R (R Z6804 u52 52) u116 116),Z2633,Z2633⟩,⟨Z3737,Z7543,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4059 u90 90),Z7781,(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5017,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u57 Z2097 57),(R Z5636 u96 96),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2908,Z7003,Z2908,Z2908⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4435 u96 96) u107 107),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u84 Z1220 84),Z5269,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),Z5783,(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7163,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u93 Z631 93),(R Z4748 u76 76),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u93 Z1594 93),(R (R Z5366 u90 90) u102 102),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2485,Z6202,Z2485,Z2485⟩,⟨Z3501,Z7347,Z3501,Z3501⟩⟩,⟨⟨Z811,(R (R Z4873 u76 76) u107 107),Z811,Z811⟩,⟨(R (R u36 Z1844 36) u52 52),(R (R Z5455 u102 102) u107 107),(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨Z2735,Z6851,Z2735,Z2735⟩,⟨Z3780,Z7611,Z3780,Z3780⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39076 ok39076)
