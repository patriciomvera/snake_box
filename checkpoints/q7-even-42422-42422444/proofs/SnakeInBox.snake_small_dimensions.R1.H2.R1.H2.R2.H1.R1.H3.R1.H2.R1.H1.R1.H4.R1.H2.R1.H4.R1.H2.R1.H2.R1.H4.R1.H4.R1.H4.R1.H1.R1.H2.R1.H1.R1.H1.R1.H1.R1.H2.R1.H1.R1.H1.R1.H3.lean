import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s24071 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 136350985551916) (lf 155653) (lf 155653)) (node (lf 33538393350187) (lf 8781623039076013375510) (lf 33538393350187) (lf 33538393350187)) (lf 16040714443) (lf 1085498367919587536)) (node (node (lf 5436219409) (lf 9150620994035402981440) (lf 5436219409) (lf 5436219409)) (lf 132504104607889) (lf 135804653068487) (lf 3293455)) (node (node (lf 10478020867438799912972) (lf 131957099724906) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 12819259563) (lf 123709890896033) (lf 3359067)) (node (node (lf 810742502202318980) (lf 8781541966586139164680) (lf 810742502202318980) (lf 810742502202318980)) (lf 1468220762757849154) (lf 131957033582760) (lf 1277980))) (node (node (node (lf 4630585349) (lf 8265096207105371308084) (lf 4630585349) (lf 4630585349)) (node (lf 130303739076749) (lf 7453376409769309945894) (lf 130303739076749) (lf 130303739076749)) (lf 132505178579089) (lf 1859763)) (node (node (lf 10403111059) (lf 1736788) (lf 10403111059) (lf 10403111059)) (lf 12282388643) (lf 8120901719) (lf 3162411)) (node (node (lf 2080595991) (lf 6272559592575707807752) (lf 2080595991) (lf 2080595991)) (lf 1432179870104141854) (lf 1053968771877191842) (lf 3441003)) (node (node (lf 1035927981531652258) (lf 6493920523659648335884) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 12175328513094859710530) (lf 129207851638955) (lf 112161460944936))) (node (node (node (lf 11275411588) (lf 112162400469046) (lf 11275411588) (lf 11275411588)) (node (lf 7449600047) (lf 7969930296323065118788) (lf 7449600047) (lf 7449600047)) (lf 1531272257522516036) (lf 16577781943)) (node (node (lf 810733704834072708) (lf 117661435084876) (lf 810733704834072708) (lf 810733704834072708)) (lf 3691307031) (lf 190221820510234) (lf 3277119)) (node (node (lf 105563922071696) (lf 8559964864919107715080) (lf 105563922071696) (lf 105563922071696)) (lf 12953567408) (lf 135805726957799) (lf 3252619)) (node (node (lf 57727112224777) (lf 8191102043237306908684) (lf 57727112224777) (lf 57727112224777)) (lf 1495237412451287052) (lf 13503521126143666995246) (lf 98967589650476))) (node (node (node (lf 647199) (lf 1572928) (lf 647199) (lf 647199)) (lf 91882494649641645491159056) (lf 52232775721031) (lf 3187075)) (node (node (lf 5972959255) (lf 131955623329876) (lf 5972959255) (lf 5972959255)) (lf 532535) (lf 123160269340878) (lf 3375437)) (node (node (lf 12013887651) (lf 8560036922513145774088) (lf 12013887651) (lf 12013887651)) (lf 14161633475) (lf 9076843046387410583718) (lf 8486276978811053899804)) (node (node (lf 1044931881915957412) (lf 7305631311597431685142) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 5436465227) (lf 1076488969238724782) (lf 136350985551916)))) (node (node (node (node (lf 548899) (lf 7822284277342989189172) (lf 548899) (lf 548899)) (node (lf 33538393350181) (lf 8781442900588476366880) (lf 33538393350181) (lf 33538393350181)) (lf 8781650092566125297862) (lf 1085497268139327664)) (node (node (lf 10805715081) (lf 136352327729216) (lf 10805715081) (lf 10805715081)) (lf 8855301943827497320592) (lf 9076798002144061571270) (lf 3277079)) (node (node (lf 121506572230805) (lf 1103472078591655956) (lf 121506572230805) (lf 121506572230805)) (lf 12752142490) (lf 1013431976714698912) (lf 3277151)) (node (node (lf 10847144912192706764834) (lf 7969930263337716285448) (lf 10847144912192706764834) (lf 10847144912192706764834)) (lf 12027736550504854511682) (lf 1925227) (lf 136349911810076))) (node (node (node (lf 13221568645) (lf 117659824472116) (lf 13221568645) (lf 13221568645)) (node (lf 1062944631225090188) (lf 8781559997477323096102) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1080978823360118928) (lf 2007253)) (node (node (lf 7748434236364146507923) (lf 1753174) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1482805) (lf 8120967257) (lf 3326251)) (node (node (lf 6375596055) (lf 7969660047360073564168) (lf 6375596055) (lf 6375596055)) (lf 12953575599) (lf 195719646969892) (lf 3211631)) (node (node (lf 22542605918217) (lf 7453151215494289850380) (lf 22542605918217) (lf 22542605918217)) (lf 113263389532354) (lf 1062978719843958954) (lf 131952670539816))) (node (node (node (lf 42333143932933) (lf 123157516910646) (lf 42333143932933) (lf 42333143932933)) (node (lf 16040468655) (lf 8560199086184591867974) (lf 16040468655) (lf 16040468655)) (lf 119311307530389) (lf 8121032793)) (node (node (lf 954862087519248516) (lf 131955086458956) (lf 954862087519248516) (lf 954862087519248516)) (lf 105015642742935) (lf 15101304989) (lf 3522881)) (node (node (lf 123158188531856) (lf 7231844327605877866504) (lf 123158188531856) (lf 123158188531856)) (lf 1597507) (lf 135805324288167) (lf 3506553)) (node (node (lf 7046766601) (lf 7305586274501646270484) (lf 7046766601) (lf 7046766601)) (lf 121509793849541) (lf 13503516619794991923246) (lf 105564659515436))) (node (node (node (lf 1695889) (lf 8265096213702441074752) (lf 1695889) (lf 1695889)) (lf 106114751783081) (lf 103367511432038939215151126) (lf 3350935)) (node (node (lf 270357) (lf 126458199326806) (lf 270357) (lf 270357)) (lf 991287) (lf 14967029966) (lf 3211601)) (node (node (lf 3557105701) (lf 7231916385199915925512) (lf 3557105701) (lf 3557105701)) (lf 5704884293) (lf 7584161895) (lf 98966515908636)) (node (node (lf 1400875) (lf 8781370837496880168982) (lf 1400875) (lf 1400875)) (lf 5302214727) (lf 62129856716849) (lf 112161729380396)))) (node (node (node (node (lf 1597573) (lf 116560312827956) (lf 1597573) (lf 1597573)) (node (lf 11068316686594672459788) (lf 8560262115688654241824) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 12396716465226540220432) (lf 1666396739890462770)) (node (node (lf 14027071633) (lf 128656551526476) (lf 14027071633) (lf 14027071633)) (lf 3691421747) (lf 9076798002144061472918) (lf 3195173)) (node (node (lf 990879889489084564) (lf 6124949611188743929864) (lf 990879889489084564) (lf 990879889489084564)) (lf 4362575925) (lf 843875) (lf 3391845)) (node (node (lf 100617059377319) (lf 8781650052977196253192) (lf 100617059377319) (lf 100617059377319)) (lf 127008023109831) (lf 1630361895557480490) (lf 98967321215016))) (node (node (node (lf 11074183301) (lf 105565330604086) (lf 11074183301) (lf 11074183301)) (node (lf 3288719399) (lf 8781650069469870669862) (lf 3288719399) (lf 3288719399)) (lf 696403) (lf 8121147447)) (node (node (lf 5704687637) (lf 128658296356966) (lf 5704687637) (lf 5704687637)) (lf 99517816152213) (lf 136904298930389) (lf 3211569)) (node (node (lf 4362346525) (lf 6272568599774962565128) (lf 4362346525) (lf 4362346525)) (lf 1581121) (lf 61029942616103) (lf 3309935)) (node (node (lf 57727649128487) (lf 8559955859918876213260) (lf 57727649128487) (lf 57727649128487)) (lf 128656686538946) (lf 15906726061) (lf 8634031081983163662376))) (node (node (node (lf 112711552966797) (lf 131953610063926) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819226791) (lf 8781695125257353756746) (lf 12819226791) (lf 12819226791)) (lf 119311307415701) (lf 136905708437720)) (node (node (lf 118209782145171) (lf 9150548947436481200212) (lf 118209782145171) (lf 118209782145171)) (lf 855784546461073558) (lf 1008927826794610844) (lf 3211591)) (node (node (lf 2886000675) (lf 6272640657369000624136) (lf 2886000675) (lf 2886000675)) (lf 6644359235) (lf 127008828350631) (lf 3391869)) (node (node (lf 97318121824393) (lf 7231862348601457147924) (lf 97318121824393) (lf 97318121824393)) (lf 130306155323533) (lf 132507192058031) (lf 8633941012189639344172))) (node (node (node (lf 1140957193) (lf 116561118134336) (lf 1140957193) (lf 1140957193)) (lf 97318390276241) (lf 122610110881991) (lf 3211529)) (node (node (lf 5972959241) (lf 131955757547606) (lf 5972959241) (lf 5972959241)) (lf 434217) (lf 53332287299617) (lf 3375445)) (node (node (lf 99517413499043) (lf 7969786148149640167432) (lf 99517413499043) (lf 99517413499043)) (lf 117111747289221) (lf 7584161833) (lf 105563585773596)) (node (node (lf 1342130966160039970) (lf 7969849206241004863510) (lf 1342130966160039970) (lf 1342130966160039970)) (lf 7449731143) (lf 132507192107241) (lf 116559775957036)))) (node (node (node (node (lf 106663500726404) (lf 136351522422836) (lf 106663500726404) (lf 106663500726404)) (node (lf 130303739125925) (lf 8560081975002093977638) (lf 130303739125925) (lf 130303739125925)) (lf 132505178595533) (lf 2023651)) (node (node (lf 10134659219) (lf 117661971955796) (lf 10134659219) (lf 10134659219)) (lf 1482931) (lf 66526426882133) (lf 3227943)) (node (node (lf 2214846491) (lf 7674476113383164837896) (lf 2214846491) (lf 2214846491)) (lf 4094074909) (lf 15504007363) (lf 3228009)) (node (node (lf 819750800968704162) (lf 5903624713299868942348) (lf 819750800968704162) (lf 819750800968704162)) (lf 126458200178887) (lf 130307900137643) (lf 9150404808059149271080))) (node (node (node (lf 92918464454789) (lf 128655075131446) (lf 92918464454789) (lf 92918464454789)) (node (lf 4228243499) (lf 7969930285327948841008) (lf 4228243499) (lf 4228243499)) (lf 14295916691) (lf 16712130791)) (node (node (lf 99516339626117) (lf 1917034) (lf 99516339626117) (lf 99516339626117)) (lf 134152566636692) (lf 136354476007638) (lf 3424565)) (node (node (lf 106113677893777) (lf 7305586267904576503816) (lf 106113677893777) (lf 106113677893777)) (lf 4362477601) (lf 65427854647335) (lf 3482023)) (node (node (lf 3288670245) (lf 7453160222693544607756) (lf 3288670245) (lf 3288670245)) (lf 42336231399437) (lf 1080994218401956012) (lf 136350717116456))) (node (node (node (lf 918828892453732493) (lf 123158187999296) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 35737416605737) (lf 8781695128555888640080) (lf 35737416605737) (lf 35737416605737)) (lf 9002984002601856041108) (lf 2007277)) (node (node (lf 14362787991) (lf 9150621005030519259220) (lf 14362787991) (lf 14362787991)) (lf 1107989974220062870) (lf 6510338079) (lf 3342663)) (node (node (lf 15235063971) (lf 7453232278088559411208) (lf 15235063971) (lf 15235063971)) (lf 15235326147) (lf 135805189808295) (lf 3506557)) (node (node (lf 128104984289445) (lf 7674755343157132083220) (lf 128104984289445) (lf 128104984289445)) (lf 8707854109071898132620) (lf 1080995317913796782) (lf 116559775957036))) (node (node (node (lf 3288473609) (lf 117660629778496) (lf 3288473609) (lf 3288473609)) (lf 132503030833297) (lf 119311441649815) (lf 3195149)) (node (node (lf 1270031589472165906) (lf 128657893703776) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 8120705065) (lf 123710025179297) (lf 3490133)) (node (node (lf 810742502202319010) (lf 7674728314962298044424) (lf 810742502202319010) (lf 810742502202319010)) (lf 116561454579844) (lf 132506789404841) (lf 8855301932278463594524)) (node (node (lf 15771984035) (lf 7969885235038023893014) (lf 15771984035) (lf 15771984035)) (lf 14966989007) (lf 132507057856721) (lf 123156845821996))))) (node (node (node (node (node (lf 286725) (lf 100067638165556) (lf 286725) (lf 286725)) (node (lf 26941055131661) (lf 8781695096670051434518) (lf 26941055131661) (lf 26941055131661)) (lf 14966972615) (lf 1085498367919587504)) (node (node (lf 10805715085) (lf 9150639008433912496192) (lf 10805715085) (lf 10805715085)) (lf 7084346957107568115856) (lf 122609976533143) (lf 3326223)) (node (node (lf 88521223397525) (lf 136355146301546) (lf 88521223397525) (lf 88521223397525)) (lf 12819259547) (lf 123709622460577) (lf 3391835)) (node (node (lf 1368103) (lf 7674755336560062316552) (lf 1368103) (lf 1368103)) (lf 1468229558850871362) (lf 136355080093864) (lf 9150593952646429409308))) (node (node (node (lf 4630618117) (lf 8634031088580233429044) (lf 4630618117) (lf 4630618117)) (node (lf 792728653582860428) (lf 8191246172719034187814) (lf 792728653582860428) (lf 792728653582860428)) (lf 132506252353681) (lf 1728691)) (node (node (lf 12013723795) (lf 123159664394326) (lf 12013723795) (lf 12013723795)) (lf 12282388627) (lf 66526963769429) (lf 3195179)) (node (node (lf 4228112411) (lf 6493920521460625080328) (lf 4228112411) (lf 4228112411)) (lf 11732417495893667069982) (lf 7046996005) (lf 3457387)) (node (node (lf 1384489) (lf 7010429357724455305228) (lf 1384489) (lf 1384489)) (lf 113813212455107) (lf 1071986469458690250) (lf 116559507521576))) (node (node (node (lf 11275468937) (lf 8634031089679745056822) (lf 11275468937) (lf 11275468937)) (node (lf 11879702699) (lf 8191327254005001420868) (lf 11879702699) (lf 11879702699)) (lf 1531272257522515988) (lf 16577650871)) (node (node (lf 954848892909928580) (lf 123158993305676) (lf 954848892909928580) (lf 954848892909928580)) (lf 34638307581975) (lf 190221015138330) (lf 3326271)) (node (node (lf 123156108116112) (lf 8781325793804024987656) (lf 123156108116112) (lf 123156108116112)) (lf 12953567392) (lf 131407277777095) (lf 3408249)) (node (node (lf 3288670217) (lf 8781695091172493295628) (lf 3288670217) (lf 3288670217)) (lf 114912724082885) (lf 110620845065368920025317422) (lf 100067101294636))) (node (node (node (lf 647215) (lf 8265060184905422045248) (lf 647215) (lf 647215)) (lf 91882494649641645356941328) (lf 48934106488855) (lf 3195139)) (node (node (lf 188425) (lf 136353669906516) (lf 188425) (lf 188425)) (lf 8120705079) (lf 15034212566) (lf 3457357)) (node (node (lf 15235113123) (lf 8781397851398063046664) (lf 15235113123) (lf 15235113123)) (lf 15235375299) (lf 9076870068535266164902) (lf 8855211860285916020764)) (node (node (lf 1044928033423917192) (lf 7969714098252183502870) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 5436465223) (lf 1974385) (lf 1409068)))) (node (node (node (node (lf 1161964990027153412) (lf 8633941016587685855284) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 33538124849165) (lf 7969849211738563002400) (lf 33538124849165) (lf 33538124849165)) (lf 1712209) (lf 811091)) (node (node (lf 11879456905) (lf 116561923440716) (lf 11879456905) (lf 11879456905)) (lf 8855301943827497287824) (lf 8191327264458147414166) (lf 3326231)) (node (node (lf 88521223348365) (lf 5460866824533992112136) (lf 88521223348365) (lf 88521223348365)) (lf 12752076954) (lf 1013431976446263456) (lf 3318163)) (node (node (lf 10847144912193109426215) (lf 8191327221019652587528) (lf 10847144912193109426215) (lf 10847144912193109426215)) (lf 118211393151171) (lf 61030076604459) (lf 94569274638376))) (node (node (node (lf 10000375941) (lf 123157382692916) (lf 10000375941) (lf 10000375941)) (node (lf 1062946280693858444) (lf 8191291208715307974694) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 1080987069898670224) (lf 2007221)) (node (node (lf 1220629) (lf 128657893703776) (lf 1220629) (lf 1220629)) (lf 3557187621) (lf 123709622509781) (lf 3457325)) (node (node (lf 6375858207) (lf 5682272789415183171592) (lf 6375858207) (lf 6375858207)) (lf 106115691372719) (lf 195720049623076) (lf 3244399)) (node (node (lf 57727112241189) (lf 7674512144379207122956) (lf 57727112241189) (lf 57727112241189)) (lf 1053955576194228418) (lf 1071985919098699946) (lf 136350717116456))) (node (node (node (lf 42334217805837) (lf 8855491097756464660534) (lf 42334217805837) (lf 42334217805837)) (node (lf 11745452199) (lf 8781560015069509140550) (lf 11745452199) (lf 11745452199)) (lf 117112149942421) (lf 1693419988264484952)) (node (node (lf 3691241495) (lf 136353133035596) (lf 3691241495) (lf 3691241495)) (lf 135802505322663) (lf 14832804045) (lf 3547567)) (node (node (lf 1335331) (lf 7969714090555602108424) (lf 1335331) (lf 1335331)) (lf 4765294659) (lf 128108608413863) (lf 3187075)) (node (node (lf 97318121824421) (lf 7674521155976508391444) (lf 97318121824421) (lf 97318121824421)) (lf 121509793849485) (lf 132507192090855) (lf 7822284272944942678060))) (node (node (node (lf 1695919) (lf 8486457142587358347328) (lf 1695919) (lf 1695919)) (lf 132503030849705) (lf 122610110882003) (lf 3416479)) (node (node (lf 172041) (lf 9150639020528540401750) (lf 172041) (lf 172041)) (lf 4362510377) (lf 1843297) (lf 3244369)) (node (node (lf 3557138469) (lf 7305703361494888349704) (lf 3557138469) (lf 3557138469)) (lf 5704818693) (lf 8121032807) (lf 7822230220953321111580)) (node (node (lf 1342097980676988962) (lf 6494001593950499291158) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 6375989323) (lf 62129454063665) (lf 8265096202707324796972)))) (node (node (node (node (lf 1335443) (lf 117659824472116) (lf 1335443) (lf 1335443)) (node (lf 97318390292645) (lf 8191120071929467584550) (lf 97318390292645) (lf 97318390292645)) (lf 101553901350691461298487312) (lf 2023669)) (node (node (lf 14027202705) (lf 131955086458956) (lf 14027202705) (lf 14027202705)) (lf 3557187619) (lf 9076798001593970114710) (lf 3227941)) (node (node (lf 990879889489084556) (lf 6493884492663606050824) (lf 990879889489084556) (lf 990879889489084556)) (lf 4362575917) (lf 876643) (lf 3424613)) (node (node (lf 127005338443943) (lf 8781695088973470040072) (lf 127005338443943) (lf 127005338443943)) (lf 117661570228418) (lf 131407546245347) (lf 100066832859176))) (node (node (node (lf 13221666949) (lf 116560447045686) (lf 13221666949) (lf 13221666949)) (node (lf 4228259887) (lf 8781695105466144456742) (lf 4228259887) (lf 4228259887)) (lf 712787) (lf 7986798679)) (node (node (lf 46732801187861) (lf 131956831289446) (lf 46732801187861) (lf 46732801187861)) (lf 134152566751396) (lf 123159866687700) (lf 3244337)) (node (node (lf 6509830173) (lf 6493929528659879837704) (lf 6509830173) (lf 6509830173)) (lf 4362592305) (lf 57731273252903) (lf 3342703)) (node (node (lf 2751782921) (lf 8781316788803793485836) (lf 2751782921) (lf 2751782921)) (lf 1679437) (lf 16175177933) (lf 116559507521576))) (node (node (node (lf 774704907479523460) (lf 136351656640566) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 16040452263) (lf 8191327260602071187536) (lf 16040452263) (lf 16040452263)) (lf 121510330671253) (lf 1121531563521933528)) (node (node (lf 12215050386) (lf 117661971955796) (lf 12215050386) (lf 12215050386)) (lf 1107989974220161190) (lf 1826911) (lf 3227975)) (node (node (lf 11208532131) (lf 6494001586253917896712) (lf 11208532131) (lf 11208532131)) (lf 13356277955) (lf 135805726941383) (lf 3416479)) (node (node (lf 128104984289447) (lf 7305649324896429572116) (lf 128104984289447) (lf 128104984289447)) (lf 8707854109071898132676) (lf 131407411994831) (lf 8855301941074556616748))) (node (node (node (lf 3288473613) (lf 8265105220901695832128) (lf 3288473613) (lf 3288473613)) (lf 132503030833321) (lf 135804653084887) (lf 3227913)) (node (node (lf 729121) (lf 136353804124246) (lf 729121) (lf 729121)) (lf 8120606761) (lf 1585320401457315920) (lf 3391829)) (node (node (lf 99517413531813) (lf 8560081958509419560968) (lf 99517413531813) (lf 99517413531813)) (lf 116561924366530) (lf 8121032745) (lf 7822284264148849655836)) (node (node (lf 11745468587) (lf 8191210135125922136086) (lf 11745468587) (lf 11745468587)) (lf 7449862223) (lf 132507192107185) (lf 8265105209906579554348)))) (node (node (node (node (lf 1089541) (lf 1474612) (lf 1089541) (lf 1089541)) (node (lf 97318390243469) (lf 7969849215037097885734) (lf 97318390243469) (lf 97318390243469)) (lf 132506252353743) (lf 2023635)) (node (node (lf 10403094675) (lf 123159530176596) (lf 10403094675) (lf 10403094675)) (lf 12148170915) (lf 5973401685) (lf 3260711)) (node (node (lf 2214846487) (lf 7969624018563054534664) (lf 2214846487) (lf 2214846487)) (lf 4094009373) (lf 15504007331) (lf 3309929)) (node (node (lf 1035923583082487970) (lf 6051198665889813790732) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 1035945575865442498) (lf 131407411962059) (lf 105564391079976))) (node (node (node (lf 92368641532036) (lf 136351656640566) (lf 92368641532036) (lf 92368641532036)) (node (lf 7449468971) (lf 8191327243009885143088) (lf 7449468971) (lf 7449468971)) (lf 14430134467) (lf 16712130775)) (node (node (lf 117108525670533) (lf 136355548954736) (lf 117108525670533) (lf 117108525670533)) (lf 1499191) (lf 136354476007636) (lf 3522869)) (node (node (lf 123705863938193) (lf 7674521149379438624776) (lf 123705863938193) (lf 123705863938193)) (lf 11806208975238779502624) (lf 131407277777123) (lf 3359091)) (node (node (lf 26940786647049) (lf 7674521151578461880332) (lf 26940786647049) (lf 26940786647049)) (lf 44535388872717) (lf 1957999) (lf 98967589650476))) (node (node (node (lf 918828892453707908) (lf 126456722931776) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 62126769446957) (lf 8560289168072744091736) (lf 62126769446957) (lf 62126769446957)) (lf 9003002017000365523092) (lf 1941725)) (node (node (lf 188437) (lf 126458065109076) (lf 188437) (lf 188437)) (lf 4362526773) (lf 53332690001951) (lf 3162443)) (node (node (lf 11476983971) (lf 7674593206973476683784) (lf 11476983971) (lf 11476983971)) (lf 13624729795) (lf 9076870068535266394310) (lf 3539325)) (node (node (lf 128104447385737) (lf 5903651740395191353366) (lf 128104447385737) (lf 128104447385737)) (lf 8707854107422429315212) (lf 8855513644349823500462) (lf 117659287601196))) (node (node (node (lf 5435957257) (lf 8486511185782886891584) (lf 5435957257) (lf 5435957257)) (lf 106114751733905) (lf 135804250415255) (lf 3162383)) (node (node (lf 10537361555) (lf 131956428636256) (lf 10537361555) (lf 10537361555)) (lf 991297) (lf 123710025113761) (lf 3539285)) (node (node (lf 774711505958748292) (lf 7969876220142187741192) (lf 774711505958748292) (lf 774711505958748292)) (lf 954875284410613892) (lf 136904835915945) (lf 9150449837458353291292)) (node (node (lf 1053937981860438178) (lf 7674755344256643710998) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 16040730831) (lf 132507057856689) (lf 9150620983040286703660))))) (node (node (node (node (node (lf 548869) (lf 100067638165556) (lf 548869) (lf 548869)) (node (lf 33538124898341) (lf 7674638256163890004000) (lf 33538124898341) (lf 33538124898341)) (lf 16040714439) (lf 1085498367919390896)) (node (node (lf 11879456909) (lf 128655746220096) (lf 11879456909) (lf 11879456909)) (lf 8855301943827497320616) (lf 135804653068439) (lf 3522835)) (node (node (lf 88521223397517) (lf 136355548954736) (lf 88521223397517) (lf 88521223397517)) (lf 12819194011) (lf 1013431976714764496) (lf 3440987)) (node (node (lf 10846928735012546469922) (lf 7969903241739952013320) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 1468229559387742274) (lf 1117024664621465768) (lf 123155772080156))) (node (node (node (lf 10000343173) (lf 9150539922645040398388) (lf 10000343173) (lf 10000343173)) (node (lf 1062946280693907620) (lf 8191264187117543702566) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 1080987069898670284) (lf 1108019663920054450)) (node (node (lf 14161207443) (lf 128657222615126) (lf 14161207443) (lf 14161207443)) (lf 1466531) (lf 6510288981) (lf 3244331)) (node (node (lf 6375596059) (lf 7231790284410349322248) (lf 6375596059) (lf 6375596059)) (lf 1432179319744348190) (lf 195720049868868) (lf 3506539)) (node (node (lf 26940786663461) (lf 7231790286609372577804) (lf 26940786663461) (lf 26940786663461)) (lf 129206375243971) (lf 1071986469458690218) (lf 126455112319016))) (node (node (node (lf 92368641532036) (lf 116560447045686) (lf 92368641532036) (lf 92368641532036)) (node (lf 11879702695) (lf 8560262135479863541828) (lf 11879702695) (lf 11879702695)) (lf 1531270608053633044) (lf 1117028512710705334)) (node (node (lf 954862087049461892) (lf 126457528238156) (lf 954862087049461892) (lf 954862087049461892)) (lf 105015642841239) (lf 15101305045) (lf 3350935)) (node (node (lf 123158188531868) (lf 6125039683181291503624) (lf 123158188531868) (lf 123158188531868)) (lf 106115624206496) (lf 131407277777063) (lf 3424633)) (node (node (lf 7046832169) (lf 5903633724897170210836) (lf 7046832169) (lf 7046832169)) (lf 121510062301387) (lf 13503521126143666798638) (lf 8633895976193365557292))) (node (node (node (lf 1216014783430770704) (lf 9150503900445091135552) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 106114751783085) (lf 52232641470535) (lf 3252619)) (node (node (lf 5972877321) (lf 123159664394326) (lf 5972877321) (lf 5972877321)) (lf 450601) (lf 15034212558) (lf 3490125)) (node (node (lf 1351717) (lf 6494019600652427411464) (lf 1351717) (lf 1351717)) (lf 8338874188302428700867) (lf 9076870067985174806694) (lf 9150359765465805717532)) (node (node (lf 1044931881915957384) (lf 8191075027137100775446) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 6376005711) (lf 62129856913489) (lf 8265060173910305767468)))) (node (node (node (node (lf 1204357) (lf 105565196386356) (lf 1204357) (lf 1204357)) (node (lf 11068316686594672508964) (lf 8781587015776552484896) (lf 11068316686594672508964) (lf 11068316686594672508964)) (lf 62128917192781) (lf 811059)) (node (node (lf 14026940553) (lf 117661435084876) (lf 14026940553) (lf 14026940553)) (lf 8855301943827363070096) (lf 9076798002144061571222) (lf 3195163)) (node (node (lf 121506840682645) (lf 5534653800828964536328) (lf 121506840682645) (lf 121506840682645)) (lf 11946770586) (lf 1013430876934635680) (lf 3408225)) (node (node (lf 10847144912193109418018) (lf 8560262102494514708488) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 127007486173379) (lf 1630363545429098570) (lf 8264916056523206393896))) (node (node (node (lf 11074117765) (lf 128654940913716) (lf 11074117765) (lf 11074117765)) (node (lf 1433647) (lf 8191327237512327004198) (lf 1433647) (lf 1433647)) (lf 1080987069898653840) (lf 8121147495)) (node (node (lf 46732801122323) (lf 136354475212896) (lf 46732801122323) (lf 46732801122323)) (lf 4094074917) (lf 136903762043093) (lf 3522861)) (node (node (lf 1318945) (lf 5903633718300100444168) (lf 1318945) (lf 1318945)) (lf 12819292335) (lf 1892455) (lf 3260783)) (node (node (lf 3288670247) (lf 7969660049559096819724) (lf 3288670247) (lf 3288670247)) (lf 128656686547147) (lf 16175177963) (lf 1376296))) (node (node (node (lf 9887797121270329483268) (lf 9150639002936354357302) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 12819226795) (lf 8191327255104513048646) (lf 12819226795) (lf 12819226795)) (lf 121510599237829) (lf 136905775456473)) (node (node (lf 5838921751) (lf 8265105231896812109908) (lf 5838921751) (lf 5838921751)) (lf 135802505322647) (lf 14832803997) (lf 3195205)) (node (node (lf 2617548835) (lf 8191075019440519381000) (lf 2617548835) (lf 2617548835)) (lf 5033730115) (lf 131407143526599) (lf 3219847)) (node (node (lf 92919941079177) (lf 7969669061156398088212) (lf 92919941079177) (lf 92919941079177)) (lf 121510062301381) (lf 132507192090831) (lf 7896071249239915102252))) (node (node (node (lf 13825851536) (lf 8634031095177303195712) (lf 13825851536) (lf 13825851536)) (lf 132504104607919) (lf 119311441748167) (lf 3482023)) (node (node (lf 729109) (lf 128657222615126) (lf 729109) (lf 729109)) (lf 532533) (lf 53332690018385) (lf 3293521)) (node (node (lf 88253503491431971867082756) (lf 7453277314084833198088) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 11953868503918561476612) (lf 7047274537) (lf 8633886960198017777692)) (node (node (lf 10994736874783114616866) (lf 7969741119849947774998) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 7449731147) (lf 1657386792662138928) (lf 8486457131592242069548)))) (node (node (node (node (lf 1597587) (lf 123157382692916) (lf 1597587) (lf 1597587)) (node (lf 130304007577771) (lf 8560054953404329705510) (lf 130304007577771) (lf 130304007577771)) (lf 12396716473473078771728) (lf 2007267)) (node (node (lf 1204243) (lf 136353133035596) (lf 1204243) (lf 1204243)) (lf 3557187603) (lf 1777753) (lf 3162407)) (node (node (lf 990878240020267148) (lf 7231754255613330292744) (lf 990878240020267148) (lf 990878240020267148)) (lf 4362575901) (lf 7181492323) (lf 3457381)) (node (node (lf 127005875314855) (lf 5534689831825006821388) (lf 127005875314855) (lf 127005875314855)) (lf 126457663250626) (lf 131407546245291) (lf 8633895973994342301736))) (node (node (node (lf 13221798021) (lf 117659958689846) (lf 13221798021) (lf 13221798021)) (node (lf 7449485359) (lf 8191327239711350259754) (lf 7449485359) (lf 7449485359)) (lf 14430150867) (lf 7986798647)) (node (node (lf 99516339626131) (lf 136354877866086) (lf 99516339626131) (lf 99516339626131)) (lf 134152566751380) (lf 1117015867454570708) (lf 3309873)) (node (node (lf 53330676293661) (lf 7010438362724686807048) (lf 53330676293661) (lf 53330676293661)) (lf 4362592289) (lf 56631493189671) (lf 3408241)) (node (node (lf 7046766631) (lf 5903633720499123699724) (lf 7046766631) (lf 7046766631)) (lf 44535388921925) (lf 16175177901) (lf 128654135607336))) (node (node (node (lf 918820095555379332) (lf 112163071557696) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 16040583343) (lf 8560262142076933308496) (lf 16040583343) (lf 16040583343)) (lf 9003002018649834406084) (lf 136905574121688)) (node (node (lf 14362534034) (lf 9150593983432754987092) (lf 14362534034) (lf 14362534034)) (lf 1107989974220161174) (lf 6510338135) (lf 3260743)) (node (node (lf 11476967587) (lf 7231871349203642138632) (lf 11476967587) (lf 11476967587)) (lf 13624713411) (lf 135805726941351) (lf 3441021)) (node (node (lf 128104447402121) (lf 7674584206371291693076) (lf 128104447402121) (lf 128104447402121)) (lf 8117504253868195217548) (lf 131407411994799) (lf 9150449846254446313516))) (node (node (node (lf 5435957261) (lf 8634040102376557953088) (lf 5435957261) (lf 5435957261)) (lf 106114751766673) (lf 122610110881943) (lf 3293449)) (node (node (lf 729097) (lf 126458870415456) (lf 729097) (lf 729097)) (lf 991285) (lf 1585320401457315872) (lf 3424597)) (node (node (lf 99517145063557) (lf 8781442887394336833544) (lf 99517145063557) (lf 99517145063557)) (lf 954875284410613892) (lf 13282196226605860044840) (lf 8486367050803601473564)) (node (node (lf 15772000427) (lf 7453367393773962166294) (lf 15772000427) (lf 15772000427)) (lf 14027448523) (lf 132507192074449) (lf 9150548925446248644652)))) (node (node (node (node (lf 872488965) (lf 112162266251316) (lf 872488965) (lf 872488965)) (node (lf 130304007577765) (lf 8191210143922015158310) (lf 130304007577765) (lf 130304007577765)) (lf 132506252353741) (lf 2023603)) (node (node (lf 12013707411) (lf 131955623329876) (lf 12013707411) (lf 12013707411)) (lf 12148170899) (lf 66526963769431) (lf 3309863)) (node (node (lf 4228128799) (lf 5534689829625983565832) (lf 4228128799) (lf 4228128799)) (lf 1564735) (lf 15772442819) (lf 3359083)) (node (node (lf 1035927981128999074) (lf 6124985642184786214924) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 1663051) (lf 131407411962027) (lf 8486367057400671240232))) (node (node (node (lf 9664798852) (lf 1490998) (lf 9664798852) (lf 9664798852)) (node (lf 4228243495) (lf 8560262124484747264048) (lf 4228243495) (lf 4228243495)) (lf 14430134419) (lf 16712130743)) (node (node (lf 117110136348821) (lf 1966192) (lf 117110136348821) (lf 117110136348821)) (lf 4228309031) (lf 6375956507) (lf 3227961)) (node (node (lf 123708011454621) (lf 7969669054559328321544) (lf 123708011454621) (lf 123708011454621)) (lf 106115691323553) (lf 128108608643271) (lf 3424627)) (node (node (lf 57727649128485) (lf 7969669056758351577100) (lf 57727649128485) (lf 57727649128485)) (lf 1495239061920104516) (lf 62129856929895) (lf 7822230229749414133804))) (node (node (node (lf 253969) (lf 128655746220096) (lf 253969) (lf 253969)) (node (lf 91880723694654925561987088) (lf 8781650096957661364312) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 9003002018649834291348) (lf 16376496348)) (node (node (lf 2214780937) (lf 128657088397396) (lf 2214780937) (lf 2214780937)) (lf 450613) (lf 12913153249393488019486) (lf 3195211)) (node (node (lf 12013854883) (lf 7969741112153366380552) (lf 12013854883) (lf 12013854883)) (lf 14161600707) (lf 9076870068535266394278) (lf 3383707)) (node (node (lf 128104984289417) (lf 6125039690877872898070) (lf 128104984289417) (lf 128104984289417)) (lf 8707854109071898083468) (lf 1080995317913600174) (lf 123156845821996))) (node (node (node (lf 3288604689) (lf 9150593972437638709312) (lf 3288604689) (lf 3288604689)) (lf 132504104607913) (lf 122609976631495) (lf 3244303)) (node (node (lf 10470252690) (lf 136354475212896) (lf 10470252690) (lf 10470252690)) (lf 991273) (lf 123709890961617) (lf 3408215)) (node (node (lf 810740302977712260) (lf 7969885227341442498568) (lf 810740302977712260) (lf 810740302977712260)) (lf 116561924366468) (lf 136905372803241) (lf 105563585773596)) (node (node (lf 1417261) (lf 8191327228716233981974) (lf 1417261) (lf 1417261)) (lf 13893198023) (lf 132507057660081) (lf 128654404042796))))) (node (node (node (node (node (lf 286739) (lf 105565196386356) (lf 286739) (lf 286739)) (node (lf 24741897609229) (lf 7969786161343779700768) (lf 24741897609229) (lf 24741897609229)) (lf 16040845519) (lf 1085498367650955440)) (node (node (lf 14026940557) (lf 9150666030031676768320) (lf 14026940557) (lf 14026940557)) (lf 8855234388183685070992) (lf 135804116066455) (lf 3227927)) (node (node (lf 86322065875085) (lf 1103463281961631756) (lf 86322065875085) (lf 86322065875085)) (lf 12752142506) (lf 1013431976714764448) (lf 3490139)) (node (node (lf 10847144907794660253730) (lf 8560199052099731406856) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 1468229559387799623) (lf 136355549880488) (lf 126454307012636))) (node (node (node (lf 11074084997) (lf 116560312827956) (lf 11074084997) (lf 11074084997)) (node (lf 1062946280693907596) (lf 8560199068592405823526) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 1008921229322190992) (lf 2040053)) (node (node (lf 14161240211) (lf 136353804124246) (lf 14161240211) (lf 14161240211)) (lf 1466515) (lf 8120901717) (lf 3309867)) (node (node (lf 4228112407) (lf 7674512142180183867400) (lf 4228112407) (lf 4228112407)) (lf 12953575607) (lf 195720049868836) (lf 3162479)) (node (node (lf 2751782949) (lf 7305577262904345001996) (lf 2751782949) (lf 2751782949)) (lf 129206509461699) (lf 1071986469458493610) (lf 128654135607336))) (node (node (node (lf 1155085) (lf 117659958689846) (lf 1155085) (lf 1155085)) (node (lf 12819243183) (lf 8781695121958818873412) (lf 12819243183) (lf 12819243183)) (lf 1531272257522401300) (lf 2039929)) (node (node (lf 7822230220957683957892) (lf 128656551526476) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 100617327796375) (lf 15101305037) (lf 3408193)) (node (node (lf 1008911880453062800) (lf 7010483398720960593928) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 12953452704) (lf 135805324288199) (lf 3449251)) (node (node (lf 57727649128457) (lf 6124994653782087483412) (lf 57727649128457) (lf 57727649128457)) (lf 130306155323595) (lf 13503521126143398363182) (lf 100067101294636))) (node (node (node (lf 1433745) (lf 112163071557696) (lf 1433745) (lf 1433745)) (lf 132503030849709) (lf 52232641372183) (lf 3318163)) (node (node (lf 729111) (lf 9150621006130030886998) (lf 729111) (lf 729111)) (lf 8120623145) (lf 123160269340878) (lf 3178833)) (node (node (lf 3020234789) (lf 8560054936911655288840) (lf 3020234789) (lf 3020234789)) (lf 1613893) (lf 1908841) (lf 94568469331996)) (node (node (lf 1044931881915941000) (lf 8560009908611962896406) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 7449747535) (lf 62129856913457) (lf 9150503889449974857772)))) (node (node (node (node (lf 1335429) (lf 112162266251316) (lf 1335429) (lf 1335429)) (node (lf 11068316684945203691532) (lf 8191327234213792120864) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 12396644407632502292496) (lf 679987)) (node (node (lf 11879587985) (lf 126457528238156) (lf 11879587985) (lf 11879587985)) (lf 1466419) (lf 9076770979996205891734) (lf 3522845)) (node (node (lf 121506572181645) (lf 5903588682303826657288) (lf 121506572181645) (lf 121506572181645)) (lf 104465551409306) (lf 1859683) (lf 3514795)) (node (node (lf 127004935774371) (lf 8781623031379431981064) (lf 127004935774371) (lf 127004935774371)) (lf 127008023044291) (lf 1630363545429098538) (lf 98967321215016))) (node (node (node (lf 13221601413) (lf 136351522422836) (lf 13221601413) (lf 13221601413)) (node (lf 3288719403) (lf 8560262118987189125158) (lf 3288719403) (lf 3288719403)) (lf 5839167571) (lf 8121147479)) (node (node (lf 5704491029) (lf 1835104) (lf 5704491029) (lf 5704491029)) (lf 11363464594523139899412) (lf 136904298930391) (lf 3178801)) (node (node (lf 53330676293663) (lf 6124994647185017716744) (lf 53330676293663) (lf 53330676293663)) (lf 105565935550638) (lf 61029942616135) (lf 3285391)) (node (node (lf 26940786663433) (lf 8191020978444014092300) (lf 26940786663433) (lf 26940786663433)) (lf 128656552321218) (lf 15906726093) (lf 112161460944936))) (node (node (node (lf 112711552868493) (lf 128655075131446) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040452267) (lf 8781695123058330501190) (lf 16040452267) (lf 16040452267)) (lf 121510599237781) (lf 136905708437736)) (node (node (lf 10256777044239291965458) (lf 8486466160781729382484) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 135801968320663) (lf 14832738461) (lf 3162439)) (node (node (lf 2885984291) (lf 8560009900915381501960) (lf 2885984291) (lf 2885984291)) (lf 5033746499) (lf 131407143526567) (lf 3375485)) (node (node (lf 128104447402149) (lf 8781325800401094754324) (lf 128104447402149) (lf 128104447402149)) (lf 130306155323589) (lf 132507192090799) (lf 8486367059599694495788))) (node (node (node (lf 1187857) (lf 9150539929242110165056) (lf 1187857) (lf 1187857)) (lf 106114751766697) (lf 119311441748119) (lf 3178761)) (node (node (lf 270345) (lf 9150666042126304673878) (lf 270345) (lf 270345)) (lf 8120705077) (lf 53332689952801) (lf 3342673)) (node (node (lf 99517145063587) (lf 7674638242969750470664) (lf 99517145063587) (lf 99517145063587)) (lf 117111747289283) (lf 8121098345) (lf 98966515908636)) (node (node (lf 1342130966160048171) (lf 8191102048734865047574) (lf 1342130966160048171) (lf 1342130966160048171)) (lf 6375989319) (lf 1657386792661942320) (lf 9150539918246993887276)))) (node (node (node (node (lf 1597603) (lf 128654940913716) (lf 1597603) (lf 1597603)) (node (lf 95119232770189) (lf 7969786164642314584102) (lf 95119232770189) (lf 95119232770189)) (lf 123709085573325) (lf 2007219)) (node (node (lf 82814444134824463330082835) (lf 1671244) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12282405043) (lf 53332287348821) (lf 3211559)) (node (node (lf 990879889489035404) (lf 7453115184498247565320) (lf 990879889489035404) (lf 990879889489035404)) (lf 4094074925) (lf 15772475619) (lf 3506533)) (node (node (lf 127005875298467) (lf 5682263784414951669772) (lf 127005875298467) (lf 127005875298467)) (lf 126458200121538) (lf 130307900334283) (lf 8855256902879259574312))) (node (node (node (lf 1188972292932182020) (lf 123157516910646) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 3154468903) (lf 7969849220534656024624) (lf 3154468903) (lf 3154468903)) (lf 14295916739) (lf 7986667575)) (node (node (lf 117110136283283) (lf 1884262) (lf 117110136283283) (lf 117110136283283)) (lf 1098977826827436180) (lf 136354006221012) (lf 3326257)) (node (node (lf 6510092321) (lf 7231799291609604079624) (lf 6510092321) (lf 6510092321)) (lf 35738356162593) (lf 61029808136231) (lf 3457393)) (node (node (lf 57727112241161) (lf 7231799293808627335180) (lf 57727112241161) (lf 57727112241161)) (lf 44535388921869) (lf 15906480301) (lf 131952670539816))) (node (node (node (lf 918828891648401540) (lf 116561118134336) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1450033) (lf 8781623070961850581072) (lf 1450033) (lf 1450033)) (lf 9003002018649834406036) (lf 3113020)) (node (node (lf 117659959222418) (lf 123159530176596) (lf 117659959222418) (lf 117659959222418)) (lf 1107986125593821334) (lf 6510338127) (lf 3293511)) (node (node (lf 12013838499) (lf 7305658325498614562824) (lf 12013838499) (lf 12013838499)) (lf 14161584323) (lf 131407143297191) (lf 3473789)) (node (node (lf 97318121808009) (lf 8191093040436098662420) (lf 97318121808009) (lf 97318121808009)) (lf 8707800064226900869260) (lf 1080995317913796814) (lf 105564659515436))) (node (node (node (lf 2214731785) (lf 9150548936441364922432) (lf 2214731785) (lf 2214731785)) (lf 132504104607917) (lf 135804250415303) (lf 3326217)) (node (node (lf 1269787) (lf 9150639026026098540640) (lf 1269787) (lf 1269787)) (lf 532521) (lf 123710025179345) (lf 3473749)) (node (node (lf 99517413499013) (lf 7453367386077380771848) (lf 99517413499013) (lf 99517413499013)) (lf 112163408068740) (lf 136905372803303) (lf 8633941003393546321948)) (node (node (lf 15772016811) (lf 7674728322658879438870) (lf 15772016811) (lf 15772016811)) (lf 14027448519) (lf 132507192074417) (lf 117659287601196)))) (node (node (node (node (lf 2483101701) (lf 7896161325630509187124) (lf 2483101701) (lf 2483101701)) (node (lf 130304007577741) (lf 8191237165519779430438) (lf 130304007577741) (lf 130304007577741)) (lf 123709085556881) (lf 1859795)) (node (node (lf 14161191059) (lf 136353669906516) (lf 14161191059) (lf 14161191059)) (lf 1499315) (lf 6510288983) (lf 3326247)) (node (node (lf 6375612447) (lf 5903624711100845686792) (lf 6375612447) (lf 6375612447)) (lf 11732417495893667069982) (lf 15772442787) (lf 3391851)) (node (node (lf 1035927981531660455) (lf 6272559594774731063308) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 7181279307) (lf 131407411765419) (lf 105564391079976))) (node (node (node (lf 92368641532036) (lf 8633995060882726027318) (lf 92368641532036) (lf 92368641532036)) (node (lf 7449468967) (lf 8781623053369664536624) (lf 7449468967) (lf 7449468967)) (lf 963886882651390098) (lf 16577781975)) (node (node (lf 117110136283269) (lf 2031736) (lf 117110136283269) (lf 117110136283269)) (lf 4228309015) (lf 190221820510282) (lf 3244351)) (node (node (lf 123708011454609) (lf 8191029983444245594120) (lf 123708011454609) (lf 123708011454609)) (lf 106115624206496) (lf 128108608643239) (lf 3539315)) (node (node (lf 2751766537) (lf 8191029985643268849676) (lf 2751766537) (lf 2751766537)) (lf 1495239061920104460) (lf 13503521126143666995278) (lf 7896017206044386557996))) (node (node (node (lf 385041) (lf 136352327729216) (lf 385041) (lf 385041)) (node (lf 91882494582086001678942224) (lf 8781695132953935151192) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1761367) (lf 3162371)) (node (node (lf 270359) (lf 9150666041026793046100) (lf 270359) (lf 270359)) (lf 8120623157) (lf 123710025162959) (lf 3244363)) (node (node (lf 15235080355) (lf 8191102041038283653128) (lf 15235080355) (lf 15235080355)) (lf 15235342531) (lf 8781695141208057757862) (lf 94568469331996)) (node (node (lf 792726454291169416) (lf 7010483406417541988374) (lf 792726454291169416) (lf 792726454291169416)) (lf 1695823) (lf 1080995317645164718) (lf 128654404042796))) (node (node (node (lf 5436088337) (lf 123158187999296) (lf 5436088337) (lf 5436088337)) (lf 132503030800529) (lf 118211661586583) (lf 3260687)) (node (node (lf 1286173) (lf 136354877866086) (lf 1286173) (lf 1286173)) (lf 11511308769138041061416) (lf 123709890961569) (lf 3424599)) (node (node (lf 810742502000967812) (lf 8191246156226359771144) (lf 810742502000967812) (lf 810742502000967812)) (lf 1630279) (lf 136355549880550) (lf 136349911810076)) (node (node (lf 26941055131685) (lf 8560262110191096102934) (lf 26941055131685) (lf 26941055131685)) (lf 14966972619) (lf 132506789224625) (lf 9150666019036560490540))))))
set_option maxRecDepth 524288 in
private def p24071 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c3e048814286af0d641ab86248443088432e469382da1a4c3524ac58122109a560cb050cea00da530c6e50d091de6013803c8ec71a6458042d981aa190c16942d185a2187416c475d83161d6e58d83828d4308bc3504759804a00f23abc23116891d361f28b368e9708cc59c474787d62c523a0c4cf15811cfe2668ac48e7b0f8c1c14739846e2c3a399c40d07791cc63bc87628e5f0c4c53047278e8e1cf237fc7470dfd1c4e3a387128e331d0438c46bd8e821af2349c7410d251c3e3a58b3e8cbf1d2c32f46db8e961c9a365c74b0db5025e36580968d931b2c36446bb8d961aea356c6cb0d591a3e365868e8e0f1c3c38346f98e1e1be2372c70f0dc91c8e39c87228dc71ce437147158e721c5238ec75d0e391b1636287328ddf1b14377470b8e161cc238dc70b0e351c26397870880171d3400546cd8e9a1b32348c74d0d21195e3ad86568d0b1d6432b46638eae195a308c73f0c21025e34280968017198c005465f8cbe002a590c3f716412b7e2668ade8ca318ec3284a9f8c4e2a7a549c09115250ade31582b688af18a422b445d8c52117222cc62908b11156314845488b718a422d42b58c560ad215cc62b0571193e313864e8ca7189c3294ab38c562aca555c35b15552dde0468a8c96eb00a454d4b7384aa2cb2350c6a103d92dc628e80188d571ce43554b6f846601f419b825c96db009c54d4b6b802a0e525b4c50308552d9e27c814292db06b40d9896c807f009c01f4b6582a605ea5b1c02914f919fe0138a7c80cb19fc0324b6181262d7e1fb806c96bb024c5adc3f900d92d662ff8580808b00a40ee804496af17a42084b5589f2123a5a9c6cf0cdd1a7634e8064960308dc58046dd8e9a1b725a8c24300d92d3e047806c8cf7019433d874b0cde00dc001818084f309e40364b4d848a01b25a5c33106452d262de88b8968f13ac26e4b45835e098455e8b00962f0f8458b467d8cfa01925a1c0650cf61d2c3738410960f2c1c032467d8cfa2d0633980368d071a0c0324b3f8cf6019259ec0650cf61d2c357833904c106060c08186967717fc1454b39866e098259bc4ef08291a7634e818a8d831cbc3604b358bfe0a1a599c1fd05051a9e38586a6966311d406a46d98d8a1b62597c43309aa1302590c54b07312be6042821b1641199e33386ee957709140cc4753848a2be2381c7530e051d163a387448d031a0403246f38ea61bca350c6a11576097257ec34701062bf2020c02700812cb61fd806c9657101c2724b29804a0102593c74b0d412b0e0138ac2964b054429b818c8d331d0434c46738e8219ca343c0650d0e033a358c0910a060522351c6a30d62097a33cc74d0cf129c657f825e8e77184432b8a710e752c8e55785268eab1d5432b4b21805a014a587c151163207b434b8b0d8e9a1a8a34ecb0f0d311a5609e83468cd31b64333c0650cd21a0a330c6950d3a1984333866f0dae2c32369c67d00c91996032867b0cfa1984332866f0da62c365868036963f01941c1867d163b1d043694b1b8d3a1c2c36b4b1982a2061a58bc34f07052c561a7846707112c4e0128a9a951b009c54646b18e9a1ac2588c3f500d91a1e3438b0f8e8219f235ac6670d692c36002838295fb042c57e4b0b8e961a52346c74d0d191b3e3a586ce960f2c1c3404b098132034a583c185160b199c34e4b0384a20b5a38fc7530e3d060634e80650cce1a020bcc179001e0602580c15103092bfe03286af0e9619ea57ec02b00a52bee1288af982a6066257bc2510e6f054c0cd466d8cda1cda541c02915052bd620185048ca318a4256865095e705740af862495e318a432e4aef8c9619ac3a14aeb8c562baa3a7c74f0cad2bb62be828295d70a5c15a4ae98c7a2b72573c1370ea313d4386866b8cd61d4432b4ae5826e13d2571caad00312b86016817a95bf189c21a84ad017a115a56ec6270ca11cf639e86108deb1d1c37a4adb8c4e15dc31c864e8de31bc4380c75d0e012b6609e850c95af0c2418582a503f51ae63a386b895ab0a04136806c95a7058c12781fa95a318dc24f80cd08d12b3e30a8a76885b092c0fd4425884a01a42164375801a00541ba415782ae05541864acd86120c34565c155159309340fd4ac7890611f40544ac5898a050a561c1db00812b06263814289230d6c2484abf87fa0d6c1d842b38c560aca55ec69515771d2c3574ab980d2050a344c6d50e5e1a2255bc395156b14f42a3862495670a641594ab18a562abe32b87130e8e1d52556c15702b21892555c3fd07252aa61ff83b0954f18ec2714aa584922a8e203806c87b3131c1ec4aa18c32187c2464a9f8c72194a54ec3e108252a6e044803c953302640614a97898e0f7254ac5b70cb919563138654952713ec548c3f908552a3e2c385810c72194201fc08b03ae00fa546c1db007d2a2e367874b0dcd12461fe83a88917124430d848a8a03140432e4a89891a122c31f8a8694f70d5453d4a8787ee2a161a983949507023401f4a8189f60fe42724a7f87ee0e5253ec08d007929ee1e183f5075129e61fb839294ef133c32e4a75873e12fc539c6570e0229c63ae874e94df1d0c388c7530e2129b61068a6b8cae1aac39c875694d3131c32e47d3873e130a3bcc31506361f4a3b1c77906261d8a533c43708720062532c15b04960682531c4d5086612fa530c25b0419) (q (ReplayFast.packedGroup 6 0x186430a861f03a62bcc122819a8d9b24a407189cc86db0eec011807507c60d2c6098baf0da22c7436686eb06da12942074c138776008c03a849b093e0db4609840e9a13126c24f88d589422352683c461024a19a45d74d05805200f2681c08b19c9335e29b8cd69a03133c08b4cff8996116a67ec4310881260e0a6898289fb13f432e4cfb83d61a9c6434cf9897612e4333c4cb086a116a209c667082533de0a88180963308dc58c4ce18b6a19724c1c1a519c124664c183b91231158e30f8619091d157e2b186190abd33d64cc8cf3823626521eec5b700a20f72678c00900062faa677c66f0d9e0e02676c63b0c9d24b6073892c99d7037c48e491f925a036c48f49c581de03ac07189c499d318f43274ce781623102672c1dd0085338e19981ad04c13386118818099bf19840c34cdd853e0c2266dc47901a933660a68cd7847e061a66ac40f16832d043754cd38a963212668c0690291333e125815b042a10b42d68286999b0d541d44ccb95e60662664c333038a0982663c05314ee015a662c12b04820c92082c083020a014a661c43b19830d8c3124cbf813a003c14d80c0997b08dc0c64cbb8c562a5265cc13f083e142209dc41f027632ba65bc6630e46163265ac62d0c9532ce21a86430c4932c62898524995f13242844a618cb6044c088802b00ad27de32184888e67298439949bb8b6e0144113402f805e016a31ac4d51381145631a85150e7526de4fb89bb076a26da4fbc3b7077227da50ec6390c9d27ce4f982c11439276e4ed80ef1255270606689e501de24fa4dfc9bf05822702656c287068d12be2578c2a99570da42924ca9873e298a653c4c509563082652c3ed0b8e1c2c3404ca38a26149a650c4a5193f10c42214c9d885e126c2214c9b89a6130264cc53b0c492fb633187150a4919b61f48bec8bdf198c33685ee992f00fc1a34c958946324e2188c17982e1d52616cc2d08813246125815b0335323e0e58b64991b09140a981cb033505860b081630c49322e312816306193226531849d09aa1c0c38684f4990f08bc3404c8582a6073c0cd465f829a197a641c3ed069e14dc1c44c818a6e0e1a63fc3eb0e1d31f611e812b0da505b60d4814d02d9137627684dc98f710141cc4c798b5a168a50cc5ff07ee10a24b9c01518c6299c061496192c225cc0d98a1892c307140d681c312c122ce2b788b297f31324255843517f131de289852898eb0edc1da89a498e726b4072899498e3024404189aa96a70f8c5a9838698df162c35146a98d8a1aa2636c557034131ae2c585c498d309340364491957e12442d785a498cf00d400c4c65829e081c0f54c638a3219043124c6180d2019c2ee4c5f809e089a62ec22f029e07fc0f64c5b87e214bc1c14c5980d601a462bc19b18ab003c01d4c538bd20982628c0a101ad313e2388c4d88060e6261ac3fd1869087e10f828d810a015a142c28d00ce0a12625c343021a1972624c327053e0c1a623c34717632ec42864c45857e27b2621c5110a4d31062178497088530fe262865c987b131422a4c3b813603f2572c7030e1a2b9261cc24d065d30de2d6865c986b0d6c1ca4c3388aa30c630d8adc985f1c4c390437d82ca0aca1b9c37300220df2043c08700ad30b637c8684985718ec56e4c2985320ad2613c6430925309632182d494d729ac1074c238cc61c8c2c84c21886a115a60fc62b0cb930760fa830c983704f41a144f38e1a13ca60cc705182f1bd42214c1584fa0d1a347c68f0cad304e36686e8982305cc5e14c0f8b321972606c0bb08b509e61338278827704ec0364c0b817a0ada604c277068d301e0fa85a4980b0a641834c0384ee1812600c15503f52ffe05e82b897fb09bc1a04423884601b25fdc5130b212fe605e845697ef16c432e4bf58862130a5f9c3ed0e1d2fc6041806c97df0eb41d88355152d19e633c86d097db0d3c5f5c38316a72d4c01b4be981222d6a5f3c4670e8e1a240674be5804201e40e3803697c7145c2d14be18992045a5efc0a101a50f6e2db83da97bb01a40338b830a2e17725edc5e50a5e170a59ac1d916692f6614182890bee078a022c08b00892f5e0bc817b05360ad2026c07500460eec02646a383fe053c3514b71850e01ac2144b07847a048c58345538a3e2dc22a6c54d0aa61892578c4cb15e12f56266865c97a7120c06a4bd1848e0a225e7c35f06ba18925e6c6d907012f2e04587589793131c1e94bc783662c025e2c40507292f0e14b82b29677024c59d4bc18cee1bbc20a4bbf849217dc1434bbd857a2c025ddc5fd0cb92ee610e865c976f132c32e4bb5865e2ece14f830c9763091c5ae40c98186032404e82b2975f0d2c1c04bad8b9a01b25d5c45f01a92ea62968394974f035400a8392974b19bc01b4ba386ae0de25d0c0d3001a00f25cfc18700120e0a5cec40717052e6e1a9839297330aec0c542cd859a0b143124aa384aa2a8a5cbc5ad0b512e562f185809727120c1c94b9187ee109a5c7c5f90cb92e3600b837697131c3c341866f0db22e225c5caad02f52e2601b800507012e1e313865c970b119c0674b8384aa177a5c0c0b502de00625bfc35307352df61a583828d931b2432b4b7b84aa2de6202806c8d4708bc35181ec968b09541974b3f8026028c15a817e96730d4c1bc4b378b62089a350c1ff029e1a8258ac0270075) (ReplayFast.packedGroup 6 0x36723b4c0ff0166131c20e87690cba14240358d590c2e0cf456b8d43060d1a4e16f87c281670c640598693192a1fe2063cd8301fe35fc09a881b063202cc07f8abf073a32dc3aa85bb0d7229ac1d88017002a00441b080c702fe36742b38601078a361c0b58909055e274c14782910a5e20f463188b69b3b34fc6cdc16b0fc529ae1ce8cb70b76106453586011002159c6ccc16b1a7d360e07f8d7f026a206c18c80b31b0535fe40d8319016603fc1d683af00d60fd42008017002a03f46bf81fb0eaa1bd46cc860515ae0c3419e86170cba13442858495193d366603580ff0b1935fe1d78015075a10041fa806b10360c6407f839d180616346adc1e9184532e631d86248ed30ec400884c71ab632e40294725898e35fa2c6c0fd0ed20c2a1dfc6ab0dc61c8c10883bf0b1a095c20585bb0c0d1c860f48bfa8d271a143aa86f90d721a4a223c4470e2d1b9614f8c49064e18f421682d284170da439087250e261b9448e820b0781365e31e82d29b2b330440e4d93885a31226c8c3271b1f09f41a04d8d8c820b5a69acd350d09362e624832710d934d637c8d349b1309f43024d87970e1f826c2cad5068d360e3aa86b90dea1a4c17787c89b0318f46324d7f883a141213fc27f1afb09ac036486d885a34da103c20717f50ef628987150dc61c8c65883bd10da16326b6c5bb0c0135863898d310a4d355e016805a9aa718743274cc186d21a143aa8c230dca1c4c1e08207123932d61b08cc094d701a45354c658afa193a407c6570d76232c65a816b0c7a20266988d3e8d2705ac69f82af0c1e1924221452586d2144c3428755196e1b9438985bb077a20242924049901e012418d87c08093308c1b485130d0a1d5465b86e50e2608ec1e0891d0a4a012c024814f18ca15cc3494cb58fd221040b58291055d2bb63208d3694d701ac1fa840107962bb43004225809629aa0b4c16502d2089413987b898bf15ac65a486d8b76202620587738ace1802223c6f9088d14861b185208d930bbc43343cb87ea355a133c327068108862bb8d60826b1e0411081350796089c114826704e634bc364876981fa2ed2364c30706160a946be817c826b1e04110839d026a1074284865d025a185c186830701ee0c7462f84010c0a095c3b487730d92354c43847699ada1da4364c6c910191dae2dd8cb6826b1e0409a830d0c2e197209acb870f02088455f839d01ee03f400a82a707620c1c035832f10da04d43b5887105de238a3b5c76b101104d61ce81351adb35346b64135905604d4406422184ee08941138d59079608841d88617002a03f41864d3f8a262c8a62fc27918be09543024cb78a2632da62fc27918be01b2425c2e910091dde174884a818300640608d3e8edb1ddc3b64d7d801a03f2606c4cb06e23032279c70309e535ee17782f385e61e7a6b8c2eb0f711e063c08d7105ea35ca6b8cd71099e2e1c4714d7585da22226b8cd7503d20e746b88bfa9aeb35cc17a8d749af309bc1154d77887600626bac4cf170e240a6b9c1e9073a20b45fd88271ae310c402884cf073a1c8439286f50e0e2fd407b8115015611141b383dd07ea0ec408a801500220312244c63b091135be37c87169adb29cc5fa43c9879219726b5c0a101f91bc653186f1188135a6048842a9acf0c64188877a99bb0c9c66e4d6588021772347ccc30761040634781008f0307a41ce88b91036308c18c87809ac7024c1454d618c72156a6a6c3191a99357e32786550c7612ca6aec019054e322621e8624984f10c45fa86f1088104d63b78829026a20ba436c43d01a2309a412c03506f120860408b42903f0bbc436476b8ed62084412881f026b04d46444d5b883a2fba6acc4191aaf1004302413b849a04ec6344d5596a20d0228ac2910a29354e18886c98d920cea6a8c3930ac9353e24a8adc909b0b6c426487585de21d2617cc2f0a4d353618887708eef0c6418887768ee7353418c83110ee535363b5831510111da640383150ed11db63b683151015352e13b8340892f128c24b88a69847144c6114d49849e1772171c2e31009335603d8cd4970305d45c04b3f81322cfa683c3ef1a0d338e1198ce2999308cc6644c538102314a26ec3e509b92d4e03d8b5297cf04a45f34bdb87e22f6a3acc08d0eb11d5e03c8756996718a4659416d803e05b2640c3f1190122ce2b588b29433024c50c4d47848e2d3a59ac09316691d3603f874c8e9701f43a54b2584762c9268ec0351a390f7626783dc9a8b15a46214c6d84a631b2494c53f12512b4e2ce8ad29a8707ec00980fc9a8315e41ca4d3f86aa116a69ec53719bd34ee127806c9a7304f46574d37853e0b4a69ac0b1193930ce32d8c329a6715ec50e4d318ace193a697c013001a05f20cec153033934b667881889a570a64184475383961d4a5b7c1ff16dd34a6200824f0b3e176a66fccf119bd32f60a88cbc923b0da463b4633898a115a317c6330c5e23fa076c0ed12392d265a488b69a4f0c341098acc9a4b0bec17a88069a470da43d04d218ad215bc45a4d1f829a08f40c24d1d83b2084c68dc15502f5346631283571a2f146c00c4d158a862f12216c15b0859344e11e82bd0d39344604480429a1f0ffc2724d0d8b5e14741d285a29a170a0c2da828a9827023c0a0814905060a2c4e6c4c919c117660a981a08baf175c03585d89253))) (q (ReplayFast.packedGroup 6 0x354168476f85321db605e82b48ed713544144767901a0c4c3e04295852a20323a2c0fb08811ca625088a28e270a941538018822b044408a808302911bfe1aa83aa8d7323a42b38a1c8d1b0c4418b87d6868b04e41a24613886a12b422a460f8ac2157420283928c030a7c346458d8af62a7a1b5c29f0c7a1a3218cc019054a346217cc6411b15082e193834281831bfc38240498c62213a005c00b0c520304105881705f20ebc1b083ad08020fd455f820b00160e742c685b500a20bd447c804906d62e1c266876d114a29cc5314049875a10041fa8051075e0d8c1ce888306221d3c3808049063221322c6c2f9075e0d8455f820b00160e7417a88ab12060dac4528a630e0e1a14244c3170fbd0efe18883170fa109ce2d98b868417002c1058273098a12c407f850484e7082c00582f3075a0ebc03483f50802005c00882730cb6133430080550afa05f41fa84010c02159c1ce881b0ed21f8c02882291a9a356a139c00b04160bcc1d7836106aa18a432e85b506c62afc056836b0c8e206c22d80ab0a261f8c1398317101e183c1488a751092135442342738fc60c5c0b5827286d712b424440c1898a03fc28482f3075a0ebc0358017002a00441b08355077e0dac060420b89ae20bc005820b0b1a16d43148bd48b1b0be41d6840107ea082c02883af002a01ac26b839d0b1a07a46b38c2284170be426b800b04160ebc1b084cd002e0eb403581fb1aea31243098693862e2002309c5130eaa184c400816b0275082e17c84d7073a232c400820b0f111a3643683068c270a4442945258c82146c31245158056014e042805289af0bd440d430b8c3e186c185446181360c32220c30d15920c22171c2e310190efe2628d3901810dae22d81030cba16d40fd836a86330a7c659430b832e159217cc00b05e718a42d98bb684e71d5409dc6b90e260abc09d852884170c6433185130ed2012c0b58567077d081e31f862482770d9c055845a826b190468c4105903e208a005c00b1141031e3b487f08167204442282db10ad02b6313829f0c7a1892028c5b51805012647b8a6311d5002e02885b50b660ebc00a8011018a002c1d78011002e05fc41683af06aa1f8c0b5889706d202c44e8400b80a2012405685b3075e004400a83ad07ea031455f865b0b6a005c0bf83550692141424a8431001602ca056c5b3075a0fd41ce85b30b6a196c28284950159002e18b80b1001502ce3f48369185a0c4418c87d71a721d9a056c81d0f820da421884410dee1c543718723123a081c1e040499172014402485b30b6a206c1d78363075a100455f822100d60e7421880ad0dca1f8c18b8cc11082145446240ad85e60c44185404980a216cc2da80c700a216d42d985e3073a02cc1d6806b075e005c0fd804908c2312408280ad10020c5c17c41058ff20a4c46140ad815a0c5c34940b3905e207441587c106d2128c6ca84310882082c37b8bfb0e2a081448e404980920c6405982f88093012441740f986d22242028c0511171031e41687fd120623e44638431062e128c1b48c2c80a3014406380f90c4e041453b8135078a2e1a09ac39d0ede1d9c26b83170ace35b465b4105875a0fd420086010ace206c3b487e281f30144313865d01f2133c09a40f9873a0eb403583f50802300c40d86130615014607c80ff018e0144082813a81ff0fd407f410584e6131c2848105080218042b382f50ed21f82139c39d075a1004300856709ae32bc09e82f304e60c4417c44d78ed21d9a139c52506220bca09dc0f9018e09cc263841d09ae1422082c3b117de00440418cc7020a014c30b830d02760c2226bc76f105e04f41eec2fb101909ce02880f9018e0e741d683f50ede34e4139405181f2206c26b841d0f0204d41ee805106aa209411444d7873a0eb41fa840118061a3444484d711951a36292861386222182292c2ef0a4a219a185cc230d0a07a43838bf501ee2ed418544d7862214920b4c431185903e6063816901f10ef6193819515d903e640d88bf08622afc1ce83bd01f21e143fc8acf099e0c5c3b4865d196e159c2b586130b76156c47a40f98bc602b418b87e2815b128c2188cb718461d543a7823b0e8a1bd43808c5f088612fc5fa80ad09ae13642e380f90d1a1ca21dec39d075a0fd420086010ace1da43fc87e909460ef23b4c3171b310ef61b483bd0dee1102364c3130d0911861d6806b075e005c0fd839d04e60bcc188874f0e022fd407b836b976a2b5a17cc8011982232a179c7d710ce0a4e18b8cc084e71f0440683131b2905a60b4827707960eb409a8781137505a617c8169026a1e0414989bb111209cc6b84293826a1e0402889bb045209cc0b2829306220bca149cd3f0ae60bbc3cf4169873a0eb41ef82931112232c1888c230eaa07a4389816912390a4e2f1829305de21fa149c4a303fa0dac188886708620a4a1b5c4a318461d5465b87450e2608ec62f85c70e522c340f5814f123a1b2217cc0c7073a1dbc406882f105610c42518293103a35cc4dd8273052b0be43c8429386d2110437b87150dc61c8c48e83c117f6059402381e9045103fe20e83ac818f031c45c400b82d61d544ea89d313a2275c35c86f507ca0dac157860f052a0a4c221800b08c21b445d740c7903603fc6bf8135018e1da418c839d12121dac3b94909878a2e1c45f47738ee6) (q (ReplayFast.packedGroup 6 0x5ac31d880885230c5c40a42598626216209dc51301f604ec3728259052204ec07d8627053222ac15a80bd0212040c32e83470b7217ec32a849511861c8446b429181f604ec37282910a2609663fc882b04b20c5c3aa4291899e09cc07d829905660ad40b280ab017a239447d88d7193a1bdc38a8ca31a8a159c50e88f4827703ec09d82908527004c3a2429190fe0bb4415425990922394244882a82770a643b68291053203ec09d8259062612b431e82b302ca34fc2b3829284b31f9412c87ea895b03ec14c829102761b2438384ad01ee208a256c7d311ad04ee09d886885230a643b680fb05221fe2149c4b30ca50a4607d84cf04e621fc45580f7099e0a64364870711f60acc0b2811517ea235a12cc7f309361c8209dc87309361c8443140fb81f604ec19d82930dca206c12c82dd109d0966289863b0eaa366c6b0413b84b20a4c07d86e5095a1334335813b0dfa23b4412884e8277144c33587550dfa04ec21984d515a220f209dc7f7108e05ac1488d610c3604ea256c6e50eaa1bd427987550dea144c40884ac89e723b467388dc895b234c422848988660e7e14886370e4d096614980fb0dca096441484330cd61bf4475431981a6123a149c0fb06321b94149881b067718ec313829915be22ac15982b50c9e041c05c810302120d1c1a1865d048e076459a85fb02f616e4143801700d20de434783d48633096407d86e510360a4e18b82dd0f8d096627180fb0dca189c14c88ab05660ad407b8c5102ca02ac08480bd020619741a3803f052609642dc85fb1abd0a4e4768635109d0966139825909aa2cbc38286f518822704422425991a623c465086f70e2a351435c8ca28423133c139420d873a0f520b4c489105903ee45c87e301f60844149820d02d213cc44b839f198212b4450416981f60844149820d110a203434684ad02d221c2106c33b063213cc3a78701041a1ff465487f6841b1d3c38086570d5a13d4416890111da05ac59782db01ee213c14f8d81061a1ed40f48259041913d61cf8a63115113ce188876686330c6419d44bf9a621da2256c63b099a12b4309865306ce159c42a4293842203ec14984f30c7613d456f8299097e2b7c18988b911420e7c66044f59192319446644f385320c6409b84f309aa127c3a884f506261c343fe8703195113ce47687f7073e0c4c660876d11a50c6646087e909aa0c62234c1cf0c9d0c6618986aa852703ec14c876d09e5084607d821105260c6423487e90ffa1f041cf868d0e660d9c1b485ef0fe111a645c83130cc61c54363816b18ee0d9c44b891d0bde11a2363c81d073e1ccc66083670bde209a18cc6c70fd21ff43fb83190f811b1e12d83130cae1d3c35687010d8e1c8c41688ed02d62cbc53682db01ee07a45d9884e8e470c4c3a78701073e298c17688288d8f2074460816b165e1cbc16d80f703d22ecc42042938676219c3eb8885101a0e7c346873305260d9c43885ef899a184a19dc86710f222144068319886613543468a74842303ec18c821115be0a6419d87e9097f1ff425f87f0842303ec2f787e90ffa08443fb45ef8532178c18988830bdd0c6614c831915be13ce433888510e212fe25287208633219c43c888504231034219839f09aa127c25f42098df2213207dc4cf04e603ec45e41638a2617b41008209185e163a08ac39d04b60c4c32b86ad0422011c39786630e2a31dc2c583670f3e13ca07dc7e30d8e058c43083130cd6195c3aa87350d761bd408a80fb063211a465080b110350c6631d84cf0c4e10d42568613184202ec1b78319103e15a445b446985da209a08ac4cf022a02ac3918ca108d11c8e31d84cf0c4e10d430980bb10162172234c1150156209c234816b051e0aba363c8610fc60cee189866b0cae1b1c356833a8d5704dc24f875082c7058c07b87230d561dac34682ed13751c8e3fb87d7093e2cbc26a8ae48d57133c139886d137617be331866b0e9e1aac363870113a20cee09b825b067617bc39149d1965e23c2391c7230e5d26ee43c8a73165d058e267816305320454055829f051e26ec3b5c829093e1daa4ddc68d0cae1aec157816b0f8e0b6c3eb476b8ed61d9c573880c82c711041868163137602b441149bb8882004c30d830d085a2424411458f8a26163a484c0d505ad2176645844090ab2abc658480b86de1c4a3cfc40b07a911a63cf84408183030423443bf90ba20e416d881682d305a4403890910a905a640584a501f20efc0b44909873e0a4c3e4472382ca2aca0b3c1670a551c861cf836919fa309c37b80f70e461c8418648f786ae0dda0b0c441061a004c00b843f02c114ae1b48cfd1ade14aa062c111022600ac06248eb905220143b58ad091ab094c66548d1893e2262451c49b114517be18e81e9180913ce12d83130bdd12fe27984be909b213465048cd90ce0bdc3d748c788761892462c6f51189220e07b8882918b213422148ab8532220e5668ab290db218418987e2909b02ac15a4825886613545684823861a30e4184481f84b62d242f6479f801e004c3cf47d38fa6230a408c0b11941203e624842d19ba03ec1938d3705a2190c06a47d388621f4a3efc4a511591f465848a888f3f031408a47919a4a1e266ba8818892f1e2424b84a91a1223423c4c7910f1222b23c8c8d511991e2624c88a28f030e4c2af4773864e) (ReplayFast.packedGroup 6 0x187422b8455062e0c42058c0b10092031c257820b0fe102c606384c9009212540598209018e13245c384af0161082631182a5054e303422a80f986de0062058c82301620c5c17340b3818e12bc06080490166082424a881b0ed2159c32a40c18092030407c42058c7e157207cc495040a031c07c8417099213a4283420b89361f6a104c49b1149081614c8317056903e606384c90a1a0a6406384c9062e0adc07c806b09d2141207cc32f1802301205dc7ef09361fd2024c0c7017604f4105804901f20822024c0c7017604f410580bb018e132402486290cba081417185b9027a0e7c063813d0962305416e82f10f310b8e06382f9096222fa102c0c70992012431480bb0cba03e417185b9040a031c09e84c9073f14345dd834685c70b8c17cc0c7099218a432e813d0a1a0f3c1e88455022610d405842e3818e081625888188177081405d80f907b90b7e17a82e2840b0bd405dc0f905be02ec30e829f040902ee0248629018e0be406682df09920e7c6538435017611541df864311ed0efe07c80490c520be406380cd073e329c05d84c905be10d422a82db0c7623da1cfc0f90f12031c16f82f900920b9c1cf8ae9062d0e7e06384c90a0e143420d84e886d7107c286420d89921972058c4c9041a02c217cc0f905f21e4218bc10310450be616f816705be2ba406384c9170e16e416f804910460be4653861302060c461e7850c85f3031c02484c9170e0b7c2dc8823016213a420b850d02060b9e618863285bf03e4063804909621e42149c067065d081656e82da8163132405881030a0d059e30e8adc82c70d4c1cb413b8836108a088c1e50ef2078207cc76f009103de2b9856f0f5102c622e83cf0a090126149880f02c60a4c02480f9018e04f4058862b0b1e305406680f705d21f1441f87950ae6059a07bc58f018e04f460a884305ce1ec2024c293101e03e4058804910720b7c40b404981f2031c14980b1099218ac14c8c1f0b72012417c8431118a1c1407b80ab08861be43a4864b0ade1dda07bc13d0992044408b80f7193604ea07cc0f9053e0a640b1c209016103e614980f90162203c10440f9852602c42c780f9062218ac066872105d2210207cc293018e132460f80b10b720c44063813d099210c41028705056605945668343056a03e407b8329020e0d9c0b184c28623163c1748844852705ac058428f86fa0aca0b5c2fb10c105a621d8cc306c905860b58800818b0da444a40b18162031445f413b899219741e88cae818b031c25780c7054e031409d829f05320efa09dc0c7054e04ec062c13d018a0c0c1a1413b853e0a64147813b02c20a4c0b487c88527187425f416182c21eea0b4c3110862144c3aa87db073e1f0a0b0c4310a26204c40188070c6e0c4c39d413b853e0a6405941158b721972058c0b10183030445f40f9827633f2060c4af018d02c608a80b10182240c39088ca8183045447180b18182228418b80b0818303e437280c709922e1c2dc816101ee04f43138347056a2eec0558d3909a603042188c190981030644c8433018221120b0c0c7027a13245c38a6100d2361207cc36b02c22374058c0f90ffa05a44168cfd02d61bdc37d87150d7614a430680b082c30dac06384c9170e16e414980d502c22214170884e86d7228418bc721112d058631e836b065a193c15982d70aee321208ac8bf1172031c08a84c904e60582106c4e9082e1432062c0c7027a132445580c482c7107c10641619142058c31c81611179058e06386ab0fc622a418b881a822b22e406384c904e622f408a863902c31f8c0b188b6822b1ae431380c70992058407b87e30862218436486f90e0e110c26180ab022a05940b582b710351ae606384c904e6238435c86390fe2058c46d46b9818e189c264816101ee1fc443888d30d9210cc38384c3022a05940b582b3104d1aae09e82b306860d1c327832903b22cd41438d390d1f01a427444a38e2a35120b1c5690b7a058a20fc41f082e01b207dc15515c1031e25180fb018e0a7c14c884a8d1b17ac53846498c7e189431ac5191a2d14962928018818f031c457463186de116a2f7c03506ee12b600b817a818f128c06342ef85de1f32063c5ef052612b4063880505d203ea2f7c0fb018e0f7227ac6490ed1128e17a80fa818f1db4063437d82de05d400c42f985d2210a148cacd02060ad2063c0fb0bde031c27a820990360b7c41e40c7818e17bc07d858f04120ba4427420985222acc0b28ca304121c5a148c58f0c56128c2b785730e420a441598acd056a040c60a82e910a10a463d780cd0f6d031e2f780fb11ba0a4441380c705be15ac42282f911b50a4646e858f108a12a4318863506fa0a4231ac56f0ae623843d982b3159a0ad40818c148bdf03ec69285ed10da1d5437a884c8bdb0bec43842af85de209a058c0b1055d0b6e417888905b6214a2c7c29909eb0a4c25644f38876318a07dc0fb117d12b66248327085a18043218772840b10c4462416382c619ac3a78d3f0e6a1c742f681ff0b1d058e0b187350e221c7c65182050b1d12263de82ef0f950cee1178cfa862f0c5c69a42918c9629bc65140cd8b6629da060c637019a030212cc3691125030606084c0827735bc63b40fb827603ec47c413b81f604ec148813b01f60cec3ee82990c760964159816510110a463ee8291102a)))) (q (q (ReplayFast.packedGroup 6 0x1b1436d86830dce105409784db093a1d42468c1cd16c9233629782350bd20f8c465c6af0db6171a463c9a1046a17a40d18081118626c446486b5118e0982464c6d70cea316c0028036918f14bc38d88c585f615d2461c2350102068c407899d0bd20f8c0e7899b003e00dc33786750db61ad412f81fd03fe267c21685890b8923060d181d503b626743b6899a8e5b098419c8998834f00fc0d3899a89bb09041f38393072a117c24184790a5a26bc4d6812b0b8e1374384872c915717942f389ab1342091c5b048a58a6e0d2c1f883889133117c2418d41135e10ac1f9812b168d224e5aa849286d7150464c42eb86d60baa444c2b315d6120601880c288db11dc236862488fb11f42408af29107220c0cf4885910a252c07189e2910b03d449648838bb2079a43fc4870c4921e61508c2490ef21dc4ec83b9135521de1dd83b5135121d6119867c90e701ec5a087bc90e30f8c27884148dd300441ca46dd876a1ef42c586e90dba0e82436c2bb164921a61d983728f7b0ed43de4867847e06dc33d4863805200ea42ecc91191a08a242cc23b18d50afe15f89f290af18842ce830c8ebf0c4c18a875e8fd727143f5891e886310d410340af886202bc22148558b6e29da429c61d0c42156a428c19503c9194e31e8652909f13f4304484d8a662602425c99b0a462692424c9510b16258a423c8450dbd01d603a8b1e908b2c741c148438b6a2e1a420c401170520fe2b28582831305340d48188907304f428348378a222fb241ac0d300260682390c5d10e411fa604087e883f307d40fc817a9067132c3da422b84e208aa416c47115550d861b083b0905718a416b849919660352414c00f17191c3638680188243048408c812513c9209e03c81c70bd61f7a412c4c901f91b3628b86cc903f133422d481d883a2f22409c2bd1025205e1278720902b239c24d88d8902708f40c548118a661f1a0bfcc2902fd203e1f88d3c901b0fdc1cc41e1832a0782405c57d0ca920264048a27149214dc5284809901228842978a28901314cc2988a4a900b26944ce89a707e205341a587328ffb037c07780f312791fe63148c3e8fef0ffc66647f58a8a066a3f9c6b504b91fc6101822f04b91bfe1fa86fe8fc700343f147eb81d204b44e28cea8fd308d457f87568fcb26844cd86a1133d1f8e00a83768fbf08bc13047dd811a010a3edc15b049606623ecc0a101a91f5e1fe835b07351f4e0bc8b650f9b0a5c01882b48f97024c0e8803a8f8f19a41c18785801206023bec78510fe04cc3be4785826e04c43c247c587e617223e1c09901ad1f06129819e8f7f0b6c6aa8c048f7b0f8420847bb9aa60aca3dbc2990c4902ee311861d091902ce05980ba8df718ac37d47b58b5e2e1a0f9c1f703e6031a3d9c08116ad1bc641988350de220da3d8cd290802167c13c81fa8f5f152c542479f85822f1a3ccc08d16b51e56125806c8f230fa41a783808f1304a45c247818b3e35223bbc079006d1d6e28b875a8ee7038c4fe476d87e20534399476b8b12176a3b4c33d03c90afe15f82bd13dd197e00f865f17491d9e2da82770c051d6e2d88c0682fb2bac0be4757846a314a366c5ad0d991d3e04c80d48e93005c4b943d784922f621eac3d70cb60f523a2c2bd1a3d1cee11986810d6a332239ac53719062c6c0c547338a6e1d6c66b427584ea0994036472f815e305a1bac03306ea030a394c17305651c9e04983468e470a7415a472181222cb238fc17315651c5e068848f09ea1232386c2a108f51c1e09e8c1486530ca451b833914151c162aa86248e0704f45f047018c8215821eec27d07ba04e460a46fd88760d92317c643118d0b7e31782de8df70a5c63146f7872a1b9627284928d9b172c2d246c98c7e3222102c55f040a2aaa363c2050f011b0e17488308d771b3407580db12791ae627289f68d570d5400c46378d8a1b0a309c4190c0918362c581ec8bdb116c2c7c6230569021e20e80868a2709542f044f588060e52269c98b146a28ec3ab8a2c85b30b6416844c394fe2f1430343dd8c120f7430144c18c820a8431244bf86a60f42252c4a90e51126616b8489814a189223dc643191110ce05a801887a30a6c14e801885430a841e8442388f6106e2378624882f019c03485e087bb0fec21343d1854600621e7c3f9084d0efe2f08606873f094c0cd436b894e12a444d42eb8fbe227a105c10504150a5614a8d7b0f720bac444432986660cd450342f9894a2342178c961039207140da895285df13245c342e7813a027c3124295852a20ba16fc62d11d10b6e194806c85230a44159420b841621ba082c4a710ad02c602480b1018e132424a813d0a1a0d0c194841e816302c408282e71a4a0abe14f876c820b012408284a70bd9041602480b1020a190c6a788be820b012405882db055e0b7c4818105093221d441642af809202c416d82e7055e122424c82ef0f7d0abe157849909ea20a2157c2af10e10b9e16f88be85b70b6c171c4a70942234a16fc049092a2ba405842db892a031c574829f09920a9c32182b3056a1804566832d02060daa153c89f0936229a060c0c107b10a9646f849b11dd082e24d887681832fbc1d18aa8816302c4060876f05bd082625387d8818302c402484a7114102ce3ec84990fb502c606082db0092125406384c9170e02c46a784c90c36) (q (ReplayFast.packedGroup 6 0x269235fc0e31215010e06f80e31332242c5ba80890ef2010c4cd81a3102e1afc34c8d1f133a23960ea88e4902f038c48580df133202240218779024e205c4d081dd11cb212c4d8481784660ccc19147f781122a344cd81a30e8a1a5c58681dd134208f40a6846313661fdc4cf824f0112205c4d581a500d91fde0448a8d133607fc0f541838112060c4d3846313661c6612a806c83070224634899f151a266c68881dd134208dc0a681a303061fdc0c28697161a31742c48b7b0e3226ca26cc4d9133a07542a58c5889b30ff41fb840307be02245bd89b309b223944d044d9847e0224546899b029a060c4d489af135606b404085e916ea31d43fb81850d3e1a6437786d309b22a723fbc2bb011226741608ba113291a1e3fb842889bb26cc2f483e7010214b4116806b08be13744ca8127000e26741258551133e321c248c70b0b86162c24889a8800f049c16186d30d0e1a64003818c89bb0e3c26e48218bd22082072c995135a019c072803d12151e2e0148c731215088e11181ff03761e2a4ebc11b023a27564ca82c91345274e06e899489130b2406b80a3091127460a782370352061a4e2c08b1216023c06e8998938303744ddc0d31329142e22f84670a1523b6094812511d9260616486e292e703d44d64961890626ba4a5c54b18b20e52496c08b00d9247e164891d81be2652480c2390da523e61ab8c6691c703d447c41b9823604644ca899708ea1f62096c07f025a0f8468189a10fea06e437586d3023e046c08c89af132a265c05088e310e223e659889ac91c717a44d98d6b17c22caa0dcc3e1069e2c741c1852d00fe1fd40dc89af023e13bc38786e70e9a23e42f185e900ce01a42ef89b283732c743c8845f0d3206e408e811b0232268c4ca899718a20aec164899d035a2c04354c305133d06e60dc8ac3133506e63fa83e100fe1c3c3578257069e2c741c1852d0d3204b4354833903721fa43cd82611366238c19f46a98fea068c0ea86a9133a26cc19c8745130609844d1852d11c7178c5ce47f5845a08bc1188235133e26744d9815b03aa1fd20d2c1a5029a08c41f1808100d2101c20089af1352238c4cc811f09de1c3c37388f987c6103c6828c7491c70f8c47186d7163a2c1436981850252049415d88ed932a2f7c4cb48e3869e238c1c18533136121d64d080810376007c01b866f0d9e2c2c43a899d04620534433818513660aec2038401135e26a463f87910252049422f899518a2265a43ac9a1010206ec00f80370cee1bbc33a86b50cde1b3c1ef88ed0a5a23bc4d98407080226bc4d4879108be119c4ca88350fb20b244cb89a3024621d2477c9a10376020411a88c70bd2324412f81ff133d23b61ef8081162e26a420089b30bd20d461a884148f1b007c336450b81ae265223ec153133631540aec907001e005c0af815d11da056c0b280690112023404589a10446056c4cf81ff135a26ac4cc84f1002e241c1c9839508fa152c28589b1037a1e32476c46d072601a401d48eb82a607340cd48e788c626cc04482530a8a075462b446391ca118c4d048e583ba3442231c0891a0a26941a5846314fa00ec35489aa88c7022468289a508c6009c4cd88a5133a075402148a5834a229429b86d7160a3362460cd031341118e044845f08c626544728d0506962692231c46708c626bc68183f9134223044d548e5811203540068a7d007626ac35481dd1341238e1a783e90f220e0c47189b30a6e26740ea8d1091c7117c471846311ca2652231c45f08c6119c4d689af09f21382472c08901aa1f6406c806d001a265c15d824904aa093c1298a7d007626844d1899f133a26ac0d1808102a22c1a471c45f080e26bc233899501aa003454d48e180f600da46ec0271095235e129806c91a7092403648c3810217ac20a48c196ea26941a5812f13621aa468847df96ea2692354c8c11186242a26dc1c306661f7a1a8c3f10e7a2c5c1c382011352136c1a889ae86c308ec0f686a90b85002e121828b0506188c10982b703ea002c1ff836091a306c40d281af1362266c48588cd16ee26aa466c12f1362219c561890a90cf020411f81af101d1bfe1e186fe8fef0f0c4d24751860a267c58c869f0d8a1d442e145c18a6206c458c869f0d8a17043a8c5890e33162c55f89a88b83179c29882310b81060611881810d0229c40a581510e1607f44cf85c3060a162418084408b8b14c443345438a5a100c2ab8543133a26c411881b10b8a2fa403689ab0112242c395871913511cae1f0867a8e33100c2e2806d0112242c55584830dc7038c4ca45c58a8626c42ab899d036214b412a824f0ba2268c4cf8b190d321acc54989ab0bd633222c8c12d023604644ca89971a0235aa24ec9070cb90d461f183510e561b6c58e86e707061ecc1a583b30fee26921a8c2350bd202041f185c30b120d441c18b1d0dd610542758d0e86a30d245544201846a17a404083e30d062d0c36285c5069e0d2c1a8800901020f8c1e086e10dc61c74331859104020cea097c8cd025e07143ab412f838a14bc11a85e907c604bc24e8382825f17a411a852f07c604bc1c3849d8dae1c2c2e3412f8bd208d429783e3025e1cac2e3412f8696269400480050bd208d404088cd04be0c4c0fe852f07c619cc34c8719006e061c2ba890b133a00a4468899b03fe267c216858917b6) (ReplayFast.packedGroup 6 0x1c7419789ab04f60f04036437b8482268c21e80a884e3038c2914239814e02a4483823913520dec4d9824104e2268a1bdc015002631b42ab859b05460dea138c22d047226a41fe806d0152004c11a89a104e2066413d829284e308e44d483fd014e08ec4cf85a1002a241c1518980847302a413886890546029c0548015120e090411c89b3133e155c2ce837b88f62392138c39d014e02a41168015001a004c48381a1033231b428b8be30a9615640d189b30b5e26c412082351346268438988ab16c21d4c0e886251356266c4858a67003e21cc1bd89a4814f02a41168013014e26cc120823b046a268c4cf89a1085a0c1410989971336247c0cc81a303a609c40e889b100da242c38e89ab07822b264d38ac388060ff4557c9af145312f44d4491f8152029c4d982410d13268c21ec2c9132a247c0718a28819f1a2406740a7815208b404a8013087a10142038401134e26bc4d480a703420aec557899508ce1e24344c6890f212abe00980a9045a029c0d08aa5854602841648308814f10f420089a9080e26bc0548015001a241c38984bd0e0a029c4cb4a9f97ce265221ec22d0152005400689070e2610f42f087058a9e1c1221ec015014e10f41d88997135209e625e84e9135d02a61168013133a08fc1188237136626844cf8aa5015207ec13c85dc8153267411b899f047a268c1828015001a1c4c552823f1366004c483859d153e26bc274843d1aba12140544a9f933a08dc4cf823f1366167c54f89a8954b267411f89b3080226a420389af046e267c54fc23d13461fde18287f68d8b117c27689ad08f21e444d345c78802166c1d8415f82be056c00b83951366267c1fe89a90b56162c45c44918a6208fc0db81870d3e1b142e3418d802626ec1f3807f0a3614b42dd8a9f031a26740ad854b133e26c411d85e509221a020c6ca9f047e0f9c03f814b0da61a64160818c953f04a408d8127135e26644d184031a8d2a761f383f113562a6e5b089a694fb068c0e989b114fa2a265a68a83811e226253ec4050782269a53ac15100fe06cc15e8b071602265c34c8c7d120226bc09389950142238a539c99f134619bc58581b3177928d61218a348eef06bc3bb4a71811e0a1c537c2130b7d29ae2028a63849224b2402c07f133a269c0a68cd70d3e1bbc0218999100a21c42f485e5134201144d84a6181263392436c24916591b8607a890a83bb07740e8855e8d0701fc11d86830256047c4d18999048e29445a786e10346203c4ce81d3039626c41e0899a8dc3241c609468380fe0fc411d870f0cde29843418537133a32344cd801f0dc200da341c23b07e2298403f8681160a1a0c36c866513de0e1c4ca845f0dc2267443680d894c301fc34186d90a5a19944f783870346265422f80d501b206fc4cd8aeb1a5d294619e889883df09140e9828703fa0ffc0f689a9162e1b445868a51133e08ec2c581ee94a30ffc4d48b170db219dc03f82131336007c53146a5933e052c306c23b0c1907b603f852d14a2242c530899d048a074c6468c9100da066c143899b133e101c1ff814b03fa007c4d989a90476162c0f686a50ce6298e0df803694c314dc55289b294a3010c4cc812d13520ffc5a6892d133a092429b89b2949708b411a892d134106ae0d581b1133600fc4d040e181c2266203fc07b00fe28a2524c1b319bd148e291890a94770fbc4d383f307d628de4d989a906b6345251ac2131669274e4e9899880f301f403c8a299332010c48549c5846a2712510c4b91359282e2a5819a8d7f26543e586be940f07144d049f781e626624f9c3f107e60fb44d3882d935e20b44d449ef88ce0e1a4f1c213050d27162f38260930311ec1c9494b973626922e0c06d18d20944123899f133a17044d045c7847e0f7c2e348e78076242a3c6c15b133e117c00b823b13661e3455189af08ce269c2ab88e5880a0e6a3c6c22f138a268238ec8e51346239c4cf805f045a159c0498b4d16c20fec1fa89a7136626a4297871d121626043ed875303461e344cd48e58466090447248e7845e08ec472c9a11366024c1fd8b4c91bb06dc2998d2c8f97148c4ca471d83a22a0c4d888dd0f951b8664685bf837e266a1e0c3e3003e238433b86ef0cde1b6c367807b11ca26cc2f2852f18b6104458b834b07821b8438e85bf0b8e08ec5fd48e5803e238433786cf0802101c4d489af0f22119c22f89950fb21fde25e89968fbf068c12981d503a6073c2a2890b1342266c3ef89a710ea1fda44cc0ef13311fde12985de8fbf007c2a2840b080a2a143ef89a50b1223843378b270d9631744cf8d29135221dc1f0834d07411f7e12984050bb51c260e881d5134204bc4d845238086037c4cc44d9962a266a231c4d914fd060e69d899e80872dd402189b116da212a021c043134e060c23189a280870224021899d03aa252c26cc0110075010e044804313663454008803c808713644d182bd0a46010c4ca452381122a344cd8d11034613644d187450d321acc0ee89a106661d5c4d583f70d361c245d3803d00222262231c8e7133a1fdc688418388c626cc291899d1a22076c0ee899b1342060c1fd81a51355148e04488e5007607340ea899b1362148c3ef48e5804e00a4472800f04a2066c4f189b10a9615144d384631365278e01488dc89b313640c149d9986a26a240bc39506a6))) (q (ReplayFast.packedGroup 6 0x2d8448583f5136626bc4d38077135214bc4cc834f18b61b5c38587c50b12162c07a899f135a056c0fd826f0d61166e19989c48a4703544ca4487848a17fc0e981991ac60aec5a5447b8f2a267c33786db00da2d3412989a11366179c1f688588763024c436437b8a6e2344187c6690f0a0e2213ccb17135103861fb89aa808b038448580431332011448e42718bc617a45ce89b281c3011437140a780860382050c0a1006d02960d787770143000c0c2407d836e1a72031c0a90729011600a89070142028c052899700fa26cc1388045134e10f44d7847b14510116022807d136609244d08253133a06b412a89a3049e267c5de804500fa26cc129899d049e267c0a88249134201e4053806b00c6005434b8699161a1b4c0f883e90b12171a138c04500fa26cc129899d049e267c12489a100f209544d1806b0142265c05280a3120e14b42a6836b134e26c40d8859a80fb011403e89a1048e090c12289a3133e2674138869704f214b415e8cbc84f309c434b804500fa2684122899d048e268c121899f04f2269c15e8b2484f301140358b6a84e3011403e89a10486267c122899d02a201ac0318015161a07c42c4858b0b8d036654089ae80fb0284022807d133a094412580a3061d01f60228067001a01f40d181af11cd01f603c80a7008a01ac031801500fa26bc1f980d9121609c44d38ba900f233dc4cf824d1a26268a138c0790a6e260c4cd88cd034f19fc4d540d9814e018c3698b1d0d022c140d389a70a6e335c34e800905760e2422f80d8834f029c031804500d6060633d867d0a5a048e010881680fb005403e83e707e226ac24389a680fb01e40538045014a028c03180150d022c1403e89a3014e011403580151726269c29b8d1280fb01ac033824d133e054466b807d134d029e022806b00ce02844cb80a50146018c00a805d024a046409189af1332268c55180431a8e09444d9890b134226740d7807d101e269a03ec9070b82120c4d88ab5073501160508997002a011413c89a700fa04945c989ae80fb011403680a7133231c429189b3169e26842f483e7034e01bc1bd89a300fa26741d88180814f148c4d98271014d121e2418a78876309e44d38045002a2ea2053c0a1132e04640228279134e00545d4807d133a018c022806d00de1a043858279134e029c4d485231366069c1bd89a3014a028c00a890719ee267c1d885890b42170c31288ab090e26c42a3839a84f3148c4d981a7008a01b4037807d133a02844cb80630a6e0fc413c899902321f1a13cc06f0086203c48540a78142265c051859d134e09e456380a684f301140508279132d167629189b300fa267429b859c8a47028405280a3120e1a2429188570c491a2e34b8b0d03e1148e02280a101461a2434589a9132e12f429189ae8d17167c1864689808a0dec4d180a50146005448385130a5a15344d3859d0b8f0ec44d4459d834e0114036806f00fa2674050899700c60fa43e381191332010c66f890a834f011403e899d014a028c00a89070ab226c40d38ab7134d069e022807d133a069c4d988d1134224b40ee41a781460294022890700fa26742ac89b106d6177c2fb81ad1341011603e899d0142265c02285c7134e069c2ce45c781420f26561899683bb06cc48540458142265c56483c9135601f44ce81dd008a267c05089970b8e16762ce89b28b8f05441ef80a1132e018c66b85370d3e33dc36c81250e7a26bc1a785bb87fe26a21e4c1dd008a267c1ef806906f6268c03e899d0142265c03183f716e60fe44d389b3135e14dc0928cf683bb02840ee8996834f23444d081b3034e242a022c3df00fa2674050899700c601140928119135e26642038403008626cc4d3890b0a6e2922022c3df00d20dec4d1807d133a02844cb8063120e1a043698b050e162c742ce89b30b760ff41fa89a7135614dc39e80090696335c4d281a311a226841e4858917b6170c4d885e3008a0a2c528890a8793005400981fb075e16dc1e445bb8142265c03183df00fa26742ce89b30da62c744d484bd135e100c1fc89a7135614dc58b459d880e1004557459b8246018c00a815119ee2c641f4869713522c341d8858903e115660d881b7134224b44854523890a13a223dc8e50b8e21fa21ec48311c90dee050831d01460c22138c0a3014200541f983e707e226bc4d589a7158e29e203ecaa500f908e6077890a80fb02940518013120e068403e89a7015315442ac862480fb0294051801303420664050899700c602a403e81dd80fe26ac1fa83f9155d029e25e89ae80fb241c382807d1216068c053407d93660fc41bf81a3008607740ea8999134226c408c833900fa1a0435a89c48153241c05280a30026068438289b3033201b4054890b0e1202344d540a980da01bc05280a3002606840cc81a30142265c03180a7920e1c144d983f10a5a03643328125135e11d44b940638026241c11680a906f626cc03181a104e2265405180a50e0902564cc80dd1215018e1bd89b30472269c05380a900c6025448382bb054610f4296854f0ba61c1423d80a5132a13a44d787890d161b644f7443d86f626cc054822d0026066c21e89a104661a2221ecc8d03a2074c4cd890b136229f438e89aa86f708d44d08241134616ec11c89a7015208b4009837b034206643a981a303ba074c4cd890b1362) (q (ReplayFast.packedGroup 6 0x26a40218999080626bc08f83f7135613bc09689b10bca01fc1ef806900ba08d420980a790c631d202fc12d1362017c503805f025a26c40458b4d0356267202fc05f133a029c4d0808b1699029e02e805f133a11f40218999014e26bc07989a3023a0cdc0cc89ab07ce04620ccc05d0fb904663f489aa81e70174021899904a21e640cc89ab13ae0f9c40b40a7825a26c42f38a4b008626641f9811f014e268c128806d011a205c4d540a787e6232c3a5405f825a26c452580431332017c030811d0232268c4cb88ab0ea1017e09689b11496017c4d080790bce080402286b30d5e1a645f9818719b226a40a5899b06b6009c00c405f9496022c5a8892d133e091c4d182bd16321a6c360832480bb04b44d880431332068c05389a103ae07444cd899d01e6017c02e807f13560ec44d9853119b21a6c36081a703722d820d3c1a3014e26840eb899b03a2267409689b101e601fc4d583b1136614c466c869b0d82017402f80431332069c49681b9848e268c15e8335063d069e4d381a3014e26840eb899b03a2267409689b101e601fc4d583b1136614c466c869f0db201141fa83f9135226bc641874708be148a079c0a7134207444ce80f3125a069c11f823d046e26cc4d1899f0d02101c4d487f7135d069e09689b1014e2684079892d07be07444ce81a3008626640d389b314d6101c4d389af0a66047c3e341a7825a26c405389a101e624b41ef81d1133a075c4cd81a3008626642988cd90d321b4c08f89af07f206e420189ab100a26b2079c0a7134207444ce81a3025a26c40218999045a092412382431366268c4cf8531023a33dc4f980f2814f029c4d5812d1362069c5b1884a834f069c053c043133224740218999014e267409689b10bd6068c02284f101a60b244d1874b06761adc4d386ef07c6230a053c12d136217ac0d180431332011411880a7132a13c40ea89a704021adc377874d17a626ba100c07900861cb20eac23107c614cc46186eb163a1a645cf40a7846201e40d1812d1362010c4cc811b014e269c1f18810814f010c4cc811b046204b44d885eb00f2068c05389ad167a0f841f2882c825b1f2c2b3866908be04b44d58b7704ba266c4d98201135a11e468187dd16c6269c4d081d5134a22944ce4201808627da096c669008626644838201023e047408c89af1346265c2418485134e04b44d483ff0b220ea41818cc28403080446046818802298a334c04501a908060218201134e0cee4cc804501aa11e4079c0f3135908060218999025a26a419d89a506aa0f8c27887f500fe19a4100870f13661b9c200840f07660ea2278c0431332011427784f10f1119a602283e30fea19a458e8bab070119a603f86d286770f8c3fa807f008a0d2c06a845f0cd20e0219cc3e316f90696021899907c6100420389a9135e04b427788c3136102864d3899d0142266c0a681a51366219c66b890b0d32010c359899906721d5a050c23100fe0f7c0348045119a26cc2008407135226bc1a7833b0f8e1a0438786d30a662c143378b1d13620e0428582bb01422a34485433b808a047c0948999132a010c33f890b0f221b5c36c8b050cee1dac05041a584ae01ac0d288751215056e4d98407135e052c03f83df02a6056c4cd899f03fe0cec42cc7c511d920864d085eb00f210141fe89b3135220840a9815b1336267c0de8c6e90430ff44d48403135e10144d983df00f201140d0819b03461f14389890b0086266440bc3390fd11f16094812b13a91c4e11a83df104219f463a801b06a600620afc39b135e0f9403f8c8d1336007c544840507fa26cc4d4815f136207042f2803710e619dc4d286ef06a6105427689ad072e11e4371415f83a6057c505439b88062a24627840313421c4c1cd848318e51c4e03f801706920d4c1ad89a513520f8438981a319220e7c4cf89b30bd21b72389c353134a00841ad89a9080601fc01b88730bd226cc12987128f6707240df89b1133615146464789935a2cc44d74785846201143398699014a31cc3b5c2bb01a51d8e1a98079118610544d885e91a2a26ca138c9a5004206bc138887313b11c4e33b86ef0cde1b2c1f08a85134a31d40108873069a1ecc1d085e30ed626ca384ca87134917d600f8079006e19bc593823518ba203c4cf87951339097638489b108160974638808d1132242a12ec9a107f617d44d6806d00f208b412a824f04a6268c4cf899d057a0ccc0d68b010d321acc12e81ff13362ddc370470b86a634522fac5f507f610ac4d0807909ee140c4d789991476047c46b899d035a01b412a824f1346267c15e876312011c264d885f507f6024c530890b0db710ac07a89ad0a062262358c429098e10aa34ec2bb0bfe074c1648d630d132d2c4d1467f808a2eaa33dc90b00ee266403c89a100fe26ac037804500d609241228243136626744cf8531036e2c6434f86d90cf6269c62d8c81069e0d2c22f89a9134a03541e18c730a06109a33dc90b00f22684122899d036e09244d985310486267c58c869b0d82091c4d186e30b8f011406a80d309060aec66289ae8b3b242c03b89990b3a267403c89a100fe26ac03781a310da26cc29888130d3e1b642e182690d6225ca2e1c06f00fe26ac03c89a110da26cc5b0806d134e0fd462d834f1351167603c89a100fe26ac02f806f048a07445a6886d16ba) (ReplayFast.packedGroup 6 0x2e5436e40778bee0924145406580ba267401d89b100ee17dc2ff826d136626ac11f8537134e01fc54e8331004e242c0368403135e29444d1812b00ca1b041904077807614b42c089b080bf09744d9853715350176296803b1362074c02e8b5913550176296803b1362074c648899f00ba26cc122806d00ee269c013890b12521a0c4d781ed07fe2e5c4d4858b004e242c646899b03a606fc3d3405d83a617dc5df885d0b62175a01dc027121600ec296805d00be26745448c8d133601dc4d3852f13660ec40454077848a009c485815f01c1017e01d85310a6626cc4d3824916f1010e0c4801f158100ee013890b039200ec4d98567004e242c02f8077133a157c11f804316a201b44cf867b048e2c644d1869b0d82171c4ca8c73024e0b0c4f9807c80ef017c01d89b30ace009c4858045169a0f7c07989a710a602344d583f507f21c744d489af00ee034c3714077804e242c1a78c5b0daa1b041228907057606543e2866500ee1b8c4cc82c90d12304a046c02712160114483807f011a266c3a981530c8223e44d283390042046636c867711c103ce1ef8245008a2d84201838d072226ac4d780f3003600640cb818c81e7009c485824516c226ac2f2807f11c219d433b871b0dde15d420a864709d613b4510405f804e242c02f899d15120914646899b01e602344d38b6102be26aa079c0271216011448386e3106a035407a82c90c8626b44d1846f0b3a029e579819a811b009c485801f0cda26a41fa808b878226aa02fc03b1366009c485823f00862d44036899f0cf62c64585866f00be269c1f88cde80bf009c4858123006d010e11f8027121601ac1ef804319be269c5b0840307fa26ac4d789a90bca1cac2488125025605444cb86a91345010e013890b008a1b8c2e186d7160a2e64069403b804e242c1d88249135601b403f83df080a100420389a7135226bc58b86d7163a2c14021805d0cda007c4cd8c8d0076267202ec027121606dc0e0899d191a266a021c3b11356009c4858401135210144d38b170db219dc36b8b05163a101c4d783df00fe092401d899d0aaa010c3d980368087009c4858045120e0004010801f134a266c3a9815311f20aec1638a9e8077009c485804518fa23744d182bb13820cbc014c33d1331009e01d852d0052009c05389a0804f03cc014803b0a5a009c4d3805f136604b44d883e30bd60464129806d080206944d486eb069e2112014c12d1362022c4d081c50076017c4d9805d133a15542a7812d1362022c4d0808d135617ac01389a707c614b40218999120e00a44ca84f111861bac3768b1d0d6a0e1c3a5845f0912268a014c05d133a04b44d8808b134202344d585eb004e269c1f1806f007614b40218999008a046c0ae88c30dd61bb43738b1d0d6a0e0c19c83870e960d3c4d289a30e1e26a4014878d0d55057602f89b3011a26ac021899909d613bc59589ae80bb009c4d3812d136202344d583e301162684037806900ce00ec296804313321564118815d03a900ee01389a7025a26c4021899900762674299805d00ce01a4037808b011a15644d089ab03aa08c41f1815d89e233cc3e3405d804e269c09689b100762674299805f1366010c4cc805d023226841d882490d0226ac03689a907c6101c1a789af07062a2c3a64119933a009c02f89b3025a26c40d8811900da0fec05089aa823304b44d881b1004e269c299805f1366010c4cc824f04aa267c4d18b19157a1d2a02ec027134e04b44d8803b133a14cc02f89b300ba010c4cc80a7134217ac0d889ab07f601b412a89a3066e0cfc3ce40a7804e269c02f89b300ba010c4cc83b104921a044d5806d135201fc1f18407069e26bc1c184ef163a1bac053840e8077017c4d9805d0086266412987c119220e7c47589d7133e003c4cd803b004e269c09689b100de022c04689a1135608bc0ff81bd07c61a32013c05f1366017408c80270356266c0cc899d02ba0e7a0ccc12d1362017c4d98a6b1342046404689ab0bd606ac4cd81bd008626640cc86ed0d6a1d2c4d186eb0d3201e4118814d04c2061419882bb052506ae013812d1362017c4d98a6b1342046404689ab0bd6019c475899d046206c40cc86ed0d6a08020ccc027025a26c402f89b314d6268408c808d135617ac03c840503560e520a5c9611329009e09689b100be26cc53589a1023202344d585eb00f201142968557133a08c40d881990d661adc34c86ef030e052c0a6899b004e00640d5c35306b626943de89a88333017c4d98a6b134204b44d88557133a06c41188119011a26ac2f582008233017c4d98a6b1342101402e812d1362010c4cc806d045a094c1278255133a267c4d181b102a2046429681870d321acc5b784d88233010c4cc805f136609544d1811d049e267c53589a1025a26c4129899d036208b403c805d023226ac2f5874b0d661abc34c870f16020f841f282c3135226bc4ca835b0879017e02e812d1362017c29685310a5e26744d381ab133623ac0338198835704b44d8805f0a5e269c298899d0a5a01740d5806702ba066a0d5c12d1362017402f852d0a5e269c29881991339069e0ff825e833300ec62c86e882330234231405f80be03ce0cc89aa80bf017c4d3812d136204bc4d0808b00ba046202fc05d025a26c402f806901e6268408cc03f10c6212a079c05f07fa))))) (q (q (q (ReplayFast.packedGroup 6 0x6cc02e89ab134200a4013890b00be266c021899f16321a5c586807700da092412389b313460f9c53a407782a201dc02e89ab1342002c013890b00d60f7c1fe840514ea26a44d989a30c1a2944599404380ee01744d589a1001600ec4d8802712162d440218d1d07fa178c4d289a9004221ca02fc05d135626840058029004e017c485407780ba26ac4d0800b005200ec4d880271216068c0ec81d31336267402fc05f0cde2c2c4e88cd9133e26cc2028b5080bf009c485801f11c101764d0800b007626c4013890b0bfe0fdc36d400b805200ec4d88907134e002c02e825d0bfe26cc03b899d08521ac403f808b012e0a1c0d1805e812f0ecc1f88243133e12741e389a90b16211c1d0408b869e0d2c34389a880ff10a43588a9480ef002c5a64065878610a202fc3f10e661db40a8899b146a267a02ec9ab00162d344ce89a7024a234c4d940438486278a005c9a7005200ec4d880271216241c03583df0086017c32d805d00ca01dc59d828b136626ac2f1808b133a24a442e81230a92088403f89a907fe26bc341899f0016189414b829480ff01fc58b8b1d0dd610543de841109d626941d98373089a13344d6814710e22662045c1fd07be009c485823f01e606a44cd8213133e1a0c0a8808a80cb00a401d8027121601944ce809711310496013890b047e06cc0794097866201ac013890b067a268c0d9823d057a204c34d869f0d821b6404b89b301e626ac5ae89af02560c8a079c027121601fc407409784ba100413c89aa80cb017413b865b007600a402183df00d626c4013890b10ba15144d98065012e26ac5ae83f5135e26a409187c5032e03cc4cc8a71067a267c4d1823b0b16172431b848682471f6c3a9822881e7009c11c409780ba00ec4d88027121607bc4d7868314de267a032c03b136215144d9805d04ee07f40148043004e242c03289ab03de26bc3418097133e268c3ed82c9067a274a032c3df00d62d741fa89af00ca26a204bc241007600a41ef89b1004e242c03f81ef135e04ac332405d807600a402183df00d626c4013890b177e0a1c4d985ff135601fc079866119e2335c4ce80971336007c5a988e10cde1b3c58b89a907fe01744d740f3804e242c079899d012e16fa079c02703b9025e3e9875280bf00ec01489a7008601ac4d880271216017c04b82870bf6307c0df81791335025e013890b093a08742df408b86c226bc2c585ba80bf00ec01489a7008626c4013890b120e017c4d5808b177e10044d48b170db219dc470801f1772266a045c3df134e009c485802900be26ac03f866119e200ec02189071366335c4ce808b13520ffc4d78683133e333c32e408b87be269c01480271216017c4d5807f19e219844d98cd7133a00ec4d88907073a10240f785fb0cb9017e01d802900860f7c03589b104ba17fc5ae83f513660a1c4d789a903fa17fc032899d00be266c51a899f0b161ce2032c34f004e242c02e83890da21b5458686c101160194371408b95761f6c35240658f8a1a74164824113450176233805c80bf07f466c814d0d2e2c342c3860d170e08544cf404380d626c4013890b034607640e9899b133a007c02189b319b21a7c58586d90cde23844d58b5d07ea26bc4d487471906017633f89948087009c485801f008a097420389ab135e01fc5a9850b0576010a014c03b1362009c485805d133a01940d181d91336007c02f808b134e14dc29c8535005226cc12e85f707ae26ac0fe807f03da23844d7866f0ce21b3c348816d055603cc20089a9069e1e4432f846508ce025a079c53713660924296890717ee176a045c03b136214b404589ab0bfe0fdc406842b095e15fa045c05f004e242c01d89b100ca07644cd801f034601744ce852d01160f7c20183fd080a26bc4d489b3047e03844d28353072e01fc013890b11c219f433781290d9e265423f86c508f2115c4348cd481c3102c43b8873069a23842de866f0d960e82045c027121600ec4d8806503b2266c00f805d133a068c470866f16161d144d1824700d9017e0458029807601744ce806504d2017c4d58027121626c40ec899b003e068c470866f16161d1407780291345022e013890b007626c403281d91336007c0d1805d133a022c035805f135601fc070828903fa03cc4d385370a7214d40f689b311c226bc200866f0ce226a43678691069e1e440b6865f08ca119c15580978c2212f404b40f393560f7c013890b08060ff44d78123135a03cc3714123803e13b44708cd50ce221dc41b8691055a05b2079c04519b5038603f83df004e242c0ec899b003e068c02285e30bee26cc29b89a7080626bc046c08d135a038c66d8994811701946be808b1356196c013890b007626c403281d91336007c0d1805d133a2d44114828911c2091c539408b807626c42ff86b080cb01744ce852d007626c40328077136614dc4d38c35011626ac2ff8a19150e0fdc14286b107b5022e01d89b100ca01dc4d9805d133a14dc4d3852d186a26a41f6823f004e242c022890700fe022c1218b511a160a0c14584030426178c4d7899b0cba06a40a6801f011a26b407086d30d32061460982bb13822662070c11f133213fc668408d89da2f04470408b80fe00ec4d8806500ee26cc02e899d0a6e269c2968c351352267c2c5807d134a2a140358d0b0b4e22e203ec3ed069a) (q (ReplayFast.packedGroup 6 0x1944d7811f0a022662032c48309f633d2030c007135226cc00f89a707ee017c0148c69133e162c000899d02a2002c1188027121606bc3458b1880bf002c000899d046201e4013890b0036007c4d383f7035e060202ec007135226cc00f89a707ee002c000899d046201e42f385310b823294014c9a307ee049c095811d132a26bc4cc848309f6139a003c01f134e30d429680291346007c4d38aab0036002c03c8001133a08c422f8007132a11e4021c9ad004e1b82014c01f134e0fdc013890b001600044ce81af18d2267c61a852d00862c644d28b0b004219bc3bb401b804e242c00d8c73003626541ef801f134e009c48589f3136600a44d783e507d626ac4d48b11186a03742e88b69133100a64f989b300362654030801f134e002c03c802708e202542a18c7a8037007c4d380271216002c000899d035e011448380d301aa0aec23f8483135e0f941f983eb135626cc4d4825d06b62c44127899f16022c2c337877717ca006c4d282a1026a2a1a00fc045003e0184014403b8576011406589ba803f007c4d580271216002c03c8001133a08c40d7803719bd00a635f8bab005100de29b8036805300ec1f48029135100ee00f89ab001600044ce8231004e242c0d78079061e0dec01bc53304ba26ca014c01f13562c4400f89ab001600044ce8231004e242c0d78079101e26cc12e824f0a66267c58c869f16161b643378385000a1dda00fc37f001600044ce8027121606bc43380a11366060c000899d004e242c00581af10ce26cc1bf80a1003e1c644d1401f800226740a883e3004e242c0058231035e01e4022801f0da62e2434c845f030a0b0c291401f87c6009c485800b0002267411881af008a049c4ca801f030a1a7c585866f0eee001406a845f1799007e00082bd133900060058027121600041168253136600a44d5803b134e007c29681c3006d007e013890b001601e4000822d04a626cc125899f04a2268c01489ab0076269c00f899b04ae231c04689a50042070c013805d121500ee01489ab000209444d1824b133e094c4d9822d00d6002c03c8027121600ec3d7854b134a30d401089a9011601f201dc00104a626cc0058029135617a4125899f045a01e412b8027121626c430381c70f52007c0c9899b186a00ea02ec8e10cea0ccc35a8756806f095c013890b118e17a402f8076803f007c0dd81ff029e00dc3378b2703d500a6000824b133e094c4d9800b00f2009c48580291362071c2f3806513361a8c02e85890b161acc4d486730dfe2f944d240658016000412989b3005226c42f380271216071c12889a30496267c01d809700ca1ea43668c350f4a14bc4d34097804e242c0e382511346094c4d98079032630d44d3859b0d6a2322032c027121601e437f89a517ca19d435a84da8077054c00580271216071c000824b133e094c4d9806b008a26a42c5847b17ca269401a801906a60d644d385ab0a5e1e9c0c988b080530004125899f04a2268c12989b30016009c48589070052269c2a58b2114fe30d41af89a90b1600ec0e7819d0c5e0b1c371403b933e01e4013890b133606ec19986a0805301940148a7b135100a600082511346092c4cf82531366002c03c82570b1600a40d181cf06661f92014c0010496267c12989b30b16019401d806b0016009c4858029011a17d44cd408d82a600d40be819c80cb000412889a30496267c116800b004e242c4d2802100ca022e03c80271216068c0e78037133619d419981ff0fe50196013890b00760004125899f0016095c032819d0446266a032c02712162694010800104a626cc1f8822d001603bc4cc81c300f2009c485867d0f8a036201dc00104a626cc1f8824b00d6002c03c8027121614b429f8193007626a402189a500420d2c0148bea8087019436686fe807726cc4cf839d0b1616ac3d38029804e070c48540018016009c485800113562c444d4803b134e070c014403b80022d7c4d54029800226ac0148b5b135d00a61f480011356002c03c8027121600a44d8825d136608d442c86650cfa14b400f8c85133500a60058079004e242c03683fb136614bc2f388c90d6a1c6c46289c48003002c03c8257004e242c01489b1038e17ac03683df007620844d3812f1366056c2038401034226bc4d482bb0f8a00044ca82c90e76268a000c467019e1e4400081188077009c48589b1001617ac0e3840b00f2095c022803b134e155c20183fd072226cc30389af13521ea40ca818f01ae010c389403b8a5a0f7c013890b001617ac0e38079025e26cc20384010ba626bc4d48b170dae2c7435a86eb11861d34275899902920cc44138263133e07f421640298016095c013890b0052269c01d852d0a8a26cc46382350bd2017c0e1807780f2009c48588e10036001400f873d13361b5c0a986b502f607f412f405f8bd20f8c03c866f0cee1b3c3778350807700a44d3800b04ae009c4858c851336007c0dd88e10cea1ad4477803b0336056c036403b8052269c0058257190a266c013890b0376007c47086750d6a23bc4d980790fbe178c02e803b133d017611781a68077002c12b8027121621d43ca4029801601e4013890b008a152c669839b133626bc00f81bb07ca2de44d985e90119002e013890b134200ec4d8800b00ba26ac014899d048a152c0af404382522652014c0271216) (ReplayFast.packedGroup 6 0x24da072c0e51229095e0618c288497250407789e6847f038c06f894e83a708fc0e942438b5e131c60f4235846a0ada120c0bd1816188c40f423d817a302c3118456847316cc60f4237821a302211ac62308b5080605e8200846702f42c7881e845f16d460f422d898a1412114c7ab0ada22d2112c03517ad088e50a81b312cd085e310861d0c46158446a8852842b0c6c5584201899a11720ffc06900ad07f600a8aeb17022f0a0fac5e50bd628fa0f8c089068d03de07b88bb0ae21eaa0e6c1cd008107be321848f0ac6188c0f6c62f0e1903864db80e113720eec4fd41eb87ce17a420a41dd983a349a0eac4f70849065e0fa8b36809b065c33c804c83a701c440741d189aa22a20e3c2c9024907160028a5a8383295c2f38a38837f024c21541bd88be129424f88ac8377188c21b843906fa302a0dcc369088e32aa0d8c4a5114d06be1508643160621e20d5c435187906a60d48a050bce28320d4c5eb0bca2822051c0a301ad069e0488b7282bb04640ae41a58c5210c20ccc0730fe1025630a8094832f0f8c5d740618c7e018207dc21701f5063e2658630831b16cc40e418b88021e020c4c64705bd00ae085802a830f040c61d4185854612620c1c6391aa1060611f873482fb0a64148400d801a2cfa0bcc2e3054d05b61a9835d08b5059e0188ae282bf093c2cf8c00826b08fc09a40958c32188404a415d90aa031a0adc4c9188e306a0a8c4c915b1053e20385dc829b132441c412b825630f20a5c63915b905260928a65060d051e47f89050b7a240a09ac3f10a6e1d72097c2f91146226a096c4cb08a904ae3e885048253123c04c8318806f0a7c193803719b9029e16a82d704a2029a093c1df024b09440d0412382ce0aca08fc4b10ca904760a287ea823316bc53b410f8ade22fa079c259113903c62038b9d186e144a076c5f30cb903964bc83b712ed03864db89f481bb0bdc17288308027003c00980c281b3019c0a040cf817202d431a40cb80662e8a052cd230f45028647083e319dd027604f8d76812f16c45c34055852e1bec292402b810600ac02a4095979e0e5a046c013001a05ea045c363075d01f6265827280f316cc53440778b6a09dc304406f8b9e2eb2032c37119fd018e3e68bc280c314641c7855a80bf0a5c5e18aeb06820b4c0188c8e80bb01744e580eb1275017606d80e3124d011626a88f08087010c4f280e31299010e07780df127d00ee55c84e6806f189c31e8ce915d2365c16a83411252106c3ec402981262a42013c7fd1109008618d8224803f0c4c335401b82ee02fc15b400b85660ae404e802b021e015426580c280131aec07380f501d9001e55f83d4800b22cc69088ba8007175c2ef84010b51000635f8001004e242c5418669000a269c24189af08f226b4013890b1342000c4ce800100de1e14375800713560f94276840f082a1d8c4618c750bd228dc4d840078cd200144d38479135a009c4858001012203c44cc40059342000c4ce8231004e242c0d7866908be001433786cf1616001c01b818700120e12003c66908be001433786cf1342000c4ce8231004e242c0d78b0b008a26ac1f1838100121dac0c24005808a034c4d08003133a19a422f82bb000a26bc23a8042800b08c4013890b035e00041f78007023e266463888e1014a00145e6869e800f000403780271712242a001c9a10cd2117c000806f004e242c02280d30592268c11981c30006269c47189af07de1f145c44003808a034c16386690c860004034890708fe2f3c0314001808a007c4d380210002100c4d78129132a0354010801f134e000420189af025226541c8805c8003009c4858001133a00840018995024e268c634899f005219bc585879e800700ec00389ab0036007c4d3800b000226741188027121606bc02280d7057600a43378b0b160206140c5899f000614b43eb8b7f00da26a44d2824f01c226ca014c03b000e26ac00f89a7004e242c0058001133a06bc014894a8077007c4d38027121600ec23c89728077009c485800b000226740d780071356007c4d3803b134631a44cf805f0a5a2c64585866f005226940108995025226bc238806d0f16039202fc03b1346008400389ab003e269c013890b001600044ce805d132a04a44d78a8504e1017600389ab0036007c4d38001133a002c03c8027121611e424189ad135e13b461a878513521bac207876318e900ee010801f134e049c095814a8043006c0058001133a08c4013890b035e01e401d89a5004219f201dc01f134e0d4c01d899f000e26ac00f89a7001601741ca8c6900da0e4c4d1824f09b9017600f89a70076267c02e89a3060a0f2202ec00b000226741188079003e269c1fe89a9080626bc63f86af000e26ac20289b30bd2338a01dc0071356006c00f89a7001600044ce8231004e242c0d7807902a233dc64386d30a5a1a9c3398029134a0d4c61a8bc5135226cc2c581f08053008447040078036007c4d3800b000226741188027121606bc03c83f7000e0974036824f133e00a43698cf70ce614b45f287088053001c00f89a707ee01b412a8028800f007c4d383f7004e242c0058001133a06bc02f802918d2267c00386df0d3200ec5804007803e269c1fb80610a5a0e541a4880d000e26a44d9805f005231a44cf858b00ba26c400d890707420ecc2148b910bf2))) (q (ReplayFast.packedGroup 6 0x14ec31c8177044a0ac405142258c560f0415a418395f218e456e84b303060d0c047850309fe307c10e828707e216e412286210562089414583d4830718e419e8247085a060c28281770562142e061809b1a4d0d3e450852b112d060e14383f100d2188414d834f0305141615a80a381461faa216c62b15f614fc57582e7085913ee27687ad035a25b44ba858b12c913de26c858089e312cc27f865c89df2d2445e44ed90922562274c1e5024a0d02000c001139e27240e989c689bb05cc19044db9312039c49d44d98e3e0c82263c0e7058225720ccc90d01be243a093c1270681036e26384d901b624c40cc8932806700cc01a82b889b324840cc8922898f243406d80008983261c4b3858b132512f60498b7080a716e402983d4894f1de401e80bf0571116e228836f08b512862658431025a115c1b780b700ca0a3a24fcb2900820ae20e0c1c114be28f42f48a54893b12742c0449180d6124224ec2b50e3e082224cc639083912460348ab91959123e3a98abb056632fc15c441d8c560a6461483d70839011602288fa89132f0c14b863d06561cdc1b44487978605bc23243d78c4214641eb448595d610b432082e6890706fc6b4834689030acc15a8031153111f62a882d688f330a45598299187611e416f447b80d20e6223cc219061911d638f858688e32ae46b4446599d218f414b8063178605ec0e78368883b112431241b98ad214440dc40c1883a0304392446398c618d4260445d98760c3222dc06505690c6625d8318881f18741a8c4bb081d0b1657d87db18090aae315820c849f093c3d840658c46019214ac61906a108a6267829483d70aac1144081810207aa12fc41d04bd08f6266823c81470b1405143e187c21b72226c62b00a910b614b888887130e2440a418f817a063c383842c888f1f0c39180d6887b1c7c61482991566082661d8acc820b0824189810486f70a64320819506d108ae2db804f045506ee310861d0c460d946b28564805700ac1a3401b8c56006c47b418f8376063c20840898af2050c044809106f607921ebc51b07ad0b0e14c8c29016e0b0a21cc303052e19040ca82d715660d861b082970c82065416b862b01a213cc1be43c986ba0f22032c29b06ba01941e84433892a143424b44318c4610e421b828e83eb09bc0f341c183ea070210bc217056910be38f80c6885b132434a826f05fb16e460f42e985d20bf2146c02d0437086c14642fd85fa1e5a0f9cc0503e601b210bc617042d10ae44181e481e303c4303441b894e21aa20cc4190ec20c4c3ba4419862a0c6c3e742df95660a6416f44159572144a209c27d03ce07942ec825106811046205817502de0972207c623053a0c62205c2b3057202e41e844038c0e1d4c2af425d87a2097415a43fd865e0fce14c8ab318020c1a1f8c2b3056a0fbe0468480855b0a6c15643ed8c8e09621f5c18715990fa63478508858718a416143e587a20f5e1ae82b487930df415c419380ce064c08843c780d20a221e1c24903c90f0617380c2805b00b40188116876f0d0c5d88506876b03843d043b1828214221d0c6430e2d01de3b38077034e352a1cfcc8d06810e6e210841900d90e2625384a1119d0e1e063851d03d9078617d887a821f07842b5810f05f6216a1c2c017069f00440bd410f821e0c9c1a742d18fb20b421c1c43509250d3e1a0827d03c20aaa17ac29717861f4c16941e1821e0d3c0f08385070e0bd40878641069e07841c28383070f159c3b3872118110e162b3810f069e078403b838505eb0bd432085670c560a5c5e18063011a1f4c31a82d70aba1c0414f854c870b0784087834f0ace190403b838385ea0e0614b8bc30fa60da217ac57305ea1e3a1bfc62914ce13021bdc6070e0a1964304437180221d221b4c2d706c30a5c06a809905690d7605f8336869f078417d834e86a3187c2a88492869f15cc3cd429f8c3e11fc38041e1821e078414f8d24869b13a465741e18ace09f40f0885106772db460a410f8c8e043a19cc889002603440f74337816e006219ac42f0e5d0a7e5598175182218ac14f85670c82065416b800d051e18d45e78700830b0614484420786fa2f0a067cc2905320acc0b781750e3e18ac04e82070c92033c28b80b70641081e04e8206866710ec3244325827e0c8e13d834686430a6418fc2b302ea2b34614830f8136030a095c435098a04aa0d5c4ab035504ae65384ab02550c0e174883c82b704f40ad814c821f043c45e42f9898e32ea139c5d30baa01b2080c44f0569012e0258100837b09cc0de883085c700d453342df854e2b3216ac2e905fa1e4a163c7ab05ca20ea161c4350c9108d622d8235087210dc0bb817100310506034814081c3038407180e581ca24641da83bb122d0ade4c680e313fd09ce176827282c3058440c42ad80260ada155c5730ad61e92153c0fd1876023415c4059810a0162151c4c9139a30dc024427991762254062827911590a863af877106361f2214aca9505230464058428b95561592142c62b186d0a0e2db8b8684f31034520427385c2200a138c62b00f1098e0b9826f0572079c589834684c304341a340c5818a227a0dec2dd100d06c60de81b084bf16cc54b417f86de04b20aac15502fd0136233804c84bb02e4219425984b21b0c42f425985f60b8441d40e9929203a406f89250e9e) (q (ReplayFast.packedGroup 6 0x52c0b882b100e2006c320844700e706c415b407186de0d72015c71f08f200043158c3f008205dc0b880010116013402e807114ce04b401540718e3e052c2c3805d056202dc0bb81710c56089c1ae83d714ce118c1b287db0a9a0bc43dc84a503820ba2026c001093212e2020c17702e200043158213043a010461f8a1d097201342238027067a301202ec58f08b10136000862b15d60a5c1b883368083000413b871f0b0e00ee31c841d15b9000631580010a0a10b4000c1f9008218ac03880010b5a30dc60a83e70c0a00ec037832509a100ee31581f90002305403880410b5a2acc0b9817509e205541f386090c0a173c2e68bf1101605e40e785e309820cc412183d5007607440af89fd145a0b04269400180e207e410c800117860ab40f381270afd000610c807103f213040d1804102ea05bc0b9809502aa01cc000804d00b601742438341024a225c07088410516020426d80e7127224dc1b6890c810325ec48d83bb1311017610c80010331013600080410982090c09784e303a21dcc4c5400180e607e4020817502de05cc0aa80710432025426081a3066218ac15484b70966191c2438347084e13ac12183250682049427c864d00b613c40c1824d04aa07542cb83c100ba0004026820301b61acc35b86bd0dde0bfc16080811285013602689528003038c075800080e701040fc821900e2093c03983f5038a10941928428838b0fd412183c5025e139c3da81d10afe0712039c071049e01040fc817502e6086412b805b084a0c941a3842915260fec039819982f215fc0cc407380e207e41a0804102ea05bc0b981550432025426081a3090e04946148c3b051601cc19a41818a6e22da039c18101ce24cc49c892b126e24fc486823100e6341a0c0c97d127a263c4c5898508ce0b040c0433592ba039c497428b851603d407189f91402074c4de428b81ea038c4f642578486022a127c225096505561bc801504ad0256555839718f6025400a85ab018605520c1c62b049e165c0c1424f8c5601b420485930305086655981f91a6605e40208517051605cc181877f114e227c3f0831b0669022e238834680e32acc0fc827d03b201c425b81790116066600284ec811701c425b81f903b2072c134827b04fa010428b808b0286090c1f7806d04e6157c1028be3071a196c10c408b811601c60fc81d902ea193c30e82b50186026c038833d1a5501c60fc8d3302ea0764327861d056a030c00a8397013601046af824306e6072c57c816f09820c34038819883ab038444b4199916e03a444b80e1049e08fc090c52512ae14bc4b140e9847e03bc07189e10a662772038c1f903b2357c327861d056a05d4061809b00820d0c13d827d04d234cc121801505b60f7c1cb83730caa072c57c84c103aa0fec58888b7101201c407481990772225a038c23f01de038c4ed89e9136a277409080710b89049e6998126884f33a469984e887df10a45b083fb0abd0e7663d85aa81af186c00a80d70a3a0d941ce8aa703a21bc44fe82c114590cee5cb851f02f507e65598041053230a401880c3013607e41864003800616920dac5530b4903ee58982b880830104559408b896e13040134041811603ec19d804081f703ec19080a301f703ec0da8077011508661c98af5157103ee07d8321043108ee55c84e703a2134a10cc23b01f613041f882b1001107262fc83e681f706d4045862b02e605dc2da80fb0b06307c0e480510a8208620e4c50101222ae43a0842681f7022c2da817702e608ec0e481b50c5615dc56e84c106822bdc30e8c1f056a030c00a809b06f20f9c0288513082e0c34200874107de03ec070888b093622321f7c1ad0f590f9e2808b0e847706d404584b7096615f427f822f014507260da808b04fa09dc2fd84c103920fbc00441c9896e12cc27f8b86836b06d426087ea836b022c60a82b118120fc208dc5fd09f901d60e481b5128a255c4aa8963122224bc4a8895b06960f9c297823b023601d2292c5311099148e159829b024d146e0188b8a840725a44b7896b12ea244c1dd81c38a6e223a026c9551222257c4ad8957125e2544101804c835b070c0d681b312e1070e4ae81c3142d092e12582c1057a27c2125cc45143508fe11f824a8117022c45c44ad895a0de2285c75315f60d02282c2b3057218743108025078113ee50880df13fd13de06482b889db130415b44dd80ce050a26cc4fd083e16e2045c08b1565092603582490d8d022e045842d96da325a045c08b098205e425b842d056e137407b44c1888e0a5c24044bd8a32157c6b28364890b05ec143801702b201a463086c687ef0fdc0df442d956613742164369852e19041b4442d8116161a1c0c547179e0062145c62b0909022e26c849f01162874674864f0c3a0acc0ce828b05cf0bc43d6428b8c9e187415982b50062142a111c223098206d42764223839206cc1118a330b16289a122c4bd044b140c1a3408b81162aca0e8c1d1115d022e26c862b09ee18e405181770116086629d8183878230a2051c29907e1022e26c84f7014630a431c8add09660d1c27f817701860d04216874f0c56307c17382f90432022c3d684fb0366070c07189ea814713dc31c8add096613640c180a30686023c27f8bbf043a307a051c4d909ee060c31c833d014602341c083f101ae0ac43f540a3867a) (ReplayFast.packedGroup 6 0x1342c18d1b0d990136315804d186d01ce3158001001e00ec17985ad0ff230dc0158447009a0e14039805d15ba02fc55381d11a36010c19d8ab9075101ce3158c37089e30a2026c27718121cfc04181968077003c000803b00e6013404b80db03050136000803b00e6025c007862b0b6230fc0268100812f193c32a861d08a20ad2039c03b000203e4223800f012e03dc039838501c213142f6835d054e055a070c4b900e101ce31585b1187e013403940978076003c00080f9088e047c32786551066109430e82b5017e113c04b83850922016c44b83a901c100ee0008587007616020c1c0f70bde090c038410181ee01c207cc001001e00ac2c3806301f2346c624408b8972022a07cc29700c62bac00780010c5616c40b88c3f009a022c28b837106fd00ae575862b15d218f42278449155a025c232400f801e2aca011c5f1107d003e000800f0c56008c015810102ea05bc13e843107ca03e406081e50afa15e40c18633056219141ab4183800203e4092c4511851030613e8d8f02de18ac12882990276030207cc00f0002008c0808d8f04fa05d419287f9182a00ac0b783e50862131431585ed187a0ac425884f90a0603040f285f10af219143df8625179e148420440c1839e0494382860681130b54163402b80460004007802b15d6022407c8451018220a40c18c48818316cc06040f9801e00ac00080f9187a186c07fc32700bd03e60118d910002003c258802300562bac044825f016e018c262862b0fa60e1468d83690b060ebc07c80ff05e203541da40ff81da03540a740f982360892011c02b01f200040078023030a131407f84a105f903fe01a81850c56142c5eb817b08960564547811f155a0c0c32287ab01fe0bc207cc00100462bac05b802b001e00d4262819902de307c07c85b883330004015800f00460614574807d15d61f4c07b83690bae1d3c2778a0301c6264a0c2c4c508b60bf2011c001001e008c61e861b15ba048461e861b0c3e13142f682b1017e18ac0c2815314cd008e0008023001e12c4090418383f6019c03587be82430c0c45f40eb800a08fa011c0eb0002003c26285ed005602240908022822b2bdc1cf402389621314315818300462aac1ea81148047068c2758d9306d200142eb84ef14b2293c52389c313260eec1f1802319a9060e275838501ee1f4c1b48c1f072e175c2dc83b309de29645278a47138628cc4c983e3004606cc66a41218056003c3158503068e0d0c12384d881d70004007802b098a12c42f68449056202dc05f862b0b0e15fc0b781d9064a0f941eb8341070219741b285b907460b6a044caf915f901f62c3857f039e0da2007c00f1565014e0298afc801f0004075800f09720bcc0808c1504fa137455c8ac5086201f430386090cb6115c2f082b1011101f6000810102de05d407583e500fa0d64218800f0c5615e409081558c8a1eda090c101039e03ac60a8d8f001e12e40d8802b159609f42f18331057608ea080c02b05bd039627181d1149a262c52e8a2d036604d203ec00f0056000425c805d0562082203dc5f900f5003e0758adb001e15f46c08412801f03ac56d85e300560004007865515ba2ba430d861d088e06741c2807d056a0e5c05f837700b6346c6198455154e0ebc08081d101ca0ed2080c62b00f717fc1f38346801f03ac56d802b000218ac007864f19d218740ce807d056a02fc228844f00b619741c28d1b020201ec1a38341082a181a03dcadb0c9e01f42f180ed00f501d603a87a501d308fc074812080eb01d411f414f829e088c1da414f81c2224203dc397154e0ebc0e8807b0f5904062fe834715722b12007c02b00021934315800f02f602fc61440e580f617dc20b873f068d01ee03d895f01ca25fc0e1899080f706cc5118a1f145628945188a13069601ec1f0400f801e2ab42248bd681d703ac080814f000a15fc038414f820203ac32a8add0c3a1272080c43d097203ac2c08ce9107a0b943d640eb820210e4075814b117d04b61c6806c820303ac0a580f70b0e01c207fc58702f62d9400b8249090903ae01584b91a660b7a06dc03508a22f5a015cab30002036c01585b50ff100ae00080db00561c7c3158581187e08741a08af705cd036e01580010e3e02442c0808b09720134674821d033a0b9a048c2770b6a30240a18091082e181204ac4ef14bd022e32a808183d601c60d881d109c6296a026c4b90c9e2e1c020c61d020100ae000802b1556010402682770b6a30246a583cb01fe04fc38c8604809b05dc0b883e5002a18ac1aa8a67187a12c41eb871f08ea30fc226821d0682142c102825509790106015800102e205dc1f28355009a09dc020404d800205c40bb83e506aa299c026812d075a2ae41a3404184ca05c40bb8a6715561c7c0208aeb056a33fc55d81bb075d0106132821d07ae2aac38f862b1aca0104547855b0abe19043a940418972113c5c3402b82ee05c4000862b008200ac2da8c091a96299c03b87f90b6a137455c814317e20244113860506020daa015c04102ee05c4000871f005601c42db8341068e1f8c1bb8a67089a0d4c28580810116052c2c3855f034e09540a7822c811712c42288587042d0206020802b00e2000438f81770b6e1f8c0b88a67089a142c026814b0b0e0b9a038c0010c5630fc000871f009a052c2c380f71852)))) (q (q (ReplayFast.packedGroup 6 0x2f3c05484c281b72c2439180d281af2acc1a38c2915722b1431580d70e3e05bc06d8c370041036e614865b01b6114c1b940db868e2ae4562860518522acc01880d70e3e2c2414c84dd17e203c4061809b01b503c66148ab316120a6405b80fd01b70c340af81d481af03542da85ad05bd03565598c290062000431586090c0a160c29d863f05860f0203ec4c9177601f469c40998a1a141c0498bbb07f210a204bc45106e9022e0358069050d021e5dd842481032094286407d89be2b5203bc53d08d901ce31f80c3013a0f0404c853d092501c628b805c806b0dcc01a405d8d920ccc00c405b8b66307c1e686090e161812016cc37077d00ae18187aa80132db407d40018002002421682b88003002400080b916262ca4191803c80130004015802d0012016c25984cf0f6a0be4058405b88b608ca004c00100b6002434a84c9027a0ae414687028013000405c80b5005a00ac02d84b106e6306c34a8247099204f4004862b15660ac410d81130cba08742dc855300e2193c50e861b060a01740398325170201b41d3836480e709141f4828680e31a54258864d03b21a54264865d0c4a08741c2843e80b7000401580418ede12ca016c02b000218ac25c813d09921a5425b80bd0466045c019820d08b6087a015c0010056056c56e861d056a02f40978ae9088e048c0a58655001216040ec8347021a00b43da8040805b00ac56e8655024600240a5858103b20d1c30e82b500020434315865d02162ba45c08173039e056c05e812f0156111c01684250b72035c55581d480ab1d3c15b402b8c560004015815b02b900ae0158001005b00b41b98829017a08f417184568083175c277898f01c6280201dc98d01de284201ac303006900ae000815b000200ac315815c80570004004802b027a05340a883f90e4e10a2015c001040205e4004802b006a0c0c0878070806b109413c402b801210943158001006a19742c3857f03460dec223841100222acc0e781d902e60d1c1a085b9027209cc02b803b06060a2c01584da80770e3416d4035800208040bc80090002132421281d109c6294c0158303021e2f0c03e8070805722ec44a840d115900260048001005600d401d821106e500ee016809717fe116c2be88430bdd00d600084b70972116c383862b17fe27342f7402b8012000401a803b017a08f401584568077002411c8372806b0024000802d899a133c1b940098002002401a803b005a2b6c1198c4d101a34e4259402d9556000425b84b9017a09040b6813d031a08d4381802d03fe0e4a01dc0350c56002461b800100762b6c11984b3027a1c1c34a8c1b18120a041368489088e067c08d8509154636141ff8c1f00f20a645598c29159a0c142fd8107029d00ee3158c37000212dc25c818f017a090440f813d0e0608d430d861f086e00b404382f3183e2d942848057043e008c30780f1068900d63158009186e00040ad822f018d002600084cd099212cc00084c9099e196c00483dd0012013432a80350002133426484cf0c5602040468385087e00ec03180548077138c097807103a2290c4c582c5014a06dc5164009800200ec60a810d001100ee01d800995d6111c004403b806a000426484cf099a196c31580b50172043462583471812091c14085f70bfe0e1468d817b087e06d455683af0076151c1cb403b89c6102403640359786000415c8447021a009a015c437006a0bcc1bb40218532003e61d84408003000400784a7093e09ec0f8400f80020cc4315800f007600842f185ad186e0bcc60a827d0ff22acc55c8ac509c205cc0ba816f0c12362421883e50afa15e40e78c7b002a147425c81b101aa002415884530c4a0d94322815f03a20aec2694021956600ec015800100e605bc045807703ca0594019805b0082003c315843107ca14741b780db09d20a6438285ab03d20c0c3f0889500421dfa07cc0f501ce24e2070c2b701ea039c4a040db802a18ac14b80db11f1022e019835507c901de01d827b039605bc0398033008200ac00780010c5601dc1f2801506a6022c14c864511f1022e139855e80ef00ec0e5807680e72acc015803b001e00040ba816f00e6022c27481e515d602dc14b862b0862154c31280db85960d02045c03b005601cc0208851024101ce01d816f02ea003c000826904f6022c03983e4811700ec13d8269039605bc0ba8041001e0004315807708620f9428e81550a3a04b41b2407799ba0c9c168405b82e607d2020c02b007600043dd811f0c9e33a40b78447084e1d4c55381d1107a010c19e82be80572acc020803b02e600ac03e816506ce159c181877f042a1f82015c041000200ac15c8451024500ae02080330076000400788331a66058c0d18173039e0764015805b068e111c0928add0c3a0ad42298b87030e0c342ca883d05160cd426389390302250a020cab3008201f4090404180822aca039c3a700d90176555839c808300040078833007634cc0d1817302ea05bc0e781d90056016c5338347088e0f9428e8041187a2b7426e8ab9154e177c1cc883d03a20a2c263893e808318ac32687b680772acc00780010c5600ec61b804108a630a2026c0771811010601d8001001e16b43fc862b186e013402084b9011601742e586cd017e1d9c68d40418c9e010432a404d8076000400785ad0ff201cc25c805d017e) (q (ReplayFast.packedGroup 6 0x187431182b9068e148c584801d80ee224a009c0010c5612ac250800b8956131404c4007800e0074005823915b6004c13b8c090e82020c0cb80908027000431d865118ca028a005c007000200a431d864f003a1604009828302e616dc6bc822b0015004e00080070c76193c0148581000218ec32786510c560a646148ab306421204009817503b202741e083470a3a2ae437b40298002001c31d864f0ca230ac00e862b009a0a6415a82b30196004c0bb805d00e201cc28c8aa900520d1c238803316cd013669986510145001e00e8001000e2bac031804f1822014402682f300b6160a028c0071786013c0b88c110002190c14b806315d618ac028809d00b61204053405b8c86023404b4051800e2f0c0278c11003a0004321829715d618ac21a84cb196602dc1eb805108e2042a029c51d0c3e154c25d83a0809f001c000864301fd00ae14b83f080430a5c60a8579032a041a003c00700560d1c00e8239009e016c0108c350e821084019c08307a900866148001003a001c0158347004212ec5848033006218fc315806515420f02019c3470566019405d402b800e013c00e827d04ee00ac61a805305720ad457c803300f60f52029c02b000e09dc13e801d009e008428a8053006201d403dc38514fd01d661a84ad07a9014e015804f00020084029402b800e013c000839115a9001e0278021000e00ac03a82b90142161403d407581da161403d8074805730a4000804f000e008455982b1006201dc315807f02e2027425d82eb015206b4015407f8b0e2d9402c40778c5601dc01882b102de017429e855103c901de0f3854b03bd001e614801d0042013c1fb8007186a01d457c803116720f5203ac00100a70acc311861d0191001e0278021003a0004315863f072206fc06b8ab315f200c4158807f02e201c45d18006809f008400e8001009e014c03a40658b662cac540860480a7008400080650042013c00e807704ee014c03fc2b107e101de000827d00eb01942d980751656184c2724065881e0ad2014caf900520f52029c001081e0aca027c021009e014c002857f09760bac24082b680a7103c000404f8002008402982b5056600c4009804e80a7000431f8350809f18fc04e84bb0251008600e8001099608e4010807701f630d4032804f056a00cc333404f800203ec61a84cb047218ac05f80b7009e0e5400c81710921013e265836f070a0e2c02983db009e01fa032c4cb00020ae415980bf006601941c5848300a70f4c1ea85b70b5e014a07dc38f07ae01940d24077804200742658239000210d431584a108b611dc67c80b700ee03ec0b382b1179d03ee159829b0afe13a4134810080ef0e3c07d402180420222028caad0a3623e431281670b6e0d8c1e94021803a132c11c80010942116c67c80b701ae2acc0b9816f06fa15fc274826904f62be40108a9101a62c441c186190df900861ea83a500410076000862b00ee2f0c5758063052e190c00e865119d20f0424082d7039e14fc08a401d800201dc321829700c62bac5e1862b003a2f3c028811309ea12ec1e084811541044e000807717862bac031801d00a2190c046c2970c560f04240847c80a30a5c321862b179e10d405b8166803b01dc0318aeb0002025c0288077003a2f0c000808d0c8618ac21a8aad0b0a044c26e81430336023c173411397860004321829702170c9c1698c8d067d0236000807700c62bac04b829707ae32ca00ec07700a20ef4002857f00c62bac000809700a2109403b8aeb178630446ab8297000232cc05b808d157213742ef81a300c6000422f82070aa60d2427789c3149e296400e8992820f1da4169408d80ee2f0c04681cb068d023603b82970002190c19382d280ef014400081210c76193c04681070b020004615863b0c9e18ac14c8076820f04840468ab3000218ec327862b1a6607641a38ab9072a0a645e7408d8242000431d864f0ca20144212862b1566041c085834706822ae426e814301b62fc4614803106ea0f040618bdd002a02342c0875b07560752085c0010ca20a6461480310186026c0ee808c820f2acc09080010c76193c0ec816f02ea0d1c55c80db1852027437240c98976032400884f516121232080c2b303c60a6c0d040fb87ae069414e829b079103b607680a181420ae2076c523056205bc2bf814903c9035e0678000814305bc043c57f09d101ee0ce805985e200aa028c059000218ec632865100a209dc05140519852016456d80010c7631941a384dd15722fc4327862b00f6194414c83410c560acc1f88031012216d4028822707820c1442b40598002028413e827700b22f0c5758297010e0fc204bc2970c5612ec19c40878c8618ac21a851a80eb2c2425d848a80b30164050827704fa028a02cc0870142000413b827d0c5610d424780d715722acc14c8c2900622c24161851b0c3201641c583e51876055a02cc05900ea025c204848b089e03b204bc407187631e4693407580620ffc200848b012e346c2c18074806700cc25f40d795aa0282043c0a1050218ac043800118522c2406b844f0975035e5c883cf091502861a380d7097618ac14c8c291566113c1178c3707d5007600e80a081af0d041a38ab909ba000431580d717862bac03182970c8603c454c80d1059210d4415816706be1ae2078c64305ae054c0f7809d19a6) (ReplayFast.packedGroup 6 0x6c0a4801d0c8a15f4301802903ae03a4008804280370d6c2bc80610442100c2af84b5158a0734013400b801a0a643948ab302de30a43b78001003600740208035029200e42718b090612040c097800a806b007400682990ede01042c684970e52031c20880151a1a00d2020c01d0082003201cc29317a2044200ec62b053200342088729018e1474000803f04b1006e00682990e52031c20880151a1a14746148b0906922acc0ba816f0ede000431581a303b6073c00d8039007e12cc097801d0526015c026839900890136035832e808b138c07281d1137e29345168a5d03a6262a01fc43b1971007658483090206009a00ac00d08220a6439480c70a3a2acc0ba816f0ede0004315801b002a007401c8045000600fa01cc58d00ba12ca00ec00d000218ac5a2815d001a1dbc00d801515660dcc2bd8045039e076420882990e52031c28e8c2916120004184830703e6040c0c5840500721bf400e404580ce01a42ef40398c5608cc259804505660ad40ba80b5009a00e4208404d8aa6175a022c6230c420d94208403f807e094c1e1403f8bbe0f1c215403d9a66006a00ec12f0039004600888f480770c543b240398c7605a2017c57f000a051c2eb8a46805706a4591400b89f6002c012ca0f01be27f200cc31b06261dea00bc133026221f2006c001001a000c01c803b002e13dc0ed8024801b003400081a305322acc614872902de05d400d8d330076202c00c8add0c360a640a48c29161213141ae8455069205fc1a9802f004e050406c85df065e0a2c19a803d01f2039c0158943057a04d201ec24b131e04d44be403b801a006c14c8c29156605d400084b1003100ce0f28193029100c625782588057039c07a8934804b195412c4023800a15fc11f400d8e3e0032010c02101de037c49a402193be038c4a340198042030a00ac57d1abd00365598001003605d400b816f001a00541e88019056a008604d8822802b00040ba8015018604740ed8d5e801b0034069401d84960ca4418401b8002096200bc001156605bc0ba83e5002a0a6407e88228017002c02240139a8a327c46c400b801615a4008c4d511d1002e2b488f4800f23f426a88f280071de401e8025057100060018001007e00241a3400380020ae4589834700022f2c15c40018002001c005800318360cac34a815b052e2f0c315820d00fa08740098411064a18bc036851d09be136469c4003800e002c5758003002208dc11740118006002c57580010c860a5c0318bc30c5600446158c6516ca146c23782d68023002c00086430006017c0318297000e0abc3158ba315d62f0c17584bb0022005c5b2851b05ae0a7c0f5803b145e2634522810d036608e4052401780160cac0008643052e018c5758bc30c56305413e802102de041c0e380f08023000400586430006001c575829700c62f0c315801102f62d9428d858302b20b5c23f80230616307c2fb82608023159c003800b055e0bac0018bc302ca2bac60a810d04720d3a001c00b00c60a5c0008007055e18ac5e1800302e2304457580b5002e07b4279851d0b0233a400840038016018c14b80010c86001c157862b17462bac05a8bc3003a0bd428d8b651a360cac30f82d7084611fc57482eb003603dc5178701131a291400881b3014a16bc001401d80160a5c00080070c561044317851d085d00462eb82eb0976006c00280948017001c000800b0d2a18ac10680110026087455940138c561a5403e8c1b048e056c1438093010a34e4381846b08e6146c5594011800e002c34a8c1b048e00045fc8411064a005421d806d01a6137c1c58d390926107c588861906e61bf2005c007001600441178c09021a30a2008c00700020074005862b19da005c0098015002210ec2c082990c91007600580070002005c00a801105321dbc614871f003612ec07b8b0901c1005e205817102ee0972009c007000210440b9872904de098c00b801508762ffc30e80128017001c005801d068e00a661480c7021a0a1200ec00b000e00043158299056a0acc05a80bd0172031c2a9801d05d612ec0ae8034803b02e4315863b068e189408181570139006e31585870afe0ccc2084013824e077c18c854b0afd002e559800b02ca001c000862b002602246158ced092a159c0ae834e802700040ec8ced0241002e3b780078026099c00080130c860a5c003800b067a007402f81ab05f2006a005c013000e0004315800b003b190c14b806315d62f0c31583c109020b5c0e58c8d052a00ac26f8274801712ac26281ab00160c4432e4013800e0004257862b002600741a38029006216d428080d48063001c315801300f22acc01480010bde06ac0514029800e00741a3813f00260d043158001005205cc0b7817505320ad404e80c10222072416d84df02560c842d6806f1b1100760038013000209f413b8ad509be04ac0514013800e00042578ab3002605cc285858700b2001c559801302ee18ac109821d187e30a415884610185004e614800700262acc000801d0a1612bc2c38058803b00c41a380db000212bc0b7809d010e18fc00e401398522acc00380010562004c019833d07e212ac26283b68067004c0458343011e1efa009c007156600cc19e801303b20ac400084af0902033c075403384d2001c1928031000201b426f812b0186026c69540298566))) (q (ReplayFast.packedGroup 6 0x2c2088299007e1ca400d400b8062000c0058007001218ec019400b800e1944004c0070012000c14b8aeb178602d400b4009800600b4006800b00110036003863d0071002e003800315d212c401d4009800e18f4259803d003e194a003c0090c560a640018c11178605bc0ba800703da002c0fe85530161002e0018bc302de0a645758c11001e000c5e1817502de18ac14c800703da2bac0b280ab1822002400680010b5e00642a9851d00520c3c06881af0396073c18681e90b422b4c005839b0c0d002e00a88010d0a195c33186f90d5a1c5410780470016241417580128017107c1ec4007801218ac00580cd000630445e1816f15d60a64007800b001209c400c84970002003414c8481028a12d427180070049002e0018c11001218ac1488003178605bc5758c110532003c001800d18222f0c0ba816515d60a64004800100320054055830f061a07a4400802114da002c10540098c56002414c8ab318521044394816f02ea02d40088003002e12bc1c3401b8a3a031a008c009156605d40b782990e5210443b7800d0c56000c00d81ed0a3a009c008401b8006003414c87291566002461480b5015605943b780010c5600740be8acd018e008c084801b065a04ec21982a2803b00243b78ab3001a0a643948c2901560594000801b0b5a0aac25a849709c6001c06283731485006e00d801d01660a941c483130946198a00ec021062600743ff40219926198c46c84a311bd005e31e864f039e2422008c373018a00ba004cc2905321ca4559817502de0594000862b08ba003c0048003005207b432181cb0a1e2b4c28e83e5002212bc63282a1084a198c38a801701e614a200bc1450efa00aa008c00305320024559816f0e5230a400781750c5607b428e83e5015605940068001002d00265598009185205bc0ba82990e52003c00880350005004605b8a670aa602b4001400995660a643948c29015605940068001002e002400682990e52000461480ab098a113c0a281b109c6001c0084009853230a455987290156059400680010012005e06280150041002600682990e52000461480ab002e00343158299156605d40b78a670e5230a400780b70aa60f9422e8165000230dc002804106ce1154607800880830054558403d80060a5c24082d6807700d45e14039852e02dc4848469006100d631e8033852e120423482d6802f001c2718145097206c4008c011002e283a018cbc3000500b6575800280431a1433186f90e2a14a43058511088a236200dc01b110d004600a80110fa900763f387fb03721fba00dc20b110221940dc886e80231dec43280110095003638f8439003a006c14b800d156630a40b78021001e009e3218601065a0a5c5598c29159a026c315817d018e042409d8081195e2cc426f82d704fe073c0164021803600345598c29052e05bc01082af001d0086006801b052e2acc6148acd01360074323802102fa031c0848023065a04ec21980488043006c0068297063d007e0e78bc2801b00840ba816f003a16b400d810f052e191c000862b003e00a400682af14ce30a41ae87f90a3a051425284b900620b3401381db09f500c61688308804f1d3c013400d8c8e006c010801f005205e461480ab031205940878001001900a60ba816f052e18ac32181ed05ae1474068837c803f00840ba816f003a16b400d810f052e000431581cf039a007c1578a670ff20f940a2851d0c4a0b3c11f401f8c5600840ba801b052e05bc01481ed039e072c00e86470aa62bac315829703da14742d6801f109e014a014c021039a073c00d810f0c8e2bac0bc84b700a9007621c802102ea05bc0b2801d0002006c01482af0542043c533803106ce2ac2018c495187a2c8c28884a903c100a621c801d0036043c0008ab302ca0414591851105f6106a00fc09f0741007621c801b003e0abc087829700022acc614816502de05d405b800f0aa632cc0c4801c80470a5c1f9819105b100865e1801a803f006c14b82b3003e06541b08d8c803f006c14b801f056605bc0b28aeb017202ac05a80010c560124087855303da0624006c64b0e861c442938c430c161bcc221800c803f006c14b801f032a12046c6401f8002006c0878ab302ca007431684190eaa2bbc37a862d11b602bc3c3401d8c961d0c3888aef0e62351420c4009898a11440048364803700041f640198b5e2bc200bc13702621e0a00ac0190faa006401d4011802e1dea006c7ed003e21aa005c25b05490026627880d07620e62001c0010c56003400584c9001230dc67083fd099218ac61b8ce105322acc135806702de05f40018033171e143424a82a2801300f414c8c29001a2c24000800b062e1ca4315800907fa019c001802305de08a42dc4009853230a40068b090002002c18b84c90c560054008811900120084149804d08520d3200ac00d185202d455981750aa6104401e82990002002c394876f099218ac18e830703ee004400a82ef023200242cc83730036193c215861b051211ec1b2401b801600342648299185200245848001062e009c24a876f156605942b3834e802b30a414c800d1612000418b876f007a15fc00284b702f213ea004c00300121d641f4401180160004018400b801a18ac14c876f156630a4208872902de031c584851d002a343400585ad0b460d6c1d38cb51a1e) (q (ReplayFast.packedGroup 2 0xbdc4304005801a001c00280370006002441780090d2500160068d91001a001c00683bd001e002400180050015003e01b800d8006206c1768860801722d4331871502c2310a004c16b0002135a003c32717f9000e0018009000e0a5c31581951b1a13cc068828e8013001c1bd8002800f18ac0038009095e) (ReplayFast.packedGroup 1 0x400282dd1079000600180011035000e00281bd000a001c00180dd0f25001e1708005000603743cd4005800a002445f4005806e001c00287ac800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24071 : (runProg 6 (evenMask 217) (s24071,get4 s24071 0) p24071).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h36 h46 h54 h63 h64 h76 h79 h93 h94 h100 h109 h114 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u29 := (R u93 Z1447 93)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4509 u36 36) u63 63) u100 100) u127 127)
  have u67 := (R (R (R (R Z4510 u36 36) u63 63) u100 100) u127 127)
  have u5 := (R (R (R (R Z4511 u36 36) u63 63) u100 100) u127 127)
  have u69 := (R (R (R (R Z4512 u36 36) u63 63) u100 100) u127 127)
  have u45 := (R (R (R (R (R Z5686 u36 36) u63 63) u100 100) u109 109) u127 127)
  have u50 := (R (R (R (R (R Z5697 u36 36) u63 63) u100 100) u114 114) u127 127)
  have u58 := (R u62 (R u57 (R u50 Z2970 50) 57) 62)
  have u61 := (R u62 (R u57 (R u45 Z3130 45) 57) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s24071 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5312 u63 63) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1078,Z7289,Z1078,Z1078⟩,(R u71 Z2019 71),(R Z2925 u128 128)⟩,⟨⟨(R u7 Z344 7),Z5645,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1228,Z2232,Z3388⟩,⟨⟨(R Z678 u46 46),(R (R Z5870 u63 63) u127 127),(R Z678 u46 46),(R Z678 u46 46)⟩,(R u93 Z1484 93),Z2495,Z3733⟩,⟨⟨(R Z916 u114 114),Z6868,(R Z916 u114 114),(R Z916 u114 114)⟩,(R (R Z1787 u3 3) u36 36),(R (R Z2715 u100 100) u114 114),(R (R (R (R Z5001 u36 36) u63 63) u100 100) u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5375,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1121,Z7612,Z1121,Z1121⟩,Z2072,(R u121 Z2962 121)⟩,⟨⟨(R u65 Z424 65),(R (R (R (R Z5671 u36 36) u63 63) u100 100) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u121 Z1276 121),(R u12 Z2252 12),Z3517⟩,⟨⟨(R u7 Z716 7),Z6736,(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R Z1577 u29 29) u63 63),(R Z2556 u114 114),Z3805⟩,⟨⟨(R Z969 u67 67),Z6890,(R Z969 u67 67),(R Z969 u67 67)⟩,(R Z1894 u5 5),Z2764,(R (R Z5127 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u100 100),(R (R Z5463 u63 63) u127 127),(R (R (R Z191 u67 67) u76 76) u100 100),(R (R (R Z191 u67 67) u76 76) u100 100)⟩,⟨(R u7 Z1149 7),Z7808,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R (R Z2157 u46 46) u58 58),(R u121 Z3059 121)⟩,⟨⟨(R Z487 u76 76),(R (R Z5724 u63 63) u127 127),(R Z487 u76 76),(R Z487 u76 76)⟩,(R u28 Z1349 28),(R (R (R u45 Z2318 45) u46 46) u61 61),Z3610⟩,⟨⟨(R (R Z805 u76 76) u79 79),Z6762,(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,(R (R (R Z1654 u92 92) u94 94) u128 128),Z2644,Z3854⟩,⟨⟨Z986,Z6968,Z986,Z986⟩,(R (R Z1949 u46 46) u54 54),(R Z2847 u63 63),(R (R Z5207 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R (R (R Z5597 u36 36) u63 63) u100 100) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,Z1207,Z2194,Z3318⟩,⟨⟨(R u12 Z553 12),(R (R Z5787 u63 63) u127 127),(R u12 Z553 12),(R u12 Z553 12)⟩,(R u28 (R u12 Z1400 12) 28),(R (R Z2449 u79 79) u109 109),Z3671⟩,⟨⟨(R u65 Z854 65),Z6816,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u65 Z1703 65),Z2663,Z4932⟩,⟨⟨(R Z1018 u92 92),Z7195,(R Z1018 u92 92),(R Z1018 u92 92)⟩,(R u7 Z1981 7),(R Z2877 u127 127),(R (R Z5256 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5342,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1087,Z7443,Z1087,Z1087⟩,Z2024,(R Z2930 u128 128)⟩,⟨⟨(R u71 Z365 71),(R (R Z5652 u63 63) u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1232,Z2236,Z3427⟩,⟨⟨Z685,Z6114,Z685,Z685⟩,(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z2504 u128 128),Z3754⟩,⟨⟨(R Z941 u3 3),Z6874,(R Z941 u3 3),(R Z941 u3 3)⟩,(R Z1791 u3 3),Z2719,(R (R Z5056 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5389 u63 63) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1127 u94 94),Z7622,(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R Z2079 u100 100),(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z436,(R (R (R (R Z5679 u36 36) u63 63) u100 100) u127 127),Z436,Z436⟩,Z1288,(R u12 Z2261 12),Z3525⟩,⟨⟨(R u7 Z723 7),Z6744,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u93 Z1581 93),(R (R (R u50 Z2585 50) u54 54) u58 58),Z3820⟩,⟨⟨Z973,Z6895,Z973,Z973⟩,(R (R Z1919 u69 69) u109 109),(R Z2770 u125 125),(R (R Z5135 u36 36) u100 100)⟩⟩,⟨⟨⟨Z265,(R (R Z5493 u63 63) u127 127),Z265,Z265⟩,⟨(R u71 Z1165 71),Z7821,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2166,(R u28 Z3091 28)⟩,⟨⟨(R Z492 u76 76),(R (R Z5751 u63 63) u127 127),(R Z492 u76 76),(R Z492 u76 76)⟩,Z1384,(R u126 Z2390 126),Z3619⟩,⟨⟨(R (R Z809 u76 76) u79 79),Z6785,(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,Z1659,Z2648,Z3863⟩,⟨⟨(R u28 Z990 28),Z7046,(R u28 Z990 28),(R u28 Z990 28)⟩,Z1955,(R Z2851 u63 63),(R (R Z5235 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z5610,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1213,Z2212,Z3328⟩,⟨⟨(R u28 (R u12 Z558 12) 28),(R (R Z5810 u63 63) u127 127),(R u28 (R u12 Z558 12) 28),(R u28 (R u12 Z558 12) 28)⟩,(R u28 (R u12 Z1404 12) 28),(R (R (R Z2453 u79 79) u109 109) u127 127),Z3690⟩,⟨⟨(R u50 Z879 50),Z6831,(R u50 Z879 50),(R u50 Z879 50)⟩,(R u50 Z1729 50),(R u50 Z2667 50),(R (R Z4940 u36 36) u100 100)⟩,⟨⟨Z1023,Z7201,Z1023,Z1023⟩,(R u7 Z1990 7),Z2888,(R (R Z5267 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5353 u36 36) u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1102 u54 54),Z7484,(R Z1102 u54 54),(R Z1102 u54 54)⟩,(R Z2053 u36 36),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u71 Z369 71),(R (R Z5659 u36 36) u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u57 Z1239 57),Z2240,Z3489⟩,⟨⟨(R Z701 u94 94),Z6718,(R Z701 u94 94),(R Z701 u94 94)⟩,(R u62 Z1513 62),(R u57 (R u50 Z2509 50) 57),Z3776⟩,⟨⟨Z948,Z6882,Z948,Z948⟩,Z1808,(R (R Z2744 u54 54) u61 61),(R (R Z5087 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5431 u36 36) u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1135 7),Z7631,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u57 (R u45 Z2089 45) 57),(R u57 Z3022 57)⟩,⟨⟨(R u12 Z456 12),(R (R Z5698 u36 36) u100 100),(R u12 Z456 12),(R u12 Z456 12)⟩,Z1322,Z2280,Z3546⟩,⟨⟨(R u12 Z770 12),Z6752,(R u12 Z770 12),(R u12 Z770 12)⟩,Z1606,Z2620,Z3824⟩,⟨⟨Z977,Z6899,Z977,Z977⟩,(R (R Z1923 u69 69) u109 109),(R u126 Z2807 126),Z5153⟩⟩,⟨⟨⟨Z293,(R (R Z5507 u63 63) u127 127),Z293,Z293⟩,⟨(R u71 Z1172 71),Z7842,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2177,(R (R Z3120 u92 92) u128 128)⟩,⟨⟨Z535,Z5759,Z535,Z535⟩,(R Z1388 u92 92),(R Z2396 u109 109),Z3644⟩,⟨⟨(R u1 Z823 1),Z6806,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u1 Z1675 1),Z2655,Z3874⟩,⟨⟨Z1002,Z7087,Z1002,Z1002⟩,Z1966,Z2858,Z5243⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z5616 u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1220,Z2220,Z3352⟩,⟨⟨(R u12 Z564 12),(R (R Z5815 u63 63) u127 127),(R u12 Z564 12),(R u12 Z564 12)⟩,(R u28 (R u12 Z1408 12) 28),Z2472,Z3707⟩,⟨⟨Z895,Z6835,Z895,Z895⟩,Z1756,(R u50 Z2679 50),(R (R Z4979 u36 36) u100 100)⟩,⟨⟨(R (R Z1049 u5 5) u29 29),Z7261,(R (R Z1049 u5 5) u29 29),(R (R Z1049 u5 5) u29 29)⟩,(R u7 Z1996 7),Z2905,(R (R Z5276 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5361 u36 36) u100 100),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1109,Z7586,Z1109,Z1109⟩,Z2059,(R u121 Z2955 121)⟩,⟨⟨(R u65 Z415 65),(R (R Z5663 u36 36) u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u121 (R u93 Z1268 93) 121),Z2245,Z3501⟩,⟨⟨(R u7 Z707 7),Z6726,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u62 Z1519 62),(R u121 Z2547 121),Z3795⟩,⟨⟨(R Z964 u67 67),Z6886,(R Z964 u67 67),(R Z964 u67 67)⟩,(R (R Z1816 u67 67) u100 100),Z2755,Z5100⟩⟩,⟨⟨⟨Z179,(R (R Z5450 u36 36) u100 100),Z179,Z179⟩,⟨(R u7 Z1143 7),Z7723,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u121 Z2119 121),(R u121 Z3046 121)⟩,⟨⟨Z483,(R (R (R (R Z5704 u36 36) u63 63) u100 100) u127 127),Z483,Z483⟩,(R (R Z1340 u92 92) u94 94),(R (R Z2293 u76 76) u100 100),Z3566⟩,⟨⟨Z798,Z6757,Z798,Z798⟩,(R u28 Z1623 28),Z2633,Z3830⟩,⟨⟨(R u28 Z981 28),Z6911,(R u28 Z981 28),(R u28 Z981 28)⟩,Z1931,(R Z2821 u114 114),(R (R Z5192 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z297 u69 69),(R (R Z5591 u36 36) u100 100),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1193,Z7848,Z1193,Z1193⟩,Z2186,(R u126 Z3204 126)⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u79 79),Z5781,(R (R (R Z544 u67 67) u76 76) u79 79),(R (R (R Z544 u67 67) u76 76) u79 79)⟩,(R Z1392 u92 92),(R u45 Z2405 45),Z3651⟩,⟨⟨(R u65 Z847 65),Z6812,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u65 Z1695 65),Z2659,Z3878⟩,⟨⟨Z1009,Z7158,Z1009,Z1009⟩,Z1974,(R Z2873 u127 127),(R (R Z5248 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 Z340 7),(R (R Z5624 u63 63) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1224,Z2224,Z3373⟩,⟨⟨(R (R Z620 u5 5) u29 29),(R (R Z5849 u63 63) u127 127),(R (R Z620 u5 5) u29 29),(R (R Z620 u5 5) u29 29)⟩,(R u28 Z1412 28),Z2487,Z3713⟩,⟨⟨(R Z912 u114 114),Z6858,(R Z912 u114 114),(R Z912 u114 114)⟩,(R (R Z1762 u100 100) u114 114),Z2699,Z4988⟩,⟨⟨(R u93 Z1067 93),Z7274,(R u93 Z1067 93),(R u93 Z1067 93)⟩,(R u71 Z2012 71),Z2916,(R (R Z5297 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5315 u36 36) u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1079,Z7292,Z1079,Z1079⟩,(R u71 Z2021 71),(R Z2926 u128 128)⟩,⟨⟨(R u71 Z362 71),Z5648,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1229,Z2233,Z3390⟩,⟨⟨Z679,(R (R Z5871 u63 63) u127 127),Z679,Z679⟩,(R u93 Z1485 93),Z2498,Z3735⟩,⟨⟨Z917,Z6869,Z917,Z917⟩,(R (R Z1788 u3 3) u36 36),(R (R Z2716 u100 100) u114 114),Z5040⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5378,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1123 u94 94),Z7615,(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2076,(R u121 Z2963 121)⟩,⟨⟨(R u65 Z427 65),(R (R Z5673 u36 36) u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,(R u121 Z1277 121),Z2254,Z3519⟩,⟨⟨(R u7 Z719 7),Z6737,(R u7 Z719 7),(R u7 Z719 7)⟩,(R Z1578 u63 63),(R u50 Z2576 50),Z3806⟩,⟨⟨Z970,Z6892,Z970,Z970⟩,Z1898,(R Z2766 u125 125),(R (R Z5128 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u100 100),Z5469,(R (R (R Z192 u67 67) u76 76) u100 100),(R (R (R Z192 u67 67) u76 76) u100 100)⟩,⟨(R u71 Z1158 71),Z7812,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R (R Z2159 u46 46) u58 58),(R u121 Z3060 121)⟩,⟨⟨(R Z488 u76 76),(R (R Z5737 u63 63) u127 127),(R Z488 u76 76),(R Z488 u76 76)⟩,Z1358,(R (R (R u45 Z2320 45) u46 46) u61 61),Z3612⟩,⟨⟨(R (R Z806 u76 76) u79 79),Z6763,(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,(R (R (R Z1655 u92 92) u94 94) u128 128),Z2645,Z3859⟩,⟨⟨(R u28 Z987 28),Z7036,(R u28 Z987 28),(R u28 Z987 28)⟩,Z1951,Z2848,(R (R Z5210 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z5601,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1208,Z2198,Z3319⟩,⟨⟨(R u28 (R u12 Z554 12) 28),(R (R Z5788 u63 63) u127 127),(R u28 (R u12 Z554 12) 28),(R u28 (R u12 Z554 12) 28)⟩,(R u28 Z1401 28),(R (R (R Z2450 u79 79) u109 109) u127 127),Z3675⟩,⟨⟨(R u65 Z856 65),Z6817,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u65 Z1704 65),Z2664,Z4934⟩,⟨⟨(R Z1020 u92 92),Z7198,(R Z1020 u92 92),(R Z1020 u92 92)⟩,(R u7 Z1984 7),Z2878,(R (R (R (R Z5257 u36 36) u63 63) u100 100) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z5348,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1093,Z7457,Z1093,Z1093⟩,Z2030,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z366 71),(R (R Z5653 u36 36) u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1233,Z2237,Z3430⟩,⟨⟨Z689,Z6713,Z689,Z689⟩,(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z2505 u128 128),Z3756⟩,⟨⟨(R Z942 u3 3),Z6878,(R Z942 u3 3),(R Z942 u3 3)⟩,Z1802,Z2735,(R (R Z5061 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5402 u63 63) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1128 u94 94),Z7624,(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R Z2081 u100 100),(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z440,(R (R Z5689 u36 36) u100 100),Z440,Z440⟩,(R u28 Z1290 28),Z2269,Z3531⟩,⟨⟨(R u7 Z725 7),Z6748,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1584,(R (R (R u50 Z2586 50) u54 54) u58 58),Z3821⟩,⟨⟨Z974,Z6896,Z974,Z974⟩,(R Z1920 u69 69),(R Z2771 u125 125),(R (R Z5136 u36 36) u100 100)⟩⟩,⟨⟨⟨Z267,Z5503,Z267,Z267⟩,⟨(R u71 Z1167 71),Z7822,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2171,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨(R u12 Z499 12),(R (R Z5752 u63 63) u127 127),(R u12 Z499 12),(R u12 Z499 12)⟩,Z1385,(R u126 Z2391 126),Z3620⟩,⟨⟨Z811,Z6789,Z811,Z811⟩,(R u1 Z1663 1),Z2649,Z3866⟩,⟨⟨Z997,Z7048,Z997,Z997⟩,Z1959,Z2852,Z5237⟩⟩,⟨⟨⟨(R u71 Z332 71),Z5612,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1215,Z2216,Z3331⟩,⟨⟨(R u28 (R u12 Z560 12) 28),Z5812,(R u28 (R u12 Z560 12) 28),(R u28 (R u12 Z560 12) 28)⟩,(R u28 Z1405 28),Z2454,Z3691⟩,⟨⟨(R u50 Z882 50),Z6832,(R u50 Z882 50),(R u50 Z882 50)⟩,(R u50 Z1732 50),(R u50 Z2668 50),Z4942⟩,⟨⟨(R (R Z1044 u5 5) u29 29),Z7216,(R (R Z1044 u5 5) u29 29),(R (R Z1044 u5 5) u29 29)⟩,(R u7 Z1992 7),Z2897,Z5270⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5354 u36 36) u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1103,Z7575,Z1103,Z1103⟩,Z2054,(R u121 Z2949 121)⟩,⟨⟨(R u71 Z370 71),(R (R Z5660 u36 36) u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u57 Z1244 57),Z2241,Z3491⟩,⟨⟨(R Z702 u94 94),Z6720,(R Z702 u94 94),(R Z702 u94 94)⟩,(R u62 Z1515 62),(R u57 (R u50 Z2512 50) 57),Z3778⟩,⟨⟨Z950,Z6883,Z950,Z950⟩,(R (R Z1813 u67 67) u100 100),Z2746,(R (R Z5090 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5444 u36 36) u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1137 7),Z7632,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u57 (R u45 Z2095 45) 57),(R u57 Z3032 57)⟩,⟨⟨Z459,(R (R Z5699 u36 36) u100 100),Z459,Z459⟩,(R (R Z1336 u92 92) u94 94),(R (R Z2290 u76 76) u100 100),Z3547⟩,⟨⟨(R u12 Z771 12),Z6753,(R u12 Z771 12),(R u12 Z771 12)⟩,(R u28 Z1611 28),Z2623,Z3825⟩,⟨⟨(R u28 Z978 28),Z6900,(R u28 Z978 28),(R u28 Z978 28)⟩,Z1924,(R u126 Z2812 126),(R (R Z5156 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z5508 u63 63) u127 127),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u71 Z1174 71),Z7843,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2180,(R Z3121 u92 92)⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),(R (R Z5760 u63 63) u127 127),(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,(R Z1389 u92 92),Z2401,Z3645⟩,⟨⟨(R u65 Z840 65),Z6807,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u65 Z1689 65),Z2656,Z3875⟩,⟨⟨Z1003,Z7088,Z1003,Z1003⟩,Z1971,Z2863,Z5244⟩⟩,⟨⟨⟨(R u7 Z337 7),Z5618,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1221,Z2221,Z3353⟩,⟨⟨(R u28 (R u12 Z565 12) 28),(R (R Z5816 u63 63) u127 127),(R u28 (R u12 Z565 12) 28),(R u28 (R u12 Z565 12) 28)⟩,(R u28 Z1409 28),(R (R Z2475 u46 46) u64 64),Z3708⟩,⟨⟨Z901,Z6837,Z901,Z901⟩,(R (R Z1759 u100 100) u114 114),(R u50 Z2681 50),Z4981⟩,⟨⟨(R u93 Z1051 93),Z7262,(R u93 Z1051 93),(R u93 Z1051 93)⟩,(R u7 Z1997 7),Z2908,Z5278⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R (R Z5362 u36 36) u63 63) u100 100) u127 127),Z35,Z35⟩,⟨Z1114,Z7601,Z1114,Z1114⟩,Z2064,(R u121 Z2956 121)⟩,⟨⟨(R u65 Z418 65),(R (R Z5665 u36 36) u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u121 Z1270 121),(R u12 Z2246 12),Z3503⟩,⟨⟨(R u7 Z710 7),Z6727,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u62 Z1520 62),(R u121 Z2548 121),Z3799⟩,⟨⟨(R Z966 u67 67),Z6887,(R Z966 u67 67),(R Z966 u67 67)⟩,(R Z1817 u67 67),Z2757,(R (R Z5115 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u76 76),(R (R Z5452 u36 36) u100 100),(R (R Z188 u67 67) u76 76),(R (R Z188 u67 67) u76 76)⟩,⟨(R u7 Z1145 7),Z7727,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u121 Z2123 121),(R u121 Z3047 121)⟩,⟨⟨Z484,(R (R Z5705 u36 36) u100 100),Z484,Z484⟩,Z1341,(R (R Z2294 u76 76) u100 100),Z3570⟩,⟨⟨Z799,Z6759,Z799,Z799⟩,(R Z1630 u64 64),Z2640,Z3833⟩,⟨⟨Z982,Z6912,Z982,Z982⟩,Z1937,Z2825,(R (R Z5196 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z5593 u36 36) u100 100),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1197,Z7849,Z1197,Z1197⟩,Z2187,(R u126 Z3207 126)⟩,⟨⟨(R u28 (R u12 Z549 12) 28),(R (R Z5782 u63 63) u127 127),(R u28 (R u12 Z549 12) 28),(R u28 (R u12 Z549 12) 28)⟩,(R u28 Z1395 28),Z2408,Z3661⟩,⟨⟨(R u65 Z849 65),Z6813,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u65 Z1698 65),Z2660,Z3879⟩,⟨⟨Z1012,Z7173,Z1012,Z1012⟩,Z1975,Z2874,(R (R Z5249 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 Z341 7),Z5633,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1225,Z2225,Z3382⟩,⟨⟨(R u93 Z631 93),(R (R Z5851 u63 63) u127 127),(R u93 Z631 93),(R u93 Z631 93)⟩,(R u28 (R u12 Z1413 12) 28),Z2489,Z3715⟩,⟨⟨(R Z913 u114 114),Z6859,(R Z913 u114 114),(R Z913 u114 114)⟩,(R Z1763 u114 114),Z2701,Z4989⟩,⟨⟨(R Z1072 u69 69),Z7278,(R Z1072 u69 69),(R Z1072 u69 69)⟩,(R u71 Z2013 71),Z2917,Z5305⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5326 u63 63) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1081,Z7439,Z1081,Z1081⟩,(R u71 Z2022 71),(R Z2928 u128 128)⟩,⟨⟨(R u71 Z363 71),(R (R Z5649 u63 63) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1230,Z2234,Z3410⟩,⟨⟨Z680,(R (R Z5872 u63 63) u127 127),Z680,Z680⟩,(R u93 Z1487 93),(R Z2501 u128 128),Z3737⟩,⟨⟨(R Z938 u3 3),Z6870,(R Z938 u3 3),(R Z938 u3 3)⟩,(R (R Z1789 u3 3) u36 36),(R Z2717 u100 100),(R (R Z5041 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5380,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1124 u94 94),Z7620,(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R Z2077 u100 100),(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u65 Z428 65),(R (R Z5676 u36 36) u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,(R u121 (R u93 Z1279 93) 121),(R u12 Z2255 12),Z3521⟩,⟨⟨(R u7 Z720 7),Z6740,(R u7 Z720 7),(R u7 Z720 7)⟩,(R (R Z1579 u29 29) u63 63),(R (R (R u50 Z2581 50) u54 54) u58 58),Z3808⟩,⟨⟨Z971,Z6893,Z971,Z971⟩,Z1903,(R Z2767 u125 125),(R (R Z5133 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R (R Z5472 u63 63) u127 127),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R u71 Z1161 71),Z7813,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R (R Z2161 u46 46) u58 58),(R Z3069 u127 127)⟩,⟨⟨(R Z490 u76 76),(R (R Z5746 u63 63) u127 127),(R Z490 u76 76),(R Z490 u76 76)⟩,Z1379,(R u126 Z2386 126),Z3613⟩,⟨⟨(R (R Z807 u76 76) u79 79),Z6780,(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,(R (R Z1656 u94 94) u128 128),Z2646,Z3860⟩,⟨⟨(R u28 Z988 28),Z7038,(R u28 Z988 28),(R u28 Z988 28)⟩,Z1952,(R Z2849 u63 63),Z5218⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z5606,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,Z1210,Z2200,Z3322⟩,⟨⟨(R u12 Z555 12),(R (R Z5801 u63 63) u127 127),(R u12 Z555 12),(R u12 Z555 12)⟩,(R u28 (R u12 Z1402 12) 28),(R (R (R Z2451 u79 79) u109 109) u127 127),Z3677⟩,⟨⟨Z864,Z6818,Z864,Z864⟩,Z1706,Z2665,Z4935⟩,⟨⟨(R Z1021 u92 92),Z7199,(R Z1021 u92 92),(R Z1021 u92 92)⟩,(R u7 Z1986 7),Z2884,Z5261⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5351 u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1098 u54 54),Z7482,(R Z1098 u54 54),(R Z1098 u54 54)⟩,Z2044,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z367 71),(R (R Z5654 u36 36) u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1234,Z2238,Z3443⟩,⟨⟨Z691,Z6714,Z691,Z691⟩,(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z2506 u128 128),Z3759⟩,⟨⟨(R Z943 u3 3),Z6879,(R Z943 u3 3),(R Z943 u3 3)⟩,Z1803,(R (R Z2740 u54 54) u61 61),Z5066⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5414 u63 63) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1129,Z7627,Z1129,Z1129⟩,(R Z2082 u100 100),(R u57 Z3020 57)⟩,⟨⟨Z450,(R (R Z5691 u36 36) u100 100),Z450,Z450⟩,(R u28 Z1299 28),Z2271,Z3534⟩,⟨⟨Z758,Z6749,Z758,Z758⟩,(R u93 Z1590 93),Z2613,Z3822⟩,⟨⟨(R u28 Z975 28),Z6897,(R u28 Z975 28),(R u28 Z975 28)⟩,(R (R Z1921 u69 69) u109 109),(R u126 Z2800 126),(R (R (R (R Z5137 u36 36) u63 63) u100 100) u127 127)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z5504,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u71 Z1169 71),Z7827,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2173,Z3105⟩,⟨⟨(R u12 Z503 12),Z5754,(R u12 Z503 12),(R u12 Z503 12)⟩,Z1386,(R u126 Z2393 126),Z3633⟩,⟨⟨(R u1 Z814 1),Z6790,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u1 Z1666 1),Z2651,Z3868⟩,⟨⟨Z999,Z7049,Z999,Z999⟩,Z1961,Z2854,Z5238⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),Z5613,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79)⟩,Z1217,Z2217,Z3335⟩,⟨⟨(R u28 (R u12 Z562 12) 28),(R (R Z5813 u63 63) u127 127),(R u28 (R u12 Z562 12) 28),(R u28 (R u12 Z562 12) 28)⟩,(R u28 (R u12 Z1406 12) 28),Z2459,Z3694⟩,⟨⟨Z885,Z6833,Z885,Z885⟩,(R Z1734 u36 36),(R u50 Z2670 50),Z4948⟩,⟨⟨(R Z1046 u5 5),Z7223,(R Z1046 u5 5),(R Z1046 u5 5)⟩,(R u7 Z1993 7),(R (R Z2900 u54 54) u64 64),Z5272⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5356 u36 36) u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1106,Z7576,Z1106,Z1106⟩,(R Z2055 u36 36),(R u121 Z2951 121)⟩,⟨⟨Z387,(R (R Z5661 u36 36) u100 100),Z387,Z387⟩,(R u57 Z1245 57),Z2242,Z3498⟩,⟨⟨(R Z703 u94 94),Z6723,(R Z703 u94 94),(R Z703 u94 94)⟩,(R u62 Z1516 62),(R u57 Z2518 57),Z3780⟩,⟨⟨Z952,Z6884,Z952,Z952⟩,(R (R Z1814 u67 67) u100 100),Z2749,Z5098⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5445 u36 36) u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1139 7),Z7682,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u121 Z2112 121),(R u57 Z3033 57)⟩,⟨⟨Z472,(R (R Z5700 u36 36) u100 100),Z472,Z472⟩,(R (R Z1337 u92 92) u94 94),(R Z2291 u76 76),Z3550⟩,⟨⟨Z774,Z6755,Z774,Z774⟩,(R u28 Z1612 28),Z2629,Z3827⟩,⟨⟨(R u28 Z979 28),Z6902,(R u28 Z979 28),(R u28 Z979 28)⟩,Z1925,(R u126 Z2813 126),(R (R Z5189 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R Z5587 u36 36) u100 100),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u71 Z1175 71),Z7844,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2183,(R (R Z3123 u92 92) u128 128)⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u79 79),Z5772,(R (R (R Z541 u67 67) u76 76) u79 79),(R (R (R Z541 u67 67) u76 76) u79 79)⟩,(R Z1390 u92 92),(R u45 Z2402 45),Z3647⟩,⟨⟨(R u65 Z843 65),Z6810,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u65 Z1692 65),Z2657,Z3876⟩,⟨⟨Z1006,Z7090,Z1006,Z1006⟩,Z1972,Z2864,Z5245⟩⟩,⟨⟨⟨(R u7 Z338 7),Z5621,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1222,Z2222,Z3357⟩,⟨⟨(R u28 (R u12 Z566 12) 28),(R (R Z5846 u63 63) u127 127),(R u28 (R u12 Z566 12) 28),(R u28 (R u12 Z566 12) 28)⟩,(R u28 (R u12 Z1410 12) 28),(R (R Z2477 u46 46) u64 64),Z3710⟩,⟨⟨Z904,Z6838,Z904,Z904⟩,(R Z1760 u100 100),(R Z2691 u36 36),Z4986⟩,⟨⟨(R u93 Z1058 93),Z7266,(R u93 Z1058 93),(R u93 Z1058 93)⟩,(R u71 Z2007 71),Z2910,Z5283⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5372 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1115,Z7602,Z1115,Z1115⟩,Z2070,(R u121 Z2957 121)⟩,⟨⟨(R u65 Z421 65),(R (R Z5669 u36 36) u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,(R u121 Z1271 121),Z2248,Z3505⟩,⟨⟨(R u7 Z713 7),Z6731,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1553,(R u121 Z2550 121),Z3801⟩,⟨⟨(R Z967 u67 67),Z6888,(R Z967 u67 67),(R Z967 u67 67)⟩,Z1871,Z2758,Z5122⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u76 76) u100 100),(R (R (R (R Z5453 u36 36) u63 63) u100 100) u127 127),(R (R (R Z189 u67 67) u76 76) u100 100),(R (R (R Z189 u67 67) u76 76) u100 100)⟩,⟨(R u7 Z1146 7),Z7728,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u121 Z2125 121),(R u121 Z3048 121)⟩,⟨⟨Z485,(R (R (R (R Z5706 u36 36) u63 63) u100 100) u127 127),Z485,Z485⟩,(R u28 Z1346 28),(R u45 Z2310 45),Z3583⟩,⟨⟨Z800,Z6760,Z800,Z800⟩,Z1640,Z2642,Z3837⟩,⟨⟨Z983,Z6913,Z983,Z983⟩,(R (R Z1945 u46 46) u54 54),Z2826,Z5198⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z5594 u36 36) u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1203,Z7850,Z1203,Z1203⟩,Z2188,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,⟨⟨(R u12 Z551 12),(R (R Z5785 u63 63) u127 127),(R u12 Z551 12),(R u12 Z551 12)⟩,(R u28 (R u12 Z1397 12) 28),(R Z2426 u63 63),Z3663⟩,⟨⟨(R u65 Z851 65),Z6814,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u65 Z1700 65),Z2661,Z3881⟩,⟨⟨Z1015,Z7189,Z1015,Z1015⟩,Z1976,(R Z2875 u127 127),(R (R Z5251 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 Z342 7),Z5636,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1226,Z2226,Z3385⟩,⟨⟨(R (R (R Z647 u69 69) u79 79) u109 109),(R (R Z5852 u63 63) u127 127),(R (R (R Z647 u69 69) u79 79) u109 109),(R (R (R Z647 u69 69) u79 79) u109 109)⟩,(R u28 (R u12 Z1414 12) 28),Z2491,Z3718⟩,⟨⟨(R Z914 u114 114),Z6865,(R Z914 u114 114),(R Z914 u114 114)⟩,(R (R Z1764 u100 100) u114 114),Z2710,(R (R Z4990 u63 63) u127 127)⟩,⟨⟨Z1076,Z7287,Z1076,Z1076⟩,(R u71 Z2016 71),Z2920,(R (R Z5309 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5340 u36 36) u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1082,Z7440,Z1082,Z1082⟩,(R u71 Z2023 71),(R Z2929 u128 128)⟩,⟨⟨(R u71 Z364 71),Z5650,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1231,Z2235,Z3425⟩,⟨⟨Z683,Z6030,Z683,Z683⟩,(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z2503 u128 128),Z3739⟩,⟨⟨(R Z940 u3 3),Z6872,(R Z940 u3 3),(R Z940 u3 3)⟩,(R (R Z1790 u3 3) u36 36),(R (R Z2718 u100 100) u114 114),(R (R Z5050 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5381 u63 63) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1126 u94 94),Z7621,(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R Z2078 u100 100),(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u65 Z431 65),(R (R Z5678 u36 36) u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u121 (R u93 Z1280 93) 121),(R u12 Z2258 12),Z3524⟩,⟨⟨(R u7 Z722 7),Z6743,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u93 Z1580 93),(R (R (R u50 Z2582 50) u54 54) u58 58),Z3818⟩,⟨⟨(R u28 Z972 28),Z6894,(R u28 Z972 28),(R u28 Z972 28)⟩,Z1909,(R Z2769 u125 125),(R (R Z5134 u36 36) u100 100)⟩⟩,⟨⟨⟨Z247,(R (R Z5480 u63 63) u127 127),Z247,Z247⟩,⟨(R u71 Z1163 71),Z7817,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R (R Z2162 u46 46) u58 58),Z3071⟩,⟨⟨Z491,(R (R Z5749 u63 63) u127 127),Z491,Z491⟩,Z1381,(R u126 Z2388 126),Z3615⟩,⟨⟨(R Z808 u79 79),Z6784,(R Z808 u79 79),(R Z808 u79 79)⟩,(R (R (R Z1658 u92 92) u94 94) u128 128),Z2647,Z3861⟩,⟨⟨Z989,Z7040,Z989,Z989⟩,Z1953,(R Z2850 u63 63),(R (R Z5221 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z5607 u63 63) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1212,Z2207,Z3326⟩,⟨⟨(R u28 (R u12 Z556 12) 28),Z5809,(R u28 (R u12 Z556 12) 28),(R u28 (R u12 Z556 12) 28)⟩,(R u28 Z1403 28),(R (R Z2452 u79 79) u127 127),Z3689⟩,⟨⟨(R u50 Z877 50),Z6827,(R u50 Z877 50),(R u50 Z877 50)⟩,Z1712,Z2666,(R (R Z4936 u63 63) u127 127)⟩,⟨⟨(R Z1022 u92 92),Z7200,(R Z1022 u92 92),(R Z1022 u92 92)⟩,(R u7 Z1987 7),Z2885,Z5266⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5352 u36 36) u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1101 u54 54),Z7483,(R Z1101 u54 54),(R Z1101 u54 54)⟩,(R Z2052 u36 36),(R u57 Z2947 57)⟩,⟨⟨(R u71 Z368 71),(R (R Z5658 u36 36) u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1235,Z2239,Z3458⟩,⟨⟨Z696,Z6716,Z696,Z696⟩,(R (R u93 Z1499 93) u125 125),Z2507,Z3763⟩,⟨⟨Z947,Z6880,Z947,Z947⟩,Z1805,(R (R Z2741 u54 54) u61 61),(R (R Z5076 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5417 u63 63) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1132 7),Z7628,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u57 Z2086 57),(R u57 Z3021 57)⟩,⟨⟨(R u12 Z453 12),(R (R (R (R Z5692 u36 36) u63 63) u100 100) u127 127),(R u12 Z453 12),(R u12 Z453 12)⟩,(R Z1313 u58 58),Z2274,Z3545⟩,⟨⟨Z768,Z6751,Z768,Z768⟩,(R (R Z1604 u79 79) u127 127),Z2619,Z3823⟩,⟨⟨Z976,Z6898,Z976,Z976⟩,(R (R Z1922 u69 69) u109 109),(R u126 Z2806 126),(R (R Z5147 u63 63) u127 127)⟩⟩,⟨⟨⟨Z289,(R (R Z5505 u63 63) u127 127),Z289,Z289⟩,⟨(R u71 Z1171 71),Z7832,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2175,(R (R Z3119 u92 92) u128 128)⟩,⟨⟨(R Z519 u3 3),Z5756,(R Z519 u3 3),(R Z519 u3 3)⟩,Z1387,(R u126 Z2394 126),Z3642⟩,⟨⟨(R u1 Z817 1),Z6791,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u1 Z1672 1),Z2652,Z3873⟩,⟨⟨Z1000,Z7052,Z1000,Z1000⟩,Z1962,Z2855,Z5242⟩⟩,⟨⟨⟨Z334,Z5615,Z334,Z334⟩,Z1219,Z2219,Z3351⟩,⟨⟨(R u28 (R u12 Z563 12) 28),Z5814,(R u28 (R u12 Z563 12) 28),(R u28 (R u12 Z563 12) 28)⟩,(R u28 Z1407 28),Z2463,Z3696⟩,⟨⟨Z892,Z6834,Z892,Z892⟩,Z1743,(R u50 Z2677 50),(R (R Z4951 u63 63) u127 127)⟩,⟨⟨(R (R Z1047 u5 5) u29 29),Z7224,(R (R Z1047 u5 5) u29 29),(R (R Z1047 u5 5) u29 29)⟩,(R u7 Z1995 7),(R (R Z2902 u54 54) u64 64),Z5275⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5359 u36 36) u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1108,Z7584,Z1108,Z1108⟩,Z2058,(R u121 Z2953 121)⟩,⟨⟨Z410,(R (R (R (R Z5662 u36 36) u63 63) u100 100) u127 127),Z410,Z410⟩,(R u121 Z1265 121),Z2243,Z3500⟩,⟨⟨(R Z704 u94 94),Z6725,(R Z704 u94 94),(R Z704 u94 94)⟩,(R u62 Z1518 62),(R u121 Z2544 121),Z3782⟩,⟨⟨Z958,Z6885,Z958,Z958⟩,(R (R Z1815 u67 67) u100 100),Z2751,Z5099⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u36 36),(R (R Z5447 u36 36) u100 100),(R (R Z164 u3 3) u36 36),(R (R Z164 u3 3) u36 36)⟩,⟨(R u7 Z1141 7),Z7701,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u121 Z2117 121),(R u57 Z3034 57)⟩,⟨⟨Z476,(R (R (R (R Z5701 u36 36) u63 63) u100 100) u127 127),Z476,Z476⟩,(R Z1339 u94 94),(R (R Z2292 u76 76) u100 100),Z3551⟩,⟨⟨(R u12 Z777 12),Z6756,(R u12 Z777 12),(R u12 Z777 12)⟩,Z1614,Z2632,Z3829⟩,⟨⟨Z980,Z6909,Z980,Z980⟩,Z1928,(R u126 Z2818 126),(R (R Z5191 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R Z5588 u36 36) u100 100),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1182,Z7845,Z1182,Z1182⟩,Z2185,(R (R u62 (R (R (R (R Z3194 u46 46) u54 54) u58 58) u61 61) 62) u64 64)⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R (R Z5773 u63 63) u127 127),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,(R Z1391 u92 92),(R u45 Z2403 45),Z3649⟩,⟨⟨(R u65 Z845 65),Z6811,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u65 Z1694 65),Z2658,Z3877⟩,⟨⟨Z1008,Z7092,Z1008,Z1008⟩,Z1973,(R Z2872 u127 127),(R (R Z5246 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z339 7),Z5623,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1223,Z2223,Z3359⟩,⟨⟨Z599,Z5848,Z599,Z599⟩,(R u28 (R u12 Z1411 12) 28),Z2485,Z3712⟩,⟨⟨Z907,Z6857,Z907,Z907⟩,(R (R Z1761 u100 100) u114 114),Z2697,Z4987⟩,⟨⟨(R u93 Z1064 93),Z7267,(R u93 Z1064 93),(R u93 Z1064 93)⟩,(R u71 Z2010 71),Z2911,(R (R Z5284 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5373,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1118,Z7609,Z1118,Z1118⟩,Z2071,(R u121 Z2961 121)⟩,⟨⟨(R u65 Z422 65),(R (R Z5670 u36 36) u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,(R u121 (R u93 Z1274 93) 121),(R u12 Z2249 12),Z3506⟩,⟨⟨(R u7 Z714 7),Z6733,(R u7 Z714 7),(R u7 Z714 7)⟩,(R Z1574 u29 29),(R u121 Z2551 121),Z3803⟩,⟨⟨(R Z968 u67 67),Z6889,(R Z968 u67 67),(R Z968 u67 67)⟩,(R u45 Z1879 45),Z2761,(R (R Z5126 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u100 100),Z5460,(R (R Z190 u67 67) u100 100),(R (R Z190 u67 67) u100 100)⟩,⟨(R u7 Z1148 7),Z7729,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R Z2131 u109 109),(R u121 Z3058 121)⟩,⟨⟨Z486,(R (R (R (R Z5707 u36 36) u63 63) u100 100) u127 127),Z486,Z486⟩,(R u28 Z1347 28),(R (R (R u45 Z2316 45) u46 46) u61 61),Z3609⟩,⟨⟨Z804,Z6761,Z804,Z804⟩,(R (R Z1653 u92 92) u94 94),Z2643,Z3841⟩,⟨⟨(R u28 Z984 28),Z6914,(R u28 Z984 28),(R u28 Z984 28)⟩,(R (R Z1948 u46 46) u54 54),(R Z2846 u63 63),Z5199⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z5596 u36 36) u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1205,Z7851,Z1205,Z1205⟩,Z2189,Z3317⟩,⟨⟨(R u28 (R u12 Z552 12) 28),Z5786,(R u28 (R u12 Z552 12) 28),(R u28 (R u12 Z552 12) 28)⟩,(R u28 Z1398 28),Z2432,Z3665⟩,⟨⟨(R u65 Z853 65),Z6815,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u65 Z1701 65),Z2662,(R (R Z4925 u36 36) u100 100)⟩,⟨⟨(R Z1017 u92 92),Z7193,(R Z1017 u92 92),(R Z1017 u92 92)⟩,Z1977,(R Z2876 u127 127),(R (R Z5254 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 Z343 7),(R (R Z5637 u63 63) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1227,Z2230,Z3386⟩,⟨⟨Z652,(R (R Z5868 u63 63) u127 127),Z652,Z652⟩,(R u28 Z1416 28),Z2493,Z3719⟩,⟨⟨(R Z915 u114 114),Z6866,(R Z915 u114 114),(R Z915 u114 114)⟩,Z1765,(R (R Z2713 u100 100) u114 114),(R (R Z5000 u36 36) u100 100)⟩,⟨⟨Z1077,Z7288,Z1077,Z1077⟩,(R u71 Z2018 71),Z2923,Z5310⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24071 ok24071)
