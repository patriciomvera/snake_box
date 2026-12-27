import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s26817 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 918828890037256236) (lf 155653) (lf 155653)) (node (lf 11068316684945203691532) (lf 1044949471886704648) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 9076798002144061571270) (lf 3457325)) (node (node (lf 7674638256168252833928) (lf 125356540198966) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3691405335) (lf 7674755344256643710998) (lf 3691405335) (lf 3691405335)) (lf 15101321377) (lf 3506539)) (node (node (lf 33537319477275) (lf 14228062292) (lf 33537319477275) (lf 33537319477275)) (node (lf 1613893) (lf 972885283463266352) (lf 1613893) (lf 1613893)) (lf 130857656139978) (lf 100065759117336)) (node (node (lf 55528894275619) (lf 1035947769116541018) (lf 55528894275619) (lf 55528894275619)) (lf 16040730831) (lf 958517) (lf 8634031075386093895708))) (node (node (node (lf 92919001391241) (lf 819754096281436212) (lf 92919001391241) (lf 92919001391241)) (node (lf 11879702699) (lf 972870987395973132) (lf 11879702699) (lf 11879702699)) (lf 1794139) (lf 3244351)) (node (node (lf 116560313417877) (lf 8486466144289054965814) (lf 116560313417877) (lf 116560313417877)) (node (lf 3691323417) (lf 972881983854592032) (lf 3691323417) (lf 3691323417)) (lf 1925347) (lf 3424633)) (node (node (lf 86321998758028) (lf 128657893703776) (lf 86321998758028) (lf 86321998758028)) (node (lf 127008023109831) (lf 1044949475510583358) (lf 127008023109831) (lf 127008023109831)) (lf 7449927759) (lf 10201530392)) (node (node (lf 127005875314855) (lf 1071961172771455038) (lf 127005875314855) (lf 127005875314855)) (lf 132505178595533) (lf 206716307161204) (lf 810740299956912168))) (node (node (node (lf 94568470151309) (lf 7822338320538517733428) (lf 94568470151309) (lf 94568470151309)) (node (lf 132503030849709) (lf 1071975468502990868) (lf 132503030849709) (lf 132503030849709)) (lf 1826911) (lf 3424597)) (node (node (lf 1677910025) (lf 126456320278586) (lf 1677910025) (lf 1677910025)) (node (lf 102816351084699) (lf 882809985133166628) (lf 102816351084699) (lf 102816351084699)) (lf 13208400242012121219110) (lf 3441023)) (node (node (lf 10671579287) (lf 8855419052257054507084) (lf 10671579287) (lf 10671579287)) (node (lf 129206509478091) (lf 1071984267817238596) (lf 129206509478091) (lf 129206509478091)) (lf 62129856716849) (lf 1080947481506611224)) (node (node (lf 97318121824393) (lf 7231844327605877866504) (lf 97318121824393) (lf 97318121824393)) (lf 1745107) (lf 3211529) (lf 918826691014000680))) (node (node (node (lf 2214731789) (lf 8634058110177997701172) (lf 2214731789) (lf 2214731789)) (node (lf 12550856883) (lf 6494019608349008805910) (lf 12550856883) (lf 12550856883)) (lf 122610245099679) (lf 3440993)) (node (node (lf 972865490711134344) (lf 116561923440716) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 105015911309487) (lf 7305766428382346068006) (lf 105015911309487) (lf 105015911309487)) (lf 132506789404841) (lf 15301640199)) (node (node (lf 10625756950164750401552) (lf 1008922872817385556) (lf 10625756950164750401552) (lf 10625756950164750401552)) (lf 112713566560397) (lf 974931) (lf 8412553052910864777244)) (node (node (lf 129204361732267) (lf 972874285662470152) (lf 129204361732267) (lf 129204361732267)) (lf 972894631594852500) (lf 3375389) (lf 8264961094718503436332)))) (node (node (node (node (lf 872488965) (lf 8634058105779951190060) (lf 872488965) (lf 872488965)) (node (lf 11812577450) (lf 7231790286609372577804) (lf 11812577450) (lf 11812577450)) (lf 9076798002144061472918) (lf 3424565)) (node (node (lf 46732801122323) (lf 12214796342) (lf 46732801122323) (lf 46732801122323)) (node (lf 34638307581975) (lf 118757590859802) (lf 34638307581975) (lf 34638307581975)) (lf 15101206689) (lf 3408241)) (node (node (lf 18143888187405) (lf 126458199326806) (lf 18143888187405) (lf 18143888187405)) (node (lf 55531042086981) (lf 7674728344649111994430) (lf 55531042086981) (lf 55531042086981)) (lf 1071985919098699946) (lf 819738703118647320)) (node (node (lf 55528894341157) (lf 1026943868396666976) (lf 55528894341157) (lf 55528894341157)) (lf 16040714439) (lf 8121147479) (lf 8855419025868775440412))) (node (node (node (lf 106507) (lf 8633913994989921583156) (lf 106507) (lf 106507)) (node (lf 11745452199) (lf 7453340366678639755276) (lf 11745452199) (lf 11745452199)) (lf 1558297154224275530) (lf 3408201)) (node (node (lf 84022336846697872777953286) (lf 8634103147273783115830) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 8120606761) (lf 127557845647392) (lf 8120606761) (lf 8120606761)) (lf 1603345245797105700) (lf 3187075)) (node (node (lf 2214846487) (lf 128658162139236) (lf 2214846487) (lf 2214846487)) (node (lf 5436399625) (lf 1071975471321563198) (lf 5436399625) (lf 5436399625)) (lf 132507192090831) (lf 8265096191712208519192)) (node (node (lf 126456052383911) (lf 7231754255613330292744) (lf 126456052383911) (lf 126456052383911)) (lf 1080987069898670284) (lf 7449862207) (lf 8486340035802906968104))) (node (node (node (lf 112161730035853) (lf 8043735278220454035508) (lf 112161730035853) (lf 112161730035853)) (node (lf 132503030833297) (lf 7010456384819777716246) (lf 132503030833297) (lf 132503030833297)) (lf 53332690001951) (lf 3408215)) (node (node (lf 84122774184073) (lf 7822338323837052616762) (lf 84122774184073) (lf 84122774184073)) (node (lf 102816283967642) (lf 1071961172301299748) (lf 102816283967642) (lf 102816283967642)) (lf 131407277777063) (lf 10200743943)) (node (node (lf 14966579351) (lf 1035940072535146572) (lf 14966579351) (lf 14966579351)) (node (lf 15772278987) (lf 127557845958726) (lf 15772278987) (lf 15772278987)) (lf 202317723467824) (lf 94568469331996)) (node (node (lf 96768366002312) (lf 8191075019440519381000) (lf 96768366002312) (lf 96768366002312)) (lf 1744981) (lf 3195149) (lf 963862687287787560))) (node (node (node (lf 5436088337) (lf 8855464075059188760628) (lf 5436088337) (lf 5436088337)) (node (lf 3557187621) (lf 7453340372176197894166) (lf 3557187621) (lf 3557187621)) (lf 1008928926440472734) (lf 3375461)) (node (node (lf 85231410240267290920763402) (lf 125358016593996) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015844126878) (lf 8781505954281794551846) (lf 105015844126878) (lf 105015844126878)) (lf 131957033582760) (lf 1080976068271767559)) (node (node (lf 88521223381137) (lf 1035944470581657684) (lf 88521223381137) (lf 88521223381137)) (lf 114362968260748) (lf 679987) (lf 112160655638556)) (node (node (lf 128654538801323) (lf 7674701293364533772296) (lf 128654538801323) (lf 128654538801323)) (lf 52232641470535) (lf 3211553) (lf 837764096744439852)))) (node (node (node (node (lf 4630814725) (lf 1026915281094344748) (lf 4630814725) (lf 4630814725)) (node (lf 3288719403) (lf 7231799293808627335180) (lf 3288719403) (lf 3288719403)) (lf 123709622509721) (lf 3227961)) (node (node (lf 46732801187861) (lf 8855355989767643299894) (lf 46732801187861) (lf 46732801187861)) (node (lf 1107989974220161190) (lf 972881983451938842) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 7181475939) (lf 3359091)) (node (node (lf 10478020867438799962132) (lf 123159932829786) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 125908377247941) (lf 7674737351848366751806) (lf 125908377247941) (lf 125908377247941)) (lf 62129856929871) (lf 116558433779736)) (node (node (lf 1368103) (lf 1080987063925211232) (lf 1368103) (lf 1368103)) (lf 7583965263) (lf 974903) (lf 8855464061865049227292))) (node (node (node (lf 1155085) (lf 117659824472116) (lf 1155085) (lf 1155085)) (node (lf 16040452263) (lf 8781505939988143390732) (lf 16040452263) (lf 16040452263)) (lf 122610245066907) (lf 3195211)) (node (node (lf 118209782210711) (lf 1053942376416755766) (lf 118209782210711) (lf 118209782210711)) (node (lf 1405189058061467672) (lf 936839987327189028) (lf 1405189058061467672) (lf 1405189058061467672)) (lf 127558718603460) (lf 3416479)) (node (node (lf 4228112411) (lf 131956831289446) (lf 4228112411) (lf 4228112411)) (node (lf 180325276221448) (lf 1044943978355015748) (lf 180325276221448) (lf 180325276221448)) (lf 131407411994831) (lf 8265105198911463276568)) (node (node (lf 26940786663461) (lf 6493929528659879837704) (lf 26940786663461) (lf 26940786663461)) (lf 1080987069898653840) (lf 210014103650366) (lf 117659019165736))) (node (node (node (lf 1433745) (lf 8634031088580233429044) (lf 1433745) (lf 1433745)) (node (lf 1080961229026295952) (lf 765694402843934742) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 6376054815) (lf 3391835)) (node (node (lf 119307280507017) (lf 8634031091878768312378) (lf 119307280507017) (lf 119307280507017)) (node (lf 4094124061) (lf 122060286967844) (lf 4094124061) (lf 4094124061)) (lf 9076870068535266394310) (lf 12080021511)) (node (node (lf 53328528793629) (lf 8265105231896812109908) (lf 53328528793629) (lf 53328528793629)) (node (lf 44535388921869) (lf 8191291228506517274698) (lf 44535388921869) (lf 44535388921869)) (lf 16175194321) (lf 7822230220953321111580)) (node (node (lf 1044931881915957384) (lf 936823494652755976) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 12544308434414017740820) (lf 3244303) (lf 98967589650476))) (node (node (node (lf 11879456909) (lf 1053941276905127988) (lf 11879456909) (lf 11879456909)) (node (lf 3557072917) (lf 8781505945485701529622) (lf 3557072917) (lf 3557072917)) (lf 193520556818512) (lf 3506533)) (node (node (lf 120409073901723) (lf 13691191372) (lf 120409073901723) (lf 120409073901723)) (node (lf 1728709) (lf 7453340383171314171946) (lf 1728709) (lf 1728709)) (lf 61030076604459) (lf 8855139800492854706200)) (node (node (lf 725166411895472272) (lf 981902374564741206) (lf 725166411895472272) (lf 725166411895472272)) (lf 6376005711) (lf 2023603) (lf 123155772080156)) (node (node (lf 26941055131685) (lf 7453367386077380771848) (lf 26941055131685) (lf 26941055131685)) (lf 12618104419007622332438) (lf 3195173) (lf 119858310889516)))) (node (node (node (node (lf 581639) (lf 1053936878858616876) (lf 581639) (lf 581639)) (node (lf 3154468903) (lf 7010456379322219577356) (lf 3154468903) (lf 3154468903)) (lf 1008925627905638552) (lf 3473723)) (node (node (lf 117110136348821) (lf 8265096208204882935862) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076653868811560468630) (lf 7010555469509138186272) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15772459235) (lf 3506547)) (node (node (lf 86322065875085) (lf 131956025983066) (lf 86322065875085) (lf 86322065875085)) (node (lf 12027736550504854511622) (lf 972888582937722942) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 7449960551) (lf 125354526933016)) (node (node (lf 88859811084653856798556166) (lf 1080990362460094566) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 7584096337) (lf 16577781975) (lf 1080949680529866780))) (node (node (node (lf 95118293082253) (lf 126455917625396) (lf 95118293082253) (lf 95118293082253)) (node (lf 62125695672361) (lf 7010483405318030360596) (lf 62125695672361) (lf 62125695672361)) (lf 122060489244826) (lf 3457357)) (node (node (lf 117659959279767) (lf 117660227125306) (lf 117659959279767) (lf 117659959279767)) (node (lf 11584825526706189451290) (lf 118758664650788) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 15571132612) (lf 3539325)) (node (node (lf 10805829787) (lf 16107110512) (lf 10805829787) (lf 10805829787)) (node (lf 12175328513094859710474) (lf 999917877686157380) (lf 12175328513094859710474) (lf 12175328513094859710474)) (lf 1080995317913600174) (lf 8855464059666025971736)) (node (node (lf 2751782921) (lf 7674521149379438624776) (lf 2751782921) (lf 2751782921)) (lf 6107619411) (lf 3318163) (lf 126455112319016))) (node (node (node (lf 1695919) (lf 8265105214304626065460) (lf 1695919) (lf 1695919)) (node (lf 3959857203) (lf 6494001593950499291158) (lf 3959857203) (lf 3959857203)) (lf 123710025195679) (lf 3277151)) (node (node (lf 119307817394313) (lf 1026922977675739194) (lf 119307817394313) (lf 119307817394313)) (node (lf 1564735) (lf 7010555472807673069606) (lf 1564735) (lf 1564735)) (lf 9076870068535266164902) (lf 13690830855)) (node (node (lf 10625473221738958618640) (lf 8486484175180238897236) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1495237412451287052) (lf 1071984268622544976) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 16174948529) (lf 100066027552796)) (node (node (lf 58827831877675) (lf 7674593206973476683784) (lf 58827831877675) (lf 58827831877675)) (lf 117112149942421) (lf 3227927) (lf 100067101294636))) (node (node (node (lf 14026940553) (lf 116560447045686) (lf 14026940553) (lf 14026940553)) (node (lf 12148162708) (lf 972885281718435862) (lf 12148162708) (lf 12148162708)) (lf 15101321433) (lf 3359083)) (node (node (lf 119859250970779) (lf 125358553464916) (lf 119859250970779) (lf 119859250970779)) (node (lf 1859783) (lf 8781505956480817807402) (lf 1859783) (lf 1859783)) (lf 1630361895557480490) (lf 774702706844860440)) (node (node (lf 1008894837687255184) (lf 1080981566367072342) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 7449862223) (lf 135255098540210) (lf 131951865233436)) (node (node (lf 24741897609229) (lf 972886380290555912) (lf 24741897609229) (lf 24741897609229)) (lf 122610110881943) (lf 3227943) (lf 128654404042796))))) (node (node (node (node (node (lf 286725) (lf 954857687056285740) (lf 286725) (lf 286725)) (node (lf 11068316686594672459788) (lf 999917873659625480) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 8191327264458147414166) (lf 3178801)) (node (node (lf 1543675923) (lf 126456051843126) (lf 1543675923) (lf 1543675923)) (node (lf 4228309031) (lf 127557845565462) (lf 4228309031) (lf 4228309031)) (lf 15101272273) (lf 3285391)) (node (node (lf 15944730714125) (lf 119861129461846) (lf 15944730714125) (lf 15944730714125)) (node (lf 5704884293) (lf 999917876343980080) (lf 5704884293) (lf 5704884293)) (lf 130857656139946) (lf 7896026202248525037592)) (node (node (lf 29140078370853) (lf 1053962167626055770) (lf 29140078370853) (lf 29140078370853)) (lf 14966972619) (lf 2023543) (lf 8855392004271011168284))) (node (node (node (lf 92369178460297) (lf 102266661453876) (lf 92369178460297) (lf 92369178460297)) (node (lf 11879702695) (lf 7010555458514021908492) (lf 11879702695) (lf 11879702695)) (lf 52232909905995) (lf 3309887)) (node (node (lf 954862087519273109) (lf 963870383869182006) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 8120623145) (lf 1044939577892519968) (lf 8120623145) (lf 8120623145)) (lf 1876069) (lf 3449251)) (node (node (lf 87971467526284) (lf 131956428636256) (lf 87971467526284) (lf 87971467526284)) (node (lf 126458200178887) (lf 8781587032269226901566) (lf 126458200178887) (lf 126458200178887)) (lf 7449927727) (lf 7822338305145354944536)) (node (node (lf 127005875364007) (lf 630578717038575624) (lf 127005875364007) (lf 127005875364007)) (lf 132506252353741) (lf 958525) (lf 100066832859176))) (node (node (node (lf 112160656195725) (lf 8043699249423435006004) (lf 112160656195725) (lf 112160656195725)) (node (lf 132503030849705) (lf 1044957169273520148) (lf 132503030849705) (lf 132503030849705)) (lf 53332690034775) (lf 3473749)) (node (node (lf 2214797333) (lf 128655343566906) (lf 2214797333) (lf 2214797333)) (node (lf 104466155454634) (lf 936853181466918948) (lf 104466155454634) (lf 104466155454634)) (lf 13208400238163494748198) (lf 3473791)) (node (node (lf 12819095707) (lf 981896877006602316) (lf 12819095707) (lf 12819095707)) (node (lf 14698520779) (lf 972891882009526342) (lf 14698520779) (lf 14698520779)) (lf 202317723713616) (lf 92369446043676)) (node (node (lf 128104984289447) (lf 7305631303900850290696) (lf 128104984289447) (lf 128104984289447)) (lf 14698602707) (lf 3227913) (lf 8265096200508301541416))) (node (node (node (lf 5435957261) (lf 8855419039062914973748) (lf 5435957261) (lf 5435957261)) (node (lf 102266796671155) (lf 7453250300183650320406) (lf 102266796671155) (lf 102266796671155)) (lf 1008928926708973774) (lf 3473761)) (node (node (lf 972865490711117960) (lf 117661435084876) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 105015911309471) (lf 7453340380972290916390) (lf 105015911309471) (lf 105015911309471)) (lf 132506789388457) (lf 15301640203)) (node (node (lf 88521357631641) (lf 8486529211176512684116) (lf 88521357631641) (lf 88521357631641)) (lf 114912724033677) (lf 974899) (lf 8633913981795782049820)) (node (node (lf 129205167038635) (lf 1044931879700398088) (lf 129205167038635) (lf 129205167038635)) (lf 117112082825364) (lf 3490077) (lf 819749698234925100)))) (node (node (node (node (lf 2483101701) (lf 8855419034664868462636) (lf 2483101701) (lf 2483101701)) (node (lf 96768634470540) (lf 675616912335618060) (lf 96768634470540) (lf 96768634470540)) (lf 9076798001593970114710) (lf 3522869)) (node (node (lf 29139004497941) (lf 7822338321638029361206) (lf 29139004497941) (lf 29139004497941)) (node (lf 93696104730988573316399126) (lf 999883785980117018) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 1013431976446263456) (lf 3441009)) (node (node (lf 33537319477269) (lf 128657222615126) (lf 33537319477269) (lf 33537319477269)) (node (lf 14295867589) (lf 972885284402790462) (lf 14295867589) (lf 14295867589)) (lf 1957999) (lf 102264782405656)) (node (node (lf 55528894275589) (lf 8855473106447699329120) (lf 55528894275589) (lf 55528894275589)) (lf 16040845519) (lf 8121147447) (lf 981870488727535644))) (node (node (node (lf 221195) (lf 837768494790950964) (lf 221195) (lf 221195)) (node (lf 12819226795) (lf 7674701295563557027852) (lf 12819226795) (lf 12819226795)) (lf 1558297154224275482) (lf 3424585)) (node (node (lf 84023517546408279848181766) (lf 8855464076158700388406) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 8120606745) (lf 1044957170078826528) (lf 8120606745) (lf 8120606745)) (lf 13134604253569890156580) (lf 3219847)) (node (node (lf 4228128799) (lf 131956697071716) (lf 4228128799) (lf 4228128799)) (node (lf 5436383241) (lf 1044957172092092478) (lf 5436383241) (lf 5436383241)) (lf 132507192090799) (lf 8634031073187070640152)) (node (node (lf 1035927981531660455) (lf 7453115184498247565320) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 1008921229322190992) (lf 210014640652382) (lf 837761897721184296))) (node (node (node (lf 253969) (lf 8265096207105371308084) (lf 253969) (lf 253969)) (node (lf 132503030800529) (lf 7010483406417541988374) (lf 132503030800529) (lf 132503030800529)) (lf 6376087639) (lf 3424599)) (node (node (lf 119307280507029) (lf 7896125300132025040954) (lf 119307280507029) (lf 119307280507029)) (node (lf 855786745484361882) (lf 127556502716452) (lf 855786745484361882) (lf 855786745484361882)) (lf 135805324288167) (lf 10200743947)) (node (node (lf 14966841503) (lf 1053954471044661324) (lf 14966841503) (lf 14966841503)) (node (lf 15772377291) (lf 1071975471858434118) (lf 15772377291) (lf 15772377291)) (lf 16175194345) (lf 8633850931400998748188)) (node (node (lf 127555161366694) (lf 747672307484622856) (lf 127555161366694) (lf 127555161366694)) (lf 46734814781461) (lf 3244301) (lf 1008898683561574440))) (node (node (node (lf 5436219409) (lf 1026919679140855860) (lf 5436219409) (lf 5436219409)) (node (lf 3557187605) (lf 7674701301061115166742) (lf 3557187605) (lf 3557187605)) (lf 1004422578034032798) (lf 3391845)) (node (node (lf 102815008792731) (lf 126457528238156) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015575691422) (lf 972885282792177702) (lf 105015575691422) (lf 105015575691422)) (lf 131957033566376) (lf 123153356161031)) (node (node (lf 123705863938201) (lf 8855491114249139077204) (lf 123705863938201) (lf 123705863938201)) (lf 112713499443340) (lf 13651122103079349665842) (lf 116558702215196)) (node (node (lf 128655344107691) (lf 972881982243979272) (lf 128655344107691) (lf 128655344107691)) (lf 52232641372183) (lf 3244321) (lf 112161729380396)))) (node (node (node (node (lf 73735) (lf 8855473077860397006892) (lf 73735) (lf 73735)) (node (lf 3288719399) (lf 7453160222693544607756) (lf 3288719399) (lf 3288719399)) (lf 123709622493337) (lf 3359035)) (node (node (lf 99516339658901) (lf 918834387595395126) (lf 99516339658901) (lf 99516339658901)) (node (lf 1107989974220161174) (lf 1044939577489866778) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 7181492323) (lf 3391859)) (node (node (lf 10478020865789331144716) (lf 125358956118106) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 125358554316997) (lf 972886383914434622) (lf 125358554316997) (lf 125358554316997)) (lf 62129856929839) (lf 117657945423896)) (node (node (lf 56628540153895) (lf 1053967665184194660) (lf 56628540153895) (lf 56628540153895)) (lf 6510223437) (lf 7986798679) (lf 1026906485001322524))) (node (node (node (lf 42334217805837) (lf 119858847760436) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040583343) (lf 1044942875085275148) (lf 16040583343) (lf 16040583343)) (lf 122610245001371) (lf 3293515)) (node (node (lf 100066162573463) (lf 1080963974181027894) (lf 100066162573463) (lf 100066162573463)) (node (lf 1531963) (lf 118758396182564) (lf 1531963) (lf 1531963)) (lf 15571132642) (lf 3441021)) (node (node (lf 6375596059) (lf 15436021862) (lf 6375596059) (lf 6375596059)) (node (lf 1663051) (lf 972891881875308612) (lf 1663051) (lf 1663051)) (lf 131407411994799) (lf 963853891194765336)) (node (node (lf 2751782949) (lf 7010438362724686807048) (lf 2751782949) (lf 2751782949)) (lf 1728595) (lf 1974497) (lf 119858042454056))) (node (node (node (lf 1695889) (lf 8855392017465150701620) (lf 1695889) (lf 1695889)) (node (lf 1080961228892078224) (lf 792716001010810902) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 105784551419033653416149022) (lf 3440987)) (node (node (lf 88520954912905) (lf 954865383637680186) (lf 88520954912905) (lf 88520954912905)) (node (lf 4094074925) (lf 130856380121124) (lf 4094074925) (lf 4094074925)) (lf 9076870068535266394278) (lf 12080021515)) (node (node (lf 53328528777241) (lf 963886876543598676) (lf 53328528777241) (lf 53328528777241)) (node (lf 42336231399437) (lf 1044957172897398858) (lf 42336231399437) (lf 42336231399437)) (lf 16175194289) (lf 8412526031313100505116)) (node (node (lf 127555161366664) (lf 127552475922440) (lf 127555161366664) (lf 127555161366664)) (lf 1531287650685190164) (lf 3260687) (lf 8486313016404165951532))) (node (node (node (lf 14026940557) (lf 1080962874669400116) (lf 14026940557) (lf 14026940557)) (node (lf 33538661720085) (lf 7305793441184017317910) (lf 33538661720085) (lf 33538661720085)) (lf 193520556818464) (lf 3359079)) (node (node (lf 102265185861787) (lf 117661971955796) (lf 102265185861787) (lf 102265185861787)) (node (lf 1859781) (lf 7674701312056231444522) (lf 1859781) (lf 1859781)) (lf 1630363545429098570) (lf 702645112806801432)) (node (node (lf 1008894837821505688) (lf 1008923972329013334) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 7449747535) (lf 1859795) (lf 125354795368476)) (node (node (lf 33538393350187) (lf 7674728314962298044424) (lf 33538393350187) (lf 33538393350187)) (lf 12618104422856248573974) (lf 3309861) (lf 123156845821996)))) (node (node (node (node (lf 1122313) (lf 1080958476622889004) (lf 1122313) (lf 1122313)) (node (lf 4228243499) (lf 7010483400919983849484) (lf 4228243499) (lf 4228243499)) (lf 119311374647448) (lf 3506491)) (node (node (lf 98966516727957) (lf 8412670160794827784246) (lf 98966516727957) (lf 98966516727957)) (node (lf 3691421737) (lf 7231979448788838760480) (lf 3691421737) (lf 3691421737)) (lf 1876195) (lf 3252619)) (node (node (lf 88521223348365) (lf 14630715482) (lf 88521223348365) (lf 88521223348365)) (node (lf 14430101703) (lf 1044946176975650878) (lf 14430101703) (lf 14430101703)) (lf 61030076833839) (lf 126454038577176)) (node (node (lf 88859811120685952419553286) (lf 1080992561483350122) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 6510223377) (lf 16577781943) (lf 94569274638376))) (node (node (node (lf 112710479126669) (lf 128654940913716) (lf 112710479126669) (lf 112710479126669)) (node (lf 11215841098488869093392) (lf 8191075026037589147668) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 122060489179290) (lf 3490125)) (node (node (lf 1253401) (lf 119859250413626) (lf 1253401) (lf 1253401)) (node (lf 105015911276715) (lf 855780690384781348) (lf 105015911276715) (lf 105015911276715)) (lf 1892455) (lf 3359103)) (node (node (lf 10805829783) (lf 7896161338824648720460) (lf 10805829783) (lf 10805829783)) (node (lf 12175328519692063694858) (lf 127557845942340) (lf 12175328519692063694858) (lf 12175328519692063694858)) (lf 1080995317645164718) (lf 1026904285978066968)) (node (node (lf 3288670245) (lf 972859992011096072) (lf 3288670245) (lf 3288670245)) (lf 5839151123) (lf 3482023) (lf 128654135607336))) (node (node (node (lf 113261375897744) (lf 963869284357554228) (lf 113261375897744) (lf 113261375897744)) (node (lf 3959873587) (lf 7453232285785140805654) (lf 3959873587) (lf 3959873587)) (lf 123710025162959) (lf 3318163)) (node (node (lf 720660063086346376) (lf 1035930176930496570) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 4228341815) (lf 972874287675736102) (lf 4228341815) (lf 4228341815)) (lf 9076870067985174806694) (lf 13690830859)) (node (node (lf 87046200935750735069642768) (lf 981901275053113428) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1495239061920055308) (lf 127558248759390) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 1085498367650955440) (lf 8855256896282189807644)) (node (node (lf 90067113590792198824411146) (lf 972868788104249352) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 119311307415701) (lf 3277079) (lf 7527091331768779194412))) (node (node (node (lf 11879587985) (lf 117659958689846) (lf 11879587985) (lf 11879587985)) (node (lf 12148162708) (lf 8191237156723686408214) (lf 12148162708) (lf 12148162708)) (lf 123710025179297) (lf 3391851)) (node (node (lf 1286173) (lf 126458065109076) (lf 1286173) (lf 1286173)) (node (lf 1728715) (lf 1044957170749915178) (lf 1728715) (lf 1728715)) (lf 13355938164155175485482) (lf 98966247473176)) (node (node (lf 2617548835) (lf 1008926171352268890) (lf 2617548835) (lf 2617548835)) (lf 14027448523) (lf 991349) (lf 10469965852)) (node (node (lf 33538393350181) (lf 1044943974328483848) (lf 33538393350181) (lf 33538393350181)) (lf 119311441649815) (lf 3260711) (lf 131952938975276))))) (node (node (node (node (node (lf 286739) (lf 8043744281021662281772) (lf 286739) (lf 286739)) (node (lf 97318390292621) (lf 127557845450760) (lf 97318390292621) (lf 97318390292621)) (lf 9076798002144061571222) (lf 3211569)) (node (node (lf 1812127763) (lf 128655075131446) (lf 1812127763) (lf 1812127763)) (node (lf 4228309015) (lf 1044957169407737878) (lf 4228309015) (lf 4228309015)) (lf 123709622460577) (lf 3309935)) (node (node (lf 33537051025429) (lf 123159664394326) (lf 33537051025429) (lf 33537051025429)) (node (lf 6778626117) (lf 7305793463174249873470) (lf 6778626117) (lf 6778626117)) (lf 130857655943338) (lf 8043600154838469885976)) (node (node (lf 55528357437477) (lf 1080983765390327898) (lf 55528357437477) (lf 55528357437477)) (lf 16040714443) (lf 991351) (lf 954848890963263516))) (node (node (node (lf 10201727113) (lf 7822257255745224917044) (lf 10201727113) (lf 10201727113)) (node (lf 12819243183) (lf 972874285930905612) (lf 12819243183) (lf 12819243183)) (lf 52232909840411) (lf 3547567)) (node (node (lf 1237015) (lf 8265123229802647207990) (lf 1237015) (lf 1237015)) (node (lf 8120623129) (lf 8781505950983259668512) (lf 8120623129) (lf 8120623129)) (lf 55531981545509) (lf 3473785)) (node (node (lf 1302559) (lf 15033368672) (lf 1302559) (lf 1302559)) (node (lf 5436399685) (lf 999917877283504190) (lf 5436399685) (lf 5436399685)) (lf 110620845065368920025317422) (lf 8633995044390051610648)) (node (node (lf 100067236446375) (lf 6272523563778688778248) (lf 100067236446375) (lf 100067236446375)) (lf 123709085556881) (lf 25502318652) (lf 819747499211669544))) (node (node (node (lf 112161729937549) (lf 918833288083767348) (lf 112161729937549) (lf 112161729937549)) (node (lf 97318390276241) (lf 5903651740395191353366) (lf 97318390276241) (lf 97318390276241)) (lf 6510338139) (lf 3490133)) (node (node (lf 2214797321) (lf 131953878499386) (lf 2214797321) (lf 2214797321)) (node (lf 104466155454618) (lf 118760006991908) (lf 104466155454618) (lf 104466155454618)) (lf 13208400242012120989734) (lf 3506559)) (node (node (lf 14966579355) (lf 1008918474770874444) (lf 14966579355) (lf 14966579355)) (node (lf 15772262603) (lf 1044949476047454278) (lf 15772262603) (lf 15772262603)) (lf 202317723713584) (lf 8412471988117571960860)) (node (node (lf 128104447402121) (lf 7674566185375712411656) (lf 128104447402121) (lf 128104447402121)) (lf 1761491) (lf 3293449) (lf 8412670153098246389800))) (node (node (node (lf 2214731785) (lf 981883682867068980) (lf 2214731785) (lf 2214731785)) (node (lf 1482805) (lf 7010555464011580047382) (lf 1482805) (lf 1482805)) (lf 1008928926708973726) (lf 3490145)) (node (node (lf 1269787) (lf 119860458373196) (lf 1269787) (lf 1269787)) (node (lf 105015844192430) (lf 972881984257245222) (lf 105015844192430) (lf 105015844192430)) (lf 131957033582820) (lf 983047)) (node (node (lf 123705863954589) (lf 8855464092651374805076) (lf 123705863954589) (lf 123705863954589)) (lf 114362968260804) (lf 811091) (lf 8855274910680699322396)) (node (node (lf 129205167055019) (lf 7231979435594699227144) (lf 129205167055019) (lf 129205167055019)) (lf 118761551593620) (lf 3522845) (lf 102266124582956)))) (node (node (node (node (lf 1409392645) (lf 981879284820557868) (lf 1409392645) (lf 1409392645)) (node (lf 11611226252) (lf 6272568601973985820684) (lf 11611226252) (lf 11611226252)) (lf 123709622509781) (lf 3408183)) (node (node (lf 46731190542357) (lf 8265060179407863906358) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015642841255) (lf 7010510430214329516058) (lf 105015642841255) (lf 105015642841255)) (lf 1859683) (lf 3457393)) (node (node (lf 33537319477261) (lf 131955757547606) (lf 33537319477261) (lf 33537319477261)) (node (lf 15369609413) (lf 1044942878440718398) (lf 15369609413) (lf 15369609413)) (lf 62129856929895) (lf 837753101628162072)) (node (node (lf 88253503491431971867082756) (lf 1035951067651424352) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 8781650092566125297862) (lf 974951) (lf 8855446047466539712540))) (node (node (node (lf 352267) (lf 112162266251316) (lf 352267) (lf 352267)) (node (lf 16040452267) (lf 972881982512414732) (lf 16040452267) (lf 16040452267)) (lf 1558297154224209946) (lf 3457353)) (node (node (lf 100615985504407) (lf 1026920778652483638) (lf 100615985504407) (lf 100615985504407)) (node (lf 8120508441) (lf 792724797103849508) (lf 8120508441) (lf 8120508441)) (lf 1603345245796859940) (lf 3375485)) (node (node (lf 6375612447) (lf 15301804132) (lf 6375612447) (lf 6375612447)) (node (lf 180325276237892) (lf 1071984267414585406) (lf 180325276237892) (lf 180325276237892)) (lf 132507192058063) (lf 954846691940007960)) (node (node (lf 126456052433063) (lf 7674476113383164837896) (lf 126456052433063) (lf 126456052433063)) (lf 1080978823360118928) (lf 210014640652350) (lf 112161460944936))) (node (node (node (lf 81605370723245044590002182) (lf 8412670159695316156468) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1080961229026328744) (lf 972865490508840982) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 6376087631) (lf 3490135)) (node (node (lf 88520954929289) (lf 918836586618650682) (lf 88520954929289) (lf 88520954929289)) (node (lf 4094124085) (lf 1071965570347876388) (lf 4094124085) (lf 4094124085)) (lf 128108608413863) (lf 11274616843)) (node (node (lf 8191210140627843104918) (lf 1080976068808933452) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1053962173398221003) (lf 1071984267951456326) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 132507192074449) (lf 774704905868115996)) (node (node (lf 1044931881915957384) (lf 765686706262540296) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 1531287650685304900) (lf 3260685) (lf 1026913082071089192))) (node (node (node (lf 9731940489) (lf 8855473082258443518004) (lf 9731940489) (lf 9731940489)) (node (lf 4094074917) (lf 972881983183503382) (lf 4094074917) (lf 4094074917)) (lf 1843297) (lf 3424613)) (node (node (lf 120407194837147) (lf 128656551526476) (lf 120407194837147) (lf 120407194837147)) (node (lf 1630405) (lf 972874287944171562) (lf 1630405) (lf 1630405)) (lf 1925227) (lf 123153356161035)) (node (node (lf 123705863938193) (lf 1053958869091172436) (lf 123705863938193) (lf 123705863938193)) (lf 114362968211596) (lf 2023651) (lf 117658213859356)) (node (node (lf 128655344124075) (lf 8191210127429340741640) (lf 128655344124075) (lf 128655344124075)) (lf 12618104422856248672326) (lf 3277089) (lf 116559775957036)))) (node (node (node (node (lf 188423) (lf 1035922480349102124) (lf 188423) (lf 188423)) (node (lf 4228259887) (lf 7674521151578461880332) (lf 4228259887) (lf 4228259887)) (lf 123159866687700) (lf 3391803)) (node (node (lf 117108525703317) (lf 7896161326730020814902) (lf 117108525703317) (lf 117108525703317)) (node (lf 1107986125593821334) (lf 8781505947684724785178) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 7181459491) (lf 3424627)) (node (node (lf 10478020867438799912972) (lf 126458467762266) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 1630279) (lf 8191246185913173721150) (lf 1630279) (lf 1630279)) (lf 7584211047) (lf 119856968712216)) (node (node (lf 56628540203047) (lf 1080989262948466788) (lf 56628540203047) (lf 56628540203047)) (lf 7583965261) (lf 7986798647) (lf 8855473069064303984668))) (node (node (node (lf 80999653353768227677749252) (lf 123157382692916) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1450033) (lf 127557845483532) (lf 1450033) (lf 1450033)) (lf 120410684874907) (lf 3375437)) (node (node (lf 117658348617879) (lf 112162668904506) (lf 117658348617879) (lf 117658348617879)) (node (lf 11584834534455804051498) (lf 999890383049900068) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 127558718603460) (lf 3473789)) (node (node (lf 4228112407) (lf 131957099724906) (lf 4228112407) (lf 4228112407)) (node (lf 58829979623499) (lf 1044949475913236548) (lf 58829979623499) (lf 58829979623499)) (lf 1080995317913796814) (lf 8265123213309972791320)) (node (node (lf 22542605918217) (lf 7231799291609604079624) (lf 22542605918217) (lf 22542605918217)) (lf 5839167571) (lf 1966304) (lf 123156577386536))) (node (node (node (lf 1433759) (lf 954862085102796852) (lf 1433759) (lf 1433759)) (node (lf 1466419) (lf 118757322424342) (lf 1466419) (lf 1466419)) (lf 123710025195735) (lf 3473755)) (node (node (lf 119307817394325) (lf 963872582892437562) (lf 119307817394325) (lf 119307817394325)) (node (lf 4094074909) (lf 127558247759908) (lf 4094074909) (lf 4094074909)) (lf 8781695141208057757862) (lf 12214255623)) (node (node (lf 53328528777233) (lf 8265123246295321624660) (lf 53328528777233) (lf 53328528777233)) (node (lf 44535388872717) (lf 999917878491463760) (lf 44535388872717) (lf 44535388872717)) (lf 16175145169) (lf 8633886960198017777692)) (node (node (lf 1400875) (lf 6494001586253917896712) (lf 1400875) (lf 1400875)) (lf 119311307530437) (lf 3293455) (lf 8633886968994110799916))) (node (node (node (lf 10805715081) (lf 102266795671606) (lf 10805715081) (lf 10805715081)) (node (lf 93091568025196665124454420) (lf 7453367393773962166294) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 193520556703776) (lf 3424615)) (node (node (lf 119857371906203) (lf 119860995244116) (lf 119857371906203) (lf 119857371906203)) (node (lf 1663175) (lf 972881984525680682) (lf 1663175) (lf 1663175)) (lf 1630363545429098538) (lf 92369177608216)) (node (node (lf 1008894837821505680) (lf 1035945570093285462) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 5302214727) (lf 1859763) (lf 126454307012636)) (node (node (lf 26941055131661) (lf 972885280778911752) (lf 26941055131661) (lf 26941055131661)) (lf 103367511432038389123694614) (lf 3162407) (lf 125355869110316)))) (node (node (node (node (lf 2751668233) (lf 100067638165556) (lf 2751668233) (lf 2751668233)) (node (lf 4228243495) (lf 855760899175383052) (lf 4228243495) (lf 4228243495)) (lf 123159866687640) (lf 3522875)) (node (node (lf 116558702772373) (lf 8634031089679745056822) (lf 116558702772373) (lf 116558702772373)) (node (lf 3691421721) (lf 7305766425083811184672) (lf 3691421721) (lf 3691421721)) (lf 15772475619) (lf 3375481)) (node (node (lf 87971467575444) (lf 125359358771296) (lf 87971467575444) (lf 87971467575444)) (node (lf 15503843527) (lf 972891881472655422) (lf 15503843527) (lf 15503843527)) (lf 7449960527) (lf 128653061865496)) (node (node (lf 100617059377319) (lf 792710508083281932) (lf 100617059377319) (lf 100617059377319)) (lf 7583965201) (lf 16577650871) (lf 774711502937882664))) (node (node (node (lf 112711552868493) (lf 131953475846196) (lf 112711552868493) (lf 112711552868493)) (node (lf 91882494582086001678942224) (lf 8191237155624174780436) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 120410617757850) (lf 3375445)) (node (node (lf 1677910037) (lf 123157785346106) (lf 1677910037) (lf 1677910037)) (node (lf 105015911276699) (lf 118759067353124) (lf 105015911276699) (lf 105015911276699)) (lf 61029808136231) (lf 3383707)) (node (node (lf 12819112095) (lf 954875279242330188) (lf 12819112095) (lf 12819112095)) (node (lf 13893214411) (lf 1071975471724216388) (lf 13893214411) (lf 13893214411)) (lf 1076488969238724782) (lf 1035911485232824344)) (node (node (lf 2751766537) (lf 8191029983444245594120) (lf 2751766537) (lf 2751766537)) (lf 14430150867) (lf 3514795) (lf 131952670539816))) (node (node (node (lf 1187857) (lf 8265123228703135580212) (lf 1187857) (lf 1187857)) (node (lf 12282405043) (lf 972868789043773462) (lf 12282405043) (lf 12282405043)) (lf 123710025162911) (lf 3375457)) (node (node (lf 972865490711134356) (lf 1053944575440011322) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 4228309023) (lf 1044931881713664038) (lf 4228309023) (lf 4228309023)) (lf 132506789404901) (lf 14227767303)) (node (node (lf 10625756950164884652056) (lf 8412724220483030745172) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 114912724082885) (lf 1071984269562069086) (lf 114912724082885) (lf 114912724082885)) (lf 974965) (lf 819740902141902876)) (node (node (lf 90068884478223274941366282) (lf 1044926382142177288) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 118761551708356) (lf 3293463) (lf 7822239236948668891180))) (node (node (node (lf 14027071633) (lf 119858981978166) (lf 14027071633) (lf 14027071633)) (node (lf 1482900) (lf 7674737329858134196246) (lf 1482900) (lf 1482900)) (lf 15101321425) (lf 3441003)) (node (node (lf 18143888236565) (lf 128657088397396) (lf 18143888236565) (lf 18143888236565)) (node (lf 1859787) (lf 7231979457584931782704) (lf 1859787) (lf 1859787)) (lf 131407411962027) (lf 7896017195049270280216)) (node (node (lf 2885984291) (lf 1026940569861783642) (lf 2885984291) (lf 2885984291)) (lf 14027448519) (lf 958565) (lf 918820093944234012)) (node (node (lf 26941055082509) (lf 7674755336560062316552) (lf 26941055082509) (lf 26941055082509)) (lf 122609976631447) (lf 3309863) (lf 11543707692))))) (node (node (node (node (node (lf 9518673074317735018500) (lf 963864886311043116) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 96768634470540) (lf 7010429357724455305228) (lf 96768634470540) (lf 96768634470540)) (lf 9076770979996205891734) (lf 3391797)) (node (node (lf 1220629) (lf 131953610063926) (lf 1220629) (lf 1220629)) (node (lf 3691307031) (lf 7010483408616565243930) (lf 3691307031) (lf 3691307031)) (lf 15101272225) (lf 3375473)) (node (node (lf 33537051025421) (lf 125358687682646) (lf 33537051025421) (lf 33537051025421)) (node (lf 6778691653) (lf 7453367415764194721854) (lf 6778691653) (lf 6778691653)) (lf 129207784521898) (lf 8412535036313332006936)) (node (node (lf 55528894308389) (lf 8855464099248444571744) (lf 55528894308389) (lf 55528894308389)) (lf 14966972615) (lf 8121147495) (lf 8855401011470265925660))) (node (node (node (lf 11275468937) (lf 8412553066105004310580) (lf 11275468937) (lf 11275468937)) (node (lf 16040468655) (lf 7231979437793722482700) (lf 16040468655) (lf 16040468655)) (lf 50033349713947) (lf 3211591)) (node (node (lf 47832447000599) (lf 1008906380142968886) (lf 47832447000599) (lf 47832447000599)) (node (lf 3557105689) (lf 8781541979780278698016) (lf 3557105689) (lf 3557105689)) (lf 1603345245797105732) (lf 3506553)) (node (node (lf 2214846491) (lf 126459138850916) (lf 2214846491) (lf 2214846491)) (node (lf 4765294601) (lf 127557845893182) (lf 4765294601) (lf 4765294601)) (lf 132507192090855) (lf 918817894920978456)) (node (node (lf 126455515512999) (lf 6493884492663606050824) (lf 126455515512999) (lf 126455515512999)) (lf 132505178579089) (lf 7986864223) (lf 102265856147496))) (node (node (node (lf 918828892453732493) (lf 7896161325630509187124) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 132503030833321) (lf 6272586621870053474326) (lf 132503030833321) (lf 132503030833321)) (lf 6510338135) (lf 3359063)) (node (node (lf 88520954929301) (lf 12483231802) (lf 88520954929301) (lf 88520954929301)) (node (lf 104466155389082) (lf 127556100014116) (lf 104466155389082) (lf 104466155389082)) (lf 131407277777095) (lf 3539327)) (node (node (lf 12819095703) (lf 1026932873280389196) (lf 12819095703) (lf 12819095703)) (node (lf 129207314784459) (lf 999917877820375110) (lf 129207314784459) (lf 129207314784459)) (lf 1657386792661942320) (lf 8855193845887406506012)) (node (node (lf 128104984289417) (lf 972865489569316872) (lf 128104984289417) (lf 128104984289417)) (lf 1794259) (lf 3178765) (lf 954855488033030184))) (node (node (node (lf 3288604689) (lf 1008905280631341108) (lf 3288604689) (lf 3288604689)) (node (lf 4094074931) (lf 7305766419586253045782) (lf 4094074931) (lf 4094074931)) (lf 1008928926708908190) (lf 3514795)) (node (node (lf 50031738724379) (lf 123158993305676) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015844192414) (lf 1044939578295173158) (lf 105015844192414) (lf 105015844192414)) (lf 128108541542568) (lf 983051)) (node (node (lf 123705863954585) (lf 1026937271326900308) (lf 123705863954585) (lf 123705863954585)) (lf 936861435992506508) (lf 811059) (lf 837755300651417628)) (node (node (lf 102266259734699) (lf 7305766411889671651336) (lf 102266259734699) (lf 102266259734699)) (lf 1761367) (lf 3178785) (lf 8633913990591875072044)))) (node (node (node (node (lf 2483134469) (lf 1008900882584829996) (lf 2483134469) (lf 2483134469)) (node (lf 11812577420) (lf 6493929530858903093260) (lf 11812577420) (lf 11812577420)) (lf 119311441764505) (lf 3178809)) (node (node (lf 46732801155093) (lf 8633995060882726027318) (lf 46732801155093) (lf 46732801155093)) (node (lf 855784546461073558) (lf 7231979445490303877146) (lf 855784546461073558) (lf 855784546461073558)) (lf 6913040483) (lf 3482023)) (node (node (lf 33537050976269) (lf 14362280022) (lf 33537050976269) (lf 33537050976269)) (node (lf 15369674949) (lf 8781532989073698357310) (lf 15369674949) (lf 15369674949)) (lf 7584211051) (lf 112160387203096)) (node (node (lf 88255274414894044227608580) (lf 1053965466160939104) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 1712209) (lf 974935) (lf 8486529180390187106332))) (node (node (node (lf 614411) (lf 116560312827956) (lf 614411) (lf 614411)) (node (lf 12819226791) (lf 1044939576550342668) (lf 12819226791) (lf 12819226791)) (lf 1558295504352788506) (lf 3490121)) (node (node (lf 118209782161559) (lf 1035927977907241014) (lf 118209782161559) (lf 118209782161559)) (node (lf 1405152774043533336) (lf 855775192826560548) (lf 1405152774043533336) (lf 1405152774043533336)) (lf 128108474425541) (lf 3391869)) (node (node (lf 2080595991) (lf 128658296356966) (lf 2080595991) (lf 2080595991)) (node (lf 180324605132808) (lf 972886384317087812) (lf 180324605132808) (lf 180324605132808)) (lf 132507192058031) (lf 8043744270026546003992)) (node (node (lf 1384489) (lf 6124994647185017716744) (lf 1384489) (lf 1384489)) (lf 1080987069898670224) (lf 210014640521278) (lf 116559507521576))) (node (node (node (lf 1302673) (lf 8486457135990288580660) (lf 1302673) (lf 1302673)) (node (lf 1080961229026328720) (lf 8191075027137100775446) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 6376054863) (lf 3359067)) (node (node (lf 119307817394327) (lf 8412670162993851039802) (lf 119307817394327) (lf 119307817394327)) (node (lf 4094124077) (lf 118761215098916) (lf 4094124077) (lf 4094124077)) (lf 131407143297191) (lf 11543085063)) (node (node (lf 1318945) (lf 8043744303011894837332) (lf 1318945) (lf 1318945)) (node (lf 44535388921925) (lf 972891882277961802) (lf 44535388921925) (lf 44535388921925)) (lf 132507192074417) (lf 98966515908636)) (node (node (lf 127554691580040) (lf 792708304429416456) (lf 127554691580040) (lf 127554691580040)) (lf 1531287650685304852) (lf 3162383) (lf 1053934679835361320))) (node (node (node (lf 10805715085) (lf 1035926878395613236) (lf 10805715085) (lf 10805715085)) (node (lf 4094074901) (lf 1044939577221431318) (lf 4094074901) (lf 4094074901)) (lf 53332689952801) (lf 3457381)) (node (node (lf 120409073885339) (lf 131955086458956) (lf 120409073885339) (lf 120409073885339)) (node (lf 1663173) (lf 7231979454286396899370) (lf 1663173) (lf 1663173)) (lf 61030076801099) (lf 85772107743256)) (node (node (lf 123705863905425) (lf 1080980466855444564) (lf 123705863905425) (lf 123705863905425)) (lf 5436465227) (lf 2023635) (lf 119857237147676)) (node (node (lf 1417261) (lf 8781505937789120135176) (lf 1417261) (lf 1417261)) (lf 12618104422856248672278) (lf 3178789) (lf 117659287601196)))) (node (node (node (node (lf 319495) (lf 8855491092258906521644) (lf 319495) (lf 319495)) (node (lf 7449485359) (lf 6272586616372495335436) (lf 7449485359) (lf 7449485359)) (lf 1008925627905638552) (lf 3440955)) (node (node (lf 117110136316053) (lf 8043735279319965663286) (lf 117110136316053) (lf 117110136316053)) (node (lf 1107989974220062870) (lf 972885281986871322) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 15504023779) (lf 3473779)) (node (node (lf 88521223397525) (lf 128657491050586) (lf 88521223397525) (lf 88521223397525)) (node (lf 6912925767) (lf 8781541996272953114686) (lf 6912925767) (lf 6912925767)) (lf 62129856897071) (lf 123155503644696)) (node (node (lf 88858040197222780681601030) (lf 1053968764695822438) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 62128917192781) (lf 7986667575) (lf 1053928082765594652))) (node (node (node (lf 81000834017446539126980612) (lf 125356405981236) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 62125695688749) (lf 7010456383720266088468) (lf 62125695688749) (lf 62125695688749)) (lf 122060489244874) (lf 3391821)) (node (node (lf 117659959230615) (lf 116560715481146) (lf 117659959230615) (lf 117659959230615)) (node (lf 11584834534455804051482) (lf 127554489204772) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 15369781444) (lf 3506557)) (node (node (lf 6375858207) (lf 15704457322) (lf 6375858207) (lf 6375858207)) (node (lf 58829979639883) (lf 8781587035567761784900) (lf 58829979639883) (lf 58829979639883)) (lf 1080995317913796782) (lf 981868289704280088)) (node (node (lf 3288670247) (lf 7305586267904576503816) (lf 3288670247) (lf 3288670247)) (lf 6107603027) (lf 3260675) (lf 125355600674856))) (node (node (node (lf 1695903) (lf 8043744285419708792884) (lf 1695903) (lf 1695903)) (node (lf 3691421747) (lf 999881586956861462) (lf 3691421747) (lf 3691421747)) (lf 123710025195727) (lf 3490139)) (node (node (lf 119307280490633) (lf 8855464078357723643962) (lf 119307280490633) (lf 119307280490633)) (node (lf 4094009373) (lf 7453250308979743342630) (lf 4094009373) (lf 4094009373)) (lf 9076843046387410583718) (lf 12214255627)) (node (node (lf 53328528744465) (lf 8412697198885266473044) (lf 53328528744465) (lf 53328528744465)) (node (lf 1495239061920104516) (lf 127557846040656) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 16175145137) (lf 810733702887145500)) (node (node (lf 58827026571307) (lf 7010510420318724866056) (lf 58827026571307) (lf 58827026571307)) (lf 119311307530389) (lf 3162391) (lf 810742498980167724))) (node (node (node (lf 11879456905) (lf 112162400469046) (lf 11879456905) (lf 11879456905)) (node (lf 1482930) (lf 7674728322658879438870) (lf 1482930) (lf 1482930)) (lf 123710025179345) (lf 3457383)) (node (node (lf 119859250954395) (lf 123159530176596) (lf 119859250954395) (lf 119859250954395)) (node (lf 1728711) (lf 1044939578563608618) (lf 1728711) (lf 1728711)) (lf 1630363545428901930) (lf 94568200896536)) (node (node (lf 1008894837821472912) (lf 1053959968602800214) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 7449731147) (lf 1728691) (lf 128653330300956)) (node (node (lf 33538124898341) (lf 1044942874816839688) (lf 33538124898341) (lf 33538124898341)) (lf 122610110881991) (lf 3211559) (lf 126455380754476)))) (node (node (node (node (lf 79790579942186610048679940) (lf 7896026217641687826484) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7449600047) (lf 118756651335692) (lf 7449600047) (lf 7449600047)) (lf 123159866671256) (lf 3162431)) (node (node (lf 116560313385109) (lf 954863184614424630) (lf 116560313385109) (lf 116560313385109)) (node (lf 8120623157) (lf 7674701306558673305632) (lf 8120623157) (lf 8120623157)) (lf 1892579) (lf 3408249)) (node (node (lf 87971467575436) (lf 126458870415456) (lf 87971467575436) (lf 87971467575436)) (node (lf 15503909063) (lf 8191291221909447508030) (lf 15503909063) (lf 15503909063)) (lf 7449960495) (lf 131951596797976)) (node (node (lf 127005338443943) (lf 936845487368699952) (lf 127005338443943) (lf 127005338443943)) (lf 123709085573325) (lf 135805122822326) (lf 98967321215016))) (node (node (node (lf 112711552966797) (lf 12080578612) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318524526761) (lf 972886381095862292) (lf 97318524526761) (lf 97318524526761)) (lf 999919527894007962) (lf 3391829)) (node (node (lf 2214797335) (lf 125356808634426) (lf 2214797335) (lf 2214797335)) (node (lf 105015911211163) (lf 127555160375332) (lf 105015911211163) (lf 105015911211163)) (lf 13208400242012121219142) (lf 3408255)) (node (node (lf 14966595743) (lf 963882478497087564) (lf 14966595743) (lf 14966595743)) (node (lf 120410416455883) (lf 1044957172494745668) (lf 120410416455883) (lf 120410416455883)) (lf 1974385) (lf 1053925883742339096)) (node (node (lf 3288670217) (lf 7010483398720960593928) (lf 3288670217) (lf 3288670217)) (lf 14698586323) (lf 3178761) (lf 11275272232))) (node (node (node (lf 1140957193) (lf 8412697181293080428596) (lf 1140957193) (lf 1140957193)) (node (lf 12550840499) (lf 1044926383081701398) (lf 12550840499) (lf 12550840499)) (lf 122610245099727) (lf 3408225)) (node (node (lf 972861642219094152) (lf 1080966173204283450) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 11732412989545260630046) (lf 7231979452087373643814) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 128108608659625) (lf 14227767307)) (node (node (lf 10625756950164884619280) (lf 8634085149367948017748) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 114912724082829) (lf 974947) (lf 102265050841116)) (node (node (lf 102816082665643) (lf 6494019600652427411464) (lf 102816082665643) (lf 102816082665643)) (lf 118761551708308) (lf 3277083) (lf 8043600165833586163756))) (node (node (node (lf 14027202705) (lf 123157516910646) (lf 14027202705) (lf 14027202705)) (node (lf 1499191) (lf 8191246163922941165590) (lf 1499191) (lf 1499191)) (lf 123710025113761) (lf 3457387)) (node (node (lf 18143888236557) (lf 131955623329876) (lf 18143888236557) (lf 18143888236557)) (node (lf 1017928978064261316) (lf 972881984928333872) (lf 1017928978064261316) (lf 1017928978064261316)) (lf 131407411765419) (lf 810731503863889944)) (node (node (lf 2886000675) (lf 8855473103149164445786) (lf 2886000675) (lf 2886000675)) (lf 14966989007) (lf 958549) (lf 8412670146501176623132)) (node (node (lf 11068316686594672508964) (lf 972891877848776712) (lf 11068316686594672508964) (lf 11068316686594672508964)) (lf 135804653068439) (lf 3195179) (lf 8855355984270085161004))))))
set_option maxRecDepth 524288 in
private def p26817 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10ba60fc06f00b51a4633b8690983b180c1a645c7827e01f42e34621893a14022eac5d50c420b7a534c69314d1306e22f83c3086d17260a080f2886310c407a415b806a17240ad4c1984be03ca606c0771819305e1e18455086d3056112824e98270be417b857898230ef41ee4c0f827a0ba2606c1c7004d302e12e82768c13182413a4beb829202ca5f3c07b09120eaa35ec2e90d730bac13082c88b9b173401a4179829605e235bc53b0a72127428345e980ee00922edc52900b517262e485e8846718e41ab4179846605e20cdc28717ce176c0cd46b586fe11a2358cbeb02b51abe12c82b48d570df41d546a3846614ea34dcb8f06711a3e2fd85db17cd1a16326856a8bdb01b401345cd8b9a17b40ac468380e60d8c02244ab85e60bc42bc42978d660a3e332847083330d5c31d86b282ff0a3c2b88296809b01ac0264037805200da00bc0170331007e10c817e8027004c00f43398afa12aa074c02b01d1065e00b8196806b00a401a4319805e0ce200cc0190631066e00b819a8157005405540a9802a02a233ac39706ad09d62c0827487a715fc1e943d18afe0f421e7c57f079d0cee017833a879b15fc1e644ad8afa12b2253c57d094d12a62be84a88c9f1a8c327466d8d4619d2325c6a30c9518ae351862a8ccf1a8c33646378d621aba312c6b10c6d184634d86108c3b189430e460b8c4a182a2f2c6250bc9199633386648caf199c32b464d8cce1932322c6670c8918ee333863a8c5f199c31745e38cce178a33fc68f0cfd19de34786768c731a3c31c462d8d1e18b2337c68f0cdd16de35e85b68cf31af433c46738d7a19ca32dc65b0d0917ce32d85f28cb31a0c32c45ed8d0617b22f8c6ab0be1169635c85a48d671adc2d246af8d5e1692356c6ad0b491a6635a85a48d2f1acc2d2456b8d3215aa348c6970ad516de348856a800f16dc00345fb802e17ea5f3c085002a2f9a604c06d00492f7e09d80c7016518160b585b48c031a3c30045ff8932141a2e5c6050bfd0336066807500490136026846f0b95296e2338469100b0f0c21e462380fa0eb2310c65b0c45000614380008bf317e434d86208d270a0c1428a5a8c63111c40240bd810602f2213c42716f9013603583710099174e2e9804c8c4f0a8c46345fd882200922e3c37f00b500de2e380368bb311ec203415f8bb2057a2fdc21917bd177631386ab0c6116fe124805a8b7313bc5be41b580a609420ccc5b90331001635886930ad5000e00981b50016007a000c0130002196c2fe8197000a000c2df4001802617142ee80008b9717ec0af45c78b8e01322e1c5c30b95301e1dc84430855076e01681da980b1afc30ac6b10c2917662ec85ea980716142228ba09803088c0d24bff8b4a1a7c35886ae8047013c0114bfd8a16136a2dec5bd0c892fee35f86518d621942350c6a30d4117562ea804c97f3193433386c48c7f1ac431f4bf78b1e111c2d74bf584b60b6c15b46bb8d7a1aec5e84bf38702016a5f8c06d00812fbe027804097db1a6c2fc4beb8bd6170e34d85c28c271af4309460385de0db22e4c6ab0b9108f6301823c96fb15ac2d28b7d0d212fa62fb85ae972b15ec354cbd10bef16945be86ba83bb2db4334417f805a005c0bf8b9503ba17dc35585fe8b9f005c5ca45c78b9e1aa42e345d18ba201325cac17f0331000600f80010151181635586048fa70dec02d460f8c1e01322ebc5d70099176634d85d88c1f176434d85d08baf174c5ca80a8855f14643e940bd802a09c405e82af0152183c35485d68bbf1a0c2ef4be7825e02a22fac6a90be92f960338bdb82b201342fdcbdb0bcd176e2ed86830bf516fe054801f0bae1aa42df4be380ce2f725f0c6bf0cf71ac433d45b98bfa01342dc85d497bf05fc0cb4bdd8476180e026860317b71aa42e7468d8a8a16ee2dd868c97b316142d68b6f96de1682173c44508e10b96173805505c92e861cc8ba08b7b16f43534bd782a611ca5eac0af05292f4e2c385a097a316142d746078d62181a5e7c09317952f362c9831707d92f2e12e8278979301642344bc78b2216ba5e2c09907bd2f0e12f8278978311c431f86b10cbd2efe0b4809502392ef61de840f171b02541ef46098b4a2e343044bbb84be025c13c4695862e2d2a327c6950ad5190635186408bc3193c35e85e0803b00744dd4bb98cae199c30d4bb78c7a2ed635e864e9767193c35e869c976315ac32986a30d292ebe1f6863d0c8f1af43234bad83d20b1a5d5c6a30c112ea611481e8974f0c441b24ba5868e0d925d1c5ab0a861aec35e8686974316845cfc47107631a84351866087530ea402983b0973b15fc1da83cc973716cc2754b99809e014c233461f8d52187a5cbc07501a600925cac6830bb52e4e12f8276972315f42568b8f8b4a19b45c6c6a30d6505e61c5805a82e705e40278172971701540ba440980f6093a201c4090ade100a5c4c37f075e013c233446585da100a231c46500ae118a5c3c079004d11fe09f847f06fe119a5c2c57704ed2e0e19a8b8188522dfe2d2864f16fb1af43564b7b8d3e19ae358866a83ff07fc5bcc5a50c021a3c35a4b778aee15bc5bac1a105292dce19a842e96e3133c5b44b6f8d3a2db635e86ba96d71de416888c496d308a40d64b6788862d961dc842896c70e4c5af45a18af616825b0c395073225125afc3170659) (q (ReplayFast.packedGroup 6 0x288e2c68d42800306e40004a1d944628724d6c40f1359361603c802494670e3c51949fd93fa2d2235ec50f0d7933061128cc0886705142194d4f80e2353a693c13b1a4d133e11884ce886305142184d838452079a6c0cd75008935fe1a683bf1afb0bbc1f14d7b81de10ea6bcc0ef1aef10e42bb82c89aeb01440f44d73871608b402d4d71872e11c26b7c189040135b60778d549ad709841484d69811e328a6b3c187095135962ba84d69ac715dc14a4d6184be0b12023c073008d357e45b82d10ed53576168876c9ab70c2465d4d5985aa0b5c3eb4b3180fe01ec245460f982616742cd860e94670ca459845cf80ee09420cbca050b9e2d22009ca3313ee0026004801282f705ec10e81969aaf01b40214d55877e10e25b7c14501e500d62c28b6f0b55004e02f80350025354e0628065002510ce1c1843308cd14de25083450a0114d629a80590a6d35460f182089a9f08140204d4d876e0f326a5c69f076e352a00bc17b002d32d665a84748b9b01842e64d4b8c7e0f32598cb3106562d126a4c2130ba527162b983e2938727044e28325138526e619289b89a8f32dc2a14d45892e12c26a1c515097d35062de85a08c5f18bc1964a9b8ae2102a4fec3271675173e1948b56843308642e749ad8b3a2a6a00bc1b1002d0d4e4fe835313591ac6077865a80071ac40014d3f8b6e1a7269ec497096534ee2b9856d080d18be31786a69a7313ac2748497096d136624784a689ab13642b684d49a6f10dc07a4d358ad2158c1f64d338b0a16aa698c3470a0134be01f836c9a5b06242564685891e1a12695c0ef023934a664082768d0b164c3428bcc802f084c00b4001818200025edc1ed0cb70984162463380a6014429e452582562f6a18cc3190a4a196c3194d27818e02d2692c33f1835306607c811e84f7306413d4d238d3219fc2794d218cfe195268fc0b5053134761de8d1b8b3a15e268cc3071a2f12442534d15815e1674689c3c3086e0bd42054d11860a129a687c13d19651af622286bd0aca15842798be10b551af622286bd1a0134361838c76879715941e583389a170d1c1b54d0986ae18ec3384d078d3218e41ad4d058b3a1002681c36d09060f72647c50f0922323c2794d01888a10a267fc50d092613ca67ec03f041533ee2098c7a99f3021c13e4cf7846a151267ac6670d150f8618083e099e7191c1f745958b2a124c5be4ce98afe33a2678c3950a852856247857d16f928466788a15069e2842678c35106a629da677ccb508e533b627081ac8ad715ac675c645079933a612d82db06e9339e04b827c99cb18dc671c69f19c316142d04cdf8aea09da66ec08702412aee2068c64822716942f28112944707e40f88a22943b28740fa8aba99b712442544cd9866a13ca578c1d909e92b5e19a842894c70edc1e7428983b20cd45788a6305122b5a66bc49103b2335619a84f899a700240094cd18d3216ec2a14ccf8cfe1862346c68d0d3128e634c8a1b8cde129a50cc5f70b590dd61678374940f28645038a390206286a50cca19150d3336222842a99972a4455080ff145933262de83ce98ff16ec34c4c4398861a5a5ffcc7f079928de2bd8bfe943328dc0848a18940f03f407f8a06998f08a40d34cc58abe15941f64a9b815e0ef41ee82ed080d177628c86370d7e330a1bac1d90d5a184c15a433b96ce110c328865f08e500661ba80190bba0cea547ca9b01fe2a3a514c34f06aa28a2661c58d0b59330603d813d00b532fe1c4832293c732fc4f181b915b932fe0db81bf13b91aee35d869c997b0f0c6264bc5881a0ef45e24cbb89220ce265cc545196f16ec3524bfb97f610aa267c4cf0359170e097808501d100d62e18034996b19943594cb38456016a2e5c49f0477166c2bc421180a6014429c41db842208ec2e581da9963050405c4caf87ee183e1c38322815704a430780aa995b13d4655c2d903aa0b0a35ec6570d8a195433f850f09e60af62af85aa84a70ba415e86bc849b094c028824c995307642878af8889b113428e85aa994f00fc0914a5d850a2972652c48f0951328e1da83ce993b0ed464e4ca1888e2fdc2398c9f8cca1b1264ecbf7079e19043604c9b812609e264cc3c30871325e28785ac992b19fc62c4c9384560baa648c3bf07b9323e2538c8d8cce19f2645c235191300fc1074c8798fe0f4a31ac63506b1321634c85bb0a91320e0398044990315d425b4c7f8c8a1aca63ec44508e531ee1df83de98f30d1c60b4c778c7e19ac2538565079931d61df83e298e7142c2d54c718c4a197a27bc6ad0cf213da637c0af0b3a102a636c59d052531ae1de83e098d31a64633c67f09f131961de83de98c703bc630c3470879317e18884b698bb1674057829298b7078c1644c598a1e13da62bc4990a0131561a384368c6b19e431a4c538cbe11c2628c30107b9313e2ce80af081e1012626c0ef0871312e222842c98933084623c3b7188b194c621c641079d310611582e8987f19e43564c3d871e11c261dc3cf079a021c180812306da053c1c7847498730efc21b45bf848216fa61bc16d02ca016a61ac09904f530ce04881129863078c2814c2f893212ca5ffcbff0b4130b60f182c2985718e432a4c2984be0b0a613c25905713096017802d18452b8e04c827c94d31a8433e469394d21a4c1438ae29847124427c4c21876e) (ReplayFast.packedGroup 6 0x7b219dc34304ce0cec3aac2fd0ea70bbc25b475185fa0bbc258433b83aa0ccc3a8857f0d5a2ed419d8d911a86209c42f80e70ea50cee41488610eaa039c610426786860754199833b04ce25fc6d14c4590923824428497f843a25fc16a8daf0ede31641db8e230cf9262e1db8dfb1c46194a4bfc78d1c4220ea3c6ce11107d087610e883c84cf0cec0ea83331c5e1604133878d187e23f2498cc3f12d91e362c081d5066637bc4b546f188221002133ce2f0b02077c19d834304ce07541998e350de230fc3c68497122e0edc670869f0c7e37d41e6478d922e0edc3c3869f0c7e0f3c3c4c0910eed1e1e5e9892e8de3389417a8333126a1e243c6849712320edc670869f0c7e19441e783cd08520244047830108961e1c37884b10b32104471984028f1b160448c8e3112611e264bf80910f1a36f43c4497f8b0225fc24b8ce10d3e18fc6fa83d292ff25fc1db8e31131631146fd497f92fe38e66c784fa9c6f1a846704e358b0207541998939187e24da719c4db015e137c0d24e318b1a146427d8e311ba719fc16c8dd29c630edc249858d09f619f4340864f0cae095470b8c209c5f0ccc0ea833b1b8e20ec61f883c9c5b14545ec4e298ad20f3a70ec3d11beb0c0425b4db9876e19f434086410cae3872133c33b068607541998e291c5e37d42c089951b7216047168c3f0ede099c3b949958b022654708c2d50ef537d66e38c6718b2143c33e867f0d8620fc2c285ad05b220dc4198df509220edc0728e109c5f20f43bc8e2d85aa3732714c83b11fa36bc7148daf1c5716046724e298b02264c4c18797076e024434b86411c4f0c1c1e84e25870a14e2133cc590b0a12441db867d04ce193a711c64104de0f3a710cd8f18b1387e16a8ce49c3b308408283ce9c3716046c887729c330b6470bc0e5058938562478a38988f311c6fd49878b02261a5bfcb7f1bf5384e07282d91c23193c12a82c49c1f1a242a14e0d892631a2705c58d0a2a16aa704c8530d7a212a703c07f04a1381617182929c0720d441e86bd1065380616a876f0d7a1de26ffc2d50edd087616a877880030874000401d814e00726fec445088e253a6c9c50f1b250cee19e833a9bf70edc6804df9906620bc41a883f1b7b0edc6808bb3976633826d0c3cd07da0c942384d9d848e36d26c5c3b7176f34045db83cc989307541bb469592d21a544a94b3f860e31dc34f45e18122023c377433b8bc20cea51eca3d131d178617785e086770bbc17e84b706750e8e1d181df00b6343c09d8a9b058928f62228982947715c416243a3874e0db219dc34307460bec0ef82f503aa0ccc107803d00b616cc51d814f1a1e04ec1628bdb0ae2102c19d8d8b147a36f219dc83510660cec4184a3b86660d0c05083a3041e077c01e805b0b66075462482e31476362c2c08b3f04ae22046ce87589477075451d4c4983be07541628bdb04aa28ec6c58b3f8b0236f459f8c339b46209259fc581167e1dbc3bd8773076e16142488bb11a012cfe2c082d51b22366a51dcdc7107620cc3a78837106a30cc2228d910202041451d4a3d8b0228f46c882d50ede0cec3b64a3d92260cec48345e1840a15641b643a38686039417782fd0bc2368451e8df70b020e8c17781d506660db42aa8dbd167e23e46d18d90967f31243b78773088a0c1c59f4c498b020b540488d911892244a51ecda105de0bf451e8df7896237a62aa836c947b0e8c05082ef147919765da865c947b1ddc490892911fa245c0488445060e28f26d0c0e505de0bf40ea833310760db461985550961319e6d18da0986737d441743a3874630722f0c34301ca0bbc17e81d5066600c425b8de90b6630cc2f082d51b7a1dbc3b98c67189517862c08d91123a1dcc47c85e1122530ce6d78777124223f448b85e1989617846194de983aa371c41d8de91b4637d641988371842319e2488c670ca937a66f4883a9be702e40704df1859a309a6e4cdc909f537be61f88fe92bf16cc4af4ded862e12fa27dc4930a3213ea6f5c50f0069375e223847289ef36446eb84f69bd3364441b4de7860e2e726f2c301071e0db26f1c3cf1bc319143538ce09bbf02941f74ddd8a1e2f624cacd91187e26526edc58119ca24da6ecc29f0eb1375e28788689bab19fc6e9c6c30b59374641a874f106232740858ca09b9f0a7c0bf88849b9b16046d84dcb84ae3726327867c9b8f15ec2bf88549b8b14546614dc38272016a6e0c235041d32562c08c3e930f36fc6c88699192a261a6decdbd1b7f0b543b84dbd923a16046c840ab802a02aa6a1c5a50d32187433f8d429b7729a45e947c58f8a0aa44b34db99b46364434c8c9512c9323664684a89b6f0aa43a14db5926e36ce15487ba9b63364461f892a9b5f0b543bb4dad8aae12ca6d5c69f0b411d6e151875a9b5307b4110820e9b4f208c168874e9b4b08b42ad4da3905e0b543b54da1909a21446cfc57d1b21367616a8d909b3724b46ccc29f1101365e11481ec9b2b01440f646958a321a52602c2db17ea30142d6482591fa364447c4751909a1d4441288510afa12441688c689b2714644364d91892231a26c7ca6919c1363616682d50ebd044e2bf82d50122044a6c5c9371b130a7c4424d87845a14e26a1c4f90ace124415c8826987f30fc62c4377907e20ec41b8ce1092229a427c431986ee0c620adc06102b5))) (q (q (ReplayFast.packedGroup 6 0x31045eb82fd104e365c17a8779083a0ddc1ae835f05f60f8c065817f04c615e42cf8de909a91a1634f865116cd168e1bd83ae86ef2f5c3bc834309ee0bf44138d9705ea075419985a306ee363434288531b3e136c2cd8d9890a736346cf88c712361e4c4c480e712bd1a1619981d51b1a367c20e878f1882209c6cb8c590ade15dc1488d9a8b471de427b83430f1e31044138d9705ea20ec429856f0ae615dc26d86850522168a429c4f710762f5c3bc878f104e365c64a82f505fa136c2cd8852992b10744138c588d0b16044c788dd132625dc4c18997088e09641dc868498b3365c0f6822105de156c1f184e701ae072245ec59909b5214e49b85a38172373a27bc4f7007e2f5c17783c107c6025468185a308391c5e15587168b4713dc01f82ef0782340c2da83a3807e0f040ef82f505de34bc1bd83a700b603ac1d1811e89ef22f41a181d506661de442985a30b6613da4c3c44b0851168e1a183c10b46214c0ea83331c0616044c38e011b61214e1e0885317ae104c4ca4c538b1e112c5f44bd7878230ea429c5b5078216cc429477987822f5c61d45a38ef20d0c4298c3b17ae316420e8c3b17ae168c0ef81d506660bf4177833d07c6035406580d718a6053417182bb0af2160c62482d50ee61db43ac876f0922308c1dc8dca98b31de44298c3b17ae0ccc0ea8d9f106e077c20e82ef067a0f8c06a80cb01ae314c0a682e31b35214e1a18c3b126e0ccc429891698a7016c2df803d074e02025ebc40f132b026c6be486380ae0baa429c7771242161422285a10d3e1a9c328866510be2f5c207871c876311cc1d885a08ef30f0445e83431876214c0ea83331766314c20684f789ee218c4ca82d50ede1de43b6850f089600d2431c83f1b1e218a27bcdcd09ed314e42985b498770bbc1ee4bb392ca376c41d485f922e2d9c4854853868603940ea83330b6622f442f83771b7e0b543bd88530edd25966d7883a90bf16cc42f83331b3e039448e895f925a214c48948bd86220bf425b485f8b6603941998921126e245c429cbb3189513de27b8d9f0af621aa19dc57b0afa21aa133c057016501f61a1826700fa0cec01f878f01f2048408f8605013d20962bf869718d219042468e1c8f230b34462478f80aa07b23adc14305d11d463288c528c370b34463433b80fa099c0ea8333067620bc3ad8581116e0b34412433b8686099c01f807d0b660bd40ea83330afe0cec3c788530f221d4427184dd10d20edc30d88bd10be247a434c2a90f651e462bf803f03aa0ccc434861b123a1e4445e48538b660cec2bf878f12360edc0ea833310a61d4426e88c71266217e12c895e90a7075419988c7125a1e461668d90867700fc199885f122d01f6133834303be1e44429896500fa16d419d8c2785561c42498c29f10f101f64b289310f22077c0ea83330b6a0cec4bf807d18b22f6e155871e92ff0aac38a496b853e21f24b2c9011262077c0ea8333123601f462c8938926324c447e496385561c72498c791126e077c01f8333122e186c49082ab0e3a0cee01f816b0676120c46bc2ef1a5d0cee08f833b091521861e983cd04e20f2a429c34304ce1e440ef82f503aa0ccc3ad886111ae214c49888f9007e075424884f90d0219fc32b86c312c616cc47b4963888a34046258b671a662f441d980e511e6146416c8121023e23ec5ed859917be102a498c03f066601f430d8c230b662472429c901066601f4611833310a616cc4c44853876e11146fd86530ca2190432f885291af1d6c48d88f505ea21a60ea833310d2244c24884f90cfa388c1d983b5053e0aac481887d18de1c52434c58103aa0ccc6c8891290c30d0c133891711fa16cc01f833310bf186c490485388e60f3c0a7884d810e329a3c8c1df03aa1e443ad883b106620bc199807d18b220f219dc37b074a0cea3c8c1df03aa0ccc3c8883b10be218c33d807d0d122134430885290c713e42488c5910d1217e42f886318b22184468c6790d0d01f61db803f066619f434086410cae30840728121010e0f441808d2f06f601f2430c50f191e150c180838f1a5d1f16160857880fb048408f809f00fa1e560b1805a8f2320bc3c7c5b3007e0ccc3c1c8330c3620d23b2c1a109a91d862af85a08eb70c343a3c03f1bd20bf425847458d3e1a9c31f86651875186e1db8dfb0ca61944320865f1875186632b86c50b550cee075805a84cf099c19d86179b1a369a27dc82301ce1d3a19dc34304ce209c6cb82f503aa0ccc19d858109f618643a287610ea2185c61f85810f061d941db825912be1e5424b84df09b61e643a3859b0eb5185e2c08c3f118a039c61386170c361a8432b8c2119c225ba3c0c59908011d862c08d91187e25943c8886111ad1d160ea8333192a246230cc34304ce0cec30c877709f616040ea83331186039c61386170c361a8432b8c21085e25ac2b085a1126118661a1891689f716044138d9705ea075419987550f0236444898745119e1dfc0738c270c3219fc27d896309aa13843e247458eaa1e0419981d50b02364448988271b2e0bd41db88d10ec209644af878f09aa13843a282a90f25257e249858d1b91234619981d50b02364443088be8f030754199891712fe23443c080e7184e186c32b8c4b12bd25fe48b81d50eee0ccc461886181ce30845dc8c26905319143384827845a) (ReplayFast.packedGroup 6 0x37ec4c0410798ce03ec08386a9020a043c2d9833305aa02442bf8d8d1b221a5c35681d517562ed46dc818904ea095416480e51842246a6dcc80d1bf6203a6c6c57f13122dfc4be4c679c760412504c57f1c89209613082c91b1a03d2083c10f020a03ec1a6805700b2041c35c468185521eda083c1d50666209416a81d51b3e03ec6334105907e03ec2bf810f1b7204143548e311c89041607d8333069a0164029805705de010c050810503aa1ae2082cc231b3e1a044198657184220b408281070612282235cc0f50d7136e608783331c6a20cc41b8789107236e471946b98d720b1a72dc67d0cce329272cc1d5184537366e686709cab111c2d54e4f853e1f62482c6a50cee12fa087c10f120a3954727876a9caf124c28c8dec9cab241407d8da31202394e2bd8ce49ca30a7c44c4d798cf638ca482ce51021e24147278d790afe0ccc3bb874905a61a6433f8e330f121dd26d0c6650c9a19142c783b5088e3682728cd79021e393c3a74e3784c2166c14a4d79821e24146bc8d59066638da71cc28507dd38de2bf89370d3219fc7198e298f1224ca6bcce3b1c7135a61e18d04989301540b84bff8afe2ffa5bac57f1ad21aca482cc4916ea043c49b892d0afe0ccc4828d7903aa1ff441f82d31b212416496857f0eae1d3416981890d3219bc4828cba98932dd40878c491c6e16cc3bb80ef197a10e42bb87f9121638a44904e378b6631245ba810f1c6e393e0778d79087215dc725c2c5045607a271bce371c96393616987489c9715fc72087489c6f1dcc0778cbd087215dc3fa891d120e38a616282d3088e0b645ca4c4996ea0ccc3a78c491af12dd60878e3716ea38a2304c609116138a6494809105aa15fc3fc81890d2e2eac3208e289c93167405784049ad319146b44b75821e38dc5ba892d05aa15fc34b86670ffa391e0c4830719750b2e07282d905952dd60878e370666024416a857f16ea366434b8bab0c820a7c71e87d896eb0b542bf826116ea391634b86671a312dd604882d50afe1a5c34c82a90556190433f87b70e32328c71989071c8a249a125c0af16e9090e125824300b535ae5d48d6a9c8b02bc0d0859d0529390e14f888a9c8306246bb47dd853e1f72706ce0d0d2d38fe34c867f1c651f6e14f87da9c7b0624714ce2904e938ee16a8e349c73043c71bc83f0fa20b5c71ac57f19c938ce249851909e538c616b87d09c5f199c2544e2185a61fb270dcc230cfa38363338d108c13095c3044e098b3635aa701c03316f20802700c0330d6618ec1ac4def9a460baa498c901086b24c4417410f886a043c41789010552372c3d74db7830e082412387be886b16cc21a810f106a24946e58db585521ed221ac10f086a372c4aecdb5107510d6087895d08da372c21a877b1b6e1d3a691c0510482010c1054435821e15fc69182f512ba10d4478883f01220b54359864506060f4a21acdcb0afe10d404882d50d660aa4155829f0c8a1e8c37a8ca3079e1ec41d98c6e886b372c3cf84350546207221ac4351b6338dc36044358b0a098416482c3086a0b646d885ad1bd3146441c4ddb80e6010a6e8c4a71b9f2dec6704dcd8c8a0f4a6e5c247041136c613082c305b236c44188dd1088e2e526e4c2470ab536c62cd8d9d880236742054c3398ee338a3ddc2a30f3d043e08787bb03aa25743c488fd1b460ccc61985810666383447d4c339b8e383442747bb98661eec49b4d9d815e107a3ddcd23021e30cc41d8d9d12ba0aa43dd84e31b5f074c6ab820e9867043c61981d512ba0ccc3c488250ef638e43ba48258afe0b540488c690aca20926d3c2a90f5930ce08781d5107e30cc3c4883898670ccc71c4789892e1374259410f83aa2574199810f0b0230cc08781d51a462574199878912ca0b543b9876918460c2433e86810cce18ec6ad8359030e00c410782470e851e2608781d51a4625741998da71b3e23b418487890b02321a6d3c10f03aa25741998c679252160463486b30aca19141e780911c35043e1998d2312ba0754633857f105a20dc3a7883b0612308c6c8867d0d02190431d83d3021e0d626c7c59909a12ec613085ca9537111c677495d81de255617d8438920b0c1c3b946a98d5201f410683610412155c25c46b981ea1ae2354c5b300fa348c17a83331b5e0bec6c689051b4620bc2c088fd15361aa44aa895d12c222644a884910b0a095c1dc8b7c8d5316043544a9b9762050c0a38a9b05912ec616182c70ae2050420546a991ea1aa422282d90d660b1c32b80e50859241603e8daf1a460bec17a83330afe2ec46d38db11b1e0b640a18147059215c420589049b1f369c16380e51b1d36c66d38d8f01ca0b1c16482d9028e15c4205857f0d661ab432b8b6d1bf62fdc4814da79b4e36fa6c6c26105c60b0a5d8cd231b5e0bec03e82f517620b640a18147059215c42058d8c97630ccc1618255107620d42bf8837092220fc4198585076e2ec46fd4daf80fa36bc16382c904c20bac12082089b5f348c07a46a991ea240422286a8920b244462989049b4f0b544c5876e9b1f15fc10680310d66044c32b8c210edd363641a857f106620c4222858f1ba22fa26bec35f0ab2082a6bbc4911a872e3c2544d2380fa0cfc6bb80f1192b16fc1044c5999ca20fa4afc4911a45214e02780f48f1f0d743bcc3c107b90dde2d984f70f1e)) (q (ReplayFast.packedGroup 6 0x2ea416143e980fa16cc62c83c107d200fc5eb82ef06da0e8e1f18d7d012a0e8c20e43e980fa030c62c868105ea0ccc27b83e9092220946dd883919c21a7c33d84f30a1608241238557180213521f4c83707820c443c483dd104a0bf44ca840f0b3e33842bc86a50d3a095433b883916da16142bd84930a32356c2db84bf07d220c262cc07d0d0216cc62c87551b22363c41b83c1066636ec2c284911ba5363e17a833305de1e3c2aa855105f60bf41f180951b1e10726e9c83905de0bd4199836d07c6046417e8e1b0a1614bc2798dd31759386e6f7857109b635e45d4822f058d363e6dd8d8f107136461308d911bde0f04177836d02320f8a6f7ce4b05913646177878f05f60bf41f18d1d1b1b025420e4c598d0231623b2c29f05561c02340c5b301861a0417e82fb069a0e1402b805905ea0ccc3b28d9119c6124433d8c2303aa36343358d1111d531a615586f694772ec41758a3b1af11d9606182ef05fa0bec70d807d0eca0f8c04a82a905561c6437a84e309611dc61c984708edf15a4680476586661dc43b9876f0f12111471a87748d031a0403e80c31c3631a43b2803f09ee08323b2c5b30922161419982f51bde0a7c6c88e6d088a397c28582a91cde39ac3cd87650fb139ae2488e6a9cdf15ec08287f69cdb124473587f09bdf12446f74e6b831212a46e4c66f0d4a1682634c49100fa16cc1998c6909ee35f43b8876f1b22111415487751cbe1d0c28584e11b9131a6248807d0b6615ec1998db90d2e1ab45da87710ede1d241e08d0103121d1e2b48e328d0316cc03e8e1b018639ac63484f70e8e33f4123868098d315ec1998755122624743fa844505a61ab45ca8bb505b2312c68080e50aca31a41634e6b8eaa1dca3a3c3110e8d39a61308d1c9ccf1ae4634c1d518d1399616c82c69cc315945c14e5b8aea0b0a71fc6971c672eac333827506ee0ce26c8c57b0a323644136895e98770efc61d4d919cb638ca061c07d1ada030c6c8883f0ef61e242c0833305aa38fc4994e1f89c612e270cc49709ba12c26c8c0c31b2201f46b683330f1236ec3ba4d919c36030c19987891b7620e2061c0c31b2220fc70c8581020a1ff270ccd911259373e2488dce9bdf1fcc6e7c1891b9e12a26dbc2ab0e313646061807d1b2235b46dc8e529b23030c03e8d6d18b337e462c4c95854a207262cc57b18b10dde180808707c5030e061807d077e10e40788d6d06ee3252691c26105c20b0a64ac33f1929030e03e83bf1ada0ccc70c85811a4624b43bd849105aa31a434b895f03aa2eac33385191b6e24cc65d8d91060222241f1825701853766719898c9b230efc5d84d239c3201f470f807d1ada36641df843901e23764199858105ea0b544af8d9f0a1614640ea8d231bde0b0c2b885751af2364200bc067002d387e6b68333077e386c6dd8bb10ee9386e2c08e1e9c3320fc03e8d6d05ea0efc21c80f1066638644168837103a398470d8d231bde0b0c2b885751af2398e2a982089c37124419981d51c3539862488585107237a47198be1050619f433684c09c3301f41df83331b762ec441c410f9c322f4203ec07d021e23f25f0c5191c662f846614e5d9092212c71d884e9c83077c67e4e3b888a38d2087c07d021e38ec2d988f511ee111419987891c6a23ea71dc5b300fa38ec08783331c82124447a890111ee111471a88fb1cbe142c72e4b9f973e338272fc4f317c234ca72ec07d05ea0a7c15488790f5e1d9627087649c9b091c1074e4180fa23e26ddcdbb1c6538ee03e882e9c6b38cc5f08d5a99d70c1c338cd1919d619c2718c3b7076a25c2704c189030e1e6a6fcce310e9d36e616a8e4c85030a041f74d91853e220a342c6850b4136365d882eb058615c46bcc4d109b613840d2407d8b6601f40878917126e24841998dbc988f0c245ff4b37860e0f32061c08704e901f62d9810f018601f43c48333166e15fc62387f305a6319e34c867f1c66247a623c57f13161fc416986990cfe311a59bc833106a37ec2228b370cae21bc3628d5a966f37ec22286570d8a37a469948438d662df4322826b079d01f6061884318ce2494087833300fa0d341bd838505de1e2459b8dfb088a195c36289331ab714642c685aa966f26044a1851906060e4c59b4c6798ce0ccc3c48ce10d3e35e448f4c67821e0ccc4c5878919c21a7c33d8c479c662452421c10f066637e23f0c3b717fd1f7e14f87e08f070a7c3ef46a9861231da226c1a11c1104161698e4081871aa4082810f0666030c3c18843131611343f94a0984d62df24c5c57f1315210e2bf898b12391e0e3f88913089b0b4c50440c390661f4441b883f0da61b4441a85851bf6111462386550cae194433f86c50cbe308c2268bd108e611c40eb80c300d21492354c10f0f06210c03ec6a900fa2dfe01f820c90870ccc4218925125a246c6fd86530caa199c33f8c2303aa23c46db8d5a9087210c48883b7123a319c47348438afe210c4c5c98b16fd210e48984911b1a23923c1c10f1086043c19986a9007e1e0a421c333108621ac4228865076e319a421c8370922210c1db8c671059210e4218d8d86123742633c309079a190c31c867f06b2308c01881d5041904160878105066616cc41d89210122311c48b410781ca0b1a082c10505aa15fc087833318ce041c3c485b30d5a2ed433c8e33131a) (ReplayFast.packedGroup 6 0x2ffa738c58118e2056471088f711fa23d440588e08477125c11d498b85a61ae45b387eb0fe20cd44c54ccd876e3332737c30d096d39ae26f84b29ccf13dc41f47bb8f762072732c57b0b0e124c69f8bd29cc312cc2ba8dee98e316d41868c709c7f25ec1db89609c370f444b04dd39a8e3636444829b0f7d351e154829f0f45320615486f498e312e42aa875506c91a5620a869512d91aee35d8ce0977f0aa43d74ba7870611a25a3c3b517fd280e5018b4706522d525c4c11d196203725a8c0b502fd0566429881302b20efc077887185de10f20acc5b502b2204c1888789106a20b41c98b5110e2219443784451c7d2d465a884710cc21a845e9883896a311144194995812a2efc02281209283124c28684f4903f162c2c4881e8cbb11c432e842c91cf0f746c683e290a7097c61a4817888e111442b4813893612da405c3351b75202609e811c866f0cdc4bd47ff901a301c403478795422c742378b248dd3162c2c4887a8d7b0bd41a6826784ce102a30fc7650c3e2222331c11d024201bc0bb461f853a1c8214cc995053105660ac83bf01de10f41778c811bdd147e2878d3282b30c3c0ac43378b0226444a2880f066a0b4c1ca819882b3214c30f866308c60ef422083dd07ee05644738787066e1ba448d4337866e39bc169880110360cd435e43378b0a0cdc169851f066a204c24b82fe8f0f239c4298e1b1cd6246a0acc853056624843c38159130620641698e6e8f0f386c49b466386222e9c6e98b888c3f198c18888e70c3e1e1c2c084f7123636ec19a88f08f0f187c49b428f8d66111c147461f8cc60c4418088e710a60acc3c383a902b2187c374c7ff1c560b4c405850f072e1ba23ffc9410a1e0e64374cd4719c1187e2c28445066e0b4c28f85e7866a2d4228fcba10ffd0cde22285850b0203ec6dd86ad0d662fa40178335066e2db43328d3308e211cc155850f0a3e01a4374852482b3160407d815910120b4c67241598b0a1604222881705a61ab43598be919de2db4332829f055604ac6998471043e01a416f81590c3e179a3c3c78718e239842c086b30cca239473384470ee138ee2498519195a330a638c4451c760b4c3f5833507260d5c63884709c7711142c2858101f636ec35686b317d200bc19a833716da1994699851f19de11c415586d9073614923c3c58116ce1a5c35087890f0d198e3318e3b123530f62fb85aa8cc738ec4738853088a39ac73782d316ce198c73286bd066a1faa331cba7187a0e3c33185bb0ff6143c2a14e6f9cd611142c086990d5a1acc33f8b6d176a199461e8e6f1b760cd44a6850f0b5616c42af856105b213d4215810783aa041a737c5810d661994222899b1ae2252a61ecc3d174d39b62b98c5e9cd711142c08e191ba613dc3568b6d126e36ec6ad83351291399e1558715177a240a732c4450ffe0cd41d48b5187262d4272fc59b0342125c26f84d29c77214c47385b51c37374c70c8e1b1c76397c730c2d30fe1397e2c086ad16da0aac38a8915177a356c725c447120538ee2228e3b05a61fac3fb8e3f866a38d271dc4450b0236ec356833516da356c4754e1b9c3e36ca1d7c381075d33762fb8d5a987f0cd461f86990d5a075433f8b6d19ba0b0a473c8e70b69319e2258d32922314542a148e79222214c70d89210fe6319c19a88e69c67249414f887e98cf0b4c2c0878918cd386e1888dd3974e155425c485390a60e0c2198467175b01540a58bac90a709944294813888a1af471a88129b771ab45da86990cfe11146258d0101ca15942b084f917d207547324d91888e00d2217c0e5085d261e1dc898699bb0b6466e482584c2209266ec50f09e6157c2d642018b021a5c34c8bab0c0209d4100803119b935ae043814f023931660c48b909807329433786a517a52ece3258652902f300c40b485f8b0e28da429c5b5018716cc42980c31075214e06189370186248442982ef05fa0bec061807d0666217c5d9896497af02cc205485f8b021ab45da885f1cd236225d9c3e3012a258a5b3c2d30ff1235e15f829090a701f40618d6d17651b1616987f68d730b4c3f943e985a60b9e0c48e3e818716cc06182e705de0bf417d834d070a01641f482f506661ae44328867088a38d44378e19176235e443588210ae2166442d8b670caa195c33f86c5184632ac5e346b981860fa417382ef05fa0bec1a6838500b20bd403e83330d722f5c1f18095123631644928e3b12651ae606182e7069a160402b805907d20ccc35c81d51c221d546cf891b128e262473384451cc11e3e5d5876f8ace09d21d1c2d30e990b9e1f4883f00fa0f04173876f11ae01f417783a30f1d1dbe03e83e901860f043b748259ad60b0a3b7c4f70b020ccc3aa892d09221a5c3568bb5123624943b78e330d0306243fe44f785a61ff2173c07d07d2030c199868105ce13dc70885810d5a2ed448d8925088a3404625856101ca39945f442e79b72160431b865f104a0bbc48d892505ce0db45f7804100a2214c6c7c2eb17590b9e1c782e6904b0ccc6dc8d9f03aa20926bec071008128ee225844512e51a061f4875512590fa62d9868101860fa417782fd05f60d341c2805905ea01f41998a3b17ae0f8c04a8dbb107231665d88d790b32107251dc2fd05f60d341c2805700b20bd419980f51066316451d883898b338d42228834932b)))) (q (q (ReplayFast.packedGroup 6 0x9dc03e8834821f112c08742bd86160f8a10acbf907dd01f610a807d057a1a1c360844516ce0a7c38a8b95110a0b6462e46c18afa2d9c2228b950d66242c16c86571c2e301a343c21500fa0af436082a9088a1a1c5de8dcf0f361fb41db8e4f021e16745e98bd503421fda343c4450d0e1c565ca861f05b22092360c44518e21fbc1dc810f19c11a1e1698c6883f7143c0fd410f8d3e1a743288b6d021e10aa125c1d50cf6390a10acb9310760854125807d057a2e4c22286870b3a36c44c78bd08d0f2ef420bcc950df5092e15e8b9319c620bc3358d18842b01f415e8b93042a108440b858510620ee412582d905860b145d480e5082e0a06052817e849735ac0728dee842b124403e8421057a2e4c2be881f102e207441883b902662fdc16c82c501ca0a1420b4201842a01ac5ee41338d7e1b04002864b050101f6100807d057a2e4c61588330fe20b4c2be859d0d3219fc15482ab122e04cc3d9824b0e2908061008ca10fe21a1c0c4820119420af42c28899122d080615e85850d0e08043f882d30afa1a5c5d586b30c8a23d448b89031c7a12441da8a0884030af40778e2b058a0b241d982d903aa08043f687ef088e2fdc5ca8e230d810806169818901de15f410086970ace38ba343cb930d0e3284419474799e61a72343cb9310662e4c07782c505b220c4646882e80fb0af45c98687057a2e4c3a3807c8d0f25ac0778d77197901f615e8b9312d603bc3438bad087601f42da4747994225aa15ec7471b762e4c2be8e470b3a37bc41f84f70d66195c15e8ba911ad391e0838747177a2e4c3ffc61f107d1d1e6dd8421020e2e4c2be883f09ee1a5c3568bb5088a0af40ea8e4701ca1ffc2158189076615943a34e478afa18dc35f82c505b2314c2d788070ac608026ddcdef01de246a6bbc4610d0d0a6605a890f1ad60b6414c47c387721f0a44ecbbd12ed1cae39582a5113920962ce8824931f0b644124107800e24b408389249043095c2c8864e820f1ff44c78901172635dc12a8261126e246c2be8e670d5a2ed466680e5076e12445be8dbb020e16442788201104135de49b89011726263c733857d0d5a1a643378bb51bde03946668e4710c9263e5c98c2b018f03bc2bb857104c238ac626843d08c2363c028898f06860bd473b8045023e03540634d3f8b3a2f52615c0ef1bdd2ece72787d092d725ac41941fb8afa07ec31b86ad1aee1a2433c854516f707c472141fb83f61a24335867b19b607dc721423d80d6150410b823c92a334fc2d048998b422dec66d47518c7e1d423e1c597014e110c20b4729849e01c403d811e8cb30c542684417976610aa00ec4170e5225443e1801d1131174e615835688a7174c32c84529ad7163c1dc844b17f616ba35cc6b91069263e0bb898e99430efc7154c9d83ba336a646cca11ad6327215ec44505860b2416c80e517d215842154107888a15fc31b81070d7e0af2083c4450c6e1ab435f8bb50cf216c466684f505b2041a0fdc4910a8a07cc0fd8c8d1c8508060c482008c631114318472f888a111c3974e4b888a392a6eacdd51c87124427a4e3f85a61fd2063c0c7080d38ae0778c4d087a2eb45d34e1b971e345a6ecc3071a9935061db8cea97672ecc1f74c21984233fe69084f2996b0f444148d16995b06246524c9391f220bc3f68c718afa0412622c57d1aed2f0641484ac8ce30c243384bb7880a101c1c3846697070e541ab498f813e04724c5c05308d1001e5c98006922b0ccc67f48a780ae0eaa452c2a30e0122361c1834c90a308e42a2484b878a15e2420ce3b12291f7e22283b704be1f7c32986c1199a2f4407282d91ac11f7e32087508fbb0ccc18083648ea31d441e747db976a10aa3c1c4450dd91d4604382788ddb0c0c1c98bc11a991bae1818bfe8d0f0b2464982c48cbb14542a245dd8d121a1c33d8b6d0b5616c42af8cac89df143c2c885aa800f001c0778def0aee1d5421e44958b1235045ce442786062e7219bc91102b332dc5e94133922a177428c84931959001e003865c81131d446804007866e31c40ac87dd000e02241698133101a20644008359876e0cd41818bb682670b4c3c18133076e111471186610ee104ce16987da8113160471586b30c8a02244a1830307260f4c65a8d07010e053c074c031024502262c086ad16da1acc32b8ccd01120c0c3f040898b02252c4498dbb0b22111412b842709de16aa003c1590fba03ec00382d30fbe203a003c58105661acc31d86450cae210445389450dda1bac71f897b131e376412b83030b222e0c5be833506b2386c0998495001a022407485df000d21062c086b30c8a0a7c44688a510170c0c6a647dd90821f7444b829f12b51f7640582d30fba200a405c581109625b4405893c90971604721829f10162272420ce5112c10cde19b865d98e2197441a88331082194c41d882d066a37ea420c6411a9a0c0c416465d82b22104424885110960cd42228393188a3974730865c866f31c44c583369bb3251471f897b16e6263a19bc1591cea160413084f7066e37646f74e77823a048403780449bb31acc32b80e5199a246a19bc5810d5a19e4359865702b2251471f897b131e0cd41818b731bb20cdc730c0e509ba398273ac58112b625844b68803127a0b4c4054e71876e2dca1fec3fd0af1262e2c08c711ce2262c6724e738ac2) (q (ReplayFast.packedGroup 6 0x1e0c4174825933e32123ddcc3700b600e460c45dd8bba20ca3b2c81d05b6208a38ac4350e291ca61818b328e2b363441f45df83c62dfa2e1c49903c61d4c28344359a8e1eea14cc2d318b107ee1b4833d1839041653b89b5065229ca063c105018e07ec2bb826105320f7c04a85c2882f101c5f5840085330414003841303f6098406382990eca001c130843483f7001c2d981fa8497124468841fb818e0a64082857d0496105c0fd83e519c20c0434f866b1a2e263c31b41fb812a258c2ef8095055607ec37b45df812a2f6a20bc24b018e0a64082857d082e227424887150bbe0f9238ac491012a1ca441e8ce10d3e19ac68b830107ba15bc45187148e530ef41ee85df8602374220bc2991076092c0638299020a338434f866b1a2e0c041f28095082d092e08280070826103406385df0496258a2efc105000e10340638299107630ac41988d70bbb112c41845c3853213e63b28416849730ac155824b0e3e1c4c2ee86f6886b104c20b427383aa13e2063c0070b66031a08bc0ef0879031e4128105086a098406383bd0b3a12ac1ee40c7886a098414c8e670afa30ac0638105086a09845c78c2b0532399c412857d1412240c08b895107c9045e14c8b8f086a09840828c2b0afa399c5048903104a001c04a81170b860394075893504e60f742cd8301197619a45b686791c7624ca2e1c261058a047c1718c83008a0e942454117800e098407d82b30912120408d81171a4e0b141648a8914aa2b445678a1f05c22ea4015812f0b8600541b880630e522acc2ef8d4915792e5604a8b66971f04144128b7b87822dce18583dc96cf0f041ef4a0990e6219461f8844886b041414c8825086a2ef43ff4435941210d465887ff012a037221ac43502392826003816b0ffd263e5b3883a904b001c2d98824926b098449a49178b1a25d2481ce671205209608280070532104c41282610ffd13e619984f8904b001c0828825058a103420980eb016a0b0c5d4829902fe1ffa446c051009e0baa412c299111a041400382611049223616c888d05c6245c6f7495186022e3c65d49358ade09ca48bc0e5000e041423c8d6d0532399c206857d122e031e4c180c712ed245e08280070532399c209840d107e240c13985831272327464b49038afa062440380c71019223608280070532209620987fe8d0306240c3879c89e71a0441f4435812a1ffa1b0c49109e50a66429810484e70a6448d410586c209cc12f82610fb610d4139826104be09541b08105104a223246bcdeb107904165d9857d12d60edc08284910afa20742c58950886b0d84139825f04c210d2421c22505d51f6e6c4883a84e709cc2d9800684e70d8413b8c2b04e615f441e88ff049624d43fd82d3076e1614248884284e730ac1b082770afa092c3ed83b7113a15f40fd87d10b0a3394670889904e63322451c2d91bb9227641d8b6719c91f6e64988fc8497245c48c850f17b2338416c869f04960b0a35ec3b7076a240a211c50f197233821b0c0070b660d82074c08701d10d863ed826104be09542be83611cce2234211891b076e1f84184894b1126124435e488d800e09842bb80ef189a1164240811f1b1e1b060288044884715f4401896d10aa227c4b7895b05a6124435e850f0afa18dc4af86bf084613ba35ec59116f90d8600383610fe6097c480891b076e1b0435e436184c2097c12a882506c2124449b43619cce15f448d83610c122df2412c57701de0d0c21e481f8a1a37b23f9c45519791f7e3358e0e8fb724dc61589010d83350448d46bd860e20ec5b38bfe8d0f1f6c35646098b1e164445145dd8a1e163c22585ab0bba1afc64e85450cf62dea2b5c58f08960ee45fd85aa874b014c2354361876e0ee44a942e7874a0e7c02d40c788961b0203ecd2116e5001e003807d123a031c03e800705ce15ac063807d000e0d845de86090c3f36dc41b4609986a0d862b580c700fa001c6158361020e16742bd87f5106e244c1698585088a263c5f4456b9856031c2bd807d000e15ac61a80c700fa001c615857b06c215ae41b8e3f120e244c72586c086c323e43ef891285cf098412f81079b3220da063c07d000e24b203ec107018e01f41308e32820f031c03e825f1069031e03e80c705ce041c1308d88820f0b9c08380c700fa098412a85770afa22c440c82d30b220d844c1844517d20fa434b8285053a1594325873f07de22721b0c0c710320b4c0c4810700fa09842bb857d01de38ac626843d08be0d840438608820f0b9c03e8261020e031c6c442e780fa031c12f883a8267223435e40c782660b9c03e8261018e2ef430f826104be20745de825f054a1bea063c07d05ce09840638e4f018e373c17340c780fa04cc063825f05ce098412a896b092215f42c2882f076e0c1c2b540c784be1a1c0634133904a01f412f826105ce1fcc40b881f092209542be896b106220741dc80050266192471c8bc687d315f41f4482585ce01f41308dcf1c9d10b62798d2108591a1e5de82610aee35b4077843d08c2363c02881770686011408f42e78ffa1a1c27b8107092201f412a85770afa0b9a3f9c07d0aee38aa1b0c3e302420d846bf468780fa097c41f407d80fa248403e87f3104a373c343482580fa24923f8c599093e15e238ac2c3058a2ea40758d1e8d830ee43598c530cae0b6470b842a8d0f) (ReplayFast.packedGroup 6 0x22400e8bb3041d25c6293852f03d922962ac8368827304e407c4869947625c44bd484b84c21b023dac9690a3225b237dc3c505fd1bd61308d3e8d83167442542af841a083c12081ec811302246468089003a0abc1888bfb062215cc6fb42af8b6602241578a55177a2274733883f11e2243c2c0869587260a3a157c2af0b662272157c6fb177a066467083930d4e1994238844717a102263c486c1011216cc3fe8695000e302c15746958b661b0424c8695096d1b060448c0b01122acc2abc5570f4617de15286f48aaf0ab445240898b6602220cccda71059022638a801d113a155c52a89010332022400386c1123617dc22084471a2a243a360c4450bef17dc3fe4089967a0ccc1a3891b076e11146c58de5011106662ab8e6716be066400389370d3219fc49987fd118e14642498af08333155c44e8e6716be23c464987b503320ccc62c4557913a1c5400e85571572212465c88690d8211042238d1517a132e644e84450d812ae6423889d167a0ccc1a38dbd10d321a44194557913a155c55c88491976211c3608bf9088e32e265dc7151a2a11043604cb98606238a55cc7b51571328612e85ca993b115464c4b3d967a30ba3dac0070eaa1ed264ac09519f5324e480830311e1323604c8c87861e2bb61e083e2957b149c28145f7926e240449988c71ab615fc16785f68d2b1a541778c588d2b126425b830d05de0bc434a4199872606622d4c5a916152ae624c875318b12896319855a9443052c1624a1f943e2bb451281f91579287e50f81f103fa288250fca1f03ea2ae2640c8050d6a10ea59ecc570a9a0da20bbc09302ed2ce624d830d096116a659c85a9167931c61e18d1a914f013c4534b2b828202d2237caa3164211bc5954c6f828202ca634c14301f1316662b84990fa91abe16686ae987f08ac0f64c2b81320f8c13cc57704f1307614a8291028e02d25fdc3e3012a21221d2c04f07492d7e2c08dc6922f163c48b4a73893212da46bc0af1a7e31b4451c22f034d212652a86fb91461bec156879e8f070d0c1b246ed8aaa0d92230c46101db03b421c401d8936007425b46c199c200d434e8bdb16da36cc1548d5b0f71155e44e878311ae211c15487b30f5a155c376401d861e00742d986c1000e0bbc3dac84918ad1b0600e8b93007e0bc417785b306021c5413084ab0b3a2fe434ac11711ad058e07582e302c602b40a645578f6a11143d9401d8f120072157cbfb1201007600e81ef16be00740f782af185e1a0c2ad863314e50abe2ab85b3003a07bc157830f05de12bc1808c0b04fa2acc1728a09010e107c34a899f0d810abe2d982ef055e1c52481c9030f452fee44488c719d224da34ac1eb0faa315a157c30f003a07bc34a82ae97f3338434f863f108e0f341da8bd190622efe15487b0908f2efc41746c195fe2b140f88af48d2b0c3436081a6855f00740f782af14e617fe028804f05d10abe186801d055e07bc18085ed008a0144027805300de0bb417881e70bfe18cc4238e6714aa2b3c0718695010e2d462bf8c86908f16142d0869f0d3a18fc323884716a2228c682844117b600d2423cacf01c611a4043843707a62efc42342af882a2b3c20f401d803a0abc5afc07114e70c3402242af855e1cc2501ccdf09651f56283852b03cd1cc624d84b2855f0bbc00e82af18162acc50487d9054a1bda157c30d16be00740228051009e014c17482ed0b660c3c1574631886e03e2157c89d0e2a0bc40d3817f14e60abc50184370c621cc43cd42af8e2a11042348acf14aa228c01a82af0fa92d7e2a58c56940716741768d9c92070b6c3d347a98462069a397c5ab0b1a24ca00ec2ef061e0072331c8c705b6222215cc39308e900763d48b5f093612cc2ab85b3083e0bc417683010bda08240ea8cc703da155402a805904560ae405a8469140605fc21b872f12062824152808717f6007215cc41f0572046404f8a5b18162f4215cc66304fa240c0728a551512110415c4971888e25c25e8c0b308051ea63d482091767126c6d64a73882a0fe453947a996be2ecc02c81ec8573338401a869f0d3a2f6c5e8861516da36cc15482b91ab61ea25e8cbdb04b22fe25d9cbb3012a0f041ef8413176602542f683c107be2ef46638bd1086e00e44818c1d023a036c05680f8983b033c687817e97a3118c5d684689767331c5af803f007217b417682f103da015411585b307562ecc21e843702322f442344bfb910a14644414bf99186146446042b9859a0ae25edcde910752f46567890291b7237428c88da9767119c559871514e631bc5018e4b113b227441a4b5f96be0bbc62b4bad81da058c08e4b5f9092209c731484989322d7a423c3d3108e213c4248b8f8772112c5e64b5f8a9612ca46bc8d712492c0e1e28e488b6316c46618981088a2632568c03f06d12b3e057817e9567024c13e4a899a0a167453bc577052129ce20f8c6f082924d60b5848a91af24d446b4735872a2d7a398cad103762c0a397c72f0e6a112c3984a55907e1efc1538720941322243df82a10e4126d65ec899f99c216f41e98951916e0b6c43c401d99c200d434f863f07a637f400e493592361114492490384fa1c5245dc8bb089622e2304c5850c111e560b4879491af23c448d86ed1201228e1558c808f7b0aa43de489d9b6a2492394c3930e511e0e41a8833105a))) (q (q (ReplayFast.packedGroup 6 0x1682777c41317193bb607386869c1b15f42478e0c9687104420149f993f22d0a775c09107a5044604881109dd320f4443829f12713b9e77389990a32266a773c50f0a2a265a772c343061a0daa771c4930a3213025bcc12d02561aea101c2d700662de41014ee1891e382c6dc8a228fbf143c3ef8d1695af141c280853b845a14ea528c51515ad28361ed809e941729445058a0c9dbf0bbc60b4edd84b20b3413a48a38526228c14a476f85b2110462c460784b60012254c1890cd6181c3b784a890c30c1c4304edb860e2d4275aceb509a53b661808e989c1f12842834a758116023c3b549f388860a5a3afc4c91c1d1d263a482cf0ebd27c64f9835113e129865088a7494a300c45058a5103fa2982624c05118913b5e27781dd83ba345a667c1d912810df622d848b06fa100a482c317120a2f4a27ac09704f309e41ef42b589ea333c15a406f80de010a684c305092234246884bd58b3206845ea80af0aee0c7c2034ed585de141a4e9cab7037206cc4e940ed88b203b2769c1e703d608b429b4ed1872e150a702c0ad04c238126c5c5271b15176e29585da9d9f0c242534ecd8ac2310a765c49f063e1342764c39519a1293e13080f893933b2452780c113913b2606280bf13793b1e2b78577052533d618b84c493f327d419589f895af123c67a45d3866a174c56b49c785e614024ddc9bb138d3b161808dc89d870ef473a4c65881e3192700c2d71c01380e16b8e029d8314342a14ba784c22e9a087c3b9021d36ee3098dba9d7f076412d82db059e0ad21e6c3b506120f325d3cc4d022e28845d34ebd83c6141a75dc3470a0d3ae61b2836b00e6010275bc8690b553ad62ba856d05213ace38082db0e153ac629a853b070a141a2f9c3410c4117162f985c49d5f131c17684e505f212da5f9c07f17e53ab627f882697e7089c5f94eab899a069a754c07700b53a9e1c5853883e3070401341b1836207c400f45d98bb2102a4ffc039024527d64ff89f506522cca4ffc325064e27fa752c70f105a0aac47845b18b5a16142d84ea39d3e0b3c4114a5391020b6c45f4a4d8fb20b6c3f241ab83a606aa4e3c9c701822932507c48f0985282e50581f903e2283a505ca0b03ea294a750c9010ef6024441f40b1816216742024e9f85a60b343f240838106005274ec0af082936f62938dbc956f2adc0de89dc9b3f0b240a182c29acb059c245479f8f3e38243db40ff81fe056a2b5c0e70ad527de194832513ed33fe1cb847493bf0cd46cf426380d6098a214c33519fe10a24afc57d12bd269e2b8857509a126960d081d088570ee421549a3934a277c4d181f1134d277e0fa81f9139d27362b88d64934b26944e681fd13bd3a6e0d0824709c2072a4e2c311138a317a74cc5891b913a5e1e38b6e9b93372468b4c8f86da0da41808333191d0cfe19f8457086d3a560f18d511d270834748c07100853a3e16b86369d1b136c17a8500977f2efc487435f86be01cc1bd83ac9d170d8c02147578f0a023c3ab4e8980e2048a216c33508593a1e2c882db05a22862742c49d0a053a0e122820e9d0300e41074e7f846a346a73ec395190934761488295028e347405a4e7b84aa09da73cc3bf16df10f45b784369cef31dc6d54e7586220f72735c3471af530ce1818c32944305145104e63877a39862ce80af080d08562c782150b5d397620983e4989f0ef46274e519b9234625d7cb9d076a2eba727c2db04b60ad256bc3b915ad393628784f4957b127455e4e4786be320a71ec5270c4129de2b78a769c730df41914add9c7206cc0dd8adc9c732afc0db8ab69c6706840e547a18afe18da3cec7cd0f4206243ce41838306061443549bb817e03144dd4e2f82562922715c07f0759285e0278057075900b612d82b6805700b40158a1684c705f40f881da82bf098c25540a9825202fc0af80a895c30a1c570422984520692011c023016511c61bc837308e1388e24b8e6a9c2f30240e44e0f846206aa6fec877053e20b26fcc0af01c111ce22184729bef127c18f84d69bc70ed46f14ded8afa28dc2af8d429bd702645e54de98b0e14642d542fd8ae60bf421e4de5872a0c1467ac54319ea129a6e7c3071b8f372425646918d2212fa6dec49d09a536ee0ea86ae86e30dc409b82009b7319dc3614db7872a2442317c62f0b4136d61a584369b672da40e54db185a218da6d6c06b06e22f7268dc67f1a352ee65dc842a9b4f07940ef80069b3b08a402d4d8789fe361a6ccc07306be010a6c7c4990a05363631f86289b1712746184195832a13026c4c3330a0135fe0738c069aef096416682b69a930ed41f64ae1850a2b8259ac3271669351e22086ba9a4f142c5ec4d218aea15b414a45b784b216da68fc2550b6d346e72181d50411343e31f8b9c99f730c40f18e5a8baf00fc1b5433b9b7237e2032c58106750136096804c802b00542eb400380ca000a0bdc28302f5327e2388c9f0b5d33ce12381d299cb15f431b4cdf8b1216822dec5bd084d332620983de997b015402b8538997700fc72649fd93fa281265cc2ab1071324e27184b298b302bc724857718d901b603680448963126c18784b097f7138c617401d803a2ece2718730967b38cc41a47ff89f21ffa578c5750ada0a4a48bc585122d2ae61db83d094ab035c0e842e982960ba24bdc59b09ad022604a8c86803b) (ReplayFast.packedGroup 6 0x3c9a7bac40f077a2dca7b9c14508d13dc67b588809edf16142d64f6d88820e3c49a479b85ae1e6a7b5c2a50e3138fe71f88369ed3091c10788ab9812074a39cc29f106d135645582a50e71134e24f84d2864314b419084d49ecf01b40914cc7848a00840e94a25998e28927b2c7950245228e2ba88a2968702bc5a14f639dde239a6d2ca77086d309e1308e3a8b8b0bb4203418f8b8a063a512c1a7044608221d7c211075d1ea6613882e81630ef420680b08dfb01cc512408d811a1bf2110ccc70f52140a0f4c1e904423692512c04300e228927b0c0ad05c605fa7afcc0f02fd392e2ba856d1145247e725891e9ebb103c7614f5b80a6015c0ba4cb999721c6a623c3b5188d3d663fa82cf117d1fde3fb82cf11813d5e16a809118853d561238d509ea70eec00a47498e920b4416b87e496572cac0bf4f51877a102a230c3c308c12e1e5c380e09e9f2bc4268498b809e262a687cd0f0d7d0a5606782949e9b11a40a2843c9e970f1c21b4f49866630e27a3c24703953bc60b58ef087eb0c5405283f49ad311546b4429188960ee4148829505b2029410a4eb58b3608941138eb49e8b0b5441b4ca1878e32827a1c3c50fe13d0613185429e7f0c7c3c0447b88f635b227ac41309e93cf62068c109e770b5c672440588aa101279cc2cf19c93cde1a585009e4b00fc08f4ef7888a2fa25fac0e70d5a184c5fa4ea982d604740a080dc9cff035413e4cd78a6214cc02d4a398afa28e203ec0e7077201f466b47c381ce1f0a5e5c6690cf2390a5c5c097179526ae11f89a9848a016a1aac051171505c6029805702e10d4e2508508869f284406089a906a60d3c1aa89aa827304e40904e5b9dee34ba2f4c1cf0bd2072a404c1cb1d52073a0a1c1431011168e68b83010b4537562508c309ba30bd426d4dc785ea10fa6e1c0f3087536d60498ca6885f00fc2eb8121066610ba6a3c5bb1cfe15122d1cd2f0bae322403f85a29a5731841a382bf1c1d32de0f18e5b1d79296e1c58a5a88f711ec63d4c4d878e36d22bcc4a10af130d60ba8df296af00e479442af878e313209cc1390245092601f8c890482092465381211b860e84568834107060abc5e180c280f701ec110825093e3168465b8cf0935327c44d4481f8926207a5a6c3b5188517362478dd087bf0b646a34161876a181a0aec09907be30d2006c00d0b99012e0b0804b02b920a6183848f1bce20a42534b458a32375250dc48f143511ee23d8d2a95c32b845334adb837e2b6a4e7c1b7139d270605f89c094bf0a141418a5e966b3c945734a8d9a6215cc62a43eb87d629b22cbc57d1c2911ce2cb84729403079c28149f793ee280459a8b4494932a341438a4894673b9c59643df8aee0f7a116c5010a0e08b40f349fb860a371a4fbca3313ee27ea1d3c3a1074e016a58dc3171699144628883910a852bde5968b1b09e22bda42ec4111ac921666cb8208902f205c42c885c9693013c05940a996762d241928b56810b0e942454067810a019c0544d3b81ce35aa203c59d080e34ec79ac5770d813cce2be857f12cd0fae59283eb16251ec643d890f05461ec2798c3b911e92a061e385788c4f0b4443a86270f4d2986440892d05461eda509c7430eb20a8c3bd4a1194222984509835515013cbe2878b289aa706f46a94f2d893211fc56b4f2b9d7a0e146184e2f905a0b543b44a878d7e382a040c02102de0202522c939026b1c7c155883c82632da40e4412f826204bc0948135150d04c652281270262292a522ce2f14893ca60f1820a90b3112c42c4a6997a629a44a04f27818630e2792c28714dd10161e184049e4712841a585089e433c1c07b4e758aee30d2736c3091b9a3b3a70dc5710aea134a6c6c04106d10cb65ce8d8d0659334e2478d10977339b473a44fb89f620ca4bfc57d1c351bfe37f869e80c70bb41ee403780c600da42ac97f106502c622e80b08eaf0754742450583c2141223fc5330c4100b607383b7177200b202fc05f19a5119623f8464806f0d441b7803688cb0ef423283dc8dff18fc531408b8dfe1d5c046808b10a91bfe39686f301221bfa78fc82317ea2072084c7a10cbe15fc181839316a211d40848d069e3b2db46614f1b8e9e1bbc155877a9e3323ec28c88fc9e2f070c6cb82069e2b37f447843f987f2172464c4f138c3e24b2788c5750ae2365c41384d287db0ee422583ec978f0b6c5e34f0f859a18da786c393173d174e22183930ba53c2e61c891a9e1316146e4411185aa0442771c58d1dc539562c78e549e0f0d0c74b4a0f8b0e283a063c4a3018d35be1698d6e9d97166476541f180ee07c2751c1ef1d453c16064809a804703240114e63881e398a6fbc5991bed361e1c28d8682f706cc0bd4e8b823601ba015c029005505060a080f880e701cc745472f9a661cba11ec373047920862c088209ac70bb417b83e29a6f25ac48d4c69877a2ef469b4b2f857e31a24fcc56f1ac527d64fa89f9165d304e2b68575182539de1848e769e07025c6324f018af61a5c51b86670abe34423b0c7710cbe198433586a10ec23442739ce73146d3bfe2bd86369dfb34346714efb8a16397a77cc2f518713bde11a8ef5871e1522544c31503222a2264fc447193d3bce3568613005911ce22382db17d10406603810108e5377e1d98ddf1d8d310e2bf8c429de3025407147478e8e)) (q (ReplayFast.packedGroup 6 0x162c37782a502c213e425a8c8d0dba28dc36f858b0b421a745b6869f0cf618fc30a81f31d7e1c6e12f8bc30fe6021c531884083e71fb447f88fb084607cc53446df800e3a8a36ecc8d0b16168434e8b6d0d4a16ec33b869f0c7e06bc0f7819505bb3d0469441958b1623fc36e86df11f6108c6ee851f05ba06546d68ec08e1f323420f8d2904ee0bb42b88f7e8e1723dc47f88fb07323b0237bcf8f10711bbe15284e3140613e2155c6f705561f42152c70b0dde0a946ae8e528e173dac37784f9096a162c06382a50e361bdc3858eb303b22d12377cf6b09f21c3c2c5857b0b421a7c15286ef172636c4385470f89f222ac2c582a517263ea473b870e9e33091c78c8d1a91573e4c27c88ab0b160a947b58f711aba28da7b8cec51855385e2868ed0915712d470b85e916d206b411f88aa9eb3097c34f866b1a2e0c0433d84b51b9636cc0ea8c230666092c376869d16da1a7c33d8e3b11d5385e38984e48fcf092c717415782ae2f720b0c161110a05847ca471d89c636ca389c2470e3d146e2488dc9060209ca111c22303590586374871d0b421a7c374857b09f2058428d887910f6220c1da84930c0f39ec002451b8af61c6c15284930e221c4c1da860717261c2a0cac4930a36065238ec71d15c613e23cdc7e71c7d1d8e2868cf08e3f08241078b691c2d1c763b1879b0b421a9433b869f0af61bbc38e871f1d1e1f6238fc4f904ee097c441888510f6207c38f82471f451c763cd82a50e361c7438984930a322412377cf7b0ddd3cce4188839103e20f262fc49b18bd3bc67c5833a9d6b088c75a45b78b0216da766c4131de10fb62c783ec89530b4c25443d987b2027a42ec45d10b9354e11284088017002c6a94e758af63cca61fc2bb187d0af61e082bc9bd715f434b455d8aba3b32476cc991265207e2c9881e90b30b4c3ec47e7818e3a7a139cb7f04e6175a3b1c4b509f11d2e3a582d7059e1d8a3a5c7e705a21d2a25ac4b51ca6388c5598b9319ce1ddc6af88bf0b4739442b08cea896b302c72985a3096a23b40038f7d0b16394c2d184b511da001c3fc8deb10b239447118f589bd737ac04c8e751efa0f8c2c583011b920c3c7ac44b59ca6168c5c981610e922f1442c8c0b1efa162c2d0869f0c7e34347ac84df092e12d47a0c3011a8b33e41e948598fda0b3c45b472b89be35122d1cc0b1c463dc47a088ed0e562e4c60588590b461a7c2d085610b1621e467588848b4719ac68688fd0496168c4704f4195c623b65c98e530fca302c476472b82c22e4c7a088591816388c7b88c0b19c606bc68688fd0e5623fa7a0cc0b1e2f16641de840d082e0bb46084e83854a357637782d70ded347e3ac82d70fb11d46248875091db0a94461c87505a21d623f2c6ef05a21c2a392cd5d11710586729872517261fe40b0859b04ba068460e41618dd2168434f863f02c23d6426f8497096a0c0418787e5059e22dc5ce88b88fcb1fb45ce87ee82c31ba42d0869d0d3e3df43a4857b1b9212441808c2b02c20b3c45b8751117105862bd87ed0fde05843f24751876a347c3a847f98ff20b3c461476b8fda0b5c3b548a98a1e27c2447c7691cee357a392cb9310b21c923b4c8b505a21da23bbc8c305a21dda392cb931816388c4768fad0b0a06bc2d0869d16da1c9444788a911fe39dc47748a98e5639dc741472b9e8221e2392c5850e4a1cac73b8f6b1151223e44784d496d7168434f866b1a1a092c47048ed95c623b2447ca53192d1c9639282a5111d23b660585851726388c72988bf16d623b47288d5e91db2e4c42c88ed181602dc7d24b6b8e3a0a94442485989c22162476c5851ca6168434f866b17262dac71188bf1f5e09dc47685750ae2168435285bb0d3e18941828cf1072a18bc1ad850b062a00c426d8f17134d3ebe5b58e23117e302c0d7824b1d073d0443b493b833e08fc0e4488b807a3a0a391c307060a222c39180a712753e6e2cc85751f353eb613e8fa901393eae1078fa704193ea65bf8c891f4f08fc0f64fa38412365c7d14fa598160b9413b8ae30aee3c8418585b51a060f7401e8483090e11e41b2814d067a016c0cf823f1f47072460480251b2a081a7d0c23f03953e7e61b811c90b3091c42c8c09041d22ae45582069f3b110401a4f9b863e136a3f8c3c30fe1225627a88949f330c2c6154f97863e3dfa7cac2a50e393e4e15287109e83162c2d086a50b761a7c33d88990922377428784231c9a0b6c7a047a18f4223ca7c8c6e9146d3cc679888f29d7f0a9475f4f8f859a2302362c6c510713886710882e9f17001c74f46598a16196245fcf8b117d1e463c8883c9f1b32f47538bd69f170b443b94f89812e2aea7c3c4551f013bb61dc844b1dd93e161688bf48eeb20e416a87749f073d143b94539870214e278fc2e502e60532078c0f1114210ec2bb8a20914303c421e485990b207320e8c0c3087506ae0d581d08f37161c45044fb89f63c7a3a1c79b0e853266441829f1071100e1e18c99086e172417a84029d7f3afc3804f8188c20f0c5eb4f7f8aee105a7bec875059e1f62751c2a50e3a1c2c37b8ce90e213a7e74f8ea30fa13dee15287589d7f1c7437b8ebf0e153de615187a6914316242c588a08e370a9438d46fd848e387c37e820e9b67091c6d98dca9e9311047a447fb8ff60b4c41e471f910e0a9438f4f778882) (ReplayFast.packedGroup 6 0xfc59e893112d60edc3a285a08b7f118469285bf1911100e2088c1708aa391c49a421d85461eb2006c51b0e3e04040ab800d0822162c37b821d0fce100c5c987690b421a7c352863f0b761c94405488394262e4c313440388aa2e4c20147e78b66003210ec6f7001a162c71785a10d4a16ec2d9872504391bde0ab8ab3001a1c7c080858b02ae1f9c00e85a108221a7c31f867b0dee13bc405c8ff11de202c48c44ef8d3a2db435285bb0a1e13bc7b685428def305c22a83c30dee0bd43c046f78fe6305c3c889150ded1f9e78a858b0e721d561828dc88e3f1c7c006810102ae3e242d9857b053e18dc416883d0d121c9238fc00d02023cf41808157177a3e247178edf0b66087439283950d1218941ab833512d51bf65c98d5e87c301bc071400d8b160f8400687e70dfa1d5451b858b0e921dac2d0869f0c7e1c7a3aac6fd02023c0c0ab46fd801a14462c58ef1146d00360ab83e1001a1d443f3858b0a2100362c58a370b16168435386650d4a16ec34f863f0c4a1f9c0f783e10202055c05d8e2f02161bf46d18303001a0f4a37ece2f02160e4c0ab840f110610d471186fd0eea1d541d48ec1169e0cd448c410b9b7e20d2006c77107260ae41ad810b0019220e207830f192121064708d4d11c91f9e38d83e08f3f16fc740805a801b04b4006471b803a16d21f0c58b146e1e7c080871b02ae0f843d0cb93117d0f862c585a10d3e0f845c9888e87c3103c1f0479f8e361e6e55981568e371c6c2c58739126239dc6fe471b8b1628dc0ab8101177a162c2d0869f0cd61c6a3bcc16b1b691d4604b8c8687c315ec04b8e7b07c11c7e5e1808707a6126c6fa470b84ee15d473746fd9c46138c37e44498bda3034107419583aa29a2080c58b032a0404224871f0e16144238fc71f08691c962878cf08e3f11243a88e230b160a7c7748c9910621434303c49312091126224871f0c0e241c53088f9076a12d44938e7b1cc9181e151871f089206542c587510af61de46d58607076a1e845c987248ef3124447988ff0f5e12d447d850d12091d462d981008c0f124430346bd8d7a3cc238fc44902021c2e27a81568893162c22487390a27394449844498e720a7c418810102ae104c74c83010ef104060ca858b0202144c22485118af61684288869e8ddf1d2451b45118c7e34a45c9827d0602021c1e98d5f0c6d11262d0869f0cd6144431f8449146d144e0808ce702ad14464838d1911e5112613e8b93010e328c6af4101832a162c151829f167a1c543a788310b421a7c352863f0cee040439c86ef1c4624c43858f32820315ec2d0869f1d1e1f4435386650d4a16ec36886d302023ba41cc8ba10a22351c2a484750892144c5f1470b8d3e15ec38f86368203168435386650d3e194433586a50e2a055c68c8d171e7628dc49883010fa20404123896b1a36324463a8bdb01ae1384385471f8e9e1a9c332869d16da1a7c32882d10202208c4198f2708821dc44168e55062238645ed471b8fce3e0a385cf3b19e61f421f0c4910cd6001468b83b307c103d61648d9f01e906560ab8ab3053e055c0ca858b0e2a1c6c39c85b30b421a9433b870a8e373944498809508263b141f2471187823bba380c16b012a104c5c441958a36162c38085a10d4a19dc34f863f053e055c38d819515661bbe38a8831173a388c1808e1f1e65146e2c58a36832b162c38085a10d3e19ec0ab81950e221bbc28d8ab31de106562c587010b421a7c0ca870f120d06560ab87010e36162c2d0869f0c7e1a7414f857b1946021c377875103291c6e55989308e2318fc0438093053e20bc65188308e1f238c35488f28e03162c51b858b0b421a9433b829f0e02007464687150e17388c79947018b16168434f867b0cd6055c04a86ef0922345c57183010f3609cc1258f148ddf09f439c4371861a1e0a0abc3710e020dc40ab82ad0f450dc60ab83708dab34e425c45f7883e105a2f0cda90419147e2f08a750e2113e669782ef15a10dc615185f685bb38243cf81850fa10656418882d079a20ba0abc19502ae22120f9ce230e3d058672d8c8882af06540b081f3032a055c27c84b5054b220c4438bd30a1a29a435281d50b7633dc10441578b6605840ca815703e713e425a8d1f0ddd055e0ca84f9096a07cc15281ef035e220c2c38bd30d4a1a9c16e85bb0cca317c0ab42a583e613e425a8195110e220c440850d17a6351c35241f389f206540b084b50e3a220c440858717a628dc7ac88c282c306540b084f9096a0a940f98ce10d3e1a7431f867b16da1c2c1b841f38a3e06540d781ef19c21a9434e85bb16da1b5436b81f3110d1c2e5e2871b10f1147e2d982a589f212d40ca82a5000e0dc67be86ee854b147c152819509f212d40b0870f110e220c2c38a6906e207545bf41578e021b5436b888710fe055c43b451f832a147c0038f7d09f212d4377c85f1105147e152819509f212d438e8247191216145b5888086e321e44408e7710ed0a960ca84f918560c046468f09110107ce28784231bba147c1b88542832b06547ca41579ae20e5c7688cff025a1524238821702ad06560ca858b03e63a0c51b419590820a9427c858b0dde168434e8b6d0d4a16ec33b869f0c7e34a40f784b5035e0c046a2819485bb168435285bb0d3e18fc16e870a90830a9436fc30f10251b761ca835a83e7))))) (q (q (q (ReplayFast.packedGroup 6 0x22ac0828eb28e0f1cec7b587068f871f5428046cf89420bfc4558349075514ae7bd877a848709f404e824308cf0c3c539424384ee2e4c4ad80f70aea16d41168349068a119c05b84631e3e090c36780510a5600942818d8303911b3e02481e7083a1502233c2770aea15c45c9822d05ea0bbc172817308ce013c45380250d9e3acc45544678166119c7a846cf84ee15d45c9822d05de09f401283ab020a22fc059854b00aa28022a0c749143e1fac3e18f010fe908f62a080bf141629945388a6b0d9e08f22a0ca99154a150454f496f94de02fc551496b85ea08b2447c4e5111e17a203ec73f0de61ccc39b870d0e761c9c03e86f892b70d2c73c49538aea25823f1c1e711011e161a58b6e869f2d444a9878512b63bb446940a78fc60d3c053893e92c30d1428345a392c225144c485a3131925a64c08a6312d1237e4c0873d12d6263240dc81b1336237c4598ce912dd25e611385351d4e3cfa4b5c445139117665ef85d88eef12ac79e4105820a1dda4a6c2ed1e791d2e3c9897d11b23e14456402d91621d2c51e802c9233074c26681c88fa71f4c4584909921206f40dc8ab08803100420548bf93ee22fc0cb4915862627da484c9d103662762200c0cb080123962cc849f09b523761fb8ef8917f0f6c04e48ab9156203e407832706562c42455cb0913ca0ca4582489385de2b5a351cf2b0d45223e11181d2910f04046704203830a080a407c9e7064a27a2406caa9017e2a0a403c2f5197e315a3afc2290ebe363a1b3c36711260d3c38447d393261e5c46e87d313051f8e508877d119a20044a181d901ce291a3e1c6f9101a1f8c3f4880f100e1f0c3a6477793861ddc05f89b9136d1f4e2be8f848e0b071c0e089cc8e071c0c225870486a70eb41c087d306a51ca65b0894d12de1ca44c848859b0e0d1474948819d62140a43fc4a10a0521c65cb827c90b321640db81b913c1216656d89da903b2074143828314d9207652e8ae48fcf32fc17f402d8f2e25b446e802d13051f6e1688eec8f5b200c38088108f372e4c25a820f04121de66ca80428ed306fc0de81b915590416060876902091dde4e081048ed30cac1938a7c8eab2d7457d84f116a51d464bc844b13091d161d489f48e7315d417f4701860e373468c46fd83b2200a37bc39312991ba61838bc11bcd19c669483db190d181e04e827c8b7f15fc34c866f060e129c2b28bfe8b47123c73644058b3a104405784048b170114641808486c319ac33d8d170fba0d822aec3bf10e1146e1308f06854b161c2c489088497127c73441598b12181a0abc55d146d00360068885001a0a940ac8157049634a45c9827d0602230c0438b5110f10a963cd8159801a056428d8e5282b3092c0ac800d054905662d981588a37216440e415782b2055c27a815702b2092c006858b0a361bda2c5cbbd0e01092e00688810b1616fc006824b0b4621e2125c15902ae162c2df800d0ce21ba41254671801a21e437e88770ac219c237ece5110f11ba63bc80c71ef9162e2c585bf82b2055c27a8107001a055c0ac85bf04c615ec4bf863706021a7c79e8cdf10f516fe2098bbd012a21ec76c83e482b3055c0ac800d0dd2394a2d1ca370ac209f40438c4282b305642d189310b7e1c5451b8e730b0e0c043958c988def1c54711885f193116fe38a8b3d1de21c747118ee919321ce45e945a382b2162e49885a3020d05660ac800d02ae16fc7ae858b10f61bbe2c48a368b7f041c00681570b7e25fc51b83010b121c9443d45bf82b20034671867b0cd6220477884911a2e0c04139826282b316fc0ac800d10ee21e41818e7310f10566006815702b21ba6559824b9726230a0acc24b001a3bc443f87151bfa388c3748159193116fe2df8e528dd31c5438e8e231dd2385c64c45bf849600340ab858b8112146a152c7151c460a9228dc75104c7207416a8758849700340ab851b04c6162c2bd86990cde21dc12588808b17162c5dd88c28b1721dc4408c3310f1098e006815710ee098c440451b801a055c43b8881103a098c3ac82d5060a25fa131cc3310f22ef43748754842f1a846f5400d801a085c131858b146e2e4c3bb45138cd618fc288c4a7072f15941e842fd81de0bf2131c1571566085e00687da825b0e5c7688cff1ae215242388217025a2f92080c3b50e890036080800d04c6162c37742639726098a080c79b04c500360068101096b0c34409410182ae098c559858b02021e8451b410182ae040413185111e062acc25a858b1ca112d62bd88f911fe0a8c37e87af0d3212d46a3850d11f514460ab8101001a098c5598f030b160a8c28885a10b461a7c31f827d1726021c5318f07122514462bd88f90dfa1ebc34c84b51e3113be180816084c7098c28d85bf0202162c0ab84ef0a22098e2df810102ae15ec28986f70ed21044151829f0e2a3ba43a78e230a1e326429a8ad31d0e108c5348263066d1da62c58b3d0e2a3ba471185a119321ce61cc86a50b763b02277c4111dd213bc2d046f7801a144c2df87151dd2388c64c819516fd05a60b489fe8a2704042c581570e721bdc2894725881e304228dc33b0a3516fe2df85b30a2116fe2df871d8e2a388c38e471f9bfe20ca2dfc71f02ae040400685bf0a36162c7c18e511b451c7e0ab81010def103c1de83dd0602162c6e487388b7f162c5de85b30b7e) (q (ReplayFast.packedGroup 6 0x9f413b808704aa0dd405340498e920b9402482b704ee15d41b3800d03d6198c71185351dce26845188af915921ab40fc8b6d1986205215bc2b714a600ac00584f51cea0d3c006823c869f00ac00584f51cea0adc3a4827d04ee021c1fb834f119e1dfc4ab8bf511350d3e73a87490d2e19047298a6312f90ade015800b09ea0f5c015800b09ea10441a78749001a0f6c4bf82b687ef15dc3c243d786261d241728e530cc60fda1a7c02b0016104c208857d0e9209f413b80870aee1e1472983db069d0dd618385108447074c11181ce86a71fac13b42b792da252c6238976847b2364456899304b60ada016c34b1d2d002e00582770aea09542bb827d010e08f43a482e507ae324c73a83530cc61194053846f1e0e0dd4016446f86262c2c235c303060e251a232c6631cea0b943e182790f0a0bbc3a583f796160f6e182830712790f5e00582770aea095411e82e506a6198c1eb836710361c2c1ed43d78cc61d241728e7507ae206c05386970cce0f6c783802d1a321d2a1edc3a916c22c721ebc66305ca09e418983a90e522c720c7cce91325002e13b857504aa09f4043823d0e92002c6498e7506a6198c1ed818e86eb3b6c15bc8d906ea2042053c0a71005063e015823d04fa09dc2bb8575082a002c64983530cc639d406b82550e920b9418985a50c3a063c15b80e507ae0fdc6e342b7856e231a1ebc5591155063e13b802b05ca09f42bb85710aea035c11e84150016324c1a986630626063c0f587491cea1a5c32086370d7e021c016855911560bd41eb84e11232154c57b43d78b6214644b4418f8f860bd420086cf06962e62005c23d005609f406a80d704ee15d41728265035e0d4c33183d709460d9c40d81eb0e160ea40248b61153e2b0c5158af313d2002c00781f9031d0f5e015823d04fa021c13b857506a6198c12a874905ca39d41eb83db9e0e09e43e9874b0f5a391405343d7882a09f406a80d7010e0c4c1d488ab07ee0c7c1d484e508de168a1b3ca73045b0bbc11643538e92394a13cc345045908f6673802a82e3182450c413b8e7e1c343a08ca90df104ce16b877a80fb054c492402b8c0e04cc03e8871004a01e4015848b00a6013c13b8b930aee15c41ee82ed0486105c235402b8c0e2e4c03e8025181201dc1078277026616cc13e807d004a15dc03c8c090aea013c0798133081a02dc03b8871035e01440f3802b0e92103439e402b80a60f6c681802b111a04bc028813b05ea1adc283800d0cc60f5c11e896f0f3104ee1ed8749081a223409d852b07ad04ee7c8866280fb2e4c03e410596322bd42788b28814f25b41ba88d2813b142c764407f827602ca03ec27d013a04cc03e82770b6615dc2b8857500fe26dc1ee8b7305da105c05b888f014e05c4037820f046a2f9c0cb81c309b6142c172828914a6198c2c285a1103a1a9446185bb1e02151444840a7826601f42d9807f04ee15dc2b883dd05da105c05b89bb0fca26dc5b982ef060215d4053800d0e7e25fc39d40a79d660b94280828900e6285c5f9820e80ff01f409985b30ce2223c24385b3081a02dc33882e500fe003433189890fca1cfc39d86f30e1a1ccc3a0857d0922143c7768de50e6e3c1c393407f927609f420680b707b609dc2bb82e50f0a03dc2418479020a053448c831d135101f603f827900fe04cc5c283dd06160c3c12182f305da0bbc0538c4917be079c1a98507001a0b9403e8663018329b406089ea86a72f7c1218f1708ca22fc2d984e485132c744f583291625029e099807f170a0f74185830f05de0bcc12180a7016e26ec2d98eb305ca0a241a9850708fe079a1a9c00d00f9029e03f813305ca3cf41858f17014e26ec75985b30513139459340a781662fac24585b3142d01fe13e8133090e04cc2d983db102604cc20680b707b609dc447807f014e39e417a84830209029e0f580f7090600343e980b7020a0bd448c8d7d06d20d9c053807c80ff15d420680b707b61d243fa804905120d4c028807f03ce150439ecf910e4115061728989149a268c0608a0a86a7285c1d6805903ce0d4a144c96b0209090e61d8e7882e715c47cb4133930a181c5c98133048600340b9828917e22fbc05989bb0e410a262da82891b0a1562144c133048609dc1448577136e009403b81eb16e6013c079873d131635542a0473d816615c42bb8f7f176e0bd473c428985ca00340b9827704aa26dc144866313762fac3c389248513003475986f90e1a1cec39f857d06e904ce17285b5048600340b9827d07b6387c0f5841d02660094604807900ee0144027836d016603cc33188df035a0a2437c873b0e7e1cf450e858d16890a2600683d70a560bd446e896f0f2e1d9c3c5875d0e9a0a243be496f91e228a44dc452b8a5625bc19289b9951e289a4b7ca9d017e299a46fc4e112de1c821ebca6b017e2a7a099c2770ae209f41ed8e1f0aea0f5c2ac81331afa01040e981c900a233b2099c41d0e920b94006817306da198c099898911561c9c39d831f195e237470688de8ab315542ac81d2936f15dc1fdc30f07b90fe67cd81c51d9504ce1fc83fb02660bfa4d9c0510359090e1218985930626142da49899312031405f89b29313292c06089be930b1c4c2708cf2930700946048077041d0c6e20b82f506360c7c56b47f584be1fae76989528fab15f46a1410585ca) (ReplayFast.packedGroup 6 0x4e45718e7502b605dc596412583d600341728c2b0972198c0ad817d024a3b2c0b387b4824b1054585815d15e901ae250806b0a0209dc6d982f5134d019e2da804905ca002c27084e302de0494035800d00ce05c4180830b05de0bb473a815b0aaa0da401d818f031a05de46d87b502ee20544cb8ce9115d063e559802482e316d4033800b024a012403581eb001a05bc27184e105ca30ac0ad817d0f6a0c1c2aa836505ea2c144558171097a071456f417d961e2be40aec30702b9019e00585b5024a0124035816f09c61384033817c831b2c5c591832913dd05f600682e5185639d40ad83db161e05c40bbc4d90a3219bc3fc869882e31fdc069c97f132d01ae29b80d310fe0d2c035412589c20492035c1e700a20154022806a82df138c3318a53001a128428082ef185625441838cf9005d059e1838b0c82bb25b437e88d28273269c13b41058ade15b417f40f38aee1ce2035c0f9027205dc08f40498016012417a806b05da0414079855106c903ce17683af06c901ae005804905ea0bb417c8c2b01e605744138dcb001a198c41382f705da0e24172801d02622c1c577806b063e18cc29e86ab008a089c5848a2715fa0d440fa880082bb38f43e1812595661c4a079c00b00920bb461582f705ea0b94079800d0a6a198c18f806b80d60ada079c04905da29cc0058ab301e6012426785e881e7012426384e48093002c02480f30b6a152c2a8836906ca0c2c559812482b723644568811031e259a0a4c69916a22ffc33783ca824b302420f8196820b175c07fc4a104f103ce0058ab3001601241a2800d05de30ac33185b505ca107c5858b13064a152c2a88b2080d710dc21e838b1ee5019e57183128093002c559804880bf01b406c8122809301242da8dcb12e21c4a024c00b00ce0b94024805f00d5034e25087c280d7057400e831313fa3614054405f82ba1534271831313ea0094028804f00a6079c059805e8093012403540c9844e093a035c00b00ce05741d480a9032e0c4c0128c2f04210126005806702ba01241d4806b004a09dc02882110aee15d40f38ed505fd01ae17289f505120c4c257866306ce0032033c00b15c6107a024c00b156601240058ead1b960bbc615841f13061d12024c2770ae201247bf80b700ce0bbc1c282e500bf017c1d483ab0a9a01e44fe406789fe07aa02fc9f5015230240e381c5103a287c3ec404980160bbc61584190ae2002c1778c2b05f617da015c87b05b622e2007c02102de0382005cb930056002c13b827d0aee15c42ba8ce7010e003c2598c931c4634a425a80ab06020bbc1768b6900be315c56b80490a160e040298057071603dc0218401041e02e40e38067005e0b9400b806b07a6190c32285bb0d4e33843a88cf111e101ae0358a4915c21a4c2128959062e253a035c8950896225a033c4151869017e25a80ab1f4e1e6a024c04918ad00be4cf8662805b1afc2d7401793da2c541948b1e802327bc587832b1645003e172806b0b66005c0068663001e3b9c29a84e51659003e015800b19ce01ac13b800f0b663c1c00b800d0cc63c84445846d04fa021c172802d002200bc06980c900be08246cb8a91154229b457f881d00cd017e0e381f11c3500be49d81ed041a00bc08287d2805f0bd41778d991155004673a8f07001a1d2c33185770a1632f44138209047e25e45f98e2506ca1f4c00883011c6232d2016ce751e0e00343a5808705ca1044241847901ae00b449d805b067a0c741c6850b001a198c73a87d30e02004200bc02b00d609dc00785b30aea09f41a28537002e139456b822307160e7c06b80d30915005e015800b19ce09f4043806b04ee003c11e85370aea25841a28f211116335c172827d04ee00b40b381250aea15dc02f80c9029a11f41b48205164e12ec17284c9158a2c7458c8aa115ca2bfc1b7802f002d017e0b380bb035e03840a48d6500be08141b1891905fd017e0f782e5145a332c00489ea805b059c23c80cb0299003e03585b3001d00466af8170801f002c13e80870056339c1728313047a00440068131001e139477385351681003e05d82650976056c56081ef035e08fc74881ed144e2bbc007817d031a17bc2f885f50b82086402f8adf03e22792008c02b0016339c13e8087047a0c4c035846d04ee0b9401680f70022056c043823d062615d42bb82e5048a03cc31082f506921c141d688aa81e73a4412280ab01ee021c11e831308da07bc17280bb110a335c17f812502ce3abc5b881cf01ae03ca008c1ef017613946638223158e2a4c586804301a603240088a2f154604bc07f415b841e355c6ed8919115503ce5858a2d158a332c550801102b502ae749820880d7002c13e80870056339c13b85710aee0b940798f0701ee16d41238dcb047a01ac0068d9703da0adc0e4805501ae03245db406b9b96091c445827d05ca02ec1a2853703c238f42ed81ad1b6607242aa80d701a603240a6846307ce2bfc58e8b1915422b9440e8a6d00d6084c017836f01550d3e2728a32856f10542318869164908f6529866312a20c1c6f083d282630f6c235896681e7002c2da82471b9636bc10784e11aae04c2024cad700ae0e2c079843e8017002c2d9804883f30034331823c80930124385802b00920d4c006800b09ea39d4331823d09ea39d43a486970c82199c00686631cea))) (q (q (ReplayFast.packedGroup 6 0x11961778f4a887f104405785c4883309842bd84ab0b06168434f84190c6d109673987a880ff01fc20bc71b06c501fe1b18223043216cc180807f0f523a9465c85871ce6105c3fd407f89320bb42d9830100fe0a944498053008a07e404385a10d3e18fc1e98e21146d107e36e826688331a745b6869f0cf6263c71d86c4882f14544f842d185a223121cbc3971061102e062879107b6099a1fec4991e6a34121fcc499023a0bbc62b8ad705e2015c1c5863087ef23cc39a88fa84cf099c166882c87b733c45c183d78a1636221e5c58b02450d8e10c82230b0a0d8c1bd43af8f720aa441c4351881e0d421d5c9ad06510e5e41e882d0e6a20e21c2c7bd10790dee2d0869f0d3a19ec5b6836f146d0d8e10c83631d2a0dd630b8e5286df259430b8c270ee90ba624c8a73015e104476a81e105da2d0c73082e91d8d0d9e0658af080ff01fc5a1436384320d862c2835f867628da1a9c2ed05de0e321a8c3bd07f50c76274831c869f038c74e80da8693137c719432b9e8615dc18f840a8653026c55d405f81ae017a193c2ed1cc10c7672584b2863715ec2c28a1885f316741fe8c6c85ef0b4c72942d1916a22e439a88c084231a942dd869f0c4a084215bc30116c50a2e1a38d311d7a2b5c1c580571b8509e60f18ed48447086438a800d04322fec711822284cf23245ce88ca84bb009c03a80dc847b189433a422399c21a942dd8c991dd236dc6fe42118cea3b441998210843309dc12e8575096e0c3c006830104be09f4043875318ae142c4da42118a16315a106c779015507e6302812283ef1ebc1518878835306a43df41f58b121d1a0f9c40f18d507c624e8e8c83d7155c50441a9835224e20e1cbcb19b506c64788937066a246a0d6ca05001228d20d4c2390ff9067e2bd868c832f06143ea418f800606a20c6c3c1199105f66bf891a82ef1dec16888c682e70b9c1b440f583c603d20b8c6ad16da1cba0b7c75b181e047a0b3c57d0d3505762258c3c82b706743f1413b903225fc4084139862e283a099c54b0a6d049e0768c4d069622842948468824b176c281411b8eb60ba421c41198696383a076c4a11e6d03161528a368007302c00140c1891e130205fc38b15ad02de1a18eb88167150c1c783608153142c29b40a782661ff203ec72100fa1dea03fc45b112501260b0830109b100be220850b1519007e18483971d9d005e1618d9f05d5004653d89bd064e29fa005c01f0ff9000e02485b31726005c017853500160034172804908da198c773834f191a2acc13e8277014e15dc2b8800305ca0034331801108362ca2001cac904fa2acc07d81f313063eac0e189ef0232046c5748a95154a049c06280028023003433182e503d604ec594807f154a17645cb848505da004203fc0bf018a29c44f78c0900fd00be017827680ff31bc03f811e805f002c559827d010e002c57180a9002e15d417280b314e60d9c20d880706020bbc2808ad713060e0401782888167005c053801709c902a60058ab3009215dc2b880170aea029c2728a7305da224c18d847904cd029e11185e91366009200bcb93002d007e16788c6802f09dc0058ab304fa005c05b801f0092002c04c80a9063a106c2f4819f186e029a054ce23003e269c4e682310152002c29c8211004a026410881d301923ea448a40a9803e269c4e682310016026400b8575009214c461b80a8814f0b9440680a6815302dc20d80b31376260c01280791b063b5405440b385ca029e7598b26803f002c55985750ae20b9400b800b016e007c17684cd098e30ac20d881d1d1a0b94006866311623cbc459401f84fa005c05b84df0aea15c4172800b010e026420d801f09b60714053800d0cc62c4c4f580c106520c9c39f87070fbe1d02053c53706260494079835f06f6285c311834b1831007e00b800b0132106c05b82e50992207400f800d0422198c38480250181007e264800b0132137c2ba8577002e12ec02481af0a6214cc61b801f01da0d2c02d80f31daa0c4c44581e6803f13b417280b70132106c40e8087003e1fd41a28ad1130611f44dd8eb30e062c9200fc2e5083639d418980f3047a3ab45728af516262c2c5368ac5003e0c94098872303ee06c464284d4802f2e4c13b85990092002c2bb80a70272002c02485990aee029c00b8ecb063e05cc6fb82311f1a056c61780b282b71fd41a2848315a102ce0b9831f0aee16645e28483122a11e42fe8b490815029e60b845505ea1bc47c040178092002c09c80b30092137c0058bc50aea09542bb82e50b320c7c0b988e507f2064413e85d902b614dc7d4800d0cc6005c2058989088211dc384873f0e821cec4078ed6802f14dc006866305ca02946378beb023e057437d8363031a005c2d386631cea07e405388891a1a1834145415d85de391c455415b810e0c4c0928477142e2f5a092c2e5024902ce26f85770b32012400584c701663e1c22a86f0816702cc09cc09308223aa2059c5770b322f1420b8139016611e420540b398de01fc059811f00aa32f401f81e712a504e6189857705ca16640798385069a14cc61b848308f2102c637811f1f3e30240438125847a22aa024cb93009101ae07783c7069610f2033c05910c5012603385b50092002c035812504ee372c7888db2824b002c2da801d0092019c035800d0cc60b94092830105da) (ReplayFast.packedGroup 6 0x335c0f8408d800613d404684e1034204d400f8ce10d3e1a942dd80b3022e0dd468687a88167143c05943758b36127468e826106e9023625184e50b66007c00184f5054a3c6c2d0869f0c7e14f43d483071bce3bac04683d28a7b10745bd44f5800613d429ccce10d3e15f431b8d0d1b4502060f885330a620202295c6170c6d0206173805b135600f404045299ec202b40bf8c0f01c114462d08dc90d3e242c31f8b9d11f914161528817123e123c35e85b71175140e60f820e89eb13d4270801f09ff16d427dc41316f513d600182a5003e0dec079c3c101e615b41858537068a1f9a079c3c10af20c2c29b8345197e03ca278c64716da0a94490890b125e2fdc223831705b20a041f94101924623fc080890c80931a942dd869f0cd623ec02488fe89ab0a944178e771059121e60188fa833f000c15285a10d3e18fc0d7870f090e113c651826f033d121e47d848711fd133e3d48c331d4907861a2836482cb000c5688341099a05940f044cd813e329a0f0cc371356078467e436d86da2834091403b86d21404283803b1ae5132603580fe817f02fc28044c7807e2dfc64481e11c0e180c1b444bf81ae036465344bd9e1e22da1afcc630ae60d7a24ac6970f1e1f52243cce10d4a16ec33b869f0cd6161424784d91222145419284be890b0d041c0836488ef32f45f98e2515a1009601281c886bf0d1c6988e6b01de03c452d42638afa0d7c131800314262e4c23b862705463de45fa87b288ef098c670869f17261212234c4691429098e1af800d003e338434f861504c60a7c3a784771e7611ec3e8426384c6394a1afc48706be2e4c21a435f800600342438585003e0c6c1af44878b0a0dd40018a130c4e28da017cbd9005e1aea242c57d10ea36c43ac41ff8afa06240ff447b83c60e5a07ec835105e20cc07e874e88f30d1c1e18d25100a31540a2847906d200f402d85db0a0911e62a88505074d11de30b84fa88df0ccc72c431b868e3af465b85731a5503f65318ccd01fa31f2076c5db01d9087610e8876855b23841838840841b329478e866883ef0c040f9410b9866213a00fc07f003e23a4085807f003e1e8400f807f0ee63d14085c10b00fe007c3778906821707dc001810b003e01fc1068b8b14c1083603f801f03ee000c3db82ad0e3107de03f801f021608340838c4f088207dc786891c841b01fc00f861e821701fc00f810b02af000c6058a60821701fc00f877311f220dc0488f4502ad007e00f8e530216302c717410b803e302c0854201841a1782085ce5302160c6c10042238896088a227c5891ced0c6e729861706760c1474c8e9512c9080641882d50ed9042e729833b0c2e08040858c331b463a544b283930ec234242208333066a30e438f42019ca6007c30b859d04c230cc3bb8da2833f15ec36d86d9105a238c47588ef0a2a300c18d8c3d19a2067c0c4844f08a20802235c8e10472238a234c2690fa9119e37f8ce0887f1bbc41844258e2e20d220fcdc912b907de4a68e62803f007c0fb8003110507de006801f06763a5430b401f8af6107c0d784350aae0a8c43b86b30d321914337827d19ce021c00f81f6883f107c21a8b931206284c2bd831b0d5a142c3098b93001a15ec3d187a717ea393c3d981d51e45107e0018f011e291066418829f10f5105e48883251445102e02a822b02490ff60c487d487f30c145c843f7831237b21e5c50b03e108e61838494840708e4101425984b20fa21d6c51505e101e603c83ac874b2ef47b14397894225821b1c0591e5906660cc88f08693163c64f42f18b122412174c1d51add088e1dc842884230c04576408583c630c46cf8cd7110101fe03f82110109053e3c88a36810b088c03f80c50432388c0cc8849092e12dc18084b3108e2fe467080af0d3e1a9c224863f0cca0f4c04380df01b610440a782b9113901ce0a7834e80df01bc021807301090b461d28b308423125c18784b6818b0864062822300fe084404482191092125c2bd8e6919c21a84233869706763bc474f82d1012a11ea168c33b1de202540b584130795084603f82230432084404488488423088c03f8089043208444ae81990f12161451b88a90ff50846111807f01121e2410c8a730602211c0cc8bf91ce6338421f87fb04221ae2044c78909be0d240d08e5f039e01dc064407f86c608640448ea51972161c00e807f14e604d44f8850d022f258c41d407f861e01fa044c07f01120d8a03fc07f1025031674f8e5280ff0c0410c80c510921ea47528cb91766161c2d0869f0d4a18fc2dd83d300fe39cc137883b0ec620f203fc219018a21245d985b500fe126417683630b860c0410c80c510922ecc65c85870b421a7c31f86a50b76189404f822307f2120424383fd0815031620b80c506c601fc18082230432007421f82a50e620bbc2d082f109d21a7c35286150c4a18fc31681171f5600c4168880b083e394a168c2ef0602119422c843d08ae03944d5820903aa0e5c6f882d0822f0a942d086a50c5a1a7c31f8117101628dc13383f71081099e5ce83d31a9a09bc42b40c586c600742da822306c6007403f85c309320c0410c82e902d60a941fc85a1010e0bbc34f86a518ae2b5c31f862d0716313451b83d310160fdc133407f843201fc1808223018a3bc451b85871ce623ea062c4191d3e0c04212843f0189)) (q (ReplayFast.packedGroup 6 0x5600785b500261c442cd81a10022127c269897b0712050c67089ab029e1a7a009c5b50a7213ec00f400f802a16cc009800f00922ef4054400f802a004c0578411001e0044024816b06fa2c0c22e801900b5012600a801307560124040858717a61a7c33580b081031dd42df88fa80930c1c6d18e52802700542d980150092004c5e8871100b9004e00a804902d603ec05d801103de06bc38880cb007e047c67086a50cee16ec0408c89003202cc06a84bf00260bbc27c82f302e60e7c56b80eb1f5503560d780fb01762cec0d681c105de15040b940cb802a012438882a50a7a338434f866b09b2032a024c01f054a0124670869f0d4a19ac33b85bb010202c4059c4a5060e23ec20b88fe816313643ba8a3681030a946e78486809313ec00ac01500922ef40588081108e02cc670869f0c7e0c1c1e98087049102ce0248015177a02c4054c081098e2dfc0548a25187e34fa058c0490b6a32ec00a8049177a02cc2da4049802a012400f89ad108e0c1c2c28ce11ca21a7c4ae866b0c7e376459b83d30aca0ce413880a905b200bc41940a9944a2b3a024c015015e1674008801f0b6a091c02482610dea3814149819d074e0b64693855a8093004400a801f0b6a091c0578cc70032074c0e582091b2e14dc28585db09fa01240548c5d0a3603dc7ce814c81530a343604049981e04fc06c8c58803306747d04015802a012400c8081007e02c200cc049002a22745e882a50b421a743238b6d17ee111c16c8ddf074a05e41808019083d012600a889d17a20a942d0801f0d3a2db400c895d1caa14641d740198152395200ac0190092091c64480150022128c20a83130a7a2cea065c8eb1cee23ea024c019002a0a942d0869f0d4a16ec065803f020201242778c768197067c26a4019854a0dec00a857d19c21a7c00f841500320c6c295401999c21a74008846316b6141413080f4802b0a9400a80950b421a7c33580cb0032084468b40cb802a16d40b4809501962eb407640cb854a168434e8b6d0d4a19dc12380110396064457682ef138e142c060891f0b5500562be8ce10d3e1a7433d8b6d002a0dbc31b401999c21a9433b84f11216064409c892e802b338434f85b5048e354430b8ce48023006400884a31735004660580191092006409984a30022032c00a84e7108e0c1c2c28ce11b921a7c353895d0cd618fc3288665093a149c6988b3707a61594043833904e2092407e40cb9cc60c7c2734011803200445e8805d8472211a00ac0190101004605d80190afa05d42cd817917a222742c485a1088e00d434f869d0d76142c33d864705b2087c6ef853712ba124474c8c250a3a0c041f183dd0196035406b8367052605fc12a81a31d56001417f83bb067a09cc130827f0a3603dc231812f0022053400a805d00b505e60cc8bd1113a111c3b041758946006427341338032128c27540b197a222744438846810306646198846803300642d984a309ca00640408003021604d40588133081a2dea058c00302163a941ca8305003e30cc3ef87a9022e02c42068f3d077a018c12582ef0f0235a423f845b0f75042e2088bd48033000c085801902673bf43d440198006042c00c80810b3a16d41238179038a222c64481331c0a05d4050834e826716d40bc8019048e08240998d9682f3020400c85b5048e08245678d3f05b230fc0548bd8821700640408003135a16d427082471972338424785870d4a19dc1078c090392064477184c10152045a046c6c90d962f7200cc0030032133c00c801f0102023427080b3848e16142d0869f0c7e083c104803901660ab42308d1508be32cc6ce8ace8167000c2c285a10d3e19ac51b89fb04da334c085408d894613940d08081015e34842ce8acf1c6e17fc195831f02f2136a00cc01f0102000c5de84251d4a0c141e5800301020f9c25184e5026a12ec18287610726161467084450fbe18bc34f8019047902061c6808d19760204059800308ee0e340468135191208d467084230d4a045c2dd8ef502c902ce23b85b3000602040468477071a338435285bb0d3e00fc25184e5026a166c0d080b3022e07c428585330a62150c61b838f06da2dea23bc08d0aa60e3604080031d4a000c0408305071a0f2e27085cd19710e360018081060a128c27281350b3606841ca85850fbe27c41e5811681030e340468cbb09460e3404685530a9a00fc272859b0342127c2a08081191224ec23b8dd102e5154e65d85b48a9b071c644454180aa3d84056816f02fd144601f8095049207e21c6c08d00060e342cd84e1034214443888ce10d3e19ac31f81430a7a12b42538d170aca053c12283750a81053e0d0859b0c7e19ac001814f039200841ba853d094e345c2b28541907609c41e888fc829f14f4256414380061c4467086a50b761a7c31f80551ec202b450b817f13f2050c0a5811b126a035c0e48235029e15241ca82ac829f16140a7453d860e0c144704511871a13842da44bd812a02b40a1817e82d302540b4438d871a12f4152846b060a144225ec38d0006128c27282a50afa168434f846b1cee3d5425e882e871b023425184e5048e16cc04a84f50a7a067410481ed07822bb45d382ed05de15542a58463071a058c3cf453d812a0a942788dc9060207241d283e501a227e2278cce109e21a7227ac4a10a9614041778aec86eb) (ReplayFast.packedGroup 6 0x12844d680d304c230b43518dd481a7000c30b80cb92b6032a020c0290082127c0d0859b0b6a091c27083c109ae29540314041857a0102066c93319ba24da020c0290b6a3a6c07680190006003c3c6857d00821a64356867f16da033463a80d90196098471d80d19c1a252a066c57d060238540694041805216d474d80ed0032003c0208c7500063a543c680cb8afa03643568bb51c1a03da020c0030f1a12841778ebd0a02256c28588690afa05c2014c0cb0032000c19d800f005226b42da804108c6033404380f301fa030c75c800301a103f619d857d0d2e2eac43484f3107e09d476e856311b630f2079c00f0196006401480bd935a03ca020c0cb0b6a00644d68003017a3c1c793898b06160d0c020836a817b0efc25080bc819b0af406540bd98aa34c475d8c61131605146b94029805203342da84e1078202f207bc93f128a23343be8d7f128502a64bf84a3015204ea065c019001e000c2da80f70676023602e808d019503de0d0802909c2127c1e0897b17620bd473c80bc81db0ef4207832703e502362be86990cde0174652808d060a200206cc0fd13190346180805c817b21a423180030676166c0d080bb035e09fc0e781cb004208d475a849f09a625ec1c48bb100b603dc3fe883f015a06240ff8a57156a1a3c545405d8afa017470a8814811b06242528d11108900a62078bd4803300a404a8bbd035e003c13f801908c621a42da8247011a074c1e08b8d01b2034456a8a4315562a1409480bc811b091c104809509ea02340b181df0aaa2bb42a583530f3d023604a8b671b2e12f40e48c41011900660148169012a2ef42518c7b18ea0efc5d68ba70202043400c811b01da16d4123820908ca0bbc6cb8d73138d043663a84e5048e082427a8465179207b2080ce9b0b6903f64c0894912ea0e4c4f940ed839e0236068817e8053023401440d598aa0d1c05f405d8afa0a6470a886e8053003c3fe8003001e00a441f857d0006399c34c866f05320624652805d01970c144a44029977a000c0658e6710d2339432f802910e6219c6b8884480530a6418080288197025463a8301053220fa054c299107501ae0c480158afa1252007cc0b019602a400a806b01da161479e8301077a167400782ab19c2035434f857904c23a7c67240ed801e005415580fd0f5203b411c883081fb005400782ab01da20c466f869f1e72208c130810f10aa1ac41ef8d6c81f319ac25483771a5901ae03580cb801e0d82035c01500d6215400782ab084a09fc06540ed85a60fda065c58519c2394c22286a7059e0b4c01a86bb173e0ec433286d30da211c410f806916f21752035c00f1ca63a7c0358ef08167166c0d084e109a5005660580148153003c0544015802a003c4d680a99ca63bf47104015802a02a42c28bcf0b421a7c00780b3019606146f68d0d0ed5032e68687ec8167000c3a18a3681532e2c00ac0cb002a2f4400788470b12168434f866b01660c1c25640158196003c00a82a50b421a7c335863f015203e441c40a981da0c1c0544015819600540d08ce10d3e03f4686882e81fb003c670869f0c7e19ac05483070b0a338434e8b6d0b36003c3f688f30312226447e81f10a16319c6998f6f11ea110416c83471b4902a605484ac81f320bc18384d881db23ec65687ec81ab168434f866b1b9234b441d40a98152129a065c00f01960cec06a83f7087d035637787ee819b0efc5d88f068197023400a40b389460b72046c095057900560468014816313846de4015802a003c2358e5318663882054c565031209c41e887ec811b2f3c00f4015802a003c02f801e8103364c41d405f82d602547b38ecc802b2e2c00a805f054a003c2d080810d3e1b143358ca519a609b44164081842e168202fc00f003e05e402ec09509c206840e7805f16cd00a61e083a4802b02ec0078029003e017444e8bd10b12005202ec59b034212f404081c900ba02341ea8995012a166c24f8d63176203e426d84650192089c1c580711ec9023604a8b8d01c6354c53b4081812a01b402f8123171a03345bb405d812a0e941f2857714ee0a547448c148053003c25180bb054a139400f8029002a2272014c0950052017c5ca4029839e074c0ce824f08123a22007cc0b001d004e0138df880230644140400f8022003c42480290026003c42480110052003c65c842517a61a7c3358cd31d4a1a942dd884900ba00fc0408cbb026902061cc8dc10a9101760078cb9084a21240d7801103de3c6c02e8f69026901765e986a70cca1a942dd858707322e8423a85430a920de40a8815502a6145c0464029834217a2009c5b3001e32e4247813517a61a7c352866b0cee16ec20b84d8801f003c01480af0026104418f84068093097406f4013802600a40248efd108d012644e8c4f08821d847ba8198805300a42d98013001e00445e885890b36227422385a1006a1aec34f869d0a160b6433586471bbe012442381790a6e2dec4ae8d1706020e941f183670b962ec42688f110a360bd42318754809316242d0869d0c8e166c1da8d4903ea0c540528f4e8053004c5e885b5005213ec02e40298332113c4238711003d00562d086a70cca1a942dd869f0c4a066477f839305720c144fd826d06b60434014883d0da204b2009c00f002206847a3800f034200440098015093e25ec17a82ed0bad)))) (q (q (q (ReplayFast.packedGroup 6 0x159407f8c751d6e142c28083331a02246a07fc0151722021c0fb40fd8c3615f4359865701fa311400a87d5172225740438565060224041848199007e10bc685891a81fb24e40c3857d0f8e1eac1668f0f00821a24180830902c21f02076cea1002903066ac83a2817b13ac55f40b580322122035c2d300d50296184804080230b64008406f80de1da44e789ca80df06ec0d981bd13a9006605285b3001e000c00c806f014a1e3473380b1118e02d449b8261048e24940768933017a0302076c0031d36399a060c4910a32356c35f867b1c8607541648cfd01ca03bc752842d123502f62208445055e246a05ac261048e3ca461681e300720b8c2508124814b01bc00c8003001e1e3449c8e670162231c1308085126e16d405281a11c6e11340a382e10a1e12446f28ea5007e0b9c64740a58162231c49980a504da20fa042c261185a0b842508085048a2d5a058c2cd107d029628c820d1956070a04ec58f02b901be00780a500de16cc00780b100de027449b840d001e000c00c89390a1e12446f28b7b1d49027603785b300de02c479e8301081a003c49c809d1266123c2c6851509b219a45b686731b8a382c51180c105b21104544409d801e000c00c8939016201bc206857d034212745bd831f117a027475240b180de16cc05880b5001e243c05e800f127203b449940b5803206842268e3705c602d2069c50f03ba16b2058c00f003201bc058890f01fa243c499859301a6246c22585b30afa24e428a8c3c81a7000c2d989330afa24e406980a9072a3a92058c00f121e01bc05880fd926e16cc2c7857d1272143c4af8c3d066611042258f0a8163003c00c890f0b1e06842cd806f0afa1274058891b0d2e112c1dc8c530c9630f416c850b02fe0fd426d40bd801e24dc499890f127214d405e800f0006006449c89330a32243c03784a3077e03f4752833f09ca0c8c58d40fd8a32123c6f240ed801e03b405ec91b089602f2076c0190006145424780d31bca3a92069c3bf18aa110405ec3171dc102c60d0859b093a34742bb80b100aa116408d8b2b087102c60d080b502fe17fc6208cd71e4501be00780a5017a16d4007800300de24cc492857d0b1a02c473484a1126e14640698c3d1eee246a05ec00f00de24cc2c689250afa02f449b851901a630f44af8f49123502f62da80190006003c03789331c1a3a940588925017a246c069c4450b1a123c2be86970c6e38543ea8c3d17d219b432f85210a4631f414b812b07360c9437286e70ba2130c5f6817a817b11e407f40b1801e000c00c806f122e24cc20e857d1c2a0c0441f83dd076602f2037c06f001e0292037c06f034216d427083210162113417082e3101102c603785b5001e000c05883bd1d3624dc41f8491118e09643fe406f80de003c00180190afa1a5c3338641107e034c430872c80df0064037841d09c20f042cd81a107ba307417689cc81a724045ba890e80df003c03780a58b7e2402037c019001e24e420e859b034215f41e083dd16f6127c07682ed17fa334200cc06f0b6601bc07e8003001e1e340b580a512660064480893901a602bc20880dd01962c0c043851308822a1a069c00f0006029407e893300322404086882910b50296007800300de03f400c810b120206842cd80d3089a38dc16c80a504c2003c3c6810d10b60ed4148821502022192086c26d0dd2243a069c0d3107d040622082ae81fb003c001883f001e006407bc90101e70c1c02040d9876a33aa069c26d059a1ba446a40b381661f5c167882a81670b4c16687e8815b0ed47ab406f801e000c2da80b3003224043c68e6700de034c65d8933107e123c1378e6d11e101be0078003003202cc2da80cb1cce091c20a806f015a190c50d893281a3343c72a40b38166034418385968167003c2da80b31266034e0d084e11bed02ce069830701a102b605d81af0976166c0d084e1134a0084059849f0a5a14bc26b805b05da02b47b08aeb160229e40bf821303361d6c54b40d381a2000c00780d28163166c0d080b081a715f402086b310ce368442d40d18032003c48040cb860e2402064c3450bad02f6247846881531454668408d8942392473082f5017d01be480806f173a216a037c26f1946243a020c57d16a209c40a44029876a111c5e64019803216cc00c84fb001e006401480410826000c2be87110f1a0f041ee830105e61acc31b8e1512fe18ec344894913320f6c4cb40418826042c3888041017a0f041ee806f041d010600187110f1a104c24f81a10b3615f411a823f048a0f0434c83dd00c619bc2dd830112f6136c606850b1a2e14a42a28375133500a600c84fb001e006401480031cce0232014c18d093e068408580410006399c20980bd0192032c0148f0516ee0f7418080a88197104c08581a1031a127c02080bd0192000c0148f0516ee38dc11683dc8193166c1688c15019229dc03184da817b0efc5d88242808313ec02f40298342072200cc5b5008200a405e89ad0032000c00780cb10d21e342be80cc8197000c28d8f071e4e0c2c51086b50f0500a602080290032003c06980cb135a000c007878d0afa1ab45b68247040203cc793886901b2356c06840f39316010c10740cb80061e344d683c10196098409380f481a7003c00c80290082034c2518535075213947738b5901db2d8437b899081a7) (ReplayFast.packedGroup 6 0x22400780f7004a0304025810d001e03dc5fc83010da9022606085b3011200cc062803301820094044804b021a02f40528ce10d3a2db434f867b054a02d405f8a37131e3a7c61386c4816b338434e8b6d0d3e19ec31f82a5146e3a7c3fd80b504ce1b141308e3b071e0c040f0898e821b049c02f410988260f041fd40a591fe23ec47983ad0aca00462c485a10d3a191c3528677062e38b428a83f100221312044c00f014a00ca012c033001e187c025801d006604d40198849001e187c0448cb90066338434e8b6d0d4a19dc34f867b001e187c01282ab109206bc13f8e2d1c1604dc08481170932394c4258e9e804b012c019800f0c3e007401980251d4a338435285bb026a003c30f88491b6e33c477d8cb8804b012c019800f0c3e007401982ab026a003c30f8ce10d3a2db4424810d083602f465c80251c160bdc2ee402580660aac09a800f0c3e338434e8b6d0d4a16ec33b869f0cf603040258849035e09fc65c85151c5a382c488854505b2110409b838f046a1ac4084848b0936045c0b6815b00490436019800f18be187a025c361006700cc064804b01820434733884908221014057816b177a246c06e8b5f12020edc043849b0d66191470e410d8066012c060810d1cce243c094805f03322d7c48086b30c8a109a094c04b018204340648033003a04a473381a91272049c5af838f190904a6060810d121e0324019812712022d7c733812906e2246a094c3b508961f843ee8b80824f02541888e5c821b012c42440338676032402587fd0ef604343c4824d035224e401980478f120c3436a4033833200cc1ca8825008e267473e410d8182012c0648849021a049620880af06a2012208dc0af0639043602580c1019216cc487877b09d212c448083b51eae20fa047c077004d012e064808902360304064804b011e02b624d80ac81ab183c527811e815b02bc208840705da12da047c0c10192012c73389391266023c7528395013a2d7c054409d861e3cf2047c93912661ff41f38e6708da02745af89010a2a163434c86b3015230f450c85bb0c8a0e741c8883f0dca1b9c39081370a8a023c11b810c813b1034761404b82360324044883f01aa049406080c9127224cc4878b5f1cce049c5af8e6708da02b40b580f301f602ec0d7827f05620c5c30885150bd60274025891b154e02fc29a40ad920202b43bd40bf89320d1c75d80bf06c635ec0f340d5907e03240928b5f1cce243c49c89011266145404e891b076a106c18b80d50dd63a9206ac0f301aa023c39040f385ea38e407940d5969628fc29a8499068e035456b83d90909049606085b3107e032404480c11cce0324092841317721604093c9331272043c47841259cce03240d7827f121e24e43fe89330b1e14542c08cd1143230f434c838f072a04dc22586770cfe3a94084891b06222e9449b411b8b660302087c5151d91043653184528117106c04580a31dce14d452041099dc6250408485f90bf50426667894103ae0b7a080c4e3167103f63b988370122119c48940f78f6e0aa441b40c18b6a030407b801d06c103de00780a5018103ce176836481832494060883e81db163c07e40c181e606bc07680c9003a0304424877b01ee167405789ad120204240cc8789114639ba07bc0f301da032400e81af0ef60304153827f1c5216045df858f0dce0c5c07b40ff874e0da207ecd5b1b72395a07bc4470c6e33bc61e8be90c9205540a8821f0a422f347a983f28093028402440f38f7e03245d980ed808224e2065c393052d0326007892c817b137c59c40b5866e1b12052ce3f1ca5010629f85b4803331fc4284015872a2422007cc0b001e20fc00a85b3002a02d40528019001e128c2758711120202f4098804104da032205ec00f003202d40528015017a1c440b5803f194e047c0438901017a03f4077891b076e03cc13680cb17820f42052c00f0f1a03dc00a80b5003202940c384fb07f2066205ec681094609340d480bc819304c41898aca814b006400787be802b003c00a883e80d71b1c5fb401580d6006444e85b5016a003c00a80a512ba032413080ff16da2ed433c80ed177e167437a8c5d1c0a08bc16c8101123611142d785611a020ccc19a8199074e2b42080c0ef059211bc40240ff8afa19a466d826d0d5903b6130800f16da2ed45fb82d9058a1ac40728c071235032600c800f0c3603b2052c015003201ac2da80b5001e02941308d8b18b630b407280ef05b2246c6b588d7177d029600a801900d616d405a800f0c3603fc5de80c90332029448040c9815e00fc06485ff02de08bc690840a819302bc5678af1019208841778e3c81ff00645df800f0c3600543df8187001e03fc374890081ff006444e8447016a02542c7857d17d218dc0808b90802b00642da806b113a003c3c6801501da098400780190f1a02d46c588d7185a0b642be8bbf122e111c5f440ed92ba04346224015801e00643c6810d01da003c00c80b5021a1dec3c6889d0afa1acc5c880ff002a195c1808bbf010e31d40be88c6821b061c3df406b801e20fc035800f0ffa032c14c406b803202d444e806b001e1ff47338bbd012a2efc223858f0afa339414c8be90203192418082d91bbe0f8a035c00f00321ff43408e67016a227467286bf188a25742be806b05321acc3ea80ed010e0c0432b848d0abe)) (q (ReplayFast.packedGroup 6 0x2e4c1724073892614640ec825b00e502c67a68462815f0d7c00340ad8002019a052c1df0415028e2c882db1ded02862be8202813b11146fd83d7187902660008a608093000c024408d800224c2045c001020d02060008419121d00961dc802480ef297c59a40758f3a01d40c186810fad01d63e68183102101ce16d82b480b301d40134055800210d2025c0010e29012600081ea808f026404a803b80021ffa01ac00111d900ce1af8029868e318c73580f10ae611f401d401f876a1baa00cc58105aa1a62009c2d7003100462bf8698801f01540278250800b01640da40019816007c0078011006a0014019804702d600042088405015e126c6fc8013170e17b403b804f126a047c1058a4f165e0be2000c011006a001400f8047001e00cc00e804b02d602342c78001011602041da80290332109c1ca83030dd6190c32286390d4e2e0c1ad85a10062026c08f85c301de06c2014c59b0052098411d84ab05f6175a014c16b007e047c1868d2f09062e1c7728140800300140078033008e0074025807309d200a425c80010101011e00280350022011c0578411135a0122023c0110b660014023800f006634f4002808d011602041da809d03320c0c3758bf90f1902760028d39001e001418680328117003c0088035000a04240194047801e004401a80050066049402385b30021011e0028047010201cc046800f0066012c27484b900030c040004047801e004400280330b6600a627484b0800314541da83170b262e745d7832d0c8618f4228839d0c5a19dc5b68647065e33d46e2800107e10046008871b002216d43c48005005221244d6801f015e235c13080490142011c1a785ed011e083a014c005002216d4046889d01160204014859b1c32137424b8301088e163c0688659175d00a6002808d011601cc04083b5113a00a46d086490d4e18fc5e98ea1079d022e00885b50f12022a046cbd1121d022e008800500e6227462f819900fe243c223877101da19844ae862b056e29ca042c35d19010206423890080e70ebc499404b870a24e2023c355019e069c7af4035800a2122019c0f712590046002800f01ee0322002c0110b66004401a801d006a00cc0088005003e003c789891d177a3a6c65d88f9124e23a45e9839306061a7c35286a70c7e18b433283d306620ae4043801b00e500d60088bb30066003c00f8011000a3c4c74d89270ee624745e9869f0d4e18fc332803511d21dc441b8441189e23e41818eea806b003c0088033003e00147898e9b124e2f4c34e8b6d015e16744d688f901fa11e468984411bd224a2019c01117660322008c005003e16d40198047006a388c008807f026a32e40518b7f032a045a01ac035008f007c2da8033000a0324008804714890046711841102d6126c00884b2808f007c2da8033000a012c75280c91c46011c6db86890b76189404e8b5f12020c0c34c8b83013602143f981b08097007c0648e230066011c28a80a319122dfc49b823503aa15144688940806716d400280330096388c03f80ad014632e42c3837a809700cc01ac0050b6a003c30f892b0822042c49385151c5a1dbc01a4033800a16d406480ad148a00cc0648e23000a16d475280470f1a0ca45af810e806712d406440119bf2071c0e283c5041234fc567808d187d001600285b300220014019810100fd00ce008800f120e24742c485a10d4e199434e8b6d0c3e02ec6c88dd7088e2fdc238821f173e1b8c37080690a4a3d14377401181922ecc002c01f0096388c019807f18be0294152807f000a242c486842319160dea002cce10d3e18fc2bd801111fe2e7465183b5060212dc246800504d60204178886c8023338434f863f0af6004447d8b9d19460ed418084b7091a001413588388023338435286770022022a052c04b006601fc051c30d14e500ce0258e230066028c4878ee70a6a24cc18b80a5016212da052c91718260292058c91705da0c5c052cacd16be20fc49b890104d2124c1da86908147243c00f8085009629cc180803316be028a042c78d010a026a051c6970c822e744804033809616d40848032813702c430d882a8117207c47e404b8096022c007890711f224b467085bd11d1012e02580330e22003c03280c919c21dcc34f8f450c6d012e007892b120e012c48e408b811600cc00f85b502d6329c043800f120e1c440648de311f1022e00789070116026c3b98f451ca5026e43587930f1a259c0488b4c80230ed4008408b89fe00ca025c58f088e2e8406440338066388c025807f008e2914752890f122e14541ca854317461a2c220844b0cda246c72b8c4d126d02262c0883e809716d4019801f1c46011c522804b01e6322411a851518be106c044853516960c5c4878423022d02260b284890999012e019801f0096028c20d8e23008e291428a8089011614d408b81591482147c41840899c46011c5228515093229cc145830104f2022467088551a961ea2044cf1b121e231c2b5891a8097026c4e24047997224ca019c00f1e2500962218428803f003c0608033004a012c20880af003e03dc03f80471772046c00e8048803f03042d980c1009600940578411080a022400f816b1bf20df40368079078a2c0c42e80d51cc1007e044801f00650226060804b004a042c00784b51c7e00cc007885f124d012e06085b30066) (ReplayFast.packedGroup 6 0x37846ec40478116098c023808b012e0634024408b82ae022a049c0951d5101de12f8076801f142c28a800e811f03b400180050f6501ee2d9816b0822122c1cf8537072e0f1479f853a80ef326c024407580061efa02ac05500e901ce33e806f876e2082034c04d1406013a02cc55d11cd013e000871c809b013438584e30095013603f84e3000a1efa011c0050f5e000c046401b81c201a200ac0e10099001605e82a3004601cc0028231000204340c781af045202d461480151d0a082400d4023800a06bc00081a4803724e433188c70ffa32a449b4015800a06bc0008c00801f3a144994005800a000405a810c800b02f41518101107e06bc00d807309d602f415181af05421c84002801500b200140078073035e008c06f824d00f6024c0554015817a0a8c15087211cfe001600d8073017a0a8c0d7806f127213ac03b804f004612d447880050029013e05e82a30ef606bc02582a10e4200042f680d71786198c0278a0680ef02f4007881c809f009c027827a80df003c03980bd05460a840d787210096024c06d85ed03f1008e00780bd02320a1c14289d7037e2b62007c01b001e01cc03b400f80e616d4086808f04ee02f415182a10e42024c3bd81af0002008c039825f118e17240bb806f001e02e47cd8c9d0a1603f407380f4811f09f40864077835e13a200dc0bd00360a0c0d98073035e2b744e98ac7044a173a00dc07700362ada03bc1af0096277405e82a3035e000403b802317860b943318ae680ef02f400080b500ed01ce0868073017a0a8c1508ce70e4101ce0868073017a0a8c496890105421c845c9827d012605dc2df4073817a0a8c080883f035e00040398a031a52007425a8b930f12063c22484af0ea60804037854f138d01ce05e82a30ffa049426e8933017a064c15181af00022e4c1728663118e01cc49b875f155e06f40dd89d7011e2b62092c0bd05461ff469e8c2f172624cc49b8073118d02f605e810d835e012a05ec1af009202ec5598219017904060d780f680d701ac35740fd800221f4151891a81eb164460240f18682121428040e18dce000407086d70da60a8c00186cc81c31b9c000829f0dad030664a8048816f0004421406b8c3a01aa04bc0c10b0a02dc04b808c818300041318ab3009102de000826315c600041318049177a003427680cd0102111c6c88ce10a161a9c3328771020202dc06080ec816f33843538665088e1dc434e86471b221aec10f8585021a2e3c5d08318812f2cfc2d040719e7a0c3c2068b7b008704a400080e10092025c0928065007a03f406680d10d6618ec1c9830506ae0ccc0708049012e00040948125007a034470680350b32012c02183bd00e22dbc0788c1b100a30e424f89ab016e081a038c0e10092025c07e80d1007a00040948125081e01c470680f5025a00d207acebd0aea03d2038c0cd007a0e4c0328125001a01c4359892d0c760c141ab412d8b3200041de815f07b903f60708049012e00f403280010252049479e830105de0bcc60b85b3018a18dc35986890c7636dc5c1803500e2166475e815e81c3319402440d1811603f443540438252355c024840f07c200040948d571d16010c6ed8049012e00f409682ed05e622341778301024a013c20780e1051204bc1ff815f1d7a0342097c049012e049420783bd18d210043c08571006a0b147068a52825b01242078f3d192203345cc80ed088a0e4c5aa4129977a0122092c78d04c63e0a08dc48f032d045e1698116820f000c0834119823206dc0dc89b0823326bc0df8a58822f123c1fe410f85a61a5a004c00906b502f600080bc821b1624342410b80020872083c0010f6104060008dfc81fb00046cd40f78002374a079c5310be503b60008d3680e70b3c03940d989263362066c0011679029612080a48193160416986b2816f10c43e24005800a38aa057c49102cd0216114820880e300340d8403d80023c5200bc017007a16cc05780b680bb025c02440539e06012200bc30b007a16cc05780d5002e0d1c71e811901b203b40f28bf10d06353c6c683c71316318416082f30a6e31c42a581aa802f0d0c2d980d5007a04040018b5f015e0cec18080170aaa13846c68053078e0bcc23280b108820174425800c80bb01744998cdd1325005e1a180d5007a16cc057801706d2363403880c8802f005c1a180f10b66035401e800316be02bc19d83a10aa20e9c69183c7001a119405884411d96033200bc34301e216cc06a803d020202bc5d480f301ee021416082f3002e119207bc3691b1a2fc403881cc81e715546ba8d8c81db0d1c08c80f106d207941d3401781e200f42d980af01da36340f48051131631c400b40ed888239d435a87f118e2003405380cc81b30d1c7a540d59726012a068c00d126e25fc496403d972600f4067c247009500f610483430b66033c06a80d101e200f418d81df058208146b983a700b6156c1b8878318360c2c255841501da000c27384491942132c42c800d0f9a1f3c3e480d90f8d03b62ad80010b3e138402540d5878e10f2068c3431e95033e0788369114a02941d340bb80022222041c0bb009101a62c78447076a15fc54d8b4d051e1acc61e8be9025601a43268373043e020c1f740c997e2074a024c049007503160008ee88183128469840bf8afa2e02055c4b5015502f61318a60816b))) (q (q (ReplayFast.packedGroup 6 0x4413b8039801202aa008c025005e010404c8039012616d400882c70cb60b140ea81df0aee15c42ba80d5011e0ccc17a84411c6a308c080867f012e35e4361859118e5010601c809303c60b1c00885b480730134020803903c60b1c00880bc807300e40268025005e026402b80111ac201640348335016501a66b080ab058e075432d84911846025c039802280af010405e404d8b6a039402b80b30022009401780c100d20264248804d0ca6195433f8cd503aa30a416180ab00b20984011806f012d01a622280111b1632dc67d81010666142c2c686191895013619a8c4b130e39c4068812911ed00e602b85b4804b170c5c9804d013202ac01c8025172601a401c804d172602ac2e18099096a040407380b309261604111806d005601c4011405b85920b1c0a5825280730134049809f0b6a02b405a8481023e00e402d81df0592126c2bb875301a9009625a80f7019a031401e8e230202124c2868359004a0234094802a813f024c04f82fb011d027e04980d880af00fc00880a500ae358427c80eb074d015e23d810b007e029402b80c3086613e42e38f2480af00fc05280ff00ae03ac0908f250f2a027a085c47b10a601f2082c307005d003e0ea800f1d0d03d61998e3d020103be0148020811f10e404740d98876023a06ac43d011d033e1a3808e81730d2c04740b78686023a05ac457011d02b622c808e812703bc047408b878e023a042c3c3011d01d62c0810e80db124c2c680d9066a0edc33e8c211c262f82034ce230095019e00e802e80b316cc02c405f80be0122032ce4d1956325a018c0b5031202e2013cf5501a900460088017800a01d2008c0111b96012a008cb93019e078c04c8017004e013c0178491002200f406b830514710046018808f004e005c15f8011016e047a018c1d503c6026400b8027009e00bc03282bf002200c2032c03d01ae277a018c04f005e026408f8031015a00f2013c0170b66078c15f822b0006000417580670296229c032808f004e022a032c9550875009e04c8421088a0d342f3800500d9005e2d981e3057e004416c8f2500ca000c0008085111a022c0248027006a01a401781d503c6026400b808f088a350404985af0d7e19ac33d8d1718460c0419986ed13c5024e2c886091eea024a045c0050115019600b808f009e01f406b80650d2e19040178dd9011902de0f1804f05760afc11585b305fa00e402c81d115020c4c0a5805b07060e1c08240ad89220cd466a83050c69004609e80b7002101360268730802316cc05683551eb60042056c0ad04560822056c049015a1e5203ec04f00b20264017806501ae1acc33280f5002e023c06b810b0e4a01f463e80cc81eb013c0328099005e016406b801701ea118c061810b06ca0e3c14b80cc82170c044bf405980b2144402440598252013c032800100b2026c04b80c1018e11cc01540598252013c01780b3018200ac04c83050ba6023c1df80ef00b100367118100801300340044075801a01d2007c00d001d041e006872080fb003403e40bb801a02ea080c00d1265022600680888137003404d40fd801a186a07dc00d02ed029e00680a681eb0034434400b801a002a076c00d0351039e0068ee681c7003433140e1801a3a8206fc00d1ccd03760068a3a81b7003470840d7801a1e32069c00d0dc903460068972818f003446340c1801a249205ec00d127102e60068800816b003442240b3801a23c2055c00d107d02660068936812f00344444093801a227a045c00d0f9501ee00687fc80f300343bd406d801a1f0201ac00d0f7d00ce00687a480530efc047400d80020032010c437011d007e6aa808e802304f466085028013099401d80090e220232004c265002216cc062892d03de00ec041800501f6007c2088081060e008401e83cd072a1aa432186290c7200241984021890613e200fc011003e03dc132803b02d6008479285df007e03ac07781fb073e0b9c4d58e40804309942d980c5125a00f41848021007a0f241898395166500862d98a1704ca24b401e83090b660314000803b071e294401a83c9004201e4189806706fe0e042d4402182d637cc1e2831f08fa1e0200fc2650076008400f808c8043104c049401f8002222400086630c36231c1328591125a15f418385b3018a034c49b8a190d5a36ec00740118022099401d892d0042104c20880c709ee02340408307003e1f8401e8029011d008613280f709ee0004019816b0246047406e80e301d632c4010806d018e0e5c29b8d7300f500ce04a808d0116023c3f98081003e031c019803c8117025404680870afa0262008c265007605ac000892d0afa02cc2d9807f0126023404b80870116004404780998d2e19041838ab881170994000803b125a02cc2d980c500fe024c0468663010218240454011811a24b422a8c1709160ccc1c78099007a0044184823281330d0c60b409782d607e47548bad01ba100c05c4093992a024a045c3b504ca24b418386eb01a61f8401e808f099224da03fc265082616fc0464047970216e461e402f8132000c068402b820e0202006c00d00fe12d4006c08b012e098c02380c10116025c0238263001a008c1838005009205ac6198ce10d3e19ac31f80ab006600bc48180030eca31e40158d2d076a293442683d0815700f4001810a808f022c04780470046) (ReplayFast.packedGroup 6 0x192401080ab019a001400080190052003c017803100f600ac2238cc51a6a0fa2000c03b04ca002407d8021005e00140188001018e18240718012802b00540634023805e15f40028031005601e43ed80c68043001427d8048801300240028f990155007e02c800480371a5c32583ec801300240038005006200ac07e80c1003601ec013802f0b1e00142be8bf71dee1afc01480f88037030400380c7000a00c4015803f0002038c035804901ee075404a81f9048e33f2007c03b000a003c003800101c600c4017826501fa002404080cd17ee339435f400f800a005c0178315002a031c00c807b0156006c01481890062020406b80490afa00740668447003e0fa424784910202026400780cb0079007e017857d002e035c00080ab0d2e159c2b48040803b15f434b8bab082633241ee80870602013413a401b800a00c400b808108960ee418a8015018e006403d80d7000218240178079012e095c0c4857d0d321a5c05f8c3d0d0e011c5be860117560ccc2858099091a09d4284810305d100560028031002e020400082b301c6005469d8078802b000415982e501c6001401880170102035c3048049005e004c20980150882007c2e483ea802b001400080e300621824016801701ae33940174013800a00c404080cd17ee1afc30a80ab1aee0394002857d003e11045f4400f81e600c401480cf0162033c0774005803602f4000801d0076036c011807904ca0384002807b012e2d3400a802a800b00ec0008097003a01e406d8581000a169430e800d018e003c727400581320074011857f00f2143c00980ab01ae18dc35f8021004e007400d80d701c2001401b40138132143c00e8079004615fc00d8003006a0094002801300f500962878079018e3a1c05d4021812209942bf86b30c8a28646e2856102020f44180804b0e56014c017401d8002007400d803b04ca00cc06380e30b0202f404b85910042015c50c40218b221ab450c86130a16143c72787570131006e2d980bb002e2d7c01180250136031c0608083003600ac31b86bf05b6028c7798021178d009600b8023004a003406f8045168e00aa012c0170046009403d804f0209009e00080e2804b005c05582d303de008c1808b5f004e03842d2860b004a031c01bc045169a00aa012cedd004a012a013c0270045006e239801a804f0c1c03340258312387c017402181ca11040284011830a046c70080f5007100365c9800d0032004403c8011005e02ac2be80d70d2e190401183071dd5006600285b3001a00bc00c857d002200c401080d700fa030401e86950055008602e8bc28033009c002c001002200140f180190aea141c1a28e948033078c6168d9f10860822002c001013202f428780370062003401784910afa00443048005000602ac06b807900321ab434b895f187a19fc5b68333088201940218577004a0082002c00d005e12442be80550d321ab4337867f16da00140558d67006900de01b805580222e4c06b4037800202f4006802f013212442be801103de0acc34c86ad0d2e1694337867f0b762db45d586410bca143c726895f03aa001405580791ace008c021809104ea062c0c0805305b20b1c072821b0222044c095806101a6076c01b854680a715f450c85611c4d0016001825f00ca1644002400d80b609940278265001a008c2da81090091003600880d7015601e400680910aea12dc1808b50801b170c04c801101ae02ac2c086370d5a1afc33c804b1c760032028c085011d011600e8044809b159c0b340458002025c01d82650062038401d8257008a099419d804b00f601d45d5827503122ecc0174045817a000403d803b00f2025c00ac58104ca0cec34c85bb0d5a2db406485e30d2e2eac29f803104ae0a6c14e80d301c200d413a8189005e0134711823703fa040408a8e0b002a0112026ce230cba0402021c56704aa158c032403b802e02aa01cc0af013100c602980390062010c01d8bbd009a035c0178b910156062403d404d80e216d2021c3010e4a00ea018c3bd0092103c62880530092010c0188bbd01ae00e45c8802e8087012401c8f75008500c65de80d7007200bc02a8f7500620c144bf804d0132040427085271d95013606b8596808b031404480a880730c3c39280488067026c00880de803b00e4003804d0932007400080450066008c2bf80bd012e16443568697176a190404e80c100be00d400180ab053a041c0b5805101660c0c1ca8ab901d2341a02fc001012e0a6c02dcb930155014624c8b3909be0d141868050809b011401980230afe004401c86990b761ab433c8b6d0132007400083b7000e02f404b850f009a040471180ed0a89013671d82550b2900e6008807701bd007600e80068067001c008801d0b6a017c003801d0b6a049c0244007802200e40038033009a15c413085b5093a2af471e85271b4e0bd46bc404d805e004403b80df0afa00e402286b30cae001c0198f4301ba16d471e833316ca00aa019c101172600bc0268117015500160028032807301dc01c40598e22012202bc515020101460788ad6809b004403d404581260134008804501aa15dc6f7404580ae0044045808f0902047c02c805b00a202dc0224059816e360202bc011000e013604580b901a901064108096804b182432783b90055004600880250082097c01c4041804a)) (q (ReplayFast.packedGroup 3 0xc401580b30006003400380fb0d2a03040118049002e02ac00a807f0052018a003c00500b2000c006800101660014018802b01820e4c0138348800700bc0028031005615f40018007018e002c00480c108e602ea004c01f000701ec0178001016615f403c80a70012000c01a80a1017a0c140084009805e0004059800900f6029c055802f0312001403c8001016615f470181d5001e0074024400f805e15f43568bb5000a00c401585770052314c2258023059610aa004c0a7000a00c4015857d0d2a0302000c00f005e15f400280310012000400b80d7003600aa000c0011726002400280010032029c017857d0c6e) (ReplayFast.packedGroup 0 0x50dbe0004017857d000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26817 : (runProg 6 (evenMask 217) (s26817,get4 s26817 0) p26817).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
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
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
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
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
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
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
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
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h44 h46 h52 h54 h63 h64 h82 h94 h96 h97 h100 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u97 (R u65 Z23 65) 97)
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u69 := (R u97 (R u65 Z30 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u81 := (R u97 (R u65 Z33 65) 97)
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u33 := (R u97 Z1659 97)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s26817 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5266 u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1101 u54 54),(R Z6876 u52 52),(R Z1101 u54 54),(R Z1101 u54 54)⟩,Z2236,Z3531⟩,⟨⟨Z386,(R (R Z5437 u32 32) u96 96),Z386,Z386⟩,⟨(R u28 Z1344 28),Z7278,(R u28 Z1344 28),(R u28 Z1344 28)⟩,(R u128 Z2490 128),Z3808⟩,⟨⟨Z655,(R (R (R Z5615 u32 32) u96 96) u124 124),Z655,Z655⟩,⟨Z1712,(R Z7708 u44 44),Z1712,Z1712⟩,(R (R Z2766 u118 118) u125 125),(R (R Z4800 u32 32) u96 96)⟩,⟨⟨Z873,(R Z5830 u124 124),Z873,Z873⟩,(R u71 Z2013 71),(R u62 (R u57 Z2972 57) 62),Z5017⟩⟩,⟨⟨⟨Z184,(R Z5325 u124 124),Z184,Z184⟩,⟨(R u71 Z1158 71),(R Z6978 u44 44),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2295,Z3609⟩,⟨⟨(R (R Z491 u66 66) u73 73),Z5476,(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,⟨(R u28 Z1402 28),(R Z7457 u44 44),(R u28 Z1402 28),(R u28 Z1402 28)⟩,(R u121 (R u97 Z2550 97) 121),Z3860⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5634 u32 32) u96 96),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1808,(R Z7789 u52 52),Z1808,Z1808⟩,(R u63 Z2842 63),(R (R (R Z4836 u32 32) u96 96) u124 124)⟩,⟨⟨Z952,Z6597,Z952,Z952⟩,Z2059,(R (R (R Z3092 u44 44) u52 52) u64 64),(R Z5086 u124 124)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5363,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1212,(R Z7169 u44 44),Z1212,Z1212⟩,Z2401,Z3710⟩,⟨⟨(R u28 Z554 28),(R (R Z5516 u32 32) u96 96),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1490,(R Z7531 u82 82),Z1490,Z1490⟩,(R Z2635 u52 52),Z3883⟩,⟨⟨(R u71 Z742 71),Z5729,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1900,(R Z7817 u52 52),Z1900,Z1900⟩,Z2888,(R Z4901 u124 124)⟩,⟨⟨Z1002,Z6785,Z1002,Z1002⟩,(R u121 (R u97 Z2117 97) 121),Z3352,(R Z5146 u124 124)⟩⟩,⟨⟨⟨(R u7 Z336 7),Z5393,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1274 121),Z7227,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2440,Z3760⟩,⟨⟨(R Z597 u92 92),(R (R Z5598 u32 32) u96 96),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1590,Z7598,Z1590,Z1590⟩,Z2699,(R (R Z4445 u32 32) u96 96)⟩,⟨⟨(R Z784 u32 32),(R Z5772 u124 124),(R Z784 u32 32),(R Z784 u32 32)⟩,Z1957,(R u57 Z2940 57),Z4973⟩,⟨⟨Z1053,(R Z6835 u44 44),Z1053,Z1053⟩,(R Z2186 u122 122),Z3451,Z5215⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5288,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z1124 u82 82) u94 94) u118 118),Z6893,(R (R (R Z1124 u82 82) u94 94) u118 118),(R (R (R Z1124 u82 82) u94 94) u118 118)⟩,Z2240,Z3566⟩,⟨⟨Z450,(R (R (R Z5441 u32 32) u96 96) u124 124),Z450,Z450⟩,⟨Z1358,(R (R Z7316 u44 44) u82 82),Z1358,Z1358⟩,(R u128 Z2500 128),Z3827⟩,⟨⟨Z663,(R (R Z5620 u32 32) u96 96),Z663,Z663⟩,⟨Z1729,Z7771,Z1729,Z1729⟩,(R Z2771 u125 125),(R Z4811 u124 124)⟩,⟨⟨Z882,(R Z5841 u124 124),Z882,Z882⟩,(R u71 Z2022 71),(R u57 Z3021 57),Z5033⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5336,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1167 71),Z7003,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R Z2316 u46 46) u61 61),Z3653⟩,⟨⟨Z514,Z5495,Z514,Z514⟩,⟨(R u28 Z1409 28),(R (R Z7484 u44 44) u52 52),(R u28 Z1409 28),(R u28 Z1409 28)⟩,(R (R Z2582 u52 52) u54 54),Z3866⟩,⟨⟨(R u7 Z710 7),(R (R Z5639 u32 32) u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u36 Z1825 36),(R Z7793 u44 44),(R u36 Z1825 36),(R u36 Z1825 36)⟩,Z2854,Z4861⟩,⟨⟨(R (R Z967 u67 67) u81 81),Z6723,(R (R Z967 u67 67) u81 81),(R (R Z967 u67 67) u81 81)⟩,(R Z2077 u100 100),(R u63 Z3231 63),Z5110⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5374,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1224,Z7179,Z1224,Z1224⟩,Z2408,Z3718⟩,⟨⟨Z574,Z5532,Z574,Z574⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z7538 u82 82),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2646,(R (R Z3997 u32 32) u96 96)⟩,⟨⟨(R u71 Z749 71),(R Z5745 u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u97 Z1909 97),(R (R Z7828 u44 44) u52 52),(R u97 Z1909 97),(R u97 Z1909 97)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z4924 u32 32) u96 96)⟩,⟨⟨(R (R Z1017 u82 82) u92 92),Z6790,(R (R Z1017 u82 82) u92 92),(R (R Z1017 u82 82) u92 92)⟩,Z2136,Z3373,(R Z5163 u124 124)⟩⟩,⟨⟨⟨(R u7 Z343 7),Z5405,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u28 Z1290 28),Z7259,(R u28 Z1290 28),(R u28 Z1290 28)⟩,(R Z2452 u127 127),Z3775⟩,⟨⟨Z620,(R (R Z5602 u32 32) u96 96),Z620,Z620⟩,⟨(R (R Z1603 u96 96) u127 127),Z7604,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,(R (R Z2717 u100 100) u124 124),Z4541⟩,⟨⟨Z795,(R Z5781 u124 124),Z795,Z795⟩,(R (R Z1974 u110 110) u118 118),(R u57 Z2947 57),(R (R Z4980 u32 32) u96 96)⟩,⟨⟨(R (R Z1072 u69 69) u81 81),Z6851,(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,Z2200,Z3470,(R Z5233 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z5301 u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1132 7),Z6909,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2275,Z3583⟩,⟨⟨Z459,Z5461,Z459,Z459⟩,⟨(R Z1389 u92 92),(R Z7366 u44 44),(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R u57 Z2512 57),Z3833⟩,⟨⟨(R Z675 u46 46),(R (R Z5625 u32 32) u96 96),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1755,Z7777,Z1755,Z1755⟩,Z2828,(R (R Z4828 u32 32) u96 96)⟩,⟨⟨Z917,(R Z5850 u124 124),Z917,Z917⟩,(R u36 Z2036 36),(R u63 (R u57 Z3031 57) 63),Z5044⟩⟩,⟨⟨⟨Z247,(R (R Z5343 u32 32) u96 96),Z247,Z247⟩,⟨(R u71 Z1174 71),Z7008,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2334,Z3663⟩,⟨⟨Z538,(R Z5504 u124 124),Z538,Z538⟩,⟨(R (R u28 Z1419 28) u32 32),(R Z7496 u82 82),(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,(R (R Z2607 u118 118) u122 122),Z3875⟩,⟨⟨(R u7 Z719 7),(R (R Z5644 u32 32) u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R u36 Z1844 36) u44 44) u52 52),(R Z7801 u52 52),(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R (R u36 Z1844 36) u44 44) u52 52)⟩,Z2863,Z4869⟩,⟨⟨Z971,Z6753,Z971,Z971⟩,(R Z2082 u100 100),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z5118 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z5378,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1233 u96 96),(R Z7203 u82 82),(R Z1233 u96 96),(R Z1233 u96 96)⟩,(R u63 Z2420 63),Z3735⟩,⟨⟨Z581,Z5547,Z581,Z581⟩,⟨(R u62 Z1510 62),(R (R Z7561 u44 44) u82 82),(R u62 Z1510 62),(R u62 Z1510 62)⟩,Z2660,(R (R Z4261 u32 32) u96 96)⟩,⟨⟨Z762,Z5754,Z762,Z762⟩,⟨Z1928,Z7834,Z1928,Z1928⟩,(R u128 Z2912 128),Z4942⟩,⟨⟨(R Z1021 u92 92),(R Z6801 u82 82),(R Z1021 u92 92),(R Z1021 u92 92)⟩,(R Z2161 u46 46),Z3385,(R (R Z5195 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 Z363 71),(R Z5413 u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u28 Z1302 28),Z7264,(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),Z3782⟩,⟨⟨Z641,(R (R (R Z5606 u32 32) u96 96) u124 124),Z641,Z641⟩,⟨(R u97 (R u65 Z1694 65) 97),Z7654,(R u97 (R u65 Z1694 65) 97),(R u97 (R u65 Z1694 65) 97)⟩,Z2735,Z4748⟩,⟨⟨(R Z805 u96 96),(R Z5794 u124 124),(R Z805 u96 96),(R Z805 u96 96)⟩,(R u7 Z1986 7),(R u121 Z2957 121),(R (R Z4984 u32 32) u96 96)⟩,⟨⟨Z1077,Z6857,Z1077,Z1077⟩,(R Z2213 u44 44),Z3489,(R (R Z5239 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5308 u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1141 7),Z6923,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R Z2291 u124 124),Z3594⟩,⟨⟨Z485,Z5466,Z485,Z485⟩,⟨Z1393,Z7435,Z1393,Z1393⟩,(R u121 Z2538 121),Z3840⟩,⟨⟨Z683,(R (R Z5629 u32 32) u96 96),Z683,Z683⟩,⟨(R Z1791 u33 33),(R Z7783 u44 44),(R Z1791 u33 33),(R Z1791 u33 33)⟩,(R u63 Z2836 63),(R (R Z4832 u32 32) u96 96)⟩,⟨⟨Z940,(R Z5866 u124 124),Z940,Z940⟩,(R u36 Z2047 36),(R u121 Z3058 121),(R Z5054 u124 124)⟩⟩,⟨⟨⟨Z287,(R (R Z5347 u32 32) u96 96),Z287,Z287⟩,⟨Z1195,Z7073,Z1195,Z1195⟩,(R (R Z2344 u110 110) u125 125),Z3675⟩,⟨⟨(R (R Z545 u67 67) u73 73),(R (R Z5512 u32 32) u96 96),(R (R Z545 u67 67) u73 73),(R (R Z545 u67 67) u73 73)⟩,⟨(R Z1472 u61 61),(R (R Z7508 u44 44) u82 82),(R Z1472 u61 61),(R Z1472 u61 61)⟩,(R (R (R Z2612 u82 82) u118 118) u122 122),Z3879⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5650 u32 32) u96 96) u124 124),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1894 u33 33),(R Z7812 u44 44),(R Z1894 u33 33),(R Z1894 u33 33)⟩,(R Z2875 u127 127),Z4891⟩,⟨⟨(R u28 Z978 28),Z6759,(R u28 Z978 28),(R u28 Z978 28)⟩,(R u57 Z2095 57),Z3326,(R (R Z5122 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z5383,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1242 57),Z7216,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2431,Z3754⟩,⟨⟨Z590,(R Z5575 u124 124),Z590,Z590⟩,⟨Z1553,Z7579,Z1553,Z1553⟩,Z2664,(R (R Z4425 u32 32) u96 96)⟩,⟨⟨(R Z779 u32 32),Z5763,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z7848 u52 52),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u128 Z2924 128),(R (R Z4953 u32 32) u96 96)⟩,⟨⟨Z1032,Z6813,Z1032,Z1032⟩,Z2171,Z3425,(R (R Z5209 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 Z367 71),(R (R Z5433 u32 32) u96 96),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z7268 u44 44),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,(R u128 Z2486 128),Z3801⟩,⟨⟨(R (R Z651 u69 69) u73 73),(R (R Z5611 u32 32) u96 96),(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,⟨(R u97 (R u65 Z1701 65) 97),Z7659,(R u97 (R u65 Z1701 65) 97),(R u97 (R u65 Z1701 65) 97)⟩,(R (R Z2744 u54 54) u61 61),(R Z4782 u124 124)⟩,⟨⟨(R Z810 u96 96),(R Z5814 u124 124),(R Z810 u96 96),(R Z810 u96 96)⟩,(R u7 Z1997 7),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z4988 u32 32) u96 96)⟩,⟨⟨Z1082,(R Z6865 u44 44),Z1082,Z1082⟩,Z2222,Z3501,(R (R Z5243 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5275 u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1102 u54 54),(R Z6878 u44 44),(R Z1102 u54 54),(R Z1102 u54 54)⟩,Z2237,Z3545⟩,⟨⟨(R u1 Z389 1),(R (R Z5438 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u28 Z1346 28),(R (R Z7288 u44 44) u52 52),(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R u128 Z2497 128),Z3823⟩,⟨⟨Z657,(R (R Z5617 u32 32) u96 96),Z657,Z657⟩,⟨(R u36 Z1723 36),(R Z7727 u44 44),(R u36 Z1723 36),(R u36 Z1723 36)⟩,(R (R Z2767 u118 118) u125 125),Z4804⟩,⟨⟨Z875,(R Z5833 u124 124),Z875,Z875⟩,(R u71 Z2018 71),Z3018,Z5018⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R (R Z5327 u32 32) u96 96),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u71 Z1161 71),Z6983,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2306,Z3611⟩,⟨⟨(R Z492 u66 66),(R Z5479 u124 124),(R Z492 u66 66),(R Z492 u66 66)⟩,⟨(R u28 Z1403 28),(R Z7459 u52 52),(R u28 Z1403 28),(R u28 Z1403 28)⟩,Z2560,Z3861⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z5635 u32 32) u96 96),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R (R Z1816 u67 67) u100 100),Z7790,(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,(R u63 Z2843 63),Z4849⟩,⟨⟨Z961,(R Z6717 u82 82),Z961,Z961⟩,Z2070,(R u62 Z3190 62),(R (R Z5089 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5365,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1215,(R Z7170 u52 52),Z1215,Z1215⟩,Z2402,Z3712⟩,⟨⟨(R u28 Z558 28),(R (R Z5517 u32 32) u96 96),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z7534 u82 82),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R Z2637 u52 52),Z3884⟩,⟨⟨(R u71 Z745 71),(R Z5730 u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u97 Z1902 97),(R Z7823 u44 44),(R u97 Z1902 97),(R u97 Z1902 97)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z4908 u32 32) u96 96)⟩,⟨⟨Z1003,Z6786,Z1003,Z1003⟩,(R u121 Z2121 121),Z3353,Z5150⟩⟩,⟨⟨⟨(R u7 Z338 7),Z5394,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1282 u73 73) u81 81),Z7232,(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩,(R Z2448 u127 127),Z3761⟩,⟨⟨(R Z598 u92 92),(R (R Z5599 u32 32) u96 96),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1591,Z7599,Z1591,Z1591⟩,Z2705,(R (R Z4447 u32 32) u96 96)⟩,⟨⟨Z785,Z5774,Z785,Z785⟩,Z1963,(R u57 Z2941 57),Z4975⟩,⟨⟨Z1058,(R Z6837 u52 52),Z1058,Z1058⟩,(R (R Z2187 u110 110) u122 122),Z3456,(R Z5220 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5289,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z6903 u82 82),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,Z2241,Z3570⟩,⟨⟨Z452,Z5454,Z452,Z452⟩,⟨Z1367,(R Z7317 u82 82),Z1367,Z1367⟩,(R Z2502 u110 110),Z3828⟩,⟨⟨Z664,(R (R Z5621 u32 32) u96 96),Z664,Z664⟩,⟨(R u97 Z1743 97),(R Z7772 u44 44),(R u97 Z1743 97),(R u97 Z1743 97)⟩,Z2825,(R (R Z4813 u32 32) u96 96)⟩,⟨⟨Z884,Z5844,Z884,Z884⟩,(R u71 Z2023 71),(R u57 Z3022 57),(R Z5034 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5338 u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1169 71),Z7004,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R Z2318 u46 46) u61 61),Z3654⟩,⟨⟨Z518,Z5496,Z518,Z518⟩,⟨(R u28 Z1410 28),(R Z7486 u52 52),(R u28 Z1410 28),(R u28 Z1410 28)⟩,(R Z2585 u54 54),Z3868⟩,⟨⟨(R u7 Z713 7),(R (R Z5640 u32 32) u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u36 Z1831 36),(R Z7794 u52 52),(R u36 Z1831 36),(R u36 Z1831 36)⟩,Z2855,Z4864⟩,⟨⟨(R Z968 u67 67),Z6725,(R Z968 u67 67),(R Z968 u67 67)⟩,(R Z2078 u100 100),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z5113 u124 124)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z5375,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1227,Z7193,Z1227,Z1227⟩,(R u63 Z2413 63),Z3719⟩,⟨⟨Z576,Z5533,Z576,Z576⟩,⟨(R Z1499 u125 125),(R (R Z7544 u52 52) u82 82),(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2648,(R (R Z3999 u32 32) u96 96)⟩,⟨⟨(R u71 Z751 71),(R Z5748 u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u97 Z1914 97),(R Z7829 u44 44),(R u97 Z1914 97),(R u97 Z1914 97)⟩,(R u128 Z2909 128),Z4933⟩,⟨⟨(R (R Z1018 u82 82) u92 92),(R Z6793 u82 82),(R (R Z1018 u82 82) u92 92),(R (R Z1018 u82 82) u92 92)⟩,Z2145,Z3375,(R Z5176 u124 124)⟩⟩,⟨⟨⟨(R u7 Z344 7),(R Z5406 u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u28 Z1291 28),Z7260,(R u28 Z1291 28),(R u28 Z1291 28)⟩,(R Z2453 u127 127),Z3776⟩,⟨⟨Z628,(R (R Z5603 u32 32) u96 96),Z628,Z628⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z7608 u44 44),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,(R (R Z2718 u100 100) u124 124),(R Z4665 u124 124)⟩,⟨⟨Z797,Z5783,Z797,Z797⟩,(R (R Z1975 u110 110) u118 118),(R (R u57 Z2948 57) u61 61),(R (R Z4981 u32 32) u96 96)⟩,⟨⟨(R (R Z1074 u69 69) u81 81),(R Z6852 u44 44),(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,Z2207,Z3471,(R (R Z5236 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5304,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1135 7),Z6911,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2281,Z3589⟩,⟨⟨Z478,(R Z5462 u124 124),Z478,Z478⟩,⟨(R Z1390 u92 92),(R Z7368 u52 52),(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R u57 Z2518 57),Z3835⟩,⟨⟨(R Z677 u46 46),(R (R Z5626 u32 32) u96 96),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R (R Z1764 u66 66) u100 100),(R Z7778 u44 44),(R (R Z1764 u66 66) u100 100),(R (R Z1764 u66 66) u100 100)⟩,Z2829,(R (R Z4829 u32 32) u96 96)⟩,⟨⟨Z926,(R Z5858 u124 124),Z926,Z926⟩,(R u36 Z2041 36),(R u57 Z3032 57),(R Z5045 u124 124)⟩⟩,⟨⟨⟨Z267,(R (R Z5344 u32 32) u96 96),Z267,Z267⟩,⟨(R u71 Z1175 71),(R Z7014 u52 52),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2336,Z3668⟩,⟨⟨(R (R Z540 u67 67) u73 73),(R Z5506 u124 124),(R (R Z540 u67 67) u73 73),(R (R Z540 u67 67) u73 73)⟩,⟨Z1447,(R (R Z7497 u44 44) u82 82),Z1447,Z1447⟩,(R (R (R Z2608 u82 82) u118 118) u122 122),Z3876⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5645 u32 32) u96 96) u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1871,(R Z7808 u44 44),Z1871,Z1871⟩,Z2864,(R Z4874 u124 124)⟩,⟨⟨(R u28 Z972 28),Z6755,(R u28 Z972 28),(R u28 Z972 28)⟩,Z2083,(R u128 (R u126 Z3304 126) 128),(R (R Z5119 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z5379,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1234 u96 96),(R Z7204 u82 82),(R Z1234 u96 96),(R Z1234 u96 96)⟩,Z2423,Z3737⟩,⟨⟨Z583,(R Z5549 u124 124),Z583,Z583⟩,⟨(R u62 Z1518 62),(R (R Z7563 u44 44) u82 82),(R u62 Z1518 62),(R u62 Z1518 62)⟩,Z2661,(R (R Z4263 u32 32) u96 96)⟩,⟨⟨Z771,(R Z5759 u124 124),Z771,Z771⟩,⟨Z1931,(R Z7840 u52 52),Z1931,Z1931⟩,(R u128 Z2913 128),Z4946⟩,⟨⟨(R (R Z1022 u82 82) u92 92),(R (R Z6804 u52 52) u82 82),(R (R Z1022 u82 82) u92 92),(R (R Z1022 u82 82) u92 92)⟩,(R (R Z2162 u44 44) u46 46),Z3386,Z5203⟩⟩,⟨⟨⟨(R u71 Z364 71),(R Z5415 u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1305,Z7265,Z1305,Z1305⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),Z3784⟩,⟨⟨(R (R Z646 u69 69) u73 73),(R (R Z5608 u32 32) u96 96),(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,⟨(R u97 (R u65 Z1695 65) 97),Z7655,(R u97 (R u65 Z1695 65) 97),(R u97 (R u65 Z1695 65) 97)⟩,(R (R Z2740 u54 54) u61 61),(R Z4749 u124 124)⟩,⟨⟨(R Z807 u96 96),(R Z5800 u124 124),(R Z807 u96 96),(R Z807 u96 96)⟩,(R u7 Z1987 7),(R u121 Z2961 121),(R (R Z4985 u32 32) u96 96)⟩,⟨⟨Z1078,Z6858,Z1078,Z1078⟩,(R Z2214 u44 44),Z3495,(R (R Z5240 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨Z141,(R Z5310 u124 124),Z141,Z141⟩,⟨(R u7 Z1143 7),Z6937,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R (R Z2292 u100 100) u124 124),Z3595⟩,⟨⟨(R (R Z487 u66 66) u73 73),Z5467,(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,⟨(R u28 Z1396 28),Z7453,(R u28 Z1396 28),(R u28 Z1396 28)⟩,(R u121 (R u97 Z2541 97) 121),Z3854⟩,⟨⟨Z689,(R (R (R Z5630 u32 32) u96 96) u124 124),Z689,Z689⟩,⟨(R u97 Z1802 97),(R Z7785 u52 52),(R u97 Z1802 97),(R u97 Z1802 97)⟩,Z2838,(R (R Z4833 u32 32) u96 96)⟩,⟨⟨Z942,(R Z5869 u124 124),Z942,Z942⟩,(R u36 Z2048 36),(R u121 Z3059 121),(R (R Z5060 u32 32) u96 96)⟩⟩,⟨⟨⟨Z288,(R (R Z5348 u32 32) u96 96),Z288,Z288⟩,⟨(R Z1203 u32 32),Z7079,(R Z1203 u32 32),(R Z1203 u32 32)⟩,(R (R Z2345 u110 110) u125 125),Z3677⟩,⟨⟨Z546,(R (R Z5513 u32 32) u96 96),Z546,Z546⟩,⟨Z1484,(R Z7513 u82 82),Z1484,Z1484⟩,Z2613,Z3880⟩,⟨⟨(R u71 Z736 71),Z5708,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1897 u33 33),(R (R Z7813 u44 44) u52 52),(R Z1897 u33 33),(R Z1897 u33 33)⟩,(R Z2876 u127 127),(R Z4892 u124 124)⟩,⟨⟨(R u28 Z981 28),(R Z6760 u44 44),(R u28 Z981 28),(R u28 Z981 28)⟩,(R u57 Z2099 57),Z3335,(R (R Z5123 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z5388 u124 124),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u57 Z1248 57),Z7221,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2432,Z3756⟩,⟨⟨(R Z593 u92 92),(R Z5579 u124 124),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u63 Z1566 63),(R Z7584 u44 44),(R u63 Z1566 63),(R u63 Z1566 63)⟩,Z2665,(R (R Z4427 u32 32) u96 96)⟩,⟨⟨Z780,(R Z5766 u124 124),Z780,Z780⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z7849 u44 44) u52 52),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R Z2927 u118 118),Z4963⟩,⟨⟨Z1044,(R Z6814 u44 44),Z1044,Z1044⟩,Z2177,Z3427,Z5211⟩⟩,⟨⟨⟨(R u71 Z368 71),(R (R Z5434 u32 32) u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R Z1339 u82 82) u94 94) u122 122),Z7269,(R (R (R Z1339 u82 82) u94 94) u122 122),(R (R (R Z1339 u82 82) u94 94) u122 122)⟩,Z2487,Z3803⟩,⟨⟨Z652,(R (R Z5612 u32 32) u96 96),Z652,Z652⟩,⟨(R u97 (R u65 Z1703 65) 97),(R Z7685 u52 52),(R u97 (R u65 Z1703 65) 97),(R u97 (R u65 Z1703 65) 97)⟩,(R Z2745 u61 61),(R (R Z4786 u32 32) u96 96)⟩,⟨⟨(R u1 Z814 1),(R Z5821 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u71 Z2007 71),(R u62 (R u57 Z2966 57) 62),(R (R (R Z4989 u32 32) u96 96) u124 124)⟩,⟨⟨Z1087,(R Z6867 u52 52),Z1087,Z1087⟩,Z2224,Z3503,(R (R Z5244 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5277,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1105,(R (R Z6879 u44 44) u52 52),Z1105,Z1105⟩,Z2238,Z3546⟩,⟨⟨(R u1 Z398 1),(R (R Z5439 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u28 Z1347 28),(R Z7290 u52 52),(R u28 Z1347 28),(R u28 Z1347 28)⟩,Z2498,Z3824⟩,⟨⟨Z658,(R (R Z5618 u32 32) u96 96),Z658,Z658⟩,⟨(R u36 Z1724 36),Z7769,(R u36 Z1724 36),(R u36 Z1724 36)⟩,(R (R Z2769 u118 118) u125 125),Z4805⟩,⟨⟨Z877,(R Z5835 u124 124),Z877,Z877⟩,(R u71 Z2019 71),(R u63 (R u57 Z3019 57) 63),(R Z5019 u124 124)⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u100 100),Z5330,(R (R (R Z189 u66 66) u67 67) u100 100),(R (R (R Z189 u66 66) u67 67) u100 100)⟩,⟨(R u71 Z1163 71),(R Z6988 u44 44),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2310,Z3620⟩,⟨⟨Z493,Z5481,Z493,Z493⟩,⟨(R u28 Z1404 28),Z7460,(R u28 Z1404 28),(R u28 Z1404 28)⟩,Z2570,Z3862⟩,⟨⟨Z705,(R (R (R Z5636 u32 32) u96 96) u124 124),Z705,Z705⟩,⟨(R u36 Z1819 36),(R Z7791 u44 44),(R u36 Z1819 36),(R u36 Z1819 36)⟩,Z2848,Z4855⟩,⟨⟨(R (R Z964 u67 67) u81 81),Z6719,(R (R Z964 u67 67) u81 81),(R (R Z964 u67 67) u81 81)⟩,Z2071,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R Z5100 u124 124)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z5371 u124 124),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1220,Z7173,Z1220,Z1220⟩,(R u63 Z2404 63),Z3713⟩,⟨⟨(R u28 Z563 28),(R (R Z5518 u32 32) u96 96),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z7535 u44 44) u82 82),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R Z2638 u52 52),Z3885⟩,⟨⟨(R u71 Z746 71),(R Z5736 u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u97 Z1903 97),(R Z7825 u52 52),(R u97 Z1903 97),(R u97 Z1903 97)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),Z4915⟩,⟨⟨Z1006,Z6788,Z1006,Z1006⟩,(R u121 (R u97 Z2123 97) 121),Z3357,Z5151⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z5395 u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1288,Z7239,Z1288,Z1288⟩,(R Z2450 u127 127),Z3762⟩,⟨⟨Z599,(R (R Z5600 u32 32) u96 96),Z599,Z599⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z7601 u44 44),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,(R (R Z2713 u100 100) u124 124),(R (R (R Z4461 u32 32) u96 96) u124 124)⟩,⟨⟨Z788,Z5776,Z788,Z788⟩,(R (R Z1971 u110 110) u118 118),(R u57 Z2945 57),Z4976⟩,⟨⟨Z1064,Z6848,Z1064,Z1064⟩,(R (R Z2188 u110 110) u122 122),Z3458,(R (R Z5222 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z5290 u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z1127 u82 82) u94 94) u118 118),Z6905,(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R (R Z1127 u82 82) u94 94) u118 118)⟩,Z2269,Z3574⟩,⟨⟨Z453,Z5457,Z453,Z453⟩,⟨Z1378,Z7323,Z1378,Z1378⟩,Z2507,Z3829⟩,⟨⟨Z666,(R (R Z5622 u32 32) u96 96),Z666,Z666⟩,⟨(R u97 Z1744 97),(R Z7774 u52 52),(R u97 Z1744 97),(R u97 Z1744 97)⟩,Z2826,(R Z4824 u124 124)⟩,⟨⟨Z885,(R Z5845 u124 124),Z885,Z885⟩,Z2024,(R u63 (R u57 Z3029 57) 63),Z5039⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5341 u32 32) u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1171 71),(R Z7005 u44 44),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R (R Z2319 u46 46) u61 61),Z3656⟩,⟨⟨Z525,(R Z5497 u124 124),Z525,Z525⟩,⟨(R u28 Z1414 28),(R Z7490 u82 82),(R u28 Z1414 28),(R u28 Z1414 28)⟩,(R (R Z2586 u52 52) u54 54),Z3873⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5641 u32 32) u96 96) u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R u36 Z1839 36) u44 44) u52 52),(R Z7796 u52 52),(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R (R u36 Z1839 36) u44 44) u52 52)⟩,Z2857,(R Z4866 u124 124)⟩,⟨⟨(R (R Z969 u67 67) u81 81),Z6726,(R (R Z969 u67 67) u81 81),(R (R Z969 u67 67) u81 81)⟩,(R Z2079 u100 100),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z5116 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 Z317 7),Z5376,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1230 u96 96),(R Z7198 u44 44),(R Z1230 u96 96),(R Z1230 u96 96)⟩,(R u63 Z2415 63),Z3722⟩,⟨⟨Z577,(R Z5540 u124 124),Z577,Z577⟩,⟨(R u62 Z1507 62),(R Z7551 u82 82),(R u62 Z1507 62),(R u62 Z1507 62)⟩,Z2649,(R (R Z4139 u32 32) u96 96)⟩,⟨⟨Z754,(R Z5750 u124 124),Z754,Z754⟩,⟨(R Z1921 u69 69),(R Z7832 u52 52),(R Z1921 u69 69),(R Z1921 u69 69)⟩,Z2910,(R Z4935 u124 124)⟩,⟨⟨(R Z1019 u82 82),(R Z6794 u82 82),(R Z1019 u82 82),(R Z1019 u82 82)⟩,(R (R Z2157 u44 44) u46 46),Z3376,(R Z5181 u124 124)⟩⟩,⟨⟨⟨(R u71 Z361 71),Z5409,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u28 Z1299 28),(R Z7261 u44 44),(R u28 Z1299 28),(R u28 Z1299 28)⟩,Z2454,Z3778⟩,⟨⟨Z629,(R (R Z5604 u32 32) u96 96),Z629,Z629⟩,⟨(R u97 (R u65 Z1689 65) 97),(R Z7639 u44 44),(R u97 (R u65 Z1689 65) 97),(R u97 (R u65 Z1689 65) 97)⟩,Z2719,(R Z4667 u124 124)⟩,⟨⟨Z799,(R Z5784 u124 124),Z799,Z799⟩,(R (R Z1976 u110 110) u118 118),(R u121 Z2955 121),(R (R Z4982 u32 32) u96 96)⟩,⟨⟨(R (R Z1075 u69 69) u81 81),Z6853,(R (R Z1075 u69 69) u81 81),(R (R Z1075 u69 69) u81 81)⟩,(R Z2210 u44 44),Z3472,(R (R Z5237 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5305 u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1137 7),Z6912,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R (R Z2289 u100 100) u124 124),Z3591⟩,⟨⟨Z479,Z5464,Z479,Z479⟩,⟨(R Z1391 u92 92),Z7369,(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R u57 Z2525 57),Z3837⟩,⟨⟨(R Z678 u46 46),(R (R Z5627 u32 32) u96 96),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1765,Z7779,Z1765,Z1765⟩,(R u63 Z2830 63),(R (R Z4830 u32 32) u96 96)⟩,⟨⟨Z935,(R Z5860 u124 124),Z935,Z935⟩,(R u36 Z2042 36),(R u57 Z3033 57),Z5048⟩⟩,⟨⟨⟨Z268,(R (R Z5345 u32 32) u96 96),Z268,Z268⟩,⟨Z1182,(R (R Z7032 u44 44) u52 52),Z1182,Z1182⟩,Z2339,Z3671⟩,⟨⟨(R (R Z541 u67 67) u73 73),(R (R Z5510 u32 32) u96 96),(R (R Z541 u67 67) u73 73),(R (R Z541 u67 67) u73 73)⟩,⟨(R Z1469 u61 61),(R Z7498 u82 82),(R Z1469 u61 61),(R Z1469 u61 61)⟩,(R (R Z2610 u82 82) u122 122),Z3877⟩,⟨⟨(R u7 Z722 7),(R (R Z5647 u32 32) u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1879,(R Z7810 u52 52),Z1879,Z1879⟩,(R Z2872 u127 127),Z4876⟩,⟨⟨Z973,Z6756,Z973,Z973⟩,(R u57 Z2086 57),(R u128 (R (R (R Z3315 u96 96) u124 124) u127 127) 128),(R (R Z5120 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z5380 u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1235,(R (R Z7211 u44 44) u82 82),Z1235,Z1235⟩,Z2428,Z3738⟩,⟨⟨Z585,(R Z5557 u124 124),Z585,Z585⟩,⟨(R u62 Z1519 62),(R (R Z7564 u52 52) u82 82),(R u62 Z1519 62),(R u62 Z1519 62)⟩,Z2662,(R (R Z4317 u32 32) u96 96)⟩,⟨⟨Z773,Z5761,Z773,Z773⟩,⟨Z1937,(R Z7843 u44 44),Z1937,Z1937⟩,(R u128 Z2921 128),Z4948⟩,⟨⟨Z1023,Z6807,Z1023,Z1023⟩,Z2164,Z3388,Z5204⟩⟩,⟨⟨⟨(R u71 Z365 71),(R (R Z5418 u32 32) u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1313,Z7266,Z1313,Z1313⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),Z3787⟩,⟨⟨(R (R Z647 u69 69) u73 73),(R (R Z5609 u32 32) u96 96),(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,⟨(R u97 (R u65 Z1698 65) 97),(R Z7656 u44 44),(R u97 (R u65 Z1698 65) 97),(R u97 (R u65 Z1698 65) 97)⟩,(R (R Z2741 u54 54) u61 61),(R (R Z4755 u32 32) u96 96)⟩,⟨⟨(R Z808 u96 96),(R Z5809 u124 124),(R Z808 u96 96),(R Z808 u96 96)⟩,(R u7 Z1990 7),(R u121 Z2962 121),(R (R Z4986 u32 32) u96 96)⟩,⟨⟨Z1079,(R Z6859 u44 44),Z1079,Z1079⟩,Z2215,Z3498,(R (R Z5241 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u36 Z161 36),(R (R Z5314 u32 32) u96 96),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u7 Z1146 7),(R Z6950 u82 82),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R (R Z2293 u100 100) u124 124),Z3596⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z5469,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,⟨(R u28 Z1397 28),Z7454,(R u28 Z1397 28),(R u28 Z1397 28)⟩,(R u121 Z2544 121),Z3858⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z5632 u32 32) u96 96),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u97 Z1803 97),(R Z7787 u44 44),(R u97 Z1803 97),(R u97 Z1803 97)⟩,(R u63 Z2839 63),(R (R Z4834 u32 32) u96 96)⟩,⟨⟨Z948,Z6057,Z948,Z948⟩,(R u36 Z2049 36),(R u121 Z3060 121),(R Z5071 u124 124)⟩⟩,⟨⟨⟨Z289,(R (R Z5349 u32 32) u96 96),Z289,Z289⟩,⟨Z1205,Z7149,Z1205,Z1205⟩,(R (R Z2346 u110 110) u125 125),Z3707⟩,⟨⟨(R u28 Z549 28),(R (R Z5514 u32 32) u96 96),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1485,(R (R Z7518 u44 44) u82 82),Z1485,Z1485⟩,Z2632,Z3881⟩,⟨⟨(R u71 Z739 71),(R Z5715 u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u97 Z1898 97),(R Z7814 u44 44),(R u97 Z1898 97),(R u97 Z1898 97)⟩,(R Z2877 u127 127),(R Z4896 u124 124)⟩,⟨⟨(R u28 Z984 28),Z6761,(R u28 Z984 28),(R u28 Z984 28)⟩,(R u121 Z2112 121),Z3337,(R (R Z5124 u32 32) u96 96)⟩⟩,⟨⟨⟨Z334,Z5390,Z334,Z334⟩,⟨(R u121 Z1265 121),(R Z7223 u44 44),(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2434,Z3758⟩,⟨⟨(R Z595 u92 92),(R Z5582 u124 124),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u63 Z1572 63),(R Z7586 u52 52),(R u63 Z1572 63),(R u63 Z1572 63)⟩,Z2693,(R (R Z4429 u32 32) u96 96)⟩,⟨⟨(R Z781 u32 32),Z5768,(R Z781 u32 32),(R Z781 u32 32)⟩,⟨Z1951,(R Z7852 u52 52),Z1951,Z1951⟩,(R u57 Z2933 57),(R Z4964 u124 124)⟩,⟨⟨Z1046,(R Z6816 u52 52),Z1046,Z1046⟩,(R (R Z2183 u110 110) u122 122),Z3428,Z5212⟩⟩,⟨⟨⟨(R u71 Z369 71),(R (R Z5435 u32 32) u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122),Z7273,(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122),(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122)⟩,(R u128 Z2488 128),Z3805⟩,⟨⟨Z653,(R (R Z5613 u32 32) u96 96),Z653,Z653⟩,⟨(R u97 (R u65 Z1704 65) 97),Z7697,(R u97 (R u65 Z1704 65) 97),(R u97 (R u65 Z1704 65) 97)⟩,Z2758,Z4790⟩,⟨⟨(R u1 Z817 1),(R Z5826 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u71 Z2010 71),(R u62 (R u57 Z2970 57) 62),(R Z5010 u124 124)⟩,⟨⟨Z1088,Z6869,Z1088,Z1088⟩,Z2228,Z3505,(R (R (R Z5245 u32 32) u96 96) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),(R Z5283 u124 124),(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨(R (R Z1123 u82 82) u94 94),Z6892,(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,Z2239,Z3564⟩,⟨⟨Z440,(R (R Z5440 u32 32) u96 96),Z440,Z440⟩,⟨(R u28 Z1349 28),Z7298,(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R u128 Z2499 128),Z3826⟩,⟨⟨Z660,(R (R Z5619 u32 32) u96 96),Z660,Z660⟩,⟨(R u36 Z1726 36),Z7770,(R u36 Z1726 36),(R u36 Z1726 36)⟩,(R (R Z2770 u118 118) u125 125),Z4807⟩,⟨⟨Z879,Z5840,Z879,Z879⟩,(R u71 Z2021 71),(R u57 Z3020 57),Z5026⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),Z5334,(R (R (R Z190 u66 66) u67 67) u100 100),(R (R (R Z190 u66 66) u67 67) u100 100)⟩,⟨(R u71 Z1165 71),Z7001,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2313,Z3644⟩,⟨⟨Z503,(R Z5492 u124 124),Z503,Z503⟩,⟨(R u28 Z1408 28),Z7473,(R u28 Z1408 28),(R u28 Z1408 28)⟩,(R (R Z2581 u52 52) u54 54),Z3863⟩,⟨⟨(R u7 Z707 7),(R (R Z5638 u32 32) u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u36 Z1822 36),(R (R Z7792 u44 44) u52 52),(R u36 Z1822 36),(R u36 Z1822 36)⟩,Z2852,(R Z4857 u124 124)⟩,⟨⟨(R (R Z966 u67 67) u81 81),Z6720,(R (R Z966 u67 67) u81 81),(R (R Z966 u67 67) u81 81)⟩,Z2072,(R u63 Z3228 63),(R (R Z5102 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5373,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1221,Z7176,Z1221,Z1221⟩,(R u63 Z2407 63),Z3716⟩,⟨⟨Z573,(R (R (R Z5519 u32 32) u96 96) u124 124),Z573,Z573⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z7537 u52 52) u82 82),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2645,Z3886⟩,⟨⟨(R u71 Z748 71),(R Z5741 u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1905,(R Z7827 u44 44),Z1905,Z1905⟩,(R (R Z2902 u54 54) u64 64),Z4918⟩,⟨⟨Z1015,(R Z6789 u44 44),Z1015,Z1015⟩,(R u121 (R u97 Z2126 97) 121),Z3372,(R Z5155 u124 124)⟩⟩,⟨⟨⟨(R u7 Z342 7),(R Z5401 u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u28 Z1289 28),Z7258,(R u28 Z1289 28),(R u28 Z1289 28)⟩,(R Z2451 u127 127),Z3763⟩,⟨⟨Z609,(R (R Z5601 u32 32) u96 96),Z609,Z609⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z7603 u52 52),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,(R (R Z2716 u100 100) u124 124),(R (R (R Z4463 u32 32) u96 96) u124 124)⟩,⟨⟨Z791,(R Z5777 u124 124),Z791,Z791⟩,(R Z1973 u118 118),(R u57 Z2946 57),(R Z4977 u124 124)⟩,⟨⟨(R (R Z1070 u69 69) u81 81),Z6849,(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,Z2189,Z3469,Z5231⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z5296 u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z1128 u82 82) u94 94) u118 118),Z6906,(R (R (R Z1128 u82 82) u94 94) u118 118),(R (R (R Z1128 u82 82) u94 94) u118 118)⟩,Z2272,Z3581⟩,⟨⟨Z456,Z5460,Z456,Z456⟩,⟨(R Z1388 u92 92),Z7362,(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R u57 Z2509 57),Z3830⟩,⟨⟨Z669,(R (R (R Z5623 u32 32) u96 96) u124 124),Z669,Z669⟩,⟨(R u97 Z1746 97),Z7775,(R u97 Z1746 97),(R u97 Z1746 97)⟩,(R u63 Z2827 63),(R (R Z4827 u32 32) u96 96)⟩,⟨⟨Z890,(R Z5848 u124 124),Z890,Z890⟩,Z2030,(R u63 (R u57 Z3030 57) 63),Z5042⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5342 u32 32) u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1172 71),(R Z7007 u52 52),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R Z2320 u46 46) u61 61),Z3658⟩,⟨⟨Z529,(R Z5501 u124 124),Z529,Z529⟩,⟨(R (R u28 Z1415 28) u32 32),(R Z7492 u82 82),(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,Z2589,Z3874⟩,⟨⟨(R u7 Z716 7),(R (R Z5643 u32 32) u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R u36 Z1842 36) u44 44) u52 52),(R Z7799 u44 44),(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R (R u36 Z1842 36) u44 44) u52 52)⟩,Z2858,Z4868⟩,⟨⟨Z970,Z6751,Z970,Z970⟩,(R Z2081 u100 100),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z5117 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z5377,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1232 u96 96),Z7199,(R Z1232 u96 96),(R Z1232 u96 96)⟩,(R u63 Z2418 63),Z3733⟩,⟨⟨Z579,Z5545,Z579,Z579⟩,⟨(R u62 Z1509 62),(R (R Z7557 u44 44) u82 82),(R u62 Z1509 62),(R u62 Z1509 62)⟩,Z2658,(R (R Z4201 u32 32) u96 96)⟩,⟨⟨Z758,Z5753,Z758,Z758⟩,⟨Z1925,(R Z7833 u44 44),Z1925,Z1925⟩,Z2911,(R (R Z4939 u32 32) u96 96)⟩,⟨⟨(R (R Z1020 u82 82) u92 92),(R Z6795 u82 82),(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,(R (R Z2159 u44 44) u46 46),Z3382,(R Z5188 u124 124)⟩⟩,⟨⟨⟨(R u71 Z362 71),(R Z5410 u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u28 Z1300 28),(R Z7263 u52 52),(R u28 Z1300 28),(R u28 Z1300 28)⟩,Z2463,Z3780⟩,⟨⟨Z635,(R (R Z5605 u32 32) u96 96),Z635,Z635⟩,⟨(R u97 (R u65 Z1692 65) 97),Z7652,(R u97 (R u65 Z1692 65) 97),(R u97 (R u65 Z1692 65) 97)⟩,Z2731,(R (R Z4738 u32 32) u96 96)⟩,⟨⟨Z802,(R Z5786 u124 124),Z802,Z802⟩,(R u7 Z1981 7),(R u121 Z2956 121),(R (R Z4983 u32 32) u96 96)⟩,⟨⟨Z1076,Z6855,Z1076,Z1076⟩,(R Z2212 u44 44),Z3488,(R (R Z5238 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5307,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1139 7),Z6920,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R Z2290 u100 100),Z3593⟩,⟨⟨Z482,Z5465,Z482,Z482⟩,⟨(R Z1392 u92 92),(R Z7373 u44 44),(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R u121 Z2535 121),Z3839⟩,⟨⟨Z679,(R (R Z5628 u32 32) u96 96),Z679,Z679⟩,⟨(R u36 Z1773 36),Z7781,(R u36 Z1773 36),(R u36 Z1773 36)⟩,Z2832,(R (R Z4831 u32 32) u96 96)⟩,⟨⟨Z938,(R Z5864 u124 124),Z938,Z938⟩,Z2044,(R u57 Z3034 57),(R Z5052 u124 124)⟩⟩,⟨⟨⟨Z270,(R (R Z5346 u32 32) u96 96),Z270,Z270⟩,⟨Z1186,Z7059,Z1186,Z1186⟩,(R (R Z2342 u110 110) u125 125),Z3672⟩,⟨⟨(R (R Z543 u67 67) u73 73),(R (R Z5511 u32 32) u96 96),(R (R Z543 u67 67) u73 73),(R (R Z543 u67 67) u73 73)⟩,⟨(R Z1470 u61 61),(R (R Z7499 u52 52) u82 82),(R Z1470 u61 61),(R Z1470 u61 61)⟩,(R (R (R Z2611 u82 82) u118 118) u122 122),Z3878⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5648 u32 32) u96 96) u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1885,Z7811,Z1885,Z1885⟩,(R Z2873 u127 127),(R Z4881 u124 124)⟩,⟨⟨(R u28 Z975 28),Z6757,(R u28 Z975 28),(R u28 Z975 28)⟩,(R u57 Z2089 57),Z3323,(R (R Z5121 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z5382,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1239 57),(R Z7212 u82 82),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2429,Z3739⟩,⟨⟨Z587,Z5574,Z587,Z587⟩,⟨(R u62 Z1520 62),Z7572,(R u62 Z1520 62),(R u62 Z1520 62)⟩,Z2663,(R (R Z4319 u32 32) u96 96)⟩,⟨⟨Z776,Z5762,Z776,Z776⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z7844 u44 44) u52 52),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u128 Z2922 128),(R Z4950 u124 124)⟩,⟨⟨Z1027,Z6809,Z1027,Z1027⟩,Z2166,Z3422,(R Z5206 u124 124)⟩⟩,⟨⟨⟨(R u71 Z366 71),(R (R Z5432 u32 32) u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122),Z7267,(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122),(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122)⟩,Z2485,Z3789⟩,⟨⟨(R (R Z650 u69 69) u73 73),(R (R Z5610 u32 32) u96 96),(R (R Z650 u69 69) u73 73),(R (R Z650 u69 69) u73 73)⟩,⟨(R u97 (R u65 Z1700 65) 97),(R Z7658 u52 52),(R u97 (R u65 Z1700 65) 97),(R u97 (R u65 Z1700 65) 97)⟩,(R (R Z2743 u54 54) u61 61),(R (R Z4771 u32 32) u96 96)⟩,⟨⟨(R Z809 u96 96),(R Z5812 u124 124),(R Z809 u96 96),(R Z809 u96 96)⟩,(R u7 Z1993 7),(R u121 Z2963 121),(R (R Z4987 u32 32) u96 96)⟩,⟨⟨Z1081,(R Z6861 u52 52),Z1081,Z1081⟩,Z2220,Z3500,(R (R Z5242 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨Z162,Z5318,Z162,Z162⟩,⟨(R u7 Z1149 7),(R (R Z6955 u44 44) u82 82),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R (R Z2294 u100 100) u124 124),Z3606⟩,⟨⟨(R (R Z490 u66 66) u73 73),(R Z5471 u124 124),(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,⟨(R u28 Z1398 28),Z7456,(R u28 Z1398 28),(R u28 Z1398 28)⟩,(R u121 (R u97 Z2547 97) 121),Z3859⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z5633 u32 32) u96 96),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u97 Z1805 97),Z7788,(R u97 Z1805 97),(R u97 Z1805 97)⟩,(R u63 Z2840 63),(R (R Z4835 u32 32) u96 96)⟩,⟨⟨Z950,Z6513,Z950,Z950⟩,Z2058,(R (R Z3069 u124 124) u127 127),(R (R Z5075 u32 32) u96 96)⟩⟩,⟨⟨⟨Z293,(R (R (R Z5350 u32 32) u96 96) u124 124),Z293,Z293⟩,⟨Z1209,(R Z7154 u44 44),Z1209,Z1209⟩,(R Z2347 u125 125),Z3708⟩,⟨⟨(R u28 Z552 28),(R (R Z5515 u32 32) u96 96),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1487,(R (R Z7520 u52 52) u82 82),Z1487,Z1487⟩,(R Z2634 u52 52),Z3882⟩,⟨⟨(R u71 Z740 71),(R Z5723 u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1899,(R Z7815 u52 52),Z1899,Z1899⟩,Z2878,(R Z4899 u124 124)⟩,⟨⟨(R u28 Z987 28),Z6784,(R u28 Z987 28),(R u28 Z987 28)⟩,(R u121 Z2115 121),Z3351,(R (R (R Z5125 u32 32) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z5391,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1268 121),(R Z7225 u52 52),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2438,Z3759⟩,⟨⟨(R Z596 u92 92),(R Z5584 u124 124),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R Z1574 u32 32),Z7597,(R Z1574 u32 32),(R Z1574 u32 32)⟩,Z2696,(R (R Z4431 u32 32) u96 96)⟩,⟨⟨(R Z783 u32 32),Z5770,(R Z783 u32 32),(R Z783 u32 32)⟩,Z1954,(R u57 Z2939 57),(R (R Z4966 u32 32) u96 96)⟩,⟨⟨Z1051,Z6818,Z1051,Z1051⟩,(R (R Z2185 u110 110) u122 122),Z3446,Z5214⟩⟩,⟨⟨⟨(R u71 Z370 71),(R (R Z5436 u32 32) u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1341,Z7275,Z1341,Z1341⟩,Z2489,Z3806⟩,⟨⟨Z654,(R (R Z5614 u32 32) u96 96),Z654,Z654⟩,⟨(R u97 Z1706 97),(R Z7701 u44 44),(R u97 Z1706 97),(R u97 Z1706 97)⟩,Z2761,(R Z4797 u124 124)⟩,⟨⟨(R u1 Z823 1),Z5829,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u71 Z2012 71),(R u62 (R u57 Z2971 57) 62),Z5015⟩,⟨⟨(R Z1098 u54 54),(R Z6874 u44 44),(R Z1098 u54 54),(R Z1098 u54 54)⟩,Z2234,Z3519,Z5265⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26817 ok26817)
