import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s30621 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457381) (lf 90117) (lf 90117)) (node (lf 10805780625) (lf 9150539922645040398388) (lf 10805780625) (lf 10805780625)) (node (lf 13758980291) (lf 8191020978444014092300) (lf 13758980291) (lf 13758980291)) (lf 135805726941383)) (node (node (lf 42334217805837) (lf 7822194189957278826520) (lf 42334217805837) (lf 42334217805837)) (node (lf 12550758563) (lf 8265105217603160948794) (lf 12550758563) (lf 12550758563)) (node (lf 132505178579089) (lf 738672805482364950) (lf 132505178579089) (lf 132505178579089)) (lf 140753663525072)) (node (node (lf 29139004497941) (lf 126454038577176) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228309031) (lf 8855446079352376918102) (lf 4228309031) (lf 4228309031)) (node (lf 9076798001593970114710) (lf 972881980096708670) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 17249018081)) (node (node (lf 88520954929289) (lf 8264952087519248678956) (lf 88520954929289) (lf 88520954929289)) (node (lf 14161584323) (lf 134701181108260) (lf 14161584323) (lf 14161584323)) (lf 123710025195727) (lf 3260721))) (node (node (node (lf 1335443) (lf 3482023) (lf 1335443) (lf 1335443)) (node (lf 12013887651) (lf 125356405981236) (lf 12013887651) (lf 12013887651)) (node (lf 114912724082885) (lf 7969759128750899150860) (lf 114912724082885) (lf 114912724082885)) (lf 1621361844068098148)) (node (node (lf 918828892453707908) (lf 7896026202248525037592) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1062944631225090188) (lf 9150666026733141884986) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14430134419) (lf 972859989864153110) (lf 14430134419) (lf 14430134419)) (lf 2023635)) (node (node (lf 99516339626117) (lf 7896017197248293535772) (lf 99516339626117) (lf 99516339626117)) (node (lf 3691421721) (lf 126458467762266) (lf 3691421721) (lf 3691421721)) (lf 15101272279) (lf 3293449)) (node (node (lf 120407060603027) (lf 102266124582956) (lf 120407060603027) (lf 120407060603027)) (node (lf 125908377182403) (lf 1103512764549021776) (lf 125908377182403) (lf 125908377182403)) (lf 123710025212065) (lf 3211583))) (node (node (node (lf 11074117765) (lf 3539325) (lf 11074117765) (lf 11074117765)) (node (lf 15369281669) (lf 8265096208204882935862) (lf 15369281669) (lf 15369281669)) (node (lf 7449747535) (lf 6051207677487115059220) (lf 7449747535) (lf 7449747535)) (lf 1941709)) (node (node (lf 1187857) (lf 8486421091800106762264) (lf 1187857) (lf 1187857)) (node (lf 16040452263) (lf 8855473095452583051340) (lf 16040452263) (lf 16040452263)) (node (lf 119311307415701) (lf 999887085186564128) (lf 119311307415701) (lf 119311307415701)) (lf 8121147479)) (node (node (lf 84023517546404981246148614) (lf 102265050841116) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 104466155454634) (lf 136354743648356) (lf 104466155454634) (lf 104466155454634)) (lf 12765696389844703002698) (lf 3490073)) (node (node (lf 88521223397517) (lf 9150620983040286703660) (lf 88521223397517) (lf 88521223397517)) (node (lf 98531217821735768159698950) (lf 7674521149379438624776) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 6913040483) (lf 3391821))) (node (node (node (lf 9739988966106397196292) (lf 1117015860944044043) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11208532105) (lf 9150611981338590085174) (lf 11208532105) (lf 11208532105)) (node (lf 16040845519) (lf 882786897804951572) (lf 16040845519) (lf 16040845519)) (lf 132507192058031)) (node (node (lf 936836693155217544) (lf 9150548914451132366872) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 12282388643) (lf 9150593983432754987092) (lf 12282388643) (lf 12282388643)) (node (lf 122610110881991) (lf 891806191687614506) (lf 122610110881991) (lf 122610110881991)) (lf 1153058410315284696)) (node (node (lf 2214797335) (lf 123155772080156) (lf 2214797335) (lf 2214797335)) (node (lf 12819325111) (lf 738667312957390860) (lf 12819325111) (lf 12819325111)) (lf 14832853205) (lf 3162407)) (node (node (lf 6375596059) (lf 7896044232040197341236) (lf 6375596059) (lf 6375596059)) (node (lf 14027366537) (lf 972852293282758664) (lf 14027366537) (lf 14027366537)) (lf 13134604255219358924836) (lf 3424599)))) (node (node (node (node (lf 155659) (lf 3424615) (lf 155659) (lf 155659)) (node (lf 1008894837687255184) (lf 9150548929844295155764) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 14698537163) (lf 6272568601973985820684) (lf 14698537163) (lf 14698537163)) (lf 1108016365720846534)) (node (node (lf 112709673787525) (lf 8855211858086892765208) (lf 112709673787525) (lf 112709673787525)) (node (lf 33538393350187) (lf 8855419042361449857082) (lf 33538393350187) (lf 33538393350187)) (node (lf 132506252353681) (lf 765694407004733462) (lf 132506252353681) (lf 132506252353681)) (lf 974931)) (node (node (lf 86321931657363) (lf 6641602571436743295004) (lf 86321931657363) (lf 86321931657363)) (node (lf 105015642841255) (lf 125358687682646) (lf 105015642841255) (lf 105015642841255)) (node (lf 48934106603545) (lf 999907975907491910) (lf 48934106603545) (lf 48934106603545)) (lf 2105569)) (node (node (lf 119307817394325) (lf 98967589650476) (lf 119307817394325) (lf 119307817394325)) (node (lf 15235342531) (lf 134701583761450) (lf 15235342531) (lf 15235342531)) (lf 123160269373654) (lf 3424565))) (node (node (node (lf 1089541) (lf 3424633) (lf 1089541) (lf 1089541)) (node (lf 55528357404707) (lf 9150666023434607001652) (lf 55528357404707) (lf 55528357404707)) (node (lf 112713566560397) (lf 999876089398820876) (lf 112713566560397) (lf 112713566560397)) (lf 15906463915)) (node (node (lf 385035) (lf 8855256894083166552088) (lf 385035) (lf 385035)) (node (lf 3288719399) (lf 9150539935839179931724) (lf 3288719399) (lf 3288719399)) (node (lf 48933972369477) (lf 8191075029336124031002) (lf 48933972369477) (lf 48933972369477)) (lf 1728691)) (node (node (lf 6641530511650192507012) (lf 8855247889082935050268) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 171527438237720) (lf 8855464099248444571744) (lf 171527438237720) (lf 171527438237720)) (lf 14564384921) (lf 3326221)) (node (node (lf 119857237680274) (lf 8265096202707324796972) (lf 119857237680274) (lf 119857237680274)) (node (lf 15369674949) (lf 6051162634893771505672) (lf 15369674949) (lf 15369674949)) (lf 123710025113761) (lf 3350935))) (node (node (node (lf 13221798021) (lf 10200743943) (lf 13221798021) (lf 13221798021)) (node (lf 10846928735012479320070) (lf 9150539923744552026166) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 6375989319) (lf 7969669061156398088212) (lf 6375989319) (lf 6375989319)) (lf 16175177901)) (node (node (lf 2214731785) (lf 7896161310237346398232) (lf 2214731785) (lf 2214731785)) (node (lf 11216124826914795126800) (lf 136353133035596) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 9002984002601856041108) (lf 972867685371478052) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 7986667575)) (node (node (lf 118207768879251) (lf 8265096193911231774748) (lf 118207768879251) (lf 118207768879251)) (node (lf 855786745484361882) (lf 136355548954736) (lf 855786745484361882) (lf 855786745484361882)) (lf 104576584825607806998102042) (lf 3277083)) (node (node (lf 121506840682645) (lf 136350985551916) (lf 121506840682645) (lf 121506840682645)) (node (lf 14430101703) (lf 7969714090555602108424) (lf 14430101703) (lf 14430101703)) (lf 15369789603) (lf 3211601))) (node (node (node (lf 10268778629) (lf 6346382606463792283672) (lf 10268778629) (lf 10268778629)) (node (lf 11141415048) (lf 126456051843126) (lf 11141415048) (lf 11141415048)) (node (lf 12396644407632502292496) (lf 8191327227616722354196) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 1974385)) (node (node (lf 10134659219) (lf 119856968712216) (lf 10134659219) (lf 10134659219)) (node (lf 1482805) (lf 125358553464916) (lf 1482805) (lf 1482805)) (node (lf 122609976631495) (lf 999892582744703018) (lf 122609976631495) (lf 122609976631495)) (lf 1007707)) (node (node (lf 5972893719) (lf 125354795368476) (lf 5972893719) (lf 5972893719)) (node (lf 17248542881) (lf 936825696562053132) (lf 17248542881) (lf 17248542881)) (lf 15101305037) (lf 3309863)) (node (node (lf 1318945) (lf 9150422829054728552500) (lf 1318945) (lf 1318945)) (node (lf 972891882010476680) (lf 5682263784414951669772) (lf 972891882010476680) (lf 972891882010476680)) (lf 9003074083391570215076) (lf 3473755)))) (node (node (node (node (lf 548883) (lf 3162479) (lf 548883) (lf 548883)) (node (lf 2886000675) (lf 119858847760436) (lf 2886000675) (lf 2886000675)) (node (lf 44535388921925) (lf 7674521151578461880332) (lf 44535388921925) (lf 44535388921925)) (lf 1108016365720617126)) (node (node (lf 95118293049477) (lf 7896017195049270280216) (lf 95118293049477) (lf 95118293049477)) (node (lf 26941055082509) (lf 9150593969139103825978) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107603027) (lf 8191210135125922136086) (lf 6107603027) (lf 6107603027)) (lf 811091)) (node (node (lf 117108525670547) (lf 8486276978811053899804) (lf 117108525670547) (lf 117108525670547)) (node (lf 135802505322663) (lf 131955757547606) (lf 135802505322663) (lf 135802505322663)) (node (lf 66526963769429) (lf 972891875701358672) (lf 66526963769429) (lf 66526963769429)) (lf 3318163)) (node (node (lf 972865490711134344) (lf 8855256905078282829868) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1613893) (lf 114357464334384) (lf 1613893) (lf 1613893)) (lf 1843297) (lf 3178809))) (node (node (node (lf 2483134469) (lf 3187075) (lf 2483134469) (lf 2483134469)) (node (lf 12148056227) (lf 8855274924974350483510) (lf 12148056227) (lf 12148056227)) (node (lf 8707800064226900869260) (lf 7674737324360576057356) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 15235375275)) (node (node (lf 647215) (lf 8264979098121896673304) (lf 647215) (lf 647215)) (node (lf 4228243499) (lf 9150566957436944203852) (lf 4228243499) (lf 4228243499)) (node (lf 12544308436063486623764) (lf 8191210137324945391642) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 958549)) (node (node (lf 7822230220957683957892) (lf 8855256896282189807644) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 34638576050203) (lf 9150621011627589025888) (lf 34638576050203) (lf 34638576050203)) (lf 14564368537) (lf 3260687)) (node (node (lf 1286173) (lf 8265105209906579554348) (lf 1286173) (lf 1286173)) (node (lf 117111747289221) (lf 7453115184498247565320) (lf 117111747289221) (lf 117111747289221)) (lf 141302345375905) (lf 3211591))) (node (node (node (lf 319495) (lf 12080021515) (lf 319495) (lf 319495)) (node (lf 88859811120685952352403462) (lf 117659958689846) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14027448519) (lf 8191093040436098662420) (lf 14027448519) (lf 14027448519)) (lf 1957999)) (node (node (lf 5436088337) (lf 8486457120597125791768) (lf 5436088337) (lf 5436088337)) (node (lf 3691421747) (lf 8855401042256591503444) (lf 3691421747) (lf 3691421747)) (node (lf 52232775721031) (lf 7969849215037097885734) (lf 52232775721031) (lf 52232775721031)) (lf 16577781975)) (node (node (lf 963853893275631750) (lf 9150539909450900865052) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4094074925) (lf 1103496267042521096) (lf 4094074925) (lf 4094074925)) (lf 122610245066907) (lf 3440925)) (node (node (lf 990878240020267148) (lf 7896026217641687826484) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8486466157489704943750) (lf 738665108900970504) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1859779) (lf 3342673))) (node (node (node (lf 1253513) (lf 8043483061248158040088) (lf 1253513) (lf 1253513)) (node (lf 90067113590792198824411146) (lf 8486421110491804434490) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14027448525) (lf 1071938082557460500) (lf 14027448525) (lf 14027448525)) (lf 62129454063665)) (node (node (lf 10403111059) (lf 9150593950447406153752) (lf 10403111059) (lf 10403111059)) (node (lf 4094074901) (lf 131955623329876) (lf 4094074901) (lf 4094074901)) (node (lf 122609976533143) (lf 972891874627551280) (lf 122609976533143) (lf 122609976533143)) (lf 2105589)) (node (node (lf 2214797321) (lf 9150666010240467468316) (lf 2214797321) (lf 2214797321)) (node (lf 17181425824) (lf 76974069186572) (lf 17181425824) (lf 17181425824)) (lf 14832738461) (lf 3244331)) (node (node (lf 10625473221738958618640) (lf 9150503893848021368884) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 118761216049288) (lf 6272559594774731063308) (lf 118761216049288) (lf 118761216049288)) (lf 61029942616103) (lf 3375457)))) (node (node (node (node (lf 1335429) (lf 3342703) (lf 1335429) (lf 1335429)) (node (lf 15235063971) (lf 123157382692916) (lf 15235063971) (lf 15235063971)) (node (lf 1495239061920104516) (lf 7969732107153134878732) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 66528037642343)) (node (node (lf 774704907479523460) (lf 8855247886883911794712) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 95119232770189) (lf 125356808634426) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916739) (lf 882787997316579350) (lf 14295916739) (lf 14295916739)) (lf 2023669)) (node (node (lf 117108525703317) (lf 6715425576528734748700) (lf 117108525703317) (lf 117108525703317)) (node (lf 1107989974220161190) (lf 8855464095949909688410) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 123709622509781) (lf 8781650096957661364312) (lf 123709622509781) (lf 123709622509781)) (lf 3178761)) (node (node (lf 50031738740763) (lf 8412553061706957799468) (lf 50031738740763) (lf 50031738740763)) (node (lf 13758931139) (lf 134703462809670) (lf 13758931139) (lf 13758931139)) (lf 53332287299617) (lf 3309881))) (node (node (node (lf 10000343173) (lf 3416479) (lf 10000343173) (lf 10000343173)) (node (lf 11611185285) (lf 8855355989767643299894) (lf 11611185285) (lf 11611185285)) (node (lf 1695823) (lf 972854492306014220) (lf 1695823) (lf 1695823)) (lf 129757540335786)) (node (node (lf 1695889) (lf 7822338305145354944536) (lf 1695889) (lf 1695889)) (node (lf 11745452199) (lf 8486529206778466173004) (lf 11745452199) (lf 11745452199)) (node (lf 119311307530389) (lf 999883786651680794) (lf 119311307530389) (lf 119311307530389)) (lf 2007253)) (node (node (lf 47830836387863) (lf 8412553052910864777244) (lf 47830836387863) (lf 47830836387863)) (node (lf 105015911276715) (lf 136354475212896) (lf 105015911276715) (lf 105015911276715)) (lf 16711884953) (lf 3227927)) (node (node (lf 10478020867438799962132) (lf 119858310889516) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 12027664488512300269574) (lf 7674512142180183867400) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 9445746397716005126304) (lf 3342663))) (node (node (node (lf 1368199) (lf 1080976068271767559) (lf 1368199) (lf 1368199)) (node (lf 15503581351) (lf 9150593966940080570422) (lf 15503581351) (lf 15503581351)) (node (lf 14966972619) (lf 972858889278455828) (lf 14966972619) (lf 14966972619)) (lf 1648378493358686254)) (node (node (lf 14026940557) (lf 8043744270026546003992) (lf 14026940557) (lf 14026940557)) (node (lf 12550840499) (lf 119860995244116) (lf 12550840499) (lf 12550840499)) (node (lf 103367511432038939215151174) (lf 972870983906361386) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2039929)) (node (node (lf 1253401) (lf 9150548916650155622428) (lf 1253401) (lf 1253401)) (node (lf 11732412989545260630046) (lf 1103463281961631756) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 999920078253801626) (lf 3244321)) (node (node (lf 4228128799) (lf 9150404814656219037748) (lf 4228128799) (lf 4228128799)) (node (lf 14564335815) (lf 882780300735184904) (lf 14564335815) (lf 14564335815)) (lf 13134604255219359170628) (lf 3473749))) (node (node (node (lf 614411) (lf 8855139800492854706200) (lf 614411) (lf 614411)) (node (lf 102815948431523) (lf 7896161328929044070458) (lf 102815948431523) (lf 102815948431523)) (node (lf 15101206733) (lf 7969714098252183502870) (lf 15101206733) (lf 15101206733)) (lf 1153054011731837136)) (node (node (lf 14161240211) (lf 9150611964845915668504) (lf 14161240211) (lf 14161240211)) (node (lf 134152566751396) (lf 9150566962934502342742) (lf 134152566751396) (lf 134152566751396)) (node (lf 8191327264458147414166) (lf 118754235842608) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2007261)) (node (node (lf 84628054144109948558278664) (lf 6862999537914772619308) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 5033730115) (lf 134700107366420) (lf 5033730115) (lf 5033730115)) (lf 12913153249393756454942) (lf 3522861)) (node (node (lf 10805813401) (lf 8265096207105371308084) (lf 10805813401) (lf 10805813401)) (node (lf 113813212455107) (lf 7305577262904345001996) (lf 113813212455107) (lf 113813212455107)) (lf 108203214755541699262988326) (lf 3514795))))) (node (node (node (node (node (lf 155653) (lf 3506533) (lf 155653) (lf 155653)) (node (lf 123705863905425) (lf 116560312827956) (lf 123705863905425) (lf 123705863905425)) (node (lf 14698520779) (lf 666609717644263436) (lf 14698520779) (lf 14698520779)) (lf 135805726941351)) (node (node (lf 80999653353768227677749252) (lf 7895981166252251250712) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 837765199746654370) (lf 8855401027962940342330) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 16175079633) (lf 7969741119849947774998) (lf 16175079633) (lf 16175079633)) (lf 974965)) (node (node (lf 46731190542357) (lf 9150666008041444212760) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228309015) (lf 9150593984532266614870) (lf 4228309015) (lf 4228309015)) (node (lf 1777753) (lf 999903577860980798) (lf 1777753) (lf 1777753)) (lf 2105593)) (node (node (lf 119307817394327) (lf 8412526040109193527340) (lf 119307817394327) (lf 119307817394327)) (node (lf 15235326147) (lf 90168208719908) (lf 15235326147) (lf 15235326147)) (lf 123710025162959) (lf 3309873))) (node (node (node (lf 1597587) (lf 3359091) (lf 1597587) (lf 1597587)) (node (lf 15235113123) (lf 8855473082258443518004) (lf 15235113123) (lf 15235113123)) (node (lf 114912724082829) (lf 8191120057635816423436) (lf 114912724082829) (lf 114912724082829)) (lf 16040960203)) (node (node (lf 253969) (lf 8264961083723387158552) (lf 253969) (lf 253969)) (node (lf 129753983254668) (lf 131953878499386) (lf 129753983254668) (lf 129753983254668)) (node (lf 14698569923) (lf 8781623039076013375510) (lf 14698569923) (lf 14698569923)) (lf 2023603)) (node (node (lf 117108525670533) (lf 8264952078723155656732) (lf 117108525670533) (lf 117108525670533)) (node (lf 8120623157) (lf 9150666044325327929434) (lf 8120623157) (lf 8120623157)) (lf 136904298930391) (lf 3326217)) (node (node (lf 120409073885339) (lf 9150503889449974857772) (lf 120409073885339) (lf 120409073885339)) (node (lf 14295867589) (lf 999917872787210328) (lf 14295867589) (lf 14295867589)) (lf 123710025179345) (lf 3244351))) (node (node (node (lf 13221601413) (lf 3383707) (lf 13221601413) (lf 13221601413)) (node (lf 125906229502117) (lf 8412670160794827784246) (lf 125906229502117) (lf 125906229502117)) (node (lf 5302214727) (lf 675621311187435540) (lf 5302214727) (lf 5302214727)) (lf 1941677)) (node (node (lf 1140957193) (lf 8855355973274968883224) (lf 1140957193) (lf 1140957193)) (node (lf 16040583343) (lf 9150621000632472748108) (lf 16040583343) (lf 16040583343)) (node (lf 121510330671253) (lf 7969759141945038684196) (lf 121510330671253) (lf 121510330671253)) (lf 8121147447)) (node (node (lf 84023517546408279848181766) (lf 8486421093999130017820) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 104466155454618) (lf 9150666050922397696102) (lf 104466155454618) (lf 104466155454618)) (lf 12765696389844703002650) (lf 3522841)) (node (node (lf 121506840682651) (lf 126455380754476) (lf 121506840682651) (lf 121506840682651)) (node (lf 13893165251) (lf 7969669054559328321544) (lf 13893165251) (lf 13893165251)) (lf 15504023779) (lf 3457357))) (node (node (node (lf 1188959098322862084) (lf 15301640199) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11141415048) (lf 125356540198966) (lf 11141415048) (lf 11141415048)) (node (lf 8781650092566125297862) (lf 7674755343157132083220) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16040911055)) (node (node (lf 1204243) (lf 117657945423896) (lf 1204243) (lf 1204243)) (node (lf 12282388627) (lf 123159530176596) (lf 12282388627) (lf 12282388627)) (node (lf 135804653084887) (lf 936842187961401386) (lf 135804653084887) (lf 135804653084887)) (lf 140754200477940)) (node (node (lf 48930482233367) (lf 8486529180390187106332) (lf 48930482233367) (lf 48930482233367)) (node (lf 12819325103) (lf 747674512212148236) (lf 12819325103) (lf 12819325103)) (lf 14832853197) (lf 3211559)) (node (node (lf 4228112407) (lf 8264979113515059462196) (lf 4228112407) (lf 4228112407)) (node (lf 14564237449) (lf 999873891047030792) (lf 14564237449) (lf 14564237449)) (lf 1099008066820260036) (lf 3359067)))) (node (node (node (node (lf 286731) (lf 3178857) (lf 286731) (lf 286731)) (node (lf 1335331) (lf 117659824472116) (lf 1335331) (lf 1335331)) (node (lf 14698504387) (lf 675616913140924428) (lf 14698504387) (lf 14698504387)) (lf 1108016365720846502)) (node (node (lf 95118293082253) (lf 9150359763266782461976) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941055131661) (lf 9150566947541339553850) (lf 26941055131661) (lf 26941055131661)) (node (lf 8855446076609906966672) (lf 972859988790083606) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 1007715)) (node (node (lf 99516071190675) (lf 7822194192156302082076) (lf 99516071190675) (lf 99516071190675)) (node (lf 105015642841239) (lf 9150621006130030886998) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526963769431) (lf 8781650087062056714310) (lf 66526963769431) (lf 66526963769431)) (lf 3187075)) (node (node (lf 720660063086346376) (lf 7822239236948668891180) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 14161633475) (lf 134703462531120) (lf 14161633475) (lf 14161633475)) (lf 123160269373646) (lf 3473717))) (node (node (node (lf 872488965) (lf 3449251) (lf 872488965) (lf 872488965)) (node (lf 55528894341157) (lf 131953475846196) (lf 55528894341157) (lf 55528894341157)) (node (lf 114912724033677) (lf 76972793659404) (lf 114912724033677) (lf 114912724033677)) (lf 16040878283)) (node (node (lf 647179) (lf 9150404799263056248856) (lf 647179) (lf 647179)) (node (lf 4228259887) (lf 116561923440716) (lf 4228259887) (lf 4228259887)) (node (lf 46734814781461) (lf 7969741122048971030554) (lf 46734814781461) (lf 46734814781461)) (lf 1108019663920054450)) (node (node (lf 7822122132367603810436) (lf 9150395794262824747036) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 171531867439128) (lf 9150612004428334268512) (lf 171531867439128) (lf 171531867439128)) (lf 15101272277) (lf 3162383)) (node (node (lf 119859250954395) (lf 8855392013067104190508) (lf 119859250954395) (lf 119859250954395)) (node (lf 14295801989) (lf 6272523563778688778248) (lf 14295801989) (lf 14295801989)) (lf 123709890961569) (lf 3547567))) (node (node (node (lf 7231862348606289805445) (lf 10200743947) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10847144907794593103878) (lf 116560447045686) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7449731143) (lf 675621314945531924) (lf 7449731143) (lf 7449731143)) (lf 15906676941)) (node (node (lf 3288473609) (lf 8043735262827291246616) (lf 3288473609) (lf 3288473609)) (node (lf 1369155862660497424) (lf 8265105231896812109908) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 9003002017000365523092) (lf 999889283538354212) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16712130791)) (node (node (lf 118209782161559) (lf 8412670146501176623132) (lf 118209782161559) (lf 118209782161559)) (node (lf 4094124085) (lf 16442679400) (lf 4094124085) (lf 4094124085)) (lf 122610379350219) (lf 3293467)) (node (node (lf 720662262378037388) (lf 6863008549512073887796) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15503843527) (lf 8191075019440519381000) (lf 15503843527) (lf 15503843527)) (lf 1892579) (lf 3244369))) (node (node (node (lf 1122437) (lf 6641530511643681980440) (lf 1122437) (lf 1122437)) (node (lf 1360008) (lf 9150666024534118629430) (lf 1360008) (lf 1360008)) (node (lf 12396716465226540220432) (lf 972858890352525332) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 62129856913489)) (node (node (lf 10403094675) (lf 8412724187497681911832) (lf 10403094675) (lf 10403094675)) (node (lf 3557187621) (lf 9150621005030519259220) (lf 3557187621) (lf 3557187621)) (node (lf 122609976631447) (lf 1071950177185366058) (lf 122609976631447) (lf 122609976631447)) (lf 1007675)) (node (node (lf 2214797333) (lf 8855473069064303984668) (lf 2214797333) (lf 2214797333)) (node (lf 1556640) (lf 972854493581082636) (lf 1556640) (lf 1556640)) (lf 15101304989) (lf 3326247)) (node (node (lf 53328528793629) (lf 102266661453876) (lf 53328528793629) (lf 53328528793629)) (node (lf 114362498449544) (lf 5903624713299868942348) (lf 114362498449544) (lf 114362498449544)) (lf 1099008066820014244) (lf 3490139)))) (node (node (node (node (lf 548899) (lf 3260783) (lf 548899) (lf 548899)) (node (lf 11208532131) (lf 8486511179185817124916) (lf 11208532131) (lf 11208532131)) (node (lf 44535388921869) (lf 675616916899020812) (lf 44535388921869) (lf 44535388921869)) (lf 9076870067985174806694)) (node (node (lf 112710479093893) (lf 8264952076524132401176) (lf 112710479093893) (lf 112710479093893)) (node (lf 33538393350157) (lf 123157785346106) (lf 33538393350157) (lf 33538393350157)) (node (lf 6107619411) (lf 855766399552307222) (lf 6107619411) (lf 6107619411)) (lf 811059)) (node (node (lf 117110136283283) (lf 8855211860285916020764) (lf 117110136283283) (lf 117110136283283)) (node (lf 135802505322647) (lf 136353804124246) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332287332377) (lf 8781623070961850581072) (lf 53332287332377) (lf 53332287332377)) (lf 3350935)) (node (node (lf 972865490711117960) (lf 9150404810258172526636) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 55531042021443) (lf 16442523696) (lf 55531042021443) (lf 55531042021443)) (lf 53332690018385) (lf 3211577))) (node (node (node (lf 4630618117) (lf 3219847) (lf 4630618117) (lf 4630618117)) (node (lf 15369281699) (lf 9150422830154240180278) (lf 15369281699) (lf 15369281699)) (node (lf 8707854109071898132620) (lf 891789699013197836) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 130857723248842)) (node (node (lf 81605370723245044590002182) (lf 8412553050711841521688) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228243495) (lf 119860458373196) (lf 4228243495) (lf 4228243495)) (node (lf 102762974708232082422267924) (lf 882790196339834906) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 958517)) (node (node (lf 7822230220957885309060) (lf 9150404801462079504412) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 94905178124558541550665770) (lf 126458870415456) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 136903762026649) (lf 3293455)) (node (node (lf 18143888236557) (lf 9150548925446248644652) (lf 18143888236557) (lf 18143888236557)) (node (lf 125908377182341) (lf 7674476113383164837896) (lf 125908377182341) (lf 125908377182341)) (lf 9445746397716005191888) (lf 3227975))) (node (node (node (lf 581639) (lf 954863182198259719) (lf 581639) (lf 581639)) (node (lf 12282290339) (lf 8855419040162426601526) (lf 12282290339) (lf 12282290339)) (node (lf 14966989007) (lf 7969759133148945661972) (lf 14966989007) (lf 14966989007)) (lf 13503521126143398363182)) (node (node (lf 5436219409) (lf 8855392002071987912728) (lf 5436219409) (lf 5436219409)) (node (lf 3959857203) (lf 9150548947436481200212) (lf 3959857203) (lf 3959857203)) (node (lf 52232775720983) (lf 8191327237512327004198) (lf 52232775720983) (lf 52232775720983)) (lf 16577781943)) (node (node (lf 7896026202252887867526) (lf 116558702215196) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4094074909) (lf 1103500665089097736) (lf 4094074909) (lf 4094074909)) (lf 122610245001371) (lf 3490077)) (node (node (lf 990879889489035404) (lf 8412535051706494795828) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 14027382981) (lf 765686706665242632) (lf 14027382981) (lf 14027382981)) (lf 1859747) (lf 3375445))) (node (node (node (lf 106507) (lf 8264843990133075312664) (lf 106507) (lf 106507)) (node (lf 10994466657705893576714) (lf 8855355991966666555450) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 123709085573325) (lf 7010456384819777716246) (lf 123709085573325) (lf 123709085573325)) (lf 1657386792662138960)) (node (node (lf 12013723795) (lf 123155503644696) (lf 12013723795) (lf 12013723795)) (node (lf 3557072917) (lf 136353669906516) (lf 3557072917) (lf 3557072917)) (node (lf 135804653068439) (lf 999913472794427440) (lf 135804653068439) (lf 135804653068439)) (lf 2105581)) (node (node (lf 48930482233353) (lf 131951865233436) (lf 48930482233353) (lf 48930482233353)) (node (lf 2097312) (lf 738671711003901972) (lf 2097312) (lf 2097312)) (lf 8265136760400524181660) (lf 3309867)) (node (node (lf 10625756950164884652048) (lf 112162266251316) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1663051) (lf 666609713886167052) (lf 1663051) (lf 1663051)) (lf 57731273252903) (lf 3408225)))) (node (node (node (node (lf 1597573) (lf 3408241) (lf 1597573) (lf 1597573)) (node (lf 11476983971) (lf 8486529193584326639668) (lf 11476983971) (lf 11476983971)) (node (lf 1495239061920104460) (lf 8191093036038052151308) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 66528037642341)) (node (node (lf 918820095555379332) (lf 9150395792063801491480) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 95119165653132) (lf 8855473085556978401338) (lf 95119165653132) (lf 95119165653132)) (node (lf 14295916691) (lf 7674755344256643710998) (lf 14295916691) (lf 14295916691)) (lf 2007267)) (node (node (lf 99516071190661) (lf 6862999529118679597084) (lf 99516071190661) (lf 99516071190661)) (node (lf 1107989974220161174) (lf 9150612001129799385178) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14564384981) (lf 1071975465952804952) (lf 14564384981) (lf 14564384981)) (lf 3211529)) (node (node (lf 85232590831888008332066826) (lf 8486340038001930223660) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14295802051) (lf 1103496271471706186) (lf 14295802051) (lf 14295802051)) (lf 1585320401457315920) (lf 3359035))) (node (node (node (lf 11074084997) (lf 3441021) (lf 11074084997) (lf 11074084997)) (node (lf 15369347237) (lf 9150503894947532996662) (lf 15369347237) (lf 15369347237)) (node (lf 5436465227) (lf 999876090070286348) (lf 5436465227) (lf 5436465227)) (lf 130857051963562)) (node (node (lf 1695879) (lf 7896125281440327368728) (lf 1695879) (lf 1695879)) (node (lf 12819226795) (lf 8855464088253328293964) (lf 12819226795) (lf 12819226795)) (node (lf 121510330785989) (lf 882793494874718240) (lf 121510330785989) (lf 121510330785989)) (lf 2007221)) (node (node (lf 47832447000599) (lf 8486340029205837201436) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015911276699) (lf 126459138850916) (lf 105015911276699) (lf 105015911276699)) (lf 9150593986187843240088) (lf 3277079)) (node (node (lf 10478020865789331144716) (lf 9150593961442522431532) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12027736546106338197510) (lf 7969660047360073564168) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 9445746397715736690848) (lf 3162443))) (node (node (node (lf 1630343) (lf 14227767307) (lf 1630343) (lf 1630343)) (node (lf 15503646887) (lf 123157516910646) (lf 15503646887) (lf 15503646887)) (node (lf 16040714443) (lf 999880487445331988) (lf 16040714443) (lf 16040714443)) (lf 16175194343)) (node (node (lf 10805715081) (lf 8265105198911463276568) (lf 10805715081) (lf 10805715081)) (node (lf 12148170915) (lf 8412724220483030745172) (lf 12148170915) (lf 12148170915)) (node (lf 103367511432038939215151126) (lf 999892582073237546) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 8121147481)) (node (node (lf 13745439023113) (lf 117658213859356) (lf 13745439023113) (lf 13745439023113)) (node (lf 1432179320012849182) (lf 666609718919331852) (lf 1432179320012849182) (lf 1432179320012849182)) (lf 990912328639266970) (lf 3277089)) (node (node (lf 6375612447) (lf 100067638165556) (lf 6375612447) (lf 6375612447)) (node (lf 14027382921) (lf 7969885227341442498568) (lf 14027382921) (lf 14027382921)) (lf 13134604255219359170596) (lf 3490133))) (node (node (node (lf 1155085) (lf 9150287705672744402968) (lf 1155085) (lf 1155085)) (node (lf 11611234467) (lf 8265096210403906191418) (lf 11611234467) (lf 11611234467)) (node (lf 16174948557) (lf 8191075027137100775446) (lf 16174948557) (lf 16174948557)) (lf 140753663541484)) (node (node (lf 7748434236364146507923) (lf 125354526933016) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134152566751380) (lf 119861129461846) (lf 134152566751380) (lf 134152566751380)) (node (lf 9076798002144061571222) (lf 1071975465952673840) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1941725)) (node (node (lf 88520954929301) (lf 7527082324569524437036) (lf 88520954929301) (lf 88520954929301)) (node (lf 5033746499) (lf 81372115697684) (lf 5033746499) (lf 5033746499)) (lf 12913153249393488019486) (lf 3178801)) (node (node (lf 10805813393) (lf 8412670159695316156468) (lf 10805813393) (lf 10805813393)) (node (lf 120410416455883) (lf 7453151215494289850380) (lf 120410416455883) (lf 120410416455883)) (lf 131407143526599) (lf 3375461))))) (node (node (node (node (node (lf 286725) (lf 3539301) (lf 286725) (lf 286725)) (node (lf 15100813465) (lf 8265105214304626065460) (lf 15100813465) (lf 15100813465)) (node (lf 120410416439491) (lf 8781316788803793485836) (lf 120410416439491) (lf 120410416439491)) (lf 131407143297191)) (node (node (lf 81000833945388945089052676) (lf 8264916047727113371672) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1417261) (lf 9150548933142830039098) (lf 1417261) (lf 1417261)) (node (lf 15101206673) (lf 747680008495218710) (lf 15101206673) (lf 15101206673)) (lf 1007735)) (node (node (lf 46732801155093) (lf 131951596797976) (lf 46732801155093) (lf 46732801155093)) (node (lf 3691307031) (lf 123159664394326) (lf 3691307031) (lf 3691307031)) (node (lf 53332287348821) (lf 8191327254005001420868) (lf 53332287348821) (lf 53332287348821)) (lf 17248952545)) (node (node (lf 119307280507017) (lf 8855247897879028072492) (lf 119307280507017) (lf 119307280507017)) (node (lf 13624729795) (lf 936839990213214246) (lf 13624729795) (lf 13624729795)) (lf 122610245099727) (lf 3326257))) (node (node (node (lf 1597603) (lf 3252619) (lf 1597603) (lf 1597603)) (node (lf 8338730055520019054755) (lf 9150620987438333214772) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 121509793849541) (lf 765688909446594572) (lf 121509793849541) (lf 121509793849541)) (lf 16040960171)) (node (node (lf 385041) (lf 8412535036313332006936) (lf 385041) (lf 385041)) (node (lf 1433647) (lf 136351925076026) (lf 1433647) (lf 1433647)) (node (lf 14698569875) (lf 999881587628425238) (lf 14698569875) (lf 14698569875)) (lf 1859795)) (node (node (lf 117110136348821) (lf 8412526031313100505116) (lf 117110136348821) (lf 117110136348821)) (node (lf 8120623129) (lf 131956025983066) (lf 8120623129) (lf 8120623129)) (lf 123709622509721) (lf 3178765)) (node (node (lf 120409073868947) (lf 112161729380396) (lf 120409073868947) (lf 120409073868947)) (node (lf 15369609413) (lf 134706147213416) (lf 15369609413) (lf 15369609413)) (lf 141302345490649) (lf 3277119))) (node (node (node (lf 11074183301) (lf 1008889885857349639) (lf 11074183301) (lf 11074183301)) (node (lf 8412526040113556504708) (lf 8486457137089800208438) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 6375989323) (lf 7010438369321756573716) (lf 6375989323) (lf 6375989323)) (lf 16175177957)) (node (node (lf 3288473613) (lf 9150503878454858579992) (lf 3288473613) (lf 3288473613)) (node (lf 1369121227842879504) (lf 126457528238156) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 9003002018649834406084) (lf 8191120070829955956772) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 7986798679)) (node (node (lf 84023517546408279781031942) (lf 112160655638556) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 104466155389082) (lf 131956831289446) (lf 104466155389082) (lf 104466155389082)) (lf 12765696389844702937114) (lf 3195163)) (node (node (lf 86322065875085) (lf 9150666019036560490540) (lf 86322065875085) (lf 86322065875085)) (node (lf 14430036163) (lf 8191029983444245594120) (lf 14430036163) (lf 14430036163)) (lf 1876195) (lf 3490125))) (node (node (node (lf 1188963496369373188) (lf 15435874315) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1360036) (lf 8855473083357955145782) (lf 1360036) (lf 1360036)) (node (lf 1712209) (lf 7969930269934786052116) (lf 1712209) (lf 1712209)) (lf 16040911023)) (node (node (lf 1543675923) (lf 8855419023669752184856) (lf 1543675923) (lf 1543675923)) (node (lf 12550824099) (lf 8855464092651374805076) (lf 12550824099) (lf 12550824099)) (node (lf 122610110881943) (lf 8191327239711350259754) (lf 122610110881943) (lf 122610110881943)) (lf 1153058410315284696)) (node (node (lf 1677910025) (lf 8855464061865049227292) (lf 1677910025) (lf 1677910025)) (node (lf 12819292335) (lf 134699570036748) (lf 12819292335) (lf 12819292335)) (lf 14832853149) (lf 3227943)) (node (node (lf 6375596055) (lf 8486340042399976734772) (lf 6375596055) (lf 6375596055)) (node (lf 14564335753) (lf 8781650052977196253192) (lf 14564335753) (lf 14564335753)) (lf 1099008066820260004) (lf 3391835)))) (node (node (node (node (lf 548875) (lf 3228009) (lf 548875) (lf 548875)) (node (lf 2617548835) (lf 8855419039062914973748) (lf 2617548835) (lf 2617548835)) (node (lf 981897982156300482) (lf 7231799293808627335180) (lf 981897982156300482) (lf 981897982156300482)) (lf 1071983720075411622)) (node (node (lf 112710479126669) (lf 94568200896536) (lf 112710479126669) (lf 112710479126669)) (node (lf 24741897609229) (lf 119859250413626) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728595) (lf 82470351798294) (lf 1728595) (lf 1728595)) (lf 1007699)) (node (node (lf 117108257235091) (lf 8264916049926136627228) (lf 117108257235091) (lf 117108257235091)) (node (lf 100617327796375) (lf 126458199326806) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287348761) (lf 8191327257303536304202) (lf 53332287348761) (lf 53332287348761)) (lf 3195139)) (node (node (lf 972865490711134356) (lf 7896026213243641315372) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 15235375299) (lf 134703730999344) (lf 15235375299) (lf 15235375299)) (lf 123160269340878) (lf 3506485))) (node (node (node (lf 2483101701) (lf 3473785) (lf 2483101701) (lf 2483101701)) (node (lf 55528357404677) (lf 136351522422836) (lf 55528357404677) (lf 55528357404677)) (node (lf 8707854109071898132676) (lf 855760901994168332) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16040878251)) (node (node (lf 385055) (lf 100065759117336) (lf 385055) (lf 385055)) (node (lf 7449485359) (lf 9150548943038434689100) (lf 7449485359) (lf 7449485359)) (node (lf 48933972254741) (lf 7969759136447480545306) (lf 48933972254741) (lf 48933972254741)) (lf 991349)) (node (node (lf 7822230220957885309074) (lf 98966515908636) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 171531867422744) (lf 125359358771296) (lf 171531867422744) (lf 171531867422744)) (lf 123709622493337) (lf 3211535)) (node (node (lf 981886983818403986) (lf 9150539918246993887276) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 15369543813) (lf 630578717843881992) (lf 15369543813) (lf 15369543813)) (lf 123709890896033) (lf 3195205))) (node (node (node (lf 73735) (lf 12080021511) (lf 73735) (lf 73735)) (node (lf 10847144912192639614982) (lf 8265105215404137693238) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7449862223) (lf 8781325800401094754324) (lf 7449862223) (lf 7449862223)) (lf 15906676909)) (node (node (lf 5435957257) (lf 8265096191712208519192) (lf 5435957257) (lf 5435957257)) (node (lf 1369155862660481040) (lf 8412679184486756958292) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 9003002018649834291348) (lf 90166933192740) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 16712130775)) (node (node (lf 118209782145171) (lf 8486457122796149047324) (lf 118209782145171) (lf 118209782145171)) (node (lf 4094124077) (lf 630578722877046792) (lf 4094124077) (lf 4094124077)) (lf 121510733373595) (lf 3375389)) (node (node (lf 990879889489084564) (lf 7527091336166825705524) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 15503909063) (lf 720650714149552136) (lf 15503909063) (lf 15503909063)) (lf 15504007363) (lf 3260753))) (node (node (node (lf 10268844169) (lf 6862891440528599253016) (lf 10268844169) (lf 10268844169)) (node (lf 1343624) (lf 131953610063926) (lf 1343624) (lf 1343624)) (node (lf 12396716473473078771728) (lf 8781623037976501747732) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 62129856913457)) (node (node (lf 12013707411) (lf 8486511163792654336024) (lf 12013707411) (lf 12013707411)) (node (lf 3557187605) (lf 126458065109076) (lf 3557187605) (lf 3557187605)) (node (lf 118211661586583) (lf 104460584468528) (lf 118211661586583) (lf 118211661586583)) (lf 1007677)) (node (node (lf 1677893641) (lf 9150620974244193681436) (lf 1677893641) (lf 1677893641)) (node (lf 2097342) (lf 999876091345354764) (lf 2097342) (lf 2097342)) (lf 14832804045) (lf 3162411)) (node (node (lf 53328528777241) (lf 8265060178308352278580) (lf 53328528777241) (lf 53328528777241)) (node (lf 118760544960648) (lf 6051198665889813790732) (lf 118760544960648) (lf 118760544960648)) (lf 1892455) (lf 3277151)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3285391) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11476967587) (lf 8855446060660679245876) (lf 11476967587) (lf 11476967587)) (node (lf 42336231399437) (lf 6272586616372495335436) (lf 42336231399437) (lf 42336231399437)) (lf 62129454243941)) (node (node (lf 112711552835717) (lf 8412526029114077249560) (lf 112711552835717) (lf 112711552835717)) (node (lf 11068316684945203691532) (lf 8486529196882861523002) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 14430150867) (lf 7453367393773962166294) (lf 14430150867) (lf 14430150867)) (lf 679987)) (node (node (lf 86321931657349) (lf 9150359765465805717532) (lf 86321931657349) (lf 86321931657349)) (node (lf 135801968320663) (lf 8486511200076538052698) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526426865689) (lf 999913473465630800) (lf 66526426865689) (lf 66526426865689)) (lf 3482023)) (node (node (lf 1269787) (lf 100067101294636) (lf 1269787) (lf 1269787)) (node (lf 55531042086981) (lf 134703328591940) (lf 55531042086981) (lf 55531042086981)) (lf 53332690018337) (lf 3227961))) (node (node (node (lf 4630814725) (lf 3375485) (lf 4630814725) (lf 4630814725)) (node (lf 125905692565667) (lf 102266795671606) (lf 125905692565667) (lf 125905692565667)) (node (lf 8707854107422429315212) (lf 936825695286984716) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 130857723248810)) (node (node (lf 1187975) (lf 9150422813661565763608) (lf 1187975) (lf 1187975)) (node (lf 7449468967) (lf 9150593979034708475980) (lf 7449468967) (lf 7449468967)) (node (lf 12544308434414017740820) (lf 8191327230915257237530) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 2040053)) (node (node (lf 1237015) (lf 100066027552796) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550665754) (lf 9150666047623862812768) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 16711950553) (lf 3326223)) (node (node (lf 33537319477275) (lf 117659287601196) (lf 33537319477275) (lf 33537319477275)) (node (lf 8412670172895966150788) (lf 5534689829625983565832) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 8302034753247350751392) (lf 3260743))) (node (node (node (lf 1122439) (lf 1080963973643681803) (lf 1122439) (lf 1122439)) (node (lf 15503515811) (lf 119858981978166) (lf 15503515811) (lf 15503515811)) (node (lf 16040730831) (lf 8191120062033862934548) (lf 16040730831) (lf 16040730831)) (lf 1648379043718479918)) (node (node (lf 9731940489) (lf 9150539907251877609496) (lf 9731940489) (lf 9731940489)) (node (lf 3959873587) (lf 117661971955796) (lf 3959873587) (lf 3959873587)) (node (lf 48934106488855) (lf 972868785957175334) (lf 48934106488855) (lf 48934106488855)) (lf 16577650871)) (node (node (lf 963870386017198214) (lf 8265105201110486532124) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 4094009373) (lf 134699302060040) (lf 4094009373) (lf 4094009373)) (lf 999920078253867210) (lf 3522845)) (node (node (lf 2214846491) (lf 8486322028001467220020) (lf 2214846491) (lf 2214846491)) (node (lf 14564253893) (lf 7453367386077380771848) (lf 14564253893) (lf 14564253893)) (lf 1876069) (lf 3391829))) (node (node (node (lf 221195) (lf 8412417942723020161048) (lf 221195) (lf 221195)) (node (lf 10994520702000933650442) (lf 9150503897146556252218) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 15101206735) (lf 8191048005539336503318) (lf 15101206735) (lf 15101206735)) (lf 1657386792662138928)) (node (node (lf 14161207443) (lf 8486529178191163850776) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025196665124454420) (lf 8486484176279750525014) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 135804116066455) (lf 114356189265968) (lf 135804116066455) (lf 135804116066455)) (lf 2105565)) (node (node (lf 5972959257) (lf 136349911810076) (lf 5972959257) (lf 5972959257)) (node (lf 1597507) (lf 1103500665894404116) (lf 1597507) (lf 1597507)) (lf 1826911) (lf 3391789)) (node (node (lf 10625756950164884619280) (lf 7896161325630509187124) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 12175202411205714526218) (lf 7010429357724455305228) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 61029808136231) (lf 3440993)))) (node (node (node (node (lf 1204359) (lf 3441009) (lf 1204359) (lf 1204359)) (node (lf 12013854883) (lf 8855464075059188760628) (lf 12013854883) (lf 12013854883)) (node (lf 1495237412451287052) (lf 738667311682322444) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 1621357445551800420)) (node (node (lf 918828891648401540) (lf 98966247473176) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 129753983303844) (lf 9150620990736868098106) (lf 129753983303844) (lf 129753983303844)) (node (lf 14698602707) (lf 936831192845123606) (lf 14698602707) (lf 14698602707)) (lf 2007251)) (node (node (lf 117108257235077) (lf 7527082315773431414812) (lf 117108257235077) (lf 117108257235077)) (node (lf 1107986125593821334) (lf 125358956118106) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 136903762043093) (lf 1071978764487688286) (lf 136903762043093) (lf 136903762043093)) (lf 3227913)) (node (node (lf 85232590957989897410068490) (lf 8855274919476792344620) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15369543875) (lf 134703731245130) (lf 15369543875) (lf 15369543875)) (lf 1585320401457315872) (lf 3506491))) (node (node (node (lf 13221568645) (lf 3473789) (lf 13221568645) (lf 13221568645)) (node (lf 12148056197) (lf 112162400469046) (lf 12148056197) (lf 12148056197)) (node (lf 5436465223) (lf 1071933684510949388) (lf 5436465223) (lf 5436465223)) (lf 1974509)) (node (node (lf 1695919) (lf 8265060162915189489688) (lf 1695919) (lf 1695919)) (node (lf 16040452267) (lf 9150611993433217990732) (lf 16040452267) (lf 16040452267)) (node (lf 117112149942421) (lf 8191327234213792120864) (lf 117112149942421) (lf 117112149942421)) (lf 2023543)) (node (node (lf 84022336846697872777953286) (lf 8855274910680699322396) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015911211163) (lf 9150666049822886068324) (lf 105015911211163) (lf 105015911211163)) (lf 1794139) (lf 3293463)) (node (node (lf 10478020867438799912972) (lf 123156845821996) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 12027736550504384708614) (lf 5903633718300100444168) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 9445746396616225063072) (lf 3195211))) (node (node (node (lf 1122313) (lf 14362001419) (lf 1122313) (lf 1122313)) (node (lf 127005875364007) (lf 8486529194683838267446) (lf 127005875364007) (lf 127005875364007)) (node (lf 14966972615) (lf 81370840170516) (lf 14966972615) (lf 14966972615)) (lf 16175194319)) (node (node (lf 14026940553) (lf 8486466127796380549144) (lf 14026940553) (lf 14026940553)) (node (lf 12148170899) (lf 8486511196778003169364) (lf 12148170899) (lf 12148170899)) (node (lf 103367511405016791359471638) (lf 93465468076074) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 8121032793)) (node (node (lf 1677910037) (lf 8486484144393913319452) (lf 1677910037) (lf 1677910037)) (node (lf 1432179319744348190) (lf 720652914045222924) (lf 1432179319744348190) (lf 1432179319744348190)) (lf 999919527894007962) (lf 3293473)) (node (node (lf 2080595991) (lf 7527109350565335220276) (lf 2080595991) (lf 2080595991)) (node (lf 14564253833) (lf 7674755336560062316552) (lf 14564253833) (lf 14564253833)) (lf 107598678058756990325784612) (lf 3539285))) (node (node (node (lf 24740957921293) (lf 85772107743256) (lf 24740957921293) (lf 24740957921293)) (node (lf 12550774955) (lf 9150539925943575281722) (lf 12550774955) (lf 12550774955)) (node (lf 14027432081) (lf 720658410730946582) (lf 14027432081) (lf 14027432081)) (lf 132507124990160)) (node (node (lf 1220629) (lf 8855473066865280729112) (lf 1220629) (lf 1220629)) (node (lf 134152566636692) (lf 8412724221582542372950) (lf 134152566636692) (lf 134152566636692)) (node (lf 9076770979996205891734) (lf 122052770775088) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 140753864851676)) (node (node (lf 84122774184073) (lf 7822230229749414133804) (lf 84122774184073) (lf 84122774184073)) (node (lf 13356277955) (lf 82471627325462) (lf 13356277955) (lf 13356277955)) (lf 12913148743045081579550) (lf 3211569)) (node (node (lf 123705863938193) (lf 8486457135990288580660) (lf 123705863938193) (lf 123705863938193)) (node (lf 13893214411) (lf 7674512144379207122956) (lf 13893214411) (lf 13893214411)) (lf 131407143526567) (lf 3391845))))) (node (node (node (node (node (lf 548869) (lf 3359079) (lf 548869) (lf 548869)) (node (lf 15100813457) (lf 8855401024664405458996) (lf 15100813457) (lf 15100813457)) (node (lf 13893198019) (lf 6051207673089068548108) (lf 13893198019) (lf 13893198019)) (lf 135805189808295)) (node (node (lf 81000834017446539126980612) (lf 8412490000317058220056) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055131685) (lf 117660227125306) (lf 26941055131685) (lf 26941055131685)) (node (lf 16174948497) (lf 765694403246637078) (lf 16174948497) (lf 16174948497)) (lf 974947)) (node (node (lf 46732801187861) (lf 136349643374616) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638307581975) (lf 8486529212276024311894) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426882133) (lf 8191327255104513048646) (lf 66526426882133) (lf 66526426882133)) (lf 2105585)) (node (node (lf 88520954912905) (lf 9150395803058917769260) (lf 88520954912905) (lf 88520954912905)) (node (lf 14161600707) (lf 936842189236469802) (lf 14161600707) (lf 14161600707)) (lf 1008928926708973774) (lf 3375413))) (node (node (node (lf 873787397950718084) (lf 3408249) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1351717) (lf 126455917625396) (lf 1351717) (lf 1351717)) (node (lf 130305886871749) (lf 972854491231944716) (lf 130305886871749) (lf 130305886871749)) (lf 15906660555)) (node (node (lf 647185) (lf 8486322012608304431128) (lf 647185) (lf 647185)) (node (lf 3288719403) (lf 8265096220299510841420) (lf 3288719403) (lf 3288719403)) (node (lf 8043744303020015894674) (lf 8781650060673777647638) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1859763)) (node (node (lf 117110136283269) (lf 8486313007608072929308) (lf 117110136283269) (lf 117110136283269)) (node (lf 8120606745) (lf 136354072559706) (lf 8120606745) (lf 8120606745)) (lf 16711885015) (lf 3195149)) (node (node (lf 102265051635858) (lf 7896161321232462676012) (lf 102265051635858) (lf 102265051635858)) (node (lf 13758931077) (lf 5460866824533992112136) (lf 13758931077) (lf 13758931077)) (lf 123710025179297) (lf 3309887))) (node (node (node (lf 13221666949) (lf 1008889885857349643) (lf 13221666949) (lf 13221666949)) (node (lf 1368103) (lf 8855392018564662329398) (lf 1368103) (lf 1368103)) (node (lf 7449731147) (lf 7305586274501646270484) (lf 7449731147) (lf 7449731147)) (lf 16175177933)) (node (node (lf 5435957261) (lf 112160387203096) (lf 5435957261) (lf 5435957261)) (node (lf 1369155862660497452) (lf 9150666036628746534988) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 9003002018649834406036) (lf 765702103586127908) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 7986798647)) (node (node (lf 100615582834835) (lf 7896161312436369653788) (lf 100615582834835) (lf 100615582834835)) (node (lf 102816283967642) (lf 136354877866086) (lf 102816283967642) (lf 102816283967642)) (lf 12765696388194831515674) (lf 3244315)) (node (node (lf 88521223348365) (lf 131952938975276) (lf 88521223348365) (lf 88521223348365)) (node (lf 15503777987) (lf 675614717875765256) (lf 15503777987) (lf 15503777987)) (lf 15369789635) (lf 3178833))) (node (node (node (lf 1188963496839159814) (lf 16644104312) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 11141415048) (lf 9150620988537844842550) (lf 11141415048) (lf 11141415048)) (node (lf 62128917192781) (lf 936830093333495828) (lf 62128917192781) (lf 62128917192781)) (lf 1080995317645164718)) (node (node (lf 1812127763) (lf 9150566928849641881624) (lf 1812127763) (lf 1812127763)) (node (lf 12550824083) (lf 9150611997831264501844) (lf 12550824083) (lf 12550824083)) (node (lf 119311441649815) (lf 972870984980430890) (lf 119311441649815) (lf 119311441649815)) (lf 140754200461528)) (node (node (lf 48929945346057) (lf 9150611967044938924060) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015844192430) (lf 1103496267310956556) (lf 105015844192430) (lf 105015844192430)) (lf 15101305045) (lf 3260711)) (node (node (lf 6375858207) (lf 8855274923874838855732) (lf 6375858207) (lf 6375858207)) (node (lf 118761216065732) (lf 5534689831825006821388) (lf 118761216065732) (lf 118761216065732)) (lf 1099004218327990436) (lf 3440987)))) (node (node (node (node (lf 286739) (lf 3309929) (lf 286739) (lf 286739)) (node (lf 2885984291) (lf 9150566944242804670516) (lf 2885984291) (lf 2885984291)) (node (lf 1679437) (lf 7453160222693544607756) (lf 1679437) (lf 1679437)) (lf 1108012517094375590)) (node (node (lf 112711552868493) (lf 7822230218754297856024) (lf 112711552868493) (lf 112711552868493)) (node (lf 33538393350181) (lf 8855446063959214129210) (lf 33538393350181) (lf 33538393350181)) (node (lf 5839167571) (lf 7969849206241004863510) (lf 5839167571) (lf 5839167571)) (lf 1007667)) (node (node (lf 99516339626131) (lf 8412490002516081475612) (lf 99516339626131) (lf 99516339626131)) (node (lf 105015642742935) (lf 9150666042126304673878) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426882073) (lf 8191327260602071187536) (lf 66526426882073) (lf 66526426882073)) (lf 3252619)) (node (node (lf 972861642219094152) (lf 8043600165833586163756) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 8338874188302428700867) (lf 134704133701680) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 122610177982670) (lf 3522869))) (node (node (node (lf 4630585349) (lf 3506553) (lf 4630585349) (lf 4630585349)) (node (lf 11611185315) (lf 8264979114614571089974) (lf 11611185315) (lf 11611185315)) (node (lf 8117504253868195217548) (lf 882782499758440460) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16040681643)) (node (node (lf 647199) (lf 8043618169236979400728) (lf 647199) (lf 647199)) (node (lf 3154468903) (lf 117661435084876) (lf 3154468903) (lf 3154468903)) (node (lf 12544308436063486623812) (lf 972862187813339162) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 958565)) (node (node (lf 7822230218758660702340) (lf 6863008536317934354460) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1531963) (lf 8855473106447699329120) (lf 1531963) (lf 1531963)) (lf 16711885013) (lf 3244303)) (node (node (lf 119859250946194) (lf 116559775957036) (lf 119859250946194) (lf 119859250946194)) (node (lf 125908377247941) (lf 7231754255613330292744) (lf 125908377247941) (lf 125908377247941)) (lf 123709622460577) (lf 3162439))) (node (node (node (lf 188423) (lf 12080701492) (lf 188423) (lf 188423)) (node (lf 10847144912193109417990) (lf 9150548930943806783542) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14027448523) (lf 7969714097152671875092) (lf 14027448523) (lf 14027448523)) (lf 15906480301)) (node (node (lf 3288604689) (lf 8412670144302153367576) (lf 3288604689) (lf 3288604689)) (node (lf 1466419) (lf 8486466160781729382484) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 765703203097755686) (lf 1761367) (lf 1761367)) (lf 16712130743)) (node (node (lf 819738705199775878) (lf 8855392004271011168284) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 4094124061) (lf 134699301601288) (lf 4094124061) (lf 4094124061)) (lf 122610245066955) (lf 3391773)) (node (node (lf 990879889489084556) (lf 7822239241346715402292) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 127008023044291) (lf 6272631650169745866760) (lf 127008023044291) (lf 127008023044291)) (lf 15504007331) (lf 3293521))) (node (node (node (lf 1187977) (lf 7822122132363240767512) (lf 1187977) (lf 1187977)) (node (lf 1400875) (lf 136351656640566) (lf 1400875) (lf 1400875)) (node (lf 12396716473473078755344) (lf 8781650059574266019860) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 62129856716849)) (node (node (lf 14161191059) (lf 8855446045267516456984) (lf 14161191059) (lf 14161191059)) (node (lf 4094074917) (lf 9150666041026793046100) (lf 4094074917) (lf 4094074917)) (node (lf 135804653068487) (lf 1071965570347876400) (lf 135804653068487) (lf 135804653068487)) (lf 208915397509180)) (node (node (lf 5972893717) (lf 126454307012636) (lf 5972893717) (lf 5972893717)) (node (lf 17181425824) (lf 134699570495500) (lf 17181425824) (lf 17181425824)) (lf 14832803997) (lf 3195179)) (node (node (lf 53328528777233) (lf 8855355988668131672116) (lf 53328528777233) (lf 53328528777233)) (node (lf 118761216065672) (lf 6124985642184786214924) (lf 118761216065672) (lf 118761216065672)) (lf 61029942616135) (lf 3318163)))) (node (node (node (node (lf 1204357) (lf 3309935) (lf 1204357) (lf 1204357)) (node (lf 12013838499) (lf 9150593965840568942644) (lf 12013838499) (lf 12013838499)) (node (lf 44535388872717) (lf 7969687071156861091852) (lf 44535388872717) (lf 44535388872717)) (lf 66527500755045)) (node (node (lf 112711552966797) (lf 8486313005409049673752) (lf 112711552966797) (lf 112711552966797)) (node (lf 11068316686594672459788) (lf 9150611983537613340730) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14698586323) (lf 7674728322658879438870) (lf 14698586323) (lf 14698586323)) (lf 111830139851395718072385586)) (node (node (lf 99516339658901) (lf 94568469331996) (lf 99516339658901) (lf 99516339658901)) (node (lf 855784546461073558) (lf 123159932829786) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 66526963769369) (lf 999917871512141912) (lf 66526963769369) (lf 66526963769369)) (lf 3514795)) (node (node (lf 50031738724379) (lf 8264979109117012951084) (lf 50031738724379) (lf 50031738724379)) (node (lf 11953940561512599404548) (lf 1103496271203270726) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 53332689952801) (lf 3277113))) (node (node (node (lf 9463472261) (lf 3391869) (lf 9463472261) (lf 9463472261)) (node (lf 12148121765) (lf 8486421108292781178934) (lf 12148121765) (lf 12148121765)) (node (lf 8707854109071898083468) (lf 8191327223218675843084) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 130857723052202)) (node (node (lf 1433745) (lf 102264782405656) (lf 1433745) (lf 1433745)) (node (lf 7449600047) (lf 123158993305676) (lf 7449600047) (lf 7449600047)) (node (lf 12544308436063486509076) (lf 972862188887408666) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 2007269)) (node (node (lf 30238650343447) (lf 8264979100320919928860) (lf 30238650343447) (lf 30238650343447)) (node (lf 94905178115550791936065562) (lf 131956428636256) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 15101272217) (lf 3162391)) (node (node (lf 33537051025421) (lf 9150566939844758159404) (lf 33537051025421) (lf 33537051025421)) (node (lf 1630279) (lf 5903624711100845686792) (lf 1630279) (lf 1630279)) (lf 9445746397716005191840) (lf 3293511))) (node (node (node (lf 1237127) (lf 12214919222) (lf 1237127) (lf 1237127)) (node (lf 12282355879) (lf 8855446061760190873654) (lf 12282355879) (lf 12282355879)) (node (lf 13893198023) (lf 765693307493105684) (lf 13893198023) (lf 13893198023)) (lf 13503521126143398363182)) (node (node (lf 10805715085) (lf 116558433779736) (lf 10805715085) (lf 10805715085)) (node (lf 12282405043) (lf 9150566961834990714964) (lf 12282405043) (lf 12282405043)) (node (lf 52232641372183) (lf 999890383721447462) (lf 52232641372183) (lf 52232641372183)) (lf 1117028512710705334)) (node (node (lf 963870385950048390) (lf 8486466129995403804700) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564735) (lf 666609718516678668) (lf 1564735) (lf 1564735)) (lf 999920078253867162) (lf 3178785)) (node (node (lf 2214846487) (lf 8855256909476329340980) (lf 2214846487) (lf 2214846487)) (node (lf 13356277897) (lf 7674728314962298044424) (lf 13356277897) (lf 13356277897)) (lf 57731139018789) (lf 3424597))) (node (node (node (lf 352267) (lf 8486204919017992585240) (lf 352267) (lf 352267)) (node (lf 11745468587) (lf 112162668904506) (lf 11745468587) (lf 11745468587)) (node (lf 16174948559) (lf 693636812966674454) (lf 16174948559) (lf 16174948559)) (lf 1657386792259289136)) (node (node (lf 12013756563) (lf 8855464059666025971736) (lf 12013756563) (lf 12013756563)) (node (lf 99517816152213) (lf 8855419057754612645974) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002144061571270) (lf 999917870841004080) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2007277)) (node (node (lf 5972893705) (lf 6715425585324827770924) (lf 5972893705) (lf 5972893705)) (node (lf 4765294659) (lf 972858891627593748) (lf 4765294659) (lf 4765294659)) (lf 53332690034775) (lf 3457325)) (node (node (lf 88521223381137) (lf 8043735278220454035508) (lf 88521223381137) (lf 88521223381137)) (node (lf 12175256455500754599946) (lf 7231790286609372577804) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 108203214782563847118798886) (lf 3490145)))) (node (node (node (node (lf 1597575) (lf 3457393) (lf 1597575) (lf 1597575)) (node (lf 15235080355) (lf 9150611980239078457396) (lf 15235080355) (lf 15235080355)) (node (lf 1495239061920055308) (lf 747674510937079820) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 1621361844068098150)) (node (node (lf 918828892453732493) (lf 7822239225953552613400) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 129753983303820) (lf 126456320278586) (lf 129753983303820) (lf 129753983303820)) (node (lf 14430134467) (lf 8191327228716233981974) (lf 14430134467) (lf 14430134467)) (lf 2023651)) (node (node (lf 117110136316053) (lf 7822230220953321111580) (lf 117110136316053) (lf 117110136316053)) (node (lf 1107989974220062870) (lf 9150621008329054142554) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 119311441764505) (lf 3260681)) (node (node (lf 102814874558611) (lf 9150422824656682041388) (lf 102814874558611) (lf 102814874558611)) (node (lf 117111747289283) (lf 134704133898320) (lf 117111747289283) (lf 117111747289283)) (lf 1585320401054597152) (lf 3162431))) (node (node (node (lf 10000375941) (lf 3506557) (lf 10000375941) (lf 10000375941)) (node (lf 15369412773) (lf 7896161326730020814902) (lf 15369412773) (lf 15369412773)) (node (lf 6376005711) (lf 5903633724897170210836) (lf 6376005711) (lf 6376005711)) (lf 1941733)) (node (node (lf 113261375783046) (lf 8412634115505134338072) (lf 113261375783046) (lf 113261375783046)) (node (lf 12819226791) (lf 125358016593996) (lf 12819226791) (lf 12819226791)) (node (lf 121510599237781) (lf 972865487422292000) (lf 121510599237781) (lf 121510599237781)) (lf 8121147495)) (node (node (lf 84023517438318590189256710) (lf 9150422815860589019164) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 102816351084699) (lf 131956697071716) (lf 102816351084699) (lf 102816351084699)) (lf 52232909840411) (lf 3326231)) (node (node (lf 88521223397525) (lf 125355869110316) (lf 88521223397525) (lf 88521223397525)) (node (lf 12027736550504854511622) (lf 7305586267904576503816) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 1859683) (lf 3342667))) (node (node (node (lf 9739988966106397196292) (lf 14630469639) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8486322024707295297670) (lf 8855464076158700388406) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16040714439) (lf 7969849205141493235732) (lf 16040714439) (lf 16040714439)) (lf 16175194287)) (node (node (lf 14027071633) (lf 8855401009271242670104) (lf 14027071633) (lf 14027071633)) (node (lf 12550856883) (lf 8855446078252865290324) (lf 12550856883) (lf 12550856883)) (node (lf 122610110882003) (lf 855777394668585002) (lf 122610110882003) (lf 122610110882003)) (lf 13872496543863466164312)) (node (node (lf 18143619768329) (lf 8855419025868775440412) (lf 18143619768329) (lf 18143619768329)) (node (lf 11732412989545260630046) (lf 720652914447876108) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 15101305051) (lf 3326241)) (node (node (lf 4228112411) (lf 7822257255745224917044) (lf 4228112411) (lf 4228112411)) (node (lf 14564335813) (lf 8191327221019652587528) (lf 14564335813) (lf 14564335813)) (lf 13134604253569890156580) (lf 3359063))) (node (node (node (lf 24740957888517) (lf 6641602569237720039448) (lf 24740957888517) (lf 24740957888517)) (node (lf 12550791339) (lf 116560715481146) (lf 12550791339) (lf 12550791339)) (node (lf 123709085556881) (lf 6272631657866327261206) (lf 123709085556881) (lf 123709085556881)) (lf 140753663541456)) (node (node (lf 46731190509587) (lf 9150620972045170425880) (lf 46731190509587) (lf 46731190509587)) (node (lf 1499191) (lf 8486511197877514797142) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061472918) (lf 891817186803892286) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 17249018097)) (node (node (lf 119307280507029) (lf 7896017206044386557996) (lf 119307280507029) (lf 119307280507029)) (node (lf 13624713411) (lf 936838890701586468) (lf 13624713411) (lf 13624713411)) (lf 123710025195735) (lf 3244337)) (node (node (lf 15100813469) (lf 8855392017465150701620) (lf 15100813469) (lf 15100813469)) (node (lf 120410282221763) (lf 7969660049559096819724) (lf 120410282221763) (lf 120410282221763)) (lf 127008828350631) (lf 3424613))))))
set_option maxRecDepth 524288 in
private def p30621 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8221e8c05b07a1399e2c5858d1ccb12742ad47a78fde1e9a70fc0cb1c3d0d7e159805106bd367e37a836c8ecb0c143b4435f83be0cc46cf835f0eca20943d147bf8f521efa731c0230769398601081ae9cbf03ac0134e5d804a0ed270dc3cd09f936de6db82749b9705d40fa473180a2372a059c73101651e863d08e1a9cb714dc2de4e5988a202fa72bc453017d1c9639280869cab117c05f4e53809a3662728c0770f35393e3d787189c5f01347174e4d8cde0b2a725c37b07ed37266e480b29c930abc6cf4e478f621ef641987bc9b970c04128472b809a02cc39588310e32018c0028da08f67010c04d472f8166372c09f406181661cac3978831104a1c643d98061000e0ee271fc0b30e561cbc41888250e321ecc71f83b89c8b0c3c1b34df780ce37dc0fa4e3983be01d471c4e438b2211a2720c04d1c7f001c0314e3d8b2211b271dc3070ed138e60738e37860e1e6a71ac47d017d38ce01580868ee337d43b84e318196110c3874e2f859635846cf4ddd887601346ee4e2d809a0eea715c0b30e5620c43e3846a8e6b1cd40594e29809a057c09f4e278b2e3502387c04d0e1d1c4e26b84490e260efa703c15f1c0d389639580b28e3b1c74412877f0595388e02680669c4302cc39588310e32018a6d0cda10495387e0b287689c3b35841654e17809a385a70dc33106b138666fa877e9c2f00b402f4e1582be032415487689c2701340304e11809a00bc0304dad8b2e11b23b4c04d1baa1fbc3b48249001e00146d64dd5809a1c8439e8dd49b93372412747a581660d7439888150f4936c60598db103e91d1e6e687468ee71fbc3b94e0f80ae13940a847b98f521ee2392c72501651cb639680b29a8302cc2368d410e5538366fb81f084e30cc41384e0b892615dc2a14e098aee2cb2703c04d0192075c0f8813d1b9a1d62394c7d10f521ca2702c6ef104e20e441b47178e2e1f6a3f2c8390fc920a641588288e671ccc05947d590721f52701c3731b87035c6e14e0181be37fe22a80be9bfb11842c54dc581aa37126dbc0b31b6e1dba6fdc5a309f937e641287649bef1d646fac8250e3936fe0af81f08f37013c0598dcb02891db6421879a8e1709cc3b6870b1b7d37ce3b78dd305911c9e41987269a631a5c3778d31104537c611782649bbf01dc02882111bbe09cc3b18def90661dba6e4cdc90ec937b60ff83729bd701446ef47258e5620c43924de9808602726e2c03701311d8601b803903a11c4e3dc80b30e261cd2388c7610ed21c2c38887190f6e37126f3c72f01651c3e059872b0e5e1c2c38787190f6637166e280629bcb02cc1dd872f1bc720943d94de18ed21fbc3db4ddf8422092a6eec37b0775376e1bd84d707813766027802b0186375e0b28d988e73013c065816501661cac397870b0e1e1c6439c8dd580be000c09e408381060b143938dd390661df26e8c44f017d373e6e580b29b8f371c0594dcd904a1ce26e5c7391b9320943974dc78e62355c09e47838e221e0a6e2c0070775370e0e38d968e6f20c439b4d9980be02cc6cc87188e9320543a44da99b521d826e0c1dd027936fe3bd82c49b7b0d9405f4dbb90621d823a2c8330e891ebe41887ae9b7302cc3a28db790661cb26d9c0cf1b6536d6028824903e21d8441887569b6707c40598db19b321d5a6d7c0e9029d1cee39d88150ecd36b609e805f1b571cdc6d4c8310e31369e0678d9a9b4b1c443b44da3857e0c726d0c76901661c443994d9f842209226cec0f1035d366e16280b30ef63666418872a9b2f00fc04c481f816e0d9a38ac715103d1b9611f82f88a3b1ae41d1856d0989087e35c851d0dc9087610e821f0d55365610083728e2f1c5c4174d9380e209aa6c8c1e906e5363e0368201032136360a5831c9b17023421b4d89832e06e26c3c1171b0b1aec6c24d7b8d6235ea6c2c2d705f535de3678d769b0708640134d818b3a1ac424787f50fae12c26bfc7d510721fca6bec6b9092a147c2b78119098d35ee24784b09af31b342938d778e0635c23a8c7510faf20ac3eb4d7581be0dca3a0c7170e811e763f587f90f3935ce3e987e390861f8a6b8c6b50dc1136626c8d6f8fa61f7e42187de8f1320ac3c44d6d8d92143409d84da9ad70aec1414d698c82158c201842c9acf20a441587f49acb1adc2f186fb0989085e10b8215068d358e27884e901f52b0617b80ed025113fe1c284fe85f31aec17c4abd81d204a255ccab915772aec30a861b15852aee563861715812ae655e8abb0c322ae26b0c76110621dea6afc0b90b153576418879e9ab702e41044d598f6a355e40a873a9aab0b6417c40bb8176009a6a9c6af0bc2354637787ff105620ea10cc21704321aaa6a7c461017d35362b484329a971a7c35284fa8dcf1c0c3734d4981b606041044d4781d204aa6a2c569086d350e29a86e69a8320c43e344ff88ae103227cc4ff0d4213e22d8c5b10b5a1bf22d0c2090e12168437e4d3b86fe34ea69fc5a91a7b114c2c54d3b884234e6227840c9a6f15c437e4d358a8234ce37787e31a63210c41a4d2f84360a0a696c8270ffb20e43fe47778dde1ddc410883c8d3b1a74695c64f0ad21bf2694c6051a41349e23a8485017d349607c81a89603349456f850716013496285851115a1348e24c849b004d348610d82b904bd347e37485770926150236fc6ad0dbd) (ReplayFast.packedGroup 6 0x3cc636a814b0a3e13ea797c1a30aad3cb61d48d649e5701c41f84f298fce3c9e3eb84b09e4b1c1c1b947c98eaa1bba3d6c7ad0f913c8e11b8d549e4308dc7684f1f8246132a78ec5c90b8e009a78dc511096212bc07e839103a610dc0f484650b3d3c6623e84329e2f125c2aa4f158232131a2a4c4930a913c4e29585b29e231db43a64f0f8d3618d2786c27d0c690cde41a82d30eda0cda702ce050dbd3c2e13e83409e130b4c19b4f0780f201cc233841a9e0b1c2437e4f038922151a773c2bb067a0d9a658c0510f6e378c6d28de70016092a648c0d7017d31d62b1855a98e731cc0ee8c9098e731d463981e5196131d60f181df03ce31d2648c1e103be32422a8c37b09d30eec727806283fb11742748ee70aa207f42c34f0181be395a77fc04f09ae20c46ac81449dfb0aac1ac4efb805e3be606580629def172c3194ef5805e0eec779ce4f1c253bc601b809a9ddf03c47374eed8b0a12742aa4eeb81e2069a774c64f08693b9e2a88d248b770c0c09e45b58b761bd42da4ee5829e055c27281929dc703ac0df81a69dc31b7430f4edf834e06ac07c85549dbb0a1c1078df29ce3174c7384edb804603b407783d10c0317ec30086aa9db30c1c73a438987120e1c3554ed78f720ee26dbc07705620cc46db4ed59b52092a0d9c1d503653b4e6d482489da30b5c17c4ecf88ba0f42766cdbb1d893b2e39187d108d93b2632086389d8f17142f14ec586023922761c057017d3b062e085de9d7f199c2e586389d7b146c24a851c9d770ddc1dc4eb98cba02fa75bc7191c453ad607481569d67015c73941b3805606cc02f4eb184963abe00983ba9d5b118474f4eab86260c2c3554ea9855217c433686529a9f0b0c6a74ea78c7a18e2706c28b018a3832752c4530b193a0e7418e489d470c146e0433385a60cca750c4d702893a7e16186669d3b1bcc1b94e9b821e08c40134e998f060b2a74bc6390b8a174c1224e9586fa0f42749c2c306cd3a462f683d09d1f08641224e8d9b4a1c847114ddb8be6376c6f54e8b88a20f42744c0bd06cd3a1e321829c9d0b03a40a74e838ece1e5c1944e8189061a0273fc2c31ca911ee23d86809be70a9c6f982729cfb35442ef4e7b860a392439d8dc09cf30b0c05f4e7784223832725c7371b8138e66fa8e229c6710f43fc4e318c860a7a717c2c51b921dfa716c0df041138a66d58e128ee31dc4031470b818a0a2c03b820f0e150e0e1c183810d5538967098dab1b8138561b486fc810720ec3fb859a806303140188291010537de3e2883a9a5700fc0e38d2a9bc30564711431f82a21b5418c4317862e1a8c18f4ddf849e376e6f083ba9bb31b741954dc99bea018a033c04d00cd36d60678db49b5b01346fb470b854e1c2a041c07301051c9603987249b4301446d04d4380a23722421c0791c6121061548e2e8e23014c388483f80e63762138c07704e120f621f8dac90730aac165483780f2392a2bec44d0af920ce1598e38906311146ed482b83ae38a2412c1d71c29208621e8e2c903301cc7194817855e377a40ac6b51a85018e026806280cb013403245498dd215222a2c6e90a89150637485408bbb1abc2ee45df8d5e177a124c0510491021e039808684e701dc139419b80ea066a0cec07503390ef602983bc8777014c1dd43f580f20fd21dcc05307710f0602983c0877f014c1df424d80a20932128c05104a1092e028824a849f01441274145809e051209fc04f027d050602781408287013c0a1413d809e04f2042c07301091066233841885eb1acc17a44b38d6212ca25bc6b1096d12d635884b489631ac4258427580ee09d21fbc07907ed0cce37583328a8f1ba42a345438dd2150a19bc6eb066d0cd63758334895f1ac425745e18d5e17822ecc6af0bb1176e35785da8dc31ad43704809905620223f0c82b0fc11ffe41587fe902320e441b47c190721f023bac8390ee91d3e41c874e901b20944064795904a1e523fcc8311c491eee41888108f5720c43dd478f8f561e3a3bcc7ab0ef11d563d587548e871eac3a147f78ff21fda3f5c7f90fd51f6e3fc87da8f8b1fe43e247538ff21d4a3e1c8210f85200641088008d2f210c34b48079086201a3d4c7a910311f463d487d08fdf1fbc40b480f8fde203a3ccc7ef0f311fb640a87ec8f2f20543cb475b902a1d6a00ac83300291eb641987ac8ddf2104377483b907e1bba41bc8370ddd20d641a86ee904720f4377470d90761bba34bc8230d2d0056386801480bf0324026805e9ceb0cc40ef82b106b139260288e489b83039c0278dc09c171ba4705421f8d9a087a560c04515811b9e35a86e68bcb1adc2f24d2980b234a212fc05904bd131e35c84c6829f015c0a7415580ae05520abc05702ad054e02b815282a3015c0a845e38d6e178a2f5c6b70bd5179e35b85e68bd31adc2f444cd8d721332264c6b90991131635c84c489971ae426542fb8d760bea17ec6bb05f91b8e35a86e29aab1aec6aa4d2180b23482739c2c31bfd383615380770e15017e706805e8f3f20c43cf835c9b5f015c0bd8dae9bef16646fb4e718ba2009a695c0d70136026469582089cdf015c0c0814e8dc3149c36686e09cdb0c041af4dd38e120db23b7cdd30edd34ae3848d2a8f4301d40ef83310566084418387a09cd7193c21640678196019a3d0c2750ede20cc3d04e698b4e)) (q (ReplayFast.packedGroup 6 0x33c41c50af888620da2bec1e70af920c60298830a15b159c79f50a58aca4292824c57120913e7e30a8f82902b0b047cf47018e02205279bc63f1e6d148e38085229a5f0ae469750ab80820912854c1831ab5429e2fa84e8a14b068c2ac50a38aae1aa41a350a1857a02fa84fc4670b35427635986eb0696208a84dc35104560a5284cc2df06313f2e0828fcaa12f3fe46d750958a361312779c52909f101860308001001a3bca849c7f9001a0ee2848c5c50c7e17927d3cfa70c69423e06584e8a11b0b641a1508b86ee0ef2844c1551d6a064a388c0d9013d13a627487108cff084433f5087808a04c254ac61b0c322a52842c35306aa261a841c567098d420636286c1168d2ed60b78bb4a0ff23dc461839511a52b0e5758395158541f62cc846ca0f702c405782490e76050a778c0d51de141e624b85568e4b031c2208724a0ef173c0135075915a22741918906a0e70d1c1b34397806a175c1cb507188b2154c2c5506f8c8217442008632871b015c18a830d043a1aac1c68026a0db084c12f506b84fa0a723a3c747033935063388d409893010c04c4bbb9776059462450698a1214342878ae0a0cf3c1410450298bea40a2832c57103a53e767ce859ea0c714f42c350618aa606a282fc1e509ae04fa82ec5630865416e2f186a5099541662f982a9019e32c41e0800d002640ba82bc3071049415610682489033103c40c5053842236826f5c2af1bd52f760b181d703e92ece5ee8415176540b60d1902ca0a31ed46f18d571bce002409f504f8b861792826c6a50d3e13f2308c7070df91836308869f0c19412e2018632a093193c04b84369f6707747d9504784561782274c013000a13a2822c63d0d01410e24784ae9deb0ddc77a50419c320b225dec169177940fe0b08bb4976f2ef40ae8bb6987f05c40b68165187d40f6128873b028940ee02c805504d5342e81d8d090be2342a81dc5f30bea347281ac6cf1fcd35b681a8d6ca073016c02c90378b86183a81ac7df0fe140ce0828f80a06318bc31886089dfb076477e502f855236823b2c1650ec91c46388824aa05b0b7c1a1502b8aca074a814c2b50495409e09781290ade13126e4cdc90f95409600d801f004a348c26450238cc6172c3044e45857e3912810c429203f0dfc206501d8a7e0672073c1dd01ce051280dc04f03ca1cca80cc38d0d5505ee0bd8150a02f154c27f467f855e094233ec67d0de619fa80ac0f509da055a809c1e3028940462b183fb1dd93e963d4865287670ecc02285e893f714842d98fa51a4d252e4fd901110ea04144a550118202041c46749fb912a249408189fa914f229c30b88a4a01f209c3fe85d89fe302041aa8ff0a01b1afc36f500b892a402636a86aa9d170fb474583f0a00f1a4425585de9ff70d547fd50058df6400e0e781cd007e0272800c40308693ffe2e185e29ffb1f144014ffb8102208c3e1841e9ff31b5427b4ff78dea1bcc1fe84329feb193c04b829e9fe70e741d680269fe306f43a884b49cc7005c7314fef80860282365c6cb1fcd3fb6408868d09613b5676a80629fd701c41364c9782063f2a608c5c10d5e34c2606cc97182210446064c978826105464b4fe988ce020a7f3c7030dc53d867ce859c8a47148c7b04fe5872a17627f1c7db095d3f8632286fc9fbf15c42194fdd8a62131a7edc0710a520f341f64fd98dd620ea7ebc07103213f56400878a9c371b4470d4fd38ace14647a04fd18dde1d540dd4fcf8a263f3624884b09f97123c28484b09adf1b2409d85090206136c6b784b09f931e3c3ee4fc790461c543394fc5904620042ec45518886154275fcebf0c6d3f0e3cc87208e2f1c5c2584f279e4e1c327e0cf63095d3efe35686df104e3ef63fe88110d16176a110c22104461aaa7ddc7e50fe61672723c44306f60f0472383f69f73169c2c64fb7888e0dec2fa83c09f6b17d41df4fb381ce1cba7d8c079088a1fe208dc11b05f915ee2c9857a9f5f0cf40d34fad842a0a0a7d5c3c5004d3e9602b8fa484cf34841334fa9882610445fb4ef39de60ee20b3cbff02ce2f9a7d3c63b0c8210327d2c05b09f13e8e06f80d717f93e86022812e9f3f181412f4f9d8fee20ea7cdc2bb017d3e66320863481cb03940738be88e5f013c3974f978092009a7cac64f011e0a7a139c2a7041e0a1c1394f93889617bc1dd4f9181e2055a6e7c1d71b9e050a7c7c33d1ad53e361b082df06813e2e2b8809703a53e2629c86e69f0f27ac1a889a09f0b08141b94ab388ce2aca6c0c5051b01320e1818c829f0717042ed4f81891e14142584117822e0bea7bfc11f05f53df62b38f049ef7159c2624f79893a155a099c0eb034d04b6099801702591d3e3a787f29eef0ea42f14f75898a3dce35285e29ee3125c28e4f6f892e13127b6c7030df93dae31e86fc9ed303642454f678c8a1a027b2c0d901393d8e3ed883a9ec31b346b84f5f8ac2125c2634f5d840a1c242de4f5b8746132a7acc7d50ffa176434884ae9eaf125c2654f5585b20bea7a9c5c5047617927a8c6d50a013d3e36a831a9e9b1c1c33d4f4b87523d2624a84c89e8f08fc17e4f458e1216ca7a1c07103253d0624a84c688f7191c23d4f3f8a56131279ec6d502960c6a121c2431aa93cee38486bb0df93ce613e83469e6f17143194f358ac6100c2aa4f2f8aca3cba799c7f30b35) (ReplayFast.packedGroup 6 0x19f2906c521241948de90b82f8a46b07fc79251ef938a08ac5144ded8e1237b28efd1df10690a5e8f78296a46702e42c74e5b88f2396a918c49109262b4a23fc47f08e602fa917c56f098d22960d19128912b225445289d2912b0c8c44a522da29e2882566c50b15993f7608c8fdca457142c4da5229813a073a913c1f906d5489636886ab20ef173483b45cf8b9e095430752238a0e2c12910c50f11e5487e1cf84ca8ebf1f443af4899864a226223dc70708f54876483921b864228b290cc51b1e81485e118823d004d4856369825b0b9a0f1c3075213945648461918a6ca41f29b41928904883b01ec20e4f438a523d0a906c3cd07cd363636a8d8ca417127c2e6915aa41306fc1b546478e0e191a903c21505f1481611589b2a407145428388da8c8f191c69b5201812641928ffc7ff1f3d087e381821ea3fb0c8447451fb83f20dca8fcc195039947de4ca8321111947d63818372a3e714148844fbb8a1a347e7dd8d1e8dff1bfc3674f9d88ce3e728f8c22705f13cbe2b281a31e5e46d68da855aa3df1de440251ed87860e3a3f0c3a3231d136e09d86c9092615dc70587e109b547ae22c85869c6b11c471a51e987120f428f3c4fb09fa11742c551e5817216326b6cd6d0b35478e24f83c5071d478616c81168dcb0b6437251c1893e1aaa699cd332381477e3f18542a3bb46fc8edc04303a147661d685e6a3af0e942164fed8b361fcc3ea8feca3ab11942ba859aa3a719142f151d1820a3f3a8e2c6d12389473e1e683eea39b170c2f350e1879a43828e5c1f91e49472636991c4a38f19142f551c5879a183a8e1c6fb237d47062488542a37f07340e880d7013946f63448fc0a37709042f54a458d861afc52251b995c6145c46b51b788a60fec21651b588b216328d9d19f068146c602b8055031d46be1b0836aa35b1b0c35f8a689e67382c2bb8f328fe3166c3f88544a3571b0c70251a9942215dc50551a7a34e224c2878a04a34f145c2858890a34b3e440c551a3a33e0d0a8d0c88b0a1a26ca8cfc2e505ce009a8cec2410bcd215e1918856a3070c8c8c15095892a15bc84a519b864229ba8ccc4952129465e193888ca32b0c9c83a5193864e231a8c8c52f0dcd463e2b781190a62133284cc361213146360e0836aa31711642c550dd8c9643728c4c32314a9461e130860ca30b0c8c52d5183864e228a8a3c6e9228d46062338081083545fe6e283eaa2fb02045b0517b8456354a8bcc36106dd45de0f68f608fc31f843f35175832a44a28b9c1bf035145c63c4869305e945be1a889c8a2db0d4448a516b8da6173c35548a5864e22928b4c35306a2243a8b3c6b90c8e15b4308516580e20faa8b1cd2d0dbd458616f900a9c0b1ab47024a3b864228ea8afc323147945762e482330bc9456e36886aaa2b3158424b91578092455602284ca86930b7c1a44fe39fc6200a8a9c49115f3123c57c49a38456268a6c5c5711b1545461a8883a912b0c9444a514f8646298a8a6c1050961452e1ca8fc0a29303f417a4d3183d216d2176c83b1a621f6c17684b0a28f12447e05145872a3d62892c36104b644928a1c3231329450603883eea27f26544da813b111944f604081bca277040c44e46998d321a6c3045139901e1eda88ad1151005284e2888a12a26f0d8486251358da60c727e0c6b11f8144ce1918934a2630d8c05f50d5a1aa0bd2897c41d1ffa177a896c0410141406610285b68dc70e2c80c46cf8d9e1b8a57ec5070a222bf2895c2d105e944a616f912786c20d0a892c6d321311dde04087770529448e040883b0f8a1072890c0410135447e7ea82f4a23b200c402878f0fb61a5634a82f4a237185c8065119889e16ca34ac6950969445e06c809aa22b1f6c25b50e5889e4392889cff30bc544461518ef104d5443e1b0836ca21b1e343c787db0dde1a3425a510b9ec612da884c3952085441e19c86aaa20b0dfc1f449558a0e25526a8cd510bb5425e84b84f8a2071b043618a50a203227419289daa1ff0c9c47d50fd8b3a359e6b386de9cbf1314263837f1cbd43ee2b683b11e3d43e61918a5ea1ef03ac09450f58d5a1abc50f50f38ada0e8c28e84cb0a6204a2799c7e51e6543c60d781d0a1df127c01350ed896e12bc17990069de7052c7794f1b8ae2209c41787d50fee3c6a875c6d109ed43a625a90e78fb6200a781cd331e05439622d8678a1c7186480650e18da2182286fc6a50d3e13da86ec3a51ffd436e1c885e2a1b30c6c86bc0f10351435634a84b0a1a71f240de50d18b8218547e250cf847617aa866c107020a21f2865c4a10d5535ce2488f031ae612ba864c0e90639431e250814d1ea138ae0698e2a8fe31f8c3f850c58e0e0db2844d08903213c261a58f089edb1ad47b650c38dbe1b0450550c188fa038285fc6ad0d62280249bc34b06a624da6e7c04f1b9d25061a583531281279e494834f13cd42f641386dea17707a41b548c98a16232285cc3a7086d0cde1a586eb066d42de36189daa16b14442828a08a1671444289889a9d3708f474d4db783be36da6d6c0cd1b5939360698e4c8af710fc2bd4eff83ca3bfa76dc45f1db5387e1548e1e9083032c4204d89869e3622835c64320d540760f0901ca003158c800500b8d72402a7dac44b1f6935be2478d6e8b77078c2dd4e818e0a3a02138c2b104e120f6068883ca163))) (q (q (ReplayFast.packedGroup 6 0x13661ca84d8a6cb08ec32685e4a6c7036c10453618ada0ebc26252a9a552009a852c40321494d7e29583b4a6bb07740ea81e118f52efe026804f00a62efa677c43d088233ba9adc0cb0ce24c7270cce191c2d258e30d8962a6b312549abc6d5029613f2975c6b90ac21bf2950c56f25d500de01b92a09ecb01047b24f31892a3cc29aacfd30ace14649a9c04709891366821848f09b14d4607580ef0aad4d3e2b784ca9ccf0c049a54d49857a38020e8c45306d6367c2d48d4903a243142118e66a69b2c2c47f850915d54d2e159824ea6930ffc1c7525f8d42497a9a3c2a9268b17cc98a53438be60acc6ef52f58da2173c97a8026a683112c85340c38186018a99fc25b04c94cf62b684cc8b6f16cc06f85b6a67705840b8817517854ce60108d6aa66f4954094533584420a0a76fc33d1dbd4cce22c901ea6630a2c15382c4a65f08846b54e199c320b12996c37b08860eea995c35721754ca62959082a64f08ac979532581ea055a16ac2d5066940fe0b5903ea6471e0c858503f83d230fc81f5321861e0daa60ac07700ea3052618c441089630c298fcbf517ce2fa45f787a117e14c7615382caa63703c40a84abd80722af2097c039025d4c6622b838507a14c5e16b804505f54c5665883bb262700340098da0a6231134220859aa61f19147a652db8c7e4b6a986c44d0cb14c2e30b85f8a613100c63a530781d2054a88cc58122321552982c14b03214106065904100c54c0e2bb859c9cbb012472e8244a60310ec23552ff80de0fba97ec04904894bee936802702160bea97cc60d07b609aa97bc56709061c1478952bb80e24aea97ac5cd079e183a979c61b25e31abc7df86870d0a3542977c11f0a6213224d4c9a9110a14444405249935a26ec289888a9353145c28a89a8934f269c9244f6d8c823db295ec34d25794bb612d8316a5d7348c26250e5a1ca197431952e9847e3b42973c40b0aa90dc638383709ed30124943442388463da23cec79d0a85423e154908ea5cb037c6e84e21809a38821cbc411072d4b8e1828e48a5c3112475d4e5781ba015472b52df857202fa96ec44306f60ee2111c283044618ca750c1e51d413d4e3218f52a5b7171431a4f778c7e17147bb50798ac241e296cc71f1c254b5e2e58f0ca5ab057c65e52d387e618ca78ac56f1e294b461158f9ea59f065c7054fdd8ade3f72966c3a923a51a5e37582d30d2d4b2e3758e04a5933e0c696900ca58f123c38bc7170dbd4b163248f4ca587026c151523d8a7235da786c6431e193ffe1d48ffe9a571bdc6954e4d855a393270fc3051c3d3ba604b8ee8a1eb159491e50018c824002730c55f1cc1213e2b2884e9edf15847b750518d6643d20bdc0e902f5371e0278dc69f0b1c247c24db5855236d2218c04f20a110be21886fb085d4b0615587330f0620e27d9c0751f654afe01d8d82a57b1abc40852bb879a14a41f74fbd8d5e3ef295cc1031e4d4ade360850f0dbd4ad62f1915d1fe54ace16e82faa56314b484152af8dd60d3c40847518922040c25887511b114ab630c8e04a33b01c40a58529031d40e617182e10da640e42e192151fe6467493452ab81160a8a954d26924e14a9e0a3831ca54b198433e52a38d421a8c07d51a1a33e009c084819f09424682950c0d501394a7e2e383a10bc54a76943855aa52b159494a51a5a34a072a94dc6a70d3e0c6a94cc25304494a5e30186aaa52b3bb405f529383f60dca948c497093606ba7d0c1d3039e03ac7d0528f85c606ba946c027033e468a8e0c49f071d46860a480faa1971b548e04243a102090a553c517154d39862bf8f7899b346844dd4cc98dd21bac5464cc38da2432a613c6450bc9308673082829833306466c8c27051a332260ccc19050e0a446104c1998320a2c661528ba4d24022427c1a1109d402624e9008977701242f1416d977605b40ae8bc2a51303c40a7528786fe009a4cbc3510696265a942c34d06962622941c13f00121fe2199c34b06650e2e1c5840ca503015c07a90ef02ad49fe35482faa4fb054418e50bf8d6642fa8d4c6a7209a045c17d810f029d361e8d48a18863f361c16b831ea4f70b5c804431f863e0c5a57cc4a101f52b5e9188af915ad49e636992690d5549de18e927581ea1aaa939d2690631137e26f84e3043149c636a90caa4df043c013526d85b60b74013526985c249a2935c149031549a61718026a4cf1b5425082e30d5549962b78d23004e04442635263812e3f7a930c14b062d497e3548318a4bb1acc19b525ba35a1b7a92cc8e90aee238a030c05300c1495e36b86aaa4ab03b407786aaa31b0b8c18c41f783ee02fa7f6c6b11fd93ba62b88ee8a14715942aa4db7842236da433c08b039d213e252855684871afc586401f8b8a190c13e86350486494400f81a30aca428c1a28f6d1a9e213c433401f803e215e13e8ff4909f49447c681a30aca428c1a28d4f10ae213a00fc27d0b8a190c31c863508b64944206801f22620d148c6829ea4a73a7c1b5456b8ad63c12928c08b053d45ee1a8917aa49f143c469524d95de240c2848b0e934f269c28385151105269e4d3850f1101492e368860aa49326b44d985091115491e1908902a48b053c27e52438d822c42920c6c314d948fe7c881cc9447185c30d8a22a47b068c2ad523b938208ac5124af78922123c57b52398906) (ReplayFast.packedGroup 6 0x373c5d380cb1c2e1c6439b81410286004405783b89b9f05a482a843d01a60ee40068dcf17d63e4c601505597fa41542258449180a30041608ea8a0ab3aec1f08bf68f5b05a41548305041a415483d87670ed6355c3dc913b02810e5e1bb843d27ce175c5f980d30ce24f742f98bef05824fa422d8bfb26021eb41cb53e981b6015405f53e3819a018a9eed3dd07753e4e06d80551f260034009837b17f64f9c9f1845b27d217cc9f5cbef058202fa9f4c0db00aa10f41df84cf09aa13445f38c0103024c6c7618d4f17d20b045f98bf503be2fbc069902ea7cf301432b8bf29f274f9c60285ef1f2619ac3db8ee1901e3b829f3c0db087a4f8c1dd83b90be613542688bef17ce300416084611d854f8e06d80550f6e36949f18de30f9610f42308c010b262fcc9f2c0d30ce211b29f1c0bf054a0af41608bf117de08442f9824aa7c32ffc1f18bf6a7bf17bc5e98f9327bb44e430e53db82c237026d0c0510e6a36843df801307ed414e03b9052a7b301dc03c8bf117f6113c7cd534b980619b42fa844b07ca2ffc36e861f10161ebc6dd934a9c9b4f643bf8e4ca7b317d42258de31bf24d2e1dd9029802640a298fc0d3056a4d02754c43d1cae2ff270ec0a30be237ac3b587a90e3b19b41548ea9088211345fe8c011c3a00141088bf10576395c38e8ba69c3b19b42f882a91c3a092a76ac66d0be20aa480a800b1daa092a80ac2a900a23e9639987ef0ca511ae33685f1015e0aa45fe865717f2016c22b846b263e2fd480a8f9b1f494c7e0f381df1802154c5f4446b8cda13fc207846b1d52405e3f787cea02b19b41548247202a2fa40ea8beb01b609aa80ac5f1015e154c60081e503b62f9c5f580f103f63ebc7d2cbf11bd63b567d2876a8e572fac07081d91a9e2fd22fdcbfd0bda0aa470f805d16b21cac21e8441087e2fe46028c0100b60d245f580e11a9e2fd482b85fb17cd387e000800b1da90d262f6845d00b618145f782a90cca3c0405f8bfd01b62e9c70f834917f5387e03c843b0e550d2606d8ba70c0a2fbc2f68b591c3e2fd42fd8be706920c1c5fb934b1b523bea2fdc3c7079a17ec2f6805b202a0bfc9a58dbb0e32388c03181590052054407a92789c3f0f3406d845d16b23ee4919858d07e2153c10183490c020c2c0aa4a739c3e2f9a2a5c0a303c62f9c278931b02b20604213ce23174d0d263028be716b2152c1a490170c5e188c70a931e8693152c3028bef18062fcc1548b59081e109c2108bfd01a619c470a8bf503c6016c3028bef07aa11645ac8bf506922fa480b93d90cca38ec05f80db174d0d265fa860517de0f545ac819527b613c49ec90150cb618bc5f88349066229ca9edce3b07ae2e9a9ecc5fb00b60dfc1d383a3079a405493c80f50a9e129a80ac157202a03cc3004e3b97ce059c71d53d79806195e72685ef055a19bc21e877b0f76195a9eacbf3055a19bc0698c031d3239063db87211c823e4a38ec71d00c54f4e225862b18094f463368bf2a79f17d41bb844b07813c5622080cd0cde3b2c711408b8116074a439c4c71e2a04ca437c86f10e6144443d530b85f236147ebc045025537ce47d896915d22a643a88b1c9b7f145428b8ada98f314a47eb4bc981a637ca5decbbd1792059463c4bbd82ee2ef2640c5c12615302e4e489bd0a2226ba064c0c91b7d301e603828d050e302a603cc0705163202924d06d04d926a64d49248914f229c45553cda19a235a9e5c4f50d554f269348f4ea78f1b5427d488191024f1c485810512114f1e080810312f922064408869020e21fa9e2c5710859318e9e28c63082a2ff29e2c41708222fea9e1c2ab1c4137260668dc926014f060eb84d5028541f621e907c8e4b105c39253bf80920ed29b9c03f0261010e02186b70d724dca9dec04702614dce1bf9372a603104498040659aae1c7c03247298e5211aa89dc011077121de43b894d020a249a866d0cd227624b2999c6a70c5a41ca794c22720d515062488f290a8140fe07b81a6987f18f432f867a976f30fc81f8bb68a9710942a59332a77708141b553b980e22eb29d7c3a5275d4ede233859ea76b123c28384b0a7670ea48cc47c98f9236229d8c26107d92f4635186a70c112eb612d826a883f020420f4bab8e0e3d9a5d4cbab17a22ea41438bac97a30a2c1468bd097a72fb42eb8bf6979f16342af855a86331b4c12d860f0d4e0c625d5cbab179e0a445e953af8c96178a9d6c10d0292147c0c751a3804e06948d143fb87f616042aa53ab8de20dca9d4c2c30c694e769ce8a00a74f089c13645f79f3e17dc113824704c54e9622f8ec2a7471bc437b8680a743185c47e539f9b56050250dca231436186450e539d872a27c29cdc3c909f94e662a98586a72f03340658b8ea72b116423086329ffb107c7fe85e0a72709f47c6539185e63e7a4fdc6f90de227ec05f537388520ed2215c3ed07de4dcc21587b2a71f13c498c538d820e27c29c5c5c11f894e2622f84f693f7160c4fd4add95ba145c46853878a221454476538592a2041449548ef8a221454477538395de18545755381829e008412f537f92da4df630a8970a6f707e40c9537984ae09aa9bbc10512054dd647f810514494dce06c80d507dd4dc63d3835ca4b34964479536fa4aa009a9b6c6b9063a49dc8058150a6d704cc63a53699eb242f29b3c03f0141)) (q (ReplayFast.packedGroup 6 0x1541608e54801f0d7c5ff800f07ba2fe2007c35f17fe376c60083e317ee1c745f78c0301b601542f9837708920eec3db8de31b4a1f2c6f58bf1057a003c5f38ec31c02116c5fe8bfb17e6034c3389300801f2fbc60185f306be2ffc1f18bf706ee376c600844907761edc6d287b51aae0c14126800f1d410d7e38e8bef1806036c02a880b17ee20e45fe84551ac22fe41bb835f17e23e6c15e8bf51e023b0c6008be708920c1c9a1435f97de300c6b08bf90be61c7441c8bfd10162fdc02a8e0105862fd45f993e11cce37ac5f3876b0f72422c267815526360bfc1af8be89ccf0c1c724876b0f7213548454d61a80220e638e8c0301b601547c98bf908be4ffc5f880bf0e3a2fbc60182c317ea2fcc0698671060220e46b08e4890170f8c5ff8c0307c20f5c5fe8f9317f11c766018bef180a17c4a0293e717fe2fcc36e861f101636ec3dd8e67207a1c745fa53e798060f941ee8bfd27ce2fe2a02d3d1180550061ed8bfca7c308441548c0302b206045f3830504921d9c3cb8dd8a2730afc06d805504c22fb45f98c03280202fc5fc913908aa2ff41cbc3971f264f8289cc055180a4f9c2f7866d17fa3c041f2844f18022ffc5fd86dd09a24b7489c861ea8073804602866d27bd500602a80db057e02fc2288bfd08be3014335845d180210e45f980d327fa1b742c9846d0f962034310826107ae2f4a9b8c3d917f937560f182ab07ba2e9c065816526e237529ffc45f01b6015485053fd87ba2ffa73fc5f30be22fe473f8c04a07b034c5fe80a5018201546f5824f17e20c041828bf517ce3e6c7598451180a4d2c5fc4fa585722fc403b8bf30582301402782a501a611043378fa49c9b078c02783071c9a379c3cd8df9001e0942726c009001640f239dc2bf1c9a2fba073c2510e76039a715c66f1c554fee0eb81d927f32f9c1878bf4a4eb03cc93a4e3d9c7a16329fbc15902be4fd60a78be6a7e70a9c1438e18841b07940f081db17ce2fa45f58eef041a2e9a213c2bf16b2008407b84270d5649c4368825e884f038c0108135099e0afc02c869f0bfa097c17f93f302821cfc6ab87b90e3e109c5fc862b25ba2fea213c45f017e01bc0608426a7e72f9c0b4816102ca2ffc5f58ba71bb6036c72a850082871ebc39b93f305fe0c3c5f3816502854fce6948d2117f24fc62f683bea7df11940f493ed80de03829f5c4f11801389e21f8e26a7d303045fe8fa301ba0f645f58ba717fe05cc71150179a4e405c9edc44117f9405e15685911a4e2ff4337846d202e194a9e1c62f27832f3c2c7531f8eca2fba941c7cb0f8e37349414e8d85fe0c3c9ed8be68153300474684d117fe060c5f581db1b7601b417f804d018202a45fa830f17de49cc3fc800b049102a60ed8d5d00da051c17f8159009a03040548e4f17e502a603a80a900022fa41ac805f065e41ee0d881a69d1b300403687af04022fac02e819302b203041dc800706ee384c5fb871f0eb63a341ef8bfc9d1b076c0ac859703e9393e0ec82ab0ff119fe1dd8e4f1c45061603b82b11bcd01b602b815905fe10e40348ba7030a01b433f8bf9089641ec9f58c048cff015c0a58069030a01b45d380a70872056417f867f26323a545fd8bf7088e384405f8c050e320b0415e8dbb17de36d67248bf08cff015c0a58069030a064c1a48bfd174e029c0ac82ff0cfe3014223844d17f630049e08f0104ba2fba33fc5ed1a9218145f88bef1d1a19fa1a4c0a7015e0d220c2c069174e029c058814b02b20bfc0c28bfd087a10ec2208bf917f630141ea931917ee17b43028e11263e2fba0c2c43902960f645fc84491b6a3002034c18500d14f0617f815902964f04600805d27d24f0c5fc53e980ba10e4232814b02b20bfc9f48db503254fa602b8fa320f54f0e17f815902964f04600843907b2064c2d4858ca783029c058844d089230145fc931907b617b430283d3174e2fbc5fb8e11263f36a4127527385522fca89dc4551b6b168c2c64069830201a45fe8db517ea0f6c5fc844b1f631eb41618c0480d3052c02b843d087611045fc8bfb180a0e1498c8fb10da61814034927280db052c89d806d032544ee05380af1f460d2621e843b087e11045f98bf917f630046028349263136d66da80dd032536d66da8192a0f7029c05884390896301405f82bd17e2084474682489b6b2fac0a3805702b20bfc057843907b62fe4221844908962fec6008c05017e0b0415e8bef17e22fcc1088db506be06c48308be89f6310fc2208c01180a01b46a74f9787063e5a754c05916b2385c7098bed0052084c017802707062fda6eec15902ee383c5ff4ddb80aa036c1f18bf707ba0f945fc8bfd06ee10f460193e708c202fc15282bd05822fc46ed8bee9b9f2ffc0c28e0e841b014c5f980d3005a018c38c87af1b76373c5f782a9041a4c7c1248c0505fe118422d8c0117f63ec496e81e503c2133c5f38f9117d1373e5f980d3005a018c38c87af0872373c2f693d5180a118422d8c0117f601e496e84cf09ae13445f38bff03064e0498d830f17d22fd40ef93c29b9f37745fd845b27ae30123d6c4491d523002008c7ad17de05a46e78011054e0ab45f88c0525ba41563178bfa9b9f01643da87b91aae1c8c9e0814102862fac00180a303c607947098bf518022e9c15f80db1cae353c60193e717f900463d68bef02d2) (ReplayFast.packedGroup 6 0x94232cc0f301e21134225844718022fe45fd8d63263107c660280a517de0144078801d03e21b4432c8439089a11046008bfd1a4e163232cc5ed180a2fa40ef862380ea004439987ef0cb107c607a80f316b2172c35540a5814a096c0f8435d8e661e9c73a41f18c462fe40788be901ea00741ae80c101a202fc5fe844f08aa114c5fd855d180a300429f81f116410d763118bf900a603c45f480a5061e2fd40ef80f301ea2d6418a86ab05fe01d4008835d180a1dbc5fe843d0e661e9c73a862d17e11dbe0788be9014a0bfc1878bf50c462fe41ae8c05003a3804990435d80a6077c03a801108961ccc3d381df00220d72311c0f117d202941878bf503be03cc07a8b59062a1aac0a682ff00ea004401185ff26320f445fd843908a211745fe8c010aba034429f885f0f49029607a80f300422d6412f80a517f2033e2ff86070d5502965ac80f501e6008412f85fd180a03c45f48011014a033c5d3870f0c460784600845327aa2ff2387c0cb17e5188e5ac85fd019e2e9c602844b0bda01d438740cf980a112c0298075001e2fac5f98c0303aa033c39982b18f061542052cb5901ea03cc010825f0bfa301400e80bf014a2e9c0e880dd17f9029600e80bf01822d6407a80f30042097c2fe8c05089617b40788be900ea0044387801d017e07545f593d51f4500460108b59054a372c7088c050022097c0528be701e603d42fe40a5854a00747088c050042372c008825f0cc602fc1588bf9015a038c052806f174e05941bbd05f027e300426784d50b1a2ffc2d385a301c10516750813d028a300426784d50b1a2ffc2d387cc814b0a947088c050042372c008825f0cc617b41588bf90162029401180170e7e355c3dc871f07761dbc1df800706f60ddc60084cf09aa018c5fd8bf70b1e16345ff8ba70c46153c2a9930926be09848274bd397fa3e8c06e8beb174e057c711401185c60bfc7088c051b9602b405280e316b22fcc15382ab17e22fd4316830f06221aac5f380f917d22f4c5d3800f04c22fac601816100212f4e0b28bd29c33008c01088150c0a18ac1718e548563372c70e82e305622fd41878e671c3138a60168e290279399e5f380230c0a0b1c250842701f50ac61718dcb00462d6415b82b1180a2fc4302862d1cab49c41634e1d9b96008440a8e19980a38461568bf29ab305146ac92dc8bfb17f494b4dcba4e62fba6d6d3c3094a163a5eec17717fd039e2fa80e697a720e409e405f82be075c071800301ca41ec02f4bc988820adc6f347578f722fdc2cc80d10e562fe4029843d20fa0ddc75d86690cde0eec2688c050bda30043178ead17e22fd403b81d91c9e1d5c6e5472b8b3211bc600843f0c3b4f94601446f870a115c02d85990a0603442328c0307e219c49f2846f0882103c602862b09fe187431786231d8e153c5f68bf10e560b1c332806f017d1cae01d867100b62d64277928b257e0864355881505ba09145f7828504222f22234c0d108ca2fec631843b08d118760f4846500b618743958dac8c3b300c113805b07ae2fdc5e9861d17ea4fbc6a7461d8ce21664068846521621dfc3c08785101a1d6c3e8861d17ba11bc2f68be7271e318a6d6cba702e636b26edce1117ed37560b18bfe9b83388c38c87371d45034606680d110b1358606780cb10b32fac0078ba68f6f300c3cccc050aa30ab42a8435981960aac70c8359050a0a1c5f8832f1a5d00465f68dc10e7a1e646ec8bff07ba0f941f18bf917fa2fdc5e9837700221eda41ccd570e3e388a405c165174d1f360b08bea8f6f19c421e93dc8f6b10fc71047b18fda1ed23cfc16517cd1e46225844126e22fe23b7c4d7077d1d362268c0317e60ab433680cf1d32406a38ec30317e9154633682ca872f0f4c5fb435f80b602fc7cd82bf17e22fbc5f98077042239fc0658e1d205d0d6e2a78fa6858f117c1e8427184e217b46908bf1054e2fca138cbf306f602c41dd87b90e4602945ac82a70aa2388c5f880290436348430185fd02ca2f9c7229281220d083e5fb837727bd07469eb8bf2802307445fa8011180a07c62f78c0280232fcc21e806f001e2fac02a80110f9a353c6008c030b2e4f920e8c3e517fa06ee029800f17d6075c0b0843d01a20c0c008820f0e7a37343d387990eb2061419481f105de06ec03a81d0849b0dec1dd41bb83761d343b68f0906b5083e0078beb03ae014c09e800903a302cc1558bf28023003c5f580d102c2075c5ab8b5b1aae1d6c3cb8dc103e20ca41a98fd0801f300c007824d17f209845f6839717fa0044138403586062f9a008c00f04c22fb44058bf7006a09345fc8377058e300c1cb8bfd00a644e45fa850300222f9c0c0814f1dde055407180f517d2133c03a81d1180213dc97086d10f62348400a820f17e100461818010858f202c0078257049a2fe4601826117da0e5c5fe8bf300aa2fdc1bb940284e30f945ff401189aa00445f9424d97e6036c601800f049a0d7c602880b22722fd433682711806301433682ab17ee10e422e845108ae30045fe867d17f610bc63181e700f221647154271801e09845f6913917ea0aac06d8055017e4b7c12b8bf11dde0a1c1078be9058e1dbc138435f85824e92126c00f22722fd45f381e3049a301415b835f0f220c0c3cf435f801e44e45fa8c0317e60c0c6ea8bff02d23762126c00f01b6)))) (q (q (q (ReplayFast.packedGroup 6 0x38f20cdc0a3057e066a223c0a517ce038c09e824d10150eee0528be70022038c01181e3202604f426783d10bda09345d3816702be0f541ec8beb17ee2ff46018349005e03441dd8bf317de19c43028e210cfa096c42a43bb9c3e350a126c00f07ba37545f541fd9aae000496c419b803a02fc0528be701c6008c5ac81e503ae07746008beb17d2003c0fe80f7174e033c1e884cf09c2059c9cf8e22806b029401a40f18e961e9c76c40a5814a066c60282c117de0b0c5fa82bd17e23b14052819b180a0b045f780f117d20b0c5fa82bd17e20cc410880110af5066e5f9824d17de0eec5d3804d01e22fa40528d61033601d400882590cb21ccc3c18d610aa2300a1ddc0a5049a2fbc15f800f06d5093612684410f22112c32c8bfd17fe2fe42f683d307b62fdc5d38c030cda3bec7708720849b066c12642758cda300a126cd611daa300a0cdc0a5017a02dc0788be90022007405180af03c207540ef8c0117d62fd46a7800f057e30145d38bef03324d045fc419986be300a052c01d014a2fbc12680bf01820664602819b17f609d45f580df17e60eec2358c028777007412680bf04ea2fac7d18199180a2fcc3378441018202945f780f117d201d41dd901484eb09d45fc8199180a007412680bf01820eec223844d088230045fe8bf309e2405c752444781e22fa40ea83bb0332301400e824d017e03040528bef00a2188a1ddc199180a029442f8bee84eb0664602801d049a02fc06080a517de03c45f480110bea112c13a8beb03aa4c5213ac0c1001e4d045d3419b83323014223801d049a02fc060819b17ea02945f7805101e22fa403a80f30022038c13a8bf9077605346b1836718020cbc0f08db920390eee13a8bf90332301422383f3003a093405f80c103362fd40528bef01e22fa407a801101c6008c1e885ed0afa4f046004275833230140528bef0bea1c3a0ccc01d049a02fc060819b17ea02945f7805101e22fa403a80f501e600440118b590c562fec39883bb09121aac316933317e20bfc0a682111c921d8c6fc8def0f7a379c13a81990a7d0eee12687310cce19a45ac80f101e603d40cd8bf50c562fec00e80bf01822fa400880e306260eec1b3832f17e60b2c3be8745203a30042798dac8e632d6407880f301ea066c5fa862b17f617b4300870f17f118ae315862f07761aaa387c01d049a02fc06080a517de03c45f4801108864c540ea8beb001e13a45d3457d80a201d40f08d4301660bfc3a48367065e407229fc5cb07ee0b1c1bd8bf887770c4c839424d849a029407880f501a207c45fe8453089e15741dd870f174d0eee5f480d117fa113c5fd8453180214fc2288c05001e072c306800f17d62fbc0688bfd08a22fe42fa895d03de11d458a424d887202945f780f117d2004412681e103aa30045f5846108ba003c6028bf9214e2e9a126c439014a2fbc02880f117d201d400887331bce1cd46d28de30f7e1344602824d08ae2fe42fa902908720eea126c0f117d201d40088439014a2fbc02887350f7e13445fd8c05087201d400880510e6a1efc6f38df51bc615f429f8c0108ba2fe42fa824c8afb10e41fb837b06f22fe45fb83d707aa2e9c2bccbdd1c45134621c845f08c2116c5fc8c010af22fea0cdc0a517de01440788be900ea00440ef819b03e2134421c845f08c2116c39a8bf918022fec3df85798a7e20da268c19b03e203c45f481df014a2fbc03a80f501e600445ac84d10bda18045fc857d17e215e43178c0117f6112429f8da08afb004410883311bd615ee3b18def04e915e6316862f0d561b445e7873089a3007405f819b03e203c45f480a517de03d40798023091213442be8bfa89a3008c0cd84d10af22fe40f880f117d201d400881df014a2fbc02880f301ea007405f84890e6a1efc1bd805116b20fdc29e87310d5618b42bd473189e6163a268c19b03e203c45f480750022077c0528bef00a2008c07980f5003a02fc24487350f7e13443a480e316b230043988bfb0a7e40741988bf10c5a1aac1fb837b17f213d4163473197d215f6028862f0af736dc5f8448996b212246008449088a2fe45fd82c70c564f2a244cb590af22fe421e8bfd0912110c5fd44898cce122431586ab09e616322bcc4f1058d13460cd81f101e22fa40ef80a517de014403a80f501e6004400e8b590e3e02cc21c80bf09a230042bc843d08762fe45fd84f10c024c622bcc19b0e3e03c45f481df00ea00440528bef00a207c4059801d087202fc3c0876717e60b2c33493e917f2110c5fd86670bda37ac3178bf089a310fc22493e917f107c600e80c101a202fc22a8bfc833703c45f481df014a2fbc00880e3003a30140f880c101a202fc5fe845108a6113c5fc8c0117f617d429f857b09a22ffc0cd88132619066e0688bfd08a630042278bfb0a7e029c3a487ed033615e40d8859103de42a45f5457b9f6e1ec42be41f1980a03c45f481df014a2fbc0288075002207c432c87330166379c6d287ed1bc61dbc267857b17f217d41e080130e6115ee26780f117d2077c00e84f109ce30045ff857d0af614f429f8bfd17f638d427f476f81e22fa403a801103be02945f780510cb21ccc3f7876f18021e9442fc5f118051e96008930c8edf02945f7805101e22fa403a801103be19646f38de30e6636940118ecf17f217d418082519d5e) (ReplayFast.packedGroup 6 0x3dc027801100421e6c0c2800d17e20f0415c85ed04be3d3c42e413f97e602945f381e500ca2fe426b801101c6358409f8ba7001e2fac0cd8c05033a07c60b0872e833b01dc03c905517e1066e6b080a517ce07940328bf909ae00442fa80f0827f35840528be7002207943b240f199624c4c1e040a380ca2fe40528be7009e004403a81dd17e607f46b085ed01461c4c60040a383fa028c0528195254601945fc80f108862fec9e9860e81e3066c5fa8bf301e200746b0813f017e02945f381dd00ea0654027801101c6008c00b872d0e8a07c417f8367065e467c0ce80fb0a7a0d720f8cbf31ac207c20cdcbf301462fbc0528be7060e066a09fc13f180a02945f381dd00ea01945fc804f002210e422d84610e6a2fec60087b906f6135c1dc41fd814a2f9c0518bef060a2fcc07880a317de01945fc80a517ce00740fe8439087a1eb405f8fa3174e20945f541fd97e6066c5fa8d61027e30140528be703ba01d40328bf90022038c3cd84cf09ae13546008bff08c23ab489d863d0b1a1694340419b81e2358409f8c0501462fbc0528be703ba01d40328bf9009e004400e819b0e5a20cc0fe87bd099e135c5f88c0109a202fc3178bfb06f60fdc29e9232833701945fc80a517ce007421c843d017e2ff406e8fa3174e415c5f540f19ac204fc60280a317de02940ca92a317ce07740328bf901c602f416182bd17ea2fc4183833101e207f40ce8449087a14f46008bfd0b1e37f42508dfa827f028c5f780a517ce07740328bf9002217d4225813f17e635841af830703362fd209fc06517f2028c5f785f5014a2f9c1bb8305027d0dde0528be701462fbc182835f80ca2fe422580a517ce07740088075009e1cd43dc87331b4a028c5f785f504a104fe0328bf9014a2f9c071801d0182034405f8bfd08a6113c6008eff17f5028e126819501460d7c0528be7027e0ae415f8bf117ea0c0c0fe413f827e301403a80a517ce0774008804f032a028c1af80b31aae01945fc80e30042097c17f82e303a21e6c75080fb17fa133c26a8c01094a2ffc22985a30b0d04fe03a80a517ce0774008804f032a028c1af80b31aae01945fc80e300420b0412f82ff027d0d7e0328bf9014a00740108439089611246028c010582097c05f82e301f612941aec4a1246507c60528be703ba01d400880e31b8e1ce40b0885881470654052806501460d745fe81f1057e09340528be703ba01945fc80e3003a115470080bf17d62f4c06e8719174e1cdc0af837686bb2fcc12680a517ce077403a806517f2013c008843d0e661e0c6018671059509366b08bf283fb02945f3807503ba0044027835c83e32fd40ca806517f2029400e80a3058207c421c843d017e3e8c85d8bea83e30294032819501460b040f88be703ba01d45fc804f0022038c0598d57006a04fe7508c0108c20512051d2a317a2182435280fa80cb02945f3804f027e2d6403280a317de07f45f481dd002201d412687330fde300c3028c050bda4f44329424d80ca028c5f78259003a030406880bf08a22ff20fec0f701f2033a0cdc2bb17e62fc46b09052814702945f38305014504fe05180a517ce1c7409f8ba70872007403780bf058630141ed93da827f02945f38165027e029c711413f814602945f3813f17fa10ec5fd8447077504fe21c80e3015e02945f387190e6e04fc26783d917fe300c2698c0117e6066c242858c83371c843c187191b76029c21c806503362fbc3028798833701942f680a3014a2f9c00e83071bd62fd47cd8bf080cb02945f380e3004612241e884cf049a2ff41ec83db174e059c03280af014e04fc6d5819a80cb008c244824d17fa0f6c5d383d317ee00bc1ec80a502ce0f442678be701c607f460081e500ca04fa0fecbf3091209345fe83db174e300c0528be7003a35840fe81d703c62fac5fa8fa31a9e0d7c602424d804612241e884a101460bfc0528be700222d6429f8c0109c213bc1268ba702ce11a40f181dd17ea2fa407b8bf30d563b9c2df8bf1174e2ffc068846516ae2d6c60183f11c4619c41c887210f06203c1648289050e1c343ff86dd0bbe1882234c02309120f4429f8c0109c202941268ba702ce03442678be701c620e409f424d804612241e8853f180213845ff84cf014a2f9c071800f07ae09345f58bf703ae166409f873f0fa22fcc39584688a7f0344232802309120f4425084cf014a2f9c027801101c615d40f2843f03fa2e9c00783dd049a2fac6018bff09f616d43979283107a165436688650c3221820fec02309120f4426780a517ce0044071853f027e07f4397453f814a1e7a244c0a305fe02945f38021017a097c1ddc30517dd028e0528be7009e004407180a30872117422b845108be30045fd8bfd180a079403c80d10e6a1e6c3e884d317fe0f545fb8c030cd64c02051c0a50146355c38f83bb174e2fcc235816707aa3bec5fb446b9ac2388a0cdc3d907a6066a223cb590882386460243bb81461cfc3e8800f07b60f5c1ee8beb17fa2fdc5ff859908d21d5c5f9419b82ce376a0a0cef9000a0922051c0a517ce008c5ac83bb17ea111c05180af03ca075c0ee8c0117d62fa400780f701f22e9c0cd8bef02820f4423586011f4606660cc8c04828302945f380e3099e13840b3814088d72fcc008802316b20f442f68601049e30143b5866f0fa2)) (q (ReplayFast.packedGroup 6 0x3c5f581d700162fe421e9344801709449fe800b001e2fac0eb82a900a2300c3388d6100aa389c600806f07ae02ac220843b180a2fec6a7846f17ea4c8c3e740ab855201446a0400b801e2fac0eb82a900a2358460180790156002c5fd838508ae0f745ff816327ca1f2c9418df9099e3a441254251801e2fac0eb8c030b22165c2cc8c0117fe094403c807501562fec5f484590aa6161c26784e120b22fe2128c00f17d616645ff81d70552014460186711ac20f741658bf91c661dea126cd6103e903465f580d108ca00340a884e709e22ffc60085b502ea10fc42388451b6108360078beb001a165c2cc8dcf18010676602845b17f61184600807900a6034421c821304362fb45f882a7033a1ccc3b98272833b02f40c2820c81772fcc3388d610176084c10d8bed1dba2fc205dc45717f601e422e8c0108be30146b0800d04be061405d8ba7001e2fac3a6932117cd06160f281e727f102ee0268079055a10e47158e211f5200a41be80ba828b05145ff845d00b201345f9818507a213c45f3816708d637d40ce80bf03e30184601419d81a20afc15c82c117ea2fc460281e300ee2f220c2c37d17ee00bc1c28bfb1b9219c4601414587aa13845fb9319005e2fec6018bf30ce2372207bc32f1df9017e5f9817127f60bfc6b0800d26562fd4187831106122f9c754871906c21cdc02f813c81cb38e43bf40e3a7e62fc2030c0610e3e1e5c02e80b702ee492417f8dd880c3030403040638182018a059c00d099e13545f3830f02ad029e1548d61001a37d46fc8e23028205640b382ff029d02962328d610bf5028e5f381e31c7501965f88faf17d101860bb8e22806b29cc5d3401d8c860a8a008cba7014e02bc058801100b24c7a008cbeb17e642ec5f58ba7006a2fbc21c8011017e349c00e907117f6110c5fc8605090e3a7a00ec4390b1a133c008815f014e00340728be9003a0cbc41583671aae0c24188871f1d5100d605380af01621d9200ec0af087216346fe84cf0a7a1d1c415401185820b0c5f7905717e90036011806517f2028c5f4800d08721124221843d18022fec5fe8553081a11e4838400d81ee00346008061180a067401a801d014a2f9c00880e301662fac0eb81f0816701945fc80b317de2fcc0078ba7211e04fe2f98c0280c3018407bc01d01662fbc0328bf9014a2f9c00880f7049a04fc60285f51c9a2fd415d8bf317e21cec6f58bfd0ed61ee47db93cf17f634ec5fb413f803a02cc5f780a517ce004407182c3057a2fd45f881e3060e394207bc01d01662fbc0068c0101462fa40528be70022038c2a98bfb00f2093407b8c0505862fd40f18e3681ef028c5f4800d1802154c5fd853d003a02cc5f7806517f217d4723401d849a01945fc80a517ce13545ff84cf01662fbc0068c01002200740eb8beb001e07f45d39341180900760528be701662fbc182806517f202945f384d517fe133c0068c010022038c00e8c05033a07f43e68dc6803b03dc0598bef00ca2fe40528be7009e00442fa801d1bce378c6fc8250803b003460080a317d2007403c8bfb08b2154c91980be81ef003460080a317d202f407b807917f6154c2c740f781662fbc0528be7009e00446f38df901ee301415e8db481ef01945fc80110bea093a059c00d180202cc15c8bf100ee00445f98d61014a2f9c02782bf17ea078c39a87bf027e02f407180f717d607c4267858e827f028c5f4806517f214f42a990af17f503de05982b917e201dc0088bf31ac202945f3804f057e2fd40f187350f7e02f40068c0101462fa40328bf901ee133c26a8bff0b4e066c2c380f997f614f485740f7801e2e9c0598bf31ac202945f382bf17ea078c15c8bf100ee0b0460280b7001a30040518be900ca2fe400880e30e5e05640b38e6927aa068469f8bfc8167003460080a317d203e407b80a517ce0044071801d00422d6401a80b300c230142fe819d08c2097c05f82ff0f36075c0f18beb17ea109c103858c80c30614030413982ca388a059c06100ca2fe405981d1180902ce0528be7027e04e409d800d180200d40328bf9009e0044071819d08c202cc6ab8144827f01840068c01006a028c5f480f901ee02945f3801101c600845ac813f174e003c5f581d7030a30142fe819d04be0bfc6e3418580ca07445fc413f80ca2fe40528be709aa2ffc2678061001a300401a801101c600840c2813f03ae2fac0fe93d5180907f62308fb8833711649cc4185801a30040518be9004601e40008bfb1c2611642a9840d0e46161c20787d11c8504fe0278dc70e6a394c17f87b9000e097c2f6882080c30034600803501462fa40328bf9014a2f9c0278011003a2ff4780845317d602fc0eb80dd174e057c03084cf09aa2ffc2d185870aa62fec03c87f90e322f4a030c06517f200440304035803a030406880bf08a62ff2006c24d01462fa401a800d05fe008409f8bef057e097c5ac80f901ee17f47738bf100ee30142f680a517ce07940328bf909ae013c00880e3003a1cbc39a81d10f722ff44188bfb02c24b945f5400d827e2fbc01a82bf014a2f9c0f2806517f2135c0518be901f203dc00880e300422d64750873f0f7209343cd807700f200345f88bfb078217b412f863106221aaa01ac24d17ea01945fc80e3014a2f9c01a8ea10e7e1ee46e6813f17de079426b80a317d2) (ReplayFast.packedGroup 6 0x2fcc0058ba7000a2f9c0f181e517ea30047cd8d4f17e230143378057026e210202bc03517f2003c5f78163000a2f9c0f18bf500b63e6c5f881990e3236ec97140058156028c5fe8057006a2fe45f9800f17de0aa40058ba7001a055c0a882ff02b2066438c8dbb0492093c00285ed26323a545fd80f917ed06660058ba708d62fca055c0ab17ea058c02b803517f2016c0058ba703062f9c0f28c011a9e06620c1c0a317fa015c01a8bf9001e2fbc5f9800b174e139c2788bff1802164c05387cb0c3902ae0b1803517f2078c0f380aa82c7060c5f88057006a2fe402d8bf3001e2fbc154800b174e358402681631bce01e45fd8457017e0af460281bb0bda387a0ddc00f17de217c432418380ae2fcc0078bef0552002c5d38d61009a01dc6f3816380162e9c5f9800f17de028c5fe8df501762fdc01a8bf907aa029a05dc02f27c5028e02b803517f2016c5f9800f17de0aa40058ba71ac2013422880a3017e0af45f880770176379c6fa81628177028c01a8bf900b6114405f82c317ea0af45f8800f17de079c0ef81d9017630045f48beb1c9236a42a540a583ae2faa051cc05006a2fe45f9800f17de002c5d38d6107b2029c601877f0aa1015e01a8bf900b62fcc0078bef0552002c5d38d610872015c05280a302ce2fd47cd8bf103062ff40dd8c0507a62fdc0178e130e32300c6dd85f11bd5060e0c18c0117e6003c5f782a91ac2002c5d38057014a028c5fa803517f2016c2208d4f180906ee0c18c0117e6003c5f782a91ac2002c5d38057014a028c5fa803517f2016c6a7418397e6003c5f782a91ac2002c5d38057014a028c5fa803517f2016c21f844d088a2ff46028bfb05863742052c03517f20294600843f26e1029601a8bf909c24dc40058ba7015e00d45fc8bf3001e2fbc21d8bfb014a4c6202bc03517f2016c0058ba717e6003c5f7800d00ae053c0a882ff09e2300421f844d088a2ff46028bfb1ba20af45f88e491b761c640b1cefb072d015e01a8bf900b6002c5d38bf3001e2fbc6b0800d02b201b40ab84f1180210fc226844517fa30145fd8dd11c463acc15e871917ea3b345f84035801a058c057803500ae133c0a8806d02ad058e0078bef027e2fcc154800b174e3584274413785fe00340ac813727e903460c1815080af00d402b8163088603445fd416397e6003c5f782a91ac203c609f80f081a303445fe8dd117e6003c5f782a900162e9c6b09341180a300c15e85f317e237ac3b58dbb0f721c641de80071df100d65f9800f17de002c01a40d197e6003c5f782a900162e9c6b0843d027e13a205dc00f06022fba007c0bb058230145f980d117fa19bc22082b917e201dc15f8bf5054a01646b0800b174e00340b18bed042607445fc800f180205142f683cd04ba055c5f381e31f49003e0058ba7009a00340f387b50ff200a43e3800e833b051460040d181762fcc1608c0504ea0a941608c0505722fc46b080d1033a1dec98e419d8f761952068c2c1180a0ae45f8800b174e35842258bf907a603420b1c02d050e38ba068cbf71df61c843c1931c817702ec0688bf8817702ec5fe80591cb1034605d8bfd00b2300c5f98d6100162e9c05f8455180a0ac472040bb80b22fcc6b0800b174e01346018671017e10e40b180bb17f2195c602819d08c2116c12f8c0117f60bfc0c2807901a22f9c18792c117e9034626b8d5925ba000c06841639806058c1e58bf882c72fcc32b8663180903e62328c6306f24f8c38c87ab07e903de9fb8bea81bb164c76593e281a31ee439193e281574fac5f3400f804e0df41c28bf726022fea005cbf300162ff41ed800e80d303dc0d3400f80162ff406e8d61001e2fac02a800d17f202ac03480d1180a115405f82c1057a0b0c5f78bf117ea01dc1088deb03b240bc3b3844308921d6c5fd8c0103e606c48308e6d17d103465fc800b17fa300c33680d107c2083a068c00b17fa09849a58bee80d3002c5fe8bf90156164403440ab81ba300c02a85f30bde2fbc60282c11bfd01a65fc806917ce002c5fe80dd00aa0344055807700f221945f88bfb089e02fc96f82bd0c19034606e8055001a10e422580bf180a0b0415e8bef17e201c41f08deb02a22fdc3b584cf0f72422a055c00f17d602ac5fa81d90556014c06e8d6118060154727877b0aa2301422a80bf05824c545f740ab80a603746b08c03001e2fac02a93d91d66301433682ad0896058c3be877b0f7a1fe40ed81d518022fa469e907101f101a6007836b001e2fac0eb800b17fa03746b08c0300aa4f640348bef24e617cc182934b1f62350a034c05501ba4f640078beb057e395c05f8c0108aa1d34602400b801e2fac0058bef00d22f9c0eb816101a202ac5fc40d1980619c46b0800f17d603440fa87590eba37343c1931d21620b342a88bf117ea0a14602821b1a523e3c7468be881a3003c5f5859927f902ae0058bef001e2fac0348be702c2075c1308bed1ac2300c02a8657037630145fa80ab0b2e30040378d4e815710f40fa875f27c901a60078beb00162fbc6018671001a0834038814f27f60c3c5fa82ab216203443c28bf90fa210f49f2400b980619c40078beb001a0aa40058be7041a02ac5fc81630f0a1f449f2883d180213c40ab806902a1058e6b082ca81570aa421e85f327ca1f2c6f18df91d61002e1548d611806))) (q (q (ReplayFast.packedGroup 6 0x400280c1001a2fcc15382ab17e22fd410d8e2300261c647258be880270cf47d78f8f035e159404540118012000400682b3055e2fd45f8801117d20cf47d7902b035d00460078be7000a002c5d3800917d6057c0608dc0801300045f982ab17ea0a9c5f882ad180a0aa45f780b1015a003c5f3800b174e000c5fc80090e32050c26780b309ae2ffc0fe8c00801300140058ba7001e2f9c0608138800700041558bf5054e2fc41568c0505522fbc05880ad001e2f9c00280c10172002c5d3800d16b218146948309062247a40b284cf1d52050c38c4001801e2f9c00280c100162e9c00080af0006004c7d1400380162fac135800f17ce002c5d3815f17e60044000800317f20014060802917da084c40a8c03180a03940044029801e2f9c0058ba702be2fcc00280c11c2e038c390878317e60044000800317f200140608d290f6d004e009931e8023000417f801117de00a421f8c0108ca000c5fc80af001e2f9c00280c100162e9c07083490ed213840b34029801e2f9c002800b174e3e8c5f5882517e5004e0018bf900162e9c21f84411802301430281448023000c5fc800500162e9c12d801117d63e8c21f819c8023002c02f8ba68013001406085508007003c5f38005001610f4225844917fa3e8c6028011180100060078be700162e9c0b2800f17ce000c05280051f46000c0cc87210f06003c5f381dd17d200045f9800b174e00340048bf126b6300a004c1fb1f5d000e000800917de004c5f9800f17ce0014060800b174e01346cc8029000600bc0168dc717ee2fb417f805a802700140068b5900ee01e403a8bf117f62fa410d833d1f5e3e3c0d786430a9a3854045400980162e9c0078be702ca00040078be7000a03040058ba7009a2d5c5ad8bf303321c6438f872100121d6c3c18beb058a075c06487f906aa01d47e840099b761cdc0078be7000a00340fd92e31d460192000cbf3000a03040058ba7009a003c5f38bf503c600046f38df90ff21c640048bef060e0502004c013001e2f9c5fa81e300162e9c0268005018200043fc871900122fdc02b8029005a2fb402dc213000a02dc05a800b174e003412f85ed004e4a1c1be8bfb10862fe202bc00f17ce2fd40f1800b174e013400280c10002375a004c00b174e00bc02d400180262fd40078be7000a02d40058ba7001a01dc03c800100122fc45fd805717da08547b48bf700b61c6439b81650b75016e00280c100162e9c00680bb1c263e8c07b405797ea002c5d3800f17ce05940058ba70012003c5f381e3000a03041818e288027003c5f38bf503c6001406080b500162e9c00682ff00262fbc02b807700f200245f88bfb0436016c5fb8f6917da01847d18beb02be38a2030c00d00ee2fc410d807917f6001405a8f6917da01d45f4800900020bfc0078be703c603040058ba708ca0384714816700c21c6439b9013099e0f545fc8ea11802169c0cd406180162e9c031800480b72fcc02b807517d2002417f800f17ce078c002800b174e003402d8fa317d6057c09e8e070e7a06c43d3806880b70bfc0078be700162e9c02d873702ca04f202dc00b174e1c6405d4057801e2f9c0f1800b174e0bfc39c8bf2806b084c7cb4013801e091c18b400f801e004c5fc84f11802139c5ff800b174e2fcc01a8bef014e1d643e5805717fa10fc2c9861c80af003c0098bf909e230042738bff17e6002c5d3800501be2fac0b981db0b2a0932009cbf3006a2fbc154800f099e015c38c87af1b7604fc12580130779015e0058ba7000a030400680571bc2053a02bc00b174e2fcc01a8bef001e133c00280c105fe015c60084e50af1015e154800b174e0014224805703b62fac7d193e30282001c76b876a80af001406080f0806b2fcc00784cf000a03040058ba7009a003401a814f0daa0c3c1868bf50556015c5fc805b0e323aa46ee817118022fac22481851f4638fc00093e280b7015c5fc800b174e2fcc0068035029e0c3c5fa82ab001e133c00280c1009a1ebc601805b00c22ffc7078c0108920614849405b801a096c0a7405780162e9c0068035029e0c34007800516b2139c2768bff019e07c201acbf3001e001406080b7016a002c5d3800d16b2052c02b8bf909ce13b427a84f117fe0874600825f102a0f3c602802718061134014866d01ba00d202bc159000a03040058ba71d6e1ebc007814b099e015c600800b000a02dc02d85ed2491016e22487af077d015e00784cf000a02dc005800d16b213ac2798ee5043a3e8c12f843d27e1003e00280c1016a002c5d3800d16b2055c0a882ff02b201b40078bf917e6015c5f7830f062a0c345fa82ab1d521c6438f87211aba02a43cb878306560b2c02d8bed04263e5c5fb8ef50c32300a02dc15905fe001405c800b174e0d649fd8beb0406163202bc00f17f204fc5f982a900162e9c0078bf9001a055c0a8806d000a0304274400f801a0014005800f01a203841ec800f801a0544002800b001e00d67d18192801f002c232800d02a2001410080e0800b002c5d3800d17e600d45fc80a317fa058c002845d08be300460281db03ca2fac5f3800f00ae03445ff85931e29015e0b1803517f2001422e8c0103ca060c5f3400f82c600d45fc800508ba30040f28be700162e9c006815902ee05442738bfe800b058c0518bfd006a2fe402d800f17de) (ReplayFast.packedGroup 6 0x122635b8fe0890b1afc30b8e04836b382c0da930288df381436f868b201d11ae09f8f4c88d3121c22cc3f11d2a0fba223c4971fb9111608e83ab0991110e3588f26887716fc2ec4427a64a3ad42634413873613121fbc19723bd0fd62488fcd0a8603f48fc43c18d624ae21dfc3cd0da2125427b43bd86aa1c321ddc2070b790ee61ca848f02063fc21cbc2b71a420d021bcc107096d0dde35482df05c2069c94e435f8bb63f5415c435d864629921acc6d109f90d2622585f51bbd0cde94a8409017d0cc622a90c51e4a037c73c432f8b8a0e948e9432b88064dac252812b008e00fc800431595aa145447143078c7218cc15e8666859715b4262421b8436301c60442c589fa03a492242b985a60d2c17a42b7857e097a159cd890e9e4c0a158c03703150abe3208d3685430d8416f8f3c852f170435f8673103620743fe88090bed09d64c686cf136509c603686a5261109767388ea6833b06747564251a78e3fe40a68faa849f0d541a7899e849b1ac4885424b97ae104c5ea4249981a325210dc07b180e31fc1488c86842321dc1088103020e225a108c8d1020227f2107c0d7013d083622484d70781080e06d8f9a83fb13fc69c83e883eb073c01f81cc83e71c3434585d883e303bc87741e784ae0d9493041e3878a1b5424a86b907560f5c93493ad1b1a087401341df826639920ecc34f0f91074601f91168387035c0e0c03f013506ee8b08a76833b1c147b5419b8c720a8422d9020833319048254185804a0a0c15e906e830714447024173852e176a0b6c4670ce5059e95a915d1e3a3fcc8dd41638e0e1924340415f8cbe3ae20adc5c323b1051637a843682874c5c7684139879a04e209ec6890d0a3c9a09cc25b0c1904de1e69036822f008c00d8128802341a400885150a2e2b2a072d38715b9032622c80be814f15dc7dd4013802630ac60e8287184901664b88101145101360278053188d00468348011160500c623c8d44802341a42898ad2801b003408b8011014e013418b805906d6036c0d481af1f1a086c96f840700d64a32006cdd3026e0b8c18d86d32632045c00880a7009a43140118017004240d40ca83f3062e01648f580e5036236141b5819f24ca07ec0e0825704c20db497280bf0de60f9c21c845b05460e44697803102ba00340b48073009e31a46368c5f18ca31ac62c81e5018e19ac9604031819200c40b78c8b194619b46504031988a00346218c41189a0adc01840c9964a2d2458083271ae630644be40a7826e045c008903501a24a6c6e9853b0d72029c0728bb71ab606a46cf8138814f04dc08b8dd323d640d429d8503002206541f980d1253636149a780a707c60e8c1d4901f027a116c0cf90c5019204fe379836c81932edc0f4863504de04fc0648145028634543368cf2828b3324828814502b62a3c19b8a1482b73eec7b08a830696281a0a2d05115120cdc50641438cd619bc67e413fa0a204fc0a18b2515662c5a0a1c143028a15dc2338aae828b286419b8a9282872a8c19b8a2a828315dc588413fa0a204fc0a083371b0d05065498f33150d04fe50883371519045e90480f981d606a2008c01101d606a490480119ba6045c0728137002103969b1836a802347ac81a8117218a49640ca83f3062e0164068929b1b0a0dac0fd81c10386039418d86bd0da6095c130836d25ca02fc379845b05461794474813f033e04f41fe84c701f2151468b8c371a1e004420b8ab8827f34bc31a4117822e0db209ed0351ba603947a7853b035215bc09e4117822e374c2819035032a0fcc18b805901a24a6c37886f50e0e04f400b802305c649c493c831b0a76496435e84cb07220e8c1d4813f0022152447440118fd200443e188f11206106446240118fce1fa441487c30dbe004455c8619083223b209fc8d911b6237c45d84670fe104f66e99035062e016406881af05be3e347a7821b0a76132c1d592868273008c1719271081a3d6c29d4117822e04f409c40f781ee23c446a850511c104f6227845707cd04e618b805902723e3415c92df1b3e0dac1b68c9103f64b9437981a9086e008c2064139826e06bc01182e306361b4c7454117822e04de0728f4e822f34ec1bf831700b209b4024926906361b4c98c83ee81f326a407c80f781ee480c46640f991ce226c46a835100bd03de28888c881e322e445e85111189039616f928e81c7038c63d81651795038e0b88161178903766ad858c81a31a84354831a819f24141938a2a8193329c5f2815b18dd02ee5ae8b5f21a500d602c8034816b4cec5de40b386aa448a058c3550eed02be1d1933c815b1a7c3508f2c815718fc1408ff31d8d02a62839108814f15bc26383df269d02961a689e2814748fc0c540998da6296c35180a31432045c04c40a38da6461204cc32511e501e6321827d0c7101b62018ec880d31bd4379842d086a019606c809880c730847aa806181d645ca02fc6e90d6234ca02dc64f24c5015e326823b209d01360b6816902ee2ed2014c05507c64992009c01319ba0a34666401385220a2c663401191fa240c88d88f6801f199c22d86388017024c946400987fa00163208ef6800710a46f44001801e2f9c002871d000a0bfc0088bef00162e9c0008bf3055a0a9c0018c0517e22fe469082710c0640c45fd400580222fbc0078be700162e9c0048beb02be)) (q (ReplayFast.packedGroup 6 0x19bc236458181de421a2a7c659060d14d603c845b1e19137e50b82b9152113661a7834b1255133e3758aa486bb2c0459a8b0f0a0a2bba1adc6171f7d0cee32185d304f618d2152c27d1c610a3611b82fc844b141c9274211834a078625280fa830f0cec81f415d9b3e0dcc1008e78825f039c8cc86fb092a1ae431c822123c61662073c5d10ba6166202acd6923aa3cd2028c1db03ca31f2027c04f00a2321201cc05500724dba026c6fb0c6d004e06d80e7002601c41044033893a13ea009c195030e15d483c81e101ce04bc06d80550abe398413885590aae080c20186a10d4a1aa425280bf1cf218d415282bf25b61bcc321863d05f608140a8836502ba16bc29a83e30a063bc41ee861300262204000804d00660d744e4403398ce318463880330e49004e7788225129618b410886170026089c96442259de2000426c835d15720204267896c82bb3bc42d98d7107b6184c1ad815d051a0004112934d099e136662e828b18ad133e55c808126fa259a112c35d04490a364a5862d0422185c112c2250a9e137c191888e82bb133c316835d051a057465044cf8002314c1458c5886b722044d389c906ba31aa148c5d1081618ea0c3c071030d0a366508ce71cf63352143c6fb0c71061e07380db00aa06541048271226236f40c34271881216020c3c19501b6039c1048e6102aa157c0978367017a0aec16182bf04e24b6c77881870dee190c26c863b0816133c35086a9092e0d6c17d82870076091410587010c1647a4146800118aa383462d428d929618b410886171a16335a143c62711020a1c6118cdb05223312143c28d18520a1c60d428d85160a3466546278002314462a870b18b5133e0ca8e610abe036c0f485571cd216a4263806b1de21b9c267454f844a145428383231121133e1da83e7076e0f443a2860b05f61af42a790cd099d136635286270ab5061e16182bb0dc104be06d8055030e00e4104855f1cc204bc2ad85571a9e10242058575019239a42d482bf06ca136410186e19e1e385226cc0db030e1b9c0bd820903d21bdc321863f0c8234ac31384d9215a0f5c132860d1582495a26cc03901fa04ac1da925507ce1af41db84cf899e13642a7caf3149613be19288d689b313bc2a786e1118e238c26c88fa8dc30c944ca8a51147a0ee4531454f926a0c9443e44ef92ea29bc4838d6f1625133e4d3822509de1b7457984cf0a122c4a277c4ef11ae137e192816912a2137c55444ef899e0c94284816912b22ab426fc0811825133e4718507091e21ec46288f9072a3fc2112c225099e22ac28388a0899f142428a8a4e844b227c51f850f149104be24b84a50255039e06d8055032a15943a482710e9a1d2c20580bf1cf20afc07390790aae213c35286a90c6a190c3b091bf004e061c0978e9b0449039e0ca874900aa036c2b2874b01ce1a6c3138e1481cf065402a80db0e921d2c2a785650e9a39e496d80bf057e0a9420582710c6a1bcc37b86430c7a1d848df8037030e07fc24583651d0a163426786e104ca492c74d82450416086426f84ef01ce1d62218d1971311039e3b1876501ce10c461c828b19f110c62188c2b191a33bc06381691f6510c6069828b0861039e6678ceb19c2322418280e6886330f46198c13183e30c47da81dd02d210c23b2cce3186a0a2c67a476386ba1d723afcd130cda33c21aec8951446186c30b835c8ebb2d1c5a4861516811d6e579851316711d663ab91f722011d5e4c989870642222a3a7c28b102d1d2e2b2874a8e9b10243a5c5590ab6353c352863a8e93159406d8055040610242ac855b1a9e1a943548497094a128c0cc86330c861d848df8027030e481c09745818abe16042ac42a788963bd203bc077054e379a3a3c395222a3f923a2c6a30d4e182a39fc433189210b239ec27b0ba64a6239dc49b02511ce612982688e6f14c405747338ba60892398c5311ee11cbe0f685130ea11cb635792ae8b2b12440cb86eb00be3c9c2ca81d88e57119c33b471f8a223f3238ec14b18f11c4e93480270ba6402a387c9610a22254a382c45b08191b3e86693cd12a60404501465f829a03ea32cc6651ded0b560cb84910f3a0b5232ad2690ca9195e1178239004d195636a8da32791194e24a8f7a8c5b18b49c2810302022802316c8d510f6041c44d42978c320a5a315c32711e5016602c89028c471a9c17191128c431454553461d880641722fdcb350a262bba0a4c149209917de1318d21053517d61ef83d3209917ce7e482f48be3287487c8b3c8bdf279c1a58353127916ee1a9834f13c103ce07981568b4724dc2d189228b4b069c2ad45a3926e0d3c4f14599821a0474013459781be39ca2c9c0c52661161e35f8c808afb157c88c457b8c7a4392222c5310889080e02a82028af315b490f43fb8abe0fea0bec17d1579030e01580c28aa7147c9ac4423889e108a2a8c51b1e95090e36c82428a9b158478b41c3838e070a2a5c63f1d8d01ce0398c148a9312549aa45458d7e4ab22a1c2e324ed14fe358910c89ef1aec93d44f58ad2396a279c563236d13b6170916a89d718cc31c845f214113a606b87b289cf01146c14349825204b40238f6e81170cf405b81af184203ac04542b5856a0d2226ac123022241da269c5690c9611e48eb44d1872a14449b443318b8247cc30a90e71fc9058e962833102c5) (q (ReplayFast.packedGroup 6 0x16649584c298b2e0dca611d1990a3615848f34c2197fe2d7260fc6b70b8a499a5ffcbab17fe431232ec65d203d29ee294939a94f329e42858a7a92ab2b8c2858ad4929325544a44c1ba63210ba567d121053d22fe1d78f7326c113ce279858c858f006c163487590ea22fc0408886806f3fbc01b83f091a3306c567850f11a1306e28a850711b92f2e2988f5f17963dba60cc3550371233e4758511119d30561cd88d8981f289c606c327120130264e1834d153d2d765ae8c090e0e2ffc8224c09a18a2d72111c2230c6d0636298818c980f365405f4c05892e15842d280eb0ab5300e4b489bf01022afa600d259064e361a5ffc36508ed2ff61d5804a97f71ae442a8a0688ef11dc24380be95b72fec33e4acd959a2b6a186c6a9061a14025fdd3a30bf92f4e16b815101d20bea440cbf51101049e0938bd297f32fdc26384c5073e16625fbc56d093221542cc83b1099917fe35285ff0a012fd69a984c697e71bec37a867a91232244447850f13e92246283851511210c5618a85070a1e235a5f8cbf1160a145c4714bf18a1648825d9c49717652fbe0a5852900e2079c6c79305017e0f24779886122812fb6129826a97630e6c01343bb90b20eec05f4b5d96ba185c30d8bb116892fae30b8b4497d34c641f54bb1a42a096c5ae861b27721b4c5d880ce97cf0b7c1b090d922512f9637592bc97bb15bc35488bb07563c7a5ebc071179209a4539802717ab0e241f64bd38226009a1e0c48f07812f3e1b293ba979b01bc5d64bcb873616625e4c2e3254d07860d081e0978b01c408c853126f52ef687f8a20976b04440134bb38d7245647474baf8aea3cc25aecb5d0da6096c90a8baf17630b5c6c290c916b52ebe5108327277223ea5aecb5d167d2e9e2a1927c96bf096c8e44b5d8c322cea2f9c48f020e17cc2584b5b91563b425accf5505b20be4118823d0d76172c0f8915a95131bec262449f893e2a22103c20706e52d5e075812a962b119c7fd4add91b625b2569c65b1e992b2e40f82088ca7146432940338afe00ca55ec40b0c652ace3318665017d2ab6331902308ae3bda05dc08101752a9e3578fc48f7b0e4407e8f4889b70e443de4197832e136a208c22b05710a2e432829a849733a467e828b1875075e0eb816504962ecc208841717612a3e5f08165194104be81d812e89cf40ec2734749a0761d223b0d03b0ec1189e81d8626849340ec12440f7a07603da392d03b0e49057681d815c81cf40ec0734713a0761c4a32bd03b0cad166681d85988cab40ec32a44eba07613aa311d03b0c45135681d84d486ef40ec1bb4337a0760cda2cbd03b0b2d058e81d816283c740ec0f140aba07602aa064d03b019107c681d81f0951b40ec83b4a89a0764892128d03b04a1057e81d815e801740ec0054a83a0763742539d03b1f2d288e81d8f68943b40ec73c4a0da0764f224fdd03b13f5281e81d927893cf40ec8d149e1a0763c724c6d03b2541261681d92f4930740ec6a4496da07646ca4aed03b1c01254e81d92fa82cf40ec0b34937a0764a32492d03b234107de81d81f691fb40ec94348dba07644c246cd03b24c9232681d926c88ff40ec23f48bba07649a245cd03b1c6922ae81d9216914340ec8cf4881a076397a43bd03b1fe5219e81d8f9a90cb40ec6484861a0763c0242fd03b1d35217681d8d4e817f40ec05f4859a076349a013d03b004d215681d8d22908f2074786435f84560d7a422d03b1f1641249728ee89087186c1ca8843108113461ca84d110871a1c3448fe30bb121068a290bc890314541e0425d8ae23db2044d03b2612069479a84030c7a0cf412e86371a9e1204044905c907b14fc17a4839820e1c5a41bc833067a4c22419c641080601b431b85cb1d5920c679a90a50d4a158c201806d1dbe1562415d03b04924b9c01348258d56207681d8e70902f042c40ad03b246d204e81d8231242e1744313480b8c861bf2404c6e91a691fe681d9373004e348c3f8c39f05951fbe0e181c7025204b4077851c8fdb0cf40d547e9a076048493747e781d205423e7d27502a1092e1258bae8f9b2f1c0b88c7c8f9705840d947c982ca05845e647c78d0a1a3438b47c3891e110a3dfc6410ad23cea3ded1630bc11eee28a81030e8d1ee624883c08f6f15847ab47b58a7a10323d9c6e90e191ec61c88f6e8f5b1bbc34585de8f57025c32782a28f4f0e942a547a587220fb23cfc12524fe4d3a3cec5671e251e6e0cc86a51e691e662e086150bb11e5e0fd88668f230a041a34785808e476a3c1c6af21a11e068b4898306aa24923bec4971a491dee489835313091dce1a6834f12291b86298811f23623dfc35487730dc11dde3198639057a4cd2158cf9105611b8622292fb07361b823b9c2db1efd1dbe32583af0ada416a3b5c3a90a5e35c437986f51ee91da61a983788ecf15bc26647658d3e1a842978f2c89cf1ae492a84bd09cd19ae335867119f51d8e040800086f30de408385f28e8b0ab43a247618daa13f482686a901ed1d6635786b115cd1d363248e808e9714ac2b384cc8e93348c26540f7a1964aa2008c01101ed1d16029844b1bc91c962cc84c88b2b0d3c2ca470b8fb61c7a370cd2325dd189e3558249894a128c01341d7981a09240eb8c0e83cb1bd41b941d7882e326a018c64f006104d609a81d726ba0794654446d8882) (ReplayFast.packedGroup 6 0x32560818c918c2a1d1e2e087468b6b48cc2da4a138d7e284a646c1a1004d322e09e8e0499131b042858e0485970e441654a37946e38120f9c82710521ff40f94c878aea34c2502c7fd0faa176434884b483b7119c0b693b7213e19dc98882ad03b636ca165c51f092a0b2a4faca0513ea142c4fc4469817211a2476c64f117210b213cc2e504f203e41a3488f911e144444947178d221c5a460c8ed08ce23024c7c5672765262e4c58fcd131d32160888656902f1a8c5eb83c511911a0623b86808eb30b6440b46978d661a5a2ffc69f0bfd0c36351830c89a31444268446d81a611b2341c6ad0eb103ce18580f28af312642bc43f78dd60fda0cdc19b0c6907ce35781f283b31bac0ec437785c60dda09ec68302793206161933292930b5c9854029807a00a2439d29110e52346468934c928f2524288850b128d054e98392b302a531fe327808f054531ee1c786a10c1d31e60e1837297a726648564adb8412036c06f8adb04d52b4603880a29157049c45582fc9357339c7418cd4933b0b5c369825b17a60c72344c5bf0d4e47c42ed44819c0a1a2436188ad1496120449a49539192254a40ac6a90936126440a499987560e6c09388552651253e1e686d1092a0b147a4475f847609b2335c66b0ebd24f6051857115a124e64a783551355243e08c856f039922ce459893906aa2662459c34d069e243a443c887069a22ca489c99d127a0d34489499d869e0d544ce4beb8ace2fca051c1f9014517362e683c70732128c9a44b2f8c32186c59d4ad183f246940c5809d1f22365437a91be92a7254c010881494cb2fac59f4a4d8a6e08144bcc071211125961928a3892c7054c983849b2105246e532832511ef4e8447b43bf8a360efa40bc8171ea9046e11e811a9213259430c896291bf14dc7ae415b8482056a27ac709040a13d2112c22515a2145446f48a392f224241a6891a913f228c2888517113d28fe51f8a4d148128fe288850b147d099e778826696532ca430b8b2e92d714c4795496592d6185c4b248bf8c9622fa532c0cf14be185c5324c718b1a4d42637c107276931b6633898906aa24b2633c35306a2245a502c5110a0e2812632c61b1129318e51080cf229d31861138fea98bf064c074819098bb1a842e788549487033c523861b1485316e28d8f4898b30ea48e34c57874610da62ac3ab008a1332629c855082604a4013839b0e91104e29884c70a62104c2cc4c519f9a4ed457d4985879a2612526c507149925564aa8511244531361ed918698930fbc1f883c70769006600c822f25850f661ec838e95fb01bc522d24904d528de34486c30d7e29146248a36959b2bf45664c49a2962972451c8a30a2a290243bc87723a5311e0728617119d266e574851511f524ee98c917e922324ec488834f133524ee1aa834d1275284e5768511166527f650989fc919f36fc4674c4380e211ae136826b20da0b0415f846a987b061c09982fa985315bc6be8bf28f3f04943cf82fb18430eac1cd88c8980b4a147c34bf38da20f3428d8495058a48625ebc6a905ba49125aeca5b0a22292a580c34d14ed198686283670cc2096497c92a495eb02dc1044adf872a3fea567c6910bbd25e61aa834f12f12a7e5f98d9f18521a024ebc5311edd26467f5889c826f1b4409b40378e2200da4abcacf0539225e19288969153035c14f4899980a3d7a158c2b106462262158c9d7064e22a20e9c56f1afa04640fc81d305620732494c0d92241237658e857716111dee4c8835512610f563bd83d506aa24a2257c68d095d17ce1a985f28edf157c2d24623a76240da2e3d25502550df61d4837c819f2d742a583a9019d0f5617483510ef50df629590ad0bd6126424d8c4486f3192c3b7811102cd0bb61d480710a623a2c2e384991ac9033e61e82ed0c322d74848823f019e289a176cb5d18422b7c067c327019d084632690ce819f033c580861916ba2bb484882410c7e45742a586b70da6096c81b83d506fa22ec5eb88d6819f2c0430c8b5d019e0d441a583530b8a18fc9b2915d17de24444cd81670c46067c89341e184763faa067cb010c32033c5ae863f2122152c8ae8227072230f412181e10dd21bac3478901161a2c8454f81670c46051c283821106f204244b741e196ba152c1c8863f22ba18640b386230dba0bb446e8147228e093457a80fd020e07844ab4c3d96ba2fbe31f85c50a961adc369825b206e0df42a18c4296030c9c5ae85c526ca30845f78b0115e12fbe1748b5d06a20d2c3bd899d179f3e34894819f01552c065808bef16ba17149b290911842241431f85c50e1208145e791791f5a30f2580cb5d0a960e4484882410c7e45740678c2124861ab45808b11091e0e7425787d70f660bb459286eb15460d844f34bef96ba152c84882410c7e457461086b70da6096c81b83d506fa22ec5eb890485db123c28382ed1f8216fc86d42ed8d5a0bb256fd2e91455033e5ae8c21188e033c11f8adf1456186451340cf96ba311c067861915be3b445134adf819e18645ae8bef188e3032067cb5d25d230845f780ce91df23bc56f851711a5311e2e18b5e988b090411980269887413c8ae8241004d310631f8ffe985721546154c3d801e4b6a544c365062d17ae2f385eb0d4a2a2260dc8b918360faa61ac6bf138530ce05b80bd091530c66ba848a9857)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe6c11e8a8d071e0fcc2f683750166054c17b80fd047e08dc35d8407081610042c4912d009e01cc1b188db01f241cc060806f0c5218bc70a87c924b21f3468e8be3054e3422039ccef06d5013e88186df105a1c5441387c1225a16242f68227198e06b466486f3009e33ec0398d6b16ae194433a89a125e61cb41448293184901ce1b58c7319fe33b46498c2d1a062bd40298449041a03147d68de300ee337a027c1ad22061b7c4178741105a1c548968589104e17b4113835706d631cc0f48af51f5a01cc5ab86510bfa09ac02787a100ba050492c81790ce619d4181843f01a60aac6cd8d4311ea0a2466740b3856e0bdc118823d01662d64280812b193603ac1a3908d05761ee4445806f017e08241e48373209a13e437993948a2723fc575851316611d6e3ad89068bf717ec481477596922d0c9848b2712ea241c57986e90ee92d0e4ba8b47120e2d045798c951591233e4e388cf1f7e2c665728fcd16311ee605982b7047a140409580eb211a0bdc1a382bb04de08dc5ac8231047e140c293888b00de37141f280bf04120dcc7fb8ce50f71257e2048eec8f7303f414a895e8eeb0d543dc4747958e2cf45a1874715dd0a5607e8227235a496c41387fd0eea2f5c38b8c0312d226fc1aa82948e2f3e7c2ed871715d92f5e3fe890892bf272405dc97516062b241aa80ba92730e545774909968a3e0c59f48f58f823ef44d048cf86aa24e47e6895e8a030adc11e823103e2044c455839b0a3633a41e28f6f0dea0dcc6ad83d78b16425a059c2b7047a08c40f882f7046e331c37a8ce90256326c075850117ae0f5c2ad9351111601bc104832b056e08dc118836b1ad6222c037885d07e633d46638703047e1bcc67c8227091618d44678ab9188e1a0c33588f512e22cf457789c5099e0e5405948cf856e08fc3418237044e0ba44d589a9119e093c267870d0ffe1a245a048cf91de227c07287ff064a1c3c45b86eb0779120611f8683046e334418088b3090229822ffc8cf225e0e5446b43d78256008c66386f50de633e4445806f1b8a162c10484f906d60f6c1eb8e9f1ad610dc206863681cb233c7cf80e48a03331c38182b7047e08c437a8ce905ee326c11e812b046e089c35d85030a024d4427185c70bfe30e43ae88f59212246c97988f4987308fc341823719a222cc2408b408bff0adc118823d0d760bdc661450183e233e466386f30dea04ac011858b0bfe01bc6e283e507ba0f8c10484370a020dac20686d11d3e35ac31b45ff911609ac2ff8c3899d3044c455839b233133966728a530eb9339648d875c999b162492c8c9f19ca33346694cd794d2185453147a19a06329466b8cb90f4233a2693cb1f1f9a2baa692c39911720faa691c3cb0b963e9a240c4811a2b1bac54c4cd1846e089c3448d1510021bb46684d1b847e08dc1138913167e34563448fbd1002209c411925b099d23d630c88f49a27185430d8b4699a320b4411925b049d311e623875c91bb3344590861511b92c865908577161933465998615165932fe0a080e312092c8e529891a8e5f25c45778b231542240c3978b348bbb1774597891a8bbb496c41387fd0faa177454ac4b715d124264848913069e2a5263dc023151a183463d84551653100424542b78d760bf417c86a30d4e0b6c768826d007201bc6aa82b704ca190c14e8cd11a41297659c8b270aee2c4a15bcd5504ca34bc17c8ed104da01ac16d82dd14ba097c15b82c1027e2d5a52ecd5504ca1aec17e82f90d461a9c16d8ed1007201bc66842b392ea2c4c5528b2705662ce252bc6ad1992483c30d88b310761f144d0c969137e2afc8c08b2c8e5b245c4df872d134126ae65089ab02c232fa518ca3114a7186430d88f591ea0c9452e4a3192121ab46648913028223dc8bb8b289317262c1a68a3492630c945188a5714a6291c2ca8930842f1904647412182421aec36691f50d5606fc10b81f09a23006c35386a30d52470428090710b1615941ff91be9a1f34bc4c982c10c75342e51a893514aa22b43a88a4a953f0d3c64547738e0e2a7a127c773049e24fa67dc9131c0933e66ad8e8906d533d615b8ceb04bd330e2e58c399986127c0134be1a03e0c1a3e5cbe1194232fc61c87cb196d33ce203838e99e3496468b4a8f97c205c4547817b197d165e1b9859706d933be030908c858718ec1619072978f32fc0b08ca082ef2a3c0bb8169178d264e7d6863906ce04fa445c26b1996291415b870919d5065e44589b71326267c4dd89b3032e2452675caf506d5338e2b6843499c310044a94cdd91b635ac50e863a9933327464c84171825334612c8cbb017e3a2409f4cbb9566096477b8cb3880e02fa647c00f0c69320e203863297b30af41414b57903a18d22d8c5b11c591f3665d8cb3185e06cc5ec43018f9a0c141808c8e8f9b320c66847c98f921f3216bc2d7151d050e6c2814316ae44a266dc6bb05b2189a4d5cca119aa0c144d542d782a60b5c64d45939872339c2c98cf8865b3f0c1964ccd860a3a0a665c26b056e0db2663c37315960db2103c709040d19ae3358d1b19f219bc688414182822cda662c36715ea0dca658c6a7071d32a632790669607241c59c81ed12e925664708b0303da25620a0c1411649329e744858c9947037c2454c9b85f20bec0228d4697af0f343688bd709fa0be417d84a11fad) (ReplayFast.packedGroup 6 0x7c435586bd021e053c0278397078a049407e823f044e01cc05d84f90aea162c6af8dfd2316114c837863b0c66470419e900503d208343ad88ef113e0394192880311d2235c38588f2841b0e44106866b169108361068a5324b643f44138b2d140a2b8a106c91b21fa2cda05dc5d1078a02cc8e08407041a236a04cc005021e02640a782b704621fa41e2804f017646a427c85650b0a102c1838e650de63b8c1b940bb8aca043c17b823d04621aec40984e31055026615b8237046200143f483c5009e02648d480bb132602dc05e8cdd027e0c1a05dc4071d0a162c27c4099856e08f411b8231000a1fa4092810f009e0bdc07e823f044e1aec281852701320acc6b58e891d3e174431a863b0de6364405d42b38a4e140c0f880fd027e0dac0f488250d3e089c05d82958c6618e415e8992817710045a4829315924edc3f987fd0faa02ea149cae1156a2cac6488b308177349c05d8f9f11f102ee6938f9f16362cac7e78ae681670f8c13540998d760adc11e823103e20bdc002810f103a1aac35e885f078a013c3cf80fd047e08dc11380991d0a3a246b58e9f1f32162c27c85031646332492d8a37104e1ff43ea80b30e2e26fc1a68a988167271c58c834d1f062a6a04cc3c506d604fc6d7809909f2162c6fe8c8281330dac0f483c501fa140c04c83e31446343c1354099844e0e3c2008b231992496c413882f146e1ff43ea87f70132262c059832511823e0c44340b38b3e0c9445888eb17ca221204ccb191f062d12027c2b7000a217c087879f05ee03f4118823f047a1aec3658a8d078e330c29d80110176013c05986a106c63cbc149858907220e6451182950c661834379826106e631240f4846501322d2452e8cf71a2e19b468c40998d7a02642cf87f30fea1f5441484b70dbe13bc52142958bfa2acc106c06f04d502ee35d82b7047a08c417b8005021e217c1e38cc3041a02ea125d1b50aad08362b280b3194e20aa05dc0050f3e1b2c35d82b7047a08c417b810f10be330c29d8a8d046e0f1c02780b31d1235ac05d8a23035e0b0a05dc6a1078e0a9c1c783e700de2ca2059c36b027e07ec5598cbb0c19013e1e383832762183a002c2b705ee08c411e86bb0166013c09580ef01d6001410686d70496189c05d83470c62156c2ae86f501ba0dca125c0b3000a0adc17b823d009e04ac075820d0dae08fc00880ef046e1aec15983470b8e18c412587751391092e35d86d70b8e16fc09580eb05ee0d1c137807306c6004407e822704960e442ee424b802201a4896824b14a60a52034c0691172380c21742b3816616240278005056e0bdc11e812b01d6083436b823f0d06004429d823119ea054c07e82370d76171c1808a5d19ee327c66982b3060a33445304301802214ec15b823119ea054c11f823705d20c045658d6b146226aa180c2b7047e1a0c008853b046233d40a9823705d20dac1808af51f5a33344988cd70901083615b82310e0647d41b68cc71996356c1018346800b0adc11e804f025603ac05982f7047e1aec365853b000a02ec84680eb068e0aec07785cb261249547318292817733e466386f518e1001602780b30d96004429d82b7047a04ac0a982f701fa08fc11b86bb0b1202ec52e8cf71a2e327c159807306c603ac1a386cb0a7603bc01185cb24aa08340028293854e01bc14980bf07960f9a159c5890a76004452e8ba30d06093c39786710566020c0b088f08177013c05986cb0a760adc11e812b01d603bc011815305ee08fc11b86bb0b96495405d8073068e0d8c1068303000b0ed445c80050c024bfc5594303802214ec153806f1b8a0a4c559842f0cd6092a153c26b0c0e0fb2149c06f15663132144c3e71db619aa125c589002214ec0a08c371a1a341483f841512c908362c486cb002214ec314862f041a0ed4212842107fa385433588db00de32fa106c363041a0ff445c88db00de0fc2106cd3909fe0f9a05dc5cb056e08c411b8cc70de602ec6b58e930c6902ee15b8237009e02cc3658011198e1bcc2e5853b047a04ac077815305ee1aec1b581e915ea3eb431a85fd00ef0c04685404f81660adc17b82310d76205408988ab009e02ec37386d700ed02ee059804f0a5e1b5c08982b7046222ac40a82f70d7601de2e886aa809f044c15b823111560e6c40a80b302a608dc11e86cb151a0f1c1c780770a0612fc02780bb035a102c08982b7046222ac17b86bb0b12297407c8407068e236c314806f1c2a065e071890681770e6c1c780fd0176065c1b58c3d194e41e20cbcee301ba41e205dc197080244b405d81e90565013e15b8113046222ac03b804f097e0f1c40a839b047a2a341c783f30166054c17b823f046e089c35d86ad080e102c200858914ae06b41b188db01f241cc037826f0c523854106861b11f62c745848b2d0aee038a106c5890282038c47288791186222409ac6e9016101de1e3839b047a0fb41f3806f04c231ea027c113056e08c445583c7102a0e6c11e8a8d071e1b2c2f680b302a60bdc11b86bb0a0612fc0278077035a04d420581a8826b0dd41a386290c5e101c2058e150b1a236c52e80c119fa32946848cb91a3a04d403a8744835b0dac03980dd105501de03b836b187a329c83c8a5d1606330203bcee31b86037457a90791f5a29741258196809f12fc2818113056e08c445583c7102a)) (q (ReplayFast.packedGroup 6 0x3a24089814f01663442090c20d05222d5c0d791c2814f0adc1188237047a00146c282fb1eaa232416e80bb0d460f1435381210d4e029c05e814f027e344447e830682430f1403940bb8d460f1435380bb1ad63a2408981211d3e2d5c3798cc482431a9c351860e82270afc1b3410f9ec22ce205dcceb078a01cc053c28302f501ce307902304c234bc687836b041a0dfc65183ea800b1aec00287071e4a01cc053820880e7121c8224005800a02ec0878361205a01ca087c005206a0adc11f8113133a077415b80fd000a02ec08781250226267481a853b0022048411e881d046e08c46b58365206a08f411f8227191e1bec5ad81b30b1206b452e8d1683670a44756882a835b090c36f88270faa1ff44848c510e2e2ba2090c10f05fe08dc1748d01024234bc18f412199ce04843bf87a31cea32dc0e28592824337e43ca8e49065233541308a8e82270adc118823d000a02ec08782f7103a1aec07b40c58b962d7a05dc005206a0adc17b823704621aec0628143193602ec4ce853b02420d946b581130df61bd40d6831d0d3e323a0d6c26106e6356c2d8845882270adc11b8005018a050c11882f71936252407580ef017604846b58365206a004429d899d047e092c0ee8113063a1a7c35e82928227162415b8261022504864ce8143056e08dc94d81b282270b5c67840c5800a03141b08815042e00141b08113056e08f4118851b097e06b2062c0c50226001405d899d056e08f411b823102421a8434f821706ca35ac0ef8bb10989085e0898b5b0736367c26241df8df6323a090c2b705ee054418e826104621aec5ad8a7317a9031608980050176267415b82370462130409080c50d3e077a106c4011d91077e0ef83651ad6085a062c00501760adc17b823d046e03141b28151063a09845ad8069070a3492090c52f097212fc26085030226001405d899d056e08fc11b823102421a7c35e820d06ca35ac61e824b03ba0a4e113829303d2356c74f863b07e60acc52e8b271626347c59c42b3999233ec14ac6df104e1ff470288b31f3e2442149c3730de6323a106c69f03bf05440d9c3171a5e095c0bdc13f191d048615b8237047a028400280bb133a0bdc11f86bb018a30f40a8824b063a09840bd81dd024105ee6ad836923d230c41f541218b121f2492c80f198762f8c66081b3197103161b5817b063502ee00282b705ee08f411f82370462089c36a8fe70a02252464d80230942195418e831b0506098412d80bb0412037c0628503278e479c1f888330769031615b823f000a1b5417b850119360c7412d89490636098411b8227046208f47f380bb094213dc0f4868301e20cac66481dd018a37ca078c0050a02252425082b70daa0bdc64d831d0636098411b8227046208fc11e8fe704b602ec27b81e90d0603f407880cf1572093c26789c90dde1d540908f9d227a25c2078c2b7047e08dc34180f103be093c2678747018a3e7455f41df847e08dc34181df0dd61f1c53f41df818a22cc59d8545167d03c615b823f11e603c4149874681e325842df823f15c62cb43dd8ab6818b1a24400882d1046093c88d89108177252401186550506128407586830daa1aec1b986f30dea13dc2df80bb0ec24f1c05a91e7079215d441981df017e02841f980e108ca03144d4886f01e202041aa85ff0836133c6fb40c58f9623cc067824f099e020a05dc0eb01fa140c05d832b018a0776067875c818b332434187c911e6031443e88b70b2a235a062c8af10e2239c54f88ca8177140c011865509421a0c73180bb0aea13841f58465018a033c12784cf010604861498b34818b1f24062859b0fe61ff42ed88fa818b1a0c4b088cd11e22cb445e88850f8e2b7a05dcf511ef213fc1e48ebe809f146c1cd83c507d9001635d80050e0e3c9405380051e4a0adc17b823d04621aec02786a10d4a21542e340a783923daa04cc51511e5013e1048af515b62bf2002c2b7047a08c40028099014e013c1248f2e809f0adc11b8231000a1fa405385d1009e0bdc1cb809902a6049411e823f0d7601cc05d87030dce3f9c8fa8ccb01661a840e481bf1c2a0f741c78629068d02ee1b185d106ea1b5c1c483830dc602ec32088b9278902ee008853b0b1203f405d81dd039206fc70a83470c4a048464f8d07018a334a090c011024249620eec3730de61bd431c8307067a02e491440bb8b12050467b80bb193d029e04c82b7046200143f4804f05ee08f435d80a70aca09241258ee306d647d465386d70dc6428a090ca5d11ba496c41387d5064a314452540a78d760adc11882f7000a013c11b87e90132029c37386d70dc604846b58e891d3e05962e8863a82431fa409f80e58ba20a52062c305056a346205dcd051a0e41fc0b08165197a2f7c0fd81bf038e098465a8c371a2e0f9c66981dd018a122c21c9346814f02640028125056e08dc11887e9009e03f411f82270a0614ec3818fe723ea332c1b686a10d3e07a402e83e307ba3a241c78e9f07e641bc05d80e5165a2c2458e80a711f5039666486af01ca04842ce8f610fe630243fe8f9e82431abc664925916423e7c40188010e821fdc4118179276e2c0489f40e595c62adc6488b328177050459b8af11b022c4204cc2b7046200143f4823d03e2026405d840b21e902ee0028099056e08dc17b82310fd2174409086bb047a) (ReplayFast.packedGroup 6 0x28465d80c123ca0384415846503520d1c1378051139201de5938ac9026a25d2028d10301621b7c03b8827105a1f5438a88cf0cee0ab40788051089a4c3462887a910b61cd2058c10b0226186c60189bf12d22afc5b680b082272bc459b89c712e60d547f6410b8282186c072cb091c122c7203bc6df104e20b43ea871518a219cc578400f8d76003c039c7071ed618f43b9400f800a003c6c2810b1da208c408d8027001e3c84002807100e600140078077242a01c405386f3027e36541b280bf0786101c0b284552281029e2e8820d0c72323c1c2837f18660fa203bc005001e36140858ed10462046c0138005001e36140c48ed104623c8490a85d106e60dac3798d6b06ca323a007c005001e01c4330846a801f01dc00282fb0236254c0128071001e1bcc09f80a71995003e03b800505f60bf4146811b12a601c400780739a5e09aa007c0e5070a174431a8073001e0b0413540738d461744053807280ef001408d89530ba2009403882b7046e01dc6ca836d06e635ac7448189041a30c466e8385220901de15b807705ee08dc002811b12a6174401280710d761bcc38180e506fe1b8c36b82a7002609ac6b586030c6901de17b8237000a046c4a98023004a1aec24f83c503e214a403b86f30df604fc1b98d6b1d1206cc1eb4077846e001408d89530ba2009403880e519c20dfc1f48c33009b0a0c647401383120daa002c0050e12004c24190448027004c146800505fa08f46c28f5505f637b43518fe71e8e08c4090807711920b7435487090f7e013409581131392241c1b981e90525044e18a81128257102c3b74113a206089c384837303d204ac52982b511ed013635386a3040e0f1c5598608802700146f68013022608c4002804d0242050a026c0050f7e004c089823f046e08c41038709029e054c4a48e6306da0d946b580bf10b20f9c22e845f08ae01342d94153800a044c1188120829f044c11f8237000a1efc0099035044e03f410387090a0614ac29089490d062674075836d06ca02fc138837303d2053c4e4829310f622d40ec88e6829f033c121812b99920a5415a8904802700146f68005022608c409082f7047a08fc11b8227040e1c2435d812b01d607741b683730e0207a4009834706c6236c3df885904e2398c0a783e707920f2c0a982b31391054e731837303d203f418a91030512054c461887911a6222483f8af71fe1054e0a983250ef5054e59f835b1689053e1ee85a70b563cec314862508c5004e00281130462048411f823d0256008c00987bf0769004e00980050e12044c0ee836d040e0dcc7448a1d046e08c46b58121047e1c040f48357047a04ac075802305ee326c3df814f049e27240a9817b0b520f6c27c82b282a7054c483417b87ce0f447308fa71a9615d45938a6f15e625d416a8aa482a707a42908292829f044c11f80050462048438481dd06da004c11b820706e63a2450e8d6b0e021a0c11e812b01de03ac01182f71936054c2d785a907b616b427c855719923e9c18a814f03be3324089823f000a08c409087090e021a0c1b981e90585054e0098113047e001411881210e120db41ab8237040e3a2450e8d6b0e021a0c11e812b01d6008c17b8c9b02f6054c1f383d11cc233247d38d4b0aea0a4452981a70cd5054e089823f000a08c4090870903ba0dcc3808683047a04ac07780eb00461aec28185210b4e16ac36b85570072332415e823f11ee054a0bdc013022608fc002823102421c240ee836d06e63a24380868303d208f409580ef01d6008c35d817b0dae0f4401c83e70a06169c2d5855719920b0e15a82bd94a6053a15acaa312e62c943a88af082f7004c089823f000a08c4090870906da0d5c3df8237040e3a2450e8d6b0e0208f409580eb0046380c17b8c9b0a4239847d38d4b0aea0a44529866b02f605a464c429192262a8c4b98b2515e20b545364013800a1c2408981dd06da0dcc1038e89143a08dc1188d6b024208fc3808261047a04ac7018c4d0c1a48341ee85ed03d203ac01187bf1a46004c14889a7062a0ace483829396262b245a08af3077225d2148ccaf182e32b43a78caa842f32dc0b48c7683bb044c11e80050462048409580eb05ee08fc10381dd06860d1c3df827f11b6216473183eb0796222a0efca5311ed0776089823d000a08c4090812b01d608dc38482f706da35ac83981ad857e09aa0d3c99b0d12200443e888d06aa208a0bdc0050462048461c85151555053e8d6823f046e053c7024153800a08c4090823f0d06346a0a7ccd1116504862b38999102a3cfa089c0050d760be435486a30d4e0b6c5e98ded0b8e02ee035826c80ef148440b4005800a36147aa80770e0e431461f836680ef001417d82dd056e08dc6c2823d11921a9c7aa823100ee35ac74480a71d3e048400282fb00ee3d546c28e89056e08dc11e88c9046235ac0538e9f05ba2d5c3798cc6814f0f1c5e8866506cd01de0028d8505f60b7415b8237047a23247aa807706d604fc6cf81fb01ca102c200809d21e101de0028d85014e054c17d86a31fce0b7415b8237047a23243548f55046233ac05d811304be0dac6cf81e9034e03742638557002201da089c6a70d460f1c03940bb800a029c17d86a31fce1aa429d8c211b3e132a053c00505f60b7415b82371b0a08f44648f550462205c1e280bb014e))) (q (q (ReplayFast.packedGroup 6 0x8ac5b982f88c53033c501889d13e60e5428a836887af0c9c1eb419d8ace1ae491c92f71d02067409f428da5da46340a8403d8a56159c38486d50ca615247a0839b02520084074828d0caa160c1dd4039807200f43db462584da3bc400e4613827e3a02308cc650561183e4bf835512410e5e1cb892c8c170014515428b90ce0a2a304c4210f02210c1eb4607825a38143678b768bff0c94193850f13a110ee35c8f5f1ede0d241c8843b24a917f619283270a2a273a2f5cf850bbb00141da45cd8c7a3a02052c997014901de24b8076841b174410645c789321fc22dec7650ed50c0e24a8c22825f04bc18145b9900a1eb20f1c1e30aa50f0628483c08b5f001474745ad807e1fe20aec6f502b90fde1a783f68b5300fc3f74089811220dc418408b81161fb2014c39b0051169e35688270b3613442d189ed072a07ca2bac57513dd166e48e92af13b916561c88748881b01e429a840c8b270d4c1a5886c8b0b21f495788b68af71b0c525455d8d7215722b9c9f90ae6224a2baca1509a227fa2b9c515108115763218f7c89c33fbc388820f26ce027c3db84e08aaf26f44d284d1135d149e3838f6a8a4b24b404089f28a331c2429290188a0f1b540a684a123cd14065789043162113fe24a851f0e4913ee2e2863f0c72197496d43698d5a0da441386df0d0a46f21b4c7d506d104c6098819289ef159c894877d21062fd487b44af892e158425744ef892e15bc2ad80c920f1138638485670b7216f428c92328983125428f86d50296479a25fcc351c0912e663388a2895f21cc125449fa01a303a245c1f92609120e1b08f8d0502279a240c2a309d20dca231d2ab066e09dc14e40a5814a26021adc82d0e2a209c3e0835a83df07bc0f58d9a88bf16ec4904457923e4abc4ef444d86a60d2c49744498a621c9221fc5610c2110be1918b5c884b106428a842188420d4c1a8890a884325f41aa891e87af0f5c48e441988320d4c1a88868883321fc1aa886a87ff24341a8892287cf0d541a9898087b70c8c4f143d786aa0d4c4bd43b9a30a28621dac6d9232a44021cbc6ed077a0d4c4c4438988aa11847a2438388060664183813508aa1cfa1b4c4af10210d6e20c816d07e60d6a04cc51101310d6e3288f36867b2aa404089ac865b15ec05f419b84f6066a195c8b9086d0c7e6e28dc3260907060e080d907d10b7616e8cd8860b191474043038a3e3d22180c3fd017d0bf627f861285b70b6c52442fb8d4a18ca16dc2db149d0be61ca938a85ef0bdc52786c514cd0bde36386c916150b7616e85170a16220a16ec8850a1e26c216dc50514b10b664f0887685af15dc40442d595c20e5455a42c384920ffc63a90a3038a3a947ef42c1a3fe1c3215ec3a90bd50aee3578e7c856f013405e8be0856b094c12b804c856724e456342a79076208c3ed88010bbe1a442e084b515d50a56350932885270eac3db42918c6a18dc2e8840c851b009c0f880e909f50a261cc802684e3047c6c241218492048211fc2ad1b4d050640e8141004d08f640e8abd004d0626375868d14ee062453f42378d821afc583423188c20c1a112cab30c150196032842c83bf29e428385111501077632d85cb21c106ce3748b26834f3f3425b8395156106261ca90e91fc9061646388d709a223ca0bfc225249905ee2e586591f5a18e20b4cbc702d205d463e416583461594251840b0ab5054e3548cb0829f208c1268fc11002401a0a1c5d1028306141064135816e02e4333412b8dd22b62090c40b071d046e1c283c3060d044e3208ec917b218ca085c10b0eb903c623c86411a89030e34684b111ad02c63e38c8a814f1abc6a840778046158420585a480d3454c22140638c2a2702028cc3107cd004e47088f111aa23e447f88c50662240a007c6e90dd62a2a002c0051f0a001408d80710d76003c16c8f2323c21d647aa802500461744039805106c23e3489480f704fe004c03191af040202fc1b683c30dea0fbc752882a80c7018c86b819080a3003c00287590ba2008c01286e50dc2046c03880510dce029c0348cdb08161b5c2e68c491d4a20ac37d90890c72260c77b4069800a1b8405880510dce029c00786e51aaa1d647aa91e11e460b6408d8071025642241b1820100c2236c1a3840704de01a4341822712aa01dc60540a780a2003c00287590ba200947aa811b00e22d640f880c30816044c053833d0ab6157437d8ead0c65029e0118025014e1bec0d940c3801e001416c875916b2008c8f081a9068e0d0c15d8071148902c602886e7001e00143ac85d10046009408d8071024202c466d840b0dae0f1c1f78ea510561bec8448633130618e2058c12100a21b9c0078f5501fa355411380050eb21b948f08f2305b21b8408d807102b21aec1748589025642241b182011b86018446d83470786101c03480b114ba30dc5ef832d018502c688180b080d30e6403440b184de162437386830ae63854312846308ca02c43d280f082570b641a0834304fe3e4403181908243003c0028759004a0b645ac83971b2503c636f88270ffa1f54078411385b20d0413f836b1b3e08044af80be82172cbc53240f18bc22a52028c00f1eaa03f46aa8227000a1d6437291e11e460b64370811b00e205642818529031214e40bf837306d61bcc37a8363148a1a0c01180250bda0f1c5df8d2504d6) (ReplayFast.packedGroup 6 0x296c26892f11496142c0388a51275a132452d84d114960d4c01b822725e2142c5288495088a01c435c8503225a265412285af0102082c10986d114d2310c09785c1169a2d8c0b980cb1c460aa4769416d88ae10fc1a78037216e21444268a1908ea31b41da89eb047208bc42a8163145605b4281850b00e2104c50586f51b3e4eb46ca837311b6195c1e4839b204a0fa4229909682db0d5436f882d105e1c543fb816d0e564edc98882ad03dd115e21f8037044e1ab450c8475076a4bc42858a0b00e24eb422b84c9809e195a22bc495088a1ae42d786d1144e310c2c38a2a887f3e141da438da26624b214bc2050a5a25e2145cc5f210d08fe1298d8c83c7078c32941eb872a12d20e8c5cb140d06ee4e5834f1231020e11586eb014d00de0029091006e318c1459091006e115c59689690106140c28b850b11f62c2484880051442453c050c1e31ede1302041d091000a28841a98abf165a1ab419388fb01422cfc233832314c606ec59d912515321bac6448083175e2c220ddc5cd03d2151437591af153102860028a2106a6028470283230d7e298c99f8b3a81431c1c3748b1d0c7a4baa01bc1eb0dba07ac145843f014207ac2818457051600dc7f5933f17e2253c5f983bf07561bec2b08d5f2585028614581eb08ae001405089f3128a2adc56283530a2e142c2e088c7155e01c424a93ad071a11144d2822b014e0c8c3758a3d103a06ea050c1eb08ae132411f850b052e02841a9835112b60e3448b40a183d608fc28584c908ae02840e886eb071a41ac543438d80e21254222838d04c617dc690809b053a1bcc6ca41d1814213240388263048e0a5c0f5823f0a160c8c0e88b0d14d20e3638e919d03860072050c29703d608fc28584c90b0a0a2c2818457025e1ba42f580a1136a0e3457d40a18dd2125422280a10c1e26e47b781e32285183e115917c8bd7245c1158b82871b08ac0408f6f1fde2d82097c6ad064620ec3e2838d168a270c4b78b0d14d246040f186d507e604ba1c6c70d0ffe4e2c7c1839104563dbc4da84c113290a5e0f5823f0a1613242c2850308ae1ae400286ad145624b45138a0b08ce01c424a93ad088a0a5c4c483550b0d0a5e14b82630ca2190c00e881d053a18cc04d8d21071a363a2c3c92d13120284292881d16e2119c9c5883b1f8e0e443e286512332460437d92d2847f132414581eb0a06115c002896114322ccc1a985c10b0e01c41318247047e074635f81eb0a06074422b458792c20d4c4de822b0102029c5b086e91fde3dbc58b44c98b0a0a2c0f5850308ae00143568bf105d6145c44e8905120221f423385c106a613242c386eb20d622da2c3d38b072246647a486f518f20072264c87d06a622341158081014e2d843888b7e85d718ac50c41d18d5a1c343ff8835100e4e2c2c38f8307220edc17583e91822123426484c503a21bec15141c1838200722c2c163051607ac01b843f956e145c7f588c6806f0a2c0f5843f0a06161428b8feb111a21f41158081006e30722c2c3271fd623ca21fc0051432145c4c841eb83d610fc1a98351128241ac48b443f83d60014496834f06aa27ac835898883d707ac067861b0c2e10fc9088feb0c7a2b4c606443f800a28ac0f98a268843033c0028611084207ce31e8ad283d7115c14581f3087e07ac8c985850dd641ac53b4585956e1ab441183231c0a32244008a3d0d0e2abc2ec851f0f6213020f5c43f050a0a2c0f981631fd607aa11fc6eb20d62a4a0f5c0050d5a18ac1da8327120a21f442588490b9a07a40f5836b047e0d842c245dd84564bc221fc43f03e508fe3f9881b0e5605b4988823e887f4bc411583271fd622320f9c457000a0a2c50c89f3125a10fc51585cd03d207b444e85dd0dd21a1450886df03e60e444eb45dd800a381464490b70e3a282a2e6c6ad1f3a4edc3428d66887f001421f8e050d7e42dc2d3d33f144d10fe35c86e9142218f421f459b800a28822bac107016115ce12d83968a1f4bc4115855688eb286450184d113e5115e7f58457212243fc22b85dd019e0a2c0c2c3270309115e00290911442001422b828b0bba033c2ba84e10db611d2270c0051406210c4f94457800a424451085dd226e4cfc002828b019e115c24f8a1308eb223c31085170ae5115e35688270b4e115a210c6d906460c9c453428b851617ac1eac2050e1245e4038853703224eec722839780e209a20c4ce0525e21a2c1798188851717ac0678ed10e1242441cb836d040e0dcc1b0836505160f5421083270842164c2ae8608884328842ae80a98d5a1084448845f2186209c3ea84570152166a1eac4750e120db42908583079216cc27c86fb1c8a44421cbd0910bd6033c76886ad07aa13841cb83270832223443e88c711f608ac0408b610e1a1e243ff83d78456411c05383910d2645243a5439787ae17ac0678ed10d5a143c20c860f256e20a41cb450f8bd63b441ea84e107ae033c44e898914161494360850f1c0a14ac5b543d587ae173484885eb019e3b441ea83270832182636788d7062a02c21eac891084218241ea44219122430c51081f314060e544f943d7a12217ac768803d025a0f5c4a58a21064e21d404fc001040e027a1ebc5eb1da200f42e6862907aa1084212841910860f5a314c5eb1da200f409680cf0d5a18a4193933f12021b3c46b888d118e)) (q (ReplayFast.packedGroup 6 0xc4c05481f90312489a189c071089a2f2c22b831286ab094c6f842f18da6096c5e492150cae15ca106c25704c9066e321856f0232463c2238fdd07560e6c352849b10aa08340cd42c3844e08bc11c85950bc10a3653d80be835f06bc161802683bf096c369828c836b01c4294848a830b00140c2847483130014067847506c2033c0ef82430dbe209c3fe818905de3e0c0da41df86c201c4067850303be06441a5932104c6089c27a40c39c0a4bc417987c680ab032406180548193193c10387090a42032202ac00506aa280c00280cf093e209c7ac8391105e1fdc3ea82eb219a1c7c2588a11091a0152061c0050c9e033c06185030132081c38480c98ad211e41b683730b660d942c180c881870c9c357849f104e20a43ea84e105e21c3417980c287f70fec05f445f8486033c36c80110dbe209c3ea853b0c0e1384501939308be43349da44e185de0bc21a7c0cf0dbe209c3fe8f831f7a249c1a7939313c90bc63ea87fd1f06176c7de869106a60bc4258894c819303244328d4c81ef148405f89fb0b060f2412890df0d5203da054c005019e17542708f850e120db41b080a9064e164c30444e1806e089c06784f5272600142f784f31282138227ac95525e113ce2d189470a1616ea0e3c643103a0074955829d071e071c203886706d5134601181af0f2e32ca025c091047201ac1d581230095132601082e104a649f225dcc1513191136038918f0a623f741d5839b0936113446c447d8a3a1cec05741738ffa13243578f830e1a4e4c0b985a3213e17ba189c037047208bc29884c101e711240798855082503ce35c8d9f0976130c0c780f30626051c41244498a6208e4117847d0df61bd46cf8d9512ae219c42a84490ba2046c67944c9a726332223ec8550989115e2b683a300e214c439b84c50b8e04345fb844d8cae1ce221ac64108020e649e2442f8ae2024c85c4429848a085474b4421833e0d1a1dcc215048908c61188632876b1004013438d84aa09aa1c1c00502810d8e2b2884f10550a6620083990ba2478a04cc099237105b623e8d8a828304bc2ea81410c2e0a648e5842102d90a660a0861b1456186c90841c5812e19041518ff504ee016c1d18ee9108a1004642405b812e1904151857100b63e820a0c12f1bda05041da41538b8e23620a0c12f03f2050408c8d7d02a6243a0a0c14108ea04bc0fc81411e4a056414c8323038a4904523884114710716191915f038a210c52041c5825e06c4268857b10a6076c36f4141828204bc0fc8571012e073c1dc836a82830ed40978ded025e05040e9814105320712165c70d22e2029a14cc42f08e907160a0818d8aae11d41a8850e82a73e440c64141876a05043f0812e82830ed427a812f028207e41da41419e4a0ed409785710282054c0ccc19f021207320a9c14106d60d8c097838b02a6207432083990706009c1658281191d05060978199071615c4038844d021220740a0806d1a5e08541344199825e054c1b5838b0ae21134084881d0c823a240cc84290c72153c14c41998ae241940e78109035d054e79283b5025e15c41c5819902a641940e6808d033e2074165838d078e494a0a9c199025e0e2c2b88641021220741c683c708ae06ec2008435038a0d0c08d815288af04bc2b88363017e023419543c78c820ff422a93c4833304bc2b8844d06d604bc1c5864102123a2440f8199078e3f6c74f886716ad06660978109103a3a2440f8199199230148d58456889b3d0c56843c7947e0c8c4fa411b878e046a1c1c06f0705016e0fd8ff504ee02fc1fe847100b50ee67738ff4871b41bc7cc8281004d0b2e55982ca871704549004383811a43021aac88f0a2a145c4fc42cb8c823e64319827f06010666320840303322acc18342999a5e3eb41cb420d8c86103487882990c7218d422d838a83b720bc3fb882d0e2a209c3e08f0703b5082e2b78495212a146c5fa839b03770e3449b41b584162b12097c005036a186c09781bb064611ec51541bb836a186c1c18a6c836b00140da81bb06460834097844d06aa0ee2106c1b503760c8c09783b51406144427a83b8836b06ec19186c3025e0ed4496820d1f0a0ee436f882f0fee209c3f282a914221ba40da8e04841b06ec1918a0303761b0c191844d0dbe209c16583831eb20e441dc87fd076a04bc044827d1fd608347ca82270472176c56e85bf0a69022632086df105e1fdc63681830dd2022450842cb83760c8c36189eb125a1bac1a78e04837704bc22682cb037604bc264916713b624d4536835325e63ca422b44c993b624d452583530ae906ee226812f03760b2e52d8b5d0a163af452841bb89920ed40dd844d025e276c52d8a350dd642746448e051002294434382cb0bb113260dd89db126a28d452586eb020e322a22bc9db24264c9c4ca444d876a13d4097443f8ada14c45fc42a99ee214ac154438d850225b21c1c47b025d0d562858354836b06d41aacebd1415022604485631ad206641c1847d156506ee22681ba8553100c3208ebd074613cc2a640898d4a17442e9805501120e9c4f3412f8baa04ba105cb3309a22bb2097c005025d05ce4a192af14e104be0b9812f22bd05ce4f9812f825e186c0b9832314da10840f7c1f3188505ce09786170c3628ac0b6c1f313aa310c44b412f871a05b4193832306a600dc11383b51f0a) (ReplayFast.packedGroup 6 0x26c07f912506c244a424f8195104e1f945088a191c16082c50540ff819e00a400a856f180a04f407f414b892e15840a5850317ea3d7c00a80290baa06341a48021048a3dc401b419184b644d20c6c14b0052140c7af801503122fc20a5c2a9002a00a406785d5029600dc1138bb322b21af412280210252136c3db41898222048c36a88a5092e158435c8713103a102c7328777037e3a72090c58d078604820c2cf5f0f6e0eac0bdc39b07c6054e39c8026829722942b080150052033c60280ff086204f6067809b13d61bac2428a27243213545af40ff980a054c193809b111900560028f850029030e36092ca811303f40e3407d8456071a029c045048900560c4802900a601f400a407f8da6096c112407d80fa0a844aa407d81121abc4aa81e701160a0c0a586d50972140c0ac86d905fe070c6058cc90e1e01c48ce81e9107603f418f91e70ea606f42c08c1900fe01f45d48e25043502264aa850300eb052c0f3849d26ae4f1c6c7845d017d0056029818902b200a406782ff00ea0a8425c92f10112280c428884d13120ca449689eb06d208b411487930dd60e4c00a80ff19150226978809b01860bcc09e89ae80eb014c0c48029019e01d4892913718da090c237818d0722030c50c80891405030e04d80c3135d01d60298029019e0612029c0290312014c28185d500ea033c1048c6d00e20834030912902f6054a030d0d7032201840c7420da45626f20bdc6af1992208c4008503045645ec7c181c7072203f439b9025099a00dc0fe86fb041a142c0bd8b32841b05ec58642098a0601d43988bcb006e08547c684ae83c745641dc40538baa00a403a8189019e078c63682091432282c0298a10841300a40c481e3019e31b410491250272026c37484be8413062401481e318da175403a80cf199207544de8c891369078e0678c6d25e2089c154803683ab033c04d41c78d5e0b2a0c4cded178a07e40c481c38e3a25520c4c1b503f200a45e280cf235e061660292f102a6026c17989b5135e1f1c3e141539432282c4f586eb191104e64dc809b1421044e23c85690c8210b407883f300f6202464381bc81f715247e981290042091401d40a98da6172c264811281370d442ee408b85c208fa03acebd1afa09c436a81e3006e2ecc26040558c82100c6b48471060e1a947528f3480a71ba4644403596ae18e422d8a1c8053001432180291bda00d42ae812d040e1c241b68365017e0d841aa8053006e099415185690d3a0fec23f83fd061e0c2404a81ab1cd603ec1444053805237b401a855d0e120db41b2837306aa081c11c812d019e1b3c5bc880b0b5631ac07b831480773af401b402980524cfc5d6803b04b6014c1e68139130a01bc18c885d218d014e0148035175a077c03780a88053014c02a87ab006a033c1aa826d030a190c151809110aa12ec014934f07ba04440e3802680ab014c01b864f05460254047803504da0834045805500e9022e2b6847d07460f941808e6a80a7014c01a808b00b608e41178153012e15c432783a320920cac1f293788117190c02980cf006a061411c822f0116146c25d408b819e058c01a8053030a06240118239045e21542b7822701360dac1b083650976140c24f839b104e1ff42ed85bf0386199c05f879724a208f404541c387860e3c20284d08137008c0a8856f0d7207ec70a831704ae02fc21c809a831315bc11c822f0cae2364088828c8137033c0118151062e098404d839b269d026e0fd81c3037e13bc600858919fa340c61d8be3194a31cc155883e80a7058c01a809b0c9e014c096807501ae0dac1b993ab06c20d9437a81730cce02fc0478f9520de195c93386311e3105ce11c9011035605cc32b88bb0942197a0b9c3f9073223b206bc64f047208bc0b18af51ab6199c06b836d1b3e1bc40b9808f01be10dc219837f1446053450641739ab62bd436a85a11d860c6c5068317078a0c3206bcd5b15ea193c10488651f2a037c06d826b20de0c3c1848657094203ec30e87ec80eb00d422f405381363af404d8163006a08e41178285019e2154879802301ae0dac1b081730172030409a91e507a21e6c60081ab198234746848cfd1972112c156805300ea07546cd417386d60d9405f856d11720e8c1fe8e6a81af15b43278af51ab602fc04780df18ad026e3218035019e061401a8239045e033c35c885501ae1b5404d83730dea05cc3fd8801100e20b424f85030db6131c6298ac101d2495418e84fd02d216fc12383b70bf224020b9c6b90472089c2ed82c30b7e4cda070c6b900de314c8cc80e1029a17d4933409b8472026c11c822f053e4e4c57a86d510aa1ae428d82510b4221846af806f07e2158444c83770c62189a06bc239045e215401a8163044e033c0c483730dea2fc424f8827105e20a43fe87f7058604a4075824b180205ca04dc0d7013506260b18188851b140c1618d2d093d06266ad8af50d72089c06780bf0b6201bc22c8503093e209c3fe85db0bc216fc1c88be9060d00d67c2803481531b4c1b280bf0c862ab201ad3b902c601c47f59379045e0c4c01a86d5029614a48ce81b51b1e1604146403582c63fac1178313044e01c41359379015206248fd81f9244e025c3788f8b06220c2460d81090069062612180cf12aa1b7c41387fd0bb61a2c70284e1069d02a60b18feb045e)))) (q (q (q (ReplayFast.packedGroup 6 0x4862b781210d72149c00285d5030a44a40cf931b037e0344006934f098e0804214817a830b06240c28229a5360ad2104c5030b3a2ce2100c12307564d3a0d0c407073647b20c2c56f1b3a05443f3849b030906262b7831724be36743f38185a3ba4d3a090c6d304b6172c09f836b03f62acc17e8ef6807704841b288a5099e125c35c856f0a4e1abc2ea88350eda08a401d86d512be0cdc1068e9f25261bcc0c284630f2e45640d0823c830b15bc0c4921880770d9435c856f0a4e00ec10081a1103a06143218c8f04f60d8c756823c830b08042b7803b034220741b281850812102c05f802704a608220c2c56f0076068435c8527000a15341188ead0de618ec1b981e3037e0612104c6b90ade149c002929300de1bcc104422986ae2294369825b0b964db416780c50ade00ec0ca8335154904862b7814d0ade075401d8317253608040d08120844b1484019418784b644d40c392ec84434c6c125403d800a00f210dc64101720ff4239873e841f0e9c0499000841b0b84129821904421cca08dc641023610041c7420b941e2c7c54589b70b820d7a090c253004e0d8c1cd81208413323c0f182628403048c14941d98b960f3c20081d883cf4a4c1b68365066d00f66f6803c83b30e7c1c741d5a636022a0a5c14b0f31053628d849523322fd41cd8a0d029a1c4a0e3c5c711b20ec409184cc8323096c369801700d60eac93e82690d524552053c2e301d2064200cc019014e081400281939bda01c429b83d50516064a0e1c5c10575070625a8695091e48120a7ca290c2a28920a5c14b1005029e00280a7206a053c9c981b5802a45bc516414fa06a001400a8a2d027b0d2c55240ff89b227a41a9893e8187030c4c3834d13d1030e1a8834b133d020e5758aef140226b453e85c10c2a020a053c5d5277201c400c800500ea029c7f5847b02c64de423b80c31cba4594163867c814f006403a93b9206a005409e8b39000a40d407f8005002a28b400a8b4727261754267810b0d5e1c343eb85c1014e0bcc7c08b12827b0054579407580e200140f381b5233a1c74294820100ea141c05f93bd07923bcc43083e881ff005459c8af3168e28b42e085d5027a0e441ca814f021603fa0a7c14f159103fe357870d014e1f5c07f418d83f20e2a09ec6af16262724282822b027905d635789f113d21bac17c41538456029a07fc22b05e603fa0a7c0550365052e3ed84b2827b053c345868d1fc6177a09cc0a705e6110a095ca17216a280200dc6af10461c3440087d702561e6400d412b945243b457740ff9f0226ca00dcaeb21da289200ccf850032006c0b1811d0baa030e00280711fd62fb4122408b8ac200ea00dc019178a006c22b80e70186190c29880710736046c22481c080372f1400c811d01ce04349dc853100e2022c00d8061225203fc1358253056a1bec20940ff893212f474540fb8dea0dba024c3910091006e2988bcb095e00942414019803218f40f9853100e24674234815f1e99006639b8bc50036190c2988071233a064c0c78201003203ec079c23901e503ee00e826309d20c3c6cf84cc803703ec5e280150a6201c47af8061032644a4100820f049e01fc2988f5f001e01c40c78147233a00142ea80ff0036091440e8025042a01241c884cd03fa0a1a024c0050baa042c014401b80e214c400d80491d1503fe03f8f5f17fa207407f84cd204a1bec0fe83070c6613ac22a83e881ff0e6c0a9407f8b9601fa07dc5331aed022e0458553078a009a078c2210539030e086811d0b32195c45d873c81631abc6a9938b05e62892032c56d00ca338a027c04f0b31026e357882310023e0c0e38a24811308ac4e440298d5e00a49c589c08077125c12540298d5e45ec9c58a24802b001404480290136005401d8ded084a1abc06180b1064e05d40b7851512fa04ac48f89f7107607643a989df22ea3062061c0890a06026c01d80150066224419380b08067157c6f687090daa15fc730849d006616dc2be8eeb1d86095c84c40b18076026c00a80891bda04b40148425019e10c4367889d04562dec0e340898186026c00a8029019e022419380b0818737b401d409b802a00ec014809b1bda175428180c3074611f4057803f01e1030e07d85030ace00dc62a824500421324094829481370224193803b002a00a406785d51bda03ec04d84b91416030c4f5409b8ace1ae47828361027d022601480150862075444e403b800a00ec00a80990076005401480cf0112026c058c6cf140631b405840898112286401d8089027a005401480cf140611d409c86e9092203fc1b08f8d224a190413f8281093e3c6c00588b9086903fe0678029180a03fc978413d914a022401480cf180a27ac97886eb01ff089c24285a68113005401480cf013500ee00a803b0112286428b889c811300ec044814b002a00a4193841908620c9c067822b0a062fc447486e922f61ef40e3403b802a00a4067809b1432033c01480150112052c04d889d0d5e24b45088c6d03da1ba49788f61044e00ec600409b813610c2044c01500521b642b780ff0a06022416e84951e8213145fa8111002a00a436c813d05b9022607f814b002a0224281856f234e12547a084c517ea044409ec39b0e2502262b78015019e0c9c1a8822b0a062fc44748f410dd2022207fc015005210c40a58015019e) (ReplayFast.packedGroup 6 0x12635784cf0e1a1ffc3c483d7139100763e18274803712dc9ce839513464352009ca0114fa10444d6400b8016003631e8707208a3d34243815e8017004c36a800d0032001400a86af003a002c24e88a503ce1bcc3788703041a133c02a870d018a1ffc3ad801b05662b0c9ce8f9f044e0bcc231804880ab2294002805b2612050c1078c8c8017004c0068019000a005435790350366002c38687ff018a1d6c00d805505662b0c9c8939c80ab06cc357883b0fb6069c57940498d5e1c343ff8069247647bc3cc80892739002e0068013206a005400c8005018a002c5799375009218549bb814e80934dd42e081b3016212b425581391459002e0068013003a40d400a80050032016c0d986af00aa002c1c8802900360a9c024814e80173e34140827f06c215c4320829900160caa025c14f0d5e1c343c4883b0fb6006c2eb90d4803b004c0068019002a007481a80830096022c0629393099e01fa045c36527261274002812d0daa100c8089309017e3bac81f8c7f030e0c7406b808a8097020c9c984cf093a1b5402580c500ff0014316807e8107127436a808305be0d847c6827f0636367c4af80bf06d6036c06f836d0de24024318855509ca13c41f74083800a18b424e86d50106158c2018f350096169499c88328107001406286af099e1c343ff808300d248ec8f785c10c2a3f94564404ba6123bac81f831a803b003400c8013002a40d406281b3003a001431686d517ce012c03fc069044e1892034c6af01360a9c9c183951575012e357883b0fb6020c0d3804b0bf61854289401d818a007400286d517ce04b414c806906aa0dcc1b586f506ca06ac45c807f017e3fdc0b98265012a0c3c1848af9004d01fe04793ec80d306cc002862d00ab1754041810b00971abc3868789009620ec3ed809b04163f348598049845626a200ec0c51ab62bd432080050c5a1b545f3812d0cce41bc02480d704da0a741018c7f003a3b0c04a8a0c8093175408581b30d5e20ec3ed820b01061d6c7e64013802601a42b280490e0e4314293929306ca1a6c1964049802601a44528015001a40d4267805500921abc00c9035002a1c343ff883b0fb60044002801b05662b0c9ce8f9f05e62bcc6bd8b1280ab0064006903500d2004c4528015099e0044002805b080602a402a8391003501a600a8019001a40d429d80050c5a04b40088069189e01fc4ac8b770f8501fe46a8ae103da2542034c01915ea01fc00c8d5b15ea07a40069035002214ec002812d002a18b45ba801301ba01a405386d304b6172c90a8ba7117601ac5d640a796ee1abc00d82b305aa3e7456440698c82158c3cd8e1503be199a009c00d003240d429d8011000a00543578ad7014e162452e81b301663c9465e806900921abc41d87db0022175400d8013273a45345794069836615c441d87db0fd62bcc1fa806902d6239a059c1e9206a004452e81b30d5e043a053d0350a760044002803b825a18b42c48a5d18d100e688f8f9e801b40d4006400fa42a1b4c264825b000a064442a8027048a029c13484c707c6132a006c019002a00ec01c856d0c820aa400783612252449489b90d7001a4a6c31983a3060e1154216404b942e26ec11584de801f0aa40078ebd0095022e3208e9f044631fc13080b2807300e401d8019002a022c16f83612252449489b8d9f21ae1df407c813f25363d3c00684c70996162452e830707c6356c0cb408b807200ec00c801501760d9403f80e10116125436a86b90242146c28391e706160c3c412823900d6098a090c4950daa1ae4997851b0a0e479c1858eab104a17445fa806b07561bec0fe86371d3e37f49c440e1818a022a05dc015003200ec01c808b1b3e0532045c00f00972974025407f8e0e18f4340404b8d5e2ce44ba8907162614348bb4049979a01fa01cc5d5003200ec01c84970ac21ae400280150d5e012c1b08365099e012436a895f041a02fc293883b0e1a1f143ff808b0c86385428d9199087622645fa839115720fcc20e80e0811700142ea8bb300de09b2024c4cf0ac21ae404581d502663d7c3db83e30a4e01243218e1501672edc483404b803200ec2b08015029a17542b0800500960b7c7c691291e16069414081e30176314a025c0390ac21ae400286af0a4e133c045883b0e1a065409987530ffe1edc1c8813f009618941b58227058607a42ef814f26fe06e42e08077820223fa025c1d504520c5a01cc4970d721b4c12d91250b9613b403b81d122b209a435c80388077005400c86b900761b5424a820d0a36080425d403b8d7215bc293803b02420d840a8836503661abc025825306220c240598201104a1aac25d81110b7e4d3c1c883e3274e0aea059ca5d036620ec3fb856f2522215409183ab03ea1d9c0f4820880971abc0d9870d0ffe0624025835510aa12ec059934f022209ac40e802700de068405f4189800a27245168b4925a22d1a0a8c6d304b6172c0a8936c82f715bc0918785269d054690a8bdc8243048475e812102f6190401d81b30d7215bc29380050d5e29740e283a310761fdc1b581e902a2034418b929b21f6046c0dd82b4830b0ff49e2417b8d721b4c12d85cb25da497c8c687cf21f6076438941218ade053401d86af036620ec3fb8a5d027e0dac0f481210096054418b8253041212ea0a8c56f02a21f9c24d8209098d)) (q (ReplayFast.packedGroup 6 0x297a041c859079214841f74015802a261a03ec1fb017d006e00d8c2680ef048c42a40198032421449540738d6a01ca03ac0990eb501a6292898880c700a41b840618de60512020c0010705006e0348061008a0104031821504fe006c0e58f8f06e1006e38381fb003501a65d5806304fe11da031c707042a30fc1414061842a0014122405b91b60d0a02cc22b1d81015629580ae809b11e462b403d879a1b441624001800a0002019c64d0b9208d42f440299152255a005cbcb092e08640784001809a37b4019804d00021c24103836d06ca3d4c0058029006e08bc11c80f6805300040648032801700cc02680011f0a00f4291862d0e120db41b080ff06e607a41ab800b143e259c0148a96809b00047a9803300ea01f2019c03302c60002019c001006607840264033809a3e140058b3f00b2016c019804d02b2000400582f100aa2c24005806100162d0457488631442042c55f90810dbe123c41c81da80c32b342828ae680b70134000844d00b200cc02680010016016c01b8b4080b714c4038822f01e5016691e804c806701347c28001009a0164026800108ae0bc491e800b1612002c0198acd168100ce840800b16822ba4019810b258d01662b880970c9e07e4913818d05463e2c0e78361045e04240d7404d80023d4c03e40118ace14b4615885507421312000c0111f0a0044000804d060a0162026c0111bda004402d82250002018c0088059009a1c2488780cf0b8a18fc2a5806107c60c5409686cf18d5016e000805900ee000402d8037002201641198709221e01342e2863f056e152a031c01100020df402c405b8f4e000402cc6d900d1012623c85690f3a086c2c74001800201dc00880010a46018a01dd0dd00910006008803b06fa0004102819280030df40268ded0001013635b804c800340d4316812d009227244ba8ac9010200046e2912d04d9012623c84d30c960e9449d8d44807700447c2807c803711dc00d4011810601dc024808300b2004401d82ea80b302941f38bcf07fd00ee01d8bef12aa016406786df104e1f54702805b14322c1457186e91f1a31bc58b80ab12c212947974083809201560058b2c809301245ff804900ee012400880cf17de090c02a8a2b1416142c36f88270faa152c1c883a50752410c1ad8aaa80ab00441938049019e01544da88e306a200ec56a895500fe0da202ac32717de090c067850b0dbe209c3ea8055120a00ec280807f8722152a02acbef0486033c28586df105e1fdc416871500fe119c9db81e900a901fe5f78243019e142c36f88270faa0c9c03f803b0a960e441d29043155501fe3d388c6809340d4005804900ea012a024c011001601f49dc89bf1442002c11b80cf06a22c2428586df104e1f540678c89009234547c688a5050225a45e58c6f15d101f681a80698016012a008c01117fe01a203ac529014201d2008d0350022018c03bc54b2122307c1ce8c4480c30ad4135404d8da640e412d85c3174d004681a8a2d00d240d4008804d0da615cc90a825b17923112026c6b322de01c42a590910b8a18fc1d6839d046631140a3804d2252120c0cf80eb03662974030818b0a0607a4087404d856a2a24026403b8a620bb415e921502b6170c1198bfa80233ddc35b854b2122171431f83ad073a0e941198167002201dc369825b0a85004629d80112252120c0cf803a80ef0ad415b804d04920d946cf8221062d01a681a806380162d02025c04b1441016e5998a930d7e4b2a02cc6c10d7e2bfa02ac0cf0ce619441b5836506c24b6c7d69090809723ec1938b4080931ba458e403392d228840838ae8803b124c404401b8c7a057c33c4019a10a45b200ac9ad020e2452009c3f31011003e3f0819a8017001400a9035145a003c00a800b272640d409e400f801640d400281b48017002c00e874d0032002c00e92350dfe001400a8013001e18b2009c00b003a1d3400e86ff002a002c89b84cf0e120014357883b0e1a1f6c3c4861306ca00cc009847b1d0248e400d86fb0a060e241dd40338032002c00e800f8baa159c01e800f033900760058ded206a002c00c8005002a0074019855d0c5900ce00a800b206a0074384836d06c2133c1b981e906ae0014357883b0e1a20d43a987890eda2a9451682b90666089c137829b00f606f44ba40298c8600a415c822705460a7403d826f037a3c4419940298f0e1e343b68753066606f4137807b1c61007681a80150baa00640058005003a03f43168fd30ace00cc007802880673f4c1b09129263603449944029800a016431680fd099e1d2c1c880290f06053c03b937e803b40d400a800b0e12006400286af009200cc89284cf0e1a1e24009801d018a1abc386878910761f6c02d81c10bae0ae445a893f07822a1200ec015000a1abc38687890026006417f80c5003a01f402d403380161c248878015000a002c81a804900321c2435782ff099e20ec38687530f12004c0318521006601fc0a7937f009601541158069054e0ae41c884a902262a2a03fc6af099e20ec3a980290136082c1c8923b092202240ba81131255018e02d8063009605fc30a88d080c7026c115801c80b7226c49583c1141100764d3801c8093175400580190ace00f40078019001640d400280150a5613dc51686af099e1c343c4804900aa08ac15c8aa10c2a2a7202ac0631389) (ReplayFast.packedGroup 6 0x10dc04983b4805300040148321064a033c04a802906420c9406786e700a23d4c7f386a10d3e1b349d780570a5e00a41908a0b00c6012c233859100520c844c48a030d62123c0828d8701121fcc3fb87d50226325c4f58f2f12590226025802906420c9406786e70a061c0c6c893b680c700a419089f280af00a4190860a80a300a4190860b00520c84510802906420c940678159017a01440148321064a033c3658615144d01460148321064a033c12e87032526012c2c8800102b235e47f381550d42282c09d8051193a119c4f9405198663a945418ca52146361a025c02906420c940678701143100a60ac809e801700040148c29077e002c5f5851b092a00f47af858b1ab607945f94029800a00a41d583a90722002c00086b9043e012c1c18b4700c6014490c812901da03ac2938f3901fe133c3c18057248e0222028c0510dea1bec03180291d7a1202028c0290ac2159c37d8063043e00040258383168e0ea4002839b0722002c28d8ebd092a089c02880ff036604da028c27d081a255c02880b90521018e0058029092a146c91781110736195c096404b80520ea40058005043e012a02bc7831455014634f91e725123204031809a8053466462d8029008a425400584950ca6146c7b78ebd0d721b9c1088005022e409c074806f03ca04cc2d480b103fa241c0eb80568053466437d90951d7a000400580f3053a099c151400b80163af44eb802900a207740008c42805300940144051801613fc0058c5b2332039c08083c50dea194c28d8ebd00a100a632185d30271002e35c80290a4e002a014c0fb1afa3af400086f50c860dcc2748029054a09dc1b340fb827a0dc407d800b873612542229219021a20740138643073635f475e86b904f60cec09a800b0da2026a09ec643073612542228d7d1d7a13a46cf9219021a38c41518215004d04e613d8134826f070c5a040638c92018a09ac6350e0a18e2096c265025a09b2099d36303c904b60028261025a0014373812fa43a027a096d09100dd046e1cc811a807308ac01c412b89260412090cbc317be135c5ed4113869a3f62087c50b21c504162868d6c820717040a940b381661332080c499034103e62b781c681b71afc06d40098cc6002207bc653060503d635785b881e7146c4a740f18c464732030c6b322a101261d18ebd08f242b4295804900c2125c6cb8dc30b69031e00289e301e22a447c480c681e30004517800507b5031e4588001064228ba017c3df0a9500ae015802f185d01ae035852f0a62241a035c52b0a5e14c40638531000a2274191806a81c30cf4040938c81bb2eec2f240db8d8a2c4a06bc8db0681034612a8396819f001451640c7800223c48c18005112502f638186cb00760004055c37315ea4d8c522409f807600040358a5a81070014037407395664b5a035c00500d6020a037c00107062252035c00500de01ac00086b514c6276c35786cb1fce1c0c3738a690d9a29440398a6d0c2a14bc525810520660cc43ec87d7147a20047cf82af05de04b45bd870c812b1b2c373870308d60f94822406f800a01ac00087a700de020c7f386e70b7a35e434f850307be474c2f385e3017a1bec32681e903da3d947d089348107020c00080948107020c035406f80d6027c000806f0002025404fc7031ece1b9c2818d790b7a1e9c0358001015602f40b8816102d6027c5dc9307178102f60008a3d13b6292c5368a51276e35fc7e540ab8dce0f8c2a5409f947a119c5364095a2022762041c00100df0c9c537406b800222b201dc03b0e020176000800520e9015e0008a3b13e100ee01d8523000a37b406880010a4201ac0978327064a2ef41be830500ae04b406785fd056201746358619026e2752035c03b0a46001490d803b0a4601aa02ec521040e1c24000837306da0afc05f83c90b0613e4063938080af081c3848057017e06b41b64057817a020a01dc005007501262958f71009100ee380803b2436000401d870114dd00ee01d8ded0e020344000812f064e0c9402e800513a604b40678057212243744bb89cd225a1d8a02ec005064a0c9c6f68001025e0df44e9403b9bda000401d800500ba04bc19389d300de0df44e7406f800a00ec000805d064e27444ea8ded025e274c2ff870101a2325c3ed882f21c60c14158406b800229ba02ec701000229bc01dc70100020c9417b83211bda03440028a09027601ac500862d025a123c64b85090fa61f743ef874309ba0edc02e846b000a2d1c6f68001145201bc3ab803b13e2020404f406f800a00043af8155012a312a01dca09091e11e401d83eb143e0e440a5405d8e1201746c8817880d7001419283210e02282409d8b471bda034400086b90a56159c1be819d12c6287c04a8b7d0b8232840bb816902de01bc0358c4b025202ac05980eb18260e4410b81b7154d03460688321064a001449540d1800224cc19380051231033e0818101139d032e11d906a812b286c04a40c9819609cc0168770818f0604737815501ea43aa048c091053d0316514834b154102ee4fa812a816704b409480ef098902c637d81c90b6102ae7788ca91b8902160638729010902a63578834814f2de437e40a580020502050c32f09f6152a04dc13512ad026646d81ba812f231c482846711e502560a78a1e811f00042f8408b901e187a044ca6b0282))) (q (q (ReplayFast.packedGroup 6 0x48c205fc011150902ee00889708167004450040af802226b2053c011137502960088a58814300445a4409f80222b2204cc0111549024e0088b38811f0044537408b80222bca044c01114e9021e0088a32810b00445354083802225d2037c011136501b600889c880d300448cd406580222c4a027c0111459010600880e6806f213c04d402f892e026a00bc07103f24dec0c58529127a005c0ab4011800a021400883230082166c008832300de01b40d8803700522274000802f143214dc1028071048229344c780dc805f0044191808300de01b40d88037225a28ac0278a2700ca26244f9806908ce021c5b5802f16d1021e356807f1ff501962c885030b8601b40d8806f006e00a40088323113a1b6403882411eee02ec06e80652576438412c895c809f0044191808314561b0c30c80870dbe043c288806d036201bc01b802900220c8c44e8a03141601c4119804f0aa1021e0088323010628ac30c806d00de06c401b912d0d5a20a44c4806916e20ef2037c7a700dd0216008832300823d4c2cd408380220c8c000802903de2272037c011064601042cd4011800201045318f770002292c0009091044e01b400886dd0a960e444ed8353020e1da4347824c8023000403681b10db2033c0389091048208cc008854b0722276c000835316ba0da2036c00100da01bc49a4011840a14dc00880dc80df0004036804114c61b6403780ce80db0104191806d0b3600a444e806f800201c40fc90911ea618fc1208167021249ac49e406d864624b2033c5550135014683c809a8037014400d4065913a27f404f89f4800f001c0e84055800e2092029c00724150136003856a807f001c1574035800e1802019c00724a900c60038646805b001c10e402b800e1aaa009d191000a004c050802a802700b40098082805b0254016402b8c96004c01583a30ada131405780b30d4a0eca016c12f002719040098001006a0104019914e802700d439b811f005a0aa401586ad07460474018806507e6004c25c856d0a621314246809b1d7a361c40440358e6e047c51682a900560e8c39b811d006201941f98013023e12e42b68531098a123404d86b3101200b41548ebd14b900ce29888be806310fc0168ebd00020aa41d180330e6e047c2b68531098a1a94246802b002609ec76483f301ca414404d803101fe2022018c041245900b6320802d08f215b446f402d80aa15b4026803f0a5600ac002847c80571e7c0158029012500ae1bc81250746463c012c06f025d004e0098025074619040b6856d099615e4352849b00561d240dd8281006900ae2b683a309961aa4320816d085e11c405f827f01ad00961d180130222048c01280f900ee009c2008435103a0f62012c123074619040b6802500a60262009c2a90746004c2958055005a42b42e3803104f2126c01585ac8027190404482a91d7a019c52e800520a2004c097402b8056049a009c56d07460aa404d85310e6e047421f84c504f2123400c801300c9019e1d1802b087e152c041401b8b8a006a029c471030901260838c6105e9010e1ca8acf03d500b602480548057174c010828101e601b40d440078226001c01586f10dee04a433d402ba746001e13580070de209b410980011995001e0338b5501be4e5c01582850116019c5cf802d174a18145cc83eb0bda1aec0148e230e321c6c3d78727265a20845ce8375000e010c0438b6e805b1aec156866f05921dfc6fa80291c4500ae12a825b0116019c06f86f90d6e1bc435a86b90dee1aec06980c90c0a2e7c5d282ad088219bc0168b8125fa42ac029802b172a2dbc21b80a7011e410420b8085014a0382016cb4b005a1ad435d866f14560ab435b86b920823be4147822b0e462cf457287d12482060c23640c981be034c12a808b00ce17b435b86bb17321a641f592fd170200b477c87190f5e4cb45ce862f01922e22069c06716a9033605291ee81172e4c033c6f104b2019c08083cb180d019e06f8067169e2e3c1f58b8b087a03342f686bb005219fc7118375000e0dec38d8b8d0e4e010c5b280878d6e1ae435d825504da4bf49df8285081e021a033c5ed01be1adc35c86bb01a64e5c045866d0ce22e843028b9707d6095413692fd00520a1403387190e361ebc393932d17360dfc02193bf10322d9a045c0d30bda1adc35a86bb0052023c03380a501161c82069c25b0d6a1aec06f8b510ce217b435b812d01a603ec04740d396a6037c5a880d30ce21ad430f8a6b101a1dfc35a86bb14560b4435c8aef0d6e1bc4080852923f60b34587828501d504b606f86f90d6a1ae428191cf02fe237c1ae40df84da1bc41b9836d01be04a4000826b04260afc12f869908a202fa094c6f10b2d045e20a8ab8822701c4080410588a611748a040e594ba010407241018d7600a435b86b500de241a07dc6bb014903ce172879081db18fc0b340eb967a25c48f785f281cf015c48340dd98be04c2067c02900b90286014806a8037006c05040bda53e16642e485e309ce1792058c6d11fb60f342e792fc813f14a48e283cd02922a3204dc09b164e1b9c0028a110002295404d8b270a7247f204dc09b000a284204dc0012311025617480ce80a319140d181650b8a037400d8050812701ac0574089875e152a031c64107fa0f1c3194057800a00a2028c8a1068d012e2b88641278a) (ReplayFast.packedGroup 6 0x172028ca2b018a0d4c1a880550175013600081ee809701ac09c404984fa190c1428957054a41ac05b80c1125241b45c88b851cee2e1a023c8011e52176a022c01f0105009e6aa804f0002009a021c065011600f47c04027811e0c847f5805c8043002401080010066002c04782d1004e0114008809f01160ba400c8043044e3fac020404385d200f41ca82f5223a1e343ed8042808b023c383848917564c3c22a815d01f1009e23d80218142000401080330d660ba400c870d0f12002c0458083011e00a4168804900b9008602280330042037c347866905d20064005808b004e0044015c54b21220e44113883c80431ba401081110d1e1a34022803305d2006400586d10b9600ac036808b05ce03b4008822b05ea1e3429f87db072212c47ed8074808b00cc00582e9007b011c045403985a2023a010c11302521464020400b8a36002c01083a90aa24b3462c80ad0b92011407b80e905b1008601081dd0015008610f800501d6002e28d80390da20f3400583a901e1002e010851b0002125401c803d023e30a470d817d001602c413640398042146c10f800500724ecc37d80ad017a033a01cc005043e002c00190510022037c01080fd0002009c386878900620334515912b010900c606f80110006009c689806d0206013a001c0c300060062013c68f00da028401c804e8043087c005851b092a15447a4922f1e8200441c8811b0dd2001400c802101be170415d87830199008628d8f4102363f4c1df8021020a04ca010c21f000a1544012401b891a0b5c0174009800618fc026801b0012000c025819f02cd006e00f801b00050026009801f000200da001cded00aa0084013835100a215c401886410012000c09b819500be004c045403780ae00da028c001011e004402a802704560d4400f800100b21e343ed878900a6015401383510042007c0088065013e03ec8f980510115014e6f6801f000202940088055004e08ac1a8805300b30b4419082f500ba03f400b40539bda004402a822b06a2007c3c7878901ea03ec02880d6806f074c02e4027809e47840204021800a009400f80010042045400b40219bda35f401b81f900b61ba48e5805500221abc01085d1004e022c0258033032a0d44377870d1e061de43ff83f30c7209bc19f805300b1009e0fc8e9c804337b46be803703f2016c49280210ba63a7401340378c8200da02dc127023a01cc07981f51249009e013828116ae18e422d87b480a3049c017817b00a1015600f806c80a315bc093807301e62ed48df404b8006022c049801f0066001485f804b06a201b2025c0090dea1ba441d87db23a247ec02e40378ae200dc0188002806f067c0ca8033000a007c00486e900da022c030835109221fac014805f0a8e017409b83f3031a207431c828105322492019c005009d00260938032800744a400f80f3000602e401181cd03ea400c028800903e2010408489248013002436b80e5103a009c02a838100c5008e0fc8040800744a400f8037006601f40e781cd03ea03f403b83f30846000c04680d502661ed4011838506fe0fa4281804b026e055c2a080e300ba074c8f090bf019202bc05983511011012e02b852900b9000e0798003013a016c173804a80ef00dc03e81cd03ea073c07980330122036406a809b016a01dc0f880ef026a0e041c383ea816b00dc75f833903ea02d4072c199008102d602a881d060e18cc301826a813700dc03e836a8123007c04e805b00a31aa408488a08067013408e8037006604bc028813108c20bea01bc27f068e0d1435393a88067047403980f30122073c0e681f5126e22840138347006e048c074819910ce4794098805d01aa18c401984e3016902460fb804080e70494096813080b3004406f81032136045c02c401f9bda007c13e864324a201ca00fc163003e004442b809f01be0284033810b0122206c3fe8f291f3d024613e80e70c8619cc3288091108d019e050846701250146093811d0135011e02781070105001e003802d9f0a00ea003c3df02020f4c02383ab0736001c24a83bf0da20d64099811b1e8203a45468027005a4712003c3d30756040462e8065027a011c1e9839b07560f7c1f08101000e046c752806700a20e3444040078026328c8318007012615dc844805d02aa143464f92d50241011e080845108aa183412d8041008e0f8407240478202114422a860d008e130c08f8119021a095462940e587be0404228845508a6039409f844f084e1bec77b414186a6020a09fc3df031d019e08d8066827b07cc080413b823606540984101a32204041d4810a8203464406f8465000a013c0b1806d0722004c1d4809f0022016440187c5083e020c0028100827300bc08d84c6826f024c2bb8064826b14f425341338a7a162a04dc559013504c62ad809a825f102404d412d8816026a094c57f0135049e0d1809a824b128c04d4123894a026a08ec5650135046e2b0809a8227157c04d4111893a026a07dc6af0f65031607d80c4821f1abc16041098ba2046a080d1cb019d03fe16982d1010d03ee0b180c281f30c8402e40eb8002310c01240e785ce1082072c4950a3e43aa008c0111681038600882da812b004404a40c58022031200ac0110029037e0088b468187004406140198022006206ec01101fd035e00882d481a7004426740c98022)) (q (ReplayFast.packedGroup 5 0x1c04c8009002a004c0018c41012a41440078001001604dc00c849307ee00dc041400f802a002c0328001009a0054009800318820024003809520a2002c09b804f001e027c069883501421f8c04c80931fd24b3c286805d178a020a007c01500260254005805101ba0d2c00780c7017e021c02a812b00b9002600a802f00123f740204009802a000c6208015000e000404a80dd005e046c069800320a21bbc3c7804f01fe00942988413027203f417a822701a1001e00a8013012a013c0048141000e000c2e5807907e6005404a804f0d66002c032801d012a001c0278001002a002c359800920d6000c2e5807925ae024c1f98065003601a408d812d22ae228401a82a51de201ac2154007802a004c04a801f20a200440048001009a025400a804f0126028404f806d00d2019c041822b00ba001c4b5800b00d601c41f6908908a2328a003c081002a0e447f78b151ffa001c5b4401f8006310400a401d826e007200bc00b002e00ea001c02d000600547bb809501d5000e04a804f00060d4c1a5808300120262001c095002a3ddc0098003013e019c050810b00160194027802101be00442e080db20a2007c41d810f0152208c3e28227008e0a8c743809900f609bc34b841b24ba123424983f30275007e04a80151eee004c001809f00ce034c00080090091000e00a80a10216013c00880df0006007a010c0151eee004406f80950c7a190c001804f0216028400fc06d020600c437480fd00ae012a00cc0150016019200bc001052d0056019801f0132005c1a980450029005e35980230dde1e3c0008039002e0ba401e82f5044e009a00ac023005600b400b86b305d2006405380211ec60052011c02b00da022c347868d0dda00b400b82e900a6024c01e8027044e0bd43c5878d0a7e20043ed8391004612c403a80cb1fb600447cf80de80570d4400b82e900b208ac00880430d1e022c01e802a8087005c041804300c21f6c045802d020e3e040494043850a010c010806480b3022c00b808300860a140108351005a1acc083805900c20ef43ed87890002435417a82d101c10166016868f05ea1e343ed80230125010e04c801f803e0102011c01705d2010a00fc0170d660d2c37586ef0f1e0ba47f58227007a0ae200ac01705d202bc00a8f8100dd005e00b801f01321acc00b801f01a60d2c7a986ef0f1e0ba40118227057203f4000802503f201c47a181e50145008e00b86b3003e034c1a588350eda3a1c137833306ae008c1b5401785d2033c630801680ab031c2338088802f1acc17480090186034c377878f002e0ba40674017800203fc8a4801680a70284026c057009a) (q (ReplayFast.packedGroup 2 0x22003c6cb000500160038003001607e46bc80050052238a003c003001e00443658703001607fc01f800703f207a400686e70a06015c46b8097118e24042cf83310fe623ec3ea807f2085004600581ff03f2015c479400f801607e4006800500522412005d1f50005002638180aa800f4644001c015002e) (ReplayFast.packedGroup 0 0x31f1200040168007000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30621 : (runProg 6 (evenMask 217) (s30621,get4 s30621 0) p30621).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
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
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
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
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [60] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 46] [60] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6475 := (m.poolC false [20, 39] [60] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h46 h54 h63 h64 h69 h79 h84 h88 h94 h96 h100 h116 h117 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s30621 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3780,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u96 Z801 96),Z5380,(R u96 Z801 96),(R u96 Z801 96)⟩,⟨(R u117 Z1903 117),Z6898,(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z2656⟩,⟨⟨Z267,Z4774,Z267,Z267⟩,⟨(R u117 Z1067 117),Z5552,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2072,(R Z7204 u88 88),Z2072,Z2072⟩,(R (R Z2930 u88 88) u116 116)⟩,⟨⟨Z452,(R (R Z4897 u63 63) u127 127),Z452,Z452⟩,⟨(R u28 Z1346 28),Z5799,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2241,(R Z7792 u116 116),Z2241,Z2241⟩,(R u126 Z3302 126)⟩,⟨⟨Z577,Z5201,Z577,Z577⟩,⟨(R u65 Z1694 65),(R Z6394 u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2429,Z3548⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3830,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z854 65),(R (R Z5407 u63 63) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1951,Z6978,Z1951,Z1951⟩,(R (R Z2692 u20 20) u36 36)⟩,⟨⟨(R Z298 u69 69),Z4804,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1127 u94 94),Z5584,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2125 121),(R Z7288 u116 116),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2956 121)⟩,⟨⟨Z483,Z4943,Z483,Z483⟩,⟨(R u28 Z1397 28),(R (R Z5831 u63 63) u127 127),(R u28 Z1397 28),(R u28 Z1397 28)⟩,(R u100 Z2273 100),Z3357⟩,⟨⟨Z632,(R (R Z5234 u63 63) u127 127),Z632,Z632⟩,⟨Z1746,Z6686,Z1746,Z1746⟩,Z2484,Z3608⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3879,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z906 84),Z5466,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u7 Z1987 7),Z7039,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 (R u117 Z2806 117) 126)⟩,⟨⟨Z334,Z4854,Z334,Z334⟩,⟨(R u71 Z1174 71),Z5744,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2177,(R Z7486 u116 116),Z2177,Z2177⟩,(R u57 Z3021 57)⟩,⟨⟨Z517,(R (R Z4978 u63 63) u127 127),Z517,Z517⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5862 u63 63) u127 127),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R Z2316 u46 46),Z3437⟩,⟨⟨Z680,Z5305,Z680,Z680⟩,⟨Z1791,Z6759,Z1791,Z1791⟩,(R u57 Z2509 57),Z3672⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4667,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u84 Z999 84),Z5497,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u71 Z2023 71),(R Z7150 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z2858⟩,⟨⟨(R Z386 u88 88),Z4874,(R Z386 u88 88),(R Z386 u88 88)⟩,⟨(R u121 Z1276 121),Z5772,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2220,(R Z7671 u116 116),Z2220,Z2220⟩,(R Z3118 u116 116)⟩,⟨⟨(R u28 Z552 28),(R (R Z5041 u63 63) u127 127),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u96 Z1580 96),Z6047,(R u96 Z1580 96),(R u96 Z1580 96)⟩,(R u126 Z2380 126),Z3498⟩,⟨⟨(R u7 Z720 7),Z5331,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1857 100),(R Z6879 u116 116),(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R Z2586 u54 54),Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3787,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z806 u79 79),Z5388,(R Z806 u79 79),(R Z806 u79 79)⟩,⟨(R u117 Z1911 117),Z6905,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R Z2660 u116 116)⟩,⟨⟨Z286,Z4781,Z286,Z286⟩,⟨Z1078,Z5563,Z1078,Z1078⟩,⟨Z2076,(R Z7236 u116 116),Z2076,Z2076⟩,(R u57 Z2940 57)⟩,⟨⟨Z467,Z4921,Z467,Z467⟩,⟨Z1378,(R (R Z5806 u63 63) u127 127),Z1378,Z1378⟩,⟨Z2246,(R Z7830 u116 116),Z2246,Z2246⟩,(R u126 (R u96 Z3306 96) 126)⟩,⟨⟨Z585,(R (R Z5207 u63 63) u127 127),Z585,Z585⟩,⟨(R u65 Z1701 65),(R Z6486 u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R Z2450 u79 79) u127 127),Z3566⟩⟩,⟨⟨⟨Z35,Z3860,Z35,Z35⟩,⟨Z871,Z5415,Z871,Z871⟩,⟨Z1957,(R Z6989 u88 88),Z1957,Z1957⟩,(R u117 Z2755 117)⟩,⟨⟨(R u7 Z309 7),Z4810,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1135 7),Z5715,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2138,Z7304,Z2138,Z2138⟩,(R u121 Z2963 121)⟩,⟨⟨Z487,Z4949,Z487,Z487⟩,⟨(R (R u28 (R Z1415 u20 20) 28) u32 32),Z5840,(R (R u28 (R Z1415 u20 20) 28) u32 32),(R (R u28 (R Z1415 u20 20) 28) u32 32)⟩,(R u100 Z2277 100),Z3380⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z5270,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R u100 Z1752 100),Z6717,(R u100 Z1752 100),(R u100 Z1752 100)⟩,Z2489,Z3613⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4045 u63 63) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z938 u20 20),Z5471,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u7 Z1995 7),Z7049,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 Z2813 126)⟩,⟨⟨(R u7 Z339 7),Z4859,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1205 u20 20),(R (R Z5752 u63 63) u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2186,(R Z7518 u88 88),Z2186,Z2186⟩,(R u57 Z3034 57)⟩,⟨⟨Z523,Z5014,Z523,Z523⟩,⟨(R Z1499 u125 125),(R (R Z5872 u63 63) u127 127),(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2321,Z3446⟩,⟨⟨Z691,(R (R Z5312 u63 63) u127 127),Z691,Z691⟩,⟨(R u100 Z1796 100),Z6789,(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R u121 Z2542 121),Z3690⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4734,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R Z5502 u63 63) u127 127),(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨(R Z2052 u36 36),Z7167,(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z2878⟩,⟨⟨(R u65 Z415 65),(R (R Z4882 u63 63) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1288,(R (R Z5778 u63 63) u127 127),Z1288,Z1288⟩,⟨Z2226,(R Z7685 u116 116),Z2226,Z2226⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u28 Z556 28),(R (R Z5046 u63 63) u127 127),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u96 Z1642 96),Z6083,(R u96 Z1642 96),(R u96 Z1642 96)⟩,(R u126 Z2388 126),Z3505⟩,⟨⟨Z758,Z5338,Z758,Z758⟩,⟨(R u100 Z1866 100),Z6885,(R u100 Z1866 100),(R u100 Z1866 100)⟩,Z2611,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3818,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z823 1),(R (R Z5396 u63 63) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1925,Z6912,Z1925,Z1925⟩,(R Z2664 u116 116)⟩,⟨⟨Z290,Z4790,Z290,Z290⟩,⟨Z1088,Z5570,Z1088,Z1088⟩,⟨(R u57 Z2089 57),Z7262,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z2945 57)⟩,⟨⟨Z473,Z4932,Z473,Z473⟩,⟨Z1385,(R (R Z5815 u63 63) u127 127),Z1385,Z1385⟩,⟨Z2254,(R Z7844 u116 116),Z2254,Z2254⟩,Z3326⟩,⟨⟨(R Z597 u92 92),Z5219,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1712,(R Z6515 u88 88),Z1712,Z1712⟩,Z2454,Z3581⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3866,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z892 84),Z5428,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1973,Z7017,Z1973,Z1973⟩,(R u117 Z2764 117)⟩,⟨⟨(R u7 Z316 7),Z4819,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1143 7),Z5730,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2159 u46 46),Z7367,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z491,Z4963,Z491,Z491⟩,⟨Z1461,Z5845,Z1461,Z1461⟩,(R u100 Z2283 100),Z3386⟩,⟨⟨Z652,Z5278,Z652,Z652⟩,⟨Z1756,Z6725,Z1756,Z1756⟩,Z2500,Z3644⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4311 u63 63) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z943,(R (R Z5480 u63 63) u127 127),Z943,Z943⟩,⟨(R u71 Z2010 71),Z7092,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z2825⟩,⟨⟨(R u7 Z343 7),Z4863,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1239 57),Z5758,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2194,Z7601,Z2194,Z2194⟩,(R u121 Z3058 121)⟩,⟨⟨(R Z541 u79 79),Z5019,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u62 Z1518 62),Z6010,(R u62 Z1518 62),(R u62 Z1518 62)⟩,Z2334,Z3454⟩,⟨⟨(R Z703 u94 94),Z5318,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1817,(R Z6795 u88 88),Z1817,Z1817⟩,(R u121 (R u117 Z2550 117) 121),Z3696⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z4743,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨Z1044,Z5537,Z1044,Z1044⟩,⟨(R u100 Z2057 100),(R Z7172 u116 116),(R u100 Z2057 100),(R u100 Z2057 100)⟩,Z2897⟩,⟨⟨(R u65 Z424 65),Z4887,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 Z1300 28),(R (R Z5787 u63 63) u127 127),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2233,(R Z7723 u88 88),Z2233,Z2233⟩,(R u126 Z3200 126)⟩,⟨⟨(R u28 Z563 28),Z5054,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u96 (R (R Z1656 u88 88) u94 94) 96),(R Z6095 u116 116),(R u96 (R (R Z1656 u88 88) u94 94) 96),(R u96 (R (R Z1656 u88 88) u94 94) 96)⟩,(R u126 Z2394 126),Z3521⟩,⟨⟨(R Z779 u32 32),Z5371,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R (R u100 Z1870 100) u116 116),Z6889,(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,Z2620,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3825,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z847 65),(R (R Z5402 u63 63) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6955,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z2671⟩,⟨⟨(R Z294 u69 69),Z4796,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1108,(R (R Z5576 u63 63) u127 127),Z1108,Z1108⟩,⟨(R u121 Z2117 121),(R Z7270 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z2949 121)⟩,⟨⟨Z479,Z4937,Z479,Z479⟩,⟨(R Z1389 u92 92),Z5825,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2269,Z7850,Z2269,Z2269⟩,Z3351⟩,⟨⟨Z615,Z5229,Z615,Z615⟩,⟨(R u100 Z1739 100),(R Z6646 u116 116),(R u100 Z1739 100),(R u100 Z1739 100)⟩,Z2472,Z3586⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3875,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z902 84),Z5461,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1977,(R Z7032 u116 116),Z1977,Z1977⟩,(R (R u117 Z2770 117) u125 125)⟩,⟨⟨(R u71 Z322 71),Z4849,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1167 71),Z5738,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2166,(R Z7395 u116 116),Z2166,Z2166⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z500,Z4973,Z500,Z500⟩,⟨Z1484,(R (R Z5852 u63 63) u127 127),Z1484,Z1484⟩,(R u100 Z2288 100),Z3425⟩,⟨⟨(R Z675 u46 46),(R (R Z5291 u63 63) u127 127),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R Z1787 u36 36),Z6743,(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2504,Z3651⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4541,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z950 84),Z5492,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u71 Z2018 71),(R Z7124 u88 88),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R Z2851 u53 53) u63 63)⟩,⟨⟨(R u71 Z364 71),Z4868,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1268 121),(R (R Z5767 u63 63) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2210,(R Z7639 u88 88),Z2210,Z2210⟩,Z3071⟩,⟨⟨Z546,Z5027,Z546,Z546⟩,⟨(R Z1574 u32 32),Z6030,(R Z1574 u32 32),(R Z1574 u32 32)⟩,(R Z2345 u125 125),Z3471⟩,⟨⟨(R u7 Z713 7),Z5325,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1849 100),(R Z6861 u116 116),(R u100 Z1849 100),(R u100 Z1849 100)⟩,(R Z2581 u54 54),Z3712⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4748,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1054,Z5542,Z1054,Z1054⟩,⟨(R u100 Z2067 100),Z7198,(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R Z2925 u116 116)⟩,⟨⟨(R u65 Z431 65),Z4892,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5794,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2237,(R (R Z7728 u88 88) u116 116),Z2237,Z2237⟩,(R u126 Z3205 126)⟩,⟨⟨Z568,Z5194,Z568,Z568⟩,⟨(R u1 Z1666 1),(R Z6162 u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R Z2425 u63 63),Z3534⟩,⟨⟨(R u96 Z796 96),Z5375,(R u96 Z796 96),(R u96 Z796 96)⟩,⟨Z1898,Z6894,Z1898,Z1898⟩,Z2637,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3782,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z802,(R (R Z5381 u63 63) u127 127),Z802,Z802⟩,⟨(R u117 Z1905 117),(R Z6899 u116 116),(R u117 Z1905 117),(R u117 Z1905 117)⟩,Z2657⟩,⟨⟨Z268,Z4775,Z268,Z268⟩,⟨(R Z1070 u69 69),Z5556,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u100 Z2073 100),Z7223,(R u100 Z2073 100),(R u100 Z2073 100)⟩,(R u57 Z2933 57)⟩,⟨⟨Z453,Z4901,Z453,Z453⟩,⟨(R u28 Z1347 28),Z5800,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2242,(R Z7794 u116 116),Z2242,Z2242⟩,(R u126 (R u96 Z3303 96) 126)⟩,⟨⟨Z579,Z5202,Z579,Z579⟩,⟨(R u65 Z1695 65),(R Z6395 u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2432,Z3550⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3833,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z856 65),Z5409,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1954,Z6979,Z1954,Z1954⟩,(R u117 Z2748 117)⟩,⟨⟨(R u7 Z304 7),Z4806,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1128 u88 88) u94 94),(R (R Z5585 u63 63) u127 127),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨(R u121 Z2126 121),Z7289,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z2957 121)⟩,⟨⟨Z484,Z4945,Z484,Z484⟩,⟨(R u28 Z1398 28),Z5835,(R u28 Z1398 28),(R u28 Z1398 28)⟩,Z2274,Z3359⟩,⟨⟨Z635,Z5266,Z635,Z635⟩,⟨(R u100 Z1749 100),Z6691,(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2485,Z3609⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3881,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z908,Z5467,Z908,Z908⟩,⟨(R u7 Z1990 7),(R Z7042 u88 88),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 (R u117 Z2807 117) 126)⟩,⟨⟨(R u7 Z335 7),Z4856,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1175 71),Z5745,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2180,Z7508,Z2180,Z2180⟩,(R u57 Z3022 57)⟩,⟨⟨Z518,Z5007,Z518,Z518⟩,⟨(R (R Z1496 u94 94) u125 125),Z5866,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R Z2318 u46 46),Z3439⟩,⟨⟨Z682,(R (R Z5306 u63 63) u127 127),Z682,Z682⟩,⟨(R u100 Z1792 100),Z6760,(R u100 Z1792 100),(R u100 Z1792 100)⟩,(R u121 Z2535 121),Z3675⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z4689 u63 63) u127 127),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R (R (R u84 Z1017 84) u88 88) u92 92),(R (R Z5498 u63 63) u127 127),(R (R (R u84 Z1017 84) u88 88) u92 92),(R (R (R u84 Z1017 84) u88 88) u92 92)⟩,⟨Z2024,Z7158,Z2024,Z2024⟩,(R u117 Z2863 117)⟩,⟨⟨Z387,(R (R Z4875 u63 63) u127 127),Z387,Z387⟩,⟨(R u121 Z1277 121),(R (R Z5773 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2221,(R Z7680 u116 116),Z2221,Z2221⟩,(R (R Z3119 u92 92) u116 116)⟩,⟨⟨Z553,Z5042,Z553,Z553⟩,⟨(R u96 Z1581 96),Z6051,(R u96 Z1581 96),(R u96 Z1581 96)⟩,(R u126 Z2382 126),Z3500⟩,⟨⟨(R u7 Z722 7),Z5333,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1859 100),(R Z6881 u116 116),(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R Z2607 u116 116),Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3793,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z811,(R (R Z5389 u63 63) u127 127),Z811,Z811⟩,⟨(R u117 Z1914 117),(R Z6906 u88 88),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R Z2661 u116 116)⟩,⟨⟨Z287,Z4782,Z287,Z287⟩,⟨Z1079,Z5564,Z1079,Z1079⟩,⟨Z2080,(R Z7244 u88 88),Z2080,Z2080⟩,(R u57 Z2942 57)⟩,⟨⟨Z469,Z4927,Z469,Z469⟩,⟨Z1379,Z5809,Z1379,Z1379⟩,⟨Z2248,Z7831,Z2248,Z2248⟩,Z3318⟩,⟨⟨(R Z593 u92 92),Z5212,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u65 Z1703 65),(R Z6506 u88 88),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R Z2451 u79 79) u127 127),Z3568⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3861,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z882,(R (R Z5416 u63 63) u127 127),Z882,Z882⟩,⟨Z1963,(R (R Z6990 u88 88) u116 116),Z1963,Z1963⟩,(R u117 Z2757 117)⟩,⟨⟨(R u7 Z310 7),Z4811,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1137 7),(R (R Z5716 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2145,Z7328,Z2145,Z2145⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z488,Z4950,Z488,Z488⟩,⟨(R (R u28 (R Z1419 u20 20) 28) u32 32),Z5841,(R (R u28 (R Z1419 u20 20) 28) u32 32),(R (R u28 (R Z1419 u20 20) 28) u32 32)⟩,(R u100 Z2279 100),Z3382⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z5274,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R u100 Z1753 100),Z6719,(R u100 Z1753 100),(R u100 Z1753 100)⟩,Z2493,Z3620⟩⟩,⟨⟨⟨Z87,(R (R Z4047 u63 63) u127 127),Z87,Z87⟩,⟨(R Z940 u20 20),(R (R Z5472 u63 63) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1996 7),(R Z7051 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 Z2815 126)⟩,⟨⟨(R u7 Z340 7),Z4860,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1207 u20 20) u32 32),Z5754,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2187,(R Z7519 u88 88),Z2187,Z2187⟩,(R u121 Z3046 121)⟩,⟨⟨Z529,Z5015,Z529,Z529⟩,⟨(R u62 Z1507 62),(R Z5947 u116 116),(R u62 Z1507 62),(R u62 Z1507 62)⟩,Z2323,Z3447⟩,⟨⟨(R Z699 u94 94),Z5313,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u100 Z1797 100),Z6790,(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R u121 (R u117 Z2544 117) 121),Z3691⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z4735,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R (R (R (R u84 Z1021 84) u88 88) u92 92) u116 116),Z5506,(R (R (R (R u84 Z1021 84) u88 88) u92 92) u116 116),(R (R (R (R u84 Z1021 84) u88 88) u92 92) u116 116)⟩,⟨(R Z2053 u36 36),(R Z7168 u116 116),(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z2884⟩,⟨⟨(R u65 Z418 65),Z4883,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 Z1290 28),Z5781,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2228,(R Z7687 u116 116),Z2228,Z2228⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u28 Z558 28),Z5048,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u96 (R (R (R Z1653 u88 88) u92 92) u94 94) 96),Z6087,(R u96 (R (R (R Z1653 u88 88) u92 92) u94 94) 96),(R u96 (R (R (R Z1653 u88 88) u92 92) u94 94) 96)⟩,(R u126 Z2390 126),Z3506⟩,⟨⟨Z762,(R (R Z5339 u63 63) u127 127),Z762,Z762⟩,⟨(R (R u100 Z1867 100) u116 116),Z6886,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,(R Z2612 u116 116),Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3822,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z840 65),Z5398,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1928,(R Z6915 u116 116),Z1928,Z1928⟩,Z2665⟩,⟨⟨Z291,Z4792,Z291,Z291⟩,⟨Z1090,(R (R Z5571 u63 63) u127 127),Z1090,Z1090⟩,⟨(R u57 Z2095 57),(R Z7263 u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z2946 57)⟩,⟨⟨Z476,Z4934,Z476,Z476⟩,⟨Z1386,(R (R Z5816 u63 63) u127 127),Z1386,Z1386⟩,⟨Z2255,Z7845,Z2255,Z2255⟩,Z3328⟩,⟨⟨(R Z598 u92 92),Z5220,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1720,(R (R Z6526 u88 88) u116 116),Z1720,Z1720⟩,Z2459,Z3582⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3868,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z894 84),Z5429,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1974,(R Z7020 u116 116),Z1974,Z1974⟩,(R (R u117 Z2766 117) u125 125)⟩,⟨⟨(R u7 Z317 7),Z4820,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1146 7),(R (R Z5731 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2160,(R Z7375 u116 116),Z2160,Z2160⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨Z492,Z4964,Z492,Z492⟩,⟨Z1469,(R (R Z5846 u63 63) u127 127),Z1469,Z1469⟩,Z2284,Z3388⟩,⟨⟨Z654,Z5283,Z654,Z654⟩,⟨Z1758,Z6726,Z1758,Z1758⟩,Z2501,Z3645⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4329,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z945 84),Z5485,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u71 Z2012 71),Z7114,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R Z2848 u53 53)⟩,⟨⟨(R u7 Z344 7),Z4865,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1242 57),Z5759,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2196,Z7627,Z2196,Z2196⟩,(R u121 Z3059 121)⟩,⟨⟨Z543,(R (R Z5020 u63 63) u127 127),Z543,Z543⟩,⟨(R u62 Z1519 62),Z6014,(R u62 Z1519 62),(R u62 Z1519 62)⟩,Z2336,Z3456⟩,⟨⟨(R Z704 u94 94),Z5321,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u100 Z1845 100),(R Z6818 u88 88),(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R u121 (R u117 Z2551 117) 121),Z3707⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4744,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1046 u53 53),Z5539,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z2058,Z7179,Z2058,Z2058⟩,(R (R Z2899 u54 54) u64 64)⟩,⟨⟨(R u65 Z427 65),(R (R Z4888 u63 63) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 Z1302 28),(R (R Z5788 u63 63) u127 127),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2234,(R Z7724 u88 88),Z2234,Z2234⟩,(R u126 Z3201 126)⟩,⟨⟨Z564,(R (R Z5055 u63 63) u127 127),Z564,Z564⟩,⟨(R u96 (R (R (R Z1658 u88 88) u92 92) u94 94) 96),Z6115,(R u96 (R (R (R Z1658 u88 88) u92 92) u94 94) 96),(R u96 (R (R (R Z1658 u88 88) u92 92) u94 94) 96)⟩,Z2396,Z3524⟩,⟨⟨(R Z782 u32 32),(R (R Z5372 u63 63) u127 127),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1871,(R Z6890 u88 88),Z1871,Z1871⟩,Z2623,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3827,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z849 65),Z5403,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6956,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z2677⟩,⟨⟨(R Z295 u69 69),Z4797,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R Z1123 u88 88) u94 94),Z5578,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u121 Z2119 121),Z7278,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z2951 121)⟩,⟨⟨Z480,Z4938,Z480,Z480⟩,⟨(R Z1390 u92 92),Z5826,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u100 Z2270 100),(R Z7851 u116 116),(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3352⟩,⟨⟨Z621,Z5230,Z621,Z621⟩,⟨(R u100 Z1740 100),Z6654,(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R (R Z2475 u46 46) u64 64),Z3589⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3876,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z903 84),Z5462,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u7 Z1981 7),(R Z7034 u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R u117 Z2771 117) u125 125)⟩,⟨⟨(R u71 Z329 71),Z4850,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1169 71),Z5740,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2167,(R Z7466 u116 116),Z2167,Z2167⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z503,Z4974,Z503,Z503⟩,⟨Z1485,(R (R Z5856 u63 63) u127 127),Z1485,Z1485⟩,Z2291,Z3427⟩,⟨⟨(R Z677 u46 46),Z5296,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R Z1788 u36 36),Z6744,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2505,Z3661⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4587 u63 63) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z952 84),(R (R Z5493 u63 63) u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u71 Z2019 71),(R Z7125 u88 88),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u117 Z2852 117)⟩,⟨⟨(R u71 Z365 71),Z4869,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1270 121),Z5768,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2212,(R Z7640 u88 88),Z2212,Z2212⟩,(R u28 Z3081 28)⟩,⟨⟨Z548,(R (R Z5028 u63 63) u127 127),Z548,Z548⟩,⟨(R (R Z1576 u32 32) u63 63),Z6031,(R (R Z1576 u32 32) u63 63),(R (R Z1576 u32 32) u63 63)⟩,(R Z2346 u125 125),Z3472⟩,⟨⟨(R u7 Z714 7),(R (R Z5326 u63 63) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1851 100),Z6865,(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R Z2582 u54 54),Z3713⟩⟩,⟨⟨⟨Z247,Z4749,Z247,Z247⟩,⟨(R u117 Z1056 117),Z5544,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u100 Z2068 100),Z7199,(R u100 Z2068 100),(R u100 Z2068 100)⟩,(R (R Z2926 u88 88) u116 116)⟩,⟨⟨Z436,(R (R Z4893 u63 63) u127 127),Z436,Z436⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R Z5795 u63 63) u127 127),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2238,(R Z7729 u88 88),Z2238,Z2238⟩,(R u126 Z3207 126)⟩,⟨⟨Z573,Z5197,Z573,Z573⟩,⟨(R u1 Z1672 1),(R Z6163 u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2426 u63 63),Z3545⟩,⟨⟨(R u96 Z798 96),Z5376,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1899,Z6895,Z1899,Z1899⟩,Z2651,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3783,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u96 Z803 96),Z5383,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1908,Z6900,Z1908,Z1908⟩,Z2658⟩,⟨⟨Z269,Z4777,Z269,Z269⟩,⟨Z1076,Z5557,Z1076,Z1076⟩,⟨(R u100 Z2074 100),(R Z7225 u116 116),(R u100 Z2074 100),(R u100 Z2074 100)⟩,(R u57 Z2938 57)⟩,⟨⟨Z456,(R (R Z4902 u63 63) u127 127),Z456,Z456⟩,⟨(R u28 Z1349 28),(R (R Z5801 u63 63) u127 127),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2243,Z7812,Z2243,Z2243⟩,(R u126 Z3304 126)⟩,⟨⟨Z581,Z5205,Z581,Z581⟩,⟨(R u65 Z1698 65),Z6431,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2438,Z3551⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3854,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z859,Z5410,Z859,Z859⟩,⟨Z1955,(R Z6980 u116 116),Z1955,Z1955⟩,(R u117 Z2749 117)⟩,⟨⟨(R u7 Z305 7),Z4807,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1129,(R (R Z5586 u63 63) u127 127),Z1129,Z1129⟩,⟨(R u121 Z2128 121),(R Z7290 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z2961 121)⟩,⟨⟨Z485,Z4946,Z485,Z485⟩,⟨(R u28 Z1404 28),(R (R Z5836 u63 63) u127 127),(R u28 Z1404 28),(R u28 Z1404 28)⟩,Z2275,Z3372⟩,⟨⟨Z644,(R (R Z5267 u63 63) u127 127),Z644,Z644⟩,⟨(R u100 Z1750 100),(R Z6710 u116 116),(R u100 Z1750 100),(R u100 Z1750 100)⟩,Z2486,Z3610⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4021,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z915,Z5468,Z915,Z915⟩,⟨(R u7 Z1992 7),Z7044,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 Z2809 126)⟩,⟨⟨(R u7 Z337 7),Z4857,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1203 u20 20) u32 32),(R (R Z5746 u63 63) u127 127),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2183,Z7509,Z2183,Z2183⟩,(R u57 Z3032 57)⟩,⟨⟨Z519,(R (R Z5011 u63 63) u127 127),Z519,Z519⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5867 u63 63) u127 127),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R Z2319 u46 46),Z3443⟩,⟨⟨Z683,Z5310,Z683,Z683⟩,⟨(R u100 Z1793 100),Z6761,(R u100 Z1793 100),(R u100 Z1793 100)⟩,(R u121 (R u117 Z2538 117) 121),Z3677⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z4707 u63 63) u127 127),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R (R (R (R u84 Z1018 84) u88 88) u92 92) u116 116),Z5500,(R (R (R (R u84 Z1018 84) u88 88) u92 92) u116 116),(R (R (R (R u84 Z1018 84) u88 88) u92 92) u116 116)⟩,⟨Z2030,Z7163,Z2030,Z2030⟩,(R u117 Z2864 117)⟩,⟨⟨(R u1 Z389 1),Z4880,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1279 121),Z5776,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2222,Z7682,Z2222,Z2222⟩,(R Z3120 u92 92)⟩,⟨⟨(R u28 Z554 28),Z5044,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u96 Z1584 96),(R Z6058 u88 88),(R u96 Z1584 96),(R u96 Z1584 96)⟩,(R u126 Z2384 126),Z3501⟩,⟨⟨(R u7 Z723 7),Z5335,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1862 100),Z6882,(R u100 Z1862 100),(R u100 Z1862 100)⟩,(R Z2608 u116 116),Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3795,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z814 1),Z5394,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1919 u69 69),Z6909,(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R Z2662 u116 116)⟩,⟨⟨Z288,(R (R Z4783 u63 63) u127 127),Z288,Z288⟩,⟨Z1082,(R (R Z5565 u63 63) u127 127),Z1082,Z1082⟩,⟨Z2083,(R (R Z7246 u88 88) u116 116),Z2083,Z2083⟩,(R u57 Z2943 57)⟩,⟨⟨Z470,Z4930,Z470,Z470⟩,⟨Z1381,(R (R Z5810 u63 63) u127 127),Z1381,Z1381⟩,⟨Z2249,Z7837,Z2249,Z2249⟩,Z3319⟩,⟨⟨(R Z595 u92 92),Z5213,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u65 Z1704 65),(R Z6510 u88 88),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z2452 u79 79) u127 127),Z3569⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3862,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z883,(R (R Z5417 u63 63) u127 127),Z883,Z883⟩,⟨Z1971,(R Z7007 u116 116),Z1971,Z1971⟩,(R u117 Z2758 117)⟩,⟨⟨(R u7 Z314 7),(R (R Z4812 u63 63) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1139 7),Z5723,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2151,Z7339,Z2151,Z2151⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z489,(R (R Z4951 u63 63) u127 127),Z489,Z489⟩,⟨(R (R u28 (R Z1420 u20 20) 28) u32 32),(R (R Z5842 u63 63) u127 127),(R (R u28 (R Z1420 u20 20) 28) u32 32),(R (R u28 (R Z1420 u20 20) 28) u32 32)⟩,Z2281,Z3384⟩,⟨⟨(R Z650 u69 69),Z5275,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u100 Z1754 100),(R Z6720 u88 88),(R u100 Z1754 100),(R u100 Z1754 100)⟩,Z2495,Z3633⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4309 u63 63) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z941 u20 20),Z5474,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u7 Z1997 7),Z7052,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 Z2816 126)⟩,⟨⟨(R u7 Z341 7),Z4861,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1208 u20 20) u32 32),Z5755,(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨Z2188,(R (R Z7520 u88 88) u116 116),Z2188,Z2188⟩,(R u121 Z3047 121)⟩,⟨⟨Z535,Z5016,Z535,Z535⟩,⟨(R u62 Z1509 62),Z5955,(R u62 Z1509 62),(R u62 Z1509 62)⟩,Z2330,Z3451⟩,⟨⟨(R Z701 u94 94),Z5316,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u100 Z1799 100),(R Z6791 u116 116),(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u121 Z2547 121),Z3692⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4737,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R (R (R (R u84 Z1022 84) u88 88) u92 92) u116 116),(R (R Z5507 u63 63) u127 127),(R (R (R (R u84 Z1022 84) u88 88) u92 92) u116 116),(R (R (R (R u84 Z1022 84) u88 88) u92 92) u116 116)⟩,⟨(R Z2055 u36 36),Z7169,(R Z2055 u36 36),(R Z2055 u36 36)⟩,Z2885⟩,⟨⟨(R u65 Z421 65),Z4884,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u28 Z1291 28),(R (R Z5782 u63 63) u127 127),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2230,(R (R Z7703 u88 88) u116 116),Z2230,Z2230⟩,(R u62 Z3183 62)⟩,⟨⟨(R u28 Z560 28),Z5049,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u96 (R (R (R Z1654 u88 88) u92 92) u94 94) 96),Z6091,(R u96 (R (R (R Z1654 u88 88) u92 92) u94 94) 96),(R u96 (R (R (R Z1654 u88 88) u92 92) u94 94) 96)⟩,(R u126 Z2391 126),Z3517⟩,⟨⟨Z771,Z5366,Z771,Z771⟩,⟨(R (R u100 Z1868 100) u116 116),Z6887,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,Z2613,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3823,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z843 65),Z5400,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1931,Z6920,Z1931,Z1931⟩,Z2667⟩,⟨⟨Z292,Z4793,Z292,Z292⟩,⟨(R Z1101 u54 54),Z5572,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u121 Z2112 121),Z7266,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 Z2947 57)⟩,⟨⟨Z477,Z4935,Z477,Z477⟩,⟨Z1387,Z5818,Z1387,Z1387⟩,⟨Z2258,(R Z7846 u116 116),Z2258,Z2258⟩,Z3335⟩,⟨⟨Z599,(R (R Z5221 u63 63) u127 127),Z599,Z599⟩,⟨Z1729,(R Z6622 u116 116),Z1729,Z1729⟩,Z2461,Z3583⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3873,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z897,(R (R Z5430 u63 63) u127 127),Z897,Z897⟩,⟨Z1975,(R Z7029 u116 116),Z1975,Z1975⟩,(R (R u117 Z2767 117) u125 125)⟩,⟨⟨(R u71 Z319 71),Z4824,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1148 7),Z5736,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2161 u46 46),Z7392,(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z493,(R (R Z4965 u63 63) u127 127),Z493,Z493⟩,⟨Z1470,Z5850,Z1470,Z1470⟩,(R u100 Z2285 100),Z3390⟩,⟨⟨Z655,(R (R Z5284 u63 63) u127 127),Z655,Z655⟩,⟨Z1763,Z6731,Z1763,Z1763⟩,Z2502,Z3647⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4359,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z947 84),(R (R Z5487 u63 63) u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u71 Z2013 71),Z7115,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R Z2849 u53 53) u63 63)⟩,⟨⟨(R u71 Z361 71),Z4866,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1248 57),(R (R Z5760 u63 63) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2198,(R Z7628 u116 116),Z2198,Z2198⟩,(R u121 Z3060 121)⟩,⟨⟨(R Z544 u79 79),Z5022,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u62 Z1520 62),(R Z6022 u116 116),(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R Z2342 u125 125),Z3458⟩,⟨⟨(R u7 Z707 7),Z5322,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1846 100),Z6857,(R u100 Z1846 100),(R u100 Z1846 100)⟩,Z2560,Z3708⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4745,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1049 u53 53),Z5540,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u100 Z2061 100),Z7185,(R u100 Z2061 100),(R u100 Z2061 100)⟩,(R (R Z2900 u54 54) u64 64)⟩,⟨⟨(R u65 Z428 65),Z4889,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1313,Z5791,Z1313,Z1313⟩,⟨Z2235,(R (R Z7725 u88 88) u116 116),Z2235,Z2235⟩,(R u126 Z3202 126)⟩,⟨⟨(R u28 Z565 28),(R (R Z5056 u63 63) u127 127),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1659,Z6154,Z1659,Z1659⟩,Z2401,Z3528⟩,⟨⟨(R Z783 u32 32),Z5373,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R Z1894 u53 53),Z6892,(R Z1894 u53 53),(R Z1894 u53 53)⟩,Z2632,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3828,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z851 65),Z5405,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6957 u116 116),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R (R Z2689 u20 20) u36 36)⟩,⟨⟨(R Z296 u69 69),(R (R Z4798 u63 63) u127 127),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R Z1124 u88 88) u94 94),Z5579,(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R u121 Z2121 121),(R Z7285 u116 116),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z2952 121)⟩,⟨⟨Z481,Z4941,Z481,Z481⟩,⟨(R Z1391 u92 92),(R (R Z5827 u63 63) u127 127),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2271,(R Z7852 u116 116),Z2271,Z2271⟩,Z3353⟩,⟨⟨Z625,Z5232,Z625,Z625⟩,⟨(R u100 Z1741 100),(R Z6666 u116 116),(R u100 Z1741 100),(R u100 Z1741 100)⟩,(R (R Z2477 u46 46) u64 64),Z3595⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3877,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z904 84),(R (R Z5463 u63 63) u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u7 Z1984 7),(R Z7036 u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 (R u117 Z2800 117) 126)⟩,⟨⟨(R u71 Z332 71),Z4852,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1171 71),Z5741,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2171,Z7483,Z2171,Z2171⟩,Z3018⟩,⟨⟨Z514,Z4976,Z514,Z514⟩,⟨Z1487,Z5860,Z1487,Z1487⟩,Z2295,Z3428⟩,⟨⟨(R Z678 u46 46),(R (R Z5297 u63 63) u127 127),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R Z1789 u36 36),Z6749,(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z2506,Z3663⟩⟩,⟨⟨⟨Z141,(R (R Z4619 u63 63) u127 127),Z141,Z141⟩,⟨Z961,Z5494,Z961,Z961⟩,⟨(R u71 Z2021 71),(R (R Z7126 u88 88) u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u117 Z2854 117)⟩,⟨⟨(R u71 Z367 71),Z4871,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1271 121),Z5769,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2213,(R (R Z7641 u88 88) u116 116),Z2213,Z2213⟩,(R u28 Z3091 28)⟩,⟨⟨(R u28 Z549 28),Z5031,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R (R Z1578 u32 32) u63 63),Z6041,(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,(R Z2347 u125 125),Z3473⟩,⟨⟨(R u7 Z716 7),Z5329,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1853 100),Z6869,(R u100 Z1853 100),(R u100 Z1853 100)⟩,Z2584,Z3715⟩⟩,⟨⟨⟨Z261,(R (R Z4750 u63 63) u127 127),Z261,Z261⟩,⟨(R u117 Z1058 117),Z5549,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u100 Z2069 100),(R Z7200 u116 116),(R u100 Z2069 100),(R u100 Z2069 100)⟩,(R (R Z2927 u88 88) u116 116)⟩,⟨⟨Z440,Z4895,Z440,Z440⟩,⟨(R (R Z1340 u92 92) u94 94),Z5796,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2239,(R (R Z7730 u88 88) u116 116),Z2239,Z2239⟩,(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩,⟨⟨Z574,Z5198,Z574,Z574⟩,⟨(R u65 Z1689 65),(R Z6227 u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2427 u63 63),Z3546⟩,⟨⟨Z799,Z5377,Z799,Z799⟩,⟨(R u117 Z1900 117),Z6896,(R u117 Z1900 117),(R u117 Z1900 117)⟩,Z2652,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3784,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u96 Z804 96),Z5387,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u117 Z1909 117),Z6903,(R u117 Z1909 117),(R u117 Z1909 117)⟩,Z2659⟩,⟨⟨Z270,Z4778,Z270,Z270⟩,⟨Z1077,(R (R Z5558 u63 63) u127 127),Z1077,Z1077⟩,⟨(R u100 Z2075 100),(R Z7227 u88 88),(R u100 Z2075 100),(R u100 Z2075 100)⟩,(R u57 Z2939 57)⟩,⟨⟨Z459,(R (R Z4903 u63 63) u127 127),Z459,Z459⟩,⟨Z1358,Z5802,Z1358,Z1358⟩,⟨Z2245,Z7827,Z2245,Z2245⟩,(R u126 (R u96 Z3305 96) 126)⟩,⟨⟨Z583,Z5206,Z583,Z583⟩,⟨(R u65 Z1700 65),Z6475,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2449 u79 79),Z3563⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3859,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z864,(R (R Z5411 u63 63) u127 127),Z864,Z864⟩,⟨Z1956,(R Z6988 u88 88),Z1956,Z1956⟩,(R u117 Z2751 117)⟩,⟨⟨(R u7 Z306 7),Z4808,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1132 7),Z5710,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2131,Z7291,Z2131,Z2131⟩,(R u121 Z2962 121)⟩,⟨⟨Z486,Z4947,Z486,Z486⟩,⟨(R u28 Z1410 28),(R (R Z5837 u63 63) u127 127),(R u28 Z1410 28),(R u28 Z1410 28)⟩,(R u100 Z2276 100),Z3373⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z5268,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R u100 Z1751 100),Z6713,(R u100 Z1751 100),(R u100 Z1751 100)⟩,Z2487,Z3611⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4023,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z917,Z5470,Z917,Z917⟩,⟨(R u7 Z1993 7),Z7046,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 Z2812 126)⟩,⟨⟨(R u7 Z338 7),(R (R Z4858 u63 63) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1204 u20 20) u32 32),Z5750,(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨Z2185,(R Z7510 u116 116),Z2185,Z2185⟩,(R u57 Z3033 57)⟩,⟨⟨Z522,Z5012,Z522,Z522⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5868 u63 63) u127 127),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R Z2320 u46 46),Z3445⟩,⟨⟨Z689,(R (R Z5311 u63 63) u127 127),Z689,Z689⟩,⟨(R u100 Z1794 100),(R Z6762 u116 116),(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R u121 Z2541 121),Z3689⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R (R Z4730 u63 63) u127 127),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R (R (R u84 Z1019 84) u88 88) u116 116),Z5501,(R (R (R u84 Z1019 84) u88 88) u116 116),(R (R (R u84 Z1019 84) u88 88) u116 116)⟩,⟨Z2044,(R Z7165 u116 116),Z2044,Z2044⟩,(R Z2876 u127 127)⟩,⟨⟨(R u1 Z398 1),Z4881,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1280 121),Z5777,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2224,(R Z7683 u116 116),Z2224,Z2224⟩,(R (R Z3123 u92 92) u116 116)⟩,⟨⟨Z555,Z5045,Z555,Z555⟩,⟨(R (R Z1605 u79 79) u127 127),Z6082,(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,(R u126 Z2386 126),Z3503⟩,⟨⟨(R u7 Z725 7),Z5337,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R u100 Z1865 100) u116 116),Z6884,(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,(R Z2610 u116 116),Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3799,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z817 1),Z5395,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1924,Z6911,Z1924,Z1924⟩,(R Z2663 u116 116)⟩,⟨⟨Z289,Z4789,Z289,Z289⟩,⟨Z1087,Z5569,Z1087,Z1087⟩,⟨(R u57 Z2086 57),Z7261,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z2944 57)⟩,⟨⟨Z472,Z4931,Z472,Z472⟩,⟨Z1384,Z5814,Z1384,Z1384⟩,⟨Z2252,Z7843,Z2252,Z2252⟩,Z3322⟩,⟨⟨(R Z596 u92 92),Z5214,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1706,(R Z6514 u88 88),Z1706,Z1706⟩,(R (R Z2453 u79 79) u127 127),Z3570⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3863,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z891 84),Z5424,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1972,(R Z7014 u116 116),Z1972,Z1972⟩,(R u117 Z2761 117)⟩,⟨⟨(R u7 Z315 7),Z4818,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1141 7),(R (R Z5724 u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2157 u46 46),(R Z7349 u88 88),(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z490,Z4952,Z490,Z490⟩,⟨Z1447,Z5844,Z1447,Z1447⟩,(R u100 Z2282 100),Z3385⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R (R Z5276 u63 63) u127 127),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1755,Z6723,Z1755,Z1755⟩,Z2498,Z3642⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4310 u63 63) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z942 u20 20),Z5479,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u71 Z2007 71),Z7078,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u126 Z2818 126)⟩,⟨⟨(R u7 Z342 7),Z4862,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1235,Z5756,Z1235,Z1235⟩,⟨Z2189,(R Z7576 u116 116),Z2189,Z2189⟩,(R u121 Z3048 121)⟩,⟨⟨(R Z540 u79 79),Z5018,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u62 Z1510 62),(R Z5986 u88 88),(R u62 Z1510 62),(R u62 Z1510 62)⟩,Z2332,Z3452⟩,⟨⟨(R Z702 u94 94),Z5317,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1805,Z6794,Z1805,Z1805⟩,(R u121 Z2548 121),Z3694⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z4741,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨Z1023,(R (R Z5508 u63 63) u127 127),Z1023,Z1023⟩,⟨(R Z2056 u36 36),Z7171,(R Z2056 u36 36),(R Z2056 u36 36)⟩,Z2888⟩,⟨⟨(R u65 Z422 65),Z4886,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 Z1299 28),Z5786,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2232,(R Z7717 u88 88),Z2232,Z2232⟩,(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64)⟩,⟨⟨(R u28 Z562 28),(R (R Z5050 u63 63) u127 127),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u96 (R (R Z1655 u92 92) u94 94) 96),(R Z6094 u116 116),(R u96 (R (R Z1655 u92 92) u94 94) 96),(R u96 (R (R Z1655 u92 92) u94 94) 96)⟩,(R u126 Z2393 126),Z3519⟩,⟨⟨Z773,Z5370,Z773,Z773⟩,⟨(R (R u100 Z1869 100) u116 116),Z6888,(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,Z2619,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3824,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z845 65),Z5401,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1937,Z6928,Z1937,Z1937⟩,Z2668⟩,⟨⟨Z293,Z4794,Z293,Z293⟩,⟨(R Z1102 u54 54),Z5575,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u121 Z2115 121),Z7267,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u57 Z2948 57)⟩,⟨⟨Z478,(R (R Z4936 u63 63) u127 127),Z478,Z478⟩,⟨(R Z1388 u92 92),(R (R Z5822 u63 63) u127 127),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2261,(R Z7849 u116 116),Z2261,Z2261⟩,Z3337⟩,⟨⟨Z609,Z5228,Z609,Z609⟩,⟨(R Z1735 u36 36),Z6634,(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2463,Z3585⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3874,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z901 84),Z5459,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1976,Z7031,Z1976,Z1976⟩,(R (R u117 Z2769 117) u125 125)⟩,⟨⟨(R u71 Z321 71),(R (R Z4825 u63 63) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1149 7),(R (R Z5737 u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2162 u46 46),(R Z7393 u116 116),(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z499,Z4972,Z499,Z499⟩,⟨Z1472,(R (R Z5851 u63 63) u127 127),Z1472,Z1472⟩,(R u100 Z2286 100),Z3422⟩,⟨⟨Z660,Z5290,Z660,Z660⟩,⟨Z1765,Z6733,Z1765,Z1765⟩,Z2503,Z3649⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4366 u63 63) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z948 84),Z5491,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u71 Z2016 71),(R Z7116 u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R Z2850 u63 63)⟩,⟨⟨(R u71 Z362 71),(R (R Z4867 u63 63) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1265 121),Z5766,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2207,(R Z7630 u116 116),Z2207,Z2207⟩,(R Z3069 u127 127)⟩,⟨⟨(R Z545 u79 79),Z5024,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1553,Z6029,Z1553,Z1553⟩,(R Z2344 u125 125),Z3469⟩,⟨⟨(R u7 Z710 7),Z5324,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1848 100),Z6858,(R u100 Z1848 100),(R u100 Z1848 100)⟩,Z2576,Z3710⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4746,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u117 Z1053 117),(R (R Z5541 u63 63) u127 127),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u100 Z2062 100),(R Z7186 u116 116),(R u100 Z2062 100),(R u100 Z2062 100)⟩,(R (R Z2904 u54 54) u64 64)⟩,⟨⟨(R u65 Z430 65),Z4891,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1322,Z5793,Z1322,Z1322⟩,⟨Z2236,(R Z7727 u88 88),Z2236,Z2236⟩,(R u126 Z3204 126)⟩,⟨⟨(R u28 Z566 28),Z5193,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u1 Z1663 1),Z6155,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2402,Z3531⟩,⟨⟨Z795,Z5374,Z795,Z795⟩,⟨(R Z1897 u53 53),Z6893,(R Z1897 u53 53),(R Z1897 u53 53)⟩,Z2635,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3829,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z853 65),Z5406,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z6969 u116 116),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R (R Z2691 u20 20) u36 36)⟩,⟨⟨(R Z297 u69 69),Z4803,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R Z1126 u88 88) u94 94),(R (R Z5580 u63 63) u127 127),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R u121 Z2123 121),Z7287,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2955 121)⟩,⟨⟨Z482,Z4942,Z482,Z482⟩,⟨(R Z1392 u92 92),Z5830,(R Z1392 u92 92),(R Z1392 u92 92)⟩,Z2272,Z3355⟩,⟨⟨Z631,Z5233,Z631,Z631⟩,⟨Z1743,(R Z6682 u116 116),Z1743,Z1743⟩,(R (R Z2480 u46 46) u64 64),Z3606⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3878,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z905 84),Z5464,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u7 Z1986 7),Z7038,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 (R u117 Z2803 117) 126)⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u79 79),Z4853,(R (R u71 (R Z333 u69 69) 71) u79 79),(R (R u71 (R Z333 u69 69) 71) u79 79)⟩,⟨(R u71 Z1172 71),(R (R Z5742 u63 63) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2175,(R Z7484 u116 116),Z2175,Z2175⟩,(R u57 Z3020 57)⟩,⟨⟨Z515,Z4977,Z515,Z515⟩,⟨Z1490,(R (R Z5861 u63 63) u127 127),Z1490,Z1490⟩,Z2310,Z3430⟩,⟨⟨Z679,(R (R Z5302 u63 63) u127 127),Z679,Z679⟩,⟨(R Z1790 u36 36),Z6757,(R Z1790 u36 36),(R Z1790 u36 36)⟩,Z2507,Z3670⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4645 u63 63) u127 127),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z969,Z5496,Z969,Z969⟩,⟨(R u71 Z2022 71),Z7141,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u117 Z2855 117)⟩,⟨⟨(R u71 Z369 71),Z4873,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1274 121),Z5771,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2216,(R Z7658 u116 116),Z2216,Z2216⟩,(R Z3092 u64 64)⟩,⟨⟨Z551,Z5033,Z551,Z551⟩,⟨(R Z1579 u63 63),Z6043,(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R u126 Z2377 126),Z3475⟩,⟨⟨(R u7 Z719 7),Z5330,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1855 100),Z6878,(R u100 Z1855 100),(R u100 Z1855 100)⟩,(R Z2585 u54 54),Z3716⟩⟩,⟨⟨⟨Z264,Z4768,Z264,Z264⟩,⟨(R u117 Z1064 117),(R (R Z5550 u63 63) u127 127),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2071,Z7203,Z2071,Z2071⟩,(R (R Z2929 u88 88) u116 116)⟩,⟨⟨Z447,Z4896,Z447,Z447⟩,⟨Z1341,Z5797,Z1341,Z1341⟩,⟨Z2240,(R Z7780 u116 116),Z2240,Z2240⟩,(R u126 Z3301 126)⟩,⟨⟨Z576,Z5199,Z576,Z576⟩,⟨(R u65 Z1692 65),Z6383,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2428,Z3547⟩,⟨⟨(R u96 Z800 96),Z5379,(R u96 Z800 96),(R u96 Z800 96)⟩,⟨Z1902,Z6897,Z1902,Z1902⟩,Z2655,Z3778⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30621 ok30621)
