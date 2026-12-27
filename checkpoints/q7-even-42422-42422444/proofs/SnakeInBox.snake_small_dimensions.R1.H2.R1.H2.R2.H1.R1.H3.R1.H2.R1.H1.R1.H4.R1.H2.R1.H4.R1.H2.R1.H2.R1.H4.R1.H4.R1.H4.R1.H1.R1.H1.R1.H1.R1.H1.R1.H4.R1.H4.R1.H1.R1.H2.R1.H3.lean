import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1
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
private def s25522 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1053962166686400523) (lf 155653) (lf 155653)) (node (lf 270365) (lf 8634103163766457532500) (lf 270365) (lf 270365)) (node (lf 7449862223) (lf 1071975469308297248) (lf 7449862223) (lf 7449862223)) (lf 3162391)) (node (node (lf 614411) (lf 1053928081825628188) (lf 614411) (lf 614411)) (node (lf 57727649128487) (lf 8560009900915381501960) (lf 57727649128487) (lf 57727649128487)) (node (lf 122060489244826) (lf 1044931877553078320) (lf 122060489244826) (lf 122060489244826)) (lf 3342673)) (node (node (lf 14027202705) (lf 94566053478444) (lf 14027202705) (lf 14027202705)) (node (lf 1387172460461703188) (lf 6272613637970259607564) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 135805726941383) (lf 1071984269159415912) (lf 135805726941383) (lf 135805726941383)) (lf 83571943604235)) (node (node (lf 119307817394327) (lf 12483739768) (lf 119307817394327) (lf 119307817394327)) (node (lf 40136939708425) (lf 8560009908611962896406) (lf 40136939708425) (lf 40136939708425)) (lf 974947) (lf 12482674699))) (node (node (node (lf 1335431) (lf 7379400274593406222360) (lf 1335431) (lf 1335431)) (node (lf 2886000675) (lf 1035953266674679908) (lf 2886000675) (lf 2886000675)) (node (lf 12396576851988690042896) (lf 936849888569327652) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3522845)) (node (node (lf 112710479126669) (lf 918820093944234012) (lf 112710479126669) (lf 112710479126669)) (node (lf 129204361715875) (lf 6494019600652427411464) (lf 129204361715875) (lf 129204361715875)) (node (lf 23623090256) (lf 936857586492899398) (lf 23623090256) (lf 23623090256)) (lf 3318163)) (node (node (lf 7748434236364146507923) (lf 8634058105779951190060) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 102816351084699) (lf 1071975467966119948) (lf 102816351084699) (lf 102816351084699)) (lf 66527500738601) (lf 900803497418096664)) (node (node (lf 1269787) (lf 1035937877941076040) (lf 1269787) (lf 1269787)) (node (lf 128107132035209) (lf 8560181045397803286550) (lf 128107132035209) (lf 128107132035209)) (lf 958549) (lf 9060679732))) (node (node (node (lf 2483200005) (lf 100065759658008) (lf 2483200005) (lf 2483200005)) (node (lf 55528357404707) (lf 5534689829625983565832) (lf 55528357404707) (lf 55528357404707)) (node (lf 14698569875) (lf 891813892429758502) (lf 14698569875) (lf 14698569875)) (lf 3309873)) (node (node (lf 1433745) (lf 94563771711528) (lf 1433745) (lf 1433745)) (node (lf 97318390292645) (lf 1071957875511640072) (lf 97318390292645) (lf 97318390292645)) (node (lf 15504007363) (lf 909835981346619460) (lf 15504007363) (lf 15504007363)) (lf 3359083)) (node (node (lf 86321931657349) (lf 128655343566900) (lf 86321931657349) (lf 86321931657349)) (node (lf 15235375299) (lf 7453205263087864905748) (lf 15235375299) (lf 15235375299)) (lf 1630361895557480490) (lf 85771235524636)) (node (node (lf 8043618171440365453450) (lf 1035947773545726042) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 120410416439491) (lf 828752502127362080) (lf 120410416439491) (lf 120410416439491)) (lf 7986864223) (lf 12483354744))) (node (node (node (lf 1237127) (lf 8412697165899917639704) (lf 1237127) (lf 1237127)) (node (lf 125355869642884) (lf 7674521149379438624776) (lf 125355869642884) (lf 125355869642884)) (node (lf 119311307448473) (lf 999917875672891430) (lf 119311307448473) (lf 119311307448473)) (lf 3227973)) (node (node (lf 5435957261) (lf 1026930672914726952) (lf 5435957261) (lf 5435957261)) (node (lf 3288703017) (lf 972891877848776712) (lf 3288703017) (lf 3288703017)) (node (lf 1892455) (lf 8560226107782356140102) (lf 1892455) (lf 1892455)) (lf 3506553)) (node (node (lf 100615985504407) (lf 119852807929908) (lf 100615985504407) (lf 100615985504407)) (node (lf 56630151028807) (lf 891794094777991188) (lf 56630151028807) (lf 56630151028807)) (lf 131407411994831) (lf 9060122664)) (node (node (lf 87971467575444) (lf 1026930674257133640) (lf 87971467575444) (lf 87971467575444)) (node (lf 1495239061920055308) (lf 891813892027105312) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 3178765) (lf 1026937269984591883)))) (node (node (node (node (lf 286731) (lf 119856096542810) (lf 286731) (lf 286731)) (node (lf 88521357631641) (lf 1053958869091172436) (lf 88521357631641) (lf 88521357631641)) (node (lf 16040730831) (lf 828753601907441700) (lf 16040730831) (lf 16040730831)) (lf 3293463)) (node (node (lf 1663115) (lf 1026920781068402716) (lf 1663115) (lf 1663115)) (node (lf 57727112224777) (lf 7305649318299359805448) (lf 57727112224777) (lf 57727112224777)) (node (lf 1826911) (lf 972891880533131312) (lf 1826911) (lf 1826911)) (lf 3473749)) (node (node (lf 1812111379) (lf 918836590108311596) (lf 1812111379) (lf 1812111379)) (node (lf 100617327796375) (lf 101164465553420) (lf 100617327796375) (lf 100617327796375)) (lf 8781695141208057757862) (lf 12214919179)) (node (node (lf 88520954912905) (lf 981901279213862996) (lf 88520954912905) (lf 88520954912905)) (node (lf 57729796874309) (lf 101165136642070) (lf 57729796874309) (lf 57729796874309)) (lf 811059) (lf 112159514787892))) (node (node (node (lf 1597579) (lf 83566373699608) (lf 1597579) (lf 1597579)) (node (lf 11208532131) (lf 936825696159399948) (lf 11208532131) (lf 11208532131)) (node (lf 114912724066449) (lf 1071957877390688292) (lf 114912724066449) (lf 114912724066449)) (lf 3260711)) (node (node (lf 112711552835717) (lf 954848890963263516) (lf 112711552835717) (lf 112711552835717)) (node (lf 8633859947400709554314) (lf 7305703361494888349704) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 23622975520) (lf 1071965575314260038) (lf 23622975520) (lf 23622975520)) (lf 3490145)) (node (node (lf 29139004497941) (lf 1053936878858616876) (lf 29139004497941) (lf 29139004497941)) (node (lf 102816283967642) (lf 972859992816402452) (lf 102816283967642) (lf 102816283967642)) (lf 13282196222757233557544) (lf 83571944112152)) (node (node (lf 1270064574753816586) (lf 112162669264972) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 1044949476249747592) (lf 6272613645666841002010) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 8121147495) (lf 12214919288))) (node (node (node (lf 10000343173) (lf 7822320290746845429784) (lf 10000343173) (lf 10000343173)) (node (lf 55528894308389) (lf 828743704423596040) (lf 55528894308389) (lf 55528894308389)) (node (lf 12544308434414017740820) (lf 999900283486847014) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3473717)) (node (node (lf 1695883) (lf 119852807651368) (lf 1695883) (lf 1695883)) (node (lf 96768634470564) (lf 118756383162376) (lf 96768634470564) (lf 96768634470564)) (node (lf 8634112179769926238370) (lf 1044943972181000260) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3162479)) (node (node (lf 702645114753925252) (lf 109959216431156) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 46734412161093) (lf 8560009907512451268628) (lf 46734412161093) (lf 46734412161093)) (lf 129207851638955) (lf 954848891969896476)) (node (node (lf 18143888236557) (lf 125356808798308) (lf 18143888236557) (lf 18143888236557)) (node (lf 8634004080183119200394) (lf 747685503637438496) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 3195139) (lf 954873081225707592))) (node (node (node (lf 79790579942186610048679940) (lf 1053925883742339096) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 100617059360931) (lf 972862191034384392) (lf 100617059360931) (lf 100617059360931)) (node (lf 119311240331416) (lf 118759605223466) (lf 119311240331416) (lf 119311240331416)) (lf 3227975)) (node (node (lf 3288604689) (lf 981896874993221672) (lf 3288604689) (lf 3288604689)) (node (lf 11879686289) (lf 1044953869933412360) (lf 11879686289) (lf 11879686289)) (node (lf 56631493189671) (lf 8781650087062056714310) (lf 56631493189671) (lf 56631493189671)) (lf 3375485)) (node (node (lf 819738705199775878) (lf 1026940568519524404) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 98530627489893313900199942) (lf 7674737328758622568468) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16040927441) (lf 112159514787880)) (node (node (lf 10805829787) (lf 954875279242330188) (lf 10805829787) (lf 10805829787)) (node (lf 114362968260748) (lf 999900283084193824) (lf 114362968260748) (lf 114362968260748)) (lf 3293453) (lf 1053958868151468043)))) (node (node (node (node (lf 548899) (lf 126451891093515) (lf 548899) (lf 548899)) (node (lf 88521290514584) (lf 1053967664244621398) (lf 88521290514584) (lf 88521290514584)) (node (lf 14966972615) (lf 828755800930730020) (lf 14966972615) (lf 14966972615)) (lf 3195163)) (node (node (lf 80999653353768227677749252) (lf 918836589034569756) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1342096881098178570) (lf 6494001586253917896712) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 6376087639) (lf 108863999754308) (lf 6376087639) (lf 6376087639)) (lf 3408215)) (node (node (lf 10134659219) (lf 102266125090860) (lf 10134659219) (lf 10134659219)) (node (lf 1107986675685277846) (lf 118759604977676) (lf 1107986675685277846) (lf 1107986675685277846)) (lf 1908841) (lf 9060679691)) (node (node (lf 119307280490633) (lf 119858982223962) (lf 119307280490633) (lf 119307280490633)) (node (lf 119311039013063) (lf 1044936278686892054) (lf 119311039013063) (lf 119311039013063)) (lf 2023635) (lf 119855827861556))) (node (node (node (lf 7158066364012550996100) (lf 774702706844860440) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11476983971) (lf 5903588682303826657288) (lf 11476983971) (lf 11476983971)) (node (lf 1728595) (lf 1071975469576732708) (lf 1728595) (lf 1728595)) (lf 3260715)) (node (node (lf 7527046280383705464964) (lf 85769960734748) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941055131685) (lf 8191147077034557440008) (lf 26941055131685) (lf 26941055131685)) (node (lf 6778806339) (lf 999913478834339920) (lf 6778806339) (lf 6778806339)) (lf 3424613)) (node (node (lf 46732801187861) (lf 126456051843124) (lf 46732801187861) (lf 46732801187861)) (node (lf 1597507) (lf 972862191839690772) (lf 1597507) (lf 1597507)) (lf 15638241481) (lf 1035911486239457304)) (node (node (lf 120407060603027) (lf 1035944475010842708) (lf 120407060603027) (lf 120407060603027)) (node (lf 99739700883462732043010058) (lf 828753601236353050) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 7986798679) (lf 116560715481099))) (node (node (node (lf 11074183301) (lf 918817892639277080) (lf 11074183301) (lf 11074183301)) (node (lf 88255274378863047984037892) (lf 972858892499451912) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 118761551708308) (lf 936839987327434790) (lf 118761551708308) (lf 118761551708308)) (lf 3375425)) (node (node (lf 1433759) (lf 119858981978152) (lf 1433759) (lf 1433759)) (node (lf 11879702699) (lf 7453376393276635529224) (lf 11879702699) (lf 11879702699)) (node (lf 13134604255219359170596) (lf 1071971067906097220) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3359091)) (node (node (lf 954848892909928580) (lf 1035940071326974004) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 55530505150469) (lf 8191102047635353419796) (lf 55530505150469) (lf 55530505150469)) (lf 129207784521898) (lf 1026906486276390940)) (node (node (lf 1279039888305635340) (lf 918844283200045128) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1679437) (lf 8560036935707285307424) (lf 1679437) (lf 1679437)) (lf 3350935) (lf 1053952273028038728))) (node (node (node (lf 684626317392527492) (lf 7822194192156302082076) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1035923583015338118) (lf 6493974564656153624584) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1558297154224275530) (lf 999917875941326890) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3162443)) (node (node (lf 10805715085) (lf 116556286296104) (lf 10805715085) (lf 10805715085)) (node (lf 3557187603) (lf 6272559594774731063308) (lf 3557187603) (lf 3557187603)) (node (lf 108203214782563847118798886) (lf 1071975472126869578) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3473789)) (node (node (lf 13745439023113) (lf 1053967664244621364) (lf 13745439023113) (lf 13745439023113)) (node (lf 927851487757353094) (lf 8781541973183208931348) (lf 927851487757353094) (lf 927851487757353094)) (lf 16040730801) (lf 125353386082344)) (node (node (lf 14966579355) (lf 1035940072535146572) (lf 14966579355) (lf 14966579355)) (node (lf 5436465223) (lf 1044923081460056096) (lf 5436465223) (lf 5436465223)) (lf 3244303) (lf 119855827861590)))) (node (node (node (node (lf 1204357) (lf 128650914381835) (lf 1204357) (lf 1204357)) (node (lf 1335331) (lf 8634103167064992415834) (lf 1335331) (lf 1335331)) (node (lf 1712209) (lf 972874287541518372) (lf 1712209) (lf 1712209)) (lf 3391773)) (node (node (lf 86321394720901) (lf 102265051349020) (lf 86321394720901) (lf 86321394720901)) (node (lf 129204361732267) (lf 7674593206973476683784) (lf 129204361732267) (lf 129204361732267)) (node (lf 14967062686) (lf 122058139484228) (lf 14967062686) (lf 14967062686)) (lf 3391835)) (node (node (lf 10403111059) (lf 8412670155297269645356) (lf 10403111059) (lf 10403111059)) (node (lf 1515702) (lf 7674737324360576057356) (lf 1515702) (lf 1515702)) (lf 66527500755017) (lf 83571943833624)) (node (node (lf 6789122479188201341064) (lf 954873084648259656) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 119310502125705) (lf 118757322686486) (lf 119310502125705) (lf 119310502125705)) (lf 1728691) (lf 126452897726516))) (node (node (node (lf 4630585349) (lf 1035911484024455192) (lf 4630585349) (lf 4630585349)) (node (lf 15235113123) (lf 7674476113383164837896) (lf 15235113123) (lf 15235113123)) (node (lf 14698586323) (lf 972874287675736102) (lf 14698586323) (lf 14698586323)) (lf 3457325)) (node (node (lf 1216014781417340934) (lf 8634103132980131954716) (lf 1216014781417340934) (lf 1216014781417340934)) (node (lf 1351106279510458404) (lf 936849886690279432) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 15772459235) (lf 127557845844072) (lf 15772459235) (lf 15772459235)) (lf 3457383)) (node (node (lf 83418980840616371656237060) (lf 112162668904500) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 13624729795) (lf 6272613642368306118676) (lf 13624729795) (lf 13624729795)) (lf 61030076604459) (lf 83571944390680)) (node (node (lf 120409073901723) (lf 125356808634454) (lf 120409073901723) (lf 120409073901723)) (node (lf 129206509478091) (lf 891797393312874522) (lf 129206509478091) (lf 129206509478091)) (lf 1693419988264583272) (lf 125356808953956))) (node (node (node (lf 188423) (lf 8486457120597125791768) (lf 188423) (lf 188423)) (node (lf 125355869642914) (lf 5903633718300100444168) (lf 125355869642914) (lf 125355869642914)) (node (lf 52232641372183) (lf 8560181054193896308774) (lf 52232641372183) (lf 52232641372183)) (lf 3522881)) (node (node (lf 1187857) (lf 125356808634408) (lf 1187857) (lf 1187857)) (node (lf 16040452267) (lf 8560181037701221892104) (lf 16040452267) (lf 16040452267)) (node (lf 15571132642) (lf 1071978764487606340) (lf 15571132642) (lf 15571132642)) (lf 3375481)) (node (node (lf 10256777027746147745798) (lf 1026937269984591924) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 97926681115941660810297348) (lf 118759605043220) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1648378493627318350) (lf 1053928084040663068)) (node (node (lf 88521223397517) (lf 1026930672914841672) (lf 88521223397517) (lf 88521223397517)) (node (lf 44535388872717) (lf 7305703374689027883040) (lf 44535388872717) (lf 44535388872717)) (lf 3227913) (lf 112158239719431))) (node (node (node (lf 900803498022609030) (lf 954848888547082268) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 26940786663461) (lf 7453205256490795139080) (lf 26940786663461) (lf 26940786663461)) (node (lf 122610245066907) (lf 936849889374634032) (lf 122610245066907) (lf 122610245066907)) (lf 3490125)) (node (node (lf 11879456905) (lf 1035953265466703912) (lf 11879456905) (lf 11879456905)) (node (lf 12550824099) (lf 8781316788803793485836) (lf 12550824099) (lf 12550824099)) (node (lf 135805324288199) (lf 1044953874765250640) (lf 135805324288199) (lf 135805324288199)) (lf 3383707)) (node (node (lf 84122774184073) (lf 128650914381876) (lf 84122774184073) (lf 84122774184073)) (node (lf 1035941177349128326) (lf 828750302432985110) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1712305) (lf 9060679720)) (node (node (lf 2214830105) (lf 116556286312532) (lf 2214830105) (lf 2214830105)) (node (lf 6375989323) (lf 8560181050895361425440) (lf 6375989323) (lf 6375989323)) (lf 3178773) (lf 128651921014870))))) (node (node (node (node (node (lf 286725) (lf 119854821228551) (lf 286725) (lf 286725)) (node (lf 2214797329) (lf 1026937271326900308) (lf 2214797329) (lf 2214797329)) (node (lf 14027448523) (lf 8560289137286418513952) (lf 14027448523) (lf 14027448523)) (lf 3211543)) (node (node (lf 1155211) (lf 85769960456220) (lf 1155211) (lf 1155211)) (node (lf 57727112241161) (lf 6125057697579801018376) (lf 57727112241161) (lf 57727112241161)) (node (lf 122060489179290) (lf 7453376415266868084784) (lf 122060489179290) (lf 122060489179290)) (lf 3375445)) (node (node (lf 7674638256168252833928) (lf 981884785868357676) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11363716796102272647188) (lf 828750301761896460) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 135805726941351) (lf 85770966892555)) (node (node (lf 101715094462601) (lf 109963377573960) (lf 101715094462601) (lf 101715094462601)) (node (lf 57729796874311) (lf 8191093041535610290198) (lf 57729796874311) (lf 57729796874311)) (lf 974931) (lf 12483387444))) (node (node (node (lf 1597575) (lf 7822122132363240767512) (lf 1597575) (lf 1597575)) (node (lf 3422871587) (lf 1053967665184194660) (lf 3422871587) (lf 3422871587)) (node (lf 14027448525) (lf 118759605174308) (lf 14027448525) (lf 14027448525)) (lf 3227941)) (node (node (lf 112711552868493) (lf 8412670146501176623132) (lf 112711552868493) (lf 112711552868493)) (node (lf 129205167055019) (lf 7305676339897124077576) (lf 129205167055019) (lf 129205167055019)) (node (lf 23623090208) (lf 118760544862278) (lf 23623090208) (lf 23623090208)) (lf 3375457)) (node (node (lf 1220629) (lf 981879284820557868) (lf 1220629) (lf 1220629)) (node (lf 12550815914) (lf 5903633724897170210836) (lf 12550815914) (lf 12550815914)) (lf 57731139051561) (lf 918817896196046872)) (node (node (lf 1270030489893355530) (lf 1053952276450590792) (lf 1270030489893355530) (lf 1270030489893355530)) (node (lf 128107668906121) (lf 972891878788300822) (lf 128107668906121) (lf 128107668906121)) (lf 958517) (lf 8053489675))) (node (node (node (lf 4630683653) (lf 1053944577587494936) (lf 4630683653) (lf 4630683653)) (node (lf 55528894275619) (lf 5903624711100845686792) (lf 55528894275619) (lf 55528894275619)) (node (lf 1744981) (lf 909828290939273254) (lf 1744981) (lf 1744981)) (lf 3375413)) (node (node (lf 1695889) (lf 1053936877918584872) (lf 1695889) (lf 1695889)) (node (lf 97318390292621) (lf 891787497708224520) (lf 97318390292621) (lf 97318390292621)) (node (lf 15504007331) (lf 936857579513495620) (lf 15504007331) (lf 15504007331)) (lf 3391851)) (node (node (lf 117108525703317) (lf 12483231796) (lf 117108525703317) (lf 117108525703317)) (node (lf 1017928978064261315) (lf 7674566191972782178324) (lf 1017928978064261315) (lf 1017928978064261315)) (lf 13355938164155175485482) (lf 100066028216348)) (node (node (lf 8043618172539877081226) (lf 1053962172055240794) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 129207314800843) (lf 8191093047033168429088) (lf 129207314800843) (lf 129207314800843)) (lf 909407) (lf 12483231755))) (node (node (node (lf 1368199) (lf 981868289704280088) (lf 1368199) (lf 1368199)) (node (lf 1324080283297005574) (lf 972859992011096072) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 14564360392) (lf 1044953871946678310) (lf 14564360392) (lf 14564360392)) (lf 3342661)) (node (node (lf 2214731785) (lf 1035937872303685672) (lf 2214731785) (lf 2214731785)) (node (lf 3288702993) (lf 8191291192222633558024) (lf 3288702993) (lf 3288702993)) (node (lf 61029942616135) (lf 999917877820375110) (lf 61029942616135) (lf 61029942616135)) (lf 3539321)) (node (node (lf 100615985488019) (lf 125351037157428) (lf 100615985488019) (lf 100615985488019)) (node (lf 56630687899719) (lf 936830091722784788) (lf 56630687899719) (lf 56630687899719)) (lf 131407411994799) (lf 9328558120)) (node (node (lf 87971467575436) (lf 1035937873511891016) (lf 87971467575436) (lf 87971467575436)) (node (lf 114912724082829) (lf 909828290536620064) (lf 114912724082829) (lf 114912724082829)) (lf 3195149) (lf 1026937272601968724)))) (node (node (node (node (lf 548875) (lf 125352379449355) (lf 548875) (lf 548875)) (node (lf 88521223381137) (lf 1026940568519524438) (lf 88521223381137) (lf 88521223381137)) (node (lf 13893198023) (lf 7305658340891777351716) (lf 13893198023) (lf 13893198023)) (lf 3326231)) (node (node (lf 1155085) (lf 1053942378832674844) (lf 1155085) (lf 1155085)) (node (lf 57727649128457) (lf 972867688592605192) (lf 57727649128457) (lf 57727649128457)) (node (lf 6376087639) (lf 999917876343980080) (lf 6376087639) (lf 6376087639)) (lf 3490133)) (node (node (lf 3422724115) (lf 102266124812332) (lf 3422724115) (lf 3422724115)) (node (lf 135801968320663) (lf 891813890684928012) (lf 135801968320663) (lf 135801968320663)) (lf 9076843046387410583718) (lf 116557292929035)) (node (node (lf 101715631349909) (lf 1053958873251922004) (lf 101715631349909) (lf 101715631349909)) (node (lf 44535120437257) (lf 891813891356016662) (lf 44535120437257) (lf 44535120437257)) (lf 679987) (lf 116557292929076))) (node (node (node (lf 1335443) (lf 900803493189976088) (lf 1335443) (lf 1335443)) (node (lf 11476967587) (lf 101166210785318) (lf 11476967587) (lf 11476967587)) (node (lf 14027432081) (lf 7674737337554715590692) (lf 14027432081) (lf 14027432081)) (lf 3309863)) (node (node (lf 112711552966797) (lf 981870486714236956) (lf 112711552966797) (lf 112711552966797)) (node (lf 8633913990596238000266) (lf 7453277314084833198088) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1859683) (lf 936859785516154954) (lf 1859683) (lf 1859683)) (lf 3514795)) (node (node (lf 46731190542357) (lf 109963377180724) (lf 46731190542357) (lf 46731190542357)) (node (lf 102816283967642) (lf 6272586620770541846548) (lf 102816283967642) (lf 102816283967642)) (lf 15638257893) (lf 981868290710913048)) (node (node (lf 102815008792731) (lf 116560715497556) (lf 102815008792731) (lf 102815008792731)) (node (lf 1044953874766045320) (lf 828750302701420570) (lf 1044953874766045320) (lf 1044953874766045320)) (lf 8121147479) (lf 12214796299))) (node (node (node (lf 11074084997) (lf 8043681219631762702360) (lf 11074084997) (lf 11074084997)) (node (lf 55528894341157) (lf 666607516205088776) (lf 55528894341157) (lf 55528894341157)) (node (lf 1531287650685190164) (lf 1044936279760633894) (lf 1531287650685190164) (lf 1531287650685190164)) (lf 3506485)) (node (node (lf 1302663) (lf 128649974415400) (lf 1302663) (lf 1302663)) (node (lf 96768634470540) (lf 999873890375729160) (lf 96768634470540) (lf 96768634470540)) (node (lf 1876069) (lf 1071965570347876420) (lf 1876069) (lf 1876069)) (lf 3285391)) (node (node (lf 7822122132367603810436) (lf 112155958018100) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 55530505183301) (lf 8781370836397368541204) (lf 55530505183301) (lf 55530505183301)) (lf 130857656139978) (lf 954848892238331932)) (node (node (lf 15944730714125) (lf 1053968769125007462) (lf 15944730714125) (lf 15944730714125)) (node (lf 8634058124478226456714) (lf 7305658338692754096160) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 3227907) (lf 109960223178824))) (node (node (node (lf 79791760533807327459983364) (lf 85765396955164) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127005875298467) (lf 6051252706886319079432) (lf 127005875298467) (lf 127005875298467)) (node (lf 1794139) (lf 999900283755282474) (lf 1794139) (lf 1794139)) (lf 3260743)) (node (node (lf 5436088337) (lf 112158239719464) (lf 5436088337) (lf 5436088337)) (node (lf 97318457409680) (lf 1071975467697684488) (lf 97318457409680) (lf 97318457409680)) (node (lf 65428391780423) (lf 8781695123058330501190) (lf 65428391780423) (lf 65428391780423)) (lf 3391869)) (node (node (lf 819742003801809030) (lf 1035947767908483124) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 98531217785703672605851654) (lf 972886381095862292) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16040927409) (lf 116557561364520)) (node (node (lf 10805829783) (lf 112158239801420) (lf 10805829783) (lf 10805829783)) (node (lf 13758972044) (lf 1071957877122252832) (lf 13758972044) (lf 13758972044)) (lf 3326221) (lf 1053958870366240852)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126453166309478) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88521290514576) (lf 125352379449430) (lf 88521290514576) (lf 88521290514576)) (node (lf 16040714439) (lf 828759099465662500) (lf 16040714439) (lf 16040714439)) (lf 3244315)) (node (node (lf 81000833945388945089052676) (lf 102265051070492) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 10994736873683535806474) (lf 828753600028393480) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 6376054863) (lf 111063023042628) (lf 6376054863) (lf 6376054863)) (lf 3424599)) (node (node (lf 10403094675) (lf 900814491527741484) (lf 10403094675) (lf 10403094675)) (node (lf 9076626847213796245654) (lf 999900281742016524) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 66527500755045) (lf 702645113813434392)) (node (node (lf 119309428007061) (lf 125356540362852) (lf 119309428007061) (lf 119309428007061)) (node (lf 128107132035271) (lf 1071957876451164182) (lf 128107132035271) (lf 128107132035271)) (lf 2023603) (lf 119856096297012))) (node (node (node (lf 872488965) (lf 102264782356504) (lf 872488965) (lf 872488965)) (node (lf 12013854883) (lf 6493884492663606050824) (lf 12013854883) (lf 12013854883)) (node (lf 5839167571) (lf 828755801064947750) (lf 5839167571) (lf 5839167571)) (lf 3309867)) (node (node (lf 7527046286980775231620) (lf 8412697168098940895260) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 26941055131661) (lf 8560081958509419560968) (lf 26941055131661) (lf 26941055131661)) (node (lf 6778806307) (lf 1044949475108126800) (lf 6778806307) (lf 6778806307)) (lf 3457381)) (node (node (lf 46732801122309) (lf 128655075131444) (lf 46732801122309) (lf 46732801122309)) (node (lf 4765294659) (lf 8781343814799604269076) (lf 4765294659) (lf 4765294659)) (lf 128108541542600) (lf 1035911486507892760)) (node (node (lf 120409073885339) (lf 1053958873520357460) (lf 120409073885339) (lf 120409073885339)) (node (lf 99740291179273090748661770) (lf 118759605092378) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16577781943) (lf 116560715931732))) (node (node (node (lf 738671712145571973) (lf 918817894920978456) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 125905692565667) (lf 8191020976244990836744) (lf 125905692565667) (lf 125905692565667)) (node (lf 14295908500) (lf 1044926379994939430) (lf 14295908500) (lf 14295908500)) (lf 3408193)) (node (node (lf 1695903) (lf 12214796328) (lf 1695903) (lf 1695903)) (node (lf 11879702695) (lf 7674737322161552801800) (lf 11879702695) (lf 11879702695)) (node (lf 13134604253569890156580) (lf 122060286967876) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3391859)) (node (node (lf 954848893111279748) (lf 1053954470104891444) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 55531042021381) (lf 7305703368091958116372) (lf 55531042021381) (lf 55531042021381)) (lf 1957999) (lf 1035913685531148316)) (node (node (lf 1279038238836817932) (lf 8634031099575349706824) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 44535388921925) (lf 828755800662294560) (lf 44535388921925) (lf 44535388921925)) (lf 3383707) (lf 109959216431111))) (node (node (node (lf 7379382255801213173892) (lf 8633850931400998748188) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1035927981061849222) (lf 828750301493461000) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1558297154224275482) (lf 101166881472560) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3195211)) (node (node (lf 11879456909) (lf 8053768232) (lf 11879456909) (lf 11879456909)) (node (lf 12550856883) (lf 7305577262904345001996) (lf 12550856883) (lf 12550856883)) (node (lf 128108608643271) (lf 8781650089261079969866) (lf 128108608643271) (lf 128108608643271)) (lf 3506557)) (node (node (lf 18143619768329) (lf 125352379449396) (lf 18143619768329) (lf 18143619768329)) (node (lf 8486430125394151096454) (lf 972891878654083092) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1908945) (lf 125353654517800)) (node (node (lf 14966579351) (lf 1053954471044661324) (lf 14966579351) (lf 14966579351)) (node (lf 6376005711) (lf 7674737335355692335136) (lf 6376005711) (lf 6376005711)) (lf 3260687) (lf 119856096297046)))) (node (node (node (node (lf 1335429) (lf 702645108243398680) (lf 1335429) (lf 1335429)) (node (lf 2617548835) (lf 1026940569861783642) (lf 2617548835) (lf 2617548835)) (node (lf 5436465229) (lf 8560081973902582349860) (lf 5436465229) (lf 5436465229)) (lf 3440925)) (node (node (lf 95117487743109) (lf 8412616103305648078876) (lf 95117487743109) (lf 95117487743109)) (node (lf 102815948431523) (lf 972868788104249352) (lf 102815948431523) (lf 102815948431523)) (node (lf 122610177917086) (lf 127555697705028) (lf 122610177917086) (lf 122610177917086)) (lf 3440987)) (node (node (lf 12013723795) (lf 8634031084182186917932) (lf 12013723795) (lf 12013723795)) (node (lf 12416630936) (lf 8560181039900245147660) (lf 12416630936) (lf 12416630936)) (lf 66527500754985) (lf 83572212269080)) (node (node (lf 7969714099905612644488) (lf 109963645730888) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 128106595147913) (lf 1044917583901917206) (lf 128106595147913) (lf 128106595147913)) (lf 135255098540210) (lf 126453166161972))) (node (node (node (lf 1409392645) (lf 1053925882802372632) (lf 1409392645) (lf 1409392645)) (node (lf 8338730055520019054755) (lf 972854494452875272) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14295916739) (lf 8191147093527231856678) (lf 14295916739) (lf 14295916739)) (lf 3522861)) (node (node (lf 1187979) (lf 1026906485001322524) (lf 1187979) (lf 1187979)) (node (lf 1351106279510458380) (lf 118759604944904) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 15369789635) (lf 130856380727406) (lf 15369789635) (lf 15369789635)) (lf 3211625)) (node (node (lf 86321931657363) (lf 116560715481140) (lf 86321931657363) (lf 86321931657363)) (node (lf 14161600707) (lf 6493974571253223391252) (lf 14161600707) (lf 14161600707)) (lf 1630363545429098570) (lf 83572212826136)) (node (node (lf 120409073868947) (lf 128655343566934) (lf 120409073868947) (lf 120409073868947)) (node (lf 120410282221763) (lf 999917874867585050) (lf 120410282221763) (lf 120410282221763)) (lf 206716307161204) (lf 126456320548966))) (node (node (node (lf 319495) (lf 954846691940007960) (lf 319495) (lf 319495)) (node (lf 1026915284114751620) (lf 828744803935240200) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 65426780905495) (lf 8560199068592405823526) (lf 65426780905495) (lf 65426780905495)) (lf 3547567)) (node (node (lf 1140957193) (lf 126456320278568) (lf 1140957193) (lf 1140957193)) (node (lf 16040452263) (lf 7674755336560062316552) (lf 16040452263) (lf 16040452263)) (node (lf 127558718603428) (lf 8560199086184591867974) (lf 127558718603428) (lf 127558718603428)) (lf 3408249)) (node (node (lf 10256777027746147745798) (lf 1035944469373550644) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 97926681115943860034904068) (lf 999900282278887444) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 16040943847) (lf 85770967646236)) (node (node (lf 86322065875085) (lf 109959216545864) (lf 86322065875085) (lf 86322065875085)) (node (lf 1495239061920104516) (lf 972874287273082912) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 3260681) (lf 116557292945492))) (node (node (node (lf 106507) (lf 85767678754844) (lf 106507) (lf 106507)) (node (lf 22542605918217) (lf 7674566185375712411656) (lf 22542605918217) (lf 22542605918217)) (node (lf 122610245001371) (lf 118759605272624) (lf 122610245001371) (lf 122610245001371)) (lf 3178833)) (node (node (lf 14026940553) (lf 125352379449384) (lf 14026940553) (lf 14026940553)) (node (lf 12550824083) (lf 6272586616372495335436) (lf 12550824083) (lf 12550824083)) (node (lf 135805324288167) (lf 1071975472529522768) (lf 135805324288167) (lf 135805324288167)) (lf 3408255)) (node (node (lf 101715094462613) (lf 125356809306212) (lf 101715094462613) (lf 101715094462613)) (node (lf 1646665) (lf 7305631311597431685142) (lf 1646665) (lf 1646665)) (lf 130857454665904) (lf 94566053412875)) (node (node (lf 2214830105) (lf 8412697198885266473044) (lf 2214830105) (lf 2214830105)) (node (lf 7449731147) (lf 972891879459389472) (lf 7449731147) (lf 7449731147)) (lf 3195157) (lf 9060679766))))) (node (node (node (node (node (lf 548869) (lf 119855828107354) (lf 548869) (lf 548869)) (node (lf 270361) (lf 8634112170965712289876) (lf 270361) (lf 270361)) (node (lf 14027448519) (lf 8781650066171335786528) (lf 14027448519) (lf 14027448519)) (lf 3227927)) (node (node (lf 1269899) (lf 954863187030343708) (lf 1269899) (lf 1269899)) (node (lf 26940786647049) (lf 6493992579054663139336) (lf 26940786647049) (lf 26940786647049)) (node (lf 120410617757850) (lf 7674737344151785357360) (lf 120410617757850) (lf 120410617757850)) (lf 3391829)) (node (node (lf 1204243) (lf 100067101835308) (lf 1204243) (lf 1204243)) (node (lf 1387172460461588500) (lf 7453205258689818394636) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 9076870068535266394310) (lf 9060024331)) (node (node (lf 119307280507017) (lf 112162400829516) (lf 119307280507017) (lf 119307280507017)) (node (lf 44535120453641) (lf 828753600967917590) (lf 44535120453641) (lf 44535120453641)) (lf 974899) (lf 109960223064116))) (node (node (node (lf 1204363) (lf 8412417942723020161048) (lf 1204363) (lf 1204363)) (node (lf 6644097059) (lf 1053968764695822438) (lf 6644097059) (lf 6644097059)) (node (lf 14027448521) (lf 999900283352629284) (lf 14027448521) (lf 14027448521)) (lf 3162407)) (node (node (lf 95118293049477) (lf 8486457122796149047324) (lf 95118293049477) (lf 95118293049477)) (node (lf 129205167022243) (lf 828759097586614280) (lf 129205167022243) (lf 129205167022243)) (node (lf 193520355377184) (lf 999907981276201030) (lf 193520355377184) (lf 193520355377184)) (lf 3408225)) (node (node (lf 29139004465171) (lf 1026915281094344748) (lf 29139004465171) (lf 29139004465171)) (node (lf 12550815898) (lf 828744804740546580) (lf 12550815898) (lf 12550815898)) (lf 66527500509225) (lf 954846692946640920)) (node (node (lf 1270064574820999178) (lf 109963646009416) (lf 1270064574820999178) (lf 1270064574820999178)) (node (lf 1044953874766045382) (lf 999917874599149590) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 2023543) (lf 109963377696840))) (node (node (node (lf 4630814725) (lf 102264782913560) (lf 4630814725) (lf 4630814725)) (node (lf 29140078370853) (lf 6124985639985762959368) (lf 29140078370853) (lf 29140078370853)) (node (lf 1531287650685304900) (lf 936849888703545382) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 3391797)) (node (node (lf 1302667) (lf 94566053412904) (lf 1302667) (lf 1302667)) (node (lf 95119232770189) (lf 909801896486141960) (lf 95119232770189) (lf 95119232770189)) (node (lf 15772442819) (lf 118760543928388) (lf 15772442819) (lf 15772442819)) (lf 3441003)) (node (node (lf 117108257235077) (lf 981894675969933364) (lf 117108257235077) (lf 117108257235077)) (node (lf 55530505150531) (lf 972865490374623252) (lf 55530505150531) (lf 55530505150531)) (lf 131407411962059) (lf 102265050595339)) (node (node (lf 1286173) (lf 119859250659418) (lf 1286173) (lf 1286173)) (node (lf 129207314768067) (lf 6494001599448057430048) (lf 129207314768067) (lf 129207314768067)) (lf 210014640652382) (lf 12483387512))) (node (node (node (lf 1630343) (lf 1026904285978066968) (lf 1630343) (lf 1630343)) (node (lf 10847144904496058220550) (lf 8559964864919107715080) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14564360344) (lf 1071975469710950438) (lf 14564360344) (lf 14564360344)) (lf 3162439)) (node (node (lf 3288473609) (lf 109959216431144) (lf 3288473609) (lf 3288473609)) (node (lf 1369121227708629008) (lf 8560226073697495678984) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 61029942616103) (lf 1044953874094161990) (lf 61029942616103) (lf 61029942616103)) (lf 3187075)) (node (node (lf 6715326495144419672198) (lf 128649974693940) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 56630687883331) (lf 1044916484390289428) (lf 56630687883331) (lf 56630687883331)) (lf 1076488969238724782) (lf 109960223064104)) (node (node (lf 86321998758028) (lf 1053952272021405768) (lf 86321998758028) (lf 86321998758028)) (node (lf 13960323274) (lf 936849888300892192) (lf 13960323274) (lf 13960323274)) (lf 3244301) (lf 1035944471856726100)))) (node (node (node (node (lf 286739) (lf 126451891093511) (lf 286739) (lf 286739)) (node (lf 725166411895472272) (lf 1035947767908483158) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 14966972619) (lf 972868789983297572) (lf 14966972619) (lf 14966972619)) (lf 3424537)) (node (node (lf 42333143932933) (lf 100066028093468) (lf 42333143932933) (lf 42333143932933)) (node (lf 1400875) (lf 8191093033839028895752) (lf 1400875) (lf 1400875)) (node (lf 778331) (lf 1044953872617766960) (lf 778331) (lf 778331)) (lf 3539285)) (node (node (lf 1812127763) (lf 1035930180420157484) (lf 1812127763) (lf 1812127763)) (node (lf 828762948696850582) (lf 909828289194442764) (lf 828762948696850582) (lf 828762948696850582)) (lf 9076870068535266164902) (lf 9060401163)) (node (node (lf 119307817394325) (lf 116560447340628) (lf 119307817394325) (lf 119307817394325)) (node (lf 57729259970569) (lf 118759605059606) (lf 57729259970569) (lf 57729259970569)) (lf 13651122103079349665842) (lf 116557561364532))) (node (node (node (lf 1597587) (lf 981868287690604568) (lf 1597587) (lf 1597587)) (node (lf 12013838499) (lf 999907976779907142) (lf 12013838499) (lf 12013838499)) (node (lf 14027399313) (lf 972891879727824932) (lf 14027399313) (lf 14027399313)) (lf 3195179)) (node (node (lf 6346382602072256233604) (lf 1026906483659030556) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8633913991695749628042) (lf 7674638242969750470664) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6913040483) (lf 118760813297738) (lf 6913040483) (lf 6913040483)) (lf 3539297)) (node (node (lf 46732801155093) (lf 116560447045684) (lf 46732801155093) (lf 46732801155093)) (node (lf 401441) (lf 828747003763834900) (lf 401441) (lf 401441)) (lf 128108608659657) (lf 981868290979348504)) (node (node (lf 120407194837147) (lf 981901279482298452) (lf 120407194837147) (lf 120407194837147)) (node (lf 1663051) (lf 7453205266386399789082) (lf 1663051) (lf 1663051)) (lf 974951) (lf 12214952056))) (node (node (node (lf 10000375941) (lf 900803496411463704) (lf 10000375941) (lf 10000375941)) (node (lf 55528357404677) (lf 7305577260705321746440) (lf 55528357404677) (lf 55528357404677)) (node (lf 119311307530389) (lf 1071957877524906022) (lf 119311307530389) (lf 119311307530389)) (lf 3522869)) (node (node (lf 1433735) (lf 8053489704) (lf 1433735) (lf 1433735)) (node (lf 95119165653132) (lf 1044909887320522760) (lf 95119165653132) (lf 95119165653132)) (node (lf 57731139018789) (lf 118761215098948) (lf 57731139018789) (lf 57731139018789)) (lf 3309935)) (node (node (lf 954848893111279762) (lf 981896874993221684) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 55531042054213) (lf 828753600833699860) (lf 55531042054213) (lf 55531042054213)) (lf 130857656139946) (lf 85770967367708)) (node (node (lf 18143888187405) (lf 126456320426086) (lf 18143888187405) (lf 18143888187405)) (node (lf 8634058123378647646346) (lf 972868789714862112) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 3260675) (lf 981894678989979720))) (node (node (node (lf 79791760605864921497911300) (lf 1053928081825529884) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 127005875364007) (lf 6125039683181291503624) (lf 127005875364007) (lf 127005875364007)) (node (lf 52232909840411) (lf 1071957877793341482) (lf 52232909840411) (lf 52232909840411)) (lf 3293511)) (node (node (lf 5436219409) (lf 981901273039798312) (lf 5436219409) (lf 5436219409)) (node (lf 1466419) (lf 8781650052977196253192) (lf 1466419) (lf 1466419)) (node (lf 61029808136231) (lf 999917878088810570) (lf 61029808136231) (lf 61029808136231)) (lf 3416479)) (node (node (lf 1253401) (lf 1053962166686400564) (lf 1253401) (lf 1253401)) (node (lf 98531217821735768226848774) (lf 8191246162823429537812) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1958097) (lf 9060401192)) (node (node (lf 14966595743) (lf 981896877006602316) (lf 14966595743) (lf 14966595743)) (node (lf 13960323212) (lf 891800691847757856) (lf 13960323212) (lf 13960323212)) (lf 3162383) (lf 116556286296071)))) (node (node (node (node (lf 1106053) (lf 128650914381831) (lf 1106053) (lf 1106053)) (node (lf 88521290481808) (lf 126451891093590) (lf 88521290481808) (lf 88521290481808)) (node (lf 16040845519) (lf 7305703376888051138596) (lf 16040845519) (lf 16040845519)) (lf 3277083)) (node (node (lf 81000834017446539126980612) (lf 1026922980091658268) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1342130965958639626) (lf 747672309497905160) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 14967062734) (lf 114361557975108) (lf 14967062734) (lf 14967062734)) (lf 3490135)) (node (node (lf 12013707411) (lf 918828890037256236) (lf 12013707411) (lf 12013707411)) (node (lf 1107986675685179542) (lf 1044936278015803404) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 57731273498697) (lf 702645114081869848)) (node (node (lf 119307817394313) (lf 126456051990630) (lf 119307817394313) (lf 119307817394313)) (node (lf 114912455614601) (lf 891795194289618966) (lf 114912455614601) (lf 114912455614601)) (lf 1859795) (lf 125353386082356))) (node (node (node (lf 1409359877) (lf 900803493190074392) (lf 1409359877) (lf 1409359877)) (node (lf 15235080355) (lf 630578719186059272) (lf 15235080355) (lf 15235080355)) (node (lf 6107603027) (lf 828759099599880230) (lf 6107603027) (lf 6107603027)) (lf 3391789)) (node (node (lf 647185) (lf 8634058096983858167836) (lf 647185) (lf 647185)) (node (lf 24741897609229) (lf 101164197117960) (lf 24741897609229) (lf 24741897609229)) (node (lf 7181492323) (lf 1071971072872398928) (lf 7181492323) (lf 7181492323)) (lf 3539301)) (node (node (lf 83417800140907063963435012) (lf 12214796340) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 5033730115) (lf 6051252713483388846100) (lf 5033730115) (lf 5033730115)) (lf 1925227) (lf 1053925884748972056)) (node (node (lf 102815008776339) (lf 116560715776084) (lf 102815008776339) (lf 102815008776339)) (node (lf 113813212455107) (lf 999900282681540634) (lf 113813212455107) (lf 113813212455107)) (lf 16577773750) (lf 12483354710))) (node (node (node (lf 1105927) (lf 954846689658306584) (lf 1105927) (lf 1105927)) (node (lf 125905692565637) (lf 8559955857719852957704) (lf 125905692565637) (lf 125905692565637)) (node (lf 14497259668) (lf 7453376409769309945894) (lf 14497259668) (lf 14497259668)) (lf 3440961)) (node (node (lf 1695919) (lf 109963645616168) (lf 1695919) (lf 1695919)) (node (lf 16040468655) (lf 972886380290555912) (lf 16040468655) (lf 16040468655)) (node (lf 13134604255219358924836) (lf 127557845188676) (lf 13134604255219358924836) (lf 13134604255219358924836)) (lf 3424627)) (node (node (lf 1237015) (lf 112158239719476) (lf 1237015) (lf 1237015)) (node (lf 97926090784102505085681668) (lf 891813891221798932) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 7449960551) (lf 1053928083772227612)) (node (node (lf 1279039888305586188) (lf 954873080219074632) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 44535388921869) (lf 828759099197227040) (lf 44535388921869) (lf 44535388921869)) (lf 3178761) (lf 109960223457352))) (node (node (node (lf 900799099506311300) (lf 774704905868115996) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1035927981531652230) (lf 720650711733633032) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1558297154224209946) (lf 891813893100847152) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3244363)) (node (node (lf 14026940557) (lf 1053962166686400552) (lf 14026940557) (lf 14026940557)) (node (lf 12282388643) (lf 7453151215494289850380) (lf 12282388643) (lf 12282388643)) (node (lf 128108608643239) (lf 8781695125257353756746) (lf 128108608643239) (lf 128108608643239)) (lf 3539325)) (node (node (lf 18143619751945) (lf 1053968763756265524) (lf 18143619751945) (lf 18143619751945)) (node (lf 1035937878814244998) (lf 999917874464931860) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 1908913) (lf 126452897726504)) (node (node (lf 999887088878043286) (lf 1026937269984608340) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 7449747535) (lf 972886381901168672) (lf 7449747535) (lf 7449747535)) (lf 3293455) (lf 125353654517846)))) (node (node (node (node (lf 1597573) (lf 819740904289173528) (lf 1597573) (lf 1597573)) (node (lf 2885984291) (lf 1035947769116541018) (lf 2885984291) (lf 2885984291)) (node (lf 5436448841) (lf 891813892295540772) (lf 5436448841) (lf 5436448841)) (lf 3473693)) (node (node (lf 112709673787525) (lf 8633977032190565351452) (lf 112709673787525) (lf 112709673787525)) (node (lf 129204227498147) (lf 8191102041038283653128) (lf 129204227498147) (lf 129204227498147)) (node (lf 14966964382) (lf 130854232637508) (lf 14966964382) (lf 14966964382)) (lf 3473755)) (node (node (lf 14161207443) (lf 954857687056285740) (lf 14161207443) (lf 14161207443)) (node (lf 12416630936) (lf 999917873928060940) (lf 12416630936) (lf 12416630936)) (lf 57731273269289) (lf 100065759780888)) (node (node (lf 7969822186296669536392) (lf 981894682412531784) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 128107668971721) (lf 7674737329858134196246) (lf 128107668971721) (lf 128107668971721)) (lf 991349) (lf 128651921014836))) (node (node (node (lf 2483134469) (lf 83570937200664) (lf 2483134469) (lf 2483134469)) (node (lf 1351717) (lf 8559919828922833928200) (lf 1351717) (lf 1351717)) (node (lf 14295916691) (lf 8560081975002093977638) (lf 14295916691) (lf 14295916691)) (lf 3178801)) (node (node (lf 1187975) (lf 1035913684256079900) (lf 1187975) (lf 1187975)) (node (lf 1351104630041640972) (lf 999900281473581064) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 15369789603) (lf 1044957171689521246) (lf 15369789603) (lf 15369789603)) (lf 3228009)) (node (node (lf 117108257235091) (lf 12482953268) (lf 117108257235091) (lf 117108257235091)) (node (lf 15235342531) (lf 828750302298767380) (lf 15235342531) (lf 15235342531)) (lf 1630363545429098538) (lf 85771235426332)) (node (node (lf 6862900449933387776138) (lf 12483231830) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 129206375243971) (lf 6125057710773940551712) (lf 129206375243971) (lf 129206375243971)) (lf 206716307144808) (lf 126456320581734))) (node (node (node (lf 581639) (lf 981868287690981400) (lf 581639) (lf 581639)) (node (lf 125355399856260) (lf 675614715459846152) (lf 125355399856260) (lf 125355399856260)) (node (lf 12618104422856248672326) (lf 8781559997477323096102) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3178821)) (node (node (lf 2214731789) (lf 128655343566888) (lf 2214731789) (lf 2214731789)) (node (lf 1071953480082866342) (lf 8560199052099731406856) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 15369781412) (lf 8781560015069509140550) (lf 15369781412) (lf 15369781412)) (lf 3424633)) (node (node (lf 1252047976952643590) (lf 1053958868151468084) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 1630279) (lf 1044936278552674324) (lf 1630279) (lf 1630279)) (lf 16040943823) (lf 85769960259595)) (node (node (lf 88521223348365) (lf 981894677983346760) (lf 88521223348365) (lf 88521223348365)) (node (lf 1495239061920104460) (lf 8560081971703559094304) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 3293449) (lf 981901276328181844))) (node (node (node (lf 221195) (lf 981870486713958428) (lf 221195) (lf 221195)) (node (lf 57727112241189) (lf 972865489569316872) (lf 57727112241189) (lf 57727112241189)) (node (lf 120410684874907) (lf 1044936280431722544) (lf 120410684874907) (lf 120410684874907)) (lf 3211601)) (node (node (lf 11879587985) (lf 126451891093544) (lf 11879587985) (lf 11879587985)) (node (lf 837769598262853778) (lf 828747003226963980) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 128108608413863) (lf 1044957173837004894) (lf 128108608413863) (lf 128108608413863)) (lf 3473791)) (node (node (lf 119307280507029) (lf 126456320933990) (lf 119307280507029) (lf 119307280507029)) (node (lf 44535120453701) (lf 7674566193072293806102) (lf 44535120453701) (lf 44535120453701)) (lf 958563) (lf 12214919220)) (node (node (lf 2214830097) (lf 8634058127770183745620) (lf 2214830097) (lf 2214830097)) (node (lf 6375989319) (lf 8191291205416773091360) (lf 6375989319) (lf 6375989319)) (lf 3227925) (lf 8053768203))))) (node (node (node (node (node (lf 155659) (lf 119854821228555) (lf 155659) (lf 155659)) (node (lf 270353) (lf 1035944470581657684) (lf 270353) (lf 270353)) (node (lf 14966989007) (lf 6494001601647080685604) (lf 14966989007) (lf 14966989007)) (lf 3277079)) (node (node (lf 1400971) (lf 981884784794615836) (lf 1400971) (lf 1400971)) (node (lf 57727649128485) (lf 828752500516749320) (lf 57727649128485) (lf 57727649128485)) (node (lf 999919527894007962) (lf 8560181059691454447664) (lf 999919527894007962) (lf 999919527894007962)) (lf 3424597)) (node (node (lf 1543675923) (lf 900822191598796844) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669479) (lf 828753600296828940) (lf 135802102669479) (lf 135802102669479)) (lf 9076870068535266394278) (lf 9060122635)) (node (node (lf 119309428007063) (lf 116560447062100) (lf 119309428007063) (lf 119309428007063)) (node (lf 57729259986953) (lf 8191102048734865047574) (lf 57729259986953) (lf 57729259986953)) (lf 811091) (lf 112159246352436))) (node (node (node (lf 1335435) (lf 702645112806801432) (lf 1335435) (lf 1335435)) (node (lf 3422904355) (lf 720652914045222924) (lf 3422904355) (lf 3422904355)) (node (lf 14027432137) (lf 1044936279626416164) (lf 14027432137) (lf 14027432137)) (lf 3211559)) (node (node (lf 112710479093893) (lf 8634031075386093895708) (lf 112710479093893) (lf 112710479093893)) (node (lf 6862972516324592599178) (lf 792708305771692040) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 193520355377184) (lf 1044943977549987910) (lf 193520355377184) (lf 193520355377184)) (lf 3440993)) (node (node (lf 46732801122323) (lf 1035922480349102124) (lf 46732801122323) (lf 46732801122323)) (node (lf 12550750362) (lf 7305586274501646270484) (lf 12550750362) (lf 12550750362)) (lf 13282196222757367775272) (lf 954846693215076376)) (node (node (lf 10404368996933625331722) (lf 112162668986444) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 972891882211819656) (lf 1044953870872936470) (lf 972891882211819656) (lf 972891882211819656)) (lf 991351) (lf 12214919254))) (node (node (node (lf 9463472261) (lf 7527172385566955733016) (lf 9463472261) (lf 9463472261)) (node (lf 55528357437477) (lf 6493920521460625080328) (lf 55528357437477) (lf 55528357437477)) (node (lf 1531287650685304852) (lf 118759605190694) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 3424565)) (node (node (lf 1433739) (lf 112155286732840) (lf 1433739) (lf 1433739)) (node (lf 97318390243469) (lf 936823494653018120) (lf 97318390243469) (lf 97318390243469)) (node (lf 15772442787) (lf 999907975236206660) (lf 15772442787) (lf 15772442787)) (lf 3457387)) (node (node (lf 117108525670533) (lf 1053952271081603124) (lf 117108525670533) (lf 117108525670533)) (node (lf 55531042021443) (lf 8191075026037589147668) (lf 55531042021443) (lf 55531042021443)) (lf 131407411765419) (lf 900805696709787676)) (node (node (lf 18143888236565) (lf 1053967669613379684) (lf 18143888236565) (lf 18143888236565)) (node (lf 8043708269824413548682) (lf 828753601639006240) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3187075) (lf 918844284206678088))) (node (node (node (lf 1122313) (lf 1035911485232824344) (lf 1122313) (lf 1122313)) (node (lf 1324114368157466630) (lf 7674539163777948139528) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 14564262040) (lf 101166478819370) (lf 14564262040) (lf 14564262040)) (lf 3211591)) (node (node (lf 5435957257) (lf 954875276826345512) (lf 5435957257) (lf 5435957257)) (node (lf 11879702701) (lf 999917873659625480) (lf 11879702701) (lf 11879702701)) (node (lf 57731273252903) (lf 1071975471858434118) (lf 57731273252903) (lf 57731273252903)) (lf 3219847)) (node (node (lf 711652314142883974) (lf 8053768244) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 56630687948871) (lf 7453376399873705295892) (lf 56630687948871) (lf 56630687948871)) (lf 1958121) (lf 109960491499560)) (node (node (lf 87971467526284) (lf 8634031101774372962380) (lf 87971467526284) (lf 87971467526284)) (node (lf 114362968260748) (lf 118759605141536) (lf 114362968260748) (lf 114362968260748)) (lf 3260685) (lf 1053958870097805396)))) (node (node (node (node (lf 548883) (lf 126452897874022) (lf 548883) (lf 548883)) (node (lf 725166411895472272) (lf 119854821228630) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 16040714443) (lf 8560036937906308562980) (lf 16040714443) (lf 16040714443)) (lf 3162395)) (node (node (lf 42334217805837) (lf 900822190525055004) (lf 42334217805837) (lf 42334217805837)) (node (lf 58826892337187) (lf 8560027915313891016712) (lf 58826892337187) (lf 58826892337187)) (node (lf 778327) (lf 1071975470382039088) (lf 778327) (lf 778327)) (lf 3359063)) (node (node (lf 5570224147) (lf 1053944578929672236) (lf 5570224147) (lf 5570224147)) (node (lf 1107986675685277862) (lf 936849886958714892) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 9076870067985174806694) (lf 126452897726475)) (node (node (lf 101715094446217) (lf 12214796374) (lf 101715094446217) (lf 101715094446217)) (node (lf 57729796874249) (lf 999900282413105174) (lf 57729796874249) (lf 57729796874249)) (lf 2023651) (lf 9060401204))) (node (node (node (lf 1597603) (lf 83570937102360) (lf 1597603) (lf 1597603)) (node (lf 15235063971) (lf 122060287156318) (lf 15235063971) (lf 15235063971)) (node (lf 941365585509941392) (lf 999917875538673700) (lf 941365585509941392) (lf 941365585509941392)) (lf 3244331)) (node (node (lf 7526974222789667537028) (lf 1053928081825906716) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1417261) (lf 972874285662470152) (lf 1417261) (lf 1417261)) (node (lf 7181475939) (lf 118761215950928) (lf 7181475939) (lf 7181475939)) (lf 3391845)) (node (node (lf 29139004465157) (lf 125356540198964) (lf 29139004465157) (lf 29139004465157)) (node (lf 21475229728) (lf 7453178241490100633620) (lf 21475229728) (lf 21475229728)) (lf 15638257865) (lf 1026904287253135384)) (node (node (lf 102814874558611) (lf 1026937275756085332) (lf 102814874558611) (lf 102814874558611)) (node (lf 58829979623499) (lf 738675005847797786) (lf 58829979623499) (lf 58829979623499)) (lf 974935) (lf 109963646132296))) (node (node (node (lf 11074117765) (lf 7822338305145354944536) (lf 11074117765) (lf 11074117765)) (node (lf 55528894275589) (lf 7674512142180183867400) (lf 55528894275589) (lf 55528894275589)) (node (lf 14497259730) (lf 891803990382641190) (lf 14497259730) (lf 14497259730)) (lf 3350935)) (node (node (lf 1695879) (lf 12214517800) (lf 1695879) (lf 1695879)) (node (lf 96768634421388) (lf 1071931485487398920) (lf 96768634421388) (lf 96768634421388)) (node (lf 13134604255219359170628) (lf 1044949469739221060) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3482023)) (node (node (lf 954846693886673028) (lf 1026932871938015284) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 55531042086981) (lf 7305658332095684329492) (lf 55531042086981) (lf 55531042086981)) (lf 130857655943338) (lf 1026906486007955484)) (node (node (lf 1279039888305635348) (lf 128655343681642) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 8634058124478159274122) (lf 8191102054232423186464) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 3318163) (lf 1035937874518523976))) (node (node (node (lf 79791760605869319544422404) (lf 85769960357916) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 819750800901554310) (lf 6272613635771236352008) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 50033349713947) (lf 7674737340853250474026) (lf 50033349713947) (lf 50033349713947)) (lf 3342663)) (node (node (lf 9731940489) (lf 1053958868151468072) (lf 9731940489) (lf 9731940489)) (node (lf 3557187619) (lf 8781695088973470040072) (lf 3557187619) (lf 3557187619)) (node (lf 108203214782563847118798918) (lf 1044953874362597450) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3441021)) (node (node (lf 18143619768341) (lf 119854821228596) (lf 18143619768341) (lf 18143619768341)) (node (lf 98531217821735768159698950) (lf 8560181044298291658772) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1958065) (lf 119856096297000)) (node (node (lf 10671579287) (lf 1026932873280389196) (lf 10671579287) (lf 10671579287)) (node (lf 5436465227) (lf 936836688792551456) (lf 5436465227) (lf 5436465227)) (lf 3211535) (lf 116557293224020)))) (node (node (node (node (lf 1138821) (lf 128651921129578) (lf 1138821) (lf 1138821)) (node (lf 88521156264080) (lf 128650914381910) (lf 88521156264080) (lf 88521156264080)) (node (lf 8781650092566125297862) (lf 7674638258362913259556) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3375389)) (node (node (lf 81000834017453136196747268) (lf 1053944577855930396) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 102816082665643) (lf 7305658325498614562824) (lf 102816082665643) (lf 102816082665643)) (node (lf 122610177917086) (lf 14497022020) (lf 122610177917086) (lf 122610177917086)) (lf 3359067)) (node (node (lf 14161191059) (lf 954857684774584364) (lf 14161191059) (lf 14161191059)) (node (lf 1107986125593821334) (lf 891789696731480076) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 57731273498665) (lf 83571943735320)) (node (node (lf 119309428072601) (lf 128655075246186) (lf 119309428072601) (lf 119309428072601)) (node (lf 128107668906183) (lf 936831191234412566) (lf 128107668906183) (lf 128107668906183)) (lf 1859763) (lf 125353654517812))) (node (node (node (lf 2483101701) (lf 83568655499288) (lf 2483101701) (lf 2483101701)) (node (lf 12013887651) (lf 7305541231908302716936) (lf 12013887651) (lf 12013887651)) (node (lf 6107619411) (lf 7305703377987562766374) (lf 6107619411) (lf 6107619411)) (lf 3440941)) (node (node (lf 647179) (lf 981870488727535644) (lf 647179) (lf 647179)) (node (lf 26941055082509) (lf 891813890416492552) (lf 26941055082509) (lf 26941055082509)) (node (lf 15504023779) (lf 122060287705182) (lf 15504023779) (lf 15504023779)) (lf 3408231)) (node (node (lf 83418980732527781374738436) (lf 109963645616180) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 5033746499) (lf 6125039689778361270292) (lf 5033746499) (lf 5033746499)) (lf 61030076801099) (lf 1053925885017407512)) (node (node (lf 120407194820755) (lf 119859250413654) (lf 120407194820755) (lf 120407194820755)) (node (lf 120410416455883) (lf 1071957876719599642) (lf 120410416455883) (lf 120410416455883)) (lf 1693419988264583272) (lf 125356808634375))) (node (node (node (lf 73735) (lf 8043735262827291246616) (lf 73735) (lf 73735)) (node (lf 94569074278532) (lf 8781316786604770230280) (lf 94569074278532) (lf 94569074278532)) (node (lf 47834326425623) (lf 7674737338654227218470) (lf 47834326425623) (lf 47834326425623)) (lf 3506497)) (node (node (lf 7600842271574581133446) (lf 12482953256) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11745452199) (lf 8191246156226359771144) (lf 11745452199) (lf 11745452199)) (node (lf 128108474425509) (lf 130856380121156) (lf 128108474425509) (lf 128108474425509)) (lf 3252619)) (node (node (lf 1252013892092182534) (lf 981901273039798324) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 97926681079912863791333380) (lf 936849887495585812) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7449960527) (lf 1053928081825431563)) (node (node (lf 88521223397525) (lf 981894675970048072) (lf 88521223397525) (lf 88521223397525)) (node (lf 42336231399437) (lf 792721499911225376) (lf 42336231399437) (lf 42336231399437)) (lf 3211529) (lf 109960491892808))) (node (node (node (lf 900803497552822404) (lf 100066027536412) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8486322024707295297670) (lf 7305631303900850290696) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1558295504352788506) (lf 909828291610361904) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3457357)) (node (node (lf 10805715081) (lf 119854821228584) (lf 10805715081) (lf 10805715081)) (node (lf 12282388627) (lf 972858892767887372) (lf 12282388627) (lf 12282388627)) (node (lf 131407277777095) (lf 999917878491463760) (lf 131407277777095) (lf 131407277777095)) (lf 3359103)) (node (node (lf 1261025489527668744) (lf 126451891093556) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 1035941177416278150) (lf 8560289130689348747284) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 15638077617) (lf 128652189450280)) (node (node (lf 1318945) (lf 1053958868151484500) (lf 1318945) (lf 1318945)) (node (lf 5302214727) (lf 8191246169420499304480) (lf 5302214727) (lf 5302214727)) (lf 3326223) (lf 126452897726550)))) (node (node (node (node (lf 1204359) (lf 837755302798655512) (lf 1204359) (lf 1204359)) (node (lf 3422855203) (lf 1053962167626055770) (lf 3422855203) (lf 3422855203)) (node (lf 5436448785) (lf 909828290805055524) (lf 5436448785) (lf 5436448785)) (lf 3490077)) (node (node (lf 95118293082253) (lf 900805695434719260) (lf 95118293082253) (lf 95118293082253)) (node (lf 129205167038635) (lf 8560036922513145774088) (lf 129205167038635) (lf 129205167038635)) (node (lf 6376005665) (lf 909835988728627270) (lf 6376005665) (lf 6376005665)) (lf 3490139)) (node (node (lf 14161240211) (lf 94566053756972) (lf 14161240211) (lf 14161240211)) (node (lf 1515672) (lf 1044953870201847820) (lf 1515672) (lf 1515672)) (lf 66527500738633) (lf 102264783036440)) (node (node (lf 7969822190145161560200) (lf 1026930678686318664) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 119311039013001) (lf 8191246163922941165590) (lf 119311039013001) (lf 119311039013001)) (lf 958565) (lf 128652189450292))) (node (node (node (lf 4630618117) (lf 102266796441624) (lf 4630618117) (lf 4630618117)) (node (lf 29140078338083) (lf 8781280757807751200776) (lf 29140078338083) (lf 29140078338083)) (node (lf 14698569923) (lf 101166210383910) (lf 14698569923) (lf 14698569923)) (lf 3244337)) (node (node (lf 1302673) (lf 1053928082765594652) (lf 1302673) (lf 1302673)) (node (lf 1351106279510409228) (lf 1044936277747367944) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 15772475619) (lf 1071984267011932264) (lf 15772475619) (lf 15772475619)) (lf 3342697)) (node (node (lf 117108525670547) (lf 125356808634420) (lf 117108525670547) (lf 117108525670547)) (node (lf 14161633475) (lf 7305631310497920057364) (lf 14161633475) (lf 14161633475)) (lf 1630363545428901930) (lf 85770967089180)) (node (node (lf 8043492070650799079562) (lf 1026940574290968666) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 129207314784459) (lf 6493992592248802672672) (lf 129207314784459) (lf 129207314784459)) (lf 3113076) (lf 128655343566855))) (node (node (node (lf 1122439) (lf 83570937479192) (lf 1122439) (lf 1122439)) (node (lf 1026915284114751620) (lf 7305586267904576503816) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12618104422856248672278) (lf 972891879862042662) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3195205)) (node (node (lf 3288473613) (lf 12483231784) (lf 3288473613) (lf 3288473613)) (node (lf 1450033) (lf 8781559980984648679432) (lf 1450033) (lf 1450033)) (node (lf 15571132580) (lf 972891882009526342) (lf 15571132580) (lf 15571132580)) (lf 3449251)) (node (node (lf 100615582834835) (lf 116556286296116) (lf 100615582834835) (lf 100615582834835)) (node (lf 47834058006599) (lf 1071957876316946452) (lf 47834058006599) (lf 47834058006599)) (lf 16040943791) (lf 94567328481320)) (node (node (lf 720662262378037388) (lf 8486529204579442917448) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1495237412451287052) (lf 101165807730720) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3326217) (lf 1026937272333533268))) (node (node (node (lf 352267) (lf 1026906483658752028) (lf 352267) (lf 352267)) (node (lf 26940786663433) (lf 8191075019440519381000) (lf 26940786663433) (lf 26940786663433)) (node (lf 122060489244874) (lf 936845484885573680) (lf 122060489244874) (lf 122060489244874)) (lf 3244369)) (node (node (lf 14027071633) (lf 128650914381864) (lf 14027071633) (lf 14027071633)) (node (lf 1387172460461703204) (lf 7453178237092054122508) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 131407143526599) (lf 1071978771601277022) (lf 131407143526599) (lf 131407143526599)) (lf 3506559)) (node (node (lf 101715631349911) (lf 128655344189546) (lf 101715631349911) (lf 101715631349911)) (node (lf 57729259987013) (lf 972865490508840982) (lf 57729259987013) (lf 57729259987013)) (lf 958547) (lf 12483354676)) (node (node (lf 2214830097) (lf 981901275053113428) (lf 2214830097) (lf 2214830097)) (node (lf 7449731143) (lf 999917875270238240) (lf 7449731143) (lf 7449731143)) (lf 3277077) (lf 1026940571136852058))))))
set_option maxRecDepth 524288 in
private def p25522 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1aca2c6c6f90b191afe37c86c08c9f193c35f46818c9e1a02331c64f0cc51a8635086cc8b931b9c2e4465f8dce197a2dfc6f50b7d1bbe37985be8dd71bac2df46d18de216fa2e6c6ef0b7d1636368858c8027173400945cb8b96004a2e4c5c9002537de086815780b2055a6fac0ef008e36226aac0871aa9347e0328d1e878f02241e340b3810602ca058c083016109be031826e879302241e443cd81120f32139c06304e509c6031827084eb018c13a42ad810e0ab2153c087054d0aa604382a89a2b021c68a42ab810e0aaa1b9c06506e50596030816480e7017c039407980be01e2057c083015d02b604180ac82cf01840b3407580be01d208fc085023d06fe04281be837b02140de41c1810a07021bac06506e90dde03283769a670ce46994d25809634926cac0fb1b2909de03182769b7f05b46d94da580fa04240e381a29683131401846398d9e18e2582c0e51b4905ae030816a95eb2c140e481c715e92c1658281cb16810a5603f82950345363e02380ef00be363a30ac05b1b7d0de60328378852b185414a463183da127230ac6310c2901c602480709be7109c1f2460f8dca183a130c26104cd37c603d80df056e00f40484def820e05bc0ab4ded83d6035a6f5c15f024118b631682949bd30b642b24de780be012c03a446f88de345a6f2c2790c7917ce023852f00e902e62f980b89ba7016c6e94de38202101406b4de1886e34726efcda1012901c60bc80708d97035c01281668bff1b2c2ff45ed8cca17522e3c0b90b8e17b26eecd450a1d19ce3738672879702241e54d9385d2035a0acc0b91b2605621e7c089079d376e01980948c5f176431745f78bee02e26ecc05702e605626ebc5d90cfd37562f680b89b2f098413246d38dda1b4c2c64d8380ae09ec01b80688c7f176431f462b82e6038c001c27f0005003602b8039071a01aa001c0571b2e1a843158263001a000c6c14d9780ae17743048d969ba7043403f81a31b7e374630286129b0b004c05c8d850b91373e0888dcc82d301840b44dcd80c207cc0b346618dae19826e5c22b059519be327866e9b43368405c4dc9809e0b146e3c22b04ad17be2f780b89b0f02e46c381a29b6f36dc1974da980a236a26e2c18b063d370e02b80db012201ac6e0c5d90bc936fe08681569b7b10dc24584729aeb018c6ba429180fe0a422dcc59d0b7136ee170832e8c631b2c31846338d02193c2f545e98c661a842f44db981e60b1c1754da3810603cc1638da29b6f1b7432a4db58b7e1b6c37686ea9b67018408881689aeb0b4c6ba4db19a9a128a2dcc5a70b711a6637686989b5f12444b246dd8dbe1b722fac5f5017136b634a86ab0dfd1a1637686849b2303c46c84dab882a126a6cfc0ef1b3d36a611482569aef02fc0628d768c5b02e46c2862c9a8f012c6a345d98dae17626d2c05b04fe36926d3c0ff042934f60248d3c9b4b00d403445e38dce178a31ec63d05c9345e2c685bf1a2e1b426d1c04f0159366e02d8d9a9b4317b437285e09b3f020c02380ac9b3b011c02481e48ba319bc05c85d10bed17c62f880b88cd31b5c3344d9b844209926ccc10d0c81365e034800102ad36560258d288c83190405c46058dae18126c9c6050dae17c2320c5f309f2055a2e7c5cf0c81364604181dd1aed180637286009b1f05b40384d8d80d235e605c8d790ba935fe36586148c4b35fc3124d8b8dca18926c4c05f00e1184637386108ccb1b943324d878c22361637385ee8c5302fc17546078c0e1b2c3144d8382ae01a46c0c6011aff1b942ea45fb8dce17ea698c0891a6135f62e7862a9af71bec361c6ed0d85098631580b90b9e17d212cc2590036098231ec0b90c7a35e637285ec9aef01340564d75845209ba03bc05f00ed35ce68685b68def007401782568ba71bdc2e986e98dd216fa11ac41907c9070e04281c2846708cc11a859a9ae307ec2514d6f81420fb233dc5a90a3216da322c6ed0c89171e2e3867b084135b607f82129ad716c41b1845c9acb16fc2528d650dd535a611780309acf12843428d658dda1a9269ac3010c8f16fc69a86468b7716742dd4ce786c6339a36ac6d50b19358e30d86878dbe1a1a34bc6970df2185a6b0c6831abf1be434b4d5d8d2e1be436c468f8df21a3a6adc325064e0be41544d598c36355e36f8646899300ac01684c89aab0b5c1544d53877e0f926a8c5b71a9f12846a6c6dd0dbe1a9a6a5c5a1086611126a4c22d04560ca26a3c05f074601da691c3391a453516044840b06720f3a6a1c11102913506570838315a934fe05f80c3092d0dc603283709a7b017c07b818900e513e6365860689e713cc27c859a9a77032406780309a73167c26a8d378b7e1ac469ac6df0ddd08be116822f0b3534ce032840b06e134c620683ce9a5f017c07f8195073e01ca696c1ed092d34ae24684a4842f02f406582128423085c05f82109a53017c1d080749a4f03441094d2580be03e403a4d238112102c1e3449983da083224ac49901a61252690c4070935347e202839506e134761d78d1b88e234662df86971a2f1be43744d1584620a9a689c59d0b721344357c6db0dda1aba688c2b91a1f16fc31c86cf0de1343636c8d0b8df21bda684c59d0b5616ea08fc11f037d16f62ce85250b79341e21d843d006109de11882d704ed34162458d03886e11c22dbc59d0b6d) (q (ReplayFast.packedGroup 6 0x1b0429d4f3f8d821a72392c7130e4a04c438c47499e7e1cfc09687489e7f04ac094878a8d9701843654f3d88e61a5c0e84f3b8b5216da79cc04900ed3cde2c483029e6b0d34799c4af099d3c362c185851e193cc61df83ea8a5b12dc2964f2f811e3cb6368867707c13cae24684709e5302ac1654f27848e0b8415f4f25993a2b041c08ca89e472a4c61f838118813c862e68d5705fd3c7e2ce8e588a5b14b426c4f1d895a167c68b4f1b811202142414f199daa128a78bcdfb1bdd3c561d78d049e27020c00b8087004e3aa612e82cc9a2714846894b3982460792580cea90b7d2bee25784d095e3021c57d8af10392072c59c4af195f6020c0438af1038e2c02788c3af08e11e3621a84468e4f02240428b2a8e2b1c543c6871b02621c9a3c6c12b02521e3238ac7150e8204b43a54f0f875e1502786c44706023c2e326868c9753020c04281e2965710e42424afb8106021c0428afb175207345954f098d8214f2731ce630a793c1e21a848d1a393c1624684729e0700cc0358dc10d9939e673c85cc9e033a8c2224eff8ba20da277ec2d7046209c277dc00d1df336040ab4ef185a63bc211bc2370472166a77bcd0509163bd634c8ef38d4a128a778c22904e13bbe04083f90d553bb61458c4a9463037c0748a309dd714d41544ee981fa3b9e0f680d69dcb325c1c58cae9dc7104c1bb4ee185a20b0411582a69dbf14646808c6309da339276ec4af09a538c671883689db711b41d84ed980a2053a2f3cd7f0bce024a6ebcdd708413b5e6e080909dab1aa4377415980b20562769c1a31ba2056a317c62f05213b4610e82b505213b3e07b819500e53b362608ecb8b66166a149c21d05620a4a764c3ff09c60daa755c40b1d553b1e29e8ec5851a0c8a761c5810b893b0607980b09d7f0bcc1914ebd8156079a75dc3d309413ae668585c49d6f07dc2514eb5895a1342759c433088d3ac629085b682a7044c0de414d82a600640a64eaf8c321a92756c439089d204674e88109d570ce41b94ea98c42074a753c5a30da13a9607a80b09d471a2c3774ea1891a128a74fc43908a13a7674e86db1ced3a762ce86c69d37161c2224e9989723a5e29884d89cd702ac7354e958872114a29fc6e90d7e14fa749c6d10d821502748c59509b13a3e0d98e8d877e121273fce7f088d3a2e25c854a9d130efc23f4e878c3e1bba742c6a509413a0e0d984809d03123423a4e7f8d1639f637085ba9cf710d434d8e798d0e111a73bc5a70b7539d636d85ba9ce706c40184e71828e114a737c4bd097600c2736c447024639ae0f383ed03ee10642544e69887211fa6c9c2e71b25399e0a184509ccb04c40e94e638d821b42730c29f0a99397e0c981e09cbb0a7c1914e5b84560aa2362c6dd0d8939666da85ba9caf393430d4e5580fa01ec729c20103a139466de8e4f8d36393636e85ba9c9712bc2a04e49886a11da723c05b0cda19a46be80098be200241324e4581020fec3554e43810603c406b4e418032095a71fc05104b938f62f186669c7700ec02c80dd1c7637bc30085e09c7707340484e3980720394145838d00d938de25f854a9c6b037c1eb803f0dbd38ce01c838106d638c62f6806a9c5f011c0574e2d83de04640de447988f2047a715c0e1007e0f6404a4e2983ba0842713c39f00f12d062638b409c4b11ac24b4e23880e127227fc02d022a045c1bc84ff0a02166a19ec33d0676166a6c3c07f1b0d18b603f862c9c4310141b946258436360c31282629c3f0e640394e1d80660e2c1ec806b1c373704049416583e6059270cc3d90841385e00c8d889c2b12e426c4ddb8092376a709c2d505d537b60308dec9c2312b42694e0f81aa10ba706c2f30651382e19983689c13157406b4e0788220dda702c4b90aa1380e2fe85e48df300cc06d86f89c030f640494d2981f634a26ffc02f04b937f620283708c0f13dc1bc42678c0e099a6fdc4f9002537e6202842e9bc717545824ddf88b205726edc18f1b1137562f48090845f08bc12f4dc386660daa6cbcd3709a51be604885e905251bd6317806c8de70fd4210418981ee0624378c0491b111bb637786a909411bae07f842e8dcf04440b346e582e637da18ac37b08cd0c36186859306291b7e03d8dde8daf016c6cb46d580f6370a2f9c05f0be51b3e0328de28d9b01ec6ed406d80ae01b2034c05700d101be02b806e80d7015c03544d38b3e134a0d1c07d0345098e02d8262812b01ec04a409780f6025a149c07f052506a603e81a886d701741b5409180f602421d9c08107650da602e836886df01741b7436d80ba0db20d2c07d0349099e02d826684cb016c132415d80b205720adc05902b50ec604083b0812701ec04943038b460c0a180c5a306010c162d183048897168422544498b421122223c5a1088d0bfe2d182fe888b168422241a780fa069a26ac59f09a9133e2cf84ce89a3167c268407180c201c2364c6df0da91a4e36f86928c1b1b7c30646b18dbe1ac2363c6ed0dd518d637686348c331bb430c45cb8dae172a35ec6d70d79188e36b86228bfb1b5c2fe46ab8dca3752338c6e50d91196e37286708cb3196c32c464d8cb6193231dc65b0c75188632d86208d531aac354469f8d561a7a34ac6ab0d291a2e355868a8cf31aac33c461f8d56187a360c6cf0d8d1ae636786b88cef1b3c33b46b38d9e) (ReplayFast.packedGroup 6 0x19466f850d093e2fd25bbc06300c20e1462f8ba319122fec5bb476d95b602dc5ae85730ed92dde1fe805508b21c345b5c0e504fe1aac0ac85d5000201a23b6c06300c22dac1c38c8d18c61db45d34b6b80ca2b3a3b6c45904fe1db25aec06500be2b542b98aef95d20dfc5644ae380ca2b8c5b5838516e52b8e02f8a5094af019452b8ca3070a32ba56dc06500be15e42ba8a99044a350456c4a9994ce2a62567ccc5071a3392563c381070e3352559c05f14fa127c5704a9980ca017c6a08ae894cf0e141c38cf88c4b09ec3124a5780be2aea529c2b70c79291e13c86d6948b06cc7aa470597da0e145f7460d832606345f445f597fa0e145fb417782ee2afa2c6c49d1ecd143606580bd1f1d089666f838f19c9088e11282230b1902de02f850d016e3db4529400780c2017c5208063148a019452680550aee15a45238a5701d20ffc276800706de002c0078158800f19ac33484f90be2001c0ad40b78a1a019402f80b7156e189c56a45bd86fe2b1a1b0caef06fe2b3a05bc361016e0c7a1b0cacb0a1a017c55c83610ae62afa05bcacb0a1a02dc031805f0b7a2ae45498a8706c22afc2b48ac109da2ddc2958f5a8b7b143402f81931eda2b9a1b0c05f0a1a05de1bf8ab4816f143456580b700be129c35386dd0c1a05dc1b085bd1576063453945bd8326062c53e43618e2e16f439c40b78a1a02dc1b0856d016e15e403180650a12017c2fa86270e0a1de4407851d14732acc54f470580c60194284805f1dbe2ba454d827d0ee9189e0c9831e8beb018c02f8a9315822a9410d83ff09da09e407487050dad0d862868573016d0996100875a816f2b2c02f8ae100be2b2c5718ab903262b1c199804506fe2b941b080b70aea2ab205bc05f00c62a6410d827901d202dc132436180be01ec03e87011472299c0fd81db0e05099602a85f51afa098a05bc06300be2a640308a61019e032c02a80b706c20fdc1328adb0c4e17240868f8314cd14362868ba106f63df45ae4ba1974214445658c9f18593dae72285d49c7f12b42674bfb80c22e8c06580bd02da05cc10a8bfa985b3dac1c08ba10a1a2b2c616880f1f3633342b48cd6985b018c010852b1c7e1de4616827b050a317c2bb8c38985b3034616827f0aee30627cdc06309da15cc62f4f6b97422b2c032857319bd2e862868b5d15963dac7cd8d4f1f36018c032850900c22e841c08b9b18a6333c2b88f7f190218ac5f84ba180c60194284806119c231645d085711efe321c3158bf89f370dec1c38f7d019e032c032849d19c53dae2868b5d019602f40328f6b1f360e347cf8fa11f1e2fd27d0c0651efe2fb27cfc38d00ca01847d08193172a05cc7cf4fa1871a01946624f9f8e7214643984f9b86f601947be8ce49ed714345ae837b07020e1c7be8cd49a9f033c7b58cfc96ef327c407450d9a9e14341c38f6d16ed3e1e32283048a1b033c06580651f0d1426286858f0a11353e5658f9b0a2201945b4857716a6018c5a7827f1a9d2bce1f18af29f372b2c1c0857316c53dfe06580bd1efd353e3bc8c9f9a9e16e25aecacb00ca327c5ab8b55070e15cc5ae4c9f993e3e6c7cec18d17a13e6e56580651f3615cc6574f9b99460e1c65c4c9f80c2327c5c5838117132e240b98bde993f019464f8f959f2a0e341c08ca69f2b32441c38c9a993f01945658f9900c615dc64f8c7507023e5264fc05f00ca0dec5658f990ad23c9406780bd085e032c585849d19312c2e1e8806500aa0e0401c8be101c601a42ea85d71c8a178c64f83e30402024c5854f9999423e5e1c08c949f2b30fc13f8c729f27391c005836e98eb01940318c41050631d42bb8ca69f2304dc22184629f0f12745b64acb95963e1c1c580651eda331a701c1cd1c053e3e0c582149f1b162c2c2845c9f1701940308b7b02e22cfa7c4c3bf0a953e1e5658f8580be01947b68ad69f0711ec24d4f8181560fb27bfc19704292b2e1c2837d019e032c02f849d15953df60c984669ef70cdc1d84f798db6191417f4f65819602f40b682151ec9380e0498e03026d3dde7198ab69de71a147794f7580ca017c28e836315b12d2600f8015029e3af400f8015029e1c4c392820116913dce1ab8f718cbe175a525c06514960e141c58b609497019402f8a4d06fa292a7b2c06100be3d92719c3850716324261bc3331c65302e6058285186d3dbe13c827b155d18fe31f82e49edb033c7b5c0cb09393da632f83549ecf017c5734f659ec63d94524806100be296e0b78a5a9ecb01847b1805f14e53d8e7b1817302ea2c927b1cb3d02e22de27b0c17317d12f4606580bd04292ace13c8ab28e93018c02f874917a22a023a4c06300be1d24536827d14d51d26141828b17891c963a487249693018c02f8b49166e0a0c5214f5f85e60c5a5c5c06500c2017c5c58ab702e62f8260ec7170e621c843948f5f06c630727afc06300be2a4c61a828518113d7613f827b18253076032805f156e09ec60e4c7580ca017c55b827f18e93d6e00a802104b9176e1d18078800b176c335838506d200140354f598a8e15242824f57855a3d5617983249ea706140b34f51808e03bc0394bdd88260dca5e8cbdd04fe2f427a7c0d30186060410a4f4d818603042b24f4b81be17c27a4c23304dd3d1e1a0859a9e8b03bc03a4f4380a213722a2c40f0a8a0d041e44f418da2))) (q (ReplayFast.packedGroup 6 0x154004858d0aea31fa2c6c387070a0e04667400981c6041c582827f0baa17643008d8b1bb20d8c1af800888b70e04032870482ef000c22d817708b21fea0bbc00302ee001c0b88385020e018c2c68a9918be15d43178c888b1b0e1c2b98d4e88b7000c0bb8385070e163422c845b1aa11636003817702e2000c1c383850246018402f87290b72066c37081f70d5212a20bbc0070006048c030805f02ee19c40cd858d06be1ca22c6c17700be001c09180610ce2066c3808a7d00061dd42c68aee8eeb017c53e877915c1163602f8107019e032c2bb8aaf01d2056422c858c8ce3000c5ae8a99000e041c0bb805f15c20fc402f80cb017a084c33880550c8203b42ba8aae8ce301ec03e8a3b03b229a20bbc05f000e05bc0bb8a7c8bbb16442cc83168017002c00381231ec905de0b68bd08017000c02f800b02ee29ea2e7c37d156905de001805f001605da1c7c37b019e02f4217400b80ca3e5400580e500060e142ba857318f1002e001838500ca3e64003800b00060e0403280631f2a30fc5828ada801701940058f9485cb11640ad400b80060e040318c3f070a32542ee85cf0baa19c46c580cd00ca017c01085690aee3c9463983ff09da09fc1728d9b0ab20abc7758c668007019400580031c663e542b98ca08007000c0058065071e3dfc567438f8006002c1bd80650ae6295c662838b19bd000e005806500061dd45ec8065071e15d45fc4775800e0194030800316f6041c0318bcb0246002c7c5862f9df22c121c7c38d17d9000e3ba80030c5e002c003817506f6019403180610ef2315c5ce8c85160a0e3c66f462f8ef21dd400580650aea33841c68cc2871f041c0ba80350bae17ec7c840038eea002c003817501c602f40328063002a07140e6838f18ae2c6405682af0006368c1618c2b18de360c10d862e800701840328b9d00c6315c0018c84871f002c032806107162e54005838b00ca018c6278007038a002c1c58a370016001c521838f071601942ba8cc894870e3c0ba80e300ca297c5268a5514860fbc66d4a5f8196007c0df838b00ca11ec24f8cc694ab05d40718065149a290c1fa83ef0ace3372526c0810006320a521c10702ea038c520c0550c8128de0e3806517711dd6005800706f6033c05e842f146e1dd41e8817501c600d403285730af229041c6828300d2175c2f186d7162d29060ba80351636321c36b8dc116091dd606780bd06f610bc1f1817501c600d403280550ae615e42b6877514820e341418cc11ed601a2520c17501c6019402a8cdb190e39146f14a37801601940318c4f0ae60e3462c477599960e34675462784f63052005c05f00ca018452f8007156e002c3138a77020e05bc0ad86090b9e13e4301837b0eea2b4c3bcc49f15951dd602f806514ee033c05e842f0eea1de40218ac28ef30f442f1805f00ca018452f810700c62a5c02a86d7146e2b0c1f1877915a22a8c19a87708ef302f400a80ad055e018c032805f152e1de41618a89155209e407482e48daf073436b4779817a005416280ac8eeb0f442f1805f00ca018452f8a77020e018c54b8123019a015400a8021038a3af43878a3707c62b0c5688043066a1dc404080131546086c1548a8904be15cc70a477180fe08842e4470f80761b5e06e80928c4f019402f8f7f15a90c562fe8612840700ec06e8e028017002c2b9800b00be019456c82030629143626c83618b2a114a18ac7790a3e14643b88b630ee9080e032805f15b2018c54b85251eea0a044078aa90ae2142205bc57309b1002e02f806515a62adc0058ad5032e29dc24f8f848017017c032837b08ce2b52003c37b00ca017c05b850d0c4e0c5457280071efa2932003c37b00ca018c030805f07fa001c1018a9514ba2b347bf845909ce29d40058aa70ae214243fb400b89ce0a040748e4706de002c00886d684070dec00383fd00c6018402f833306fe2954532819308b23dfc5408a9f0ada0194031805f0a120d8402a84ed0e621c3c1b78669040617c2003c06100be295c7be8a4114861164003816d08cd2b9618a862700ca017c55b81778ae605da18ac62700ca017c18a8ab714f72ad41be8ab8862b189c18a4a4b80ca017c53a8a7b06fa29da2dec06500be16f45618ad307122b622dec5bd159a0df4572431594960c542864ab3954e0df45564a4f80c2017c52e837d14c116f61c185bc9497017c5258a4e8c4f14341bd806500c62acc3138c411efa2d3a313cab30a1a0dec3138af300ca295c7be8b3e95e72acc286806516aa3e745f04627819e189c05e837b085e2d8401c838d1566143405b806503ee2bcc7ca8c75171615a45858ca895e7038c06780bd085e019403080551efa2c9c5b781730ad215dc5b88b53080209fc03485d51dde1aac5b3807b15e5189e5b0838b156614340328ca10c4e2da25b2c2b701292d860328ab3192214345b0831583260c525b1c4b709b12ace5b1816d15652d8e1c38385070202dc1fe806500c6017c02a8b7708b22d8c7cc8f95187e15a42bb8f2518e613b4072827f1f262daa5b1c50d07020e141c38b6503262d8a5b2c0b707020e141c38b7708b21ca25b1cb630ae62d925bbc061172e2b8e2b98b9a95b715dc6394ab3862a143252bc19708cd098e10d82628edb1934182450d816e2b6c3b68a5715c6143406580bd1f1e2aca286ca5716ee) (q (ReplayFast.packedGroup 6 0x224190874f0f16109c00a89ab017a018c030805f0ae629ec26c858f062e118c18c819b1eca1c5a3c2c0030f091e2e14d81bb0bf200c40808255059d1b163628f3a8e2f2d2438b474f87da0edc1468089075a1d3c3c58ad88e9f0fb43ef85a1083206841db828d01120eb421585f915961d3a3efc3ed076e0a3404483ad0fbe2b6621585f895a722044b8894704020d345f847df8b421e523aacb57167a127c5ad474f8e9e2a843aa47c980061f223c5c78b0fce1f7c2d18aa08e4b018402f819b0e4a2a9a568c131159e358c2254acf8402073a3cac79515421e72566c20118092b2e098820109523abc0e74ac3873a2b0a563c23105ae0ab2562c13104022cf2561c3910a112ace00d8019055a03440de49b1818202fc156802b037926ae08981508e9310ac1f641b7876e0eec1f180a9014606da2fcc2970372035a0dbc2c3058a11f40db87491566137c26e85970b1e12dc2fc82d9136614c47558463136226644d58ab78aaa339a559c28d075a2abe41985a313662a7e55089ae906725644ae881f8b3e2a823a4c28d01120eb40dd8321053606e40a8803100c2018c3f3878b0b462a843ef84df09ba163c25b8832836f0b0c162808b08fa1d2426f84dd0b2e163c0db8a9f1c5a17e406882d702a60c5c1098531063201d423181990ef22a9c098881e954f2d145b9849f16e92a7e26f84dd096e08e42c78597011206ec0dc8151006201840318833862e084c030805f0a620c647b28199183906de25b82390b1e165c288847d0342022454f8031037604640db85f905ae0c5c10981130a620c6403a819908c61de44194a9f8e7e1e64729861b0dba3cec3d047498b420b0c162808b03420a341d68749153e06ec5534aab8b160c0254fc151153d2a9e54c8897112a2a862578e92953f16840d0828d01120eb41578aa1037a38b406581e9006208c454f8897154704c41008b43168e2c8c59d8b37166a0fcc02c80ed1bc92a862d081a1052e06e406b8a99152a1d6a54fc6e915321afc2a084af11292a662d0813116012a562d38e58949b36d42dc474988fa0a341d6874903761d862d086e90d7e25042a084af127d1d26161808b0e9216840d0828d01120eb42bd85110ec200c411b829b0b4a1ba436386bf0db625042db8541095e25ca3b0c73f040229323a4c2c3058a29ec2d080890ace1d2401882370536169472c89428e931cfc10087490ec12a0610080b494f707a4109400581ce001253cc07b1e9513fe20984fe94ef00f45b24a75958e2b3a537c0e11c0129a60868ed294cf038470e46d580661b52313c3ef0c4d16f60f885bc8daf00ec36b45f381de17ca532c0591bdd1b3606d86cc835313d40d44a61808e3d1223cc1f108f1297e16b8d1494bb161c23b4a598366120a52bc1b314ab12042cc8328949f35641804a4d8b7e18840e84a4b84960af2523c1b30e09290e68782ba948316bc2e24a3f8a2e091c75a4a3d8056006412e4273845209ca51dc6c50b7528de25c84da946b36040354a3380a20542518c34f1db91de67b18aba8eeb16cc25b8504844b08946a0477195d20896533822480d300cc034470f81de38ba382c43909011c0626180308c5f169c6b985c48c4f0cd41e983b08c4708c46aa406981b63b5c03445f9846e166c2a482ac8bb7302c13f86268b7b10347c1458d898a0ef42a5430b81fa0852184c08900c20c2c18482330b360d04018445b853e0b220d4c58f0b2a08cc169827082bb0434247848d02ba37440d4400b81f2176a003c0cb017a062c0eb820e8007018400180070016116c1c08b9888b7018402f8a628017018402f80070016000c22d858d1efe29622c6c38700c216347bf8573170116361c280611efe2df222dc007000616341c0838700c22b8c22d458d80be001c03080030b1a1de4530458d80be018452e857306fe2992128c5e50c46094222dc061149e0e041c28b96871f10d4222435f8d0a1a94254421b8b8a34342dd41778436291a003c00b000e0c7a05aced5095100262ad8508800f00240bb800b032e05b4003810700060dec06780bd00be015422d85bd071e1c04317842f07a20f8c05a8aa7146a03a40e6870f0bc60d7a05ac37b019e02f421783e307a2041c02f805500860dfc2c680b507fe0d7c2f186d7147a15a451f458d819e02f421783e300be17e402a81cd01ba1632317c05f14ea0dfc3174701800605dc00485bd071e116c005819702da001c083805f00aa1c041fb83370e0a29d455380e90c811c16083806300be0154021870514da29c40ab86410c0628c42e48771043629bc6e48a6a8e0b010c083806300be01543828a9102ae180c32085c90ee2037410d8aa114663724542470581d2041c520470180be015453c8ac515560dfc0748add0c820ffc2b48ade8ce3095c26e462f8ae62a021c7c62f0102017c1c783e3158a0dfc2b98adc8c5f01ec02f8a3506fe17e62b98a3c8b7b000c004805f08b62acc0bb800b032e0cb4525435f8c060d7c2f7458d820e1aac2fc8f9086bf0d7c0ad445b801215e42ba85bc80130024001838102ee002c0cb80631792116c2bc800900060e0400381770016065c0b681070c5e2f5a004c45b00060e1c1c0800702da01542c680090af215cc640458d88b6000c1c3838100c615cc629445b80060e141c0800702ee002c0cb816d00c6116c6288381070a) (ReplayFast.packedGroup 6 0x26fe21a89d90d361a6434386a51cd926be4ec8b370d32048c3528e6a8ec325b4550896882bb06740ae87610b460a341d68a4f13962a844d78a4f13960eb414685a3154226fc44a8131075a2cda4e5ca4f14ba2b1c6a289cf138e2da436d85b90a22144c28489ca96d3168c3634a5d881e0b645b3476182ba067452787608aff29742be857f0a823cfc23b4a5d8dd23a4c6af8a5c949f2da45b880d5079e0d045274b71855a2bbe11c8aee96d32da415680d516df0f3c5b5c34109b12da611c822b09b51d8614683ad0ec220ca5b3c2ad005e0f3a5b2c5a716c7393c4ec4b619eae265a5afc1ef023206fa5aec58b088d2d6e2c4830316af08f426e4b559a0a35847594b539ef216e25a7ce57159d2d2658b8a1e968f168c55086c71d2622ec36d85810b752d0e0d08ace967f06841924b3b8402075259bce7b13b12cb67518448962f34644ec4ae589222b92585c26f0a1121b645a88b910da12341248c2495cb0d8c6744acd8aaa3c9255bc4b51d2505760ce84c902b929fe7c386da93b310d4795489b886a3cac3bcc5a716151dc6222845d06fa128234bc9d913be226c24785551599132620783b50846034c06180cf09920b0c1f64225844a1dc2264c29b01120eb42bd821307da0b1405480310992137429585310b1e3bf453087790d2d215e4ea8a07156e27e23bcc2fb064a26ac08c8778903725244b38ab712ed1a5e17d83251356046418b84630632206a2fac96d1102251c24682010be717d453f44c985f60b1419282fb0116144414681a11356047c08c8ae50992166c2d285030be627f44538a0111de08042468249178517ce34b8b170262399430d8d570dba0c142db824911fd13262c784c909ea17cc2978779862e118c18c877882bb215c0ce83cf06820574592c4d9149f13744c5c2c51041057614d819d079e007412e815c8f2b168c5508b2d13f63bdc3ca44fb9316293c592415d875a06741e78023005a00740a884fb059e022414b80a301ae0b3c045829b052e0a3444481f703d60c947ab82ed063221ec2d1815d13161e545508ef713f505760ae8b2d8b462a8452788b31dee22b2527c131149e07520aec15d02622c9645a8ef7115d05765ad8b2502ba2cb243dc7df166a2c6443e8ef710f52cd64b68ef712c92c6e07685c691130a6c14b828d1eae0c6458d85a31112262c55088a313f62b16100848d17d122262d18b3515422b144444b35958a222a58dc7df12662a8449744fb89f6215e16188558af20fb227dc19d079e0d0414d84fb059e2c6c411c4d9104315cc1f64779904206643bc882310aa20a442b4add88662b72410c1990ef22b144108b279dca2aea591ce4f1d012c6e55183ce96332a844b489631053080477b481b833220a43bc881a905306641008779179a29f45ed827f10512a8e00e825c89f706741e7802d037e07a40f78321034200740a88341067e0a341d682af01160b141f184dd160a13ec2cd85a50a07168c55086971146140c4fd46978d2e399445988bb1c9e392234bc61b0c2e1b746af8e490b76286a27dc59b09f627f445385039ca61a5c74044fb8b4a140c2bd8511162e2a8c27d8efc962f22d445f8e49161735742db45039bd23b342818aa311152c161468ae58fbe2c144198aa112d22b9443f4b0592ba25b44408ae5886a08042468f3c833b1d240ce4aaf8b462a844e4499f8042033415648dd80a20b3a3a4c0ab076e0eec1468089075a1e2c3a481b1035a23744d982ad15be0b441678255155d1d263c580ab03ca078c2408117133e006c3a48141055a2b4e0688214933f2b7c0a782091365237604483bb076e1e2c055828d075a06c40d689b3055a2b7c16882cf00a209547c0842711ba3e0420c8ebd03ee168455089c911b2267c29284a91a9a16e246ecf8108323af40fb89c7139e23742d38eb1153f353425449b3804208ac6c982ce8f1706cc56d419d833a12042ca844115b61e2c1dd828d01120eb449d89b315a6168c54f4795954227d2277c36309dd1e2e0ce8adb090211042ca843115ca1e543c54543896a15542a14795877602243ca8ad394f62bbc56f47958b420a341d68aa10f2a2b4c098889495a72b4c4e44af38d2611723cac8ad142604c42d38e7e8f170eec14683ad0f1629ec3ca8aef845613723c5c5a10f152b960ce8adb090210c44a089bb112e2b744e74ae3826208041af8eb295bf0ab4066803095bb04c45694adb89022b662cc832495a716ac73f4acb8b4e16bc4b34a7b84aa13723cac7df01120eb4018805f00ca1e543c289b1884e14c41d4485996be170c5ad48399aae0c023efc59d0b42257a3a7c5110b6d06de0f480d6833b06dc1f687171c5a26c45598ac713561d3c0ce87de903b139c31747df8ada109c2bc857314f60b3c26c85970b1e12dc6f383171d56118c18c819b0ef2212442d8edf10b106763a78717156626ac4d88ac707da067471684190342109c2bc857314f60b3c26c85970b1e379c18b846306321de40cd8acb103906763a78717156626ac4d88ac71c5a0fb42b684270af215cc53d82cf09b2165c2c784b71bce0c5c755846306321de40ce883d10723b7c41a474f8e2e26c41f6841903420a341d684270ae629ec55783ad0b421d3c3ef8aa1159622523efcacb112d1d3e2d0874f0f172a8449f474f92e2251c569851f12f11c5e1f683b70776)))) (q (q (ReplayFast.packedGroup 6 0x78c0a082148e93057452b87028e8b287456689dc8e1b15d46d184de8e07057438183ad1d7e1c344c488851052261a38bc1a108e91c360ae87030e0e0eb438b870c8e4b07a4193471787da022c75f83270342168454c86ef0d3e3924443470d8e0605741d6832703421c1c1f6808b0b4216fc37786210d3e3924729887c8e170bec191470382ba1c0c383808907760edc52a81bb0372140c02f8065136200544d5821708c61c92281cd930a06094c164470382ba2954381801513561c341f1870a8e1b00540108ea88e17085c032805f002a0084392846304ba0b242ba83a88e0f0f8c2bc82ca8e0702240ae83b714aa06e40dd83bb0d2f364c28182c9045a0c8a30cc4af0a6734dc26845039b2600c427dc0a9059508e62578f4082bb08e427d8b6f09f608e40ae83ad0ec2140c4e58b7d13fa1f82281c80116fa1fa227dc7490473057411c87810f621d1403e81310f8613262d38b4e847308e427d84c908060f8c1e783411045132627d823909920f3c1a0877889f7140c11c815d09920f3c016801d02a20eb4444832505da0a5c14d8f5700f60a341d681f710f61e5427d450384720c840ae807d00f60a341d684c9079e0cfc1a08b050b36169428188010eae1fa40988b3685fb02fc44e42398536057403e807b01120eec56d81bb047202a401887070e161c0c386813103a6358c75942398e2e2b6a0fdc403089e10ec21c83ce83eb040c30c8a0103ea14cc34b8941170208e452e8ac7051a0eb4109846703f6100c1e7802f067e114c0be8193061a0bf42cd85b50eaa207c4bd46978182030c5b341fb83ea18640818941170208e452e8ac71a8a0a341d681fb0d2e207c28785b312f520ee09184528473022411c834115bd1a5e1d6828d103e29744dc85af10761a5c40f884310b3149428c88f8908716dc36d86991a0a23d241dca5d1a8a27844e2883b144107ee081861914ba0eb41f682c30af6273c28881fb0b711d566a283410a1e16cc4bf41fb8db61a644dd8d05138507d630c81030a662e0452e8941051a0eb4230842707da052416282c3042215ec288831f03f622b42ce81f5103e26e42dc86db0eaa1a6444a81291a0a21820fdc31f03f621644368129108514ce30c810314ba2b1c6a2844f0b22165421d850f079e030c21183ed058615ec2998455074e376c50548ad903e22b2505ccb70b8632ea081c6190206008c4a0829b13463e040448d07138f114c0a1842708cd26ce53f85ba93470224683844e916704fc018483b8aaa2b923a7c59d1d26173425585810dba1d3c26c41038536022430c80231282341c08141f5954207d20fdc881107607ec59a48ad91762b1450d461b84022ffa0fac7bf163221fa081c6190c36113c0818211031a114a081c29b1282008c04488b308ce040c456803082070a5c04483b508a605f40c881f501ae364c051842b0205250600e80a9127f0f3c21183ec9167109c1f680a911ba22b617d83248c370a6c30c8023011224fc683861a8ef3137416283ec8c37186449f83210536008c14687790c3522760df80c3005a0f3a30dc61b075a207c0d0889d115a22cc45d85ab1645227644e82010b4e16ec36d86e10d321aa474084a3116b123c505489d94363a0424682011de91de614d808908a6044c01883411649186e49f87b70342008c04483ad08a6048c08980310682166c2d288b50ef22b3c100861b1c9a227245aca19117220a4508489d943e3a042468ef48ef322d444e88bf1d02147c3bc493f8032007444bc1bf01a60f3a30cc08908720eec1db84811732186405581b1035a39c44d98ade8f7f16742cf89728f6f1edc46e46198872120430c87b78226114a30cc43909022e640448ab303420eec14683ad07a20abc56f88dd047208ac11b84dd0b4a1edc3df85a31542186455747bf939e1efc4d147b7875a250440f893e8c331edc44a82010c3216ea3dfc897138e1efc28f82010b72186636d86e10dc618643548659159e394c25484a3065e04bc1f980ed0dbd2e661db83bb011206cc0dd85f90872005446e806300c2113c229814903260c343d2c0030f492e5e00187d48fa3000c3e84b958b3a168c3d048dd889e114c23081488bf306ec14d84390bf200c405183ed08a6040446e4b8b8b5639625adc5a10b9a3a4c6ab84ab16b52e06015802d055a2dc606a83ce940303440698b6693f71a6474249c1805a00740a748f58b72270436d86c30a8523be0918300833b168c47a402380462dc20aec19d02ba1d841468b6f11de272c50089fa96f736dc2dd4a018b4e02ac1d6848d0b761b6c37086990d523a0425181a103ee078a4fec5a3051a2a824fdc5a3075a2df45508a0293972dbc2d1828d075a28044e58aa113f5272e2d380ab16f616ec11e86db0dc6272c16786450cb2162c16f830113fa0cba500c5a3075a23d65508a1a91df06740ae80ab16de1d841d688f516fa2824500848d11de3a0479581a10b1607940f1812303ee0c0432586a9094523be34d86dd0b7214844774b7d886a0eb42468f2b0d361a6434386a50946111c4fec1f702463af247ac0ab16de1d844fe8a19143e169c47a8b7b8b761b6c4e5864516ef162c17f48f5849223d25b9c20901ad1d865b7876096e3033c1e74b6f81563e04410840316dd293e1a083ce93971b6c37086850d5239b23b0c0ab051a0eb441985a10ec2) (q (ReplayFast.packedGroup 6 0x14244a7c6e91abe1afc4a589d914391b2648c81c5112a1c0c364835f075a04c42d089451542173437486ef051a355c6af861f129e092c18182ed16860ca24a7c9d9124525162d08b171435246e125861892331f9c364489586be0f3401683cb01a61b240e288a5051a1f9c1d68895103e245e2d089ef1e0e286a364c35f0d9216841d686e91abe27644b748a385da0ca2364c5a106be35141d688a3095e2a8411c85cd0aa61ac44e588a70b4e3b142d082ed0b26165c3648505086a14bc4a248a78b421ba435f8d5f114d22960df8326914707142d0835f1a8a0eb445187030dd2357c35f88a50e9e0f3c211840f0a12229e4a589d912d522964b48435114a11c2451c3cd06820f2c20784030b4235141d685cd0dd21b7435f88a3114e136428885b8914f16844b484351a3a229624889629147253c4a5850912a121e6146832690e318e433b86c1057e0f7429d82df0832154c2bd48178b463c82127c34f0b421b4455086b30cee28c41ef83db049e3b440708dd48d87123c2e2435f902e245c1af878b114e22a41d685a70b761b6c361894b10fa22921afc817122e0d7c3c588a686bf0eb41af8817122e21e4438878b114622a42d38e7504960eb432286c305fe392c1768ec490e3246448d891d10e2169c4fb8a5690f31e2c43c44ef896a15542774917902e0d7c52e85a3122e2a6674e82010b7e19646dd88f093eb168c2df864d05fe162417689f4922f24742d382010b761b8435484a3091e245a52ec81714ab3a744af4a3b847225fe2e18f18913b1b0c4a547718d521a5434585af0ee1205e44e88170f1625fc3be85a1075a22fc36886c1129621f445e47718866123c3b8489d92fe1e2c44e88829423165c1924a058b660c4a500c511149927f632c8dba92ff27f409882010b4216fc37786210d16073c4bf844693fb227410085a11e32123c4b3420d81fa0bac068820c915b16847804817913a22b440b878b117d205e44e88ad075a28044fe85a1075a2a84146881694031e2c45d49fd94ae0a3440f49f7851a28ec72549f59d8a3a4a4aec1b3064922b61af88ad12ba1f9c09885a1144624a44bdc24b0ed9257645685a1075a25744fa8aa1051a25ea4fac1310b4217343438eb31425279e18283010b16161422484cd0b6d25763f388ad92ba22b24e9c55512ed25762d083ad12ba08e437786a90402170c25149cb8a3e3cd24e1cec5154125762d08a9512e516a62d4880090c321844ae49bb88320b7c2bd44d384960d3c2d086ef0b9a1a2c3588e9b09a5261e4c388bc93730cfc7a3476d8eda16fa4c4c94b124d261e36887758d82252a284c52b110e14242bd87751ae925fe21881a1090125ee2d085bf0c4204c45a18a548e9f00bc00e874e929712d42aa853a9257023c4804755811e343c15e4679811e1bbc33c83de8e9f0d043384749809e02ba1afc7490eaa1d3c1af88f990f21df4454435f8e9e0d7c47c867b8b4616fc326865904020c8c19782ed05be19ec17f48f986460bcc496475790520c0a3a7c35f0e921d543a7875690ef030406a82e707920b2c00e80ae8eaf1d5c40bcebf11191d5e3ab877d8b4e20023a7c35f0e9e1d243be47e782621f823bec5a104021df43f381310b7e1884326832303aa0bb4045881706051f9e19182f312691df63f382010b4221dc05a841d06460be417982fb0efa232c49548778b4e39f410086a90946123c4a548298b1611223a7c5a10e921d543a7889d144620a44bc474f8b420d7c3a48755075a227443b88bb0e9e228243bc5a110ee16fc0988621159e22160d0832690ef16844b989550e9f1bbc368834f0cf21acc1ef874f1db9205e11e82cc8fcf221416f867b11e91abe26786af0b711d5e75f88768e9f08f404582cc8cf708f4164444b88c6311a1afc74905361d5c1af828d0eaa21ec43e844b1412279c45387e7140a080446589d3083a2a7c33d444b875a112c2d1874f156e281a3a7c5a3075a3a4c2c08f1e88971f7c55b895a86bf1d5c14d87490eaa1d3c456889d13e622fc098881710f6232c10089e5069210741af844a910b04c4786888491eb04c478689b29197022429884d909be0d0412a8030915b22744bc474f8eae1d24456874e915f2ccc5a581c915f122b62d0828d0eaa0eb443e8895113a2adc45e489d8b422a5244ac13116b522262ba84de910f12dc29584da910b08045bd474f8eae1d243b0829b052e0a341d685a1156e14fc442874f0aa614ac58548858b422adc29f85530e9e14ac3ba474f8e9e25da43ec4b70a56136243dc44103761202436c2491d691ec620183c88eaf1d5c14683ad0f62210c40f886193ee16bc4008a08908727d42d78801140520ce2478ef31d651ec63ab828d0e921d541d687e90f6120a645f89f3142e04c41a7843316591fa640f85a30fd204c43f089f3069e3a8c22548018b762da436d47e98b4622fc5c588ae8f631d5c14d82970e921d541d687b11446284456e88b88f630a345a381310f6206843f08f5713251f862d18f0d1cb11ec63d889ef14262b8c56883d915311ec60988f0d169d1de61798ecc8eaf0eb43a4828d0eaa20cc3ab87790fc216843d847e192e2148446547b1954221fc4b1879584021e062478f188ef31d5c2d08a4c8ec30ce420583c88eaf25cc40f89788eab06cc2408a5508820cfc14d83c90186034c69d80a503ca) (ReplayFast.packedGroup 6 0x130c2cd469b912e114c1f681db06510bf60ae8e9d03ea0eb438582fd02063afc2d186e91abe1c5c4c842fd875a207c146832b0b461b1c352869b0112114c4c8894107da013405680c105fa356a4a0c419091a128234dc3ad0d3523761468ebe8e8b092c12488c48e1b013407980ac8e1707d474e815d12a6040c1958ebf1326114c75f81230e0e0fb40518941004635141d6887d0e1a0c64164823d04a61c2c1e7802d0682237426c80750ace16d42cd82ed0e8a0c0c3218d0b1abe12343f48471086e28524a9c5a31d3a07d41d6869714361ba46af8d05142521fe2ca859110fd254644b8322929b008c04482f312620c944a68d07129f029c1f6494d87da25160ed84529263100c0fd83cf067e271a497c023016e1d3c44b83ed079e029c38545438b3a150a496c5a7049626ca490c41d094124662c5853e9137040c3838f8090d721ac19348978e9e2dc444d487f84d6143a438c8a510d70a34749432b8b3210ec21e8897065520e62c38d1c8f6f165c19147758246169c4d946af9b6216ea34bc0b70e9e0fb41e780d50186034c44d80ad0032229229fcd5710760c0a0face9d03ea057421c84810342291c1d6845310fa048c29f888312ee2b3c3ba861c8a7f057474e81f50b4621f452383ad0a7e261a33dce87159d140e0dc85f90a05150e40085cd0b0a20e20fac15d148e07d421c84811d3a150c2d1867b0d2e08e429f889f0d5e148c437453f887212040d085a30a7d1a5e33d84af02ba291c0fa843909023a742a185a3075a1a5c450887504961abc2e686d10a221ac44388edd06960f64227889f08c202d410288268d2f057421c8a4709023a742a183ad124119ee0ae8a470872120474e8543148e22ec2d182010f02284a2a1c1a111061efc29fc6ef0402187c41d81ce84731edc2138453009a0fb20fac5430a7e0edc1dd815d087212040dc887b148e02240fa87070d2e168c04483ad0cf622ec3ad82388d2f1e8434b45438a7e057421c84810372291c0fa877d076e02242a1873f10fe364c25785a7059208f4689886a8473364c11c82c90aa608f42bd85110c31150e2ce83ad04023afc51d892e8a7f0574523853f12320eb42a1888d1243168c37786a90402128c2478a130b8608e22a1c439075a0bcc76285a30dd21afc55085431d2628842558eca92331df429f491788c2114243bc40f0af514fe0ae8a470f7e14fc4978761075a08e440f85530aaa0a3443b83230b26165c17c889d126114fe3df82f302ba291c1d6869b0a7d23b621c886180a2114a34dc2f30b6f3b1440f453f90fe0804191828d12fe14fa1afc69b167e3a020aec15d06be21821efc58b1e5502de20183cf068202da1afc35f02ba0f7c2db83ad10fa1df44ff8a070d8b123446445b782ba0f7c1af86c50b460eb42db89ff0dde1a7c421cd0513f116de2db83ad10851c2e04483b50e1600c2421c4af0b463a4c14685a30dde1a7c38bc8851d0116de2d385a30b9a1b742db852111d91b160ae884307bd14264a585130d890f7e1af815d12ae35141d6848d0e2e245c1ef874f079e108c28449179a8a0eb41e584030a13103c28488c912b51c5e0ae835f12ae12343ef83ad12b22a8449686ef051a0bcc34f8717065523264a58d7b0fd1229e50b8d05143d228e69b8f328ef31de41918593113b09bc287489b95de0aa2222c3ad16c9093e326844482bb0d7c0ae824e912b15e47c0424f875a2254127877d143d22564b68b6512f11abe43a891b117505761af815d0d5e35143a783cf081e0f342118509075a16844a783ad0efa229a381c1a1051a0ca2357c15d0d5e1df42d0835f004635141d683df07960f34201840f005e00b428488cb0e0610d44ec848d0d3e1bfc3f48d1d13e11fa62aa85ad0b891c0e50e89ed13ba15541a4841d19a11abe0ae835f004635141d683df07960f34201840f005e00b41a085091196136428886af12de25544e98949091a0d2466c46af913616e44b5889d0db5170621a88ac87bf1c0c1af8b6e82bb05741af83ad0d5e1fa421a85a116ca25142578239103e1ba41468d5f08e239242e081a107bd1fa61d6877d12462514364c24b13e91abe12785a10beb2a544b744458b0a0bfa1efc8a31a2d093e2d08b1682bb17d41af83df049e0eb4381815d01560b3411e89f4849f0eb43be82af0b42245c58b824f13d90f7e1af83ad07be1c0c22289af12dd1a262138f80888b169c1af83ad0e06057405582cd047a26fc4b488c9095e344a1efc3ad088a25cc4aa896f086a0f7a222c5a7088a12bc5b1894d069e1abc29088c8888b169c5b1896887bf0d3c22286890d6619dc3608a3107be392c11e808b051a0b322fac35f0d9217d43f4874f079a0f3c211840f1a8a142406980c3038a0eb4109889502621f9c50f8b55142d22562d0896d12f225d4100848d14022fdc60184e318091fa6364835f0bea1fa409883ad123216844bd8b3712411fa62d083ad12da10d43748d5f1b5e11c22fac6c9038a0d7c0118d450e060f2c1e680d50186034c201802f005a0d040df88a50fd2232c26e8de704262d843f385f48fd30eb41af86c9038a1c0c1e5889502620f3401680d3114a0a343f48919966e286244ac5a112da254c4b88435069e173437486d10d0e357c33b84491c92072c1ef46c9838a225438185a106be35141d689190d921d3c1e78423081e))) (q (q (ReplayFast.packedGroup 6 0x27e24fac1b313e927de2aa8a0693eb3d544c649f381da10824e9c24b0b09272e1d989c78cb617824a6c0ed0c7908d611a894c9387029c0f349bf834207824dcc24b05c20ae24d7c6e91abe16bc6de846f134706841768324910b3bd468245838b0611ca29ec48d0b421b1c29e86fb1d85217609685cd11721a1c5ae453d8dd2357c35f8965110a14f2362c24b0d891e76246848f10b919560d98e83090a19543ce49898da212bc784417f82f605fc0f04987881e26e41e7497f83662caa30cc59f0c3125ee2d08d37146125d62d58e5092e3034c217496d840a27f42df496b881a0f2a4a9cd5f08e5251e1028f18871f0d2420e8d67071d210e3ce84848e0f065c72f45c192a61c1c2e0478b8d8e1bec2e2470783661e2c1928599090a1d3c2fac40d0791170638385c10fbe17d438385c11086257c4a989550fbe10d44bc89471a39210e2e087070fbe2a523bcc12d0f1917064a9877d0ef2210c2d186ef0d3e17044b281a1064a0bcc4b489848b83170437786a913e62d242468eba90871c1c2d186ef0d3e28244f483af108525a61d789d88b0b16fc32682ff0b0a39624b2c4351e091c860308f6500060664390495392a61e2c0d9865512c6127242bc46310ae282232ac0c50ca9258e20383b707c92586477832292b702141924959971a311c55d8c7b0c562f9a4a9c49512a5255e0b3830c8ce300bc00e84bb0ce1254e383815d07d60f9404180a70ae613642cb84bd097624c4066895185520c8a4a6cdbd091627ea4a3c48b12cd21ce34d844e8e0f229c383479d881a12723cccaf30d4d1e1e247848d12c11c1e24a870710fa21cc4a3853109b216542cb84bd0976114c19283cd027e051c04280311a7603343c887870f3a1e642b2848d0aaa0ebc6794947892a21f4383894d08ce251c227494d892a21f4383814308a6251e2ca843b09b20dd42888567128a25e44b7896713a625245728976928b16745264873804621ca4a0c325064e021c477493f810a021c19349338176031410a8ba8926323bc497c031035e0c92496c9231b7a247a477c2f905f600c2465c0850106079245cc5a31a6922d649f83ea85a30b4415447078e0e229e21c8727148e06cc242840d0caa1272452c3af0b0d226e24589fb1a09225e02c8d98911712d42aa8ec68e0f1c1c3be87798b4621f450e8a1f096a155436889910d821de2383c77d0e0e222a442c28d1109222e24685a310fa21cc3748d0b1116161c3f483af13e1222e2d186e91abe16fc326848d132e0bcc19281a10c6e11ca440c14310f7118422a46378862162c31b4879875e2322439c3e507d615cc26c85950b2e25141924871848a0bfa41cc49114811de646e853c8e171464526450b8a16141c20983708e0f0224011840d0b7a126c32ac0d11ab5161e3748d5f0da21b047408f2b0342161c43c85408c6f23bc22942bb8c6e195419781f70646079c146808b05751b260988ace8d8b168c2e686d11aae18e418182bd01162ce234bc6c70ca60cba2f9c48f1ae1140e15b83048207013405640238046140c4bc80230a06040c4b6859d075a17ca2fcca7f0b7117ce3748d5f1a0a2592281c0230206168c1d6877d1a32229a081c02302060cae74e89788207168c011815d148e040c21c848103421df44f988bf0dde187c567812302523a7c4348461150210744f242fd8b463a1a11cc25504a600c20fac4df033b15d4167410382ba008c523887b0872120404483bb076e040c0fa82390fa2114c22783ed009a00c40a48191031a34cc0ce8881128e2594100848f0be5067617c843908a60fb40458123034206742fc8322833b168c580819c83eb10e411c87d10a0621f4229844f07da0134018814905f212f40c9817d09ba166c6d4830d0b69067645c8873125a22fa081c15d0872114c0118a47090208e43e88089076e06e421580d703f610641dd887b08ce05140c9817d0062067449985a302050676134830c82072a0444540b7891a22d2011c1f5016e3a741d6802312de255424688c912ee21f43df8de112cd008e0fa8e9d016e0f3419f801d005a00bc1e584030186008c6a2815d075a0bf40ce89a308a6050c1958697051a040c2d1881f1d2612d4510469784ba0b342dbc1db064d0cae0a188cb08cd06760fa80b70796168c1e6802d01a63a741d688a5051a0cac40f819d13de21c42468838865707d405b83cb01a60f340168341067e05741d684dd047a114c09185a30b9a21c46ab8f3685fb07d405b8e9d079a0cfc017874f079603541548341081e35141d682fd005e1de42d186d10d821b244c442fd8b4627bc50d848d1a3a10dc509410388ce14bc6c483a8816f3a740fa80b702ba0bf408187071f021c1c4b7848d11060cac100845307da048c04584a31d5e075217ece9d016e07d44b7848d02ba0eb4464897705fa16dc2188f2b0d3e1bbc43e87be8b6f24d417984c312990bf64b783ad0d2e1efc3748d5f1a0a259a05bc2fd0b6e02da34dc4530286119a2dbc89b02b902de17e815d0b463a740fa802301120eb405b859908760f3c211894f1a0e270c0fa815d08760f3c20785991d3a35142db887d10fe264a2dbc1f51d3a0eb44a886c4816f168c1d685b7016e264c2e686e91abe26441ef853f0496241205bc0b7125e0be434d45b7875a0bcc4a689310d36130c2db86c594361b1451044c38b66) (ReplayFast.packedGroup 6 0x9c453f831908c60ac44874aef9036137a56fc48d15bd28ee4a28a3b0b461ba46858b2b15dd2ba62bb82eb07ca03545274ab18ad2261c1f24aad8972137426c8dc9154f159c2a6467182ee19c253ac3bb07c925e61e28e8a921b2b9c6718cd3191624341c082e111a923265ff832d1915089e2b983e4844b127c1968aad18fe0e046424177919212e425e8227014a02ac041817710ae00c43c2877d172d05de46484b9097a163c2cb8595044e029404f80ab10fa298404183cd02ee144426f82c712f2118c57c80cd044a10bc2b680d504e229fc18c8a0a844b118c288857b044a154c16d8b3315f62ac447240cd9a7600c421780cd161505de05588c90972089c1e6859510fa29840bb84d7058e25e42318af91972323466a8cef15d2339467e831f07ee29d4072816d186e1e1c2d48afa92f338845ee857a82ef089c46484b9097a163c2cb887d09be05dc2ba82c882ef02ac1e680a5013e020c1618efd055a267c06880d505b200c424d842f06e6118c53f831902ed232626e82c513a613641298227014a02ac04189790a2225145cb803110af11040d883c10bea121240dc38f0d0714444a243c188fe12041e481b11a75089e25d84d90a2202ac43e822706720cec59f88c8844f21f425d84dd047a0b1416384d90a22274c1988979087e15cc1a185670782206c231858b128a215c34181d903b611ec5538b2b0216334c6388cff19c633dc645804300fe089c02e83ff01da3612341c481091212740f681e10246111c5a38682969306b424049798a2202ac464c945071f2cac1c7481b9d561444464848108c607644a28b49103625e25a4c2ff0c86342c56e8c0115de127c67d48c9875a14442448945169225e4464897696930bfc3218b479a162d0e56e8aee967f381c23f4b398f9625d43e6476580062a7c3b24b3789da23f259ac8e5083a23aa285c5910a152cce552821a965b16cc511859a9657123c4de4b258a4a146c4d04ae585c226945728942953f2a7c5438f5d18112c6608e859a95cb091457242b198f6308c1588c6895cb305c60a8385150929fe53f8317063e04640bf490d921a086a511c2f5163124a60318a22921f32ec486c90d0aaa243a317c62f128a24a42aa89268c5f18bc48a8ae515dd2c8e18c815f82be066a56dc31f02da170c6188c8f15d6319467d80ed0c492a7e56d8a9e963f34042e18cfc96330bdc0184b17880e10ba585c5650af52c166358c49171e374c5da4ab1956230ec1458a9c95630a041418ab09603000c3b242db85b609c257dc48d13b92be624a8485035a127420a84070af52bce5db8c6d189a374c5c94aef8b8a16b44e6421b8b4e086a572c6ff0d52342c250841d13aa1684374417798f632bc6568c471846328c65d8cb707e603b4040817695c710742544adf891e283a3e7c51b0f9d2b764e78555139905de276817695b70a1413c8a9295a315bc1644acd957e31f413f8c4a958f341c018813f08a1058618f831902c2066a562cac5136928ee4b7848d14752b164d48349134924e649d8939069224da55bc0ab07d12ace55d806916212abe2cc830e954b2674248899a954331ec1968be6953f30d47ae8aa4871f26d44e289a9071e269254ac0c301a6085253fc2f7061d082e03a820b00ed29761058b729403280461a828315491ebe00187ae94af118c1128ae90daa2c7a526c62f091e1ed2520c51b0b7128ee317894912be25541c7896e93fb12344ff89dd13fa27b2518c363194927f620e89fc944701841864a19888212024abc31f12ad2806140828b152527f61a48ccc93eb12e414f89d38a9a159c26c49bf886a161a453c28d114d254e0d98484923716b450a48a7875a1502380cc11185214e460f41558b5e055232ac3af13d514f61a7853c8b8319345bb458792a61ba229fc5af137e171229ec34d13a10aee74e82ba8a6f16745c542bb8576170429e82bb0b8225cc2d18537114e286c246891b14250aee74e82bb05e624142c3853705760bb42cc859f049614fc2e64587857616642c3865512dd13062608700923710dc377869f1235055634784370922117c0aa8316937f36b422f49af85fe06842c58472925b167c4e9491b967e11ca48cc9bf1b79171e07585c6911706844ba42bb857620ee2cf8a948d77167c12585cd0c93355c41d830485770aec23585370b3e161c2e686e91abe123419281a1125a11cc12584311231161e2cf897912ce12bc377848b086e1a7c4d784708577170429b8587064a06cc50f849512de248c12582bb0366283c247896f0246050c0a381d7060a218c324820517fe1b045e1844d1116097c2618a1c8b0f0c940d989908577287c491859f11ee0b8415d86b115f6148c4ee888112da218a29bc5c10d7614dc29ec2f3132514de35d85c114061684511895d1436161c29e8537135e284a362c3ad07c91aee2cf89fd0d7624a449184af0b0e26bc48f46bb93fa27d435d82ed05e6265c4c8859f0dd2357c4b281a10b0e14f429c86c512691aee2cf89f50dd2357c4fe86bb143e25944cb88a583423d5235dc9f513fa22942cf86e90d7e222c36886b31abe16fc31d81c5064a06844b2896f0496246c76e834d06a63b1412589b914960ae429380df0126178c35d48a58b3e22944bd824b12dd27f60d983250b3219524fdc48d10c527d650484af0b3e27d44ff8587135e)) (q (ReplayFast.packedGroup 6 0x8e4179895b059a137414d8efd0b2a163c0298031035e04ec6f5405385e605040298183062d16de24786ec871f12ec411435f9ec629cc52d8a4883f727344d2851d11bd05fe21d8452816321f405840b58ab61532058c0b1013202d40bf83eb07da1d3c0fd88b508721a6a0bfc0b5057602c40bf891106be10e4229814311be250c42285a312d90d7e4e78943135227142d183af071d05fe05a82bb128a2c942ce88db0e16235205ac0990972208c05a80b1013212e426e84d9038a15cc2b3854d1d16371c0a388ed009607940f3845502fe16f454a819711ae05b456f8cb1157a299c58940b5897202644118e770162026405a84b909ba136437186590db61a642b3854d1d163bf46e383ad028e23b422981e708aa05fc21885910b3207dc7a783171b763cac46840b59cee1b7425c84d909ba0d7c2b3854d1b8e051c05a435f8972137426c85670a9a3a2c77e8dc7075a051c476845303ce11540bf85910b323d3c18b835f120502d637086a903ce07dc4848ae3120d02c643e80b11d3a02d415d809907d60eb40b0838f939e1ba435f894b139902c674e80b502c21b1c37d887d057616dc0588e910fbe0e3a058c5b71d3a02d443e82bb1036208421880b1136920860b086c70df60aec3efc47f09122d0a2dbc0b51d3a0aec3a787df0bea103c5628463109502d670a8099104212e405a82b100a2371c55340b58b6e058474e809903ce07dc4d289a9083a02d246bcc990b8632722dbc4b91d3a02642b985670a9a3a2c152874f0b6e235c26e45b7810e2e5c0e281e503ce16f40d781b300620f1c54a816d09ba012c23185b692373d342bd490f8b7a0c9243bc42310ed24362e18cf09217078c6e281e491af01446e348ad8792215625d84d89097334c2e18cd69093026442a48478af20fa241ac1b114311f7e3a783c88e0f035438347c9840a2ffa3b2c0bf12e11c860f781668c530344314470781860baa338c03f14dd0aae11582aa8cab2c446578c97164e0f644e8462f805639022dbc9fd07832c745738cd314ce33da1b9ca0f0caa285a16ec3cd09761372158c4b909b905de0bb8b4514a205cc59441ad820e056a0bfc74f078d05de0bb8a6302ea2dfa0bbc16f02e229f204fc5911a0e01841894099813e02640bb80a5010605fc6e4825310e6166421c8d070652000c5cb81a11671027e04c817f013e1664439417f94c2020c26e84df0b2a12ec25e84530286051c09f8575063e00c40318764813f0264041804f1b9206b4129815f019a027c0ed8453087a341c06581c2819b12e44e9409f835a0b1c129809f0156013c04c887d010605fc26c85950976114c09f80cc82ff02640d6815f04a6159c6e4804f02fd067e683887282ff020c24a817f08ce050c2298d0700c6067a0d6c04f0132095c015822902be06b453081d903b6070c229845503de164423380a1033106b604c804f04ae12f426c804f04ae057c2b382291b92067e0e2849502fe119c0b681430e0e07840c08af30b862c120bfc455028606b20afc43910e502860508318813302640bb817f02be05dc0ec819f142213720cfc1d9058a0c9a0bfc9f5014a027c055887d0106136426f8597097612f416282c7065206bc066415f8ae602640bb89f510fa05fc26e8597097612f423180a514c2020c0af8b97006206bc19482c31dfa067c5938a9f11c9067e18f813b121d057e05280ab055e2984041815f192e2aec5f38caf164e015c071819f03b60ca45d985750ace3bf403e8c7b19762a7c1fa863c833f2f9c55d819f0e422d64018817510ae211c424884b07a62d920afca6101060c7c18c815f024604ec01887c90fc21e120afc15f03360826030803082ff02640bb8463058a2984104817f15762f9c593819f16b205d4112c8350efa2132104c2c50b6d061e55d8c7b04fe311a0bfcebf063105de55682ba82c3168c3ef41218b5e246a058cac5115902860c3831681332ab4158867102ee21f404c804f04ae12f426c85110162028411383b70aea14440278257045208b46e487af14c204840b0859108fa118c3d7808302fe159c16e80d7041206b618f8a0a82ff2a8418f831902fe0c5a0b0c229010612040d680d70ace0b72090ceab045208f4231849d01a207b40f989590aca05840918463024226f456e89cd19ce2692090c5b90db61a142fc893d1d6624ea058c04f14c23a9405880bf018603c40798373093a089204cc87d02ee2ab43d782b10ce2298404184dd09be165425e80990142029c11383b7006206c424088d70b2a06c4240859708c6127406881ed03e609c4090895902760c7a04cc59514c2242c1e0847f0902026475583c90a8a076406a840305d609c4317846315b62a82485c489121a15d4317c5110c5e15cc485490d88220dca485ca61128a2b9446f48d785d6034424e422588c6232459585b90dc61964485848f133608942478dbb11ad242e247890a856328ec158804f155a19c40bb887d04ae12f426c80a114c215cc1f28eab079e34c406a840f05d6118c48685c3154a33ec575838b19ad24364868add19fd28ee158804f155a05dc43e8ea5016202fc06180f101e63d3424d857b0a22118c46485c314750ac626e84df155a05dc57780a115d22ab426f84dd0b2e163c55880a702ee12f4338887d0ae60ac2487cb23063d0ac6155858f0b2e0f9452780d51a76) (ReplayFast.packedGroup 6 0x1aa410384a701da0cba222c7a70b4a16ec37086a900061b742c78591019e032c2d987f7093a1f2c10d8555027619542a987f90f6a1d342308e830fb6152c22287f08dbb1b7405e80cb042a033c030805f093a1be418d870b971e3d8455e46f98196018c00f89568dbb16942c880cf019616ec37086a90e3a1c7c09d85b30e261cc4394849d0dba3a0c39546dd8b4a163c2dd821b0db6154c2aa86990e6a341434dc3ad0a951956032806318c2338c23487f70b661e9a320c06500be2b5c2768aec8a07050c48b410f821e041c22344778aa6086a234c4ed10391126032806300be318467183130dfe1aa43b884a10faa0f0620c83a6871f08e406780cb093a1fbc00f80150e72053c232812d16e90c4e2d285c509da1ea42d9880e8533123c24687f08473123c3fd4221891e1e9a105c4611d5908261798e5c83f70d8426e41f59cc20a7c3db41c381560faa0d8c0df14ed067e2d187be830f01643204005871600e4035400182e600141c284f91bb2003c0008e308307012c6b4417b8d8e17343298d570a060cba0aec59f0d8d01ce024807282830b54774413b8402128a090c08301120faa06ac08501121212066ceab1c420f92058c5970b1e0c4204cc6110bad01a62d3812080b710d4224405390fa0264058805301aa016c0a0825304aa01a40668929033d035618f814303ce065c22a40cd8f4a02c404c805b0282094c029806904aa067a04fc271061901a646581431265016e02980b100b601a4179895b00ea137c26c823d04aa165425d892f08a61e143ba8b9680eb12f412984da80d3016c05887a509be136412a82530411016e02980b1013215d416582cf010e3bf414d825500b60c7c03482f308ce027c22740698f4a026405880530aea0b2c1678255010e3bf414d805b1a0e119c227405b8286115422981e7030216442cc8d07032e0c4c3d2405390fa02c404c805300d2016c0a0817b04a6225416580750275016e058809900b607d40bd80cd05960e3c21582150356079419281151db103361608725061501a6029831f0162026406a814104a605ec54a80690596033409dc2ad01822b4a066c05301aa12e426c8099016205043d7825502f62a5449982530ace3a2c0668979006218c441a40cd82f60f1c0168ed903ca01de0f481c280d302c412a8077055e02640e282c11de215d42b780cd115a01a206ac053063e02c41578099038a27d40fa825504a601dc09d82cb1dfa0a5c0bd815d01aa06cc0f28ed9005a215a06ac18301a905ee0f381e302263b620aeca950dd62c2a06ac469063e14442b980d50ca904ee12a8077055e0b0477885750ade01a40ae840d115901a6234806881ab11a418f85b90db61a146568b11030e325c1eb8ab3118e23a43bc88e680d331a46568c4716222aec65d82210a721be2029c0990162014c5cb806902f6050403a825304aa07ec1658087055a03541f583ed0ae6136425d8a4f006206c409d81e480eb12e4411406980a605b40588099038a07ec16582cf045601a4105823900e9082e04c80b108c6021c5cb82991c2a159c745820b158a212a11ac2f70385082e20685bd078101a6058809903f60b3c12a82cb1dfa014c0b682af038a118c11a81b3092a2b7c6458c61163a2324034820b15cd0f0652e81e283f7014c5cb816d01620abc04c81c5111234941e0857509b212ec2bc837503f50f0612982550aea1364104c5970976256c49841fb83f6295a029c16d01620abc04c805302f6050412a825304120b2c0438efd07d60fb42018463046a208c25d84b9149e267c739438f956e15ec43b85471bd10826424805282f705b405882af013227d423183c104aa094c0bd82cb010e3bf411a838f041108d60e281e503c6242c69e8187156508260d081b3035e1254018802300061f2c11a87cc82f70abc0e2857902f6082455b43c18162016c26f420982ba16f4485405b8ae63e02029c16d01620abc04c81c500a6050412a825308c6016c70a807505963bc40bd83191216021426c85970b1e12ec53f8209062d01d677082ad0182035416c807480b7026405880530282094c0b681c500b608e42ba82ca8473118c1578efd1dc20ab406080d101aa0b642b98de7093a1b7202dc463013202c4029814109ae14441298255047a0abc4e98573010e3bf4770856707822c446238c7b00b608e21e0ce8b075a118c0b681c5121606842de847712f206c4018805f0782293223bc5b90db61a643708463109624e45a9858b08ee26dc4d68771133901d6217857a80a705b405882af013207144fa846303ea09540298b1102f60b2c63d8efd188e016c11c8cb905022acc03a8f4d01f615ea11cc0df0ae6159c6578c9719760fd401f83d90dbd05ee2ba8d251de232e455d8ab30506311a029c0b1013207d4129825502da0abc18c890b05e602140d7823905963bf40bd84d90b1e12ec18b806100a505ee04c80b112160abc0b689f508c607d412a8253010a06cc0c1849504720b2c77e829706320bcc0e284d70ae6159c34d893102f60ddc0618de70dbb1b741e0c5c307811b766478aeb18ca2c84034c27f00d105ee1a184170b22297418b817b03cd1a6e02f80030fa20f0448687cd075e1f1a11cc1c50aea15e469284d9097624c41ba800316021f3c52b418392d605720a0c2cd059e137417384bd09720ab2029c2f312b6))))) (q (q (q (ReplayFast.packedGroup 6 0x18ae141828b0512301a239c43708e5189610086968c37021c0428e0c8c2b022404385508c13022404284830192031424e45ed810e02143d68e0d0f8917ae21884528b8b16ec14d89608b7700c40dd89408b5712e4016829f05f639847028329081e06ec1e3445b810e022470240f3853e116c16680f3015d0c0625e825309b9049617881250601169e1a78f328b4b257c1a789548b0711ec696453f8b120bfa276c5ed004113a62f6806e899f199432e400581ce0012264c02308fd12a641e824b10c904b6454812d1105129e14d8328828310540a04493877e296223bc1f10649111e2238a39151d111e223827f04f6306a223cc0f050a30f214cc4371e2102d625f80b484eb111c13a829888d30f8c0268ea48893156c71b4447839a0a62222c591155d0f0601c833507ae3dcc1c7c0db00d90db616c82ac86cf0d9c6138c7d04f2312a1b3c367050e09f461a436798260a046044365891a342c6af85830b890d061a584ce862716843634307860e316c66d84ed19e90c1e1838c5509c63172183c4e709ca337216bcaf7166207245a242999606071c57e427583962eaa133c8fb119a092c4624265848a091c4b94251807a0adc12881b084c709d4138830704650986015814882b704340ad4239821a069a11bc237054d088e23581be844300cc035421b8cc617aa10bc0fb1c4d081e0f5821483af08c416b826e83530464390419b8092350a0c5c40b06720de20bbc1a91de21372087c0e50c7e01b2067c3ef0841032e2ca8481090a0d042fa40b9892602e2050c6b90df902662cf898880c301844a081190061019627684e5194d018e15182970575015601a8109038e038c0d3809900d500861fb833706d1007e08481a6800f12e42a64003821e001c00f802100aa000c065806500c6123c10d8553063202842cb82f30a1e1eea065c01f00420c7c02a4003800e007c0108055063e015406780cb093a05b40c98197091e11dc001806300c2017c247821b03162e1c5e78a9d02ee2d420c5c06500c213b43208bf7173e2db40bbc0e314ca00d451a41278cc20d5a02acd090db216ac2ce80cf01961274032806300c2015449482210e12086c5c78ca51892129c1ff845708d2088c13040bd897e3982010c01f0efa1e3a00fc10f0f521f0403180611ebd001e00380cf01961274032806300c2007c2ce85a71cee1b64010848f1ece338c6308ba516ea115c234810702e2055c11182668043007c73b86db0d0a001c06780cb093a02f4030805f0f1e008414c8e9f0fb6049c3948177025a083c22381c508621b72093c0030f9639dc37086a900ca018402f819b03ee0f04254402180060194031806100be338c6308ba515ce2dd410d846907fe0db408381710cd613e40ad401f800e033c065849d0ff60194031806100be015424785af1ece338c6308ba516ea28bc388803508ae05c40838739033607dc00f87ef1d3e201425186a50d461a641118d051b7a0cdc6fd8614803f115c2d7848f09461a9435186850446352c1998dfb02ad00560d98ad8800f033c065849d00c6018400f80150042001c0a8814f038a05b4093848f1ece31845d28cb70316000c5ff80e30c5618946458c2f04ae0abc16386d51639049e00381230f1e1f6c3f087fa800f043c00387a700c6018418b82f30f69001e0038299019e032c24e8127019e032c24e8f67017a01841038739174a05cc0eb4207819e032c24e8cb70286033c065849d03160992093c1271ece16bc09180cb00c6018400f801518c22e9410381c5029206fc0b68bbb1bee18246be89b304f6098a103c061174a032c00f8015040e05240df816d177604346fb86030c22068a103c061174a3d9c0a1820702e6038c39585af0b75081e06580bd03af08545ff41279ece16bc03087a1174a049c39f81430e3205cc3574127838a075a003c0cf019612741038007024d075e10b861a800f3d9c21c8481021e018411c80070eb6399c0eb8ba50e7205cc5ff4007838a32dc003826584ca2ffa11ccf670b5e10e424081a102462d3c03184390902032c030801f0472399c0de8f5f0e8508e60308ba5003e00540a48e8303ae2ffc0b9871e824f043c21c878f09020684091806300c2049c3d382ed062d081e21c80cf0196127424081a10246123c10384c90ff5081e21c848f0db9049e18086dd0c96187c567410f8caa111411c8b950b4a043c22487ef086611743638690821f111411c86550626033c065849d017a018c5cb810f024e118439c8215040a2f3a093c6550472111406780cb093a043c3d485b3101e0d9c0318061170e0c4c3d087110fde0e3c0b6830d1efe064c5e78b51040e049c0c3410f8caa08e422287a1172a11243f787a908661c442d280550b66203c1b284ed09d2171429f86fb0dfe1a1436986a91d66043c17784a302663c5a224c445047219545cb831308c2111411c80cf0196127405e8739042a081418f8be88627033c065849d0b2202f403280630892338c63087ef06261bfc354813b0eb6399c39c82150f91195622287fa847308e4222c65508891b763a68e830f6919562d28800888b1114247878e888b033c0658445093a1df432a45bb8b761b8435486d90d1e1b6c34c843712ea3414250845f00fa0fbc44b46558b4a16ec37086a90276164c2c8873f0efe3a0c192888b0f21129e37186590dc2) (q (ReplayFast.packedGroup 6 0xe04705803909d11e4e29887928f5f0a7c00347a98b26165c28347a7815622d219ec33d0a1d1e96227859509b91e86785878c8f3f167c451479b81ee379a1f7c0e107dd1e5e20783c68f271364737879184aa137a1f7c3d507de1b7a096c2fd0ea104ae3c8812d025604a44af479190b6209c098883c8f1f080478c478988923d6405a42d799da33dc58e8ae707aa0b5a3c2c437091611723c1c13d028a00c2361c5af0d851dfe0f682148ef30fd44f9477580561dd2285c5950a151dc613f8eec8e3f0fdc7bd463387221dc22a1c3f10a8501260c880488b0b07ac2c2419b83d618ca0bcc1790335088606d8220871f00cc1c7401f838e007a389c1dd0e3d060e1cf871280bf017c0c1477787ea25323bac01910ad142e21f850a89870bd4261451f8a3e21623b9c33b08a51dc620286ea8edf123c4eb476b8b3a168c4b7476980a235a23b3c0df14a51d8e23d8d308dbb0b642a38e5a86270dfc189437986f21b74662475f9eee328238ec58f0b2e1c72250c4a108e21064362475b90aa13642ca84bd08a639c445944fb864213ec47747598872140a3a9cefd06450d062cf8515095a34dc1a046dd8dba337a342c6851d651d4609881ce8e9b2fac5c9817315811d2e0478d0f057d1d1e25c8e9700a51d0e1fa8b1a8e832f1c5c2817315251cfe2d08e788e7b0924268442187e2108239cc03f06aa086c04944d18b461b442df86b30c9a14fc26846af8d5e165474647378b46217238ac05d0e29193e32785068e6b10e4324473396821542000c3f1000101560ba80548d5712e435782b11e6208ac02782c50d551cc60de81c103e211fa19ec33d06e11cbe2988a3685130a24266806f1ee20d62396c403078d1cae1fc8eda8e53078c02681e08e4b014402781e48e47015c13f8d8c8e43044c0df471f81e202be02680ae8e3b0cf41ba471b898e1aba38cc7190e3629c413d8bc48e370a1413c8a6c8e332efc535827f17791c5618983ff0ba1179e01f80dd0392179c0d34713832209ba388c29f059902f62ad80bc8e13157c70446ff805a00740a446fd8112103477346f9891e283211ac2f304691b8e2c8859906210b6e16d854c8dbb0de41c58ad48db306a418846d385e61afe741890f12a51ae614f85508d5f0efc2a846ab815a030407a8d5305511a8e68384528d2f0f941f5868b81ea02b2331c5a1137d193e2cb858f061d01260248e1e8c970ee471b4641880e18c2319c18102cd08ce11982708c570fc41be8dc2870f0e1c7644583881a160a1b6c54706d917b620a849c8b5312041e742ad864a0ab21c9c3931bf916160c08da68a870df4705453b9dde175229cc3911a6514961f783350765146608d8b1889c301fc2f8449b8672347a223ce250c4d0de61bc8ac9070a33321bcc37d07022b8218dcb8915690c4e1998ec8860f0fc470c4187820e061a175c4010d550b5e06d8f02850f108433e86730765033e1e980ce850718cc210428184fa309c625827b157d09f6140828304fa2a1a140cc0905122a4a13aca011599077e24d860901ad054622381df0c56054422381df0c562a12137c0fb00e5077e2238287051209f4548415185022a0a0a7c43708b9031e09888291171009e0a88027127e21f43de40278bda146c0a884cb0d2e053c28c87670b0a1da41d784b5004e031c27082710b3a032404480290a221ba435f853b0aa60de418341518bda054429087630bda05442908f13125a1d7a0a8c1510c361ee20a8c773002e009c12e80c70176020c043851104de0c641b382cd05d5053e0ef814f04ea021400b802502a2020c0f142758bda1c9c13a872703be048c3c985ed0b3a0b5c11e876c85af144426f414f83be053c09185ed05ae050c30487930fc21f720efc1df018a02ec465821285af031405d821284eb1ffc290876e83bf077c2f685370fe5077e16b85a904ea17b4041808503be1c9c18987e70bda1dac28d87e4862717b439e851b0ea509d62f6845b010602140ef87270b3a0c4c13a873d0a4a14b43a342758106021429c813104ea0c6430d87b2862717b439387590fce1faa16bc083010a077c2f682d70e4e17b4189854302620c6a2a1c5430bd916a649f8782862717b418985438a861e5a189c7270bda0c4c18dc7e30a421daa189c59d06261bbc2e686db0d16355c75989e70fe9053e3258ba90c96053c2d487270e821c54327871b03f22cf418d861b0f0516a63208121029e192c2f68025002e021c0a487970b52144c05a879a8c8304840a7864b004a005c22d81490b531e4c3a087890f3e0ebc2d44585884e19022a1c5210ec5053e3258025002e053c3938585038a05242d485430242198a34bc77708b61dca2a1c5850252150c2f646638bda021c3968723075e1cdc22d86968b530224041808515ea198c5d681cd15fd161632585ed0106021435186af03be16742c285a9047a221c3a946af8c96009400b8ba902911a8e3258ba90bda0b5e3a885210e79053e32585ed0106009400b8085029e077c38a82d70fc21d2a34bc72f016a144c39942d7810a192c0418017004a053c0ef871508ca0b5a29cc66315e2116c06480c70106021429c88af0b9a355c182823d110e1592331c0890106021457a8b2e8cab04a42a1464f8e4e009400b814e8c97031405d82148c83022404183e68a5300cc294838f0c9e177a1f0c08f07c1) (ReplayFast.packedGroup 6 0xef401844939d1e16542494429885235ba283c50f072e141a2f6c14713850ad63ed82b489270efc7c48493112e17b24b0c02f1545255e4ab81e6900b118440288a292bf167c1258d108e230a7c38882f701521fba27dc29f05ee07d472e83270ade13ea4acc48d0275255e15287ee91cf0efc2f448ab891e22aa467c02d037d14de25f87f28a4314dc29089448a6f14dc46742f7898a239a0b1c2f702c51f0605d87c08e2b0dfc38a421d810e087227dc08509f50a261c6828884c7098c18b47c78d721f1c1e3449d88ee12724a9c3c300451a6e2a9869a8bb7146c44742798bb609e454449518e3a137203bc019028e01da0f9c1f30e091fee3fd8324929b15dc1f347f18fe21f2211dc59b04761f6a4a5c427074d250606983c8927b218c1d7885284f3176c54b8279155124ee297857a90bb013c42e4533848e14ca1d2c18b074907ee74a81fa9273247c04789ea9177080445d49338fe23a5a3fcc2010ff124c62458d1a86930ddc1a6433f86920cfa497c59f1b2d15fe1d7857e81e703cc02687108d1722d4026868b015a0f940618a4e81ab035430a473380620f1439944f1895a13c206ac59501a922be45783e4925b3aac7038e689253109c1f6491b81a2254248bc9e513a20ebc4ee490d811e290a485c201104d242671183e4920f3c6c2208480870329cc1c08bde920706cc21f83c5090923fe4fb8a08869b16442c78342869323fc5018349069a27ba47fc34b069a27a2477c48f14290e061c08be08a67167c29948d791ae29ca474c48f142d239e1de85509087210c24042bf811e0afa46dc8db11fd1b3e3b286ce91c734cc7718e8a89cf09b465c4385870a2a4a272c8e309ca139c65448e39882138c626438598820e1462248e18a9a153c04482908a3b14747b78a8b04fe306228ecc390a3a303246bc8d717c91d7e77183428b9f1d7c2e78f971571236e47583af11ed173e71985ce91af0e2c5ef4829995231342738cbe83f707ec090817f116a013c3518301015a030c07a882889833b3426087f291a304840fd84dd027a05143f8441f868a107a465c1fb0602095435148c994c22a4a463c79300a522e60298e97084e1f2c25e894f1f02095a459c95b0fc21e0a457c18b074d1f8617c829b06451456698802285ab09fc0874025804a1f82169c2d305a909b613685148f0b16bc3c2400181c600023e5c53109bd1dfe07f877e8eeb00b43ba459d8b3a1f2a0bdc5a302f5229e02b8d8c851300dc144472381ca1c8a2ddc93f0b75018649f80608b8b24fc2e247ef927e1fba166c2cd114e070a412c201040a20920dbc591036d1d9e03d876690bb0b1c760482190ba37cc23083ed031620823d4c5990b263d243d448a98fb6228c0a486a29147118422748978372225c241859908ed225e0dc8484912b0b0419147e1805a00643f787e1052e06d406b488b8046120a444c39106851be624686f890b3013c42c485d884e37cc756885c818f0d3c0634887840236ea28fc51f059121de24a80228ba7174c361485d9a8a0e9216dcefd05b521660568da31235215e0c583e49097080457148498bea008a365c7651ad9147e3a482ca8a37123c09d450d90aa143426c8513897a1e0a131c2d304c50c46215842301ad0c3e06180d30425096e017801d04b509b628f85130a3e146c47041638b660c3c188826d02c61b2a216c7db0fe51096212842d01ad20a61e783e4904716cc18748219bea0ea240ec44f100b10ec402481b892a1274407c1f1090920163c18454900310ec22747c187d211fc04e84408db30bcc36c83248c9f0b243e082ca85af1dbc16b42d58b660b54327476f891a1dba3ffc0ab03c5158e2b0856301ad1fee5af83168ff3122c78c451b8a36277a3fbc0c11a4d18fe6538b15197a32cc5c8863f19351fd63fa87f707aa0f4c58447f799260f6458647f5961e32ac1eb8c9480ef01dc0f2433d891635920dbc5950b320cf2001c003036d1f2600187c88883000c220476980061da23c1c0030f051e4e00187928eb7000c3ad44fb800613ea399c0030e651bf600186fc8983000c260470980061c22351c0030d45171600185c48fe7000c59645bb800616ea3f8c0031cdd1fbe00189608283000c0a047eb800629723f3c003158d1f960018a228fc7000c47747e1800625023efc0031b251f760018e4281af000c06b4031800600c23edc0031a0d1ee612587b8859b02ac16645138a42144c47141df80063a340dc8e89077e354c21581df0e120a8c2a747b7813a0fa22f4c29f0f6e1ae2059c0b30a7b01342294015802a254a19fc9d50a7a278215ac59b0523000c5a0421d853602ac0f3833f07d5079e001893080ef01dc0f3403d807a0ad410e80910bd20a4231fc4590c7d146628c81668fab0ccc1aa473f88661cfa20fc41f1b091f4623583c68f9f3e242ca8e888a3b0a1454d4329854a0ca2190c29f064d047e21c811e846f166c19082368a2b145428e8a210a46278a28ec51d0a2e278228ac8e511f6145447e41df884610ac0ef47cd87aa1b320dbc085036d133e1ec803f06fa0ccc31584cf06ad1f2e2cf85a114051f262cd8441888210fc01847c78d72103c73047c1809e09723dfc0c3017e12723dec4c7053a15323ddc29f05951ee62d181310ed918fe2a18e3d1c550a2e072828b0c7e38e23dac0231cd11ece2ca854a89d3))) (q (q (ReplayFast.packedGroup 6 0xfd415f837b01b2030c05f8d33187e310c1b8838b01020f4c016801d15263b3c07c80ef1ea62f1c61a8b07170a07e402c8da0857f03d46228c4106fa30fa0fcc1b10dae30245a681911a8d03d607a81018ada313207dc16d0e8205d46e78b4c81eb0afc07f8bc701ea2c1c07d8a93080203640808c35188e30fc02b8a790bb238e4625839d017e0b6c79181f9072634cc6218e35055e1bda16dca93178e0884166c16d0e8205d43738b4c83f301ec54980570bde178c0198c35153e30240fc88a6857f1efc624424f8a62014a0aac1b3064104a612982550fe102364bb808d049e22f41008a07139a04b44528994811b0234510859f0251023604681550a62109c70a882082ab02340aa88131196093c45e8201060227bc22782bf1c0e0334496897515be183215fc9cd011a055440988cb049e22f44ca82f304020c044f7844f08ce23bc28688d10f06183426b8343076a1272094ca21049e22f410089cd02aa02341e882af101a1b1c2df86530c4226541978f5509f60bcc0d08a2506462b3c72984af051a00ec06f8e630aae1b7a046c155055e093c45e89cd101a27c41008683025228842df8621132a3d54179820903420c8c5128e53051a023440f809907de170c6b241298d06093c4f888bd10260b3411e89770b7e193415f830513c604a42898866857f107412788bd04020afa166c683049e22f410089f10f96278c20e82bf91de35920cbc197042105564bb8927049e22f40aa89b3057e05ee0bd82fd03a90afe12782011179055647e8927049e22f4443892712ee0914170824f117a204c32986510c6a191415f8871060a27c41768995024604a40ae8867144214344688a1503f6135c16d86ab08a628742c88154849f25dc38b82cd0e8a249c127828d05561cbc510895f05c223f2127c745124e1cac50e848d0b461c5c1668e991442092c12786e90b7e154c6af864d0a9e0bfc1d683de849f168c12585bf049e1e2a3a2c9cd059a08244ca472b93ce265238bc053144225dc47e826d0e790b364e682bb144a204c16689f10e2e281c2d086e91abe1cac51080530f261dd44b48a1c8e57289416689f10e2e281c4bd89bf12ed1c5e51282cd13e2204c36d8a210b3e1ba46af8745103e0a3451289f10e8a273438b872b14391c5e38b89cc8e8b27341d683af12fe2872166c9cd0576289445c8a21015624a425788b904da0b32399c31f08891cae522899485970a5c165470783761cca36dc0530d3714c43ad46838b4625da31fc48d13b21a6c3c5462f89161bbc78c869f03ee2462314ce9d130115ae4468131131915164758955048a2452290c33507ae1cac4e3809288fb06ac7aa4261803609821e6c46b0929099e4d6890084cb099413343c7828e1f6a132c3c704ca1d1448043c791f6099449242dd8a4223c4466886f0f722312131ce9d13b5001e00385311d3a269413182b109ba12ec4244263800e14c42888263128a2522131c263000e08f429880530b460f1c47289d1079a0bcc16e851e879b001c2988983078f1a0c00342dd864a39742de802284c7001c11e853100a614ac1d682dd111e26844d288d514821b6c3228305024604c44cc8e9504c50b760038531126d098e322869905fe162c795899c81973a74003852b0a623aac13180c3078e0f2c3a78319019615a40fa8980819714c402983cd0e1e032c4c0426384c6001c2988de70a563aac18c82dd079b173c4c142dd800e14c4201842e84c70ac416e40cb8f5e0a7c2b582ca800f2dac0038e150799001e51c80070af6151426c400790fa137c06585bd16d60224003883503663b840de8707079212e42b7854c837b09541298030800f137c42e80cb08fa16f45b58a39037a0abc12a85c5058238b42b780070ec218a413184d88c530c64778863f09ca25f20dec4df019628ec314862f037928ee06585bd1c2a008a131c58f0b2e098c05840cb89b212e40654a399c2a2dac3d8427b98422ae46228ca1196a09ec59b40f181e21d2251aca351d2e14c425d84b90f620ea251ac87d1d563a643b04a2f82e60012511c05d01020fdc2f841f983f237c250cc6810841261e4c38ddc855709641558e990c310aae15d82aa8c33014c12c42cd8b3e1864368823d0d820b32508c3ad08e9283625c829f14f6282e17b87ee9407092c708476d8b461db2500c4bf0a9a0b0412c44f789ee3b8a210c37d084127f632d862693ef030470749f39bda1b8a254c4a910610e9e22683a687fb31041fe8c488a3f227c489827185c21d2a0bbcefd04e205dc060851e9157123445549ef8b2a29ec3ed40a1891e0282056c0ad009e137a4f3ca451399277e703818b06ea0cec23f45138a623a5c43d88550a2515562aa878a8fd312d473140a18b5e0282277c31107d102863f480a109dd0b6e11482da93af0c441f649d3905e21bc2f988f2937f092447e499b8a2209b42d980b5133611224d9ca07026222f24d6c91d026221d24cfc3ad1a35266e6998f589313092430c48c386560924461497981a2059a461c32b0496230a4bac6ff02fd07ce0d481f30ebd210e73881e68da710e436947e790021f9c0a384548b1b10ec2c6475f8872210a249c4930575158e2b1854c874b29846f380fb07d902961d283e480ef029403b456581a2034c2b2458d8b1a0ef43af49718c320caa4b6c94f12ae25ae1de83e48a1f) (ReplayFast.packedGroup 6 0x109c1378a93001e30fc2b98579189609d41c6882a801f311c0078bc702da084404181c5007a2c1c0368a930066036c02b807b002231140078bc702da03e42b48577189a30d407d80910bc21dfc1758c4881f70abc15b8619181103e60368a93189603e41c68c3e81f3020c0e280f9189a0044622800f178e05b42e1877f189103e601e8b0700da2a4c01980db002231140078bc70ae2102461a86eb057e0f4470d4083807a2c1c0368a9300660044622837b073a0e440418571186a09d408780f7855e02e615982b718660aac6044083802231142138c3f1882312c1bd81c5007a2c1c0368a930066036c62684e507fe0c4c333866d0cde178c35085df012602441c783d7055e09f46218a3504b6156429a87b080db0044622816d042e311a025c14d0292045c227403d801e2f1c01e81dd169a012c5498171170a311c00885851889012e0088c4502da3d441cf8c46807b003c5e3816d012a083c6c78a93001e2f1c0b681eb170a05c47148b4c8023003c5e3816d042200440078bc702da02540ee8b4d007a2a4c0b88207170900f66c78011802230fa00bc0e10506024a008c16d012a00441bd838b00f22a4a008cb07001e2f1c0b68011002e03141854017801e2f1c03683d901c2005c15782831c55005e0078bc700da0f640708017038a0a0c338401782da003c1068bc6802300445498b07186a00f43308011152630d45838017007b0f642f286750cfe1b340d88779055e0acc6048c4d186608ac36e82d90552310c29a8524802f30d4549805707b200fc03d86690bb20e3c15f8e39153e005c01e8c4100ae311c1cb874309ee313201ec33307e20dac3ea854306ae16c434286b70e8613c200bc00f178e05c46238b85002e31041cb811b033600b408e84f306e9005e1998357099628f40cd4011960e0f6401f8083002e00640258c090172312c266803d01ee30d41b381b104a21794008812681ef03dc6208399188d00f60b6803c81ef0f6401f800f178e0d7419984cf06ae311c272865d02821994624854308b203be0cd8b84817305b404a80790746311a041c16d010501b61fa83f3189a0504624400f82da02540078a9300da2e140b786f11699020e04a8d8880db003c549816d012a311c70b8dcd189200f41cf80d8807b025403c400f83ee05b403381750e822d34623811101f6312401e800f02d2059c41180d306ee0e4406c400f807a019c0fb8c4701f631240ba8b4d0e820444071816d1882020c5d880ef001e05342218705187e3c8c01c833302921bfc0268b070392148439c83d918860f443968c44801f0c940888067187e3c8c0b48445169211945d883fd189207dc0f181c501a2038c02b80b908863104199803901c6015c0338e0b001e199c33780f70f0e197c2ef822b06b201b41248c0881df019c0fb82cc8107019c0fb80f90e8100f603381f7188e03ec6248175169a1d04071816d0b32164c2cb8083160e00cc08a82f305ea30fc0d1803d18820ff40fc80e30392312402b80b901dd00f60888167035203145d881c90a42310c19c818b1a661da42838c0906da00f461941a3987e00cc033837b1e460e2c6998c451bfa06a462186ff17620714290411580ce07dc0ba8b4d1b7e1d02077cc3f00f6015c2e88e0a8107019c0fb80fb02ea2d343a080e300ae05b407780831b65003e6208c331b0e138400786691e460da2041c1ef176201f402680831892044417982f50fca052419881c5120e02e44db846d18860ce462083fd1e463bfa05cc49100fa06946bf80b881ef0a9c16180f5865a30d2077c5970b260c0204ac7bf189202545e380f501b3127c6224095818602fc06087dd01fa2c1c61a8095169a036430980ef046e2ec40e58109034503be06c85e5017e030406187dd160e03d46228e2b187d036604a8b4d017e030406187dd160e03dc54981b701de17641108171170a046c6234095817e030406187dd160e03dc5498033036e164c2cc80ef01ea311405d81150726025411687690662097412b84cb055e30fc1ec8e2b04360d5a04ac0bf0182030c3ee8b0701ee2a4c01980fd186a03d462280ef01b22a7c604838f056e175c2f182db01290e4e07e8c35017e030406187dd160e03dc54980ef01ea31140288a9f181230fc1c782b71b8238aa08dc11b03350e2624f8c488687069c0868b84860305b428c8740846f06dc2cb85930b32030415782b3046e30ca143c631178d03ee5e380fb152506de3df80f5188a030c05f80c118920fcc24f8bc7188e03dc3ee80fd15262c1c61a828718820c041a1839709ee0ddc0db84f2868703bc07a8c4501b2375c15f4301817e030406180f5188a312424f8bc70fba0b6c5834287817e030406180f5188a312424f8bc70fba2c1c16d8287188602fc06080c301ea311424f8bc70fba2c1c03d80f71526015c07e8c3501de0c0415782b70566302461986dd0e863132180c0bf0182030c07a8c45093e2f1c3ee8b0701ee2a4c1f980ef01b20a0c366428781ea311424f8bc701fa30d405f80c101861f7458380f715260fcc077833707aa0a1c3e685e50bc219a432d802105fb122c1d8428781ea31141ea80ef01b2030415782b7056630246198e5b0a6a0a1a16dc3d9187d0afe3b8838e83f306a45d840f982da06a2077cc4701ea31140778c4b071230fa077c2bf06f613dc62680f5188a)) (q (ReplayFast.packedGroup 6 0x2e6238001169a002c5d881cb002e00f4039837b1a663c8a039c001188e2d340058bb10396005c01e8a93187e010c007800907a201ca01ec195042d002e03d8c3f188e00045a6800f00f22e140838583189200f40458c4107fa0b9422c860b02b219bc06d80df1c162a4c61a837f032a002c625408b8a72311a01ecc4700f22e142c18c4900022d34083805900f630fc021800f188a005c07081c501160fcc6208d3306f60e641cb8d790079022e1be83f101070b9422c860b0cde382a03cc1190335005e6238079188a03840008b4d0076022c00b8c41073234cc62183d50126178432d808281230e245e34083873234cc6218c45001e30fc1f3862708d61254624849f09162f1c0ca8850802f31140008b4d00760fc461f83d906fa005a03ccc45001e2a4c5338c3e80e700045a68bb103962a4c0078c3f14ce311462384030a721bac6208f23073a0ccc1108c4b0baa19941c3810080e301c40c08c4680e307ac04a821480db00045a681cd0076003c5c2810700da17f409b8443188e0e7c231406d80022d342f286d707ae30fa024c3d1075a0f8c0248c3f160e17942f1807b01ba18140388bb1093601b2038c001169a106400781090bce226c0ad8b85030a085a036c06d03e211ec690406d988201741fe85ee80cf100c04a806700da2a4a033cc4100ce17543328403012a30fc217839d18960c4c626857101e9019e0718001169a00d4033800f1e4601aa036c39f085d01260008b4d07a20f8c36b8b0680670e640ca8078804f0b4c74e8275105d00462088f828013088406d8e1a800300240e2800100220dec0078027160e00cc1d08577152630d407b86d48067312c0008027160e00240e28c3f00220dec007803318820ccc62381831526088436a85d5055e19947648c4d0ae202e461a40338722311a013c0090002009c61f801108d207740ed82af178e15cc2bc8bb1189615b461a807d189a03a41458715010500260138001012a00241f180ae801300040048a930306311a004c0010ae600445838c3f00120124019801100ce00040138427146a28f2024c01106f6003c11085d5005a312c33280670002009c2018c3f04ea0a042138a350ae20f246268a010626062c620400980ce00240248a330501012661f8011001228cc019cc4b06f62c1c60484cd1d3a14a2013cc3f000200441bd8009012a310c013811100e22a4c623839d02fa312c024814b009a01440198b06809330fc04a802700e22a4c01c8c4300220dec00781c500922c1c11080db07ae386a024c027188e04440be8dcd1892310c0008011072231041fb839d189602540388a93187e003c0ee81db178e2ec424180e308da30dc41684e50ae209d2013c0010022009c1ce8c46804f2e146218027188d00ce6048281099a0f02013cc3f000200441bd800f03060e445498c4107ee0124019802109d22c1c3358275050213e40138da280930004008839118820fdc0c18a931896020461f84591892101c1438059001e00360718d79001900f6549800f00de088413a82811b462c1a013c1db007900066238c45001e009c0c6819102fa2f1c5498b850002310461f80050baa196c24f8c4900da01245d8406d882216f40f884471885012600780050baa18043724001804e05f45c2818d178e31140c88a930002116462480eb00220dec0078095187e00142ea85df0c021a041838b070dca2ec40ed85bd07ca02ba013c00908c900462258009988e00246228443012a113461f804908c200441e880270de22a4a013c027001e039c01c80050bae177c32f86810faa0d541ad8c4106620cd41cb8c43189602240c586f3099a313460484ff0a021da2024c04907a201b2024c009188a30fc0138443001e01cc0c8804880e700246228c3f004e110c007809500e601265498039000a175c32f87d506aa310419a8d331885009e04a837d071631040248a9280230044007846110be1df441b4011987e00246228443001e01b41bd802718820ccc04880f9152600e4008800481f3118404a86f0812330fc0138c4108c202541ec83d3160e1c4c02680af178e07140ed8bb1012236245494091801e28ac00285d50c1e127c6248dcf170a115c68d8238804f118461f844d001e02541cc83971526312c00280270baa183c04883d907a62c1c621804d015e348c19c8761031607140ed813f08d614dc5d8870502ca0d0a048c00f1d3a214a036cc3f00123114221800f012a01b462080491a662a4c621838b007200141e98335002101b661f8009188a110c04a837d0666119c0a1817d031a06440578b85178e2a4c5838039145e0f64008cf690bad002604a8011001201b46fc8b17189239a462381831e461dba036c06d188d020e6208395152501b6004844d08c2020c0368e68801330fc0088443001e02540448403085e311c0c18461073a0e445498a351896310419982891812024439687b100120144226800f012a07cc18685b50ed208bc012883e8123311c0c18a93001e110c61f8011012a100c217839d18960e446208333051230240288a351bfd020e00784950f3a3122036c80f1c4500f60ad8bb0806713b4110401187a20044623818d178e110c0c18a93187e00cc1c68573189500ce07180330072003c03585d70cbe1f541aa8c41066237f2019c039001e0dec1c8806b1882175c32f87d48023) (ReplayFast.packedGroup 6 0x1c2418887b6803311ec0114005800a18240138033006a02ac054801908f2206a01ac963006500662428599094e1102002c3b7006611ec04480190ade0b9c3ef857508ee3d5419387a90632075c74e818b00020014046401980320eec019847b011200d46a481bd006202a4476864f07da0a5c2138573062215b423b8f550f52118c18c84e6806b0b3c16480a9053600c200cc3bb005600642dd403391ce008c23f843f1e36009c05485c4804f225c1f4884705960c42010c5af091e10cc2d087810e7e16dc377878b01d61a541fa818708bd007e25c86b904a609542d583c50061005e026811303b60522008c8b106c6227a007c0e5052600dc37a400d89a225c2005c86f0013168c3c7400580ca20a2000cc4700020dec0058a93001a0024621800f072231140218c3e800300340028371067600040088c46800b30fc0058a93001a0024621800f080a10446228c490716001413185d5091627f2005cc47001a002c5e38095006500360058bc700e231040058bc7012a2e1400f800d08b231246238195093207146fa800b178e2c1c01e8016801b007c0068001169a2e1408380091886310419b83f700ba002c5e38081004e008401a86030ce6178c38f83b308d614d40208c4908da2ec402381c503b22c1c01d809301be025c2e48c35055e086414782d11865011e0058bc703d20dec0df80191d9e311a020cb85001a00d430185e3008201240e28055008e2ec202ac1c500162f1c0008b4d010a07640a08b07186a00ec06f8092808f003c534404198820024621833707ee2e14006802706de00d43018673076612d438f802106f6007c0008b4d020e01740408095145631342758de7181201042e4821f008e11bc5d8404980162f1c0f680950425011e02e8009188602040008b4d020e0cdc02085c900162f1c0f68095042600045a680410bf6178c0058bc7001e07140ec8135160e08fc04b4035970a00045a6800f0359009e0008b4d001e009a00fcb85188200246218001169a003c00f8f23004e008200fca93001a2e14620800b178e116462481ed003e388c1c2401f80022d3401a8009188631041fb800f003e31140738dd700d5010e00280e70091007e0058641178d00360008b4d170a041c0048c4318820fdc0058bc7001e00346228c3f07ae2c1c00f8f230106190462440278cd613e40d6401f80162f1c0238d2f188d00360048c4307a630fa005c00b01b200246218001169a003c61f8043188e00341bd839f07222a4c62080e300d61764511400d801a110c225400d80022d3461f804300160024621800f001a2ec408481c708da007c09b400d987e00246218001169a003c01381ef0eca2e14083800d160e019c0008b4d020e01641e88009188630fc19a800b07f2020400781590bde19cc17e4027988e009c02a846280cf038c46440558002047c22940278016000401380551d2a015e74e8ade804f00045a68c3f00860024621800b07f2020400780951526038c4538027071a3c8c6258df90aee37f40e186f7153d01566238c3f0012310c00780550846298458383d700da06144274055801202542178a6107d5007e18a801e804f0024621800b00022d340078057006a038c29d806a801b0f5c101400b988e3124006800b01ba038c4648b0680170024621800b18820fdc19b800d187e009c02e80810bdd009e3398009188602540138c45080e10bc1e883cd0761009e33983cd0c4d00360048c43001631041fb805d0102003c61f8027073e0e74549800d1895009e61f80091886002c620800f188a03ac1e9802707462a4c0028a190bbd009e61f8009188631141e980eb06f631046258027176207c4210867f0cfa19a4339862b0c4e13942358daa804f00246218c4501d600045a6800f1456009c0e3810907a6010c19b805d010219fc33e86690bfa19842e58611004218ac09a835705de12cc0d384370b62345a013c00918860f4c210400b8012310c000800f187e002c62280eb004e0dec1cc8a93000a01262ef8681019d009e208837106760004008c45308c5002e208839106e21dcc231400980022d34623800b178e004458381cd002e14e40088b0700162f1c0008b4d039a005c61f8043188e003c03383d100922a4c79180088023009c1f18c4500162f1c1c4806f1882002c5e38c4700022d34699801106f60e645d88a93079a0152008c1f1002101be0058bc7004e0f8c62283d1187e01bc5d8807d06fa0fc402e85c680df01bc03981f11f0501ce01383e3188a002c048406f804e0f8c622800b178e10341c44027804e2a4c387806f001600042de81e0804f009c6228c3f00de002c5e38001169a003c00285d50c1e16f46d28bb080df002c5e3802707123112013c00b178e311c29c8066801700045a68c3f0086311c0058b07004e100c1f186330dd631041bd839f073a0174625856d189a2b0c272831307fe2044549800f0cd219bc2f885df01ca01bc61a885d04f9009e61f8c470112003c04a8c4500e62a4c073808b00f23104205818b1a660e5c62580271df62e12013c18103d605ac0138dec80f3003c61f8073152600142ec80e700ae311c0578b8500f22ec403e83f10be102be1f88c470116003c61f8073152600142ea86010bb2039c02b82e5189216f45d8807d0be1022e0008b4d020a041c077407380162c1c62381951be9)))) (q (q (ReplayFast.packedGroup 6 0x1417980d5022a1d4c01b8463026a125456f8de700062ffc5738c6101b209fc64582e71b722532035c52b011a14c428889a5139e02844de40438c52283408782ed000a002c45c823d1d3a264406a8935008621dc0354043911a010c4c6410f800a002c29582730632000445c82550a62283474e812701aa05b408a8037021e0c945af89ab025604d621583e48257379c109808a821f02fc2b28de7000622545f58a7317be2f8c5ea83fb0072043a01bc005006e008c1da8477092d0456035890f0045035606a8975006e089a001c7f7061e000c192400b833a14c429584dd0e3a002c2988a610a5604ac1f1857500760de403781150a3904ae113800a822b3bf4164403b88ce2344231400b8a6214ac2b985670aea0b2402982cf1dfa298474e8951011a002c08a803b153e065c100871880772cd406c803b04f6065c5f941158a3a0452093c201111903d646d80f4823f3a74046411b9d3a0bcc08d411d835e231a08dc9f506460a340b0808d141223fc3f441198496134208bce9d01c1045601d8b3519bd0146028837880f7237c41d88d8804301ec010407180f601c2087c07b0e45042e03d8742820f01ec3bb401380f6004a07bc07b0bed033603d85ca812f01ec31e408b86be0664013407f819e20ec412406b87ca15cc03c40518326173a021c1310f420c0a01ac1370272042c40b4027806a009c4328841012e0bcc0218106804f01ac01388531172033c06a88b9042201440fd897510fa011c79c8225019a01fa013c02710c601ac43480350b460ebc377869f1a0a217a035c097006a168c03580b5017a0a3441885bf0c7621f443289b9105d01ae0468097006a168c2e686b100d600d404589f510ca025628b886c80d700d42d18027012a218c2df863b10a617346ab8535106203dc04589fb048a21c4170806b04e20bc41778295057103de41880350b46214c2e686b110ca12a41a08a030eda21341a7812301f2216a04ac097012a1d1c07b829f095221041798107804e218c01a85a313f604062df86ef0c9a1a7c4d7832481ef02540138327064621040d58234812b025442d803509f603dc43284a909a21db409180f91336210207bc975097221f474b84dd019a08941d28211019e01fa04ac827006a04c401388630f1a210434682f30c9a0c1472e80951061035618f80d4812b09144174027812e00d42d18027012a20c42df8659015e033c6dd882e815f1d1c15d4095812e0014013873b003e03dc002801f063e210406a8f550f6a02540574027812e001442980350b4621940808831004e209c36385cd0d4a1a1c063885b0872192412489d2804f001401a8155004d04064328097006a092c08082ff060a0bb44ae80350496168c09587350b99040601a85a30c8d03560a68211019e0352035c5ad0dd215543c58d5f10d2154c03540fb9e7e3c3a07cc04708a9009e429886510d2009c07c885a804f21a442f80951d5a009a07cc04312f503be4aa892b110501ee74e807a81031d3c01b407f863e0e0203ec59f0b7d01ee07c875d00fa395430b8d5f00f603ec403407b81f21d7472a87c30c3a1b04310808100fe0014080880b00f603bc40c407b8f86187431c807b00fe007c25c877b16ae0af2080c0f90eba395430f859f0ddd03e63d180f9100e168c68c807d01f736f43fe40f98f8629143d540f78eea231a07acbe3065a31da077c5410afa16fa06dc2051d4101de2ca843d087210ec06d87c700ee00c2074c0630621039e10088a081cb1fbc467832681c7372c16740e186321fd44c240db805e131c0704087810e036a070c29d01b5037e46b838113ee1b3a06ec0890a1d036e2a687970aa10366100886e81ab04ac59e40cf840a242a05cc4ad0a2e14ca057c479089d02b60ae86530b860cbc4dd8d64813b193429f405183f61e94028804a812f3a744224095808e119a048c00512ea07ec01b868b1e861a5a025c04b08a9022e74e882e803f116c00f4037806e2122007c285001d020e206895280f3048428640738ac2192a038c41b083d01be74e88e480db3a744f0406b94223a2a033c2e70595007e00f82b080cb156c3de4059927222c202ac425127500ce4b7803312cd012612488f6806700cc4aa40479d3a118401a8041104e168c3ca885e804f14d42d18863004e10dc498404188c23a7442284611d3a1cec34d8865006a0104021c249105d010642f884100821b4c43140418b4618bc2e6844d0c9100f6257892e806f001428a40359d3a20f2019c2990655009e49e886880330bcc3fd40118ad624d2005c86f002209e2002c02700160bcc1928019004e00dc00d800500160bcc48d83250c12010401e849307ca0fac21385730ada02b475f86230066242401a40338a1611e4231826d163d009e1df8027112e2422005c03d000a124c3048e9d006e010400583e507d615cc2b685791b3e02b4027803302a20b744c940338c4600ca005c0050926008c244800a8083030405f809d13ad00f621c844f1d2a00f402681451252119a01ec6090872077c01bc005092600dc34b403b811a23cc1b188e4806f008c30483bf07761d8c3f18324804f18241df80270f9e225c152856d0f821c2201ace890991002e0058e9d126a241444685a305c21892005ce9d00162332019ce9d063209943808996804f0efc06a86af0e36153c38381b90abe) (q (ReplayFast.packedGroup 6 0x8ec18f826913e60814007cbd3178229cc0078bd4807300e4229843d0b2201540528043063e1b62021c2a712f2010a052c2310e6500e61f2854902420fb41de83b900aa37d402680a5089e14dc04883a9017601546bb8067009a011c6c88df508860f441bd8dc902921374082831f00fe0c6c01c8be081773bf402a8df5024210a405d8dc909ba15d418f807b953e01ea052c3ed00aa37d422688af0a5e0eaa02ac461110221ec09e844f028a16442ca8599018e185415a842707da0f9405282a10a8e0a746cf8d770e1a015445740a5818e109c1f6887b028a1184400844f027a220447080a51b3e02361d3808d07550296063842708c202d405285110189031e2308881089e21ec0638427115e063c0bc86e2818f11841058121103a113c2cc85950b2209ac4c38df2818b220443d813d04161184400844f0b3222cc0e0814502da0f44062818f02f2062465c8bb3192e2e345f38d29073604340ab8caf1946182c0758a18818b109c457409d8b3214f43f240918722215a01cca7300722de43ea865d0c02377c24a870a80cf1b9c0b3843d08a5014601f83e51a660142024ce9500250106055806705e6186c42384ef1e52038c0d582ac80273a744b780c71436012406289ed018e286c009834b12de00d6497809d00f9004e4c889c50026287c0638a1b007e25bc06289ed0b3e02443b6897b024627fc22a804115be251a009c20912de03144f680c71436167c4018091038a248c12588170eda162417782f1125e0d141a78351002617fc56f89470069031e06389c5019327d400540c7812202bc4e240c5938a024440480c513220bcc02940c58122202406282bb0f4e0aec0558067003a3e042bc842306223ca40d5821d0ffe07943f588731381031634482ba81770bcc1918325054606ac06b40a18a221cf2048ce9d116e08043b58781141d02060058081012207ec0a28696812f14c43e584271d2e14b425c885907d902362098606810719bc07b407581f62592037c4390d7d01b65468bc302e62e0a035c435091a1282029c325064625b40d580e8807f3a744c189490b462694179803f13ba1f4c029889f040201ac2468e5d13ca3d542df86ef0dd235940d086590d3e0d94740832f075e042a035c91300a6227c100803f13ba25242d1806f048a36ec28f86530cae274432286990d5221c4695858b08321b147954053807e27744c189490b462694179806b1226014c246806d04960402035c949134a01ac05e89f504da01b439e806e80d700fc4ee89831292168c4d287d7091a1bbc34f806b075a245c055806708fa13ba035c03f13ba340c13140198002385400c403f929201ac489846b0fae01d40e2808300da092c4d2800503660aec4818037007e023421c8842811b168c2e686870b7e193403687d313aa0cfc4978757175e12cc25881090266069c6bf80128107014c03ac06b122601bc122889f0b4609c403a89d080d725244d28083011a06cc035888a811b002c036807513a2168c44f85cd0d0e031c4ea87b500d701ac1798982810701d400f806d017a023475386b3012a01ba03ac005134901ae244895d113e00244a4406181da025a021ca5f0bb900fe392825e806f0be41944025801621f44a185a3137a2b742e940198c52002e000800b092a001400c80c90016125400280011d2200640418485037600942cb858f0252137a012c1bb0002136c42a81bc80333a44456881a8017000426c80230b2a165c2c784b712b60c941918297001600943c981bb036a08cc00c84251d3a00dc16289d701c100de3e580258b2e0c8c14b84b70976163c2ca82331d3a000403a8791011a0dd403085c5062e2b7c18c898f1462260a005c597064a256c08e4001800200da003ce9d0f89000e3c385f915bd0006021800b09ae094c12a85310a560094000861b05e61f2400185c513be0d32001c083093a008a000c52b0006002c127853106323a7409380011b2a29843cd811717ca2f7c755800706fa2f82000c00b1d3a14ac0018253049e05dc18c8001126a168c09382af007e0abc16380f117aa29cc5ef803900d500fe18c85310a5600fc36581171d56173c003403f9d3a0c6400089350b461eb40938531160629cc5ef803f00d62f542bb80df000e045a035c2d504fe0e2c540886e804b14ac001800b04a6093c0bb804304aa14c401280bf01860ba41e5806b06323a7400080e5024e0b1408b8d950dd60282035c573001614ac0018253049e05dc7aa8b5f061a0c7c0b68025017e1c8412a80e5058a030c29880bb06ee010c1e58d3f047a0abc3518463023601ac3cd80c50f0e2b7c47a88aa818b2dd45ff8b1d1c762e92035c37905ad009629580030016094c1278177008614c43a4806b018a034c3b283cb022e009400c8349037901ae001800b049e14c46f3852b04a605dc0218255042601ac18c8e9d000203940658127058202865398bd504fe03d2035c5730016010c30d84950046000c127874900ce035c29885670a56105c1ba802d037e3d52021c9f5006f000c005823d0a6214ac1278037011a010c4d489a51132212c35286a70c8a1a4c17f858b137a2cac6b54043928600de12780030a6214442dc86e10d5200dc2ed8262806f00dc448851b134d00de490884b091e224a001c00b1316000c00584d7154d000e74e80431172002c298852b00d6) (ReplayFast.packedGroup 6 0x3e24780e48017168c43e810d001e01a43c540058016067c00a807f0d8e1a9402780150016005c0168041051a02642a9819f0da21acc03f8005003e00cc1008a550b4e14440564015802a010619182f3018d005614680c7020e0054009803314aa00b40058017095e3d5402081a100ea0372083c0230b7a3d5406341018d86039206bc8a50cf5007e06e80e101ce007c06f80d7091e128c3568659012f36ec04b401f8202005c00f80248203034c073810101c6229409641018b4610e42e686490492025a07dc20101a103de1a5803e81e3041449740db816a047a062c0dd0496037a045c41d007d015e18c808a806700940cf806f0156015c01980c5007d015e24487b500ad00ce0168025033e005c05586d10d8212bc0678ead0065033e4a380468143039c3c080d6806700b4377869f0026015c01980a101ae3c3c1468ebf01e10286009802d0dde1a7c14c80a101c1031637786a91e32248407340ab804a067c0028057092a008c1f284190dd901be03780ab0187001424a8023038502ae0378025033e000c07486c70d4a01f431780db0286009a037c06f0c5201bc070806f004a067c061815f015603c2061c06f004a067c07880ab148e1d642448947004d02ae016801300ae378203ec15f002501be0168025002e12bc0cf807d00de02ac012801701961444060c73d013902ae05580cb015602a40168025002e067c257807d01561bbc2e6810d0d3e174c14c8553015a004c1028439004e19243ac824902021bb2055c025033e00b400b84af00fa01be179806f0026015c0508013005a00cc06e869d075e1b047628540814300646af88a51b7901f601680d701ca1b4400c86c11abe03a4179806f0026015c07b8f0f0e0611d2016c02d022a0442016c017065602ac03e80cf018200646af80c51eaa29140d0802c80fb167c36386a500fa19640608111055e030c07d82010ba6129419785530832041c16f80a10af5044608880cf04020cac2d187810181045600580aa82230aec055410f840205ea00bce9d002d009674e802481df3a74077410d9d3a2caa045ce9d0115004674e8010804f3a7401340d99d3a0362073ce9d01cd00ce74e803280b33a7402c410b9d3a099a082ce9d04c9040e74e854482033a7459a40fb9d3a23a207cce9d0b4903de74e837281eb3a744fc40f19d3a263a074ce9d1379039674e896681c73a744f440e19d3a261206fce9d1229037674e895481af3a744f540d59d3a1f62069ce9d1141034674e8874819f3a7445f40cb9d3a250a063ce9d1269031674e899681873a7440a40c19d3a285a05dce9d0a4d02de74e898c81633a7448e40ab9d3a273a054ce9d1351029e74e8910814b3a744da40a39d3a241204fce9d1131027674e88de812f3a7447540919d3a247a046ce9d11e5021e74e890080ff3a74441407b9d3a233203cce9d11a501de74e88b080db3a7447840679d3a1fb2032c8350025015621c801280a312fc30a80c101a20a8c2b1403b8076119c1d280790ae60142027c9590025013621c843b0b2a021c03b404b9d9a14da021c123009100e60aa8012805b36f4009401d88fe004a00bc0171176284c4b985a30f01005e4e4899305e6291419280130342005c0cf86e91abe11cc50940198b461ba200bc48f1425000e00b80030c51005e00b8019003a04840bf802d007202ac4ab82ba807304844ab88b4805b10a444080a7138607940d58214803b00640908017027e051c00e87e7078e00c449480ab05760ef44b58291111100760a3802f003a22d4014c2a51415007605581db006e0aea00cc017092a004c00181211d3a2b7c00c801d08c221ec0a28805089e1f842188697075a11c434f819f0ddd007618e80cf04222fa200cc0030032025a00bc003000a18a2001c427000604841f680551f0237d400e88af008e02a401486a31152005c088831f042200b43af80d1013d00b624a870b15be1e1c32a88aa8053015400183ed1bea007445780910752011c1f28f8104c23a54130802b12ea02a46fa831f04220d7c0b380d3079e03742b387bc803b007400183ed01520f940908f8100aa25d404e8029097e01942164029809637d46a283cf0752034c20780670052114c43f86a28053113418f8a0509ea1fca00ec00307da028c054812107ca015421c8a75076e130c018831f02c5000e001872714ea3a54494804d0fca37cc1db8d9100aa37d40028ead008e354c21c80170b52373c3af8d77027e130418f85650e9a003e74e8adc800701540078039003a24a46f98d45079e252c1d489b10186011c2978259005201342268103027e000a014c055001e37cc00e83cf01a6019c229831f0dc500760bf89291002011c21d801d005a00a401c800f00aa37cc4998d4504b60ea42978003863e14441d68d910246052415d857500060c2403d4003892a010c38586f9016e000c28488c28087125412c8adf04ca01b201cc0551bea24a2007c03907ca0ef402a83ed1bea0484007844f08a6013429b80910752159c470854d02220c7c058400f80720f941de805507da37d42ca854d001e1134046400f80aa0fb4090800f009e1a8c1148732801f0fb42ca80390a9a04841f283bd013a0ee429a84dd008601541bd853507da37d401c821100fe0c7c2b7800e8087165407c859100aa0fb46fa812106f610a44a786a31c26))) (q (q (ReplayFast.packedGroup 6 0x226c088405f802e167c0994023802a000c0948017002a000c093859f0b6e023200ec0150006005c008801d024e027200ec01500060044074811d023e017c01684490046007408683ad1109017e0088005002e262404e405b8b661e2200ec0730039015e2db80591e59012e68e802c808b0154324401d80aa044440d8111003900e60458102806304740a7401d80aa0072009c03100e2004a017c055007100862478090802b005401580a5002a00ac065801500561cdc01080e8802b05840178057002a011408580fb10660242022c737008a012a02bc02f02c202c454c88f8805f0044052801102c200142e68687005e3acc07440518492027201ec247017219e409a803c809f1a9428d40458262043a020c055114500e602080128047080404f4013822e17d4009401180a6032401c80050022166419281a100a2005c2cf85bf0c42011436480f480230324027801100a600e4002802300a323e439b804b804201da011c017005a167c37786a90b7e188400284af0276080454084890096008c3a881a10229012e10085bf0c4200141578067016e0bcc7aa80d706460684097828d03a20fbc7494045802e167c3ca4033811616da008c14500220bcc191828d00a206840648017009e00b42cf8039055e15fc2df85cd013218843438557000a00cc06a80d30096038c02d81cf03a61db402281fd0dbd004602881a10192005c2cf8039000a014c00885bf091a1934555858680a7013c0194051809e00b406480171eaa0c9c14680ab00dd013e49f80c900720a7c10485e903ea3974193855d0b32164c17d805100a6013c0f481ef015a050c17b805f00ad013e0fa855d127e1c243ef804f0f75014e14f8ad080a302f408f85ad1cba0bec0fa8553007200142f4893f00a21c4407940518246164c1768599047a1da418180750c86123475c404f853e0c8c17d83270bd202fc04d822300ea1f8a025c0e30262034a01ec03d0059010608987311282054a01bc1051a7100be04f8131014900ae01c80af003500a62d185bf0b82161a00dc017005200dc00d81470b3e17ac24686ef0d52161c0d08eb70e51006e01c80370576005c027801b01e2167c015401b809e006c00b806b01f100ae377869f00d100a601c82bb0052006c01b893f005600bc2c982f30fc612fc05a84490ab6018c19c889c805f00e415d801b005200dc49f802b04be0f3424680170b3e04142248c25075a0c6468d8431009500a608f801b00720aec00b859f127e00dc377869f005600a402784350b5a3c744d18964805700ac01784c700f100a600b806d007224fc15d81e7098a00a43ed86ba8053005c01c803702ba1bec2cf86ef0d3e0aec080848d0aa6152c1d68d0301c9006e01b848d0036013c21a80390576005c2cf8029133e1122014c11f0036013c00b806d0172019403d401b80720aec020801b00510106001803905760144020893f108616640294051800600e449f82bb00e6014405a8449054a0ef43f381e708ce1fac2f640898112045a03cc031054a23842a8840f0fa101b601c82bb0e8e005c2cf803700da0bcc04386d10dd21acc6af8079089216cc25f83ad0b3610c4795407985e6123401c811f012a0c940d08473118101b601c80a280d700e4265806501be0d3c082803480cb019403584d301c101ae2d0803702ba1ba43528d5f00d501a625585810c7d019617980370b4200e40e28325064606841468065002e092c01a895f0dd21b44331834f06a60d1c1718d5f0c72392452582bb07f2024c29a89ca80cb00e4057404f807202c403682bb0e8e013c00b80b9023d013e01c80b1006e0aec3a38449002e16741d6848d14aa092c2df85c11a3500de034893f00720aec0278037020e046c08b84150f65013e0318326806f00e415d804f006e019439481e680cb0194318811a80cb00e415d87eb009e00dc06180fd01fe01e43f18031093a019203cc039057636743928037064e0c942a385490b260bcc2bd831d00f209dc27e889c80f32a7c03c40c38dfa2b64009404f809e01d408b406f8296207a01cc0c9002e00e401684af00de01a42cf83250b32045c1d6886a807300e4037c06f0642030c03780c9002e00b47aa814902970ebc0704149895e167c435406f8342030c0a4848d029601bc33180e282930524016814b83ea00142a98365003105260a48d5f003200120a4c3af1d01046e034811a818713ec061414589f602aa0a1c9610fa10506282811e818b1b440a0867707b603120a0c59f0da200d433b80dd010e0f8403f413f802e09240028104827b168c03f80ef0402289a09cc12300aa114209bc0dd0232037a09ac3ad0892047a063c07b000a021c0638017049e01fc1008dbb0cae1aa428d80e4818f001404382e10b3e091c0638a3f023e02d41468d10818f0014043824705c21ad431d82b9019623740634133800a0056043807f04021b1c3298014825b0dec1b5412b86f60da205dc37b017500fe1be803e82530e0c01f41278a4600fa090c37f007d04761b1803e80271204009411b8906004a08bc48500250456243801282230efc00941078786004a056c1b9002501d61e2801280e306ec00940698366004a027c43f00250106262858c803f167c2e6400f86a201c2002c00f0aa6032c0fa8004801f007c0cf8acb001e1e2a00fc0cb13ea001200acdbb00f5) (ReplayFast.packedGroup 5 0x33c2274023802e167c36386a50b7e188400a80550d76005400f801d00fe039407785f31676011c09c401f803e00dc00d801d002e167c050401f803e00dc00d8022803f007c00b81270022027201bc03501d2005c2cf8032806b0074054401f803e004400b80c10009008e00b80f7003a167c0458056803f007400b813701ee00da00ec035003a007c03b802301a1007e00f848d007a005a011c023003e123400680170b3e17346ab815d0d22092c7c682fe807b167c3c74035803a0044074809f003e12340068437005316bc3cc851a803f005400f80530046015400b859f00521e0435d80908053005c00a801d00aa007c02980230d7603ea011c01d00bd007e065801d002a0034086809f01d2146c2d786a50d4e1914349863708b9007600a8003002e006c006859f002a03a403e800f8b9a1a4c3c2400d801a006c007801700a2005c006801b001e005400e80a9000600a200ec00d00360054074801d001e005c2cf83d1003e01143248491086e0134025401d802e003400d800f00460072014c4d1024200d2011c01501d2092c1ae859f0d76174c26885910b2a154c271851102810076006801b014d003e006801b019500360078005002200341ae80170b3e005407480a91d4e173437486b31abe18a404e8095027e1cf408f80450a223c5402d802c801f003400b801d0b3e16fc32c85cd1aae034406f805d010e04940118243001e00a407d832e8053021c12480df00ba167c0148f2d018a0fdc3b3402980ba0fc4030400f8b3e008407d800f1ac9008e2cf86e91abe173400a8091006a011468283d301f60cf200ec00d002e167c00a801d00ee034c36885cd0dd218e46ab8d5f00fe092c02282ff004634142488f1505e20bbc1eb8029052a292a011c24b0069007600680170b3e00742df865901ce025a00ec05d002e167c00a808f003a03dc1a286d10b7e1ba435986770cb218846af803d07ba0fc401181d5024601246828543065e0b8c041403d802e167c00a801d0d8e1a942df86210da21acc1a280f7011e0fdc1e9802303aa048c6958048804701742cf80d9147e091c096875503fe19a4270401d80ba005c2cf801d0da200f479786790d660fc40758337065a243414684e10cd21af4011879f1c7e036c016402387e204a409580bb09c6174a00ec017011e01742cf85bf1e5e19e432c862107e20cdc0e881d5021200741268241019a0cbc0768a22803b167c36886b31e5e1d543a5892f1dba03b4259862c801b007400a80030046003401f8063002e041426a40638d62007c00b400d8046007400a8003002e017c08c8091023a047c03181050019018e0488449075a)) (q (ReplayFast.packedGroup 4 0x123c2c5802880070024001800f0016005402a80b30026039406e80ef011600cc09e86cb1451004e0048003001e168c00985bf0c4200542db805900ee010c59d4013801200540248003001e168c2df864d0012002c09180390609002e00a80550016003474b8e990f9612f425d836110c2004c017400f8012005402a800b0db60032005c0850111000e004800d002a0154229844f000600ea004c00b091a00ac00780e5001201da007c00b0056003c00b801901ba034c2d187f8803312341e6811f003221e40164019801a047c74c88e3023a28b4019401790fa0032007c00b0056003400a800310fa0204246811f1c2a16b406385a300321b1c34786a5006204ec03b400b801a03a406585af086e12442d1878b1a36154c1d68e8b0015003600f801b001a005c2cf800e8037007400d80e8803b007c00b859f003a1ba4347800d0f09007601080170b3e16fc31d801d01220164793808c8043001400b859f00221b4435986e91abe342c00f80e9006a124441c8d030532154c1d6802d1c6e047c04a809c803f00840088015003e008c02080268047005c2cf82050f0203a2010c01500aa007c00b859f0046140c01380370042251a01bc01500aa007c0118503004e006c00b859f0b7e19641028dbb0139008e00b859f002a015400f80230042) (ReplayFast.packedGroup 1 0x30022001c001800d00023a64012400180060044006801500021b6c0128a3710fa08f408f809f000600440748003000a0474027864505fe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25522 : (runProg 6 (evenMask 217) (s25522,get4 s25522 0) p25522).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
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
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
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
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h31 h32 h44 h46 h48 h54 h63 h64 h84 h90 h98 h107 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u95 := (R u31 Z1553 31)
  have u29 := (R u63 (R u32 (R u31 Z1557 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1560 31) 32) 63)
  have u23 := (R u63 (R u32 (R u31 Z1562 31) 32) 63)
  have u15 := (R u63 (R u32 (R u31 Z1563 31) 32) 63)
  have u96 := (R u32 Z1606 32)
  have u112 := (R u48 Z2454 48)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u127 := (R u63 Z3211 63)
  have u124 := (R u128 (R u126 (R u120 Z3301 120) 126) 128)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s25522 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4635,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u48 (R u32 Z774 32) 48),Z5775,(R u48 (R u32 Z774 32) 48),(R u48 (R u32 Z774 32) 48)⟩,⟨(R u7 Z1997 7),(R Z7485 u44 44),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3422⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4948 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z977,Z6791,Z977,Z977⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7710 u98 98),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3696⟩,⟨⟨(R u71 Z370 71),(R (R Z5206 u90 90) u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1311 u28 28) u30 30),Z6934,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2656,(R Z7851 u44 44),Z2656,Z2656⟩,Z3895⟩,⟨⟨Z579,(R (R (R Z5429 u27 27) u29 29) u124 124),Z579,Z579⟩,⟨Z1822,Z7200,Z1822,Z1822⟩,(R u57 Z2939 57),(R (R Z4259 u29 29) u90 90)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4739,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z823 1),(R Z5855 u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z2053 u56 56),(R Z7526 u28 28),(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3458⟩,⟨⟨Z288,(R Z5010 u124 124),Z288,Z288⟩,⟨Z1062,Z6818,Z1062,Z1062⟩,⟨(R (R u48 (R (R Z2475 u44 44) u46 46) 48) u64 64),(R Z7749 u28 28),(R (R u48 (R (R Z2475 u44 44) u46 46) 48) u64 64),(R (R u48 (R (R Z2475 u44 44) u46 46) 48) u64 64)⟩,Z3756⟩,⟨⟨Z436,Z5288,Z436,Z436⟩,⟨Z1490,(R Z7033 u44 44),Z1490,Z1490⟩,Z2681,Z4002⟩,⟨⟨Z599,(R Z5527 u29 29),Z599,Z599⟩,⟨Z1863,Z7276,Z1863,Z1863⟩,(R u62 (R u57 Z2971 57) 62),(R (R Z4306 u90 90) u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4811 u27 27) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z871,Z6731,Z871,Z871⟩,⟨(R u121 Z2128 121),(R Z7590 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3550⟩,⟨⟨(R u71 Z321 71),(R (R Z5064 u84 84) u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1103,(R Z6847 u28 28),Z1103,Z1103⟩,⟨(R u121 Z2547 121),(R Z7797 u98 98),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3801⟩,⟨⟨Z477,(R (R Z5336 u29 29) u90 90),Z477,Z477⟩,⟨(R u65 Z1704 65),Z7076,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z2744 u54 54) u61 61),(R Z4060 u90 90)⟩,⟨⟨Z650,(R Z5561 u29 29),Z650,Z650⟩,⟨Z1908,(R Z7401 u28 28),Z1908,Z1908⟩,(R u63 Z3228 63),(R (R Z4414 u29 29) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4877,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z916 u84 84) u90 90),Z6759,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2283,(R Z7627 u44 44),Z2283,Z2283⟩,Z3635⟩,⟨⟨(R u7 Z338 7),(R Z5132 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u32 Z1193 32),(R Z6874 u44 44),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2613,Z7825,Z2613,Z2613⟩,Z3863⟩,⟨⟨Z525,(R (R Z5382 u90 90) u107 107),Z525,Z525⟩,⟨Z1771,(R Z7145 u98 98),Z1771,Z1771⟩,Z2863,(R (R Z4126 u84 84) u90 90)⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5696 u124 124),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z7446 u28 28),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z3372,Z4567⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4644 u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z785,(R Z5784 u124 124),Z785,Z785⟩,⟨(R u71 Z2013 71),(R Z7491 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3428⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4960 u27 27),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z986,Z6799,Z986,Z986⟩,⟨Z2401,(R Z7723 u44 44),Z2401,Z2401⟩,Z3712⟩,⟨⟨(R u1 Z392 1),(R Z5224 u29 29),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1381,(R (R Z6993 u28 28) u98 98),Z1381,Z1381⟩,Z2662,(R Z3915 u27 27)⟩,⟨⟨Z583,(R Z5465 u27 27),Z583,Z583⟩,⟨Z1830,(R (R Z7249 u28 28) u98 98),Z1830,Z1830⟩,(R u57 Z2946 57),(R Z4272 u90 90)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4752 u84 84) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z840 65),Z6081,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2069,(R Z7530 u28 28),Z2069,Z2069⟩,Z3503⟩,⟨⟨Z292,(R Z5019 u124 124),Z292,Z292⟩,⟨Z1072,Z6832,Z1072,Z1072⟩,⟨(R (R u48 (R (R Z2480 u44 44) u46 46) 48) u64 64),(R Z7753 u28 28),(R (R u48 (R (R Z2480 u44 44) u46 46) 48) u64 64),(R (R u48 (R (R Z2480 u44 44) u46 46) 48) u64 64)⟩,Z3762⟩,⟨⟨Z452,(R Z5308 u124 124),Z452,Z452⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z7049 u44 44),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R Z2692 u56 56),(R Z4014 u107 107)⟩,⟨⟨(R (R Z625 u15 15) u29 29),(R (R Z5540 u29 29) u124 124),(R (R Z625 u15 15) u29 29),(R (R Z625 u15 15) u29 29)⟩,⟨(R Z1867 u98 98),Z7295,(R Z1867 u98 98),(R Z1867 u98 98)⟩,(R u57 Z3020 57),(R (R Z4362 u27 27) u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4839,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z879,(R Z6738 u28 28),Z879,Z879⟩,⟨(R Z2161 u46 46),(R Z7594 u28 28),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3568⟩,⟨⟨(R u71 Z326 71),(R (R Z5080 u84 84) u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z6859 u44 44) u98 98),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2556,(R Z7801 u98 98),Z2556,Z2556⟩,Z3818⟩,⟨⟨(R Z487 u90 90),(R (R Z5361 u90 90) u124 124),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1723,Z7080,Z1723,Z1723⟩,Z2764,Z4082⟩,⟨⟨Z654,(R (R Z5575 u29 29) u124 124),Z654,Z654⟩,⟨Z1920,(R Z7415 u98 98),Z1920,Z1920⟩,Z3319,Z4474⟩⟩,⟨⟨⟨Z162,(R Z4899 u124 124),Z162,Z162⟩,⟨Z954,(R Z6775 u44 44),Z954,Z954⟩,⟨(R (R Z2294 u112 112) u124 124),(R (R Z7648 u28 28) u44 44),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,Z3645⟩,⟨⟨(R u7 Z342 7),(R Z5140 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u120 Z1224 120),(R Z6879 u44 44),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2629,Z7831,Z2629,Z2629⟩,Z3873⟩,⟨⟨(R Z543 u107 107),(R Z5391 u90 90),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1787,Z7153,Z1787,Z1787⟩,(R u120 Z2910 120),(R Z4148 u84 84)⟩,⟨⟨(R u71 Z733 71),(R Z5715 u124 124),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z7450 u28 28),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z3378,Z4575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4703 u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z807 u96 96) u112 112),(R Z5803 u107 107),(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,⟨(R u71 Z2021 71),(R Z7502 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3443⟩,⟨⟨Z268,(R Z4968 u29 29),Z268,Z268⟩,⟨(R (R Z1044 u23 23) u29 29),Z6807,(R (R Z1044 u23 23) u29 29),(R (R Z1044 u23 23) u29 29)⟩,⟨(R u63 Z2413 63),(R (R Z7741 u28 28) u98 98),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3718⟩,⟨⟨(R u65 Z415 65),(R (R Z5233 u29 29) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1390 u95 95),(R (R Z6997 u28 28) u44 44),(R Z1390 u95 95),(R Z1390 u95 95)⟩,Z2666,(R Z3967 u124 124)⟩,⟨⟨Z587,(R (R Z5486 u27 27) u124 124),Z587,Z587⟩,⟨Z1849,(R Z7255 u28 28),Z1849,Z1849⟩,(R u121 Z2956 121),(R Z4282 u90 90)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4782 u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z849 65),Z6716,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2083,(R Z7563 u44 44),Z2083,Z2083⟩,Z3522⟩,⟨⟨Z296,(R (R Z5027 u107 107) u124 124),Z296,Z296⟩,⟨Z1077,Z6836,Z1077,Z1077⟩,⟨(R u57 Z2515 57),(R Z7760 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3778⟩,⟨⟨Z459,(R (R Z5322 u27 27) u90 90),Z459,Z459⟩,⟨Z1659,(R Z7064 u44 44),Z1659,Z1659⟩,(R u120 Z2704 120),Z4030⟩,⟨⟨Z632,(R Z5546 u29 29),Z632,Z632⟩,⟨Z1893,(R Z7322 u28 28),Z1893,Z1893⟩,(R u57 Z3032 57),(R Z4383 u29 29)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4850 u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z887,(R Z6744 u44 44),Z887,Z887⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z7607 u98 98),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3614⟩,⟨⟨(R u71 Z330 71),(R (R Z5094 u27 27) u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1158 71),Z6863,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2582 u54 54),(R Z7811 u98 98),(R Z2582 u54 54),(R Z2582 u54 54)⟩,Z3833⟩,⟨⟨(R Z491 u90 90),(R Z5368 u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1731,Z7104,Z1731,Z1731⟩,(R (R Z2770 u118 118) u125 125),Z4100⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5661 u124 124),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1924,Z7421,Z1924,Z1924⟩,Z3328,Z4498⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4927,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z966 u84 84),Z6782,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7682 u44 44),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3661⟩,⟨⟨(R u71 Z362 71),(R (R Z5155 u84 84) u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1245 57),Z6889,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2635,(R Z7839 u44 44),Z2635,Z2635⟩,Z3877⟩,⟨⟨Z548,(R Z5404 u90 90),Z548,Z548⟩,⟨(R Z1813 u107 107),Z7157,(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R u120 Z2914 120),(R Z4166 u84 84)⟩,⟨⟨(R u71 Z746 71),(R Z5745 u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u7 Z1984 7),(R Z7466 u98 98),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3385,(R Z4590 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4715 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z811,Z5824,Z811,Z811⟩,⟨Z2030,(R Z7518 u44 44),Z2030,Z2030⟩,Z3452⟩,⟨⟨Z284,(R (R Z4977 u29 29) u124 124),Z284,Z284⟩,⟨Z1053,Z6813,Z1053,Z1053⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R Z7745 u28 28) u98 98),(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩,Z3735⟩,⟨⟨(R u65 Z424 65),Z5271,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),Z7017,(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124)⟩,Z2674,(R Z3986 u90 90)⟩,⟨⟨Z593,(R Z5522 u29 29),Z593,Z593⟩,⟨Z1853,(R (R Z7268 u44 44) u98 98),Z1853,Z1853⟩,(R u121 Z2963 121),(R Z4294 u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4794 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z856 65),Z6726,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u121 Z2115 121),(R Z7584 u44 44),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3531⟩,⟨⟨(R (R (R u7 Z317 7) u15 15) u23 23),Z5043,(R (R (R u7 Z317 7) u15 15) u23 23),(R (R (R u7 Z317 7) u15 15) u23 23)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z6843 u28 28),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u121 Z2538 121),(R (R Z7764 u28 28) u44 44),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3789⟩,⟨⟨Z466,(R (R Z5329 u29 29) u90 90),Z466,Z466⟩,⟨(R u65 Z1698 65),Z7070,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2735,(R Z4042 u124 124)⟩,⟨⟨Z641,(R (R Z5553 u29 29) u107 107),Z641,Z641⟩,⟨Z1900,(R Z7370 u98 98),Z1900,Z1900⟩,(R (R Z3093 u28 28) u64 64),(R Z4400 u29 29)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4863,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z912 u84 84) u90 90),Z6749,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2207,Z7616,Z2207,Z2207⟩,Z3619⟩,⟨⟨Z334,(R (R Z5109 u29 29) u84 84),Z334,Z334⟩,⟨(R u71 Z1171 71),Z6867,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R Z2607 u98 98) u118 118) u122 122),(R Z7816 u98 98),(R (R (R Z2607 u98 98) u118 118) u122 122),(R (R (R Z2607 u98 98) u118 118) u122 122)⟩,Z3858⟩,⟨⟨(R Z515 u15 15),(R Z5376 u90 90),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1736,(R (R Z7133 u28 28) u44 44),Z1736,Z1736⟩,(R (R Z2848 u23 23) u56 56),Z4108⟩,⟨⟨Z680,(R Z5674 u107 107),Z680,Z680⟩,⟨Z1937,Z7437,Z1937,Z1937⟩,Z3353,(R Z4545 u124 124)⟩⟩,⟨⟨⟨(R Z192 u84 84),(R Z4942 u90 90),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z971,Z6787,Z971,Z971⟩,⟨Z2334,(R Z7692 u28 28),Z2334,Z2334⟩,Z3677⟩,⟨⟨(R u71 Z366 71),(R Z5178 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1279 121),Z6900,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2647,(R Z7844 u44 44),Z2647,Z2647⟩,Z3881⟩,⟨⟨Z574,(R (R Z5413 u90 90) u124 124),Z574,Z574⟩,⟨(R Z1817 u107 107),(R Z7192 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u128 (R u120 Z2924 120) 128),(R (R Z4182 u84 84) u124 124)⟩,⟨⟨(R u32 Z770 32),(R (R Z5759 u107 107) u124 124),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u7 Z1992 7),Z7472,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3412,(R Z4606 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4641 u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u48 Z776 48),(R Z5777 u124 124),(R u48 Z776 48),(R u48 Z776 48)⟩,⟨(R u71 Z2007 71),Z7486,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3424⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4950 u90 90) u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z980,Z6793,Z980,Z980⟩,⟨(R (R Z2345 u110 110) u125 125),Z7712,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3707⟩,⟨⟨Z386,(R Z5214 u27 27),Z386,Z386⟩,⟨(R Z1312 u28 28),(R Z6936 u28 28),(R Z1312 u28 28),(R Z1312 u28 28)⟩,Z2657,Z3899⟩,⟨⟨Z580,(R (R Z5452 u27 27) u124 124),Z580,Z580⟩,⟨Z1824,Z7212,Z1824,Z1824⟩,(R u57 Z2940 57),(R (R Z4260 u29 29) u90 90)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4741,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z825 1),(R Z5858 u124 124),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u120 Z2059 120),(R (R Z7527 u28 28) u44 44),(R u120 Z2059 120),(R u120 Z2059 120)⟩,Z3491⟩,⟨⟨Z289,Z5015,Z289,Z289⟩,⟨Z1064,Z6822,Z1064,Z1064⟩,⟨(R (R u48 (R (R Z2477 u44 44) u46 46) 48) u64 64),(R (R Z7750 u28 28) u44 44),(R (R u48 (R (R Z2477 u44 44) u46 46) 48) u64 64),(R (R u48 (R (R Z2477 u44 44) u46 46) 48) u64 64)⟩,Z3758⟩,⟨⟨Z440,(R Z5290 u124 124),Z440,Z440⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),Z7038,(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩,Z2682,Z4008⟩,⟨⟨(R (R Z620 u15 15) u29 29),(R Z5528 u29 29),(R (R Z620 u15 15) u29 29),(R (R Z620 u15 15) u29 29)⟩,⟨Z1864,(R Z7283 u44 44),Z1864,Z1864⟩,(R u62 (R u57 Z2972 57) 62),(R (R Z4307 u90 90) u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4822 u29 29),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z873,Z6733,Z873,Z873⟩,⟨Z2136,(R Z7591 u28 28),Z2136,Z2136⟩,Z3563⟩,⟨⟨(R u71 Z322 71),(R Z5069 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1105,(R Z6856 u98 98),Z1105,Z1105⟩,⟨(R u121 Z2548 121),(R Z7798 u98 98),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3803⟩,⟨⟨Z479,(R (R (R Z5338 u29 29) u90 90) u124 124),Z479,Z479⟩,⟨(R Z1706 u98 98),Z7077,(R Z1706 u98 98),(R Z1706 u98 98)⟩,(R Z2745 u61 61),(R Z4062 u27 27)⟩,⟨⟨Z651,(R Z5562 u29 29),Z651,Z651⟩,⟨Z1911,Z7408,Z1911,Z1911⟩,(R u63 (R u31 Z3231 31) 63),(R (R Z4415 u29 29) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4881 u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z938 u23 23) u27 27),(R Z6760 u44 44),(R (R Z938 u23 23) u27 27),(R (R Z938 u23 23) u27 27)⟩,⟨(R (R (R Z2289 u107 107) u112 112) u124 124),(R Z7628 u44 44),(R (R (R Z2289 u107 107) u112 112) u124 124),(R (R (R Z2289 u107 107) u112 112) u124 124)⟩,Z3641⟩,⟨⟨(R u7 Z339 7),(R Z5133 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u32 Z1196 32),Z6875,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2619,(R Z7827 u44 44),Z2619,Z2619⟩,Z3864⟩,⟨⟨Z531,(R (R Z5384 u90 90) u107 107),Z531,Z531⟩,⟨Z1773,(R Z7147 u98 98),Z1773,Z1773⟩,Z2864,(R (R Z4128 u84 84) u90 90)⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5700 u124 124),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1954,(R Z7447 u28 28),Z1954,Z1954⟩,Z3373,Z4568⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4687 u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z795,(R Z5790 u107 107),Z795,Z795⟩,⟨(R u71 Z2016 71),Z7494,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3430⟩,⟨⟨Z247,(R Z4962 u27 27),Z247,Z247⟩,⟨Z989,(R Z6802 u44 44),Z989,Z989⟩,⟨(R u48 Z2402 48),(R Z7727 u44 44),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3713⟩,⟨⟨(R u1 Z395 1),(R (R Z5226 u29 29) u107 107),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1387,(R Z6994 u28 28),Z1387,Z1387⟩,Z2663,Z3935⟩,⟨⟨Z584,(R Z5469 u27 27),Z584,Z584⟩,⟨Z1831,(R Z7250 u28 28),Z1831,Z1831⟩,(R u57 Z2947 57),(R Z4274 u90 90)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4756 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z843 65),(R Z6409 u28 28),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u120 Z2072 120),Z7547,(R u120 Z2072 120),(R u120 Z2072 120)⟩,Z3505⟩,⟨⟨Z293,(R Z5021 u107 107),Z293,Z293⟩,⟨Z1074,Z6833,Z1074,Z1074⟩,⟨Z2507,(R Z7754 u28 28),Z2507,Z2507⟩,Z3763⟩,⟨⟨Z453,(R (R Z5315 u27 27) u90 90),Z453,Z453⟩,⟨(R (R Z1499 u95 95) u125 125),Z7056,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,(R u120 Z2693 120),Z4018⟩,⟨⟨Z628,(R (R Z5542 u29 29) u107 107),Z628,Z628⟩,⟨(R Z1870 u98 98),(R Z7297 u28 28),(R Z1870 u98 98),(R Z1870 u98 98)⟩,(R u57 Z3021 57),(R (R Z4363 u27 27) u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4841,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z882,(R Z6740 u98 98),Z882,Z882⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z7595 u28 28),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,Z3569⟩,⟨⟨(R u71 Z327 71),(R (R Z5084 u84 84) u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z6860 u98 98),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2560,(R Z7802 u98 98),Z2560,Z2560⟩,Z3823⟩,⟨⟨Z488,(R (R Z5364 u90 90) u107 107),Z488,Z488⟩,⟨Z1724,Z7081,Z1724,Z1724⟩,(R (R Z2766 u118 118) u125 125),Z4084⟩,⟨⟨Z657,(R Z5577 u29 29),Z657,Z657⟩,⟨Z1921,Z7416,Z1921,Z1921⟩,Z3321,(R Z4478 u107 107)⟩⟩,⟨⟨⟨Z163,(R (R Z4905 u84 84) u90 90),Z163,Z163⟩,⟨Z958,Z6779,Z958,Z958⟩,⟨Z2295,(R Z7649 u28 28),Z2295,Z2295⟩,Z3647⟩,⟨⟨(R u7 Z343 7),(R (R Z5146 u84 84) u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z6880 u44 44),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2630,Z7832,Z2630,Z2630⟩,Z3874⟩,⟨⟨(R Z544 u107 107),(R Z5392 u90 90),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1788,(R Z7154 u44 44),Z1788,Z1788⟩,(R u120 Z2911 120),(R Z4152 u84 84)⟩,⟨⟨(R u71 Z736 71),(R (R Z5723 u107 107) u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z1975 u98 98) u110 110) u118 118),(R Z7452 u28 28),(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R (R Z1975 u98 98) u110 110) u118 118)⟩,Z3380,Z4576⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4704 u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z808 u96 96) u112 112),(R (R Z5805 u107 107) u124 124),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨(R u71 Z2022 71),(R Z7512 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3445⟩,⟨⟨Z269,(R (R Z4970 u29 29) u107 107),Z269,Z269⟩,⟨(R Z1046 u23 23),(R Z6808 u28 28),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u63 Z2418 63),(R (R Z7742 u28 28) u98 98),(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3719⟩,⟨⟨(R u65 Z418 65),(R Z5256 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1391,(R Z6998 u28 28),Z1391,Z1391⟩,Z2668,Z3974⟩,⟨⟨Z588,(R (R Z5497 u27 27) u124 124),Z588,Z588⟩,⟨Z1850,(R Z7256 u28 28),Z1850,Z1850⟩,(R u121 Z2957 121),(R Z4284 u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4785 u29 29) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z851 65),Z6720,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u57 Z2086 57),(R Z7568 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3524⟩,⟨⟨Z298,Z5030,Z298,Z298⟩,⟨Z1079,Z6837,Z1079,Z1079⟩,⟨(R u57 Z2516 57),(R Z7761 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3780⟩,⟨⟨Z460,(R (R Z5323 u27 27) u90 90),Z460,Z460⟩,⟨(R u1 Z1663 1),Z7067,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z2716 u84 84) u124 124),Z4032⟩,⟨⟨Z635,(R Z5547 u29 29),Z635,Z635⟩,⟨Z1894,(R (R Z7358 u28 28) u44 44),Z1894,Z1894⟩,(R u121 Z3059 121),(R Z4384 u29 29)⟩⟩,⟨⟨⟨(R Z87 u98 98),(R Z4857 u124 124),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z897,Z6745,Z897,Z897⟩,⟨(R (R (R Z2187 u98 98) u110 110) u122 122),(R Z7610 u98 98),(R (R (R Z2187 u98 98) u110 110) u122 122),(R (R (R Z2187 u98 98) u110 110) u122 122)⟩,Z3615⟩,⟨⟨(R u71 Z331 71),(R (R (R Z5100 u27 27) u84 84) u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1161 71),Z6864,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2585 u54 54),(R (R Z7812 u44 44) u98 98),(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3835⟩,⟨⟨(R Z492 u90 90),(R Z5369 u90 90),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨Z1732,Z7121,Z1732,Z1732⟩,Z2825,Z4104⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5668,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1925,(R Z7424 u28 28),Z1925,Z1925⟩,Z3341,(R Z4505 u124 124)⟩⟩,⟨⟨⟨Z189,Z4933,Z189,Z189⟩,⟨(R Z967 u84 84),(R Z6783 u28 28),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z7689 u28 28) u98 98),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3663⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5163 u84 84) u107 107) u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1274 121),Z6894,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2642,Z7841,Z2642,Z2642⟩,Z3878⟩,⟨⟨Z551,(R (R Z5406 u90 90) u124 124),Z551,Z551⟩,⟨Z1814,(R Z7163 u44 44),Z1814,Z1814⟩,(R u128 (R u120 Z2921 120) 128),(R Z4168 u84 84)⟩,⟨⟨(R u71 Z749 71),(R Z5748 u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u7 Z1986 7),Z7469,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3386,(R Z4592 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4735 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z814 1),(R Z5826 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u48 Z2032 48),Z7520,(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3454⟩,⟨⟨Z285,Z4996,Z285,Z285⟩,⟨Z1054,(R Z6814 u44 44),Z1054,Z1054⟩,⟨(R (R Z2451 u112 112) u127 127),(R (R Z7746 u28 28) u98 98),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3737⟩,⟨⟨(R u65 Z427 65),Z5273,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1443 u90 90) u96 96) u124 124),Z7020,(R (R (R Z1443 u90 90) u96 96) u124 124),(R (R (R Z1443 u90 90) u96 96) u124 124)⟩,Z2675,(R Z3988 u90 90)⟩,⟨⟨Z594,(R (R Z5523 u29 29) u107 107),Z594,Z594⟩,⟨Z1854,(R Z7270 u98 98),Z1854,Z1854⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4296 u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4795 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z859,(R Z6727 u44 44),Z859,Z859⟩,⟨(R u121 Z2117 121),Z7585,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3534⟩,⟨⟨(R u71 Z318 71),(R Z5045 u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z6844 u28 28) u44 44),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u121 Z2541 121),(R (R Z7765 u28 28) u44 44),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3794⟩,⟨⟨Z467,(R (R Z5330 u29 29) u90 90),Z467,Z467⟩,⟨(R u65 Z1700 65),Z7071,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R Z2740 u54 54) u61 61),(R Z4044 u124 124)⟩,⟨⟨Z644,(R (R Z5555 u29 29) u107 107),Z644,Z644⟩,⟨Z1902,(R Z7392 u44 44),Z1902,Z1902⟩,(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z4402 u29 29)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4866 u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z913 u84 84),(R Z6754 u28 28),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2209,Z7621,Z2209,Z2209⟩,Z3620⟩,⟨⟨(R u7 Z335 7),(R (R Z5110 u29 29) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1174 71),Z6869,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2608 u118 118) u122 122),Z7821,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3859⟩,⟨⟨(R Z517 u27 27),(R Z5377 u90 90),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1738,(R Z7134 u28 28),Z1738,Z1738⟩,(R u120 Z2852 120),(R Z4114 u124 124)⟩,⟨⟨Z683,(R (R Z5678 u107 107) u124 124),Z683,Z683⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z7440 u44 44),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z3355,(R Z4554 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4943 u90 90) u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z973,Z6788,Z973,Z973⟩,⟨Z2336,(R (R Z7693 u28 28) u44 44),Z2336,Z2336⟩,Z3689⟩,⟨⟨(R u71 Z367 71),(R (R Z5181 u84 84) u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1280 121),Z6920,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2648,(R Z7845 u44 44),Z2648,Z2648⟩,Z3882⟩,⟨⟨Z575,(R (R Z5425 u27 27) u29 29),Z575,Z575⟩,⟨Z1818,Z7195,Z1818,Z1818⟩,(R u120 (R Z2927 u118 118) 120),(R Z4247 u124 124)⟩,⟨⟨(R u48 Z771 48),Z5762,(R u48 Z771 48),(R u48 Z771 48)⟩,⟨(R u7 Z1993 7),(R Z7479 u44 44),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3413,(R (R Z4614 u107 107) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4642 u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u48 (R u32 Z777 32) 48),Z5779,(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,⟨(R u71 Z2010 71),Z7487,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3425⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4956 u27 27),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z982,Z6795,Z982,Z982⟩,⟨(R (R Z2346 u110 110) u125 125),Z7713,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3708⟩,⟨⟨Z387,(R (R Z5220 u27 27) u124 124),Z387,Z387⟩,⟨(R (R Z1314 u28 28) u30 30),Z6940,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,Z2660,(R Z3903 u84 84)⟩,⟨⟨Z581,(R (R Z5462 u27 27) u124 124),Z581,Z581⟩,⟨Z1825,(R Z7217 u28 28),Z1825,Z1825⟩,(R u57 Z2941 57),(R Z4266 u90 90)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4745,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u1 Z827 1),(R Z5864 u124 124),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u120 Z2062 120),(R Z7528 u28 28),(R u120 Z2062 120),(R u120 Z2062 120)⟩,Z3498⟩,⟨⟨Z290,Z5016,Z290,Z290⟩,⟨Z1067,(R Z6829 u28 28),Z1067,Z1067⟩,⟨(R (R u48 (R Z2478 u46 46) 48) u64 64),(R Z7751 u28 28),(R (R u48 (R Z2478 u46 46) 48) u64 64),(R (R u48 (R Z2478 u46 46) 48) u64 64)⟩,Z3759⟩,⟨⟨Z446,(R Z5301 u124 124),Z446,Z446⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),(R Z7043 u28 28),(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩,Z2686,Z4010⟩,⟨⟨(R (R Z623 u15 15) u29 29),(R (R Z5530 u29 29) u124 124),(R (R Z623 u15 15) u29 29),(R (R Z623 u15 15) u29 29)⟩,⟨(R Z1865 u98 98),(R Z7287 u44 44),(R Z1865 u98 98),(R Z1865 u98 98)⟩,Z3018,(R Z4322 u27 27)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4824 u29 29) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z875,Z6735,Z875,Z875⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z7592 u28 28),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,Z3564⟩,⟨⟨(R u71 Z324 71),(R (R Z5071 u84 84) u124 124),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1108,(R Z6857 u98 98),Z1108,Z1108⟩,⟨(R u121 Z2550 121),(R (R Z7799 u44 44) u98 98),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3805⟩,⟨⟨Z481,(R Z5355 u90 90),Z481,Z481⟩,⟨Z1718,(R Z7078 u44 44),Z1718,Z1718⟩,Z2757,(R Z4067 u29 29)⟩,⟨⟨Z652,(R (R Z5564 u29 29) u124 124),Z652,Z652⟩,⟨Z1914,Z7412,Z1914,Z1914⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z4416 u29 29) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4892 u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z940 u23 23),Z6762,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R (R (R Z2291 u107 107) u112 112) u124 124),(R Z7629 u44 44),(R (R (R Z2291 u107 107) u112 112) u124 124),(R (R (R Z2291 u107 107) u112 112) u124 124)⟩,Z3642⟩,⟨⟨(R u7 Z340 7),(R (R Z5136 u84 84) u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1205 u23 23) u56 56),Z6876,(R (R Z1205 u23 23) u56 56),(R (R Z1205 u23 23) u56 56)⟩,⟨Z2620,(R Z7828 u44 44),Z2620,Z2620⟩,Z3866⟩,⟨⟨Z540,(R (R Z5386 u90 90) u107 107),Z540,Z540⟩,⟨Z1779,(R Z7150 u98 98),Z1779,Z1779⟩,(R Z2877 u127 127),(R Z4142 u84 84)⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5703 u124 124),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R (R Z1971 u98 98) u110 110) u118 118),(R Z7448 u28 28),(R (R (R Z1971 u98 98) u110 110) u118 118),(R (R (R Z1971 u98 98) u110 110) u118 118)⟩,Z3375,Z4572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4701 u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z805 u96 96),(R Z5791 u107 107),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R u71 Z2018 71),(R Z7497 u44 44),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3434⟩,⟨⟨Z265,(R (R Z4964 u27 27) u124 124),Z265,Z265⟩,⟨Z1023,Z6803,Z1023,Z1023⟩,⟨(R u63 (R u48 Z2404 48) 63),(R Z7728 u44 44),(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,Z3715⟩,⟨⟨(R u1 Z398 1),(R Z5230 u29 29),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1388 u95 95),(R Z6995 u28 28),(R Z1388 u95 95),(R Z1388 u95 95)⟩,Z2664,(R Z3939 u107 107)⟩,⟨⟨Z585,(R (R Z5471 u27 27) u124 124),Z585,Z585⟩,⟨Z1834,(R (R Z7253 u28 28) u44 44),Z1834,Z1834⟩,(R (R u57 Z2948 57) u61 61),(R Z4276 u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4760 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z845 65),Z6641,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u120 Z2075 120),(R Z7557 u44 44),(R u120 Z2075 120),(R u120 Z2075 120)⟩,Z3519⟩,⟨⟨Z294,(R Z5023 u107 107),Z294,Z294⟩,⟨Z1075,Z6834,Z1075,Z1075⟩,⟨(R u57 Z2509 57),(R (R Z7755 u28 28) u44 44),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3764⟩,⟨⟨Z456,(R (R Z5317 u27 27) u90 90),Z456,Z456⟩,⟨(R u32 (R u31 Z1614 31) 32),(R Z7058 u28 28),(R u32 (R u31 Z1614 31) 32),(R u32 (R u31 Z1614 31) 32)⟩,Z2695,Z4020⟩,⟨⟨Z629,(R Z5543 u29 29),Z629,Z629⟩,⟨Z1871,Z7301,Z1871,Z1871⟩,(R u63 (R u57 Z3029 57) 63),(R (R Z4364 u27 27) u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4847 u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z883,Z6741,Z883,Z883⟩,⟨Z2166,(R Z7596 u28 28),Z2166,Z2166⟩,Z3570⟩,⟨⟨(R u71 Z328 71),(R (R (R Z5086 u84 84) u90 90) u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z6861 u98 98),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2576,(R (R Z7808 u44 44) u98 98),Z2576,Z2576⟩,Z3824⟩,⟨⟨(R Z489 u90 90),(R Z5365 u90 90),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨Z1726,(R Z7097 u28 28),Z1726,Z1726⟩,(R (R Z2767 u118 118) u125 125),(R Z4086 u107 107)⟩,⟨⟨Z663,(R (R Z5579 u29 29) u124 124),Z663,Z663⟩,⟨Z1922,(R Z7419 u44 44),Z1922,Z1922⟩,Z3323,Z4482⟩⟩,⟨⟨⟨Z164,(R Z4917 u84 84),Z164,Z164⟩,⟨Z961,Z6780,Z961,Z961⟩,⟨Z2310,(R Z7651 u28 28),Z2310,Z2310⟩,Z3649⟩,⟨⟨(R u7 Z344 7),(R Z5149 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1235,Z6882,Z1235,Z1235⟩,⟨Z2632,(R Z7837 u44 44),Z2632,Z2632⟩,Z3875⟩,⟨⟨Z546,(R Z5393 u90 90),Z546,Z546⟩,⟨Z1790,Z7155,Z1790,Z1790⟩,(R u128 (R u120 Z2912 120) 128),(R (R Z4154 u84 84) u107 107)⟩,⟨⟨(R u71 Z740 71),(R Z5730 u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R (R Z1976 u98 98) u110 110) u118 118),(R Z7461 u98 98),(R (R (R Z1976 u98 98) u110 110) u118 118),(R (R (R Z1976 u98 98) u110 110) u118 118)⟩,Z3382,(R Z4581 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4713 u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z809 u96 96) u112 112),(R (R Z5809 u107 107) u124 124),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u71 Z2023 71),Z7515,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3446⟩,⟨⟨Z270,(R Z4973 u29 29),Z270,Z270⟩,⟨(R (R Z1049 u23 23) u29 29),(R Z6810 u98 98),(R (R Z1049 u23 23) u29 29),(R (R Z1049 u23 23) u29 29)⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R Z7743 u28 28) u98 98),(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩,Z3722⟩,⟨⟨(R u65 Z421 65),(R Z5266 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1392 u95 95),(R Z6999 u28 28),(R Z1392 u95 95),(R Z1392 u95 95)⟩,Z2669,Z3976⟩,⟨⟨Z590,(R (R Z5501 u27 27) u124 124),Z590,Z590⟩,⟨Z1851,(R Z7265 u98 98),Z1851,Z1851⟩,(R u121 Z2961 121),(R Z4290 u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4787 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z853 65),(R Z6723 u98 98),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u57 Z2089 57),(R Z7578 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3528⟩,⟨⟨(R u7 Z306 7),Z5032,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1082,(R (R Z6840 u28 28) u98 98),Z1082,Z1082⟩,⟨(R u57 Z2518 57),(R Z7762 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3783⟩,⟨⟨Z461,(R (R (R Z5325 u27 27) u90 90) u124 124),Z461,Z461⟩,⟨(R u1 Z1666 1),Z7068,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2719,Z4034⟩,⟨⟨Z637,(R (R Z5549 u29 29) u124 124),Z637,Z637⟩,⟨Z1898,(R Z7359 u28 28),Z1898,Z1898⟩,(R (R (R Z3069 u107 107) u124 124) u127 127),(R (R Z4386 u29 29) u107 107)⟩⟩,⟨⟨⟨Z88,(R Z4859 u107 107),Z88,Z88⟩,⟨Z909,Z6746,Z909,Z909⟩,⟨(R (R (R Z2188 u98 98) u110 110) u122 122),Z7612,(R (R (R Z2188 u98 98) u110 110) u122 122),(R (R (R Z2188 u98 98) u110 110) u122 122)⟩,Z3616⟩,⟨⟨(R u71 Z332 71),(R (R Z5103 u29 29) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1165 71),(R Z6865 u44 44),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2586 u54 54),(R (R Z7813 u44 44) u98 98),(R Z2586 u54 54),(R Z2586 u54 54)⟩,Z3837⟩,⟨⟨Z493,(R (R Z5371 u90 90) u124 124),Z493,Z493⟩,⟨Z1734,(R Z7130 u28 28),Z1734,Z1734⟩,(R u63 Z2836 63),Z4106⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5670 u124 124),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1928,(R Z7434 u28 28),Z1928,Z1928⟩,Z3351,(R Z4506 u124 124)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4935 u124 124),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z968 u84 84),(R Z6785 u98 98),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7690 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3665⟩,⟨⟨(R u71 Z364 71),(R Z5168 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1276 121),Z6895,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2643,Z7842,Z2643,Z2643⟩,Z3879⟩,⟨⟨Z557,(R Z5408 u90 90),Z557,Z557⟩,⟨(R Z1815 u107 107),(R Z7167 u44 44),(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R u128 (R u120 Z2922 120) 128),(R Z4170 u84 84)⟩,⟨⟨(R Z754 u95 95),(R Z5755 u107 107),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R u7 Z1987 7),(R Z7470 u44 44),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3388,(R Z4600 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4736 u27 27),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z817 1),(R Z5830 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u48 Z2041 48),(R Z7524 u28 28),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3455⟩,⟨⟨Z286,Z4998,Z286,Z286⟩,⟨Z1056,Z6815,Z1056,Z1056⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R Z7747 u28 28) u98 98),(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,Z3738⟩,⟨⟨(R u65 Z428 65),(R Z5275 u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1445 u84 84) u96 96) u124 124),(R Z7031 u44 44),(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124)⟩,Z2676,(R Z3990 u27 27)⟩,⟨⟨Z596,(R Z5524 u29 29),Z596,Z596⟩,⟨Z1861,Z7273,Z1861,Z1861⟩,(R u62 (R u57 Z2966 57) 62),(R Z4298 u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4797 u90 90) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z864,Z6729,Z864,Z864⟩,⟨(R u121 Z2119 121),Z7586,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3545⟩,⟨⟨(R u71 Z319 71),(R Z5049 u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z6845 u28 28),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u121 Z2542 121),(R Z7766 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3795⟩,⟨⟨Z470,(R (R (R Z5331 u29 29) u90 90) u107 107),Z470,Z470⟩,⟨(R u65 Z1701 65),(R Z7072 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R Z2741 u54 54) u61 61),(R Z4052 u84 84)⟩,⟨⟨Z646,(R (R (R Z5557 u29 29) u107 107) u124 124),Z646,Z646⟩,⟨Z1903,Z7398,Z1903,Z1903⟩,(R (R (R Z3097 u28 28) u44 44) u64 64),(R Z4404 u29 29)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4868 u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z6756 u98 98),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z2210 u44 44),Z7622,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3632⟩,⟨⟨(R u7 Z336 7),(R (R Z5111 u29 29) u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1177 u95 95),Z6872,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R (R (R Z2611 u98 98) u118 118) u122 122),Z7822,(R (R (R Z2611 u98 98) u118 118) u122 122),(R (R (R Z2611 u98 98) u118 118) u122 122)⟩,Z3860⟩,⟨⟨(R (R Z519 u15 15) u27 27),(R Z5378 u90 90),(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨Z1765,(R Z7135 u28 28),Z1765,Z1765⟩,(R u120 Z2854 120),(R Z4115 u124 124)⟩,⟨⟨Z689,(R Z5685 u124 124),Z689,Z689⟩,⟨(R (R Z1948 u46 46) u54 54),Z7442,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z3357,Z4560⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4944 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z974,(R Z6789 u44 44),Z974,Z974⟩,⟨Z2339,(R Z7695 u28 28),Z2339,Z2339⟩,Z3690⟩,⟨⟨(R u71 Z368 71),(R (R Z5185 u84 84) u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1282 u90 90),(R Z6922 u28 28),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2649,(R Z7849 u44 44),Z2649,Z2649⟩,Z3884⟩,⟨⟨Z576,(R (R Z5426 u27 27) u29 29),Z576,Z576⟩,⟨Z1819,Z7197,Z1819,Z1819⟩,(R u57 Z2935 57),(R (R Z4254 u27 27) u90 90)⟩,⟨⟨(R u32 Z772 32),Z5764,(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R u7 Z1995 7),Z7480,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3415,(R (R Z4615 u107 107) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4643 u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u48 (R u32 Z778 32) 48),(R Z5781 u124 124),(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,⟨(R u71 Z2012 71),Z7490,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3427⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4958 u27 27),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z983,(R Z6796 u28 28),Z983,Z983⟩,⟨(R Z2347 u125 125),Z7716,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3710⟩,⟨⟨(R u1 Z389 1),(R Z5223 u29 29),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1376,(R Z6961 u28 28),Z1376,Z1376⟩,Z2661,(R Z3911 u90 90)⟩,⟨⟨Z582,(R (R Z5464 u27 27) u107 107),Z582,Z582⟩,⟨Z1828,Z7224,Z1828,Z1828⟩,(R u57 Z2945 57),(R Z4270 u90 90)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4749 u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u1 Z828 1),Z6041,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u120 Z2068 120),(R Z7529 u28 28),(R u120 Z2068 120),(R u120 Z2068 120)⟩,Z3500⟩,⟨⟨Z291,Z5017,Z291,Z291⟩,⟨Z1070,(R Z6831 u98 98),Z1070,Z1070⟩,⟨(R (R u48 (R Z2479 u44 44) 48) u64 64),(R Z7752 u28 28),(R (R u48 (R Z2479 u44 44) 48) u64 64),(R (R u48 (R Z2479 u44 44) 48) u64 64)⟩,Z3760⟩,⟨⟨Z450,(R Z5305 u124 124),Z450,Z450⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),Z7046,(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩,(R Z2691 u56 56),Z4012⟩,⟨⟨(R Z624 u29 29),(R (R Z5533 u29 29) u107 107),(R Z624 u29 29),(R Z624 u29 29)⟩,⟨(R Z1866 u98 98),(R Z7288 u44 44),(R Z1866 u98 98),(R Z1866 u98 98)⟩,(R u63 (R u57 Z3019 57) 63),(R (R Z4334 u27 27) u107 107)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4838,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z877,Z6737,Z877,Z877⟩,⟨(R (R Z2159 u44 44) u46 46),(R (R Z7593 u28 28) u44 44),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,Z3566⟩,⟨⟨(R u71 Z325 71),(R (R Z5077 u84 84) u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1114,(R Z6858 u98 98),Z1114,Z1114⟩,⟨(R u121 Z2551 121),(R Z7800 u98 98),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3806⟩,⟨⟨Z484,(R Z5359 u90 90),Z484,Z484⟩,⟨Z1720,Z7079,Z1720,Z1720⟩,Z2761,Z4076⟩,⟨⟨Z653,(R Z5573 u29 29),Z653,Z653⟩,⟨Z1919,(R Z7413 u28 28),Z1919,Z1919⟩,Z3318,Z4470⟩⟩,⟨⟨⟨Z141,(R Z4896 u124 124),Z141,Z141⟩,⟨(R (R Z943 u23 23) u27 27),Z6774,(R (R Z943 u23 23) u27 27),(R (R Z943 u23 23) u27 27)⟩,⟨(R (R (R Z2293 u107 107) u112 112) u124 124),(R (R Z7644 u28 28) u98 98),(R (R (R Z2293 u107 107) u112 112) u124 124),(R (R (R Z2293 u107 107) u112 112) u124 124)⟩,Z3644⟩,⟨⟨(R u7 Z341 7),(R Z5138 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u120 Z1212 120),(R Z6878 u44 44),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2623,(R Z7829 u44 44),Z2623,Z2623⟩,Z3868⟩,⟨⟨(R Z541 u107 107),(R (R (R Z5388 u90 90) u107 107) u124 124),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1782,Z7152,Z1782,Z1782⟩,(R u128 (R u120 Z2909 120) 128),(R Z4144 u84 84)⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5713,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R (R Z1973 u98 98) u118 118),(R (R Z7449 u28 28) u44 44),(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,Z3376,Z4574⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4702 u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z806 u112 112),(R (R Z5794 u107 107) u124 124),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨(R u71 Z2019 71),Z7499,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3441⟩,⟨⟨Z267,(R Z4967 u29 29),Z267,Z267⟩,⟨Z1030,Z6804,Z1030,Z1030⟩,⟨(R u63 (R u48 Z2407 48) 63),(R Z7729 u44 44),(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,Z3716⟩,⟨⟨(R u1 Z402 1),(R Z5231 u29 29),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1389 u95 95),(R Z6996 u28 28),(R Z1389 u95 95),(R Z1389 u95 95)⟩,Z2665,Z3955⟩,⟨⟨Z586,(R (R (R Z5479 u27 27) u107 107) u124 124),Z586,Z586⟩,⟨Z1837,(R Z7254 u28 28),Z1837,Z1837⟩,(R u121 Z2955 121),(R (R Z4278 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4766 u84 84) u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z847 65),(R Z6689 u44 44),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z2078 u112 112),(R Z7561 u44 44),(R Z2078 u112 112),(R Z2078 u112 112)⟩,Z3521⟩,⟨⟨Z295,(R Z5025 u107 107),Z295,Z295⟩,⟨Z1076,(R Z6835 u44 44),Z1076,Z1076⟩,⟨(R u57 Z2512 57),(R (R Z7759 u28 28) u44 44),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3776⟩,⟨⟨Z457,(R (R Z5321 u27 27) u90 90),Z457,Z457⟩,⟨(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),Z7062,(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64)⟩,(R u120 Z2698 120),Z4028⟩,⟨⟨Z631,(R Z5545 u29 29),Z631,Z631⟩,⟨Z1879,(R Z7312 u98 98),Z1879,Z1879⟩,(R u63 (R u57 Z3030 57) 63),(R Z4374 u29 29)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4849,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z884,Z6743,Z884,Z884⟩,⟨(R (R (R Z2183 u98 98) u110 110) u122 122),(R Z7605 u98 98),(R (R (R Z2183 u98 98) u110 110) u122 122),(R (R (R Z2183 u98 98) u110 110) u122 122)⟩,Z3613⟩,⟨⟨(R u71 Z329 71),(R (R (R Z5093 u27 27) u84 84) u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z6862 u98 98),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R Z2581 u54 54),(R Z7810 u98 98),(R Z2581 u54 54),(R Z2581 u54 54)⟩,Z3830⟩,⟨⟨(R Z490 u90 90),(R Z5367 u90 90),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1729,Z7100,Z1729,Z1729⟩,(R (R Z2769 u118 118) u125 125),Z4098⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5582 u29 29) u124 124),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1923,Z7420,Z1923,Z1923⟩,Z3326,Z4494⟩⟩,⟨⟨⟨Z165,(R (R Z4919 u84 84) u124 124),Z165,Z165⟩,⟨(R Z964 u84 84),Z6781,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2313,Z7668,Z2313,Z2313⟩,Z3651⟩,⟨⟨(R u71 Z361 71),(R Z5153 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1244 57),Z6883,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2634,(R Z7838 u44 44),Z2634,Z2634⟩,Z3876⟩,⟨⟨Z547,(R (R Z5395 u90 90) u124 124),Z547,Z547⟩,⟨Z1791,Z7156,Z1791,Z1791⟩,(R u128 (R u120 Z2913 120) 128),(R Z4160 u84 84)⟩,⟨⟨(R u71 Z742 71),(R Z5741 u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u7 Z1981 7),(R Z7463 u98 98),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3384,(R Z4582 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4714 u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z810 u96 96) u112 112),(R (R Z5812 u107 107) u124 124),(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨Z2024,Z7517,Z2024,Z2024⟩,Z3451⟩,⟨⟨Z272,(R Z4975 u29 29),Z272,Z272⟩,⟨Z1051,Z6811,Z1051,Z1051⟩,⟨(R (R Z2449 u107 107) u112 112),(R (R (R Z7744 u28 28) u44 44) u98 98),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,Z3733⟩,⟨⟨(R u65 Z422 65),(R Z5268 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1393 u95 95),(R Z7009 u98 98),(R Z1393 u95 95),(R Z1393 u95 95)⟩,Z2670,(R Z3978 u84 84)⟩,⟨⟨Z591,(R (R Z5504 u27 27) u124 124),Z591,Z591⟩,⟨Z1852,(R Z7267 u98 98),Z1852,Z1852⟩,(R u121 Z2962 121),(R Z4292 u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4790 u90 90) u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z854 65),Z6724,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u57 Z2095 57),Z7581,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3530⟩,⟨⟨(R u7 Z310 7),(R Z5034 u124 124),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1088,(R Z6841 u28 28),Z1088,Z1088⟩,⟨(R u121 Z2535 121),(R (R Z7763 u28 28) u44 44),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3786⟩,⟨⟨Z462,(R (R Z5328 u29 29) u90 90),Z462,Z462⟩,⟨(R u1 Z1672 1),Z7069,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2731,Z4036⟩,⟨⟨Z638,(R (R Z5551 u29 29) u107 107),Z638,Z638⟩,⟨Z1899,(R Z7361 u28 28),Z1899,Z1899⟩,(R (R Z3092 u44 44) u64 64),(R Z4397 u29 29)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4860,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z911 u84 84) u90 90),Z6747,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2204,Z7613,Z2204,Z2204⟩,Z3618⟩,⟨⟨(R u71 Z333 71),(R (R (R Z5106 u29 29) u84 84) u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1167 71),Z6866,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2590,(R (R Z7814 u44 44) u98 98),Z2590,Z2590⟩,Z3854⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R Z5374 u90 90),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨Z1735,(R Z7132 u28 28),Z1735,Z1735⟩,(R u63 Z2839 63),Z4107⟩,⟨⟨Z679,(R Z5672 u107 107),Z679,Z679⟩,⟨Z1931,(R Z7436 u98 98),Z1931,Z1931⟩,Z3352,(R Z4508 u124 124)⟩⟩,⟨⟨⟨(R Z191 u84 84),(R (R Z4937 u27 27) u90 90),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z969,Z6786,Z969,Z969⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7691 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3675⟩,⟨⟨(R u71 Z365 71),(R (R Z5170 u84 84) u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1277 121),(R Z6897 u44 44),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2645,(R Z7843 u44 44),Z2645,Z2645⟩,Z3880⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z5410 u90 90) u124 124),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R Z1816 u107 107),Z7170,(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R u120 Z2923 120),(R Z4176 u84 84)⟩,⟨⟨Z758,(R Z5757 u107 107),Z758,Z758⟩,⟨(R u7 Z1990 7),Z7471,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3390,(R Z4602 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4737 u29 29),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z819 1),(R Z5833 u124 124),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u48 Z2045 48),(R Z7525 u28 28),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3456⟩,⟨⟨Z287,(R Z5000 u124 124),Z287,Z287⟩,⟨Z1058,Z6816,Z1058,Z1058⟩,⟨(R u48 Z2463 48),(R Z7748 u28 28),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3739⟩,⟨⟨(R u65 Z431 65),(R (R Z5283 u107 107) u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R Z7032 u44 44),(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124)⟩,Z2680,(R Z3994 u29 29)⟩,⟨⟨Z598,(R Z5526 u29 29),Z598,Z598⟩,⟨Z1862,Z7275,Z1862,Z1862⟩,(R u62 (R u57 Z2970 57) 62),(R Z4300 u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4799 u27 27) u29 29),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z869,Z6730,Z869,Z869⟩,⟨(R u121 Z2126 121),(R (R Z7589 u28 28) u98 98),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3547⟩,⟨⟨(R u71 Z320 71),(R Z5052 u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z6846 u28 28),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u121 Z2544 121),(R Z7768 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3800⟩,⟨⟨Z473,(R (R Z5334 u29 29) u90 90),Z473,Z473⟩,⟨(R u65 Z1703 65),Z7075,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R Z2743 u54 54) u61 61),(R Z4058 u90 90)⟩,⟨⟨Z647,(R Z5560 u29 29),Z647,Z647⟩,⟨Z1905,Z7400,Z1905,Z1905⟩,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R Z4405 u29 29)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4874 u107 107) u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z915 u90 90),Z6757,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z2212 u44 44),(R Z7623 u44 44),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3633⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5113 u29 29) u84 84) u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1182,Z6873,Z1182,Z1182⟩,⟨(R (R (R Z2612 u98 98) u118 118) u122 122),(R Z7823 u44 44),(R (R (R Z2612 u98 98) u118 118) u122 122),(R (R (R Z2612 u98 98) u118 118) u122 122)⟩,Z3861⟩,⟨⟨Z522,(R (R Z5380 u90 90) u124 124),Z522,Z522⟩,⟨Z1770,(R Z7136 u28 28),Z1770,Z1770⟩,(R u120 Z2855 120),(R Z4124 u84 84)⟩,⟨⟨(R Z700 u110 110),Z5693,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z7445 u28 28) u98 98),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3359,Z4566⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4946 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z976,Z6790,Z976,Z976⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7707 u98 98),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3691⟩,⟨⟨(R u71 Z369 71),(R (R Z5188 u84 84) u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1310 u28 28) u30 30),Z6926,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2651,(R Z7850 u44 44),Z2651,Z2651⟩,Z3885⟩,⟨⟨Z578,(R (R Z5427 u27 27) u29 29),Z578,Z578⟩,⟨Z1821,(R Z7198 u44 44),Z1821,Z1821⟩,(R u57 Z2936 57),(R (R Z4258 u29 29) u90 90)⟩,⟨⟨(R u48 Z773 48),(R Z5766 u124 124),(R u48 Z773 48),(R u48 Z773 48)⟩,⟨(R u7 Z1996 7),(R Z7483 u44 44),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3417,Z4628⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25522 ok25522)
