import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private def s16957 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 8412697182392592056374) (lf 286725) (lf 286725)) (node (lf 783720904639398026) (lf 14497022088) (lf 783720904639398026) (lf 783720904639398026)) (lf 122610245099727) (lf 3359083)) (node (node (lf 1433739) (lf 1116998268758081600) (lf 1433739) (lf 1433739)) (node (lf 1499191) (lf 1071971071932874794) (lf 1499191) (lf 1499191)) (lf 7584145449) (lf 864791193341919286)) (node (node (lf 12416376969) (lf 1130496974353940492) (lf 12416376969) (lf 12416376969)) (lf 125358554259588) (lf 9445818464107209818288) (lf 1080990363735162982)) (node (node (lf 14966579355) (lf 1130525563669954602) (lf 14966579355) (lf 14966579355)) (lf 972894631594852500) (lf 3178765) (lf 1035944469373550632))) (node (node (node (lf 1335443) (lf 1035933474257109050) (lf 1335443) (lf 1335443)) (node (lf 1062946280693907620) (lf 8781343810401557757964) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 141302345490641) (lf 3441021)) (node (node (lf 14026940557) (lf 8412724220483030745172) (lf 14026940557) (lf 14026940557)) (lf 136902151184567) (lf 59930564976683) (lf 116557561364538)) (node (node (lf 972878684649324680) (lf 138001058545686) (lf 972878684649324680) (lf 972878684649324680)) (lf 12249124504285601153036) (lf 1126035161941164210) (lf 954848888547131420)) (node (node (lf 12953329821) (lf 1130534361910591562) (lf 12953329821) (lf 12953329821)) (lf 15101272279) (lf 3490077) (lf 1117024657037197352))) (node (node (node (lf 1122439) (lf 119853881704506) (lf 1122439) (lf 1122439)) (node (lf 1450033) (lf 118759605043220) (lf 1450033) (lf 1450033)) (lf 15504023779) (lf 1008892087766876188)) (node (node (lf 7748434236364146507923) (lf 9150666049822886068324) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4362575901) (lf 7315497005) (lf 1035933476740448320)) (node (node (lf 1286173) (lf 999883787524096026) (lf 1286173) (lf 1286173)) (lf 132506252353743) (lf 16577650871) (lf 9150593952646429409308)) (node (node (lf 12013854883) (lf 114359142514708) (lf 12013854883) (lf 12013854883)) (lf 12765561280206010400794) (lf 3309873) (lf 1026915279751970860))) (node (node (node (lf 42334217805837) (lf 1035933474257207360) (lf 42334217805837) (lf 42334217805837)) (node (lf 8855301943827497320592) (lf 828755800930730020) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 843815) (lf 131950724382760)) (node (node (lf 14295474325) (lf 137999716253732) (lf 14295474325) (lf 14295474325)) (lf 140750441873584) (lf 1080995317645164718) (lf 1008923973604081750)) (node (node (lf 990879889489084556) (lf 138001058660388) (lf 990879889489084556) (lf 990879889489084556)) (lf 14698602707) (lf 1941725) (lf 119852807700520)) (node (node (lf 127005875364007) (lf 101166210940966) (lf 127005875364007) (lf 127005875364007)) (lf 6241755165) (lf 3490125) (lf 1026920777309962294)))) (node (node (node (node (lf 9518817198302440800260) (lf 9150566945342316298294) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 1417261) (lf 14497120392) (lf 1417261) (lf 1417261)) (lf 1008928926708908190) (lf 3359091)) (node (node (lf 1695879) (lf 1035944469373550668) (lf 1695879) (lf 1695879)) (node (lf 100617327796375) (lf 118760813297738) (lf 100617327796375) (lf 100617327796375)) (lf 8121098341) (lf 963870385144250422)) (node (node (lf 12416458901) (lf 1130514566540247052) (lf 12416458901) (lf 12416458901)) (lf 58829174317131) (lf 679987) (lf 1117024658312331376)) (node (node (lf 53328528793629) (lf 138002669371440) (lf 53328528793629) (lf 53328528793629)) (lf 12618104422856248672278) (lf 3211535) (lf 1117010363385823272))) (node (node (node (lf 1409392645) (lf 119852807847994) (lf 1409392645) (lf 1409392645)) (node (lf 3288719399) (lf 828755799320117260) (lf 3288719399) (lf 3288719399)) (lf 123709890896033) (lf 3359103)) (node (node (lf 11879587985) (lf 9150611997831264501844) (lf 11879587985) (lf 11879587985)) (lf 2039993) (lf 13355938164705535475754) (lf 125353654517818)) (node (node (lf 50031738724379) (lf 138003206029334) (lf 50031738724379) (lf 50031738724379)) (lf 647243) (lf 2023543) (lf 85769020981276)) (node (node (lf 15101075617) (lf 138004682899566) (lf 15101075617) (lf 15101075617)) (lf 16711885013) (lf 3277089) (lf 864785690750566444))) (node (node (node (lf 1138699) (lf 1080987063388209210) (lf 1138699) (lf 1138699)) (node (lf 62126769446957) (lf 972865490777276442) (lf 62126769446957) (lf 62126769446957)) (lf 15504007331) (lf 94567328481320)) (node (node (lf 1243039678521843716) (lf 137998105485324) (lf 1243039678521843716) (lf 1243039678521843716)) (lf 532539) (lf 1957999) (lf 116557561364556)) (node (node (lf 18143888187405) (lf 1130494776672829472) (lf 18143888187405) (lf 18143888187405)) (lf 131955422773392) (lf 140754200477912) (lf 94563100622888)) (node (node (lf 55528357437477) (lf 107762206965782) (lf 55528357437477) (lf 55528357437477)) (lf 9224362949183415074970) (lf 3408193) (lf 1116987273641558060))) (node (node (node (lf 6346382602072256233604) (lf 9150539929242110165056) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1466531) (lf 107764488912934) (lf 1466531) (lf 1466531)) (lf 135255904018658) (lf 864785695783780396)) (node (node (lf 12282159251) (lf 16845832328) (lf 12282159251) (lf 12282159251)) (lf 614467) (lf 1974385) (lf 1117010364392734806)) (node (node (lf 2214846487) (lf 1130534359360454692) (lf 2214846487) (lf 2214846487)) (lf 14698569875) (lf 909407) (lf 131948912001064)) (node (node (lf 1035927981531652230) (lf 999890385868931110) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 15101305045) (lf 3490133) (lf 864791189114060854)))) (node (node (node (node (lf 1335429) (lf 8855473083357955145782) (lf 1335429) (lf 1335429)) (node (lf 26941055082509) (lf 14497218696) (lf 26941055082509) (lf 26941055082509)) (lf 193520556818524) (lf 3424633)) (node (node (lf 7600842271574581133446) (lf 1117015860944044108) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1107986675685277846) (lf 1071978769453793374) (lf 1107986675685277846) (lf 1107986675685277846)) (lf 8120999977) (lf 1035927978913873974)) (node (node (lf 14564139157) (lf 1130488178797658132) (lf 14564139157) (lf 14564139157)) (lf 58829979607107) (lf 2023635) (lf 1080949679992406044)) (node (node (lf 10625612834976808796176) (lf 138002266783818) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 9076798002144061571222) (lf 3326223) (lf 1035951066443415592))) (node (node (node (lf 11074084997) (lf 136347495530554) (lf 11074084997) (lf 11074084997)) (node (lf 909359) (lf 107764488699916) (lf 909359) (lf 909359)) (lf 9445746397716005191888) (lf 85771235426332)) (node (node (lf 1543675923) (lf 9150666042126304673878) (lf 1543675923) (lf 1543675923)) (lf 3959840811) (lf 7315742821) (lf 136348770959418)) (node (node (lf 87421711769747) (lf 1130493676758532122) (lf 87421711769747) (lf 87421711769747)) (lf 909391) (lf 974951) (lf 8265006121918684200988)) (node (node (lf 2886000675) (lf 693631317556019212) (lf 2886000675) (lf 2886000675)) (lf 52233044189259) (lf 3309863) (lf 1026915279751823404))) (node (node (node (lf 614411) (lf 126450951569466) (lf 614411) (lf 614411)) (node (lf 91882494649641645491191824) (lf 7453250302382673575962) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 130307497435301) (lf 9328754728)) (node (node (lf 117108525670547) (lf 138000118751274) (lf 117108525670547) (lf 117108525670547)) (lf 483359) (lf 7584210991) (lf 9329000524)) (node (node (lf 85837127663781805736230924) (lf 138001058627616) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 1728595) (lf 140754200232120) (lf 1116987273641295912)) (node (node (lf 15369347237) (lf 747682209665957914) (lf 15369347237) (lf 15369347237)) (lf 6241869909) (lf 3227975) (lf 9150620983040286703660))) (node (node (node (lf 774704907278172292) (lf 8412697187890150195264) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12416606373) (lf 8781559997477323096102) (lf 12416606373) (lf 12416606373)) (lf 135255904018598) (lf 981879286095626284)) (node (node (lf 7896026205551422750854) (lf 138003608567902) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 15235375299) (lf 132507192107185) (lf 1035951068658057312)) (node (node (lf 6375596059) (lf 1130514568285077542) (lf 6375596059) (lf 6375596059)) (lf 12544308438262509879316) (lf 17249018049) (lf 1035933474257109032)) (node (node (lf 3288670247) (lf 107763549143082) (lf 3288670247) (lf 3288670247)) (lf 1826911) (lf 3490139) (lf 8265006136212335362102)))) (node (node (node (node (lf 1597575) (lf 963875879145439290) (lf 1597575) (lf 1597575)) (node (lf 97318390292645) (lf 828744804203675660) (lf 97318390292645) (lf 97318390292645)) (lf 123710025212113) (lf 3219847)) (node (node (lf 3288604689) (lf 136347495776332) (lf 3288604689) (lf 3288604689)) (lf 12953526455) (lf 925737) (lf 1080963975456096310)) (node (node (lf 14564139145) (lf 1130493676490096662) (lf 14564139145) (lf 14564139145)) (lf 113263322349706) (lf 2056371) (lf 819740897981153308)) (node (node (lf 106113677910173) (lf 114362766237770) (lf 106113677910173) (lf 106113677910173)) (lf 123709622509781) (lf 3326231) (lf 1117018059967332392))) (node (node (node (lf 13221601413) (lf 981902372551442490) (lf 13221601413) (lf 13221601413)) (node (lf 11745452199) (lf 972862191839690772) (lf 11745452199) (lf 11745452199)) (lf 9445746397715736690848) (lf 85771235721244)) (node (node (lf 14161191059) (lf 9150666047623862812768) (lf 14161191059) (lf 14161191059)) (lf 4362575931) (lf 7584194637) (lf 981890281211904064)) (node (node (lf 8043492070650799079562) (lf 138001058578458) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 14966972619) (lf 16712130775) (lf 1116978477548535836)) (node (node (lf 11476967587) (lf 720657313366802452) (lf 11476967587) (lf 11476967587)) (lf 50033349713947) (lf 3440941) (lf 8043645201829859950636))) (node (node (node (lf 1663115) (lf 1117024657037197370) (lf 1663115) (lf 1663115)) (node (lf 132504104607917) (lf 972888580521803802) (lf 132504104607917) (lf 132504104607917)) (lf 129757741613220) (lf 119856096297000)) (node (node (lf 1220741) (lf 137998642511892) (lf 1220741) (lf 1220741)) (lf 4362477601) (lf 132507192058063) (lf 1080980468130512980)) (node (node (lf 88521223348365) (lf 1130525562998865952) (lf 88521223348365) (lf 88521223348365)) (lf 14430150867) (lf 2056429) (lf 1026920777309929512)) (node (node (lf 10846928735012546469922) (lf 118757591679002) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 6510321741) (lf 3244363) (lf 100060658876470))) (node (node (node (lf 1302673) (lf 8486529200181396406336) (lf 1302673) (lf 1302673)) (node (lf 12349489300) (lf 972874287944171562) (lf 12349489300) (lf 12349489300)) (lf 843877) (lf 94567328989228)) (node (node (lf 14563860629) (lf 1130488178260787212) (lf 14563860629) (lf 14563860629)) (lf 116561454579844) (lf 141303419117745) (lf 125353654567012)) (node (node (lf 10805829787) (lf 1130500274902138922) (lf 10805829787) (lf 10805829787)) (lf 117112149942421) (lf 3227907) (lf 7114162216)) (node (node (lf 58827831877675) (lf 114361021562928) (lf 58827831877675) (lf 58827831877675)) (lf 6376087639) (lf 3440993) (lf 9150449851752004452406))))) (node (node (node (node (node (lf 286739) (lf 8486484158687564480566) (lf 286739) (lf 286739)) (node (lf 95669055742090) (lf 122058139828318) (lf 95669055742090) (lf 95669055742090)) (lf 1008928926708973774) (lf 3211631)) (node (node (lf 1695883) (lf 9150666030031676768320) (lf 1695883) (lf 1695883)) (node (lf 3691307031) (lf 118759605272624) (lf 3691307031) (lf 3691307031)) (lf 991335) (lf 100064886882358)) (node (node (lf 14563860617) (lf 792710508083281932) (lf 14563860617) (lf 14563860617)) (lf 843863) (lf 1153054011731607728) (lf 1117019160754192486)) (node (node (lf 14966579351) (lf 1130534359763107882) (lf 14966579351) (lf 14966579351)) (lf 990909030104334484) (lf 3195149) (lf 1080980466318344232))) (node (node (node (lf 1597587) (lf 105560230330426) (lf 1597587) (lf 1597587)) (node (lf 1062946280693907596) (lf 972867688861040652) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 123710025113761) (lf 3473789)) (node (node (lf 10805715081) (lf 8486511196778003169364) (lf 10805715081) (lf 10805715081)) (lf 16711622839) (lf 61030076801099) (lf 117657073008698)) (node (node (lf 972878685320429704) (lf 1130514567211335702) (lf 972878685320429704) (lf 972878685320429704)) (lf 12249124504285601153036) (lf 991349) (lf 981870486714007580)) (node (node (lf 15100813469) (lf 122059750285406) (lf 15100813469) (lf 15100813469)) (lf 16711885015) (lf 3522845) (lf 7084369473998944649260))) (node (node (node (lf 1237127) (lf 1117012562409111610) (lf 1237127) (lf 1237127)) (node (lf 35737416605737) (lf 6494019608349008805910) (lf 35737416605737) (lf 35737416605737)) (lf 15369789635) (lf 1026906486276390940)) (node (node (lf 1220629) (lf 9150666050922397696102) (lf 1220629) (lf 1220629)) (lf 4094009373) (lf 16175177957) (lf 105562445267008)) (node (node (lf 18143888236565) (lf 1130525562596212762) (lf 18143888236565) (lf 18143888236565)) (lf 132506252353681) (lf 1117028512710705334) (lf 9150611967044938924060)) (node (node (lf 15235080355) (lf 118757189025812) (lf 15235080355) (lf 15235080355)) (lf 9224371956933029675210) (lf 3522875) (lf 1035922479140929580))) (node (node (node (lf 80999653353768227677749252) (lf 1116998268757835840) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1080969475564880016) (lf 972870989006585892) (lf 1080969475564880016) (lf 1080969475564880016)) (lf 7449927719) (lf 136348770959400)) (node (node (lf 1252030385236402194) (lf 137999850471462) (lf 1252030385236402194) (lf 1252030385236402194)) (lf 140750441873568) (lf 131957436039342) (lf 1035945571099918422)) (node (node (lf 990878240020267148) (lf 1130514568150859812) (lf 990878240020267148) (lf 990878240020267148)) (lf 14430134467) (lf 140754267504860) (lf 123151745237032)) (node (node (lf 819750800901554310) (lf 107763280707622) (lf 819750800901554310) (lf 819750800901554310)) (lf 15101305051) (lf 3375445) (lf 1035927976698921014)))) (node (node (node (node (lf 1106053) (lf 1008906379203444790) (lf 1106053) (lf 1106053)) (node (lf 26941055131685) (lf 122058945134686) (lf 26941055131685) (lf 26941055131685)) (lf 1008928926440472734) (lf 3252619)) (node (node (lf 1433759) (lf 1117009263874179148) (lf 1433759) (lf 1433759)) (node (lf 135801968320663) (lf 14497218744) (lf 135801968320663) (lf 135801968320663)) (lf 925797) (lf 981884783653765174)) (node (node (lf 14563942549) (lf 138002669076492) (lf 14563942549) (lf 14563942549)) (lf 50032947060803) (lf 13651122103079349665842) (lf 774704900767809564)) (node (node (lf 35736342732817) (lf 138003206242352) (lf 35736342732817) (lf 35736342732817)) (lf 122610110881943) (lf 3244303) (lf 1035947767908483112))) (node (node (node (lf 2483134469) (lf 123151745384506) (lf 2483134469) (lf 2483134469)) (node (lf 401455) (lf 7453250294686092181516) (lf 401455) (lf 401455)) (lf 141302345441489) (lf 3383707)) (node (node (lf 14027071633) (lf 8412697199984778100822) (lf 14027071633) (lf 14027071633)) (lf 16711688377) (lf 13355938164705535279146) (lf 126453166161978)) (node (node (lf 85231410240267290920763402) (lf 1130525562327777302) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 6375989323) (lf 991351) (lf 1116978477548388380)) (node (node (lf 8265006124671624773776) (lf 138003609223262) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 16711950553) (lf 3162407) (lf 94563100737580))) (node (node (node (lf 106507) (lf 1117015860944044090) (lf 106507) (lf 106507)) (node (lf 35737416572945) (lf 8781370839695903424538) (lf 35737416572945) (lf 35737416572945)) (lf 1876069) (lf 100064886702120)) (node (node (lf 1220755) (lf 137999045009434) (lf 1220755) (lf 1220755)) (lf 532535) (lf 62129856929895) (lf 119856096297036)) (node (node (lf 85837127663781805736280084) (lf 1130496975696117792) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1080987069898670224) (lf 140754200477880) (lf 1035922479140667432)) (node (node (lf 125905692565667) (lf 909809597228335126) (lf 125905692565667) (lf 125905692565667)) (lf 9224371956382669815962) (lf 3522881) (lf 9150539918246993887276))) (node (node (node (lf 702640716170477700) (lf 8043744292016778559552) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1466515) (lf 909828290939273254) (lf 1466515) (lf 1466515)) (lf 1108016365720846502) (lf 94567328743468)) (node (node (lf 14429642899) (lf 138002266390602) (lf 14429642899) (lf 14429642899)) (lf 13624713411) (lf 7584211053) (lf 1008926172627337306)) (node (node (lf 270367) (lf 1130496976098770982) (lf 270367) (lf 270367)) (lf 8043744303020015894674) (lf 210014640652382) (lf 136347495383080)) (node (node (lf 8486322024707295297670) (lf 1071947979906990118) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 15101304989) (lf 3424599) (lf 7822284278442500816950)))) (node (node (node (node (lf 1597573) (lf 9150620988537844842550) (lf 1597573) (lf 1597573)) (node (lf 90673421238059478307651620) (lf 122059750441054) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1585320401457348640) (lf 3449251)) (node (node (lf 1187857) (lf 125351439925324) (lf 1187857) (lf 1187857)) (node (lf 9076626847213796245654) (lf 14497218756) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 827433) (lf 1035927979182309430)) (node (node (lf 12416458889) (lf 1130491477332590612) (lf 12416458889) (lf 12416458889)) (lf 99740291179273090748661770) (lf 2023603) (lf 7084324429206577840156)) (node (node (lf 87046201075363972919820304) (lf 16846028984) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 1108004270019068054) (lf 3227925) (lf 123152416636968))) (node (node (node (lf 13221568645) (lf 1008922871206674490) (lf 13221568645) (lf 13221568645)) (node (lf 11879702699) (lf 114361558466572) (lf 11879702699) (lf 11879702699)) (lf 8302034753247350751392) (lf 774704907143184412)) (node (node (lf 1812127763) (lf 9150593986731289870426) (lf 1812127763) (lf 1812127763)) (lf 3959840795) (lf 7315742797) (lf 105562445021248)) (node (node (lf 120407194837147) (lf 1130494776270176282) (lf 120407194837147) (lf 120407194837147)) (lf 14027448523) (lf 974935) (lf 864776897476165660)) (node (node (lf 3422904355) (lf 107761535877132) (lf 3422904355) (lf 3422904355)) (lf 51133398212635) (lf 3195179) (lf 94565114003500))) (node (node (node (lf 1155211) (lf 1080990361923141690) (lf 1155211) (lf 1155211)) (node (lf 91882494649641645491159056) (lf 118759605092378) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (lf 129757741859012) (lf 116557561364520)) (node (node (lf 14295408787) (lf 138000521404464) (lf 14295408787) (lf 14295408787)) (lf 11732417493144888000542) (lf 7449960551) (lf 131950724382796)) (node (node (lf 88521223397525) (lf 1130514567882424352) (lf 88521223397525) (lf 88521223397525)) (lf 5839167571) (lf 2056411) (lf 100059450884136)) (node (node (lf 15369281669) (lf 765696608175472666) (lf 15369281669) (lf 15369281669)) (lf 6241869901) (lf 3260743) (lf 1080958476085968940))) (node (node (node (lf 9961593105864873607178) (lf 8855419045659984740416) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 12013838485) (lf 8781650069469870669862) (lf 12013838485) (lf 12013838485)) (lf 1108016365720846502) (lf 1008900883859898412)) (node (node (lf 10805764245) (lf 138004682309742) (lf 10805764245) (lf 10805764245)) (lf 125908377182403) (lf 141303419363505) (lf 123154631311456)) (node (node (lf 253975) (lf 138002669289510) (lf 253975) (lf 253975)) (lf 1531287651155091476) (lf 17248952545) (lf 1080969471201902632)) (node (node (lf 3288670245) (lf 999892584892186666) (lf 3288670245) (lf 3288670245)) (lf 53332690034775) (lf 3342687) (lf 8412580088802280210486)))) (node (node (node (node (lf 1204363) (lf 981890277923356730) (lf 1204363) (lf 1204363)) (node (lf 97318390292621) (lf 6272586616372495335436) (lf 97318390292621) (lf 97318390292621)) (lf 123710025212065) (lf 3375485)) (node (node (lf 9731940489) (lf 9150548947436481200212) (lf 9731940489) (lf 9731940489)) (lf 1515703) (lf 991273) (lf 1116992772475125814)) (node (node (lf 828750302433935496) (lf 1130494776001740822) (lf 828750302433935496) (lf 828750302433935496)) (lf 119860593516682) (lf 1859795) (lf 8486322014807327686684)) (node (node (lf 12953329823) (lf 138002669584458) (lf 12953329823) (lf 12953329823)) (lf 136903762043093) (lf 3195163) (lf 1080990361923141672))) (node (node (node (lf 11074183301) (lf 1117010363385823290) (lf 11074183301) (lf 11074183301)) (node (lf 16040452267) (lf 8781343814799604269076) (lf 16040452267) (lf 16040452267)) (lf 9445746396616225063072) (lf 954848892238331932)) (node (node (lf 10403111059) (lf 1035953265735155812) (lf 10403111059) (lf 10403111059)) (lf 4094124077) (lf 7584194605) (lf 1008911878976176192)) (node (node (lf 981871590655615114) (lf 1130514567479771162) (lf 981871590655615114) (lf 981871590655615114)) (lf 16040714443) (lf 16712130743) (lf 8486457122796149047324)) (node (node (lf 12013838499) (lf 747678911131074580) (lf 12013838499) (lf 12013838499)) (lf 12765570287955625001034) (lf 3457325) (lf 8265006130714777223212))) (node (node (node (lf 1155085) (lf 981890277923455040) (lf 1155085) (lf 1155085)) (node (lf 132504104607889) (lf 118761215705114) (lf 132504104607889) (lf 132504104607889)) (lf 1892455) (lf 125353654517800)) (node (node (lf 14295408773) (lf 137998776729622) (lf 14295408773) (lf 14295408773)) (lf 1441187618913386528) (lf 132507192058031) (lf 1117009265149542484)) (node (node (lf 121506572181645) (lf 1130534359092019232) (lf 121506572181645) (lf 121506572181645)) (lf 14698586323) (lf 2056413) (lf 1035927976698888232)) (node (node (lf 10847144907794660253730) (lf 107762878054432) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 6510321693) (lf 3342667) (lf 963870381587251254))) (node (node (node (lf 1433745) (lf 9150611986836148224064) (lf 1433745) (lf 1433745)) (node (lf 101167016476820) (lf 909828291207708714) (lf 101167016476820) (lf 101167016476820)) (lf 6913040425) (lf 1080958477897957420)) (node (node (lf 10805764233) (lf 720652914045222924) (lf 10805764233) (lf 10805764233)) (lf 125357547602052) (lf 1153054011731837136) (lf 1080989264223535204)) (node (node (lf 10805829783) (lf 138001058709546) (lf 10805829783) (lf 10805829783)) (lf 121510599237829) (lf 3260675) (lf 131948912148520)) (node (node (lf 90067113590792198824411146) (lf 999895883427070000) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 105784551419033653416149022) (lf 3490145) (lf 8265096208204882935862))))) (node (node (node (node (node (lf 548883) (lf 981884781439172662) (lf 548883) (lf 548883)) (node (lf 94569476931722) (lf 111063828856906) (lf 94569476931722) (lf 94569476931722)) (lf 8265145767599913156766) (lf 3285391)) (node (node (lf 1302663) (lf 981901273039798348) (lf 1302663) (lf 1302663)) (node (lf 101717107957927) (lf 118761215885360) (lf 101717107957927) (lf 101717107957927)) (lf 8121016361) (lf 954863185889493046)) (node (node (lf 14564139159) (lf 1130500272888872972) (lf 14564139159) (lf 14564139159)) (lf 1468229559387799618) (lf 1153054011597390000) (lf 131950724382826)) (node (node (lf 999887088878043286) (lf 138001058758704) (lf 999887088878043286) (lf 999887088878043286)) (lf 1761367) (lf 3244301) (lf 1117009263874179112))) (node (node (node (lf 1597603) (lf 1080969471201902650) (lf 1597603) (lf 1597603)) (node (lf 1062944631225090188) (lf 828753600296828940) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 123709890961617) (lf 3506557)) (node (node (lf 11879456905) (lf 8855446078252865290324) (lf 11879456905) (lf 11879456905)) (lf 1581241) (lf 61030076604459) (lf 119856096297018)) (node (node (lf 972878685320413320) (lf 114359276576790) (lf 972878685320413320) (lf 972878685320413320)) (lf 1495254456089550860) (lf 958565) (lf 1008892084880883740)) (node (node (lf 123708011454621) (lf 138003609157726) (lf 123708011454621) (lf 123708011454621)) (lf 136904298930389) (lf 3178785) (lf 819749695282135084))) (node (node (node (lf 1368199) (lf 1026943867054456890) (lf 1368199) (lf 1368199)) (node (lf 62125695672361) (lf 909828289865531414) (lf 62125695672361) (lf 62125695672361)) (lf 15369789603) (lf 1035913685531148316)) (node (node (lf 46731190509587) (lf 1117024657037197418) (lf 46731190509587) (lf 46731190509587)) (lf 4362559543) (lf 16175177901) (lf 1080969473014235200)) (node (node (lf 18143888236557) (lf 1130534358689366042) (lf 18143888236557) (lf 18143888236557)) (lf 131956429430990) (lf 2039929) (lf 9150620974244193681436)) (node (node (lf 15235113123) (lf 999880490264281108) (lf 15235113123) (lf 15235113123)) (lf 9224371956933029675162) (lf 3277119) (lf 94565114150956))) (node (node (node (lf 81000834017446539126980612) (lf 8265096213702441074752) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1466419) (lf 972874287541518372) (lf 1466419) (lf 1466419)) (lf 131407143526567) (lf 819749699509993516)) (node (node (lf 1252047977422446610) (lf 138000118906922) (lf 1252047977422446610) (lf 1252047977422446610)) (lf 140750441808032) (lf 1080995317645164718) (lf 117657073172566)) (node (node (lf 990879889489035404) (lf 138002669273124) (lf 990879889489035404) (lf 990879889489035404)) (lf 14430134419) (lf 974959) (lf 125351036928040)) (node (node (lf 1035923583015338118) (lf 909818393321357350) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 14832853205) (lf 3391829) (lf 100062672142390)))) (node (node (node (node (lf 1138821) (lf 9150611981338590085174) (lf 1138821) (lf 1138821)) (node (lf 26941055131661) (lf 130855038156910) (lf 26941055131661) (lf 26941055131661)) (lf 1004422578034032798) (lf 3375481)) (node (node (lf 1695903) (lf 1008926169741606988) (lf 1695903) (lf 1695903)) (node (lf 828762948696850582) (lf 122060287705182) (lf 828762948696850582) (lf 828762948696850582)) (lf 7584129065) (lf 1008906381418037302)) (node (node (lf 12416360585) (lf 1130525561656688652) (lf 12416360585) (lf 12416360585)) (lf 58829979623499) (lf 2056439) (lf 1035913683047612444)) (node (node (lf 53328528777233) (lf 1130525564072607792) (lf 53328528777233) (lf 53328528777233)) (lf 1108007568621101266) (lf 3260687) (lf 1080983764853276712))) (node (node (node (lf 9463472261) (lf 125351037075514) (lf 9463472261) (lf 9463472261)) (node (lf 385067) (lf 972870987395973132) (lf 385067) (lf 385067)) (lf 123709622460577) (lf 3408255)) (node (node (lf 14027202705) (lf 9150566962934502342742) (lf 14027202705) (lf 14027202705)) (lf 4094124075) (lf 1941613) (lf 9329000506)) (node (node (lf 85232590957989897477251082) (lf 1130534358420930582) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 7449731147) (lf 8121147479) (lf 7822284264148849655836)) (node (node (lf 1335331) (lf 1071978764957499486) (lf 1335331) (lf 1335331)) (lf 1117015867454570708) (lf 3211559) (lf 981879282807029804))) (node (node (node (lf 221195) (lf 1035953265466703930) (lf 221195) (lf 221195)) (node (lf 62126769446953) (lf 6494019610548032061466) (lf 62126769446953) (lf 62126769446953)) (lf 13134604257418382426148) (lf 9328607272)) (node (node (lf 14295408787) (lf 137999447662624) (lf 14295408787) (lf 14295408787)) (lf 483383) (lf 7584211051) (lf 123154631229516)) (node (node (lf 85837127663781805736280076) (lf 792721503199559712) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1080987069898670224) (lf 1153058410315055288) (lf 94565113888808)) (node (node (lf 15369281699) (lf 114359276732438) (lf 15369281699) (lf 15369281699)) (lf 1810525) (lf 3547567) (lf 8043744281021662281772))) (node (node (node (lf 774698310208405636) (lf 9150548936441364922432) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12282388643) (lf 114361558679590) (lf 12282388643) (lf 12282388643)) (lf 130857387704486) (lf 954857688331354156)) (node (node (lf 12282224791) (lf 16846028936) (lf 12282224791) (lf 12282224791)) (lf 14161584323) (lf 7584210993) (lf 119856096428122)) (node (node (lf 2080595991) (lf 1130500274633703462) (lf 2080595991) (lf 2080595991)) (lf 1744981) (lf 17249018097) (lf 981890277923356712)) (node (node (lf 26940786663461) (lf 792727002032767018) (lf 26940786663461) (lf 26940786663461)) (lf 14832803997) (lf 3359067) (lf 7896071254737473241142)))) (node (node (node (node (lf 1204359) (lf 105558217064506) (lf 1204359) (lf 1204359)) (node (lf 90673421238057828838834188) (lf 122060287311966) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 1585320401457348640) (lf 3506553)) (node (node (lf 2214731789) (lf 1117019159478976588) (lf 2214731789) (lf 2214731789)) (node (lf 1107986675685179542) (lf 130856380924014) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 991345) (lf 100062672109579)) (node (node (lf 14563942537) (lf 1130488178931875862) (lf 14563942537) (lf 14563942537)) (lf 99740291233317385788735498) (lf 2056419) (lf 8486276978811053899804)) (node (node (lf 10625756967207516225552) (lf 138003608961118) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 1108007568621101206) (lf 3227927) (lf 1035953265466703912))) (node (node (node (lf 10000375941) (lf 1026937269984591930) (lf 10000375941) (lf 10000375941)) (node (lf 11879702695) (lf 118759604977676) (lf 11879702695) (lf 11879702695)) (lf 9445746397716005191840) (lf 819740903416971292)) (node (node (lf 10403094675) (lf 9150612001129799385178) (lf 10403094675) (lf 10403094675)) (lf 3959775259) (lf 7315742765) (lf 954868683447631936)) (node (node (lf 120407060603027) (lf 1130496975293464602) (lf 120407060603027) (lf 120407060603027)) (lf 14966989007) (lf 7986798647) (lf 9150449837458353291292)) (node (node (lf 6644129827) (lf 118756652154892) (lf 6644129827) (lf 6644129827)) (lf 52232909905995) (lf 3244331) (lf 1116987273641410604))) (node (node (node (lf 1269899) (lf 1117019159478976570) (lf 1269899) (lf 1269899)) (node (lf 132503030849709) (lf 999900282681540634) (lf 132503030849709) (lf 132503030849709)) (lf 129757741858980) (lf 117656804573224)) (node (node (lf 1286293) (lf 138003608412254) (lf 1286293) (lf 1286293)) (lf 1581121) (lf 7449960527) (lf 963886877550231636)) (node (node (lf 88521223397517) (lf 114359947665440) (lf 88521223397517) (lf 88521223397517)) (lf 6107603027) (lf 1711431637323710524) (lf 864791188308672552)) (node (node (lf 1026915284114751620) (lf 792718205939744794) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 6241869853) (lf 3342663) (lf 1116987273641803820))) (node (node (node (lf 1187979) (lf 9150566950839874437184) (lf 1187979) (lf 1187979)) (node (lf 12416491669) (lf 828759099868315690) (lf 12416491669) (lf 12416491669)) (lf 7584145509) (lf 1026915282369413164)) (node (node (lf 10134659209) (lf 1130484879725854732) (lf 10134659209) (lf 10134659209)) (lf 125908377182341) (lf 132507191877809) (lf 1117015861950873696)) (node (node (lf 6375596055) (lf 1130525563401519142) (lf 6375596055) (lf 6375596055)) (lf 119311307530437) (lf 17248952513) (lf 1116998268757737512)) (node (node (lf 1400875) (lf 101166882029616) (lf 1400875) (lf 1400875)) (lf 6510338139) (lf 3375457) (lf 8486367065097252634678)))) (node (node (node (node (lf 1335435) (lf 1008911876090232890) (lf 1335435) (lf 1335435)) (node (lf 95119232770189) (lf 828747003226963980) (lf 95119232770189) (lf 95119232770189)) (lf 123710025179345) (lf 3391869)) (node (node (lf 10805715085) (lf 8265123246295321624660) (lf 10805715085) (lf 10805715085)) (lf 16711622839) (lf 61030211084363) (lf 105562444922938)) (node (node (lf 972865490509791368) (lf 1130496975025029142) (lf 972865490509791368) (lf 972865490509791368)) (lf 119860392116362) (lf 1859763) (lf 864776894657544220)) (node (node (lf 15100813471) (lf 138003206455370) (lf 15100813471) (lf 15100813471)) (lf 14564384981) (lf 3244315) (lf 1117019159478976552))) (node (node (node (lf 13221666949) (lf 1008926169741606970) (lf 13221666949) (lf 13221666949)) (node (lf 16040452263) (lf 972870987932844052) (lf 16040452263) (lf 16040452263)) (lf 1859683) (lf 963856091224653852)) (node (node (lf 14161207443) (lf 8855473108646722584676) (lf 14161207443) (lf 14161207443)) (lf 4094124061) (lf 7315693645) (lf 1026926277485690944)) (node (node (lf 981870491076804746) (lf 114359545012250) (lf 981870491076804746) (lf 981870491076804746)) (lf 16040845519) (lf 16577781975) (lf 9150539909450900865052)) (node (node (lf 15235063971) (lf 101165002981396) (lf 15235063971) (lf 15235063971)) (lf 12765570287955625000986) (lf 3522861) (lf 864785693569187884))) (node (node (node (lf 42333143965709) (lf 1008911876090331200) (lf 42333143965709) (lf 42333143965709)) (node (lf 864788446912544912) (lf 114361558630432) (lf 864788446912544912) (lf 864788446912544912)) (lf 909415) (lf 126453166161960)) (node (node (lf 1745045) (lf 137999045165082) (lf 1745045) (lf 1745045)) (lf 106115288670369) (lf 131957436235982) (lf 981902375839809622)) (node (node (lf 720662262378037388) (lf 1130494776941264932) (lf 720662262378037388) (lf 720662262378037388)) (lf 14295916739) (lf 2105581) (lf 1080963973643681832)) (node (node (lf 10847144912193109418018) (lf 114359947821088) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 6241820749) (lf 3391821) (lf 981884780365168694))) (node (node (node (lf 1695889) (lf 1035933474525855808) (lf 1695889) (lf 1695889)) (node (lf 11946721428) (lf 118759605223466) (lf 11946721428) (lf 11946721428)) (lf 8121098343) (lf 1116987274916986924)) (node (node (lf 12416458903) (lf 1130491476795719692) (lf 12416458903) (lf 12416458903)) (lf 1026937276495052932) (lf 1153054011731837104) (lf 1117018061242564708)) (node (node (lf 14966595743) (lf 1130514568553513002) (lf 14966595743) (lf 14966595743)) (lf 119311307415701) (lf 3285391) (lf 136347495530536)) (node (node (lf 90068884532267570048622602) (lf 13154844808) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 123710025195735) (lf 3514795) (lf 8043744286519220420662))))) (node (node (node (node (node (lf 548899) (lf 8855419040162426601526) (lf 548899) (lf 548899)) (node (lf 95668988559498) (lf 13960249480) (lf 95668988559498) (lf 95668988559498)) (lf 1008928926708973726) (lf 3482023)) (node (node (lf 1433735) (lf 1008922871206674508) (lf 1433735) (lf 1433735)) (node (lf 101717107859607) (lf 14497120440) (lf 101717107859607) (lf 101717107859607)) (lf 843817) (lf 963870384875814966)) (node (node (lf 10805747849) (lf 101164465954828) (lf 10805747849) (lf 10805747849)) (lf 1663051) (lf 958547) (lf 136348770959466)) (node (node (lf 1318945) (lf 1130514568956166192) (lf 1318945) (lf 1318945)) (lf 6376054807) (lf 3162383) (lf 1035945568885194792))) (node (node (node (lf 7158066364012550996100) (lf 1116998268757737530) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1062946280693858444) (lf 6494019602851450667020) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 123709890961569) (lf 3539325)) (node (node (lf 14026940553) (lf 9150593983432754987092) (lf 14026940553) (lf 14026940553)) (lf 16711688377) (lf 58830516477995) (lf 123154631229498)) (node (node (lf 1269787) (lf 138002669158422) (lf 1269787) (lf 1269787)) (lf 1695823) (lf 958549) (lf 1026906483658801180)) (node (node (lf 12953329809) (lf 130855843307630) (lf 12953329809) (lf 12953329809)) (lf 15101272277) (lf 3244321) (lf 9150404810258172526636))) (node (node (node (lf 79174032212100) (lf 1035951066443415610) (lf 79174032212100) (lf 79174032212100)) (node (lf 35737416605713) (lf 828750302701420570) (lf 35737416605713) (lf 35737416605713)) (lf 15504007363) (lf 1080949681804935196)) (node (node (lf 46731190509573) (lf 16845439093) (lf 46731190509573) (lf 46731190509573)) (lf 4362559535) (lf 15906676909) (lf 1116998270033264704)) (node (node (lf 15944730714125) (lf 1130493677161185312) (lf 15944730714125) (lf 15944730714125)) (lf 123159329751184) (lf 206716307161204) (lf 864785690750451752)) (node (node (lf 1351717) (lf 765694409152217110) (lf 1351717) (lf 1351717)) (lf 9224371956933029609626) (lf 3350935) (lf 1080958476085723180))) (node (node (node (lf 95118293082253) (lf 8412670166292385923136) (lf 95118293082253) (lf 95118293082253)) (node (lf 1499315) (lf 8781415882289246978086) (lf 1499315) (lf 1499315)) (lf 135805726941351) (lf 94567328596012)) (node (node (lf 10256777044239291965458) (lf 138000521560112) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 1153027619828400288) (lf 131407076245678) (lf 1080981567642140758)) (node (node (lf 1302559) (lf 1130525563267301412) (lf 1302559) (lf 1302559)) (lf 14698569923) (lf 974943) (lf 126450682773544)) (node (node (lf 1035927981061849222) (lf 114360350474278) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 14832853149) (lf 3424597) (lf 1116992771199549494)))) (node (node (node (node (lf 1204357) (lf 1035927976967716918) (lf 1204357) (lf 1204357)) (node (lf 24741897609229) (lf 114362766393418) (lf 24741897609229) (lf 24741897609229)) (lf 1843297) (lf 3408249)) (node (node (lf 1695919) (lf 1117012562409111628) (lf 1695919) (lf 1695919)) (node (lf 1107986675685277862) (lf 130856380727406) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 991333) (lf 1026920779927552054)) (node (node (lf 14563844233) (lf 1130534357749841932) (lf 14563844233) (lf 14563844233)) (lf 58829979639883) (lf 2023651) (lf 85769020833820)) (node (node (lf 53330676293661) (lf 1130534360165761072) (lf 53330676293661) (lf 53330676293661)) (lf 999917878962176150) (lf 3293455) (lf 1026943867054456872))) (node (node (node (lf 10000343173) (lf 126450682921018) (lf 10000343173) (lf 10000343173)) (node (lf 385063) (lf 972874285930905612) (lf 385063) (lf 385063)) (lf 141302345375905) (lf 3506559)) (node (node (lf 1204243) (lf 9150611998930776129622) (lf 1204243) (lf 1204243)) (lf 4094124059) (lf 7584194667) (lf 131950724382778)) (node (node (lf 85232590957989897410068490) (lf 1130491477735243802) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 778319) (lf 8121147447) (lf 8043645193033766928412)) (node (node (lf 2885984291) (lf 1130534363252768862) (lf 2885984291) (lf 2885984291)) (lf 1794139) (lf 3227943) (lf 1008900880973905964))) (node (node (node (lf 352267) (lf 1117018059967332410) (lf 352267) (lf 352267)) (node (lf 91880723694654925561987088) (lf 828755800259641370) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 125909316706469) (lf 105562444922920)) (node (node (lf 10537312403) (lf 137999716098084) (lf 10537312403) (lf 10537312403)) (lf 483375) (lf 7584211023) (lf 125353654517836)) (node (node (lf 85837127663780156267462668) (lf 1130500274231050272) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 131956429430928) (lf 136905708208312) (lf 1080958476085461032)) (node (node (lf 11611185285) (lf 118757323243542) (lf 11611185285) (lf 11611185285)) (lf 6510321755) (lf 3211591) (lf 1026915280154820652))) (node (node (node (lf 774704907479523466) (lf 8265123235300205346880) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12282388627) (lf 1071957877524906022) (lf 12282388627) (lf 12282388627)) (lf 135255434215590) (lf 963864887586111532)) (node (node (lf 14429905047) (lf 16846094472) (lf 14429905047) (lf 14429905047)) (lf 15235326147) (lf 132507192107217) (lf 1026943869403299936)) (node (node (lf 253979) (lf 138001058676774) (lf 253979) (lf 253979)) (lf 1531287651155091538) (lf 17249018081) (lf 1026926274868150312)) (node (node (lf 2751782949) (lf 101166479376426) (lf 2751782949) (lf 2751782949)) (lf 1008927827197329564) (lf 3391835) (lf 8043645207327418089526)))) (node (node (node (node (lf 1335431) (lf 954868679756480570) (lf 1335431) (lf 1335431)) (node (lf 90673421238059478307602444) (lf 5682272791614206427148) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 193520556802080) (lf 3187075)) (node (node (lf 3288473613) (lf 131948912394316) (lf 3288473613) (lf 3288473613)) (lf 1107986125593821334) (lf 8121098281) (lf 100064887128118)) (node (node (lf 14564139169) (lf 1130491477466808342) (lf 14564139169) (lf 14564139169)) (lf 120410416439491) (lf 2056403) (lf 9150359765465805717532)) (node (node (lf 10805829789) (lf 138004682702958) (lf 10805829789) (lf 10805829789)) (lf 1108007568553951382) (lf 3277079) (lf 1080989262411497512))) (node (node (node (lf 11074117765) (lf 1117009263874179130) (lf 11074117765) (lf 11074117765)) (node (lf 16040468655) (lf 828747003763834900) (lf 16040468655) (lf 16040468655)) (lf 9445746397716005126304) (lf 85771235573788)) (node (node (lf 12013707411) (lf 9150612004428334268512) (lf 12013707411) (lf 12013707411)) (lf 11584825526706189451290) (lf 7584194661) (lf 963875882702389312)) (node (node (lf 711654513434574986) (lf 1130500273828397082) (lf 711654513434574986) (lf 711654513434574986)) (lf 16040730831) (lf 16712130791) (lf 1035913683047907356)) (node (node (lf 11208532131) (lf 675621317093015572) (lf 11208532131) (lf 11208532131)) (lf 52232909840411) (lf 3375405) (lf 864785691555921964))) (node (node (node (lf 1400971) (lf 136347495776314) (lf 1400971) (lf 1400971)) (node (lf 132504104607919) (lf 1071957876719599642) (lf 132504104607919) (lf 132504104607919)) (lf 1062975421309026468) (lf 117657073008680)) (node (node (lf 14295474325) (lf 137998105640972) (lf 14295474325) (lf 14295474325)) (lf 4362575905) (lf 110620845065368920025317422) (lf 116557561544788)) (node (node (lf 86322065875085) (lf 138002669240352) (lf 86322065875085) (lf 86322065875085)) (lf 6107619411) (lf 2105595) (lf 981884780365135912)) (node (node (lf 56628540153895) (lf 114359545167898) (lf 56628540153895) (lf 56628540153895)) (lf 6510321749) (lf 3195211) (lf 864791188308705334))) (node (node (node (lf 1187975) (lf 9150593972437638709312) (lf 1187975) (lf 1187975)) (node (lf 12349489316) (lf 7453277332776530870314) (lf 12349489316) (lf 12349489316)) (lf 8121016421) (lf 1035922481624170540)) (node (node (lf 12416376981) (lf 1130485979237498892) (lf 12416376981) (lf 12416376981)) (lf 125358554259650) (lf 132507057660081) (lf 1035953267949748324)) (node (node (lf 778271) (lf 1130534359494672422) (lf 778271) (lf 778271)) (lf 121510330785941) (lf 17248821441) (lf 126450682921000)) (node (node (lf 32438613270563) (lf 107763951796272) (lf 32438613270563) (lf 32438613270563)) (lf 6510338135) (lf 3408225) (lf 864791191127326774)))) (node (node (node (node (lf 1597579) (lf 1026926274868150330) (lf 1597579) (lf 1597579)) (node (lf 97318390243469) (lf 972862191302819852) (lf 97318390243469) (lf 97318390243469)) (lf 123710025179297) (lf 3416479)) (node (node (lf 11879456909) (lf 9150566961834990714964) (lf 11879456909) (lf 11879456909)) (lf 12953526455) (lf 61030211084331) (lf 9328754746)) (node (node (lf 972878685320429716) (lf 1130500273559961622) (lf 972878685320429716) (lf 972878685320429716)) (lf 981897982089117834) (lf 1728691) (lf 85767007715356)) (node (node (lf 10805813393) (lf 1130525565817438282) (lf 10805813393) (lf 10805813393)) (lf 136904298930391) (lf 3391773) (lf 131948912394280))) (node (node (node (lf 13221798021) (lf 1035947767908483130) (lf 13221798021) (lf 13221798021)) (node (lf 1071953480082866342) (lf 114361558532116) (lf 1071953480082866342) (lf 1071953480082866342)) (lf 7181475939) (lf 981870490002604060)) (node (node (lf 12013756563) (lf 9150621013826612281444) (lf 12013756563) (lf 12013756563)) (lf 4362575917) (lf 7315693613) (lf 1035933476472012864)) (node (node (lf 981871590588432522) (lf 138002669191194) (lf 981871590588432522) (lf 981871590588432522)) (lf 1071978771065200842) (lf 16577781943) (lf 9150566931048665137180)) (node (node (lf 11476983971) (lf 107762072748052) (lf 11476983971) (lf 11476983971)) (lf 12765570287955624935450) (lf 3178801) (lf 9150449846254446313516))) (node (node (node (lf 42334217707533) (lf 1026926274868248640) (lf 42334217707533) (lf 42334217707533)) (node (lf 1080961229026328720) (lf 118759605141536) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 7449927719) (lf 9329000488)) (node (node (lf 10537312389) (lf 137999447818272) (lf 10537312389) (lf 10537312389)) (lf 106115221553312) (lf 131957436235950) (lf 1008923973335646294)) (node (node (lf 990879889489084564) (lf 1130496975964553252) (lf 990879889489084564) (lf 990879889489084564)) (lf 14295916691) (lf 2105565) (lf 105557411708968)) (node (node (lf 127005875298467) (lf 765703205245239334) (lf 127005875298467) (lf 127005875298467)) (lf 6241820701) (lf 3457357) (lf 1008906378532044854))) (node (node (node (lf 1302667) (lf 9150620994035402981440) (lf 1302667) (lf 1302667)) (node (lf 12349374612) (lf 972888581595545642) (lf 12349374612) (lf 12349374612)) (lf 925799) (lf 100064886734902)) (node (node (lf 14563942551) (lf 1130494775330652172) (lf 14563942551) (lf 14563942551)) (lf 1026937276495052932) (lf 1085498367919390896) (lf 126453166194790)) (node (node (lf 10671579287) (lf 138002669322282) (lf 10671579287) (lf 10671579287)) (lf 990910679573217428) (lf 3318163) (lf 1008922871206674472)) (node (node (lf 90068884532267569981440010) (lf 13960151176) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 123710025162959) (lf 3424613) (lf 963870382929657910))))))
set_option maxRecDepth 524288 in
private def p16957 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x15aa5d3c335067a26a218dc05906720c6a5d2c335081906fe194897d037e266a5d1c22b045e25b25c6c5570ab208ec2718b8d0a092e8619e8b698a2a143411b8b68963b02cc1418b1c973f11744284b9d92ea26bc5cdc5150a1a2e662398b9788c6214210dc23304352e56251850a8897112c0ea4b938ad226825c6c057040e005c5c64b919212088c5c7c20d16fd2e362ac80570406081c04881b90142089a0dfc3370a2a143402b81bf04762da2216c42d068d2e2e4d7838712592e265c289a096132604480897f076e2c244be4b87870e20e22c8c59100e52e162b4899e96db24ac1db89228af3182c2bc4b35970a260a593cb35164e2512188c2b3055e142a003c22d16d9001611682b5000a001c097831103fd2e162b4898097070cc40394b8186620ca44d04b7f85b20ad43d44b7d81162de25bdcaed126a06c42d84b7989ce1454286846e846308c411789768b6316c40ed4b77859607622d5c2090405094e114808d0116139c271845b09d2076c2d5825296eb0b243a94b518c1616545a84b7385961f6a5b3c2cb16cd2dc62a987ef059a206a169c2b505a52dbe14d829096db08c44c14b6b85b2094a5b4c46f09cd2d9e2a982c90fb92d962b4898296c70cac039459d8506247a027c0b302da013c15a828302562d442c7859c96c32cac4114b5f846e139a5aecb5d12892d4e0dc8b5296bb0ad44c145d58b8e175210dc0530436080a2c0c58100e52d6e11b84fa96b30ad44bc4b5780ae06fa5aac09f04b92d4e02b821904092d4605980e2969f0ad40fd4b4d879e0d5c1f983bc969302a45a44b4b808a2baa5a4c17915ca00540108af100aa14642868297046a07940488b4704c51ffe3ff8072968f136428a850d08d104ee02a855b0aa608d412e8079013e04ec57280b502c92d1615f824305b52cfe14d8278966b0b3c405829b15e21464286829090170b3c14d89388473071c13e41bf837e08e41034805846a078a34ac5550c1e187c30e42cf859e0b3459a4391872e03fc1c642cf967e0e4459a82d1059e1a5c2a988050d2a2cac59788dd15e205e4572815511b604ec05788d7034a202c1fa88e911e20b74204840311ce0c9c1c2809716390e461c88519022609e25a1c00f005a059409e4b3f96562cbc2ab8b2c87232cd42a98b3f00aa2bc405a813d15ca054c0c0839096832bbc0c947ff8c0a16321c8cb2b165e155c171850d0a2e04441c882cd0aa620143ff83f913552cfe5958b2f054a24e259ec557020e04341714b3b81ee2ce607982e2966f13d42714b358d5a2cac59782a50aa6155c49c8b3505c52bae11a8aea8bdf18b430f85ee966b05e40d0813a8c23184c30845e58c3e1792599c0d504f12cc61d08434965b0a941714b2b85aa2cb459547bd8f660b243de4b2f90462cb616682c90fed2cae16587e49653015410282030042022c5724b2396462452578c17f15e1055e02a8553016a055c09e4159813a0562593c935094a24ea203c40711b9244e2a985570ab22aa419e89118a0a138a47cc337012123d6489891111ea050c47c4911829205144884913922624bc0a388fc964b09d446c4b2381c602cc058891095fb01cc57e85b283bb06c423181dc9643025c46b4b1f83da238258dc0991636252258ec0730afe039a58dc11311c52c6602c831a954b026446f460988c625c2285c50b0aaa2a9430446298aaa2a943144b1396262c5a2c0c5870c2e160258bc053005a01a258ac4cd10a12c4e2ad80fb162303d40af4b0f8ab600b4017816296130ccc5844b0d8b1601ca585c60b0ba12c26029855306352c1e174838706092bc602a8af0960b02cc2be425184a201ca2e0c059066602422bec57d00e5163e30585948aff1654305858a8afb15f42c642518b1e09442bf85c095db0134027893482b3014c0ac8aec8afb15f42cb80e2960705b4071415582aa2be2580c6190b352bfe11381b9040d2bf630c858895f70644577c07315de169257cc55315ef015409d4af580f209722d8c5b100e615fc2c74af18aa62bc2579c05515e302ec09f424f849e01cc2df8aef8c2e161a576c03500d12bae0db81e295d30a742a54ae780662ab2572c5530387015409f41c18382070c290419f833e0592571c18705cd2b86133827895bf03bc1c941bd837a009a56ec2a904f12b6e20885e50c3e17da56cc359073a0fb406b837e95af0a9406e82788a8f148c2a34ad58a720e8c2b88ad3854e15322f3c6130bcd17b631585ec95a302a412e4acf84b6095c0484acd874a15bc2a4434f8822184430985f8868b0d1403e834e9597003c01182f8959315bc2a845ab8b56185c2df4ac781ca174c562c6050b2d2b0e0418089004d06f60dd81bd0a412b0629c8402957f13ec2828237157b0cf40484abb8ae2154255cc5370a9d2ade17682ef04e6148255ac3af1552101a559c33506992ac604581aa872b01040528046871f0e54288838e885f10bc21485628843108420c8562955f0cd41a680790811101e47583b711e1100e203808d08052ab60208aab814e011a554c17d08460cd42044aa783a6073401343bb87a60c3425983bb0aaa17b4552c62b0c3512ae259830d09552a8e1098aa18aaa16ec3038622953f0f4c18683c0953b183454dc62b0c510a8e2b782a30756153254cc5230a5e151a54bc35d06be009a3cfca97096a1e7a54bc1d10e9d) (q (ReplayFast.packedGroup 6 0x200c40783b712b22e3c486480f8aa6206c3d682d9041a23f2401c553129e24144c68145076e1c8a3f2c55312f224044a58981028a0b641db872e82ef154c47288e711be101c15a8b70820723b40818177022625ba0bbc10312d60ad4015896d0ab6154c2ab82e512920b6440d83b702ee25d2081c8ed0206044c4c947ab841a1ecc3d6830d0f551c6e089812b8a3214342ab828f05c22d9a081c02b11da2e8c2ad85530aae040c0958177867a04b6204840d074210ea095c09b02de01344bf82b5036218242c486190b3616cc0fd8209162e05dc0a0812d025602cc5b646099312255c4d2809916c505de04d8b128207155c01582e50ab6154c28c850d02c2040c19e8409081a10ec1c5829702ed040e2ac82230ab6154c2ab843712fe0ad44d283b70e4620a441e881b0f5a01840c788fc8057040c03f808b0056159c593820700222374556893e8acf2eac49f445f894a2d82118c4fb04c508be2b489a883eb2dd43aa417792fe0ad40bb81ef8aa61f920b3c10d02bd00ae2868103011a2da428a8473011601fc28c8609020602345b482310a1a14542398b81009a059c045807f0ab61464407829708be05f4408856703ea2d4c10d8203040e058410481ad0e3607bc48d8949163a257417480b3028a00ac04a8009045e018a0f7c283122e246447b8463012a07bc2d8471b88ba154c3f1880302521c6a2b3c50d0a2a11cc2b3885312d60ad441f48118a1a1454239855b0aa625dc496828308c21f8c4018b5d0252086c0b0871a88bf1464286880f052e040c0468b69030a117c158819b16cd203e2868103011a2da428c855702f6060c2c08101051e0b8c5e48b668c1325c44d0860911960a5c49182830fc6203c15a82c9099a25f43fa8b991021232e0c18b8490a70a0c42982b51239159e2b388c9856a2322417c101127105de4b98283124d040e0bb80570466081c00b8103105e02943fec011008d117e286851508e6154c22f897712ea0edc22e880288bf145c28683970aa6232c40187fd08be2e2a465c3b707720ecc4d788d508be203c3f184a3093a142e15982af0aca142a417c8ed0b021f6e05683350121160647985798ad223c2081cbab127e2eac0bb80570466081c5d088ed0206266c5d0850d0a320a5c5d580570466080c28a89a5076e2d9c12c846f09bd08be2bc85848207008400b85190a1a145c080828f020603c2032c58100c905de117817702de2c9a0bbc16f174205da158c3b716da0a0c4ba422f8a1a0ac428a84730fb62c9c28c822f052e0ad441789711246268430482830fc520be3ed82b1164e1464286822f052e2c544658335105d232e2a9850d0a2e2f023f2c7e50fb9214e141892d177e2e5a417c2b50aa6214c42087dd094a20bc4bb4853856a1f944b9882f850624b45df8b9a8fcb1f9418687d88fb70ac459385190a1a08bc14b897d12d624741418567930623442a985150a1a11cc5de87e31006203c15982af07720ecc2b283b18946127428542b18a3214341178297105e24ec49a8933122a0a0c40584a70942232c2a9850d0a2e2e841cb8943070e1f6c3fe82ad8ace0ab415883b0905f08bc41785190a1a0a5c5d088510a2e14345d0839716d22eac15a885316222db45c48971133e0a0c1c387da96232d9c0d48b1097130edc08ac1151355214e28b850d072e156c2ab84371622214c4cd4b118aa61f7441c8975050624aa429c3b7175d214628c850d052e154c47188db080e2eca417c5190a1a0a5c4be896b123a0a0c48e85530a1a145c5d0839713020e1c1db87fc845f08bc5888b271712143428a84730086154c15a882f12e22684231856910a61aac4cf8acf081a208416580ef0fc520be15a850d0a2a11cc417883f894a2e7a417c50d0a2a11cc2a9897708c220fc428830d105d2e26588822f17120cd4189c2b506252e265c48b15962a26bc15a84a517392c56286851508e60edc2a982b50ad22c5441f4b11962203ec5e6cbab11d92c465d5893f16222da259ac10113292c465d5822f067a266c5d782b511da155c2ad84370a1a145c1db88390207040c1c6422f91ca03ec4be8bcd13060cb447280a5045e2bb42ad894b179e2cd403980951202014c0168b1100d52cd64c1832d0aa6162c30585d1166a10341c282e9177a0c125e7c9830ad2260419a897e979b2eac4bf4bcb93222f261db8994978f0cf40ff4bc585b206425dfcbbf12590ed64c38979094a263a1d8c3b50762142a5e0c40d178210225e1c22d045625e25e0c3a107252efe252891c977b260c231896a845f08b4117896a97570cdc5d5417782e605dc4958af112852eee07e829697732c042e74b7185b2206a5b3cb6716e12ede16c8b70976b0cc44c74b8d864e2e325d9c2b505061f720ffc5570ab207fa5d8c553056a1a942b48091015a26a25d7c33d066e269241cc553107a0fdc41c4bad870e03925d5c237166d2e6612c8202963b25ac10d88fe962b11844bb49118b4a06522bfc0730afe0392467c553063f016418f4853962a214a464c4a50fc9175e022823501210c4e4cd89a9094a0c4a002c59b0b66175c00243138a2a14345cc897283ff08f448841b585b2208a0d9c16f009a2c72002c2b5045a05bc02683b907660014252831303fe1ab40fe84c1000606bc0da81b30412159409581410586018428588c9119e00dc0384ba98c5a) (ReplayFast.packedGroup 6 0x2d9c5d1816f009a091c16c8099165e0c3c12584cd04a1092e4bb896903da093a123c5190a1a0a5c5b383b912da234c4c7859d047e0b5c59583bb05921f6211fcb6707660ee41588b2e8367146428682970aae0b945d1823f036625244a5895b122e0a0c46441b396ce0ecc1dc816f009a0b6404c8b2f061e2efc039858d0c0a171412384a509461274468896b050606cc3eb85330621091e0b7897713060a0c169423f876a2d645b041b58aae00ac17281b5107e239a0eec5531036208c1db84a5135d05de2ab802b05ca013c5d1816f009a154c0bb8971130e26844a982d9013207745c9899f047e091c204824b0b5218142c68b82848f0c9c157423f930e254c04c804d0ab6154c484816103b205140478733081213542078b4083bb261c4a982d911d601044d0855705ca156411f897d02060ad4029809b1046064c04884cd066a140441241778aae00ac172804f0aa605dc0ee81b5048e094c4a882b30812103446f83a10a1a145c080839285670cd44ab42b18946127428587d684a72e8c0b7804d0aa60b6404c825312ee0cc4158840915de092a158c33512e5094e04c82d902de01342a98253065a01cc2c386170b4a0abc1258408855f015c04783350406082410e824f03da2592129c09905b205bc0268553174e102412585a90c0a163419480728497103c0ca4247974605bc026855b0aa605840ec808f081210342078385048e25244ad833111fa025c125424782de013416c809904a623fc0a2824684a705bc0268247028a243c196824b80e6162c30582e908c6174418242478aa61ffa0dac55700560b9402785810496091c0da89748497155c17285190a1a20f44ac42478aae0b9428c850d048e20440b7804d01322e8c19680730b16182c2e8855705ca06d416c83b30772235419685150a1a11cc1748463060a208443e853305660abc1d842478a3214344d783b7102107762ab82e50aa6239c0da898d03ba102420683a10a1a145c1c988e7020226120eec3351311076602b855915fe080a0dac5190a1a20f20bbc55700560b94027823f03b205dc0da804103ba014c04d8091066a0c4c4bf41dd8056013c2ab82e503b2156c2ac822302c2077412381770aae00ac1728ba30aa6092c19a8409081a103c38c424b8056013c2ab82e503b2156c0b0831303bb15641118ba30aa6260c468894b12020b640a288030e5e1c4c38e8733079e0ee425a82bb056615945ca41b591e6239446f84a5056a06d20eccba30aa60ed44b6897916b22ed44c7884110460b2c00286190b5a0772027c1d9009e094c0edc24b11d5013e027823b03b5094e2ac802b009e015c11d8203040e06e411381d9013a005c0488337067a23b40898bc902550766027823b00ae081c0dc81ad040608240158ba302de01340ec8971130e258c4a981ed05b20264127825317190766015804f047607640edc08d16f107662ac80570476080c10381b9044e06b400b8209174605bc0268b8d03b20cf4048809b0f66239a0eccba302de013438d87b30136024419b8973009a05bc5d186090b16182c2d7855705ca146428681db052e2d9c1db82b112ce07b40ec41db809a05bc5d186090b16182c2d785870c2e16fc0ed845b09be13a440783b7020204aa407c95912ce02640f68b6a83b7076c0f6810112c11ece47188df154a2c7c16c824e8e37239c04d8091066e2622027c04f011a2df2123c949171e23fa027c02b009e23ac123824b82262642123c8eb0082155c17289530206026c0d8c02d008d064e2a9881b0ab6155c4cf83f907ea2064598881c820725f44c385591721013e0158103009e064c0d8871b0aa62aa45c441fb8aae044c17041b18aa62aa40158851080e03f409541938aa62aa44c083b70256044c472404f82060cdc0158ba302de01342a9855705ca013c4b5896d12920ad416c80991046206c18783b700e625d42c384090c2e103c488404f8aae00ac1728103066e2e8c026855302ee1024206840f070a1c640508193056a06c4027880f0f66214c1948829102a091c12581fb0b6a182c2d78b76905306c415a816f009a01cc0d985891052245a429c2d91029203e2a988df03170b64411880f1035013e015810302ee2e8c2ab82e5066e154c2068409081e1c640c982b501420e14473894f0f660ca44298815031626140278101123d214e47381b1056a05bc02680730366162448f88298c3216cc0fd82091625064e2a983370812103c206855705ca2e8c4bc894b05b202643d98193102b208c407c30d10291ece28c850d16ce03bc14b419382de013409481930b5218142c681bf00e51c661c2816f009a156c2ac822302c2200c15a81b10e32203c41488fd041a025c3d981fb061e2bf2414c829056a203c2ad816105b202645bf88230e3a083418788f5036603d447b482991be2e3c46b4719856a0e142a9894f120a02540a287290e461c7418782cb03661c64077891e900705bc026855312f224044a58145012e0b643ffc1930e661cbc2d4830f0ffd05de2ab802b05ca2e8c0b7804d02ee1f9441482b5107e200c1db895905b20264411830f00e6163430285c505a62cd415848038aae0b9428c850d100520fe28c850d131a20f61db88038256200c5b3482980b6155c17285190a1a25e44a58b0910232edc095880382020a5a3f2c55b0ab2088c0b087e5056a))) (q (ReplayFast.packedGroup 6 0x457885190a1a0a5c027855700560b8c0344115805e0452034c127059e2bc403489908057000c28c810d005609f208ac0550ab6154c5a1406996ce2efc1868069050625ac2528976809f08dc0008af10a32143414b8003024e0b3c02a855b0aa6013c10d80fb840e008409e8165167a04345b3899100cb0c3449080fb00d1013e11b800115e2146428682970006029402085570ab2013c03282e304ba06c41124103861a01a207dc28312dd01a60d987e880cb000c28c810d04f9013e0008af10a32143414b802b8006001e01883948007049c167805511d62f3447984a511ca08cc103802115ca06042bc400180562d5c000893b164e0ca400181ad16ae2bb4497816b126a08b449b809900e6162c305859505b2155c172823d11ba011428c850d009e06dc00381e3105e0a42027c93716ae24d42ac89310442082c0f98746800f08f446e8045036e078c086810105022c8a001c00100562d5c2b38b268003000c003800100561464286804f00ca044c07d829100d2040c4cb4069847a1464286829116ce244c5e540658002013c00381fa809f000c15a8007000200ac5ab85530ab2239c034804f022a1d8440d82430f5a23a411081b700c904562038ab5178d013e015855705c20194008804e80d3154c47981b50af1013e5ab804f013a014c47380450aa6156411e8065036e2384110820b00d21eb40cc8abd080d019611e80450aa6143428b81e3050e244c46d840711e20e5c5c3404f91ce23ac2a9855904461eac46b4007800200ac28c850d00ca000c00380fb02260a444cb804f020704ac4c8404f805600040328b57000e013c2ac8103044a00b40548053034201aa081c0a9046a097c081825c800f154c4798579155202a411a85570ab2001c118404f8226013a081c2dd015208d402285190a1a03ec148819b100a07a400e8b470bad01960158001179a040c01680648207044c054823516ae011428c850d0ab2013c112825f00ca0044006880503ca0a445a3817b012101960548004809f011428c850d15d603ec148400785ba23a2001c02b00022d5c472811312f500062ab800105ca00ac5ab8559000623ac4c3895312fa040c16c82b51046064c00389a1099a13f44124007805a011419e8aab03fd000e01580010aae0b940018007009e045415a80650289030607480c0828b0114555412d836e075208ac55705ca2d5c5e1898316ae029c02281b1065a2bb40b7897912960264039858b0c16174417482d90ad226042ad855302c224044018145081e1ccc20184d3070a0c12027c02b0002155c172800316ae001c4bf82b500ca013c002855b0aa6155c03c807d0259013e4bf822f056a26344ac82d903b9001e01580010aae0b94001816f16ae2f0c5768045047a001c19b80a709c613a402782b5155601962a9802f005a2c3c47a87230e520c3438f404f92f2252c0df809900e6161c30b85bf16d607cc08a895e800f00ac000855705ca000c5ab81ff00fa0cf43f2802d000b0114023400396ae154c47288e711be0ad40c54001800200ac11a80450a2a143400188eb000a11a40f2801115590016027800311d600ac000800480070004027802b046a011428a850d0006029423487fd03c900162ab855909f6029411a855b0aa614342ab851704c60b8c080811908760e4c201400396ae001c2a988f311ca0cb425282b51082001430c860311da0cb400184e908ba135a001c553155e107447740019756266c015823517562d5c57688ed014a059c12e81850002255c5d580a5008a06c40f64001856a08b4104832902de01cc2c486190b3616cc0fe8b4f000600040d7812f061a01944b2821f1215059e5d5802b06522d5c5768235009e0cf427188ed0aae0b54171825903b2076c0b3895703db02544854167814a156c0b341db845a02940b7804500e6163430285c505a60a043fe880483b32eac0c2cb5712fd013e027899f17262eac4cd404f82de00ac11a8b5715da013c0038581014a076412e82630412076c0f78185135e260425282b5025607f414082870b6a2d44495418583de08d4022850d0a2e0edc5b38287030a07b45d882b506820e5c41c41ef932a15a44cb41ed96ae2d920edc5570ab213ea0ecc235008a1454286855705c60a7c23481e8809f00ac5d588ed1326155c2ad843716ae143428b89a512fe0ad41db883902320e32015c02b009e06b649c811311b900ae0278933127601440158ba3126e202c497816b05b202640ec8b27128a015c19680730b0e185c2df81f1049e2dac10484cb040a06b42d841d992660ca404c816b00a2076c274893f03e207620edc09902d601cc2c386170b7e07c45b541d9866e138c26e823b08b62dea0b3c167162d05de02081158062011a027c55302ee013c554899302ee154c08a804e836b2aa447641b3859207ba095c2b508bd0456554811311d9013e0bb81db009e05dc015812b022a23c2095c5190a1a0edc0958bbb16cd013e2ab802b05c205dc02781130b0105de027802b174605bc02685190a1a155c172817700fe022c0d98971130e26844a982d901322e4c4cf8183052e248c59782830fae0ad426a84cd12fa16ac12841b382ee022c03f855700560b9402785190a1a06d41f88183052e06cc10181d9043a091c4a488cd129e256c48b8947050607b45ba823e848f082428c850d052e) (q (ReplayFast.packedGroup 6 0x1ab41868a888acb014c02a80f901fe05722aac5650ab201942aa80ff05c5099613282788aab15942ac855500cb020c040807f00b201542ab855f0aea15dc357806509c61a9c08c86a50d5a0fd42668a9086270c4c0b743b1876207ba2aac5650ab2014c02a82e301e615522b3c539074615c42a645658cfe0a94165869c8ab31a74165867e8aab290452981471469059e28b81b702ce14fc133827901e60a4228bc23509f1142e01c806c89f306dc09f44f7881601e41a544df883e102a26ec0ad06950b5e054817d0121086610c82d6887f010c1c74201887e080226bc52309ab2a6415f8694899717bc1de44a7837e0642251c3e702c502fe05f81c2894300fc0134473888e118e29f852088bf01f403d84e2889b05fc05d80f088770e6417c4439813e01b2219c1a905c5101e1a981fc87970eac56443c9837e18ba1e3c56d0a950f161b0812a878702d407143c18a720e320ffc3b103fd0c06261850485ef0bdc0098300877300e41dac2eb05f10ece28e8456876306cc0c843958a722b4a1b9c3e506b60dfa1b8c1d104f90dbe152827e866303bc2a08396865b146c22a8453007e0bb417c432b86b20dfa193c1990b6d0c762a080ef05210c662b98562862b15dc0d282e28627179c0fe43118a56151a187c4450886009a167c3d1059d0bbe12c850485af06e409c42d580a2012c19042d38c22151a167c3550781018e0a48062856710e42af8432856302fc07142af95762b240d542ad86c20f8c1fe810c852b07541348278851b014c0b1428784560be2129c26704ed09462ba82e2849f08dc12e424b89f213dc2b1424784ba023c1a3423f807e0be2118c22b05f900265628008845f027403640a1814201b2115c2ef05da148210ec56d0aa1086e0c881bf0821081e0558346840b0a34289829484070cac583400582d20012100c525089904be026812e80c7012c03141ff8a4e0dca0fec52706e107ee028831483df149c1b741ed8c2617aa0f5c6130bfd062e30f818a83d3187c2ee41e78c3e167a0f2c60b0b25078e2e685ca83bb17342e141db8b9a16f20ecc5cd0b4506fe2fe85fa836b17f42f841b38bfa17a20d8c5fd0bc106be2fe85a0835b181c2ef41998c5618020cac5c70be5064e3138554832318942aa418b8c3a15520c2c61b0aa905ee311855482df18842aa40098af600220b5c0b31605059e022880480e3014c038406d80a601b20abc04503c5055602c831882a7016418e4145808a07aa0a0c04503cd04fe02281e4827b01140f4413b80ae081a09cc057040104de02b82028257154c1e241198aa60f1a08ac553079104362a983c281e3010c078406b80a601aa037c05300dd03ee02a813881c7015409b40af80aa04f2049c553079501ce183800080d3181c2dd40658812102c1b083c8809f29ac1418a44808f0fdc3e6402b81ea09e2001c5c70bb50006023899100022bc4023806502f2049c28c850d05220b3c0018b570aa6015409f80150042078c11e802a8007000409385190a1a2bc40238291059e155c00182e1009d01960008003008e049c28c850d15e20a44167855705c2013c0328b57178501960008003008e23a408a8041024e14642868af105220b3c2ab82e100aa156c2a9855916ce0c3c0278b5700ca2b9409e808b00f206040f181b7044201b40b2810f00d202bc4a8406580821454286802103c6079c11e8468808f000c0008047022623ac028817915f2054c0a0815515e2154c47388db1642235c46c822b02e600a403280630b0618642c4807311da0cac55488f080cb08241068b2911c9011e049800300ca2d5c5e180450aae0b9400080fb022a043408c8079008d02be0b9898b01320b6402880550aa602bc09e814115f502be0288045004202bc0f181e50502116c07185970c0a16342e9807301322c1c4c641198002000c2ab82e516ae2f0c07d8115008a156c57c81650136011a034c069000103ee0288af111ce2a9446d88df02e60b6407d88d9016204640c088f1065601cc2c3858b0c2e182c2d28595032a038c072828107e62d9a08ccaf111b601442a98af9028206442d385a90c1618142ca858d01ca01cc1c283270656103447840fb91ca239c46385530ab2055c05a88d704462b9410687bd0f7206043d484a1094e0ab4478406580ca024e4758119133901960008af10a32143414b855700060b945b38ba3024e0b3c028830f00ca04640348173025601e404980fb00e504ae000800315e2146428682970aae0b9403281150207010402340fb80aa154c57c813f028202bc0b985870b16185c30585a50b2a038c141896d12922c6c5e2406995e224a2032cb67024e0b3c187805117462bc447188e7154a236c46f828302e60b6403987550b162c7c3058595164a001605880e28007000c022800115e201542a985190a1a00140bc813f0042201414882dd169100160018b57008a000457881270a3214342ab8559000a0b8c148813b059e2bac402822500ca004404f8046800b00040018045053620140108ae5024e0b3c032801100f20012032c00316ae23ac4728bcd094a23ca001c00100062bc428c850d052e05e457c8153024e0b3c578851904f20b740898b6711c623ac46d82830205013e0328b66805725ec25289968007000457885190a1a0a5c0018127059e01542ad85530056086c11980fa8057) (ReplayFast.packedGroup 6 0xc2c38486610922159437d430b800a0c2c24484970aca196a185c2a5034a0014331848d0aca1bf215bc537034b15c42a5404f800a0994357864d0aca013a063c57107521532027c48d0d5100260298055056d001600280090d62013c032c5550d5d013e152800500121ac4291867f00ca199c1cc83bd0036020402c801d02ae19340d286a71532031c307818b058618dc24886a90986013c34f86ad0ac60c341f386a4834b001433f8081003a055c15286670036014c0d286370d3e018450c82831449031e1eb83cf0d4203dc3524009800a0a942b8830b0a96020c04085390a6e002456086a30d56031c35684e709a62a42185c2a50ae210ca167c57505c107de1088a28836b114c22c843d038e12a41938212829f1b741fa86e082970a942b8858c828714dc2a54005859a0012063c3f707f21baa062c081003a055a004c08300fe016402a85110816024a002c005054a016402a869b0cca0aec2c380090d1a031434580f70d0a149c1eb819103662b5434480c7080e0fc406180930a3e09e2063c58705760f5c29381910366014c02a83530296061c0fe80c302ba18d40a18594818b014c02a80c50c6a127c063414b894e104a063c6650576159c346868907e61a141aa85270d060eec34b40c58252159c34683cf075e19942c382bb010601fc02a84050d122d341f981b512820642004c0050d360a9400481a50c6a04a42bc8664801315c4152808300fe016402a868b07c60ab408c81150a22153426f82e2800b0a9400d805900aa148c2c482bb02960e2c16685870c6a1a342c5868507be001434583e3055a046408a868907e2144428d852d030a2a6c2b5845d099211a434940058d0a0f7c2c382bb0a46014c024805700aa04a40c9818503b217b4167868300c20c2c50d8a17029e05340fb80c7018a0024002458b81ee1a2c094857980a601542cb8a1c8a1306a4173449d87c21b221f2c577054a10ca1dfc51d03aa09da0eec3dd05a50586261856282971624029805507ca05840a583ed03b9052e1f2814a82c30e2c0b0863b07ae14bc15d8523077e18e21c5c05300aa15e20b0c2bb0a46014c02a85870c6a142434283d7032206cc0d0816102ba0f9c061838a872b13041ca43e587b6162415d8523077a0f942c5852f0a8e183c0c584bf0939162e247868e87cb0f6c15d85230b16167c54c860f031612b425a859b0aea0f942b1459f8576148c2c38697032607e40ed8497090a1a6434984c3088211540e382150b2f0184341458b87b60aec291858b0316183c54c864a8b1712d432f4589859a19922c0c66b096619e22b2c05300ae131c2d04555892e1932132c05300ae0964132450980a6015424fc3ed01c2058a0d2c05300aa06921ccc4b50d590cae1f4839906551276166868e87cb0f3415d85230d2e14bc36883bf89820b4e169816e877b016400041a587d606940b04395896a1b421c5c1fd06aa1a2a07bc05900aa0f9407b42b7834205720eec1a102c103de1ad8114803715542c080f70aaa006c03f80f1056e07741d18104856f15c408241dd8aaa01fc00d80f101ee0772132c4c5044507761ca8105859a1a6a07bc0f70aaa1594082814b057a0f341c5859704ca0adc16681dc856f01fc00d80f100b20154094858883bb148c33285870326077415b81f90b490e2e2c0855481ef04142aa80f70b3e160207ec2c50d0503de02981050ac2015c11185550aca052c15e83cd0a46020c040805900aa138c2d1838b0b16169407b80fd14a2127c0c881b50ad20efa07ec49d094a06440c981b503ba0adc2848569077903de02a80fd147603dc52b40fd80aa014c5108149149603f452b45a5859a1a5a1c5c059010601fc00d80f100aa0d84156809309ba0e2c52d45a380fe006c07885550aca04140a5805900aa04a42d185970b13162c2c483610716024a2d1c1050102158402b8053044601d413145a183a208922cfc56100a6015c12c822284cb0a94132459d8a3a09f22cdc59b0e0a12ec33c459b895e12d433d45978abe2cea2bdc49109121982082c5650aaa04140a5c2cd0c6904162aa814b01f204142bd80ff0b2d15ee00d807f01e215ec2c58554829715540a5807f003603c42bd858b859a1a2a2c4c05300ae0ad45168147147916061668588829715540a580fd0b01052e0a585650aaa0b3431a812900a601542c58a388b2f04a42cac05300aa291c50e8149146d164e00382e68b1729240a48a1e8b0f12d434b414b8b0e016400080f301ee158c17184ad01ba01fc00d80f10af6162c07980c30a4615942aa82cd0c6a1a1434082bd07aa04a41aa8191035e06d40a583bd031e0fc421a868c8b17164c34545878b0e162a2c9c2cb0d71162e2aa82cd0d1a15dc2c4c2c90d01161e00d807f018603c42bd85650aaa037416686350d0a1a2c1ed812906aa07f42f185ed07ea0ef22bdc05900aa0d8408a45658aaa014c02a85650af6162c2c3855f0b1115e60d085788b0f161c2c6c1a105c5162e02980550ac216260b080f302c5161e02c800100ae01542b183e70b120b1435986b90b0e1b0a2c4c05900ae0154341868b0d2e161e1868a7f056a29622c1c05300aa0fac0d181608b03015c02a8a53056a29f22bdc05300aa03f407b815c8af303540ae45558aaa18dc06a85550c6e1594029805502ba03f4029805502c60f9c34f86a500b2)))) (q (q (ReplayFast.packedGroup 6 0xa9459945c381be074c13e401995b600622dfc18b175116f619c81548b77130c2d545b18986116227bc4f70b610d3e1a78546845f057c1178162852f03bc14b45b58022009417c45b18b620f641e788848b63221c1e9889c88c7110423145a18906126c3c042d38a460b4a042c08508121682146c055051916be047807d04bd16b60c285ed153d169e1ec821a895f0bac0aa43c1878212cc25a84af0f8d168e2d184b3096a1f222d1c7d5098222622ccc3f70776169225dc3f710d50bc6178845287830f0444b84c10fa50f0625c84bb0f890e6e1ac839a838b0fd40e2439b87360f022cbc59707a60f3c448459791660f64447459590120b2c43a458b8a7e1124290457f8afe21741e9886e8aff0f3c1ec885a877b130c1de45678ace1ce41ec87408acf0f841ed88908a6b0d4c456432386462c62298c4d30a6215aa280c355076113de1e883dd07ae223225fc3f70ad512c65ad8504894f2d7c28243b18a4e0ec224fc5ab08da12a40728b4a883f12c420f4323811e01f4191443f80c2085221dc1eb02e110b621684bf097a1f12216c7cf0982224a20fc4b509661f02191c25d083d06c6030819103620c8a212c73d07c2222a20fc333067614021fdc33302a9016e02d82268793126c241879487770f2420841c587ee22aa0dcc1c5037211521d2c44106c90e5e0c7815086cb14dc234432986ca1482075c0eb072d0c7e2b98436802f005c043813a860b0b2442742dd8a560b4a100c3e1077505a619a84f6815302a40b4417189620802097c171025d018e014806285ab12e416a42ab8aea165a063c2ab018d08a62a980af00462bdc046831f000106ae06a8404834700b424f41398022004c09c808f02a906560db815682eb08d409e416985ba06aa0a3c1b70281047628e846e821302b405482b281f7122c05840e58a7e110423440b1893212543cc40998a4208ac039c449004d01ae2b680438552152a005c00b00d6010c02089ce80d70104005804300d6162c4e6406b801616bc20f401987a20d540f740158ad62a742a3400b821210b400a80190b46002a025c4a7082d002e0058117016201140208a0f13ce277419482e902d2012c07285990baa1184182404b80820e141c38a130b5e165200cc015085a0424044807700d616d41a381170032012c058841d02d2011402089e313ee282c1148099070e0cbc2bf404b8082276a00cc08900820064028804b119e23aa025c04b011201dc1d2404b809601044d9406b802a16d4044807700d6169c039824a8017022403b8019001610ea035c425068d005608480c30086010408e85b1011201dc08483470162021403b8041002a002c2078423087e28540ba832f070e14d42cc81a3032a18f41fd83af01f627640a3806b136910b6020842d13fd10ee2d68346885b10ec0448077085a159a2dbc043024110ae21584250ac514d60ba8bac874b0e941a3443b8212030c021804102350e96212843a852f150414b410982120e9429a83a5008227f22dac041140d14d60208111137d10ee215808900ee14d41a4441f808601044e443a58212107c020801900160be41be808900ee010c4db838713820d1c21d83a50dd2126c32a45b3822e05922d0c0430a36143c1cb4109821216cc1f485a08213010450880411402162c20f85b507e2169c2b98109086916d602089c28b67162c2d8c0411421169e04480770691107e20f85b08acf0104500453580160284238c4c50ac5107e29a841f008211c420e8111140501ce04480410032233c03988ea88e30104238841e8a6b16c42d3841f0a6a01042b3811113f9159e37a837d0ace0eb22d8c5b10b4301042d08a088acf120c2b345b181ba107a2d7c019001616b61d382f8883f01042d6841f0a6a0e7c4e1441f8b5a010402289bb138a169c20f86f508c2159e24786f10ace1bba20fc0430082107c1d0811c883f107c4e145ad808226f42d689b9022e270a2d6c041138a010c0c3811d0b5a10744e045ad808216544e245a7811201dc020840f0b4e0d1c4e045a7881e169a2d5c44108a916a628d850f0725169e2c5804114220104238c11113fd11b6238850f08d9159e29e85668b4b14ac2b545a3811200640aa45a18032002c17c459f8986114a2cbc25905cd1656044808508150a8629d82a10349163626385628a6b0aa429a8a8d01120214021840b081214e41b083928b17022403b83468af3118422e8a728a6b0aa41d1858b0b2e14d42bc86908a6b165c1d183a90b2a167c29a83030b19167e16586be8b2f022404380450a6e152c238856d09c516560d285130ae20b8c0858adc8b1b1b7c37186d507ae10442fa8a9b08ba15aa2c5c045008608122c4c3ed05f1161e26381d107670ecc13b457986061a1a2b3c0450aab1104237450387ce059227fc4a50d59137e03e807b09cd0ede175831e838307040ab412f876e04ba073c16d0166039a254c4ff0aba140a24fc09b020510f619d82f102a9101e2a08520880b0a6c57043bb85860eea1dec44108a50ed622a8453007e0ed21ddc4c100c20c960bd81ad06490e362a0838c873309ac069827c871712fc15f81c90486085a1b9c3a706e50c9e38184810cc50c2e185800504ca0c9c33084870e010c9e185849908fe1972185c04f000a09941858537064e041424b82cd0c950c9e16686988617001413282a5034a) (q (ReplayFast.packedGroup 6 0x7340e9800b041600e428f826b04e60a340b1817902c900e606a84c3065a005c010808700ee03ac0e981cd03ae002c105828d02c6059413c8127030e044c0bc802304422b2c05d84f7077a114c2d48089035614ac0a3823b0ad2057c01c417982f2070c0fa83f10112005420084c9040e12a2105c4c3076a110c0a940eb898603ac22a41f583862a9c1b385e282a7054c0aa81351585067e06a819e826f03542fe408781aa16cc5994085810a29e4517820f14c90216042820b042228b2042ca23041a298a03bc02103ae005c26181bb010e00042b1824b00ee13cc24f4077849e09f41988275065a000403b81370376021401184430386178c205835b03ea0b2c164823283eb07d41668374866303540b14085848e074c0e68aa705f208842298409010909d603a808104b902160e6800703a602141d68a10848f115422c851d0b860be2043c4c3048d01de03b808704b904d6067813502c5091e0aa8443076908ce3a984850fc504de11981368377023c1dc409986620e32010c02107d6157c2618099037602ac282409987d600840eb855f098602b42588ad08043130c12384cb03a60fac1f683e70ab6157c00b832d03761414209807500ee01ec03c80a7077a11040108acb0132070c1d6815d04ea2802265c24707d6157c26185ab082510ee03c85ca882706ec26f84fc880f137c0dd424787ce075c00b827d048e2ccc06a826b0bd5091e0eb827d048e0f9c1f683eb015a157c00b84c304ea05740e18acb077a093c27d427d81162bd2123c01703ae09f412e8079048d09f600b808b048f03541f3815d017e09f2056c0ad048d093e26f824e87eb130c22a43b980fa09720ebc1a103ad0dfe0fc8aa283af15d4596415b854a17ea050c77f03ae228a00bc0170aea056c26183ed01c2158c28c85c304fa074403680a1013e14120adc01702b606840e880370aea01b404f82e482b7005c1bf815b06dd0dfe26185750ac6145422b83b900010df64678000867f0d6c19f85c6866b01e42ef42358bba180411a83b083eb120c410401786fa00dc19a8017077a02840fa806c86fb005c261845701d714742e640858a1e146c075808486eb1fdc3d1843b03f22a021adc267080d0d5e0fc8214866b0cd428e81d10b9902165618085004d08861f38220866b130c00b84ca84df2a342b48a8e84430da409a82210b7a045211ac5db0a6908861f385e30256055409a8ac28383176c29a889e8377141411084fc80730c4400a8615037e104c3c884d30f25005e26183350b56005c2b981d104de181a010c51304ce070423740178042005c10481ba8043005c104826f066a110426185ab0072014c11a83ed05e60df41ba850b00ee01e403e809f095214142648557095e08bc0938021004e0b7409a852108c614a429e823b0b2e17a4436835710e908ee2a3860d15360dfc2bf83f50bd9011e55382dd0c05005e0238017037709bc0d18a10808f0cd422084c30b5600e4029823507da0bcc1be8375002e09bc285807700f201f404f84a90a0a13242ab84af045e008401382dd026a148423185290a7a011c3df82cb0f4d011e2a3860d153600541bf80470f75008601081bb0386026411d835a8c1314fc0f8852088d707442d540678be2019a11ac3350882130c2d583ad0a7a182410f809f04ba136c11a846a8c130cd41d6853d0882130c2d581d1039a06ac13784a909b6055c23746078a0a12c45aa4603819e09e20fac09f09be12a2099c13303e90d6e1ad85e28c0321a41648836866b00e400b843906690cfe2a08328866b005c13784a90072137c03642dd84d209ac013426d8a460b720f8c26d03e109be01c80a08477100c1ad808884430cdc1a341f184de009a0cbc335068d005e0e8801682bf27a40f889fa82670b2c166875e826308f409f408988060f9c08a813308160cf419a84a8802b14ac00a40178072014c00b83b905d612bc044860281af0f6420b4067904e0b343fc4017807208ec03380530986005c11082550c020fb417980d715b2000412584550a36111418c800b004e04c4303833e8263009c04881970262057a303c403026a045200bc0170072014c300860585e6180e06b83988bd30b242f44399873209f413480268c0300e4261858985f215ae221845488771fdc26987f48477130c11d822109e6115428a84430b12158a11dc4c3047606e409d43f58ad60b3421d437f87ea15aa068c3ed152e009c068837e86330fac18c401989ee006443b45ff89061dc22fec16502c6065c0e143f585960b243ef83f50fb917ee06a827e86630cc41d645ef85922dca00cc5ef003117d654182d914bd17ce40b82cd0fd517c616582c90fcd17be43a83f510ed17a62f488428bdb1fb41ab87ee816f02dc05c852082fb05f420545e18bc227d22f5c1c302b917a61ab883a8bc70f9c086443b8876207200cc875003221a22f0c1f113c1077629181dc8997074422b43578a660fe41ab84cb0ad5177e03e840c8bbb17741e883d31115177644f83dd111d176e1aa835711350b9e2ba8acf05cd16b61e985ac80e714f4290844700e5162e2c58026804b00940ea40998a7a0262216c5250859175e2b684bb8a762ba211cc0c30471011e1fa804688770fd425d442d887605ba20fc41f0859175611e81c08ba301f420545cd81aa09f22e5c08d068d171e1b18aa68b8b) (ReplayFast.packedGroup 6 0x19f40fc84e701cd025e0388097012a051429d82a3020a0a84041808109c20074040813f010601d41a5815f0cba1c04360824d13f1057e22e846113d5053e35281f90dd9039e22e846114cd025e038809501ce175c03f80750102090404a807101ce025c038870300fe1c1c261801d010204fc04180570aea0994358867d057607e40b9813709a62b9c0af40e7810201d413182a1028901c604a807f010201d40728211040601fc04a80e504220904073808100ea015c26185bb09e6071c0a7825d05420a6413387070cfa1ac413c84b503f201c406188e50b72158c23185e7079a0ddc1a881fd0db5084607382110aca015c2eb87070cc61ac433e81f913da090c363829913dd0846041808109c5080e2b2825e812f159412e4095812a053c04b417388c2277a0a7c56500fd05161938708812f020403a830b04b9025603f8173029e01fc08281730102007404b8203028a1b0434e84610129025e03f81050406025c16586928407020c04083a50406130c271409788c2025a101c4410a6e11bc0ca85aa829f053c363417380a6015c00284c70445053e34d82c50d610476289811c825f0aa42a8407f80fe041603a800d0205039e29f84050536099c07a8290818b07540fa409580ae01544ef82b513a101fe04a807f018a1bdc38185d70e02123432e40c5812a031423d84750cc60a8429d82110d8a0b2435740c58dfa1aa415082c90d79025603f8094812f020400e81450106015c02a89df13a2025c2728175056a156204bc081003a051402c89e500ae025c4f5845d0dfd025604a8697059a1ab204ac01b010200740a2808300ae139c04a809708c21a4c16686aa812f277c25289ea812b020400e814500b2272c4f2823505061a4a03fc01f001a04141b0801b00fe025c17d89c880ff01fc07b8083003e01d40068095068e0bfc503409581ee14dc00f800d0ade152417e841d140d01fe041807f08120254206409786c2006c04b801f001a285450583a905f9025e29b8059003e00341c38097140a0bf407b8acd0736053a04bc45b00a6015410185cf1602031404b89b1056a02cc09740c58406174c562838700ae01544e980b301ce0b341af409788b6080c585832f02e6020c040804900aa08b41b28b0d012e27544eb80c5166e11b21b2c16d01660e1c563820286c314dc041808100ea014c0068057003a0a8414e854b0aba15b4271826306ca088c1df4105820a0a6c37e869b0cc61234384817505961b1a082c6b1020a1ac437e853f04ce0a3c331848d0e120d8416486c686c300340fa826502590d7e02b805513a6271c4f98203177204ba1aec67b0e0a07e4357435986c2024a198c3310e4a0f5c390433187b60f7c419432990ca0f6c39643238862158427d417584ca001209cc13909f504f626d84fc810b04f40ba84fc80e30aec0424035806a01c218cc26904ed0b5e263846a85ab131c22a4139867a04e2036c3590a822b7a016c02d00d909d61be82eb0001095605a80b90255091e1f683828477208416687f4815710c40558434846f149c1ef818a846b118422e8a70846708d411987990f4211d43ce4235846a08dc3cb847d0f2908de23b84890f3508d62428491092e22f2119c2331182120445f423388f6123446141e589262302064c1e50191089e1d3843484430ccc257421b825a084e1338299007609e209ec23d027902562b78094841f0b741078026841b1d241068212841f032c13c420d8442083c10687a5056e086a110c20d054a1e9410dc2cb0f6d083e3a484870f85083610687c90a7608443e38749041e12043e1421389361f22108c29d078d083e29f8749041a1f2414e854b0ada12643e3420d89361d220e1c2670385082e0cd82de83ef0a6457041f58532094a0e5c2590aea0b920e1c29b063906e62fb8410836b132400a4153898a15d412c84fc812b14e40a94063812a018a0bcc3d905a900861f1802081a3131c06841638a760a8a0afc4b5036905562bb843282a70e7c2a440f181e209ac13c413b815623e209cc23705ad04de25384fa8137022c04684e280db026c036413588860bcc22941278b12116208bc3d10a0103ae28e850f05210386233852081770d540fe40198a7e11ba00bc0170032074405d40d1888a072c22a40cf9632000205dc4c3044a06e4112822704aa04ea056c3f70435011e0e980468113099c239408583f2084a010c3fd0789006626180190ae6075c18c85530646000200cc0190016130c01080e1051a021401c801701120592042c3830a360212044c2f50c0a0734023811701a1021601c838308ae0d7c553403985e60d741c140198072075c01080170986006404283bc810f14f4194408595960cb409b8553010a099c033408588c6019a00cc0850072002c01081d7002e130c2298459065a14742878443088a074c0a98019026a045402a80268033021c09385a3003204dc15f80cf02c602ec1c98234810b005c0eb8039024e002c01084c30b4603ac5658085065a04e422781370aa6178c1f8815502be02b4044835b0be102b605680071421057e440886910fe209c2988527057618a20aac3ad06b6019a09cc56b048d0216565805905d6055417c8aa7037600f409c827f02ca045c04241278f6a0b243df40eb81d6229c1ec888a81d70f5c1ee889080ef29d40fb8a608073005c010807701d6))) (q (q (ReplayFast.packedGroup 6 0x10120ffc5530a4205fe1b48367004d040629f8101080a09cc5b74149854a0b7a080c1b701ea0404570827902ae051c11e807e80ef01dc08140c9884a0f7c1ee873881732a542768a8480c70574281817e805328fc10489ff034607e45198a5d00c6052401480c90b0901962908279017201920fec337069907e6051817682e708dc2fb852702e6105c0a48324821b04341648330821b0ca41ef83d70e61036e0868114819b033406d802683e714cc25f41058a7a0412036c39d00d907ae14f820a82ff05fc57941dd897a10b20dec48f079106c601d81bc833315c40cc41958a6e0e942aa85ab047a0652059c575016506be14d820f01b22b820d6c2c300c20f845508216827304e42824199854e09dc289854c805b00b408d418584ce0cfa092c0d5024905ee27984f10ac505ce29381fe821b038c05781810219027604e806e8113099c044858a82e307441cc416f85ba0df4290415f8bde1fb20a7c575098a0bba0a2c21303e90466133829b01b209ea07bc0ef0742039c0ef80fd01ee0d8c1c940fd8536094a07bc29b01fa03da082c44708d103f601d8031024103de01380cb0809039e133829681c3099c0fa829905c20b8c0b3828e818b157417040bd8a22147c14840b384b20b8204bc4c50691025616184c103610206247884480ef01ec0ab407188ca0382034c5610a09011602282890a4208ac05e8a9706d5019611584a080bf01ec03e84e480af219c164883480ab01543f982cd103d015616582c90fc1008611d82cb0041014e3f882cd1039012e214820680930b2416587de80430b243f1401d8066040a00dc3df07c22222004c00900e2126c3264009801201c4164849b0c9d0026004801b00e2148c1328005050606ac06e80c5003a19e431986670cda08340948355096616b200ec00904ca00140d5828301ba08b4062801b00e2148c01084b5003a18dc34f830d036100860048265000a06ac14180dd045a0314061801b00e2148c36b835502be0c4a00ec1f90012099400281ab053e006c02c805700aa29ec527830d025218e2004c071012a006c2b2801d049a191c06a81ab0012088a00ec01b00e215942cd802107a6148c02481850332007424b808100ea193412f8071092e012c0fc86488097006c186805900ae12ac2768a76809301c424b8565018a0354004864f05720192010c21100e100760388705092e197a00dc01b01ee196424d80708037014c02b801b003a15942628145044a05cc0e3804b064e008411a82b90d4a18dc1f3804880970f34116804981aa0a32010c0710a4605bc0f582c90d5a05c4354401d80ea020400e807102be0124062825d0041012629180d50356160c17f868b040619c426a86b8804300740af80710092008402f804b059218da02fc2c90ccd008602a86b90d6a1acc01081dd0d6d012e024822d02be01c4291805900aa062c0bd81910c5a01a40d681af00960f8c08c811507e2147c03b806100be169416484ff0641017e0298057144e0b6402f407785921a7a02fc21504720542025c6cb00c21a9411680710a4605ec034805300ae053c16282150d16071c02f404982be08b4038852302de1844024863f0c76154c54c82a30c69012602481c700360074029805703fa012c35d86f30d4e07e4162868d00bf0a6c03b404b80360074116815f00e201240e381fd00a6015c025818f0d66098c0308a2703e6193a024c22d003a057c0388523031617dc02486690c6619cc0c784168093006c116801d02be01c4291817b00d2017c04b80490097148c025409782be08b4038852302de184431f8a99056a18d202fc6cd0de61a9c320806106ad01260c786b304c610fa00ec01b054a15d4170830b0356031411681f5038e0a0c061815f00e20904024805f003a19b40e180e70cdd017e0d586a10386039c351404983561b5c0e180e70dc90076038852306fd006e038808100ea00742b2809704c2041400d8223092e197c326864f0c920164029804900ae015412480fd03f229dc5268a43144e0c240b680b300be0b1c162857c84471b1435782c50d31041603a80810aca09840298057053606ac08286d30c8e0d7433d80611451041614d807100ae125c327865f05f6092432681f914e9025e00e8565078201c418582830356030c0e18097018a039c36c84970ca5039e291835306260f7c11140c5846a18dc15d8632812f01c437384970cad0076006801d01ce0c2c04b80c481cf039c164810483bb14b40ee4327897a12cc37c42ff80a60154251406580ca01c217dc5650c91093633d835d049a1b4a15ac0f70c76154c151c63104ce01c424884850c8619142b2846306a2057c1d8428383ee0c2a131c69d04c6159436181f90cd1098e34e814504c607e4361414580e209940a2426380e219d42488648849b0164029805700aa01845158a1b061a04a4356423585820b0c15e869d012e199a116c22d07be1272116c63b04470f7431c42118da6125c328420384061b341e786ca84070f4c1ec86ea83fb01c43248491090a19d42dd867682e701c436784910ca1057e1ca8580828b1af4248864e820b01c435e84890d89039e03886a909121aba04bc07104ca159404ac0950cb6125c37d40958af601c2041c55307c6158a03fc5130a3a11a2038c0830102015c00e807f012a01c409f80970bae1c1c38186b10aca) (ReplayFast.packedGroup 6 0x6ac16b800b0e9e1c443c6878307be0b0c1aa879f0761019624d849509061e6a01cc009018203f200ac33701c9003e22f81fc8017002c00c84c3001200e41f48135001e005406880cd02e1005600585730032130c03284fb099212c42828009007204d41f480d315a210dc1f88014801f003c17a809901b5019600585450032005c01c808100c9026609a800908a6146c28a850f036102061a084c3026a002429f83bd0b76110401f846f03be02040b7401b8906006a01cc0390032074401c8019098601b622c8455024e147401e8370807300642a2801700720196291849b09061d2c38682010eed00e600483bd0b7600fc01c802305da0bac000808880731104261859f047e1152005c00b0a8a006400b806500da14ac24d848300ae1e1c38683f70071019614d8019001203ac07480650416074c08c406595c2006426184550a8a002c04c80ff01d60744133859f0b6a03b4077800901ea03cc4778065051604042f085f50bfd04060dd840b049e09ba075c5450032002c04c84c301fe005c075859f08aa16d4102813f00ee01bc09140ff875a099c18e40d383ea07dc06980c68133002c00c8099053e15d459c81f681330a7c0fa81cd01320812073c0270759036e004845908aa0bd4105404195ce001c02040c1839a06ba04cc1310a2e026202bc49b09061e42005c5450032005c26183bd0b76070c01f84410a7e0024005813508de07540ef805702ca020406682290181002e01f84410a7e00242da82f9065a0eb42aa807711de118c55b800b050a0482062c3dd0e6d02d626083b08033006405a80c508ee12443b382c90ee1031610b848510f20b2442640b5845a0a7c2ba80b3053207d40fb82e3043603cc10240998aea031427e4019816a08b400c829f0012026419b84f509b607ac09d81ce813308b400c81530a7e026205ac53f003208b40a7809984ce0a640fa821b051d024606d80b5022901c603c85d080d3136423440578102083a00cc2670032037459f4019813201a407f826701ce0064038835103560c443078057021a17940f7401980120064224809081ff154c2018545075a154c07f89aa80d301a41f881b501cf14fc23680e708d101a6133853f00d20a6c07bc27901f20a42073c1df0012024622381ae80d308b4133853f001201a407384d909b6024414d80ed033a0a4c080812281cf08b423681e10536039c07b40ff8936123c0e2878e81ef15cc004806906460d04048819d023e079409140e7801203fc07683430682024204cc06d013102ae2478764813302641f881b501cd02660558545001203dc0ef809906c606ba07bc54504720262073c1050012039c0ef81ae815714fc00480f680d315cc084834300d202aa02bc48f00ad08e628d8018836306c41c140ff8ae613ec2b0832301fe0c7a11bc4d908d902be05a80ae846b0b243b441ad898206b2117c0c3080908b62a280b0844b14fc14741b987ee148c0dc422382fe02220dcc1b9031613ac2cc42178ede0b243b2407386c601ca10ac5770a11084e1528314813f0a6c06e8ae080df01ec558403784e200da022c09f00dd002e0058044816f002c05b41ff801607fa0bfc00b02fd009e00580268363002c0d8406580160192066c00b019906be00581ae8273002c09c4171801605c207bc00b01ed01ce005807282df002c0b7408980160222108c00b0b81083e00586088417002c187413b801604ea023c00b008d0616005818483e3002c16e41d5801607c20e7c00b05cd06fe00587da830f002c567415580162afa063c00b154d024600580908103002c54b407f800607ea020c575060100e61ed834e805b0fa4218402981ba0dca013c07f00822b5c135851f041e03741b782a500520e0c01f802700720a52014c07f005a037456b80290a26031c28e82a515c215841e683ed06f6114c027841f010209b406bc0d7090e124c45f40d78f3211e43ce408185760af438b870b090a1c5203fc0dd054a0dbc56b8513018e074405980b0809f147428985190a3e11bc2ea807e80830374141402d81ba0a945708041061600b2020c0410b6d00b606e836f15ae147c1c0803f054a09ac28980c7041e009c179802d016100de01f8294805b00fc05981d480530a940aa8ad70a3e037401483830ac214742298ad70a26031c01b848f09361d92014c0dd15ae144c063836f005a07440148037909e124c3b54029806e0a9406e836f15c200b40e8836d009e14bc2a38615037e123c41680d70052061c1558344809f123c3f0402d81ba0dbc01f82a515c2013c56b826b041e020401681658016009a016c0dd06de00fc56b8513018e0bcc416802d0f62213c39385230401020606e836f041e00fc225402d81ba0a9457083ed15b208bc0d08165089a00b201bc20f006e03741b782a515ae09ac0058ae1009e00fc01382f3108a144c063848f109500de1528ad70a26031c42580370b0e020201bc2a5001603741b78ad70a3e2b840278037041609ac2b08027089604d44224037839e00fc01b882b0f5e091c39280611461083e1348ad6816f02dc1bc81b083cb00bc081410180ee094a07dc119020502c607d848f0162126c3cb40fb81f607943d04077836e00c403b810300f6040427c4045851203bc0ff8044809b0134582420d8a4a149c454420b952e0e0a104c53f040f099c5b7420381ea)) (q (ReplayFast.packedGroup 6 0xcd45d28154809f130c2b9831b0012013c1ff81370636130c0008420809f14f41de84410b76130c000804f065604d405b404f807e110417c832d0b6a0d6c0274059883215cc2c6827c803b130c2b9801d084e158c06f8000803b130c2b9801d0846106c09c850509f60164000817a803b039c00e40438a1e010a073c4c3010615cc1a084290069033e29d854f04ce14ec07b40a18142229406788a7092e1dfa067c77f0142229407388650902024445140a181d20284450877f01ce2194048847b1145028607388650aea130c07482a10ff602440508085019d03a600d88a681cf0b2441940cf854e030e5368a6915ce2782059c56d0285024615382b6810f074416a405b831e0b040f181d905b6016c1cb402d90aa00b4164887e80db07440364035819e158a016c855005a0b34409402d835607d401681d1046600b414c80b2805b07d40e381f701861e7414c8087112a21543a282bd0fa200d403089070122230c2ba80610982064c0d681d904822b8c0a8401d8ae600b400e80e6814707e4083811304fd00762b984310ac20acc0748a110146007408983b281d30acc0fc8a1081cf0bdc549407387ee0eec0f9404f803e013c03940e585522b22070c5390746153a06fc0df098615cc27d833b087a167c04183b681bf130c1fd822105e102764a6809d1205036e3ba82c90ed502d63be87850f121d441a980b481b309f40dd840c81af02cc10d40d396720812066c5530445022e045808d09cd031e1668768818b12e42d3404d82da0132041c573010502fe06580d902c902e625c84b710bd02ae055873f07a61ce2055c3e107aa223a052c01b00cd02660a081470631024612281ac8093012439a82bd104d016e120805a810f1d141f0889480a71f2c44580610e79012616082b90e5500f60248052806f00dc3df8037007901ae1f380be80c709542de809080af010418180208083057c16685ef103100f61608716806f0b0c15f8734800b0a9400280370062040c0fc80d6806f036c002c005035600f2002c03d054a0c5401e82a5000a02cc01b81d10bf500de0138345010d001601e81a1054a0b7c002803d054a00dc020801301aa17ec08d805700c500de01b803d054a029201bc03703ae00f201bc03d0b8a02640358273006e281a04cc15b007b0f9415288e9007901ae2d784dc807b00f4152804b868a27fa01ec57500d600f42a080e0807b00f42ba82a505c6009c025806b013210040554099813209e428f851307210266079810b071d00f601e82a504b2001404c40ab87de0584043c2f7140d012e01e825b054a01ac21d8087068e065c199802707de012c1ac409386e2074428e82d4810f092c1a24025807e0092039c08700e60592035c06b01aa0a94049806b04fe001c052c1a105bd024e035814b012601ac10980e6812701ac15281a1024901ae013806a80ff01fc2c840818a2e0b8203ec46108ba29ba035c07d054a01ac06d82a50aea034a035c07d01020a9413b81f50a3a0fd4289806b009e01a2040c07d01260a942ba82790a2601ac596819b03520eb40404093854a01f42ba803b019609cc055819b034e06a408580f3055e23bc059815905c2095c0b38219040a012c0ba81870172029403484c302c2031c196815507de0c5c04940a580fa0a9410281750aea0b8412b804b09ea08440df824b07de150c04982870a36029205cc575054a0b841028175046e061a055c2a504a201f2052c59f019a02943bc870f0e9a01844d940a58926121c45d408195c2037a03ec081054a01f410a8007014a079413f407d8102031405583ad054a036c062800702ee006c03d807d014e231427180b8818b0a94062408187ca02041a28a1081bf03c40904025804a0bf2040c08107ca0eb2055c01b0155036e13f802f020e040c06bc0a5029103162b880c501a707e42c940cd93e228342528a04818b0664087827e818322bc1fc88b481570f9415280950155026e04d833d081502ae05583ad099a2a3c0078a8a81570eb445c88b107ee2a340388ab3151502062b882a5010102562b882a5157602060d28513010209e2025c2b1009501a60de80d680cb148c106404787ba0772020c0470081015e10f843880970f0c13c404184ee09fc06f81f0807b0a94167401b80820194020803d00361514025403d801206f40e880d105aa16c428e844306e200f406581648037120c24d804100361c341f087768037006c241849b0082002c013874b0eee1d6c3b884c109ad006e241804100ae006c062873a80af015c241849b0082148c2d0874b0e1a1ddc03484c1012a045c1d883070f160d4c156878680af120c24d80410b42015c3a5870d0eee01a4260817280d31d2c161870c8097005c0de40418082126c00581328083009c05582d70096126c02084950f05012e24a849b00821d3c3b482bb00960f743bd404b8082002c24a849b01561d7429782d3095a1e7c2d540418016010424d8132808301a42ba80ab0b760ef42a284c3001601040e680c107ca15d41d688ef0ac615d42368a1109b213d402582e481832d2c09e815680d302ac220853d00d216ec1de803f0016013c13a8286813315d404c82e08157002c24d848f01560b343ac409985c6066c0c3408182160444171401987b606e2005c09f0016019424a849b0032110429f80fd039a099c00481d303fe) (ReplayFast.packedGroup 6 0x41548001012a000401a80030002001c00780050095001e099849300a900161e580008007000c00081a3000a00c406a80a302ee00640ae40058002001c00280e10012002c13f8077023a015a005cadd0001002600080e107960014003802f0196043c081812f043a153c55c807900e2157c288805f0132038c00a801080070aa4000c00905920004001809f0075002601c8003804e000600280010006003401640038932018a000c0010012000c032801b009e017401480490042004c0c881b30326009426282cb005608bc011800b002e0074030401b80b2013400d80010012000c00f81c7008e0174024401f81fa0292004c4c50011002e021857300a211c2000c01300c6017401480370002000c005803d03920182005c05d00160b24010400b8026017401b80290002019403180030066064c0ed82c900b60e2a000c05d006e018c0098001008200fc005801f00a602841218067031e0274022827d120e02a447d404180ba018c0098069007300e4003804080d3000401b85270066019e014818b0b920b245a28021031e005a01cc2810149004e002806900ce00e2004c009002501a602680678966006a019c2c900650186216801a80bb06ac052404d8592013202dc03300c200e2008c12b002101461f180108087154c008402980ba016c01480508077013c165802a803700ec00282c90085000e00d800280a7006c029400d80360032031c01b01b5017600d80aa8093006c0244037803600da02dc01b0191016600d860080a3006c2b3404f8036209a026c01b10c5010e00d88808083006c3fc403f80361f2a01ec01b0f7d00ee00d88568073006c418403380361ed2016c01b10b100ae00d87e6804b006c41b402180361caa00fc01b0e79000e427800303860082001c30510f600ac40681f70532000c0608011109e06ac3a180af025229541f28402800700b4001802b1019000e182887b03ee0a640fa801f000615dc04080d280070c1443d81f703ea0a64457802500061d0a00fc30510f605140fa829903ee099c01287430dfa00cc1f18225036e05fc00f80cc80670c1443d81f5053207dc4578003909e22dc00188c10aea035c069402d8056070c406402b859a213a012c84f03560086166880c802b010401e802107e615e2008c01b002a0aa4012802b091600cc05980108057124c012c025000a21c400382cb100100960028007004a00ac40382cb10e500ae002802b09321db2015c00709320b2c3ab40258036003c00ac007000a1652009c0d103a2024c22a8443017d003e04a85d7002a003c2b684c30026021412782a900fa008200ac56d098613f425d80130002101a007c56d0086021a005c5f3000f0a6c003800b001e2a1c4ff8253080a005406e807b011e0d342eb81c30759005607c8205041213e2003c4050016003c54389ff02c623a4129803b0856001c00084c509de04b42368068800f058c129803b0196002c0078a8701f200944ff804d016200540034025801e23a403a804d017a0222007c00b001e2b840878a92801703f4005829b004a099c01f820311d2101406e82310a7614fc034400b804a0a6c133802b004a0a6c13388e9009e00e4115853b0516030c00584610059013e133853f045600e2003c007068d009614d8205040e14fc29d85410a1a06ac133800504ee027c27c807700f6023c4ff804f00de10bc04b84510049013e14d8123075a0136005802d08fe121c03480010065003e053800e803301e4599806b033d004624984790f15003e0bb80fa80070af41fb8011018a0af400884b900321344267840f070a14cc1fb83db001e13a402c840302d20ebc001818d0312013c205818103060b3449e804d1249013e19c899900a20ba403f4003870a103c02c8403075e004427481690a0e0af425c801909a2133c29983f707b6003c20a89550bee17e40be81e703d207b419c8179059a266416882e903f61764001858f0b22013c0b5838880b3103c1fb84e9068a268a00cc3db00e5003e27484cd0b7e003c0b4809b134d003e4d6800f1345004600882bd07b60064164805a80330164048801880b7217c05c85250159004600c83db00b200440394019857a0064164800510c5016623f82c9000a2182027c05d031a053201ac29d019d00ce01980c70eb900ce00d87a1054208d43b9402387a202ea00fc02300c500760e3805a802f005c00f8033003a211c2eb80128067212424c876280630aa42fd401f908a124c3b1401d890e1d8a00bc01b1095004e2618194802313241d2400d8592220a003c3490003130c0418001074e0eac1d084c3000a006c2ee81c1002e01b401b85a30069000626180010026003400881d3017e167422a400181ca006c0028067098615cc000801d086a0fa400384530ab60fac093806d000a00dc17c801f15960cb41e68185011202d4243802c800f00740038573000210d41f484c3024e113c5044007800200742618573000e11542d885150a3a143c019828707d2089a003c4c30ae6001c01885050686040a01ac3b10c0100060278009098615cc05b8035098615cc046808b00020b5c09b40018636000400e803503960162045c035098615cc27e82d7011500d602780df01b2130c2b984fd0a0a0cf420c803481bf15cc00e8b2c816f)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16957 : (runProg 6 (evenMask 217) (s16957,get4 s16957 0) p16957).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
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
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h31 h35 h36 h52 h63 h64 h76 h84 h90 h93 h94 h99 h102 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u95 := (R u31 Z1553 31)
  have u100 := (R u36 Z1818 36)
  have u34 := (R u52 (R u36 (R u35 Z1821 35) 36) 52)
  have u40 := (R u52 (R u36 (R u35 Z1824 35) 36) 52)
  have u44 := (R u52 (R u36 (R u35 Z1826 35) 36) 52)
  have u4 := (R u52 (R u36 (R u35 Z1828 35) 36) 52)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R u35 (R u7 (R u1 Z101 1) 7) 35)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s16957 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z5482,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1072 u117 117),(R (R (R Z6844 u4 4) u28 28) u44 44),(R Z1072 u117 117),(R Z1072 u117 117)⟩,Z2438,Z3801⟩,⟨⟨(R u71 Z325 71),(R Z5648 u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1341,(R Z7681 u40 40),Z1341,Z1341⟩,(R u52 Z2673 52),Z4320⟩,⟨⟨(R u76 Z580 76),Z6056,(R u76 Z580 76),(R u76 Z580 76)⟩,(R (R Z1764 u100 100) u102 102),Z2928,Z4700⟩,⟨⟨(R u71 Z746 71),Z6484,(R u71 Z746 71),(R u71 Z746 71)⟩,(R Z2186 u122 122),Z3372,(R Z5152 u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5516 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1124 u94 94),Z6931,(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2488,Z3876⟩,⟨⟨(R u71 Z364 71),Z5768,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1427,Z2729,(R Z4384 u93 93)⟩,⟨⟨(R u76 Z596 76),(R Z6196 u28 28),(R u76 Z596 76),(R u76 Z596 76)⟩,(R Z1948 u40 40),(R (R u121 Z2964 121) u122 122),(R Z4969 u93 93)⟩,⟨⟨(R u76 Z796 76),Z6672,(R u76 Z796 76),(R u76 Z796 76)⟩,(R u76 Z2275 76),Z3456,(R Z5190 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5562 u93 93) u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1182,(R (R Z7133 u28 28) u44 44),Z1182,Z1182⟩,(R u121 Z2535 121),Z4096⟩,⟨⟨Z436,Z5860,Z436,Z436⟩,(R u62 Z1516 62),(R u62 Z2792 62),Z4452⟩,⟨⟨Z652,Z6281,Z652,Z652⟩,Z2064,(R u121 Z3060 121),Z5040⟩,⟨⟨(R u65 Z851 65),(R (R Z6743 u4 4) u40 40),(R u65 Z851 65),(R u65 Z851 65)⟩,(R Z2320 u61 61),Z3550,(R Z5262 u102 102)⟩⟩,⟨⟨⟨Z267,(R Z5603 u102 102),Z267,Z267⟩,⟨Z1232,(R Z7502 u28 28),Z1232,Z1232⟩,(R u52 (R u35 Z2623 35) 52),(R Z4180 u84 84)⟩,⟨⟨(R u90 Z485 90),(R Z5976 u4 4),(R u90 Z485 90),(R u90 Z485 90)⟩,(R (R Z1654 u94 94) u95 95),(R Z2874 u117 117),Z4596⟩,⟨⟨(R Z702 u94 94),(R Z6364 u28 28),(R Z702 u94 94),(R Z702 u94 94)⟩,(R u121 Z2121 121),(R u126 Z3207 126),(R (R Z5107 u84 84) u93 93)⟩,⟨⟨Z961,(R (R Z6808 u4 4) u28 28),Z961,Z961⟩,(R u62 Z2368 62),Z3677,(R Z5425 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z5486,(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨Z1076,(R (R (R Z6859 u4 4) u34 34) u44 44),Z1076,Z1076⟩,(R Z2451 u127 127),Z3833⟩,⟨⟨(R u71 Z329 71),(R Z5712 u102 102),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1381,(R (R Z7755 u28 28) u44 44),Z1381,Z1381⟩,(R u52 Z2677 52),Z4336⟩,⟨⟨(R u76 Z584 76),Z6080,(R u76 Z584 76),(R u76 Z584 76)⟩,Z1874,(R u57 Z2947 57),Z4724⟩,⟨⟨Z762,(R Z6516 u40 40),Z762,Z762⟩,(R Z2212 u44 44),Z3384,(R Z5163 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5534 u93 93) u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1135 7),(R Z6972 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2495,Z3880⟩,⟨⟨(R u71 Z368 71),Z5777,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u90 (R u76 Z1436 76) 90),(R Z2741 u61 61),(R Z4400 u93 93)⟩,⟨⟨Z609,(R Z6220 u44 44),Z609,Z609⟩,(R u35 (R u7 Z1990 7) 35),Z3018,(R (R Z4975 u93 93) u117 117)⟩,⟨⟨(R u76 Z803 76),(R Z6688 u40 40),(R u76 Z803 76),(R u76 Z803 76)⟩,(R u76 Z2284 76),Z3472,(R Z5222 u93 93)⟩⟩,⟨⟨⟨Z194,(R Z5569 u93 93),Z194,Z194⟩,⟨Z1197,(R Z7303 u44 44),Z1197,Z1197⟩,(R u121 Z2548 121),(R Z4124 u84 84)⟩,⟨⟨(R (R Z466 u12 12) u26 26),Z5878,(R (R Z466 u12 12) u26 26),(R (R Z466 u12 12) u26 26)⟩,(R u63 (R u31 Z1557 31) 63),Z2825,(R Z4516 u102 102)⟩,⟨⟨Z663,Z6300,Z663,Z663⟩,(R (R Z2079 u100 100) u102 102),(R (R Z3118 u116 116) u122 122),(R (R Z5062 u84 84) u102 102)⟩,⟨⟨Z877,(R (R Z6756 u4 4) u34 34),Z877,Z877⟩,Z2346,Z3615,(R Z5266 u102 102)⟩⟩,⟨⟨⟨Z294,Z5615,Z294,Z294⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z7589 u28 28) u34 34),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,(R (R Z2660 u99 99) u116 116),Z4204⟩,⟨⟨(R u76 Z522 76),(R (R Z5992 u4 4) u28 28),(R u76 Z522 76),(R u76 Z522 76)⟩,(R u35 (R u1 Z1672 1) 35),Z2878,Z4614⟩,⟨⟨(R u7 Z710 7),Z6400,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u121 Z2128 121),(R u63 (R u31 Z3231 31) 63),(R (R Z5112 u84 84) u93 93)⟩,⟨⟨(R Z968 u84 84),(R Z6815 u4 4),(R Z968 u84 84),(R Z968 u84 84)⟩,(R u126 Z2386 126),Z3713,(R Z5432 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5500,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1088,(R (R (R Z6874 u4 4) u40 40) u44 44),Z1088,Z1088⟩,(R (R (R Z2475 u40 40) u44 44) u64 64),Z3860⟩,⟨⟨(R u71 Z333 71),(R Z5736 u102 102),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1390 u95 95),(R Z7767 u28 28),(R Z1390 u95 95),(R Z1390 u95 95)⟩,(R u52 Z2681 52),Z4350⟩,⟨⟨(R u76 Z588 76),Z6108,(R u76 Z588 76),(R u76 Z588 76)⟩,Z1888,(R u121 Z2956 121),(R Z4918 u84 84)⟩,⟨⟨(R Z779 u12 12),(R Z6548 u28 28),(R Z779 u12 12),(R Z779 u12 12)⟩,Z2238,Z3390,(R Z5173 u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5540 u93 93) u102 102),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u31 (R u7 Z1149 7) 31),(R (R Z6993 u28 28) u34 34),(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,Z2501,(R Z4052 u84 84)⟩,⟨⟨(R u1 Z389 1),Z5814,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u31 Z1458 31),(R u62 Z2777 62),(R Z4416 u93 93)⟩,⟨⟨Z626,Z6240,Z626,Z626⟩,(R u35 (R u7 Z1996 7) 35),(R u63 (R u57 Z3029 57) 63),Z4984⟩,⟨⟨(R u1 Z823 1),(R Z6715 u4 4),(R u1 Z823 1),(R u1 Z823 1)⟩,Z2297,Z3505,(R Z5229 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5577 u93 93) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1206,Z7337,Z1206,Z1206⟩,Z2605,(R (R Z4148 u84 84) u102 102)⟩,⟨⟨Z473,Z5906,Z473,Z473⟩,(R u63 (R u31 Z1569 31) 63),(R u63 Z2834 63),(R (R Z4540 u102 102) u117 117)⟩,⟨⟨Z678,(R Z6312 u28 28),Z678,Z678⟩,Z2083,(R (R Z3123 u116 116) u122 122),(R Z5071 u84 84)⟩,⟨⟨(R u90 Z908 90),(R Z6766 u4 4),(R u90 Z908 90),(R u90 Z908 90)⟩,(R u62 Z2354 62),Z3645,Z5305⟩⟩,⟨⟨⟨(R Z298 u102 102),Z5626,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u90 Z1316 90),Z7622,(R u90 Z1316 90),(R u90 Z1316 90)⟩,(R (R Z2664 u99 99) u116 116),Z4224⟩,⟨⟨Z545,(R Z6020 u4 4),Z545,Z545⟩,(R u65 Z1704 65),Z2908,Z4654⟩,⟨⟨(R u7 Z720 7),Z6428,(R u7 Z720 7),(R u7 Z720 7)⟩,(R Z2159 u44 44),(R u126 Z3303 126),(R Z5122 u84 84)⟩,⟨⟨(R u52 Z977 52),(R (R Z6821 u4 4) u34 34),(R u52 Z977 52),(R u52 Z977 52)⟩,Z2401,Z3739,Z5436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5512 u93 93),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1103,(R Z6907 u28 28),Z1103,Z1103⟩,Z2482,Z3868⟩,⟨⟨(R u7 Z342 7),(R (R Z5748 u102 102) u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u90 Z1421 90),(R u52 (R u36 Z2685 36) 52),Z4360⟩,⟨⟨(R u76 Z592 76),Z6180,(R u76 Z592 76),(R u76 Z592 76)⟩,(R (R Z1920 u102 102) u117 117),(R u121 Z2960 121),(R Z4952 u93 93)⟩,⟨⟨Z787,(R Z6653 u40 40),Z787,Z787⟩,Z2269,Z3430,(R Z5181 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5551 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1167 71),(R Z7064 u44 44),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2505,(R Z4080 u102 102)⟩,⟨⟨(R u65 Z422 65),Z5850,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u62 Z1504 62),(R u62 Z2786 62),Z4440⟩,⟨⟨Z647,(R Z6256 u28 28),Z647,Z647⟩,(R u71 Z2018 71),(R u121 Z3047 121),(R Z5010 u102 102)⟩,⟨⟨(R u65 Z843 65),(R Z6733 u4 4),(R u65 Z843 65),(R u65 Z843 65)⟩,Z2313,Z3530,Z5239⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5584 u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1223,(R Z7384 u44 44),Z1223,Z1223⟩,(R (R Z2612 u116 116) u122 122),(R Z4160 u84 84)⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R Z5960 u4 4),(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,(R u31 Z1614 31),Z2857,Z4580⟩,⟨⟨Z689,Z6340,Z689,Z689⟩,(R u121 Z2112 121),(R u126 Z3197 126),(R Z5096 u84 84)⟩,⟨⟨(R Z938 u3 3),(R (R Z6775 u4 4) u44 44),(R Z938 u3 3),(R Z938 u3 3)⟩,(R u62 Z2362 62),Z3665,(R (R Z5420 u93 93) u102 102)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z5638,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z7639 u44 44),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,(R u52 (R u36 Z2669 36) 52),(R Z4240 u117 117)⟩,⟨⟨(R u76 Z576 76),Z6040,(R u76 Z576 76),(R u76 Z576 76)⟩,(R (R Z1760 u100 100) u102 102),Z2924,(R Z4680 u117 117)⟩,⟨⟨(R u71 Z733 71),Z6452,(R u71 Z733 71),(R u71 Z733 71)⟩,Z2171,Z3321,(R (R (R Z5144 u84 84) u102 102) u117 117)⟩,⟨⟨Z1032,(R (R Z6834 u4 4) u40 40),Z1032,Z1032⟩,(R u63 Z2413 63),Z3760,Z5441⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5483,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z6845 u4 4) u28 28),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,(R Z2448 u127 127),Z3820⟩,⟨⟨(R u71 Z326 71),Z5650,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u31 Z1358 31),(R (R Z7693 u28 28) u44 44),(R u31 Z1358 31),(R u31 Z1358 31)⟩,(R u52 (R u36 Z2674 36) 52),(R Z4328 u102 102)⟩,⟨⟨(R u76 Z581 76),Z6057,(R u76 Z581 76),(R u76 Z581 76)⟩,(R u36 (R u35 Z1773 35) 36),(R Z2929 u116 116),Z4704⟩,⟨⟨(R u71 Z749 71),Z6492,(R u71 Z749 71),(R u71 Z749 71)⟩,(R Z2187 u122 122),Z3373,(R Z5154 u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5517 u93 93) u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1126 u94 94),(R Z6955 u44 44),(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2489,Z3877⟩,⟨⟨(R u71 Z365 71),Z5769,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u76 Z1430 76),Z2731,(R Z4388 u93 93)⟩,⟨⟨(R u76 Z597 76),Z6212,(R u76 Z597 76),(R u76 Z597 76)⟩,(R Z1949 u34 34),(R u62 (R u57 Z2966 57) 62),(R Z4971 u93 93)⟩,⟨⟨(R u76 Z797 76),(R Z6677 u40 40),(R u76 Z797 76),(R u76 Z797 76)⟩,(R u76 Z2278 76),Z3458,Z5209⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5564 u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1193,Z7227,Z1193,Z1193⟩,(R u121 Z2541 121),Z4100⟩,⟨⟨Z440,Z5866,Z440,Z440⟩,(R u62 Z1520 62),(R u126 Z2809 126),(R Z4456 u117 117)⟩,⟨⟨Z653,Z6284,Z653,Z653⟩,Z2076,(R Z3069 u127 127),Z5045⟩,⟨⟨(R u65 Z853 65),(R (R Z6744 u4 4) u44 44),(R u65 Z853 65),(R u65 Z853 65)⟩,Z2342,Z3596,(R Z5263 u102 102)⟩⟩,⟨⟨⟨Z268,(R Z5606 u102 102),Z268,Z268⟩,⟨(R Z1233 u84 84),(R Z7508 u44 44),(R Z1233 u84 84),(R Z1233 u84 84)⟩,(R u35 Z2632 35),(R Z4184 u84 84)⟩,⟨⟨(R (R Z514 u3 3) u12 12),(R Z5980 u4 4),(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,(R (R Z1655 u94 94) u95 95),(R (R Z2875 u117 117) u127 127),Z4602⟩,⟨⟨(R Z703 u94 94),Z6380,(R Z703 u94 94),(R Z703 u94 94)⟩,(R u121 Z2123 121),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R (R Z5108 u84 84) u93 93)⟩,⟨⟨(R Z964 u84 84),(R (R Z6810 u4 4) u34 34),(R Z964 u84 84),(R Z964 u84 84)⟩,(R u126 Z2377 126),Z3707,(R Z5426 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5490 u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1077,(R (R Z6860 u4 4) u34 34),Z1077,Z1077⟩,(R Z2452 u127 127),Z3854⟩,⟨⟨(R u71 Z330 71),(R Z5715 u102 102),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1387,(R (R (R Z7759 u28 28) u40 40) u44 44),Z1387,Z1387⟩,(R u52 (R u36 Z2678 36) 52),Z4340⟩,⟨⟨(R u76 Z585 76),(R Z6084 u40 40),(R u76 Z585 76),(R u76 Z585 76)⟩,Z1876,(R (R u57 Z2948 57) u61 61),(R Z4904 u84 84)⟩,⟨⟨Z772,(R Z6520 u44 44),Z772,Z772⟩,Z2222,Z3385,(R Z5167 u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5535 u93 93) u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u31 (R u7 Z1137 7) 31),Z6976,(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,Z2497,Z3881⟩,⟨⟨(R u71 Z369 71),Z5790,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u76 Z1439 76),(R Z2743 u61 61),(R Z4404 u93 93)⟩,⟨⟨Z620,Z6224,Z620,Z620⟩,(R u7 Z1992 7),(R u63 (R u57 Z3019 57) 63),(R Z4977 u93 93)⟩,⟨⟨Z808,(R Z6692 u44 44),Z808,Z808⟩,(R u76 Z2287 76),Z3498,(R (R Z5224 u93 93) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5570 u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1199,Z7306,Z1199,Z1199⟩,Z2560,(R Z4132 u84 84)⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z5890,(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,(R u63 (R u31 Z1560 31) 63),Z2826,(R Z4524 u102 102)⟩,⟨⟨Z675,Z6304,Z675,Z675⟩,(R Z2080 u102 102),(R (R Z3119 u116 116) u122 122),(R Z5068 u84 84)⟩,⟨⟨Z897,(R Z6758 u4 4),Z897,Z897⟩,Z2347,Z3619,Z5275⟩⟩,⟨⟨⟨(R Z295 u102 102),Z5617,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z7591 u28 28),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,(R Z2661 u116 116),(R Z4212 u102 102)⟩,⟨⟨(R u76 Z523 76),(R Z6008 u4 4),(R u76 Z523 76),(R u76 Z523 76)⟩,(R u65 Z1692 65),(R u52 Z2879 52),Z4624⟩,⟨⟨(R u31 (R u7 Z713 7) 31),Z6404,(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,Z2131,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z5113 u84 84) u93 93)⟩,⟨⟨Z969,(R Z6817 u4 4),Z969,Z969⟩,(R u126 Z2390 126),Z3719,Z5433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5501,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1098,(R (R Z6875 u4 4) u40 40),Z1098,Z1098⟩,(R (R Z2477 u44 44) u64 64),Z3861⟩,⟨⟨Z334,(R (R Z5739 u102 102) u117 117),Z334,Z334⟩,⟨Z1391,(R (R (R Z7808 u34 34) u40 40) u44 44),Z1391,Z1391⟩,(R u52 (R u36 Z2682 36) 52),Z4352⟩,⟨⟨(R u76 Z589 76),Z6112,(R u76 Z589 76),(R u76 Z589 76)⟩,Z1894,(R u121 Z2957 121),Z4924⟩,⟨⟨Z782,(R (R Z6552 u28 28) u40 40),Z782,Z782⟩,(R Z2239 u99 99),Z3415,(R (R Z5174 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5544 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1158 71),(R (R Z6996 u28 28) u40 40),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2502,Z4056⟩,⟨⟨(R u1 Z398 1),Z5821,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u31 Z1459 31),(R u62 Z2780 62),(R Z4428 u102 102)⟩,⟨⟨Z629,Z6244,Z629,Z629⟩,(R u71 Z2007 71),(R u63 (R u57 Z3030 57) 63),(R Z4987 u117 117)⟩,⟨⟨(R u1 Z828 1),(R (R Z6723 u4 4) u34 34),(R u1 Z828 1),(R u1 Z828 1)⟩,Z2304,Z3519,(R (R Z5231 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5578 u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1207,(R (R Z7358 u28 28) u44 44),Z1207,Z1207⟩,(R (R Z2607 u116 116) u122 122),(R Z4152 u84 84)⟩,⟨⟨(R u90 Z476 90),Z5910,(R u90 Z476 90),(R u90 Z476 90)⟩,(R u31 Z1574 31),(R u63 Z2836 63),(R Z4544 u102 102)⟩,⟨⟨Z679,Z6328,Z679,Z679⟩,(R u57 Z2086 57),(R u126 (R u121 Z3156 121) 126),(R (R Z5088 u84 84) u93 93)⟩,⟨⟨(R u90 Z910 90),(R Z6767 u4 4),(R u90 Z910 90),(R u90 Z910 90)⟩,(R u62 Z2356 62),Z3647,(R Z5307 u117 117)⟩⟩,⟨⟨⟨(R u7 (R Z317 u3 3) 7),Z5629,(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨(R u90 Z1322 90),Z7631,(R u90 Z1322 90),(R u90 Z1322 90)⟩,(R Z2665 u99 99),Z4228⟩,⟨⟨(R u76 Z573 76),(R Z6028 u4 4),(R u76 Z573 76),(R u76 Z573 76)⟩,Z1746,Z2913,(R Z4660 u117 117)⟩,⟨⟨(R u31 (R u7 Z722 7) 31),(R Z6432 u40 40),(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,(R (R Z2162 u34 34) u44 44),(R u126 Z3304 126),(R Z5124 u84 84)⟩,⟨⟨(R u52 Z983 52),(R Z6826 u4 4),(R u52 Z983 52),(R u52 Z983 52)⟩,Z2402,Z3757,Z5437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5513 u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1105,Z6920,Z1105,Z1105⟩,Z2484,Z3873⟩,⟨⟨(R u71 Z361 71),Z5759,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u90 (R u76 Z1423 76) 90),(R u52 (R u36 Z2686 36) 52),Z4364⟩,⟨⟨(R u76 Z593 76),Z6184,(R u76 Z593 76),(R u76 Z593 76)⟩,(R (R Z1921 u102 102) u117 117),(R u121 Z2961 121),Z4961⟩,⟨⟨(R u76 Z790 76),(R Z6656 u40 40),(R u76 Z790 76),(R u76 Z790 76)⟩,Z2271,Z3443,(R Z5184 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5557 u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1171 71),Z7067,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2506,Z4084⟩,⟨⟨(R u65 Z424 65),(R Z5853 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u62 Z1509 62),(R u62 Z2787 62),Z4444⟩,⟨⟨(R Z649 u93 93),Z6272,(R Z649 u93 93),(R Z649 u93 93)⟩,(R u71 Z2019 71),(R u121 Z3048 121),Z5016⟩,⟨⟨(R u65 Z845 65),(R Z6735 u4 4),(R u65 Z845 65),(R u65 Z845 65)⟩,(R Z2316 u61 61),Z3531,Z5240⟩⟩,⟨⟨⟨Z247,(R Z5600 u102 102),Z247,Z247⟩,⟨Z1228,(R (R Z7388 u40 40) u44 44),Z1228,Z1228⟩,Z2613,(R Z4168 u84 84)⟩,⟨⟨(R u76 Z481 76),(R Z5964 u4 4),(R u76 Z481 76),(R u76 Z481 76)⟩,(R (R Z1632 u28 28) u64 64),Z2858,Z4584⟩,⟨⟨Z696,Z6348,Z696,Z696⟩,(R u121 Z2115 121),(R u126 Z3198 126),(R Z5097 u84 84)⟩,⟨⟨(R Z940 u3 3),(R (R Z6785 u4 4) u34 34),(R Z940 u3 3),(R Z940 u3 3)⟩,(R u62 Z2364 62),Z3670,(R Z5422 u93 93)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z5641,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z7646 u28 28),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,(R u52 Z2670 52),Z4244⟩,⟨⟨(R u76 Z577 76),Z6041,(R u76 Z577 76),(R u76 Z577 76)⟩,(R (R Z1761 u100 100) u102 102),(R Z2925 u116 116),Z4684⟩,⟨⟨(R u71 Z736 71),(R Z6456 u28 28),(R u71 Z736 71),(R u71 Z736 71)⟩,Z2173,Z3323,(R (R Z5145 u84 84) u102 102)⟩,⟨⟨Z1044,(R Z6836 u4 4),Z1044,Z1044⟩,Z2423,Z3762,Z5466⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z5484 u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z6857 u4 4) u34 34),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,Z2449,Z3823⟩,⟨⟨(R u71 Z327 71),(R Z5709 u102 102),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1369,(R (R Z7723 u40 40) u44 44),Z1369,Z1369⟩,(R u52 Z2675 52),Z4332⟩,⟨⟨(R u76 Z582 76),Z6060,(R u76 Z582 76),(R u76 Z582 76)⟩,(R u35 (R Z1791 u3 3) 35),(R Z2930 u116 116),(R Z4712 u117 117)⟩,⟨⟨(R Z754 u95 95),(R Z6496 u28 28),(R Z754 u95 95),(R Z754 u95 95)⟩,Z2189,Z3375,(R Z5155 u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5518 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1127 u94 94),(R Z6961 u28 28),(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2491,Z3878⟩,⟨⟨(R u71 Z366 71),Z5771,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u90 (R u76 Z1432 76) 90),Z2735,(R Z4392 u93 93)⟩,⟨⟨(R u76 Z598 76),(R Z6213 u40 40),(R u76 Z598 76),(R u76 Z598 76)⟩,(R (R Z1950 u34 34) u40 40),(R u62 (R u57 Z2970 57) 62),(R Z4972 u93 93)⟩,⟨⟨Z800,(R Z6680 u40 40),Z800,Z800⟩,Z2280,Z3469,(R Z5211 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5566 u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1195,(R Z7251 u28 28),Z1195,Z1195⟩,(R u121 Z2542 121),Z4104⟩,⟨⟨Z447,(R Z5869 u117 117),Z447,Z447⟩,(R u31 Z1554 31),(R u126 Z2813 126),Z4460⟩,⟨⟨Z654,Z6292,Z654,Z654⟩,(R (R Z2077 u100 100) u102 102),Z3071,Z5049⟩,⟨⟨(R u65 Z856 65),(R Z6745 u4 4),(R u65 Z856 65),(R u65 Z856 65)⟩,Z2344,Z3610,(R (R Z5264 u102 102) u117 117)⟩⟩,⟨⟨⟨Z270,Z5610,Z270,Z270⟩,⟨Z1235,(R Z7518 u44 44),Z1235,Z1235⟩,Z2652,Z4196⟩,⟨⟨(R (R Z515 u3 3) u12 12),(R Z5984 u4 4),(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,(R (R Z1656 u94 94) u95 95),(R Z2876 u127 127),(R Z4608 u117 117)⟩,⟨⟨(R Z704 u94 94),(R Z6384 u40 40),(R Z704 u94 94),(R Z704 u94 94)⟩,(R u121 Z2125 121),(R u63 (R u31 Z3229 31) 63),(R (R Z5109 u84 84) u93 93)⟩,⟨⟨(R Z966 u84 84),(R Z6812 u4 4),(R Z966 u84 84),(R Z966 u84 84)⟩,(R u126 Z2380 126),Z3708,(R (R Z5427 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5497,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1079,(R (R Z6862 u4 4) u34 34),Z1079,Z1079⟩,(R Z2453 u127 127),Z3858⟩,⟨⟨(R u71 Z331 71),(R Z5725 u102 102),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1388 u95 95),(R (R Z7763 u28 28) u44 44),(R Z1388 u95 95),(R Z1388 u95 95)⟩,(R u52 Z2679 52),Z4344⟩,⟨⟨(R u76 Z586 76),Z6092,(R u76 Z586 76),(R u76 Z586 76)⟩,Z1879,(R u121 Z2954 121),(R Z4916 u84 84)⟩,⟨⟨Z773,Z6524,Z773,Z773⟩,(R Z2236 u99 99),Z3386,(R Z5169 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5536 u93 93) u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u31 (R u7 Z1143 7) 31),(R Z6978 u44 44),(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,Z2498,Z3882⟩,⟨⟨(R u71 Z370 71),Z5794,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u31 Z1449 31),Z2772,(R (R Z4408 u93 93) u117 117)⟩,⟨⟨Z623,Z6232,Z623,Z623⟩,(R u7 Z1993 7),(R u57 Z3021 57),Z4981⟩,⟨⟨Z811,Z6705,Z811,Z811⟩,(R Z2289 u100 100),Z3500,(R Z5227 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5572 u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1200,Z7332,Z1200,Z1200⟩,(R Z2585 u34 34),(R (R Z4136 u84 84) u93 93)⟩,⟨⟨(R u76 Z470 76),Z5894,(R u76 Z470 76),(R u76 Z470 76)⟩,(R u63 (R u31 Z1566 31) 63),(R u63 Z2827 63),(R Z4528 u102 102)⟩,⟨⟨Z676,Z6305,Z676,Z676⟩,(R Z2081 u100 100),(R Z3120 u122 122),(R (R Z5069 u84 84) u117 117)⟩,⟨⟨(R u90 Z899 90),(R (R Z6759 u4 4) u40 40),(R u90 Z899 90),(R u90 Z899 90)⟩,Z2348,Z3620,Z5277⟩⟩,⟨⟨⟨(R Z296 u102 102),Z5623,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u121 Z1276 121),(R (R Z7592 u28 28) u40 40),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R Z2662 u99 99) u116 116),Z4216⟩,⟨⟨(R u76 Z525 76),(R (R Z6012 u4 4) u40 40),(R u76 Z525 76),(R u76 Z525 76)⟩,(R u65 Z1694 65),(R u52 Z2885 52),(R Z4636 u117 117)⟩,⟨⟨(R u7 Z716 7),Z6408,(R u7 Z716 7),(R u7 Z716 7)⟩,Z2136,(R u126 Z3301 126),(R Z5119 u84 84)⟩,⟨⟨Z971,(R Z6818 u4 4),Z971,Z971⟩,(R u126 Z2393 126),Z3733,Z5434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5510 u93 93) u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1101,(R (R Z6878 u4 4) u44 44),Z1101,Z1101⟩,(R (R Z2478 u40 40) u64 64),Z3863⟩,⟨⟨(R u7 Z336 7),(R Z5745 u102 102),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1392 u95 95),(R (R Z7845 u40 40) u44 44),(R Z1392 u95 95),(R Z1392 u95 95)⟩,(R u52 (R u36 Z2683 36) 52),(R Z4355 u117 117)⟩,⟨⟨(R u76 Z590 76),Z6172,(R u76 Z590 76),(R u76 Z590 76)⟩,Z1897,(R u121 Z2958 121),Z4932⟩,⟨⟨(R Z783 u12 12),(R Z6560 u28 28),(R Z783 u12 12),(R Z783 u12 12)⟩,(R Z2240 u99 99),Z3425,(R Z5178 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5545 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1161 71),(R (R Z6997 u28 28) u44 44),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2503,Z4064⟩,⟨⟨(R u65 Z418 65),Z5826,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u31 Z1461 31),(R u62 Z2781 62),Z4432⟩,⟨⟨Z632,Z6248,Z632,Z632⟩,(R u71 Z2012 71),(R u57 Z3033 57),Z4989⟩,⟨⟨(R u1 Z830 1),(R (R Z6727 u4 4) u44 44),(R u1 Z830 1),(R u1 Z830 1)⟩,Z2306,Z3521,(R Z5233 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5579 u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1212,(R Z7359 u28 28),Z1212,Z1212⟩,(R (R Z2608 u116 116) u122 122),(R Z4154 u84 84)⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z5942,(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,Z1606,(R u63 Z2839 63),Z4554⟩,⟨⟨Z680,(R Z6329 u40 40),Z680,Z680⟩,(R u57 Z2089 57),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z5089 u84 84)⟩,⟨⟨(R Z913 u84 84),(R Z6768 u4 4),(R Z913 u84 84),(R Z913 u84 84)⟩,(R u62 Z2358 62),Z3651,(R Z5308 u117 117)⟩⟩,⟨⟨⟨(R u71 Z318 71),Z5630,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u90 Z1328 90),(R Z7633 u28 28),(R u90 Z1328 90),(R u90 Z1328 90)⟩,(R u52 Z2667 52),Z4232⟩,⟨⟨(R u76 Z574 76),Z6032,(R u76 Z574 76),(R u76 Z574 76)⟩,Z1758,Z2914,Z4666⟩,⟨⟨(R u7 Z723 7),Z6440,(R u7 Z723 7),(R u7 Z723 7)⟩,Z2164,(R u126 Z3305 126),(R Z5125 u84 84)⟩,⟨⟨Z1023,(R (R Z6829 u4 4) u28 28),Z1023,Z1023⟩,(R u63 Z2404 63),Z3758,Z5438⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5514 u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1108,(R Z6922 u28 28),Z1108,Z1108⟩,Z2485,Z3874⟩,⟨⟨(R u71 Z362 71),Z5761,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u90 Z1424 90),Z2722,(R Z4372 u93 93)⟩,⟨⟨(R u76 Z594 76),Z6188,(R u76 Z594 76),(R u76 Z594 76)⟩,(R (R Z1922 u102 102) u117 117),(R u121 Z2962 121),(R Z4966 u93 93)⟩,⟨⟨(R u76 Z791 76),(R Z6660 u44 44),(R u76 Z791 76),(R u76 Z791 76)⟩,(R u76 Z2272 76),Z3445,(R Z5185 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5559 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1174 71),(R Z7114 u44 44),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2507,Z4086⟩,⟨⟨(R u65 Z428 65),Z5854,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u62 Z1510 62),(R u62 Z2789 62),Z4448⟩,⟨⟨(R Z650 u93 93),(R Z6273 u40 40),(R Z650 u93 93),(R Z650 u93 93)⟩,(R u71 Z2023 71),(R u121 Z3058 121),Z5019⟩,⟨⟨(R u65 Z847 65),(R (R Z6738 u4 4) u28 28),(R u65 Z847 65),(R u65 Z847 65)⟩,(R Z2318 u61 61),Z3534,(R Z5243 u117 117)⟩⟩,⟨⟨⟨Z262,(R Z5601 u102 102),Z262,Z262⟩,⟨(R Z1229 u84 84),(R (R Z7448 u28 28) u40 40),(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R u52 (R u35 Z2619 35) 52),(R Z4172 u84 84)⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R Z5968 u4 4),(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,Z1649,(R (R Z2872 u117 117) u127 127),Z4592⟩,⟨⟨(R Z699 u94 94),Z6352,(R Z699 u94 94),(R Z699 u94 94)⟩,(R u121 Z2117 121),(R u126 Z3201 126),(R Z5099 u84 84)⟩,⟨⟨(R Z943 u3 3),(R (R Z6788 u4 4) u40 40),(R Z943 u3 3),(R Z943 u3 3)⟩,(R u62 Z2365 62),Z3672,(R Z5423 u93 93)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z5643 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R Z7648 u28 28) u44 44),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,(R u52 Z2671 52),Z4248⟩,⟨⟨(R u76 Z578 76),Z6044,(R u76 Z578 76),(R u76 Z578 76)⟩,(R Z1762 u100 100),(R Z2926 u116 116),Z4688⟩,⟨⟨(R u71 Z740 71),Z6472,(R u71 Z740 71),(R u71 Z740 71)⟩,Z2177,Z3324,(R (R Z5146 u84 84) u102 102)⟩,⟨⟨Z1047,(R (R (R Z6840 u4 4) u28 28) u34 34),Z1047,Z1047⟩,Z2428,Z3763,Z5473⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z5485,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R (R Z6858 u4 4) u34 34) u40 40),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,(R Z2450 u127 127),Z3830⟩,⟨⟨(R u71 Z328 71),(R Z5710 u102 102),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1375,(R (R (R Z7744 u28 28) u34 34) u44 44),Z1375,Z1375⟩,(R u52 (R u36 Z2676 36) 52),Z4334⟩,⟨⟨(R u76 Z583 76),(R Z6061 u28 28),(R u76 Z583 76),(R u76 Z583 76)⟩,Z1871,(R u57 Z2936 57),(R Z4716 u117 117)⟩,⟨⟨Z758,Z6512,Z758,Z758⟩,(R u35 Z2207 35),Z3382,(R Z5160 u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5519 u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1128 u94 94),Z6971,(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2493,Z3879⟩,⟨⟨(R u71 Z367 71),Z5772,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u90 Z1433 90),Z2738,(R Z4396 u93 93)⟩,⟨⟨Z599,(R Z6216 u40 40),Z599,Z599⟩,Z1977,(R u62 (R u57 Z2971 57) 62),(R Z4973 u93 93)⟩,⟨⟨(R u76 Z801 76),(R Z6685 u40 40),(R u76 Z801 76),(R u76 Z801 76)⟩,(R u76 Z2281 76),Z3471,Z5220⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z5567 u93 93),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1196,(R Z7297 u28 28),Z1196,Z1196⟩,(R u121 Z2547 121),Z4112⟩,⟨⟨Z458,(R Z5874 u4 4),Z458,Z458⟩,(R u31 Z1555 31),(R u126 Z2816 126),Z4464⟩,⟨⟨Z657,Z6296,Z657,Z657⟩,(R (R Z2078 u100 100) u102 102),(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z5060 u84 84)⟩,⟨⟨Z864,(R Z6752 u4 4),Z864,Z864⟩,Z2345,Z3613,(R Z5265 u102 102)⟩⟩,⟨⟨⟨Z287,Z5611,Z287,Z287⟩,⟨(R u121 (R u90 Z1265 90) 121),Z7577,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,Z2657,(R Z4200 u93 93)⟩,⟨⟨(R Z519 u3 3),(R Z5988 u4 4),(R Z519 u3 3),(R Z519 u3 3)⟩,(R Z1658 u94 94),(R (R Z2877 u117 117) u127 127),Z4612⟩,⟨⟨Z705,Z6392,Z705,Z705⟩,(R u121 Z2126 121),(R u63 (R u31 Z3230 31) 63),(R (R Z5110 u84 84) u93 93)⟩,⟨⟨(R Z967 u84 84),(R (R Z6813 u4 4) u40 40),(R Z967 u84 84),(R Z967 u84 84)⟩,(R u126 Z2384 126),Z3710,(R Z5429 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5499 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1082,(R (R Z6869 u4 4) u40 40),Z1082,Z1082⟩,Z2454,Z3859⟩,⟨⟨(R u71 Z332 71),(R Z5730 u102 102),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1389 u95 95),(R (R Z7765 u28 28) u44 44),(R Z1389 u95 95),(R Z1389 u95 95)⟩,(R u52 (R u36 Z2680 36) 52),Z4348⟩,⟨⟨(R u76 Z587 76),Z6100,(R u76 Z587 76),(R u76 Z587 76)⟩,Z1885,(R u121 Z2955 121),(R (R Z4917 u84 84) u117 117)⟩,⟨⟨Z774,Z6532,Z774,Z774⟩,(R Z2237 u99 99),Z3388,(R Z5172 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5537 u93 93) u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u31 (R u7 Z1146 7) 31),(R Z6988 u44 44),(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,Z2500,Z3885⟩,⟨⟨Z387,Z5805,Z387,Z387⟩,(R u31 Z1450 31),(R u62 Z2774 62),(R Z4412 u93 93)⟩,⟨⟨Z625,Z6236,Z625,Z625⟩,(R u35 (R u7 Z1995 7) 35),(R u57 Z3022 57),Z4983⟩,⟨⟨(R u1 Z817 1),Z6708,(R u1 Z817 1),(R u1 Z817 1)⟩,Z2295,Z3501,(R Z5228 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5575 u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1203,(R Z7333 u28 28),Z1203,Z1203⟩,Z2596,(R Z4140 u84 84)⟩,⟨⟨(R u90 Z472 90),Z5898,(R u90 Z472 90),(R u90 Z472 90)⟩,(R u63 (R u31 Z1568 31) 63),(R u63 Z2833 63),(R Z4532 u102 102)⟩,⟨⟨Z677,Z6308,Z677,Z677⟩,(R (R Z2082 u100 100) u102 102),(R (R Z3121 u116 116) u122 122),(R Z5070 u84 84)⟩,⟨⟨(R u90 Z907 90),(R (R Z6760 u4 4) u44 44),(R u90 Z907 90),(R u90 Z907 90)⟩,(R u62 Z2351 62),Z3644,(R Z5299 u117 117)⟩⟩,⟨⟨⟨(R Z297 u102 102),Z5625,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u121 Z1277 121),(R Z7596 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R Z2663 u99 99) u116 116),Z4220⟩,⟨⟨(R u76 Z529 76),(R (R Z6016 u4 4) u44 44),(R u76 Z529 76),(R u76 Z529 76)⟩,(R u65 Z1695 65),Z2907,Z4650⟩,⟨⟨(R u31 (R u7 Z719 7) 31),(R Z6412 u28 28),(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,(R (R Z2157 u34 34) u44 44),(R u126 Z3302 126),(R Z5121 u84 84)⟩,⟨⟨(R u52 Z974 52),(R (R Z6819 u4 4) u28 28),(R u52 Z974 52),(R u52 Z974 52)⟩,(R Z2396 u102 102),Z3735,Z5435⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5511 u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1102,Z6901,Z1102,Z1102⟩,(R (R (R Z2480 u40 40) u44 44) u64 64),Z3866⟩,⟨⟨(R u7 Z337 7),(R (R Z5747 u102 102) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,(R Z1393 u95 95),(R u52 Z2684 52),(R Z4356 u117 117)⟩,⟨⟨(R u76 Z591 76),Z6176,(R u76 Z591 76),(R u76 Z591 76)⟩,Z1908,(R u121 Z2959 121),Z4935⟩,⟨⟨(R u76 Z785 76),(R Z6568 u28 28),(R u76 Z785 76),(R u76 Z785 76)⟩,(R Z2241 u99 99),Z3427,(R Z5180 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5549 u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1165 71),(R Z7058 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2504,(R Z4068 u93 93)⟩,⟨⟨(R u65 Z421 65),Z5841,(R u65 Z421 65),(R u65 Z421 65)⟩,(R Z1472 u61 61),(R u62 Z2783 62),Z4436⟩,⟨⟨(R Z646 u93 93),Z6252,(R Z646 u93 93),(R Z646 u93 93)⟩,(R u71 Z2013 71),(R u121 Z3046 121),(R Z5007 u102 102)⟩,⟨⟨(R u65 Z840 65),(R Z6731 u4 4),(R u65 Z840 65),(R u65 Z840 65)⟩,Z2310,Z3527,(R Z5236 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5582 u93 93) u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1217,(R Z7361 u28 28),Z1217,Z1217⟩,(R Z2611 u122 122),(R Z4156 u84 84)⟩,⟨⟨(R u76 Z479 76),(R Z5956 u4 4),(R u76 Z479 76),(R u76 Z479 76)⟩,(R u31 Z1609 31),Z2848,(R Z4576 u117 117)⟩,⟨⟨Z683,(R Z6332 u40 40),Z683,Z683⟩,(R u57 Z2095 57),(R u126 Z3195 126),(R Z5094 u84 84)⟩,⟨⟨Z926,(R (R Z6774 u4 4) u40 40),Z926,Z926⟩,(R u62 Z2360 62),Z3663,(R Z5418 u93 93)⟩⟩,⟨⟨⟨(R u71 Z319 71),Z5636,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z7637,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,(R u52 Z2668 52),Z4236⟩,⟨⟨(R u76 Z575 76),Z6036,(R u76 Z575 76),(R u76 Z575 76)⟩,(R (R Z1759 u100 100) u102 102),Z2920,Z4676⟩,⟨⟨(R u31 (R u7 Z725 7) 31),Z6448,(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,Z2169,(R u126 Z3306 126),(R (R Z5143 u84 84) u102 102)⟩,⟨⟨Z1028,(R (R Z6831 u4 4) u34 34),Z1028,Z1028⟩,(R u63 Z2407 63),Z3759,(R Z5439 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5515 u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1114,(R Z6928 u44 44),Z1114,Z1114⟩,Z2487,Z3875⟩,⟨⟨(R u71 Z363 71),Z5766,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u76 Z1426 76),Z2723,(R (R Z4380 u93 93) u102 102)⟩,⟨⟨(R u76 Z595 76),Z6192,(R u76 Z595 76),(R u76 Z595 76)⟩,(R Z1923 u117 117),(R u121 Z2963 121),(R (R Z4968 u93 93) u102 102)⟩,⟨⟨(R u76 Z795 76),Z6664,(R u76 Z795 76),(R u76 Z795 76)⟩,Z2274,Z3452,(R (R Z5187 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5561 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1177 u95 95),(R (R Z7132 u28 28) u40 40),(R Z1177 u95 95),(R Z1177 u95 95)⟩,(R u57 Z2512 57),Z4092⟩,⟨⟨(R u65 Z430 65),Z5855,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u62 Z1515 62),(R u62 Z2790 62),Z4450⟩,⟨⟨(R Z651 u93 93),(R Z6276 u40 40),(R Z651 u93 93),(R Z651 u93 93)⟩,(R Z2024 u99 99),(R u121 Z3059 121),Z5034⟩,⟨⟨(R u65 Z849 65),(R (R Z6740 u4 4) u34 34),(R u65 Z849 65),(R u65 Z849 65)⟩,(R Z2319 u61 61),Z3545,Z5245⟩⟩,⟨⟨⟨Z263,(R Z5602 u102 102),Z263,Z263⟩,⟨(R Z1231 u84 84),(R (R Z7449 u28 28) u44 44),(R Z1231 u84 84),(R Z1231 u84 84)⟩,(R u52 Z2620 52),(R (R Z4176 u84 84) u117 117)⟩,⟨⟨(R u90 Z483 90),(R Z5972 u4 4),(R u90 Z483 90),(R u90 Z483 90)⟩,(R (R Z1653 u94 94) u95 95),(R (R Z2873 u117 117) u127 127),Z4594⟩,⟨⟨(R Z701 u94 94),Z6356,(R Z701 u94 94),(R Z701 u94 94)⟩,(R u121 Z2119 121),(R u126 Z3202 126),(R (R Z5102 u84 84) u93 93)⟩,⟨⟨Z958,(R Z6806 u4 4),Z958,Z958⟩,(R u62 Z2367 62),Z3675,(R Z5424 u93 93)⟩⟩,⟨⟨⟨(R u71 Z324 71),Z5645,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z7674 u44 44),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,(R u52 (R u36 Z2672 36) 52),(R Z4316 u93 93)⟩,⟨⟨(R u76 Z579 76),Z6052,(R u76 Z579 76),(R u76 Z579 76)⟩,(R Z1763 u102 102),(R Z2927 u116 116),(R Z4696 u117 117)⟩,⟨⟨(R u71 Z742 71),(R Z6476 u40 40),(R u71 Z742 71),(R u71 Z742 71)⟩,(R Z2185 u122 122),Z3326,(R Z5150 u84 84)⟩,⟨⟨Z1049,(R (R (R Z6843 u4 4) u28 28) u40 40),Z1049,Z1049⟩,Z2432,Z3778,(R Z5477 u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16957 ok16957)
