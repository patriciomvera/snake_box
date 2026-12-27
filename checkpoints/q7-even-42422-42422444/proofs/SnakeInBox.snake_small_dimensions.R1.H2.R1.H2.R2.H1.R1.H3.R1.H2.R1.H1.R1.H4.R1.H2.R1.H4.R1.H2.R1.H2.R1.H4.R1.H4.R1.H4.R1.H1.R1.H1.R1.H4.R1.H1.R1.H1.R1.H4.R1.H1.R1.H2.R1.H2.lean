import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s16570 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8855392017465150701620) (lf 155653) (lf 155653)) (node (lf 532539) (lf 82465788182536) (lf 532539) (lf 532539)) (lf 16040911075) (lf 125351036682247)) (node (node (lf 1695883) (lf 1026926274868150330) (lf 1695883) (lf 1695883)) (node (lf 1035941177349128326) (lf 675621313334919188) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 16175186156) (lf 774702704563159064)) (node (node (lf 14563877013) (lf 1080990361923141718) (lf 14563877013) (lf 14563877013)) (node (lf 62128917192781) (lf 891806190077001770) (lf 62128917192781) (lf 62128917192781)) (lf 3318163) (lf 1144013269854748700)) (node (node (lf 3288703013) (lf 138003608223782) (lf 3288703013) (lf 3288703013)) (lf 136354006204568) (lf 3342687) (lf 8486313016404165951532))) (node (node (node (lf 1597579) (lf 864791188308705334) (lf 1597579) (lf 1597579)) (node (lf 69823216705591) (lf 108856349081608) (lf 69823216705591) (lf 69823216705591)) (lf 1630361895557480490) (lf 128651921014842)) (node (node (lf 1812127763) (lf 1144034160575987770) (lf 1812127763) (lf 1812127763)) (node (lf 58829979623499) (lf 891794095449096212) (lf 58829979623499) (lf 58829979623499)) (lf 2056371) (lf 9371765728147973521432)) (node (node (lf 6375858207) (lf 16844619784) (lf 6375858207) (lf 6375858207)) (node (lf 48933972254741) (lf 972881979022901310) (lf 48933972254741) (lf 48933972254741)) (lf 3211535) (lf 126450682773532)) (node (node (lf 7449468971) (lf 1130511271360757822) (lf 7449468971) (lf 7449468971)) (lf 53332690034775) (lf 3342703) (lf 1144008871808286764))) (node (node (node (lf 1105927) (lf 9150449851752004452406) (lf 1105927) (lf 1105927)) (node (lf 13356277955) (lf 972881979022753800) (lf 13356277955) (lf 13356277955)) (lf 15906676941) (lf 131950455947350)) (node (node (lf 46732801187861) (lf 8412670166292385923136) (lf 46732801187861) (lf 46732801187861)) (node (lf 1495239061920055308) (lf 7010528442413815775254) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 7986798679) (lf 8634031073187070640152)) (node (node (lf 124256760709283) (lf 137998641709076) (lf 124256760709283) (lf 124256760709283)) (node (lf 52232775720983) (lf 999917870841004112) (lf 52232775720983) (lf 52232775720983)) (lf 3162407) (lf 1026932871938015260)) (node (node (lf 3959873587) (lf 1130534361642156102) (lf 3959873587) (lf 3959873587)) (lf 1585320401457315920) (lf 3416479) (lf 9150620983040286703660))) (node (node (node (lf 1400971) (lf 9371927874227233570870) (lf 1400971) (lf 1400971)) (node (lf 125908377247941) (lf 130849266335752) (lf 125908377247941) (lf 125908377247941)) (lf 140203773485263) (lf 1117024658043895920)) (node (node (lf 84023517438318590189256710) (lf 9371999937318829768768) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 5302214727) (lf 108857020432420) (lf 5302214727) (lf 5302214727)) (lf 1941725) (lf 1026915279751708700)) (node (node (lf 90067113590792198824411146) (lf 1130525562596212762) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 53332287348761) (lf 3227975) (lf 1080983764853276700)) (node (node (lf 1581239) (lf 891789696731021320) (lf 1581239) (lf 1581239)) (lf 15504007331) (lf 819738704125280280) (lf 1053941275965210676)))) (node (node (node (node (lf 286739) (lf 8265123228703135580212) (lf 286739) (lf 286739)) (node (lf 532533) (lf 82468740972552) (lf 532533) (lf 532533)) (lf 16577781959) (lf 819749699241558060)) (node (node (lf 927837190414745734) (lf 1116998268757737530) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 5973270597) (lf 891794094777745428) (lf 5973270597) (lf 5973270597)) (lf 811059) (lf 810731499703140376)) (node (node (lf 50031738724379) (lf 8634112174264247173210) (lf 50031738724379) (lf 50031738724379)) (node (lf 101553901350691461298487312) (lf 108857020432432) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3514795) (lf 1026920777309929500)) (node (node (lf 11611226252) (lf 1130511270018580522) (lf 11611226252) (lf 11611226252)) (lf 52232909840411) (lf 3391845) (lf 7084369473998944649260))) (node (node (node (lf 7158066364012550996100) (lf 1026920777309962294) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 140200686117047) (lf 882798990016725000) (lf 140200686117047) (lf 140200686117047)) (lf 131407411962059) (lf 981890277923356679)) (node (node (lf 5570256915) (lf 1144040757645852730) (lf 5570256915) (lf 5570256915)) (node (lf 129206375243971) (lf 972858889278717972) (lf 129206375243971) (lf 129206375243971)) (lf 9224480056518695862450) (lf 1053925882802421784)) (node (node (lf 15033630864) (lf 138001460477960) (lf 15033630864) (lf 15033630864)) (node (lf 1531272257522401300) (lf 8191246189211708604484) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3326223) (lf 139646432919580)) (node (node (lf 12819226795) (lf 1130525565012131902) (lf 12819226795) (lf 12819226795)) (lf 105784551419033653416149022) (lf 3359091) (lf 954857684774584364))) (node (node (node (lf 581639) (lf 8412670160794827784246) (lf 581639) (lf 581639)) (node (lf 14161600707) (lf 972885277557686280) (lf 14161600707) (lf 14161600707)) (lf 62129856929895) (lf 1026943869403299936)) (node (node (lf 117110136283269) (lf 9371900858127027437632) (lf 117110136283269) (lf 117110136283269)) (node (lf 130305886871693) (lf 7305766419586253045782) (lf 130305886871693) (lf 130305886871693)) (lf 1144050661371723958) (lf 1080947480969527320)) (node (node (lf 10773132750418740527108) (lf 1130512368188047382) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 65427317907479) (lf 3326247) (lf 981901273039798300)) (node (node (lf 1482805) (lf 134704670638160) (lf 1482805) (lf 1482805)) (lf 123709958095064) (lf 3441023) (lf 9150666019036560490540))) (node (node (node (lf 81000834017446539126980612) (lf 8855464076158700388406) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1026937276964839618) (lf 666609716033650700) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 9372026984762366017742) (lf 810731499300290584)) (node (node (lf 819738705199775878) (lf 1117004865827684428) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 7449731143) (lf 108856349163558) (lf 7449731143) (lf 7449731143)) (lf 1720444884563640414) (lf 98959939239964)) (node (node (lf 129204227498147) (lf 138001997414436) (lf 129204227498147) (lf 129204227498147)) (lf 6510288981) (lf 3490121) (lf 1144039658134208540)) (node (node (lf 2039991) (lf 999876089398525960) (lf 2039991) (lf 2039991)) (lf 195719848542244) (lf 954846692946640920) (lf 864790090273521716)))) (node (node (node (node (lf 1106053) (lf 8412724202890844700724) (lf 1106053) (lf 1106053)) (node (lf 434205) (lf 972862187813158920) (lf 434205) (lf 434205)) (lf 1974501) (lf 1116987274916986924)) (node (node (lf 5435957261) (lf 1117004865827602490) (lf 5435957261) (lf 5435957261)) (node (lf 5973270537) (lf 81369229557780) (lf 5973270537) (lf 5973270537)) (lf 2007251) (lf 8486313005409049673752)) (node (node (lf 14631002250) (lf 9371999951612480929882) (lf 14631002250) (lf 14631002250)) (node (lf 6107619411) (lf 122052099571760) (lf 6107619411) (lf 6107619411)) (lf 3211529) (lf 1144014369366392860)) (node (node (lf 15839109260) (lf 1130525563669954602) (lf 15839109260) (lf 15839109260)) (lf 9224362949183415074970) (lf 3408231) (lf 864785690750566444))) (node (node (node (lf 4630585349) (lf 7527136373262611120182) (lf 4630585349) (lf 4630585349)) (node (lf 139650863194286) (lf 108856349163528) (lf 139650863194286) (lf 139650863194286)) (lf 9224444022773874507946) (lf 1008918475777507404)) (node (node (lf 10403111059) (lf 1117024657037197370) (lf 10403111059) (lf 10403111059)) (node (lf 8634058124478226456714) (lf 891795194289356822) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 2023543) (lf 8486367048604578218008)) (node (node (lf 1335331) (lf 16442327048) (lf 1335331) (lf 1335331)) (node (lf 121510599237829) (lf 909835981749305414) (lf 121510599237829) (lf 121510599237829)) (lf 3277079) (lf 1008911876090232860)) (node (node (lf 62125695672337) (lf 138001863278660) (lf 62125695672337) (lf 62125695672337)) (lf 140202833862863) (lf 3408249) (lf 1053936877918928940))) (node (node (node (lf 1677860873) (lf 9371900852629469298742) (lf 1677860873) (lf 1677860873)) (node (lf 6778560579) (lf 108857020432392) (lf 6778560579) (lf 6778560579)) (lf 61030076833839) (lf 1080989263955099748)) (node (node (lf 7822230218758660702340) (lf 1053947873035206720) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1062970472097464460) (lf 7969885235038023893014) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 206716307161176) (lf 9150666008041444212760)) (node (node (lf 56628540137507) (lf 137999044345882) (lf 56628540137507) (lf 56628540137507)) (lf 103367511405016791359471638) (lf 3244337) (lf 1080980466318344220)) (node (node (lf 1499191) (lf 1130534363252768862) (lf 1499191) (lf 1499191)) (lf 7181492323) (lf 9060401163) (lf 8486322028001467220020))) (node (node (node (lf 918813498284261508) (lf 9150666024534118629430) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1026937276964839556) (lf 7305586270103599759372) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 9372026984762097385646) (lf 83568655302680)) (node (node (lf 48929945346069) (lf 1008922871206690900) (lf 48929945346069) (lf 48929945346069)) (node (lf 16040714443) (lf 909835981346619430) (lf 16040714443) (lf 16040714443)) (lf 1148555360443678942) (lf 98961818288156)) (node (node (lf 1053936882281627786) (lf 138000118136870) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 66526426865689) (lf 3178833) (lf 1144040757645852700)) (node (node (lf 1581209) (lf 81367081844744) (lf 1581209) (lf 1581209)) (lf 1099008066820260036) (lf 1035911486239457304) (lf 8412634130898297126964)))) (node (node (node (node (lf 1597573) (lf 8855464075059188760628) (lf 1597573) (lf 1597573)) (node (lf 35738356244511) (lf 118753161674760) (lf 35738356244511) (lf 35738356244511)) (lf 61030076604459) (lf 954863182198259723)) (node (node (lf 1187981) (lf 131948912230458) (lf 1187981) (lf 1187981)) (node (lf 5973352457) (lf 855765298430066708) (lf 5973352457) (lf 5973352457)) (lf 2023635) (lf 7822239225953552613400)) (node (node (lf 4228112411) (lf 134700106678280) (lf 4228112411) (lf 4228112411)) (node (lf 14295916739) (lf 7969876249829001691198) (lf 14295916739) (lf 14295916739)) (lf 3195149) (lf 5771837468)) (node (node (lf 4228259887) (lf 138002265882672) (lf 4228259887) (lf 4228259887)) (lf 15101305045) (lf 3441003) (lf 1035922479140782124))) (node (node (node (lf 4630814725) (lf 8412580088802280210486) (lf 4630814725) (lf 4630814725)) (node (lf 4362592305) (lf 122052099309576) (lf 4362592305) (lf 4362592305)) (lf 15906726061) (lf 1117009264881107028)) (node (node (lf 29139004465171) (lf 8412634137495366893632) (lf 29139004465171) (lf 29139004465171)) (node (lf 44535388921925) (lf 891795194289373206) (lf 44535388921925) (lf 44535388921925)) (lf 8121147447) (lf 9150503878454858579992)) (node (node (lf 3422871587) (lf 138003608223752) (lf 3422871587) (lf 3422871587)) (node (lf 9003002018649834406084) (lf 999907975236288582) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3195163) (lf 1080969471201902620)) (node (node (lf 11216124835161333678096) (lf 134703462613062) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 139652943790286) (lf 3506553) (lf 9371927868729675431980))) (node (node (node (lf 352267) (lf 1053942375477067830) (lf 352267) (lf 352267)) (node (lf 55531042086981) (lf 111056043720712) (lf 55531042086981) (lf 55531042086981)) (lf 132507192090831) (lf 1117021359777448042)) (node (node (lf 30238650343447) (lf 8486529200181396406336) (lf 30238650343447) (lf 30238650343447)) (node (lf 5436465227) (lf 891806189405683748) (lf 5436465227) (lf 5436465227)) (lf 2056427) (lf 864785690750451740)) (node (node (lf 10847144912193109417990) (lf 1130507970409906202) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 5973401685) (lf 3522871) (lf 128649974693916)) (node (node (lf 11437512780695877238806) (lf 76968364179464) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 15369789635) (lf 136348502523915) (lf 98961818337332))) (node (node (node (lf 1187975) (lf 954868679756480570) (lf 1187975) (lf 1187975)) (node (lf 6912860231) (lf 891789697402585100) (lf 6912860231) (lf 6912860231)) (lf 202317723713616) (lf 1080947480969052184)) (node (node (lf 1261056275853262856) (lf 9150593983432754987092) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 1071978770998051014) (lf 118753162035238) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 3162371) (lf 1035926877187244060)) (node (node (lf 3288703019) (lf 138001997414438) (lf 3288703019) (lf 3288703019)) (lf 8120901657) (lf 3490133) (lf 810742494819418156)) (node (node (lf 1116998272919437464) (lf 81369229328392) (lf 1116998272919437464) (lf 1116998272919437464)) (lf 65427854647335) (lf 3892543495) (lf 8043735278220454035508))))) (node (node (node (node (node (lf 286725) (lf 9150539922645040398388) (lf 286725) (lf 286725)) (node (lf 483381) (lf 82466593488904) (lf 483381) (lf 483381)) (lf 15504007367) (lf 125351036682251)) (node (node (lf 1433735) (lf 1035933474257109050) (lf 1433735) (lf 1433735)) (node (lf 126457193447558) (lf 891794094777729044) (lf 126457193447558) (lf 126457193447558)) (lf 974947) (lf 8043555118842196099096)) (node (node (lf 14563877013) (lf 1117021358502264918) (lf 14563877013) (lf 14563877013)) (node (lf 62127843418129) (lf 891817184522125360) (lf 62127843418129) (lf 62127843418129)) (lf 3350935) (lf 100059450884124)) (node (node (lf 26941055082509) (lf 138004682096678) (lf 26941055082509) (lf 26941055082509)) (lf 136354476007576) (lf 3440993) (lf 8855247897879028072492))) (node (node (node (lf 1335443) (lf 954863182198292534) (lf 1335443) (lf 1335443)) (node (lf 69823216705567) (lf 5369020424) (lf 69823216705567) (lf 69823216705567)) (lf 131407546245323) (lf 128652189450298)) (node (node (lf 3422740499) (lf 1144039658134208570) (lf 3422740499) (lf 3422740499)) (node (lf 58829979607107) (lf 7969885233938512265236) (lf 58829979607107) (lf 58829979607107)) (lf 1859795) (lf 864774695634288664)) (node (node (lf 15101075609) (lf 16844636168) (lf 15101075609) (lf 15101075609)) (node (lf 1531272257522516036) (lf 7453376426261984362564) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3244303) (lf 128649974464540)) (node (node (lf 4228243495) (lf 1130512370872401982) (lf 4228243495) (lf 4228243495)) (lf 69825498701915) (lf 3375473) (lf 8412580083304722071596))) (node (node (node (lf 73735) (lf 8855355989767643299894) (lf 73735) (lf 73735)) (node (lf 13624713411) (lf 891820483057057800) (lf 13624713411) (lf 13624713411)) (lf 15906676909) (lf 131950724382806)) (node (node (lf 83418980732527781374738436) (lf 8486457142587358347328) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 121509793849541) (lf 891795194289455126) (lf 121509793849541) (lf 121509793849541)) (lf 7986667575) (lf 8855392002071987912728)) (node (node (lf 55528357404707) (lf 1103489670777962516) (lf 55528357404707) (lf 55528357404707)) (node (lf 48934106488855) (lf 1071975465952673872) (lf 48934106488855) (lf 48934106488855)) (lf 3211559) (lf 1035940071326973980)) (node (node (lf 12148170915) (lf 138002265931850) (lf 12148170915) (lf 12148170915)) (lf 193520556769360) (lf 3359103) (lf 9371981911925203976236))) (node (node (node (lf 1663115) (lf 8855446061760190873654) (lf 1663115) (lf 1663115)) (node (lf 117111747289221) (lf 999917870841004040) (lf 117111747289221) (lf 117111747289221)) (lf 140203773485231) (lf 1117024658312331376)) (node (node (lf 84023517546408279781031942) (lf 9150666030031676768320) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 6375989323) (lf 972886377069330468) (lf 6375989323) (lf 6375989323)) (lf 137455329968348) (lf 1035922479140667420)) (node (node (lf 90068884478223274941366282) (lf 1130534358689366042) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 8120901719) (lf 3293511) (lf 1035953265466703900)) (node (node (lf 12953510041) (lf 909804095508938760) (lf 12953510041) (lf 12953510041)) (lf 15772442819) (lf 83571943882776) (lf 1080962874132086836)))) (node (node (node (node (lf 548883) (lf 8412697181293080428596) (lf 548883) (lf 548883)) (node (lf 532525) (lf 972859988789870600) (lf 532525) (lf 532525)) (lf 1108016365720846534) (lf 94567060389932)) (node (node (lf 1187857) (lf 1144019866924613690) (lf 1187857) (lf 1187857)) (node (lf 4765294601) (lf 81369229475860) (lf 4765294601) (lf 4765294601)) (lf 679987) (lf 7527082313574408159256)) (node (node (lf 85231410240267290920763402) (lf 8855473103149164445786) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1728595) (lf 972886377069330480) (lf 1728595) (lf 1728595)) (lf 3547567) (lf 1035927976698888220)) (node (node (lf 15839109290) (lf 1130512369530224682) (lf 15839109290) (lf 15839109290)) (lf 9224371956933029675210) (lf 3457381) (lf 7822239236948668891180))) (node (node (node (lf 872488965) (lf 1053942375476838454) (lf 872488965) (lf 872488965)) (node (lf 140200686117039) (lf 891806189405683720) (lf 140200686117039) (lf 140200686117039)) (lf 9224444023324234498250) (lf 1053947873035026443)) (node (node (lf 10134659219) (lf 1080992560946430010) (lf 10134659219) (lf 10134659219)) (node (lf 129207314784459) (lf 999880487445594132) (lf 129207314784459) (lf 129207314784459)) (lf 2007269) (lf 1143997876692008984)) (node (node (lf 15033958552) (lf 134703462531080) (lf 15033958552) (lf 15033958552)) (node (lf 119311307530437) (lf 8781541999571487998020) (lf 119311307530437) (lf 119311307530437)) (lf 3178773) (lf 918839882200645660)) (node (node (lf 16040452267) (lf 1130534361105285182) (lf 16040452267) (lf 16040452267)) (lf 105785658228184424664121374) (lf 3391859) (lf 8265096202707324796972))) (node (node (node (lf 1237127) (lf 8486457137089800208438) (lf 1237127) (lf 1237127)) (node (lf 15235342531) (lf 999906875724562440) (lf 15235342531) (lf 15235342531)) (lf 69826572574827) (lf 1035951068658057312)) (node (node (lf 810731505810817156) (lf 981890277923536960) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 121509793800333) (lf 7305793441184017317910) (lf 121509793800333) (lf 121509793800333)) (lf 2039929) (lf 1116976278525362200)) (node (node (lf 10773348927599370608674) (lf 1130514567211335702) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 65426780905495) (lf 3195179) (lf 1008922871206674460)) (node (node (lf 3557187621) (lf 138003608223824) (lf 3557187621) (lf 3557187621)) (lf 6913040483) (lf 83571943604235) (lf 9372062976718496792620))) (node (node (node (lf 112711552868493) (lf 9371972910223507357750) (lf 112711552868493) (lf 112711552868493)) (node (lf 954875284410613892) (lf 675616912335618060) (lf 954875284410613892) (lf 954875284410613892)) (lf 9372026984762366017710) (lf 83566776254488)) (node (node (lf 100065759912070) (lf 9371927886321861476428) (lf 100065759912070) (lf 100065759912070)) (node (lf 7449862223) (lf 891817184522125350) (lf 7449862223) (lf 7449862223)) (lf 1720444884563640382) (lf 864790088797028380)) (node (node (lf 783720904639398026) (lf 138002265882660) (lf 783720904639398026) (lf 783720904639398026)) (lf 66526963769429) (lf 3195211) (lf 1053968763756265500)) (node (node (lf 1581237) (lf 675621309442588680) (lf 1581237) (lf 1581237)) (lf 1603336999258325028) (lf 83571944112152) (lf 918833285802065972)))) (node (node (node (node (lf 1138821) (lf 8486511179185817124916) (lf 1138821) (lf 1138821)) (node (lf 368669) (lf 93461307228168) (lf 368669) (lf 368669)) (lf 2040037) (lf 98965375107124)) (node (node (lf 3288473609) (lf 1053958868151468090) (lf 3288473609) (lf 3288473609)) (node (lf 5973352517) (lf 972858889278455828) (lf 5973352517) (lf 5973352517)) (lf 2007219) (lf 8855247886883911794712)) (node (node (lf 119857170497674) (lf 9372026973210245202010) (lf 119857170497674) (lf 119857170497674)) (node (lf 5839151171) (lf 1071975465952673840) (lf 5839151171) (lf 5839151171)) (lf 3227913) (lf 105557411708956)) (node (node (lf 1433647) (lf 1130534359763107882) (lf 1433647) (lf 1433647)) (lf 15101305051) (lf 3424615) (lf 954857684640153644))) (node (node (node (lf 1409392645) (lf 7822284278442500816950) (lf 1409392645) (lf 1409392645)) (node (lf 1144019871287656622) (lf 111055640854536) (lf 1144019871287656622) (lf 1144019871287656622)) (lf 16175177963) (lf 1035940073541779532)) (node (node (lf 12013756563) (lf 1144046255204073530) (lf 12013756563) (lf 12013756563)) (node (lf 8634058123378647646346) (lf 82468741087254) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 8523817079) (lf 8633941001194523066392)) (node (node (lf 2617548835) (lf 16844980232) (lf 2617548835) (lf 2617548835)) (node (lf 121510599237781) (lf 7969903275824812474438) (lf 121510599237781) (lf 121510599237781)) (lf 3293463) (lf 1026926274868150300)) (node (node (lf 11215908654132681342992) (lf 1130525565414785092) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 123160269373646) (lf 3424633) (lf 1116987273641639980))) (node (node (node (lf 9739988966106397196292) (lf 981884780365398070) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 5704884293) (lf 972886377069330440) (lf 5704884293) (lf 5704884293)) (lf 110620845065368920025317422) (lf 1117018060974129252)) (node (node (lf 954862087250813060) (lf 1080969471202082880) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 8707854107422429315212) (lf 8191246163922941165590) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 25233924184) (lf 9372062965723380514840)) (node (node (lf 56628540203047) (lf 137999044362266) (lf 56628540203047) (lf 56628540203047)) (lf 103367511432038939215052822) (lf 3309873) (lf 1117009263874179100)) (node (node (lf 30239992635415) (lf 666609712007053320) (lf 30239992635415) (lf 30239992635415)) (lf 6913024067) (lf 123154362793995) (lf 864790088797077556))) (node (node (node (lf 7527046280383705464964) (lf 9372026953419035902006) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1630279) (lf 675616915288408076) (lf 1630279) (lf 1630279)) (lf 9372022478413690945710) (lf 1026904284635299864)) (node (node (lf 48929945346057) (lf 1053958868151484500) (lf 48929945346057) (lf 48929945346057)) (node (lf 14966972615) (lf 108857020432422) (lf 14966972615) (lf 14966972615)) (lf 1148555360443678910) (lf 981883680853491740)) (node (node (lf 1053937981793255562) (lf 16844718118) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 8120967257) (lf 3342673) (lf 1080992560946429980)) (node (node (lf 2040001) (lf 882786895388639240) (lf 2040001) (lf 2040001)) (lf 1892455) (lf 1053925884748972056) (lf 8486421107193269551156)))) (node (node (node (node (lf 1204359) (lf 9371972909123995729972) (lf 1204359) (lf 1204359)) (node (lf 69823350956091) (lf 93461307244552) (lf 69823350956091) (lf 69823350956091)) (lf 58830516477995) (lf 1008906381149601846)) (node (node (lf 1204243) (lf 1035947767908483130) (lf 1204243) (lf 1204243)) (node (lf 1477229061658427460) (lf 7305793440084505690132) (lf 1477229061658427460) (lf 1477229061658427460)) (lf 2023603) (lf 8412535036313332006936)) (node (node (lf 6375596059) (lf 137998641561608) (lf 6375596059) (lf 6375596059)) (node (lf 14295916691) (lf 8781532989073698357310) (lf 14295916691) (lf 14295916691)) (lf 3244301) (lf 119852807700508)) (node (node (lf 7449485359) (lf 16844980272) (lf 7449485359) (lf 7449485359)) (lf 15101305037) (lf 3457387) (lf 1053936877918699564))) (node (node (node (lf 10000375941) (lf 8486367065097252634678) (lf 10000375941) (lf 10000375941)) (node (lf 1581247) (lf 882809985133166600) (lf 1581247) (lf 1581247)) (lf 16175177957) (lf 119855827861590)) (node (node (lf 29139004497941) (lf 8633995066380284166208) (lf 29139004497941) (lf 29139004497941)) (node (lf 44535388921869) (lf 82468741103638) (lf 44535388921869) (lf 44535388921869)) (lf 8523800679) (lf 954846689658306584)) (node (node (lf 6644097059) (lf 138004682096648) (lf 6644097059) (lf 6644097059)) (node (lf 9003002018649834406036) (lf 1071965570347958342) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3178789) (lf 1116998268757737500)) (node (node (lf 1466419) (lf 138001997496390) (lf 1466419) (lf 1466419)) (lf 1843297) (lf 3539321) (lf 9150593961442522431532))) (node (node (node (lf 614411) (lf 1080963973643943990) (lf 614411) (lf 614411)) (node (lf 117111747289283) (lf 972888576092618760) (lf 117111747289283) (lf 117111747289283)) (lf 132507192090799) (lf 1144042957273284714)) (node (node (lf 47830836387863) (lf 8634103152771341254720) (lf 47830836387863) (lf 47830836387863)) (node (lf 5436465223) (lf 891817184522125348) (lf 5436465223) (lf 5436465223)) (lf 2056411) (lf 918828887084204060)) (node (node (lf 88859811120685952352403462) (lf 1130512368456482842) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 66526426882133) (lf 3277119) (lf 131948912230428)) (node (node (lf 12819292311) (lf 765688905285599240) (lf 12819292311) (lf 12819292311)) (lf 15369789603) (lf 83571943637016) (lf 981883680853540916))) (node (node (node (lf 1433745) (lf 105558888153146) (lf 1433745) (lf 1433745)) (node (lf 6912925767) (lf 7969885229540465754124) (lf 6912925767) (lf 6912925767)) (lf 202317723713584) (lf 1116976278524887064)) (node (node (lf 1261056275853246472) (lf 9150611997831264501844) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 5436465229) (lf 122052099571750) (lf 5436465229) (lf 5436465229)) (lf 3187075) (lf 1053941275965161500)) (node (node (lf 26941055131661) (lf 138002265882662) (lf 26941055131661) (lf 26941055131661)) (lf 136904298930389) (lf 3359063) (lf 7527082324569524437036)) (node (node (lf 4228341787) (lf 972858889278226440) (lf 4228341787) (lf 4228341787)) (lf 13208400242012121219142) (lf 3892543499) (lf 8265096207105371308084))))) (node (node (node (node (node (lf 286731) (lf 1008905279020646452) (lf 286731) (lf 286731)) (node (lf 483373) (lf 882787994900283400) (lf 483373) (lf 483373)) (lf 16577847527) (lf 136348502523932)) (node (node (lf 1695879) (lf 1053947873035026490) (lf 1695879) (lf 1695879)) (node (lf 1035941177349128326) (lf 81369229459476) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 974931) (lf 8633850929201975492632)) (node (node (lf 1777817) (lf 1117024657037197398) (lf 1777817) (lf 1777817)) (node (lf 7584096337) (lf 891820483057057840) (lf 7584096337) (lf 7584096337)) (lf 3449251) (lf 864791188308672540)) (node (node (lf 3288702989) (lf 138000118186026) (lf 3288702989) (lf 3288702989)) (lf 1117015867454554264) (lf 3490145) (lf 9371756731943835041836))) (node (node (node (lf 1597587) (lf 100061329965110) (lf 1597587) (lf 1597587)) (node (lf 96114251527134608856825886) (lf 118753161691144) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 131407546245291) (lf 136348770959418)) (node (node (lf 5570224147) (lf 1053968763756265530) (lf 5570224147) (lf 5570224147)) (node (lf 99739700883462732043010058) (lf 8191246162823429537812) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1859763) (lf 954846689523875864)) (node (node (lf 15101075601) (lf 138000118136840) (lf 15101075601) (lf 15101075601)) (node (lf 1531272257522515988) (lf 891820483728162884) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3260687) (lf 131948912001052)) (node (node (lf 7449468967) (lf 1130514569895690302) (lf 7449468967) (lf 7449468967)) (lf 69825498701911) (lf 3457393) (lf 8855301941074556616748))) (node (node (node (lf 188423) (lf 9150503894947532996662) (lf 188423) (lf 188423)) (node (lf 14161584323) (lf 909834881834975240) (lf 14161584323) (lf 14161584323)) (lf 15906480301) (lf 136348502523990)) (node (node (lf 117110136283283) (lf 8634031095177303195712) (lf 117110136283283) (lf 117110136283283)) (node (lf 130305886871749) (lf 82468741185558) (lf 130305886871749) (lf 130305886871749)) (lf 17114783975) (lf 9150539907251877609496)) (node (node (lf 55528894341157) (lf 1130512368053829652) (lf 55528894341157) (lf 55528894341157)) (lf 52232641470487) (lf 3227943) (lf 1053954470104891420)) (node (node (lf 12148170899) (lf 1130525565817438282) (lf 12148170899) (lf 12148170899)) (lf 15101321433) (lf 3383707) (lf 9150638997438796218412))) (node (node (node (lf 1155085) (lf 8486529194683838267446) (lf 1155085) (lf 1155085)) (node (lf 125907840311429) (lf 1071975465952673800) (lf 125907840311429) (lf 125907840311429)) (lf 140203773452495) (lf 1144050654123114616)) (node (node (lf 819738705199775878) (lf 9372062987713613070400) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 7449731147) (lf 118753162035236) (lf 7449731147) (lf 7449731147)) (lf 2089087) (lf 1053936877918584860)) (node (node (lf 90068884532267570048622602) (lf 16844636196) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 5973401625) (lf 3342663) (lf 1053967664244621340)) (node (node (lf 16711688375) (lf 76971182751752) (lf 16711688375) (lf 16711688375)) (lf 1876069) (lf 864774700399067160) (lf 1116991671687921716)))) (node (node (node (node (lf 548899) (lf 8486484157588052852788) (lf 548899) (lf 548899)) (node (lf 532509) (lf 891797393312530440) (lf 532509) (lf 532509)) (lf 1892581) (lf 1053936880133685292)) (node (node (lf 1140957193) (lf 981896874993221690) (lf 1140957193) (lf 1140957193)) (node (lf 5973352519) (lf 972858889278373908) (lf 5973352519) (lf 5973352519)) (lf 1666396739890462770) (lf 7822230218754297856024)) (node (node (lf 85232590957989897410068490) (lf 9371981937213971415130) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5839167571) (lf 999907975236206640) (lf 5839167571) (lf 5839167571)) (lf 3383707) (lf 1053942375476805660)) (node (node (lf 129753983303820) (lf 1130514568553513002) (lf 129753983303820) (lf 129753983303820)) (lf 9224371956933029675162) (lf 3506533) (lf 8412535047308448284716))) (node (node (node (lf 1409359877) (lf 1080963973643714614) (lf 1409359877) (lf 1409359877)) (node (lf 105565935550638) (lf 93463857414152) (lf 105565935550638) (lf 105565935550638)) (lf 9224444023324234498218) (lf 1053947875249963072)) (node (node (lf 10403094675) (lf 1117021358502264890) (lf 10403094675) (lf 10403094675)) (node (lf 8043708269824413548682) (lf 765694402843934742) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2007253) (lf 7822284261949826400280)) (node (node (lf 15033958544) (lf 138001997414408) (lf 15033958544) (lf 15033958544)) (node (lf 119311307530389) (lf 972885277557784644) (lf 119311307530389) (lf 119311307530389)) (lf 3162391) (lf 954868679756480540)) (node (node (lf 16040583343) (lf 1103490773510832196) (lf 16040583343) (lf 16040583343)) (lf 105785658228184424395685918) (lf 3252619) (lf 8486457131592242069548))) (node (node (node (lf 1630343) (lf 8634031089679745056822) (lf 1630343) (lf 1630343)) (node (lf 15235375299) (lf 1071964470836232200) (lf 15235375299) (lf 15235375299)) (lf 69826572574823) (lf 1080987064931844192)) (node (node (lf 954846693886673028) (lf 1026926274868330560) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 130305886822541) (lf 882787995705966614) (lf 130305886822541) (lf 130305886822541)) (lf 206716307161176) (lf 8634112137980363456536)) (node (node (lf 10773348923200854310916) (lf 1130525562327777302) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 103367511432038939215151174) (lf 3178801) (lf 1026937269984591900)) (node (node (lf 12148170901) (lf 138004682096720) (lf 12148170901) (lf 12148170901)) (lf 7181475939) (lf 100064618266635) (lf 819754092120686644))) (node (node (node (lf 112711552835717) (lf 9371981917422762115126) (lf 112711552835717) (lf 112711552835717)) (node (lf 1026932878448541828) (lf 6272568601973985820684) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 8855513644349823500462) (lf 864774695634042904)) (node (node (lf 1253401) (lf 9150611993433217990732) (lf 1253401) (lf 1253401)) (node (lf 13893198023) (lf 891820483057057830) (lf 13893198023) (lf 13893198023)) (lf 1720444884026638398) (lf 918833285130780700)) (node (node (lf 8633859947400709554314) (lf 16844980260) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 8120901717) (lf 3391821) (lf 1080990361923141660)) (node (node (lf 1482905) (lf 81366276538376) (lf 1482905) (lf 1482905)) (lf 15369789637) (lf 1008889888475185176) (lf 8043699249423435006004)))) (node (node (node (node (lf 1204357) (lf 9150593965840568942644) (lf 1204357) (lf 1204357)) (node (lf 1564735) (lf 107756703219720) (lf 1564735) (lf 1564735)) (lf 136355549855972) (lf 1116991672695062580)) (node (node (lf 5435957257) (lf 1144030862041055290) (lf 5435957257) (lf 5435957257)) (node (lf 5436383241) (lf 7231979442191768993812) (lf 5436383241) (lf 5436383241)) (lf 2056439) (lf 819738698957897752)) (node (node (lf 15944730714125) (lf 9372026979807314968678) (lf 15944730714125) (lf 15944730714125)) (node (lf 5839151123) (lf 7305793463174249873470) (lf 5839151123) (lf 5839151123)) (lf 3293449) (lf 112155286781980)) (node (node (lf 3288719403) (lf 138001460478000) (lf 3288719403) (lf 3288719403)) (lf 14832853205) (lf 3457383) (lf 94563771826220))) (node (node (node (lf 2483134469) (lf 864791189785149494) (lf 2483134469) (lf 2483134469)) (node (lf 139650796011694) (lf 5369102344) (lf 139650796011694) (lf 139650796011694)) (lf 15906726117) (lf 1080976069815566412)) (node (node (lf 14161240211) (lf 1144050653250650170) (lf 14161240211) (lf 14161240211)) (node (lf 8634058124478159274122) (lf 972859988789985302) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 8121147495) (lf 9150449835259330035736)) (node (node (lf 2885984291) (lf 134704670638088) (lf 2885984291) (lf 2885984291)) (node (lf 119311307415701) (lf 8191264204709729747014) (lf 119311307415701) (lf 119311307415701)) (lf 3424537) (lf 1035933474257109020)) (node (node (lf 11216124826914795126800) (lf 1130534361507938372) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 1144037465621479630) (lf 3449251) (lf 1144008871808516140))) (node (node (node (lf 106507) (lf 1026920777310191670) (lf 106507) (lf 106507)) (node (lf 6778626117) (lf 999907975236206600) (lf 6778626117) (lf 6778626117)) (lf 110621361578709332299202606) (lf 1080990363466727526)) (node (node (lf 30238247673875) (lf 1116998268757917760) (lf 30238247673875) (lf 30238247673875)) (node (lf 1062970472097415308) (lf 972859988790345750) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 2040025) (lf 810742494416699420)) (node (node (lf 10846928735012479320070) (lf 1130496975293464602) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 1777753) (lf 3359031) (lf 125351037157404)) (node (node (lf 34638307581975) (lf 675616911396012040) (lf 34638307581975) (lf 34638307581975)) (lf 7181459523) (lf 125353386082315) (lf 918833285130829876))) (node (node (node (lf 918828891447050372) (lf 9372062982216054931510) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 5839052867) (lf 891789696731234316) (lf 5839052867) (lf 5839052867)) (lf 1974385) (lf 1035911484024258584)) (node (node (lf 48929945329673) (lf 1080980466318360660) (lf 48929945329673) (lf 48929945329673)) (node (lf 16040714439) (lf 972886377069330470) (lf 16040714439) (lf 16040714439)) (lf 1148555360443547838) (lf 1008905279020367900)) (node (node (lf 1417261) (lf 138001460477990) (lf 1417261) (lf 1417261)) (lf 6510288921) (lf 3391829) (lf 1144042956669141020)) (node (node (lf 16711688345) (lf 891794094777597960) (lf 16711688345) (lf 16711688345)) (lf 56631493189671) (lf 1080947482513244184) (lf 8855355988668131672116)))) (node (node (node (node (lf 1335431) (lf 8855473082258443518004) (lf 1335431) (lf 1335431)) (node (lf 35738356211743) (lf 3221536776) (lf 35738356211743) (lf 35738356211743)) (lf 1630363545429098570) (lf 1053942375476805643)) (node (node (lf 1543675923) (lf 1053962166686400570) (lf 1543675923) (lf 1543675923)) (node (lf 1477229061658411016) (lf 882786896194338836) (lf 1477229061658411016) (lf 1477229061658411016)) (lf 2056419) (lf 8486322012608304431128)) (node (node (lf 4228112407) (lf 137998775795720) (lf 4228112407) (lf 4228112407)) (node (lf 981901281160872082) (lf 891817185193279550) (lf 981901281160872082) (lf 981901281160872082)) (lf 3293453) (lf 123151745237020)) (node (node (lf 3154468903) (lf 138003608223792) (lf 3154468903) (lf 3154468903)) (lf 14832804045) (lf 3285391) (lf 1080958476085575724))) (node (node (node (lf 13221601413) (lf 8633941017687197483062) (lf 13221601413) (lf 13221601413)) (node (lf 4765294659) (lf 891817184522125320) (lf 4765294659) (lf 4765294659)) (lf 16175177933) (lf 123154362794070)) (node (node (lf 46731190542357) (lf 9371864829330008408128) (lf 46731190542357) (lf 46731190542357)) (node (lf 44535388872717) (lf 972859988790001686) (lf 44535388872717) (lf 44535388872717)) (lf 8523800663) (lf 8412670144302153367576)) (node (node (lf 12013887651) (lf 1130488178260787212) (lf 12013887651) (lf 12013887651)) (node (lf 9003002017000365523092) (lf 8191327255104513048646) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3195173) (lf 1144019866924613660)) (node (node (lf 3691421747) (lf 1103500669249847366) (lf 3691421747) (lf 3691421747)) (lf 1585320401457315920) (lf 3187075) (lf 9150611975841031946284))) (node (node (node (lf 1155211) (lf 1116992771199778870) (lf 1155211) (lf 1155211)) (node (lf 125907840311491) (lf 118753162035208) (lf 125907840311491) (lf 125907840311491)) (lf 140203773485287) (lf 1144042956669141003)) (node (node (lf 47832447000599) (lf 9371972915721065496640) (lf 47832447000599) (lf 47832447000599)) (node (lf 6376005711) (lf 891820483057057828) (lf 6376005711) (lf 6376005711)) (lf 2056429) (lf 954857684640038940)) (node (node (lf 1400875) (lf 1130514567479771162) (lf 1400875) (lf 1400875)) (lf 48934106603545) (lf 3350935) (lf 1008926169741606940)) (node (node (lf 1107989974220161174) (lf 76969035268104) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 15772475619) (lf 774702707851493400) (lf 1008905279020417076))) (node (node (node (lf 1695889) (lf 981890277923356730) (lf 1695889) (lf 1695889)) (node (lf 98531217821735768159698950) (lf 972854491232206860) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 202317723467824) (lf 6641602569237720039448)) (node (node (lf 1253527) (lf 1117015860944044118) (lf 1253527) (lf 1253527)) (node (lf 6510223437) (lf 8781505956480817807402) (lf 6510223437) (lf 6510223437)) (lf 3195139) (lf 1080962874132037660)) (node (node (lf 3020251173) (lf 16844980262) (lf 3020251173) (lf 3020251173)) (lf 123709622493337) (lf 3277151) (lf 7822230229749414133804)) (node (node (lf 3959775259) (lf 999880487445102600) (lf 3959775259) (lf 3959775259)) (lf 13208400242012121219110) (lf 9328607260) (lf 8412670159695316156468))))) (node (node (node (node (node (lf 548875) (lf 1026919677798563892) (lf 548875) (lf 548875)) (node (lf 483357) (lf 891795194289242120) (lf 483357) (lf 483357)) (lf 16040911047) (lf 810742500255236140)) (node (node (lf 1695919) (lf 1080969471201902650) (lf 1695919) (lf 1695919)) (node (lf 5436399685) (lf 972858889278357524) (lf 5436399685) (lf 5436399685)) (lf 811091) (lf 9371720692151699734552)) (node (node (lf 1269787) (lf 1144050653250650198) (lf 1269787) (lf 1269787)) (node (lf 7583965201) (lf 107757508788272) (lf 7583965201) (lf 7583965201)) (lf 3482023) (lf 100061329932316)) (node (node (lf 130303739125901) (lf 1130507971483648042) (lf 130303739125901) (lf 130303739125901)) (lf 1794139) (lf 3514795) (lf 819749694074175532))) (node (node (node (lf 1597603) (lf 981884780365168694) (lf 1597603) (lf 1597603)) (node (lf 96114251522628260181950494) (lf 93461709930504) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 130307900137643) (lf 105562176667712)) (node (node (lf 3422773267) (lf 1080990361923141690) (lf 3422773267) (lf 3422773267)) (node (lf 99740291233317385788735498) (lf 909808493958610964) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1728691) (lf 83568655548440)) (node (node (lf 12886147216) (lf 16844718088) (lf 12886147216) (lf 12886147216)) (node (lf 1531270608053633044) (lf 7969885260326791331908) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3293455) (lf 136347495383068)) (node (node (lf 7449600047) (lf 138001460625470) (lf 7449600047) (lf 7449600047)) (lf 69825364451415) (lf 3482023) (lf 9150449846254446313516))) (node (node (node (lf 319495) (lf 954863182332723254) (lf 319495) (lf 319495)) (node (lf 13624729795) (lf 107757508788232) (lf 13624729795) (lf 13624729795)) (lf 1957999) (lf 1144034160575987719)) (node (node (lf 117110136316053) (lf 8855392024062220468288) (lf 117110136316053) (lf 117110136316053)) (node (lf 112713566560397) (lf 972859988790083606) (lf 112713566560397) (lf 112713566560397)) (lf 17114783927) (lf 1008889885857857560)) (node (node (lf 55528357404677) (lf 1130488178931875862) (lf 55528357404677) (lf 55528357404677)) (lf 52232641372183) (lf 3309863) (lf 1080976068271767580)) (node (node (lf 819754100241744018) (lf 1130534361910591562) (lf 819754100241744018) (lf 819754100241744018)) (lf 15101305049) (lf 3408255) (lf 9371999926323713490988))) (node (node (node (lf 80999653353768227677749252) (lf 8634103147273783115830) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 125908377182341) (lf 7305577262904345001996) (lf 125908377182341) (lf 125908377182341)) (lf 140203773452463) (lf 774702701744455704)) (node (node (lf 83573018345606) (lf 9150539935839179931724) (lf 83573018345606) (lf 83573018345606)) (node (lf 6375989319) (lf 122052099571748) (lf 6375989319) (lf 6375989319)) (lf 69826438225983) (lf 819754091852234780)) (node (node (lf 90068884532267569981440010) (lf 138001460477988) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 66526426882073) (lf 3457353) (lf 1080989262411497500)) (node (node (lf 1499289) (lf 972854491231649800) (lf 1499289) (lf 1499289)) (lf 195719848542276) (lf 918817895927611416) (lf 1144013269854797876)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8855419039062914973748) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 434221) (lf 84667764260872) (lf 434221) (lf 434221)) (lf 1974503) (lf 1116987274648551468)) (node (node (lf 3288473613) (lf 1080976068271767610) (lf 3288473613) (lf 3288473613)) (node (lf 5436399625) (lf 891794094777827348) (lf 5436399625) (lf 5436399625)) (lf 2007267) (lf 8412526029114077249560)) (node (node (lf 10403070090) (lf 8855491117547673960538) (lf 10403070090) (lf 10403070090)) (node (lf 6107603027) (lf 118753162035248) (lf 6107603027) (lf 6107603027)) (lf 3178761) (lf 1080963973643681820)) (node (node (lf 129753983303820) (lf 138000118448170) (lf 129753983303820) (lf 129753983303820)) (lf 9224371956933029609626) (lf 3359079) (lf 8633895976193365557292))) (node (node (node (lf 2483101701) (lf 1116992771199549494) (lf 2483101701) (lf 2483101701)) (node (lf 139650863194294) (lf 107756703318024) (lf 139650863194294) (lf 139650863194294)) (lf 9224435015574619766954) (lf 112159246434380)) (node (node (lf 14161191059) (lf 1144042956669141050) (lf 14161191059) (lf 14161191059)) (node (lf 8634004080183119200394) (lf 82466593603606) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 2007221) (lf 8043645190834743672856)) (node (node (lf 123158188458128) (lf 138002265882632) (lf 123158188458128) (lf 123158188458128)) (node (lf 117112149942421) (lf 999906875724660804) (lf 117112149942421) (lf 117112149942421)) (lf 3227927) (lf 105558888153116)) (node (node (lf 62126769446957) (lf 1130512371275055172) (lf 62126769446957) (lf 62126769446957)) (lf 140202833862875) (lf 3375481) (lf 8634031084182186917932))) (node (node (node (lf 1677795333) (lf 8855392018564662329398) (lf 1677795333) (lf 1677795333)) (node (lf 1613893) (lf 909835981346619400) (lf 1613893) (lf 1613893)) (lf 69826438324327) (lf 1117015861950873696)) (node (node (lf 954862087250813074) (lf 1035933474257289280) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1062970472097464516) (lf 891795194960723990) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 25233924214) (lf 9150638986443679940632)) (node (node (lf 10773348927598900822020) (lf 1130534358420930582) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 103367511432038939215151126) (lf 3211569) (lf 1035944469373550620)) (node (node (lf 134152566751380) (lf 1130534362850115672) (lf 134152566751380) (lf 134152566751380)) (lf 6778806339) (lf 112159246352395) (lf 819754093999734836))) (node (node (node (lf 774698310208405636) (lf 9371999931821271629878) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1026937276495052932) (lf 675616913140924428) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 9372026984762365821102) (lf 954846689523630104)) (node (node (lf 13745439023113) (lf 9372026965513663807564) (lf 13745439023113) (lf 13745439023113)) (node (lf 14966972619) (lf 107757508788262) (lf 14966972619) (lf 14966972619)) (lf 140203773386943) (lf 954862082686615580)) (node (node (lf 1053937981860438154) (lf 138004682096676) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 5973385241) (lf 3490125) (lf 1117019159478976540)) (node (node (lf 2039989) (lf 81366410756104) (lf 2039989) (lf 2039989)) (lf 15906676933) (lf 1026904286984699928) (lf 8265060178308352278580)))) (node (node (node (node (lf 1335429) (lf 8486529193584326639668) (lf 1335429) (lf 1335429)) (node (lf 35738356244535) (lf 108856349065224) (lf 35738356244535) (lf 35738356244535)) (lf 1925227) (lf 954863182198259719)) (node (node (lf 5436219409) (lf 128649974693946) (lf 5436219409) (lf 5436219409)) (node (lf 5973254153) (lf 7305766418486741418004) (lf 5973254153) (lf 5973254153)) (lf 2023651) (lf 7084369463003828371480)) (node (node (lf 2080595991) (lf 137998104625160) (lf 2080595991) (lf 2080595991)) (node (lf 14698586323) (lf 882809985938522174) (lf 14698586323) (lf 14698586323)) (lf 3178765) (lf 116553870163996)) (node (node (lf 3288719399) (lf 138001997414448) (lf 3288719399) (lf 3288719399)) (lf 14832853197) (lf 3391851) (lf 1026915279751823404))) (node (node (node (lf 4630618117) (lf 8043645207327418089526) (lf 4630618117) (lf 4630618117)) (node (lf 1581121) (lf 118753161773064) (lf 1581121) (lf 1581121)) (lf 15906726093) (lf 116557292945492)) (node (node (lf 1220629) (lf 8043699256020504772672) (lf 1220629) (lf 1220629)) (node (lf 1679437) (lf 855766396733538326) (lf 1679437) (lf 1679437)) (lf 8121147479) (lf 9371810764144247308312)) (node (node (lf 2886000675) (lf 138003205521416) (lf 2886000675) (lf 2886000675)) (node (lf 121510330671253) (lf 972886377069412422) (lf 121510330671253) (lf 121510330671253)) (lf 3490073) (lf 1053947873035026460)) (node (node (lf 91882494649641645491191824) (lf 1130514570432561222) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 139653010940110) (lf 3473785) (lf 9150566939844758159404))) (node (node (node (lf 221195) (lf 1035927976699150390) (lf 221195) (lf 221195)) (node (lf 6778691653) (lf 1071965570347876360) (lf 6778691653) (lf 6778691653)) (lf 140203907735787) (lf 1080992562489983082)) (node (node (lf 47830433718291) (lf 9371927879724791709760) (lf 47830433718291) (lf 47830433718291)) (node (lf 1695823) (lf 108856349081636) (lf 1695823) (lf 1695823)) (lf 2089211) (lf 94561892663324)) (node (node (lf 10847144907794593103878) (lf 137999044444186) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 53332287348821) (lf 3424567) (lf 126450683002908)) (node (node (lf 11437512784544503578646) (lf 76968229961736) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 15772459235) (lf 128651921014795) (lf 954862082686664756))) (node (node (node (lf 81605370723245044590002182) (lf 918839882200645690) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 6912794691) (lf 7305793435686459179020) (lf 6912794691) (lf 6912794691)) (lf 62129856716849) (lf 1053925882802176024)) (node (node (lf 1261056275853262868) (lf 1117009263874195540) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 16040845519) (lf 999907975236206630) (lf 16040845519) (lf 16040845519)) (lf 1148555359906676926) (lf 1026919677798285340)) (node (node (lf 26941055131685) (lf 138001863180326) (lf 26941055131685) (lf 26941055131685)) (lf 66526963769369) (lf 3473749) (lf 1144046255204073500)) (node (node (lf 2039961) (lf 909808493555515400) (lf 2039961) (lf 2039961)) (lf 61029808136231) (lf 1116976279532273688) (lf 954862082821095476)))) (node (node (node (node (lf 1597575) (lf 9371999930721760002100) (lf 1597575) (lf 1597575)) (node (lf 69823350956087) (lf 107756703236104) (lf 69823350956087) (lf 69823350956087)) (lf 1630363545429098538) (lf 119855827861562)) (node (node (lf 1812111379) (lf 1080983764853276730) (lf 1812111379) (lf 1812111379)) (node (lf 1663051) (lf 7453376399873705295892) (lf 1663051) (lf 1663051)) (lf 2056403) (lf 8633895965198249279512)) (node (node (lf 6375596055) (lf 137999044263944) (lf 6375596055) (lf 6375596055)) (node (lf 1744981) (lf 7969885257028256448574) (lf 1744981) (lf 1744981)) (lf 3162383) (lf 125351036928028)) (node (node (lf 4228243499) (lf 138004682096688) (lf 4228243499) (lf 4228243499)) (lf 1826911) (lf 3309935) (lf 1116987273641410604))) (node (node (node (lf 13221666949) (lf 8855301946572114755638) (lf 13221666949) (lf 13221666949)) (node (lf 5033746499) (lf 104458973855752) (lf 5033746499) (lf 5033746499)) (lf 16175177901) (lf 126452897726550)) (node (node (lf 46732801155093) (lf 954868679890862144) (lf 46732801155093) (lf 46732801155093)) (node (lf 1495239061920104516) (lf 765694403246637078) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 8523800631) (lf 8486457120597125791768)) (node (node (lf 15235113123) (lf 1130534357749841932) (lf 15235113123) (lf 15235113123)) (node (lf 9003002018649834291348) (lf 999910174259544138) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3227941) (lf 981896874993221660)) (node (node (lf 3959857203) (lf 1130525565549002822) (lf 3959857203) (lf 3959857203)) (lf 193520556818520) (lf 3219847) (lf 9371972904725949218860))) (node (node (node (lf 1269899) (lf 1144014369366655030) (lf 1269899) (lf 1269899)) (node (lf 125908377182403) (lf 122052099571720) (lf 125908377182403) (lf 125908377182403)) (lf 131407411994799) (lf 1144042957541720170)) (node (node (lf 84022336846697872777953286) (lf 8634112159970596012096) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 7449747535) (lf 107757508788260) (lf 7449747535) (lf 7449747535)) (lf 2056413) (lf 94563771711516)) (node (node (lf 58827831877675) (lf 137999044706330) (lf 58827831877675) (lf 58827831877675)) (lf 6510288983) (lf 3211591) (lf 1026940568519524380)) (node (node (lf 1499317) (lf 882782497342062600) (lf 1499317) (lf 1499317)) (lf 15504007363) (lf 810731504870522904) (lf 1026919677798334516))) (node (node (node (lf 1433739) (lf 1008911876090232890) (lf 1433739) (lf 1433739)) (node (lf 113263053914246) (lf 7305586274501646270484) (lf 113263053914246) (lf 113263053914246)) (lf 16175194349) (lf 7822194189957278826520)) (node (node (lf 1253525) (lf 1053968763756265558) (lf 1253525) (lf 1253525)) (node (lf 7583965261) (lf 7305793452179133595690) (lf 7583965261) (lf 7583965261)) (lf 3252619) (lf 1116991671687872540)) (node (node (lf 24741897609229) (lf 138003205521446) (lf 24741897609229) (lf 24741897609229)) (lf 136354476007636) (lf 3318163) (lf 8412526040109193527340)) (node (node (lf 34638576050203) (lf 1071938082556772360) (lf 34638576050203) (lf 34638576050203)) (lf 13208400238163494748198) (lf 9060401180) (lf 8486457135990288580660))))))
set_option maxRecDepth 524288 in
private def p16570 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x257a0f3c621176a256431184d709ba136411081d50f8e196c0f34621976a256431184dd09b21e6c310882b03aa079e4a380e5004605cc0c5408b976a256431184dd09b2022c5b1879b110a087c41581e70322086604c812681172ed44a9895712b2188c43781e70432022c093421990de0744023819909ae1364316821b0432197c5c985470a8215fc2de85270a9a06d423a8bcd0cba01da5e6c4d709b20b5c237896305be257a5c9c04709b22e4a316c04709b218b40d985510b5a15145c9c7bb02aa2e4c4aa478f8f8e08843c7486f89ae1364437821704422382437c4d709b221bc10d883c927b087c415411189b60442311c7c312ae081426c862302ea2f3403d895102ee060c4aa893d02e2005c0374bcd89b20814311817502de25540bb8950979711d42354bc9826205c22c9c0990b252f1e4aa841912b92d865b0891e978b101c2394bc389ae13645e14971832a065c4b841db89ae076a5e1c473081e11ba5e0c4db09b226345ba898a89ff01840d484d902de05cc0ba813109fd2efe2a987ba977b16b42a24bbb8126023c48b45138b5a144a5d9c04717652ee620c897a81c7011403b852f01c52ede26d84d916ea26ea5dac4d703fa08ec03d822f03ce049a5d9c02d00a52ec64bd83f7136d14662df85188f671ecc0da4baf88ee257a5d6c9bb174a272a5d5c44d089224425d4c059008e04dc5a98ba782c6150c2df854a8aa7154c2a24ba585e61f225d1c44b12192e8628f85bd0a2d2e7e147898e973b136426b88a9089622925cdc4db1216229c084876c85d30b9417489b68a0701dc28185289733148c03b41db83b608d22b0c5ad0ac12e5e023804912f12e560ab8b93826205ca5a9c13702ad2d4604a899a969f08ec09347cb93322dd44cb40b180be02c23e4c4db09ae0ee23e2cb75137d1ef64ad8b7512b91ee6029800101bd06de04b82df036d1ede03381b30a321e862df854e8a6314c403b452f8a5e154e2d685228a63149429880de836f01dc23b8527036e140628085528f0b015c02c89548d0f025c04989328b2701742c9452d8b7a14b20dfc1bf09ba062c0d481fc89ff065c02384d700ee1ed4291823709fe08bc2a281d102a907960f285408d0716f42a045a589b613645ba82c7138226d414389cc89f70bbc1dc44ed8b7e14820fec4d7047608c20dfc4fb132606fc4cf817712dd07a606f80530a5a07962de850e837f135c11d822f03b6135c26d81bf0f7208ec11787c509f6264c10a894f0f7a07a40f384bd0f6e1a0c2758b4f169506fe11d84d7045e076c27d899303fa135c11784d90f8e1e843e284ed03ca253c3de81e903be079c18887cb0f0a1a1c25b8b4b037e2d4c2d785c50b5113ee26c80610f9107f60fe82370f8a01642d2823709ae08d40e88983008e04dc0ce81550a8213ec2a6899f0366267c049893a8b4b064c4c1899f008e16920fecb5109b6135c0fe89d1172608c44e7c08707711ef64e7809b01421ef25c9c94f008a1f1411b8b93032606a44cf899300b216962d289cc9727135c5c941fd83fa0e243e189629727078411a49cf808a135c117823103a2064c07189830a6604dc0aa83a78a02151a0fec3a709b6271c03189cf13261e540fe811112c5165e2e085969723151c03b85010a4d2d4626b81db045d02c626d80b0939f13643e4c1a902dd1f163e18963022e253c26b81db047608ba3e1c4db0f83017c08847bb826e0552058c0b102251ed60d987b380ee170e2a685bd0a3d169626d84d9012e06cc2a684fb0a3e01dc16c82db0a19164e01d806e8b1f136c26c82e705c614364e08b75138d13b620984ec8a0f0cd406845058a0e1692276c4ed09ae1f2c26c87c5042a24ec208840d0f921f041e884bb09d6170c2e4850d0a0a168c2c98479051e0fea276c4ed06aa135c10a87970b1e12d43d9458f89da0d5426685af0a1a08543cb84d70b1e1ece20687c28b1f163c26b84d90f8e0f441fd827b0f691e5e259879709d513b62098b5109da10443e444ed89b62d443db84d70f9608543dd84790b4614342e184ed074e1eca3decb8f12c51eee30789cf051a0a4c18289c1136a1eec20687bc971f136c5c6c05f02252d4610a8b5097170bcc1dc4b518f7e135c4e783630f691efe2598b508f7b090426f828105e60f220f2c4d7042a1efc0f287bd096613ac2e1850d0b5e135c3df8b7f8966133a0f2c1e516fe1ef426b81f3045d2dfe3c684d70f7e085425f8b508ab30dcc1828b7e8a17142c2ac4b89864a2e1e2bc84d10a1314242dc47978f2e170a3d1c4b509991e5e28685af09a107960f287a304021e5a5c2c4b309a115562e28554970703740eb45378a1214da2bdc5c50af50d3e261836101ba0d3a5c0c1a902d52dfe2668b7d877a2dee2d985b50b052de61ac830d06452dde00a802504d52dd603182ed048e0ad25b9c5410b7a15325b8c4d709c52dbe03e812896db013413f45318b3a14c25b5c081010a00a25b4c04d05da09fa18ec4d5020a0e12057c0af06392d9e1cd82d096cb11142714b6389ae13644574b61925e0e2449c4b5f809a09041404b5d899e0fa45adc5b10b1317042c44b59893e12445abc44516ab0e6c2714b53879a12325a8c4cf09d62d3e2d78b4d8b8a170a5a5c4b706ce13425a4c4b909a12d1e5a38201041a1c925a3c739040e221a18dc319063600a25a2c27b0535) (q (ReplayFast.packedGroup 6 0x59e5da89a282cb02840ad81090236015c0ff816509ce135c26c88af092a136c5ba849d081622a422488b309ba12020b2c165012a27320b2c983026e067c26c84db16ea018c2c7804300ee14842df854b02c2267c113817b048624fc16382b28213064c0ad806309b613640b38109010e06a415a8165054504260b380a1032606fc0ad81fb0212066c0d289728213136c26c806302e6009c15982b7092a2dd424e840b0b1e046c02b804309ba01dc28f85bd0ae212040ed83a302122e6c184897d07ee26ea084c4d9089611345ce81090ed506fe0df89aa82cf2e7c0b341938326021c050849509b2136c0ad8b75093a102c03182b50486089c27381db89ae137426c848103b6042445788a9089222ca0edc4d709b2076a113c9c1051626d20c9c19303f7024c5a84193814208543e2849509b2136c0ad8b75093a102c2c7811b00ae010c26b84dd00ee147c2de85170326139c0fd8109115e22a4224848111650896015806883f7125424e840b09ae137426c848103b71ddc3ba84490ee1064e031805709b613644c9816f02e605d401382b312de0adc2d2802f00d224fa0adc0a10712163c08d80570086270c04a815b032601dc292859d0ab607ec4c681db176a26920edc08303b507ee4e189c709ae13740d489a509022664273847703f622ca0adc3891386025405089c70b1e046c02b804302b60ac44c681a100ee148429185250b7e16b42ce854b0a8a156c0d084d712f608944d2823503a2089a112c97b026e068408d805703fe139c0b0820b04490ac602184d900c205cc4bd801d004e04c40d2878507e60a045d8415b8712270c04a80a1138e163c08d80570086135c04282f904e6056c4c681a100ee148c29285ad0b3a15142ad81db054608d40e8897b044f010c3dd41db8712271c0ff811b0342139c11381d1071225ec0ea882701fa03aa0adc085010202841c489c70b1e046c02b804309ae13640b9897b004604c40d2896b00ee00bc28f85230b7a16b4287854500a6055407681d101ca08d441381d51349028626d84d90142056c0318b7505e20ad44df8243051626ca0adc0a1138a015c02184d709b2272c04a82d902b6021c0c981ad035626744c089a9132204dc08c81da82f311a423a81790f65056e5e180a113960bd414789be814302840c9808700fe0e2408d805709b613640ad82b116ea0ad412188d7051e0a544d748d7937621be14589b08563010c26b84d9138626644bd809505ba04dc0edc0770f0a147c1f985bd08d2153423a81790369056e05081ab01060e2415840a19786056c43783890236015c26b82d705ea0bc44db89a503b6270c11a8827012a0744050834701c606544cc486f8712046c02b886f1156263c1478bc090df26944e1898d012a0b744bd84ff1331056e46b886f033e259c1c4811b00ae010c26b84d9104e270c04a82dd00ee148c2d68545129e11cc1f9897b03aa04dc0ad486f8712046c02b84db09b221bc49e806305e2007c15a4967809624f40cf88d70712046c02b804309ae13644e1809505ba01dc29185ad0a8a259c23983f316a625ea4b3c389129f270c17a828f136d039e07680e6927b0e2408d805710de22ac158c2b1178121be26c898d00c205cc41b813110dd235e1788bc283b726940d681da9157018426c81ab02e6009c26d82f1056921be02184d709b226dc4e1897b05ea025416e81a308e60b561f9878485630e2426f84db09ba136441b806305e20ac415a824305aa026414780890356263a41bc28f138520ae4a789ab014207fc08645298a5201da413c94d0712252a286c4db09b21432151c4db09b2268c4d48b75071226920b3cbc1071226420b2c28b04862682085c08b178e258a006c41902ce059400482130215002e0cf81ff0016003408682a302cd0ba617489c105c2271a40fc51f00ed1ef626d84d905c60b9c3de45c38b8606e23e3c407132d1f163e281a5034e25d23e2c983034626aa3dcc7c513891e6e1fb8b528f1f106444e47859722055a32fc0ff0199196e32d81588cbb05dc4b3465b96e606e22d5c5c10a8f16ac246451d8a3a151a311c4db09ae188c10b821f114118b626d84d7106e235c110887c8c57010c315427f848209fa315c02f00a514ce0cf8195132907a602185330afe151c0aa8009000607a2299c0430a2a14cc3dc458f85d6163a2a9c55302b1188e26d84d710c2086c41344ed801e01dc27684fc8c43258c0ff89928acb15742b2461d974201da306c52100ed16ce4c281ff132915d602c81608a3b15fc28e45038a0615ca2a0c30f06e22e22284c5090af10efe5bd83be83cf16d42d941b78a4e01da088c5c10ae9022e311808b0a820442045cbb509b22564310808b046e21bc49e8b628117188c5da89590c42079c26e818b176a2564310860d03d6022c4ab862309ae13640d5895312c6011c31681b70406207a0dbc19909b20884111861d036e257a306c4d90c1918860458957176a25640cc862303a2254c02381e10c4206ac4b189570332135c26c862d04722384111895f0c5606da316c96312ae137426c895f090211dc4554621808e25543c28137174e1eea045c08b12a51836437888483cf135c26c878f0f35022e3118541011608dc0f081f103cd150626e84d900c201740c6860c83cf255c5da89590332188c0f38b930a8216f42a681b3012e) (ReplayFast.packedGroup 6 0x2c3e284db09b207fc44e8bb701362ee44c1409b8016041c02b800303fe0434000809b09b6187c26b88a100861eec5a9805303a2059407680e5105506fe00589a7001625f4005810700ae010c05487c5014e000c0df416589b61364227844d02ca22720dfc4db09ae137426c898f090227340d383f3175614ba0d3c06100ee147c2de854d09b208e43c281d10262188c0b881750365046e00580a90006046a0adc17102ea1eca08dc495093a09cc20584db09ae137426c897d090227341fb858f1215041e08c89a6815302a429980a7001625f44d381370232041c0bb896c8153029c00584d912fa263c4d381a300c206ac0b9816f023204c40ba8106814f266c005c00b05b60b7c16c81db02b61432050c4db09b21f2a005cbb50016136c26b82b501421f1405384dd09020a3c00180570086136405481bf12ea046c23b857100c20fcc3d9878502ea2f22054c0a10f8a015c02180770a3e16f42a680a709ba120400184db09ae02a423b8913113e059610d81b881530284001828f09ba120405380a9009a002c14a827f1369046e26d84d9037e268c4c3847716ea156a005c0a709ba0284240828f000602a417982a309b2136c001828f0142137424080a701522dd43e280870102015c021800b037e269423b890f0f6610640ba816f130d002e001828f0142137424080a905e6021c04084d9001605cc0b7813102ea041c4c1811b1301041e02b804300ee148c2d6854500061ed40aa81d10c45002e02b804300ee14842df856b0a9614e426e80a109020a3c001810709b60ac408d850d13261884005889f05fe0a9208dc4db09ae11dc27389128153127424a89c1081615c2053c4dd01421204147800309b6135c26c8995132e267c2a980a90f92267427380a70232015c02181a700ee149c2bf859f0a4a16742be800309ce0eac1828454815301844b981a70232000c02b804309b6135c26c808705e605cc4ce813109ce1e14053c9110892244a050c28f014e02a408d80a112e2065c0c989788237135c0d6823503a2015c02182f705ea25e44df8197023613fc03b8bbf131502a64cb82f5032602842838984814f0a3c20d84db09ae151c15a828f0836151c02b804309ae136405389a312ea064c0cb8987026e056423484750cba1eca053c28f0836111c00180570086136c26b84d9033201dc29085bf0a7205940ff889d1142043400480a9014e0a0444d83d109760fec2d585908503101c0ac897882cb015c021828f0836066403b85230b5a15142a38165131601342038295050209044c4416589ae13640d5819308e60fcc0b245478006015c02184d709b2020404382f705ea0a8c4bc89a3034601dc28f85230b7a16b42a685450a8e0fcc23584750f6606e40ba862302de07443dd898a8a8f25e40218b5302c9106e223800300ae010c26d84d709b226544cb811916ea0bd40c98999130a16cc4b981a1026e2274450815900ee106c44d8521097616fc1fd85390b2204342e080a9014e151a2c7cba3121115c623b852e8abf139c1fb890c8ab7269420c890e8aa7136c26b84d90b66267c44e88a10896227a297c4db09ae1364489890f089e242a283c19d12e50be61f98bca85ab136c26b81ff09ce228215ac3b905450ac626d84d9137e26444e88b7503fe1e3c4e242a38232046c4d442398aa601da118c19d0f75089e2af85bf0ad5076e26d84d905ba0b643dc419f80ee14bc07040a18086135c26c81ad046208d42378473046e074423a83f3080e1f1c32d89788007028426d84d700060ee20b3c4db09b2042603182b48007000c05082f302ce000c1478bb5134d027e5ce88a6800707ec001400d80c6136c26c82ef056a090c437400389b6028426b84fb0142136c26b800305ae0ee2001c003033e046405080570086136c26b80770a4216fc29c854b013e04240068b8b136d042604f80a109b6135c08483b882b3010c16a410985e60bdc4e0409f8006067c02b8119008601dc29085bf0a72152c04f8837001b07fc0cf811900ae003204fc0a1051e136c26b83b905ee2732001c0a10006136c26b84fa800702840ad822703b6028411c80030142046402b81a7008601dc26d84d7139e018426d84d709b205bc0b9817502622e2c28f85bd0a9a14ec0d3899712d200bc0a482090365000e03081a700ae046402180770a4616b42a2851f0b7a143c26c8273013e25ec5d8815702b204c400181d103aa05cc029894b0106042204fc057008601dc26d84d7047e0a8c4e780610a4216fc27e851f0b7a14ec2878057008613640b7817302ea005c011813112ca00bc00780530292027c07681c905220a2c4a0897f0a0e25da151c0610086136c26b84d907ee0ee4043817302621e1211cc4db09ae2e7c5c5898a83b702840ad81da844f2e9417441db89b6135c0ed8b8b1381076e14789cc835306a44db82d9137506a617082db138506860cc81a312e5064e26b84d903562f120b2c04309b225e44c5806103562e520adc4db09ae0bdc1dc410981da03aa050c1090142136426d8b75137e0a3c4e540a182120284049899c814304244e280a1176a26a2050c1090142274417280570232010c4ce815b08ee272a0adc1a700ee147c2de854d047206e2084c1fb021202840b284d909b6056c5ba81670b1e015c08d81bf0342010c03b85230b5a15143cd8bb512e9))) (q (q (ReplayFast.packedGroup 6 0x11e0238133050115360d18121173105260998148897712ec275454b87360b14271454784762c0a2a2cb5b099d14fe462820b0f5d14f627c841e88f711ec29cc5050b6d0e361c6851a8a6b003c288419f808a067a054c195036602a42ba42ed88ee06e2050c2ed0141057e0af844b15f90d5e38b820d10f109c618683570649091e1cc84e281a70e640b140cf81a6005406740a1848e0282134c269003209c2299c03d058e090c135452f894a05ba295c395062e06a2293c4cb08291496088858907ce121c19145238956138a290c31702c1147e25784e28a1b0f5c0ac4507872e0aac0b844ff895e10e427144fd8b6213421edc3db07b200a227dc05b00b2108227cc1e70b3110861e68420800b011c2b18561074e2e6400280b089ef00f403844f587ba056202fc05f07620ebc04484f380362e32059c0b3021d13c608e81d501bd13be056810e885b10d421640b5821e1f0405a817089cf139c16e82e71661139e59f82db1669137e1ce824b895a138a124c24b049212a20f2c1330c5607940aa448d886e0682239c43d09c5116626a838488630f740d0442f88b20222216c3d7034110ae1208b6c8837009c13643f189aa0e021d5c0e10a5a14aa0d6c1ad04590396049819500b205ec07242f585ea2d7a0d6c1ad03b50e4621b84e2871f13bc0d68232871b144c02140fd811e00d40c1838a807700ec07e438b80aa1eda011c05500450cfe02387848473011c11c422580aa089213ec19d1751014e0018b608087010c0294155808e0552034c05500d1019e02a80668093012413e40e1808a038206fc04501bd0a9e02d82a6867b16d42ab433b8b6a14d219cc5c10ad90be62d6853e85e716f440f42818b7a0a02174c5870b090b962c3857885af161c2b742d58b0e15a2168c5a70b350ad62d385948567169c2b342b18b4e162a141c5c505050abe2ae85a0855b15742c042a58aba15ca151c57f0b3d003e2df800e850b16fc29e42838b521232007c4fd001d0a0627c800e8463011c118427f80c22e0211ac063055901d602e807480e7017403941cf895e073a111c063055d086603182b283ff1364216417380c205ca0b5c06102d505b6030816c83f7135c27b41e989ae13ca0edc4d709e106fe26b84f4835312b419d41a789b60e320d0c4d9085d064e26d838e82f3136c1c8417189b60e2a038c05d00e101be02e806e82df12ac1f84165895a0cfa0b1c4ad06710586256833c82b71364218415989b210aa087c05f021d055e02682828263091c5b4411b800624e208cc003126d044e001892c821b000c48e410b8006246a055c0ab01d3012c074410781262eca075c04b01d503f604c805d00e201bc5ab812881cf11140c540e582c6152c2df854f036608dc09340a98f42152a053c3c50251028602682848137060c0a4408b89aa0e0a005c7c30016000c48f400b801601de00189288017000c49780031246015c08c81a10136002c26e8481014e022c17280a100ee135c00184a1092a24cc23b80a9013203940ee891d03aa20b410d887281cb000c4998ba501fa24b409783c5051a24da054c0031266137c26b84dd122e0b4415d888f043623ba053c1a10232015c11b808b05ca028403bc00312461a1c499804700ee11dc2e1400b800624bc005809b0006022c05080e512720b940d08119094212541c484e7014e077407e80570432136c26b864701522eec03d8077025e14941dd859d0afa0eaa072c09b0116000c4928b6105aa24e2045c0031275002e04d808b03c2002c07e804d01d502c602381568153018426e84d9032205ba04fc2050e25026e26e84d9013e01840d5816f02e6064404c801d0342046402b809b01120bdc17a8b97014206ac26c806102de05d400184d712462d8434381a705f21eca050c003124d027e04f8003125d027e0d0811900ae000c4918933124a249c023809705b207fc09b80770a4216fc2a5816102ee2482005c00309b6135c491891d12762d8449c81d50015022e24a849d0816000c26d84d7124624ec4968b610abe24e2011c61d00d10036381821f0e25002e273886080072ed4001800b0f862562005c4db0046000c26b800d09f6002a006c1a109b2136c0118b7500c60a7c001800d0142256c4bc80930162044c0568106804703943e2809f0f86000c4b180a912ae25744ad895300b60b940118ba50015008e04980610006022c02184d900ee147c29185bd0b5a143c2a685450046251c0ea823902aa1124098815a8047024c030800309b2039c011817102ea2ebc0da40e78006039c315895081cf0134073409f81ca1f143e18273092a127420582e90006135c26e896312ae25744a983f7021612044af809f08ee088c48a410b87ee016c00189570126010c3c2813312a10396072800d0f86042a083c949020e2512085c1a10006136c26b895d12a60ee4001895b0326255409b805b12ae024c02184d709b2002c4b087bd02b205e2083c1d501de07a2072c7c300060bd44af828f12b5003614787c3001902a6001810a801b000c4af400b823a04844a680b112c1000e0fd80030016136c26c800d13762dd44e182e317590036001800b05c20b9c4e1800d1395029e311862c81370b5c45581930351000e5da800b020e029c02b804301521f1403b851f0a42148c2de85bf0b5a143c2a685390a8a046c0df89a70006) (ReplayFast.packedGroup 6 0xcdc2dac39b04d5153e142854e8b5b065c099818304f3008c03482790a362ef405845a7810a1f220cac197032a286a2d2c083003a05d40b585a113ae05dc4ed45a182f6060c50941af8c82189c0d7860a8b0b007c00884ad095609ba2c1c04d14c629541468a5e8adb05ec01145178ada031c2c2851714be0a1c08185831495145e1e2834c855f0b6c02085a1145201640ce82f30a2e169c2d685a508fe16045268a45055e28ba2d6c08500f2007c0088441088601cc1118a1513be29140bf82bb00d1169e21984350b491686041801d0b4205b42198435084e169402d8a448b43110c21f81870b4a01544ef459989aa040c1c045858ada01341a683c514a915b61a6856d05160a5402683c5167115b6063834d078a15b41478535165d160e19a80d48adb01345948535866a040c06a43f594920a1c52e43eb851e2cb21e0ca5306eb2c9c14a8b36869b16cc063413f809a2bd42c28af2825f2b8c14c8ae0818f031c026801f002204bc55084ed069a04fc318826d05fe0dd209fc34d00f204a4063812f009a27d45508299154613541a6864f0ba60a5404a84ed1512010407683c104c218f409f8648878301344fa8299063a2a8a1bac4110c990d36097804d13ea2a8414c8aa3078a2a9209fc4b7099a16c42d785890af604fc1a683eb06260c5401781330a6a18aa0dbc04d13ea0a6455184ed003e0044135826d06fa179c17f84110be904be0db80c706ea0a44147807900962a045458aa9078204bc11d81e11532075430d43c183e20a8a1bac1b705220a3c55583c51551092e00f8011081a09ba0dbc9fd036e092c2be8579070627ea09dc9ef032e27c209cc13b02720a0a19dc4cd05ab0a0c2d7424b878a046a0dbc105023727ec14689f8818f0eec125811b13f20eec06341018ada012207dc4d30bed031e08d857d0496031c1e08583067603ec0f381b709a604042fb41b7823615f412580c714b9035600d80110199029616a85b88147065c020860d036e15ac00783a707f20fd405180a502aa0a0c06a85af099a17da0a2c0b103a215fa063c37306d20dd431c85f7018e18541088604823716cc125804d1542092c00f801105160a442d38a9d15521684198859904da2a14554811b0afa0a8c5b285ad03d60512151c07905451666545857d00f20f941308a85005e04cc2da8175029a0be414285510a222a4404981970366010c11b85988b6b01e4008807314d216d40c18a908b6b183c2d6cb7d09a5168614885a11551169e00f8011095a12ac137894284970c1417e824b0b4e16cc2da81050b5916ee16684e28b5b0a5414c811b010a01344de8587164e0ecc2d6852b072e162c27145b58b66169c14a8299049615f4042804d00960e0c2c38ad115460ecc077852b0bee17ac2f484d30a122de22d9c07901fe04a22d6c01f002218d4208826c887712ac2718441087618d22c8c3ef09c5157e271826d087a16443308651079a157c26944e9896613a22d4c2ab02b1169e2be85a706e60d7c32245a7849601345298105009a092c52983bf8afa0e0a125c30504960a341df45a5882a0fcc5178a15026615aa2d0c57d06fd0a8e082812e84970a1c147828d0afa02141258a4914960a8c1d9857d062e0e540b0859582060e0a2c0c085003e1652151c287051e0a341bf8a488497007c008824b082209ba125c59b051a046c04284ad0496161c1da83b2834b28940208a650b02069415143b5872a138a08dc08509ae136c1da811a8497166c198824a828b183c30a81450ca5167e317827b0c651676271859b803e004421e83ef04d90efe2be8661077e134a2ccc0ed025d165621e84330445164621e84370cad163e14a8aca89db0134276828f052a2a6a276c04d13ea0a1c4f940d980f204a206ac0d901aa13b22c5c01f00220fbc1374587809a298c1478b3c8b0b01341468299144115f60fb857c8b03013453283f714a515fe026804b15aa2cdc0ea83f716420e3c5a1457d83e601e409745798af20d941ba863c8af317b41af85ea8aeb10d411143338666138a2b9c1f3025d15c62f282090bbd15be2f8827b0bd515b60cb80048ad7065c19f4569826606940584567858e15261218234898f05d40bd816d14590116022811f036d114e01f826c855f0fdc02d8419026e0cfc058827d0a9206c41578452885312bc5b2424d85e210a41268222845312dc25884b9096a08a44698201113108a642d89010452131c0f484670762190c32081250111158e2b185670ce602fc3a645678176030435e45638d1e1bdc05e87fc8abf16c42c483e682cb06a40b2831904d9157612b855b879a0f9a263c4c7045206fa2abc25507cd154e12b852485af0afc16b858c8863071406281ce883b11241e8841c80eb00f403a418f80c60184218405d80ba0184221818e88ab02f424342d385fe11e2010cb4d09d5004e0318061085a01740108013086e0b4a153c2e50645062622a82a7031207ac101860685a709bc169418980ba01840c442a7854e17f20c6c05d00c20632153c1eb054d115610281eb041e184a151c455054606da285c30f0649130e2618b82890f0c341ae832488031004254418d887e063222bc06100ba06321f4c3cd07d1075e0eb850b0b750b8622b8480854f0844309413f8906121c1a6413d827a04fc254428180b206540db422785c208fc0248227054d)) (q (ReplayFast.packedGroup 6 0x544068804b00a601244f98a050206047c2718a47007613544ef8091055e00d450a4049847a0a1c02982e702a203441dd80850106010406a813b0206047c1a384e30076279451a81870aca0ab402483ad07e60fdc2728a6108fe11c20c3c055032e023c294408d832e02320a8c01b00220e6406a8103019904ee0258a0501e70a1c50440d589da27e2029c39f010a012c00f801b09b604340b38b8f068e014c31d40d18036004425784ad1232040c06840a38a7211e2046c19d144d01ce0008005009a01165108003943e0a1c5114001809a0004051829500062bca018c1050251000e01880a3052a0004001800501fe013455080f302060232018c0a3052a00040268045006204cc5704045809a2a82018c0ff09aa040c0518295000201345708b0901460a540258001009a03fc567803106aa031c1cf8085003e024c0cb807301aa0fcc20680b10a860e9c28c80e5008a0b8c17584e71676108c11182b7059229e4085c18300d103962ec85d504aa134c2e785b1086e165c27d85d680e7020c03c804d00220074219843d087e11fc2c0807281ab02140418079009a007c008801d082a110421a8443044611b4039c16d00e62cc459d8b0101ca29e2051c0010006001407f80c7009a012c54d89ad15962bb4081811f164a025416e84d501460f1c27180d502a2042c58281970276055405881d507e62c5420a823b088606ba0a8c04d02a22bb206ac0c701fe0014000804d1536028c59283c7000626b427182dd012a012c565811f15da035406e8b05032e04ec0aa815182662b7209dc04d15da065c0208bbd074e2e64140805515fe29dc0c3859282170134576808300f2004400e8433087a10fc23f8581160a05b40398b2b16462bfc53b813701cb106407240d5800a0004026804b1596031c1a2834901fe2a6c0518b25078e000c4d684e309aa0b7408f810315da0d54041801d0bee13342d7813901aa10cc21f847f0b0217cc0b68b2b1646106457f40d58b96013404a8aed0bea0bfc58285e70ad611041f98414814713542ca408d86660352027c3470bd50006147828b000a031c025804f000217ac1a38acc80030014145828f00962b3402880ff09aa0a3c14580c705ce00141aa811f068e17445778adf160e04cc000404f81fe0014145828f02062a72000c00104ee15aa002c011003e001413683ef01fe09ac19a810b00130cc40cf400581fe001419a8598800f134c3224005800a06dc063804b000e0d1c5404007800a031c0db82e701fe0d5402589f909aa2a04545811f000e29a41638aa7047e2a4402d8001832e024c0208001173203b4027856101460124004815101c5001e15b8a91011a00ac54580410b5a2a12002c0c7036e0b9c07f804b051e27ac1a3800504c2001c1dd831c800f0a944f6813b009627ac08f82b70082001c184809713e10c262818308800f0c1c00342a580aa016c4e982c713ed001e4f781330276012c4f5811f008214a415683ad067e139423a808501060fcc226847113fd00160db828f027603fc26a80c7009627ac1a3811f13de0b9c00f801104de0a9423a8307082a0fcc00289ed009204cc003833e854b0cc408585850b3a19020dbc585049e03fc1aa80c7009a007c0088113069a2a8426a81b707760c1417e831d066210ec2af41b7809a27d428b84d5009629fc08f82dd012a2a24020801f002206dc1c68b990a52144c17c8bbd054a0e1c13682b7061211d420a83f3016204cc541438787ca2a0c01781330c56053c0aa80ed039207440ea81f904762a5a0dbc387009a27d428b84d5009629fc08f82dd012a044c2c2839f0082041429a8b990a522ef415683a907020e0c1cc832b02e2152c026804b14fe2a240db80dd150604cc0aa453580f20134008805500b6299c54f82c700e1145e0268a89032e2a3a1c6c085009a015402d8a670ace2a7a1a6c53501fd0296052829a833f161427140ff833e03fc2d9801b00220e6432f419f818e03fc1cf83c90b650006049819705e6067c2878001008509e649a811909c507f608984e282370214041801f02ce07f400540ff809a03fc08d8aa305322a8208dc291051e2aa207fc04d023627d2079c9b9052a26b2063c0c7069a145c13c80f3051e0a2c14880ff0b7a2cb207fc27901e6031c28b829105160a3c001804b0082007c0088af913922cb456a8b0f09c6024c07f83ef15ca09b401782b7088a0b3453e81830b7e16b2079c0c7069a145c13c8003009a012c00f8011071a0a5c14c8b25159e26e42de80f315c203fc27183ef161209b422282cd0bba060c53c438d827e0134001804b0082007c0088ad1166e26f414a8095164e16f457180ff005e138c1f7826d16160adc2a58445059a065c5998a7b05b21702112c093009a2b5c53a802f03060e3411242798a2e0d34063804d0b06169c13c8a53027e29441498a43009a285c2de804b140e24ac5288041003e004407f84e307de09b451882b70a960b342228097032e293c4f082d9006a17060c184c78b7e008a13cc5830b4e012c020801f0022131c49a8a0b144a29741438a490b7a286409980ff09c60fbc1368a37056e0b342228097032e279c01a818304f216fe2ee80db0c15131e2c185a700960a341448a09148e0d0c2de89310106007c008801d09c60fbc1368a35059a111421b860b098e27922dec01f0022) (ReplayFast.packedGroup 6 0x44162857504d901a62c2858b003e0214032806f02ce0044034826a80df162c00f801104d62d9c22c4057820a008a029c0530c19008e000809d000a015c148828f01de01bc57c807302462c3c0498107032e143c296868315ca079409981d10162008c2bf8b4080e7001402b828f05220004077804f16822c3c57c80ef013a024c08381970a1e14b434184f115ca2c840f2813304760512037c06f00ae000407780790afa17dc0f8812c80df001402b828f05220a2c5968001016e021400f801100de09ec1a3834b168213341d985b90a560ba413783bd081a192a037c057000a0a3c148863d00cf134c02fc5b905d20f0a02bc00100ae03c400283430bd6017c0918627041a17fa02fc63d06e607dc322405780de00140008a5d050e0b6c52480c300ae029c02f809d008214c402a805b13ce296c163806680bf02e452e801b023e045c02f858714220ebc5c6405f800a29741438a490172031c00080b7010a047c2c382790b1614ac1dc4057800a29741438a490172031c000809d00de0b6c0398a25010601e40e881d5148208cc27283c9071e017c5088057022e28dc532809708ee069205cc00514ba000404e806f05b602e2061ca25032e28da05cc07900e604b2053c097146d01ce5128041047628dc5208197012e075408e85310b96078c2e6406f800a0fd407680790252000405b8935144a0464025801f0022031c037823b146e290427181d50b160fbc0d4826d0932129c5ac82cd03ba1694304406f81da01ca034c2c309c501661be85ea80a30df40934043818e138a011c11f068e0382002c005009a010c0118b0b05322c22011c04300460004002802d009a007c008809300a203bc02c813f032e041c28785110a2a1a0c1428501025e04cc05883f300d209bc1f28181029901a60338079002209840378175036606d411b8475024e07dc20a406780f20044038405980a203bc049802d009a04fc083850f0a2214b428c8285025e016453c829914f50166099801f002201640c182b7029a0f941364059809a0074034810b02ea05ec06a827f15b10146026804b15a20a645674043804616140008005009a044c025810509aa010c0778051159e2b0c55880671592016405c8a7080b3012c02680ef157204140168079008201540c180590176029c0a48ad305f20b742a64059830604cc0cb80fd00b208dc28d82f9177a05240aa81c903a207e205cc079002204a403883c70b75019e0828079169d01660c1806680870014000804d004613540828355005a012c02c80950086143c29680c301722b0c04e84f10a8e2c0c15180d1078a0744586811f01bd030e026802d00962ae4574809d0096013455c8095020a172c02080430a1e14b40618aeb0332047417982fb05b2179c11282c715e1030e025804d157208ec06882a303a20f1406f811f15ed02e604a85f70b9600b4026804b032e041c28785110a2a14b434182850a02030c0e884b9099a16dc15a80d101aa04cc05880b91592027402383d307f60bb423b820b036902e63418197026602c42e5804101b60fec1e983cb008e053c05c85da81b70bb416f821d05e50356026804b15622b6c04e84f081a3020c11d822c818717840f081df0ae10166002804d0046135408285f706aa093c5798b090536065c04982b30b6e133457084b903c9008e002804d0002008c082805901de176c10385e280e701e40934059809a012c2c78ace80470dd414c82971649001600080050045014e02c8137001d008e026802314a6012c503809d020a0134510804b140e01e4053812714aa08ec08f8a31147a29440cb809703aa0b742e880e28047013403c801f0022014c18f836906420db4521826b00460e6c096812903ea193a011c58b009a008a029c04d0096281c07880b700a601cc4f0892b022601e4008807100de1114271804d059629441498a4280e701340258a07013a13cc50681170756030a029c3550a5618da002c001009a012c503800514a2014c5298341052629540398a42818700cc08a80c280e7031c0268a210096281c4958113016e0214041807909c6162c518852b032e0ee4039811700be2832063c01f00220e642da4073809a29444958113016e020c0208011003a138c2c583ef146206a40b2809716b20adc21b854b059a05b452789e114560b64019856c80a7013452880050096281c510892b0226021400f801106aa014c06e80db078e0f1452a82dd09aa138c0398445088610fc21c826d0446290c52780e50572105431a8a3107e60c1c0cb823880e70b740268a2100e6031c0cb8a30818f031c0268a210106010400e8b99177a08c40b58a2a818f020c026801d00b2016c5158a4f084e05b2039c04d012e28c2029c105000a0fc41cc837b009a2944495811309c6014c2f382ff0bea166c2c08a430572293a029c5f7096e0134041801d0882111421b85ef0bba17cc0b683cd145605f45ae4049873611ca011c92b03f90016026800500460414529402386be0d8c2be864e800b013403c857914a615cc1c14001800a000406a80ff0206008c045403b93ca0a1c4ef4037945e0a1c51a40238002001407f80c7010601340258041003a0eec03980d102a201240898a43140e27d408284e3023e294401d82dd13c2015401b8091057a28c40cb8309004611dc0ba817b14ae28ac212816c8093)))) (q (q (ReplayFast.packedGroup 6 0x122c1a8413d827a05aa157c10f002b005415742bb8f060ae6101879c856f04d40bb80a8855f0094136414984860522151c43505450ab621f818a85530e4c1d781a6854f08443bd4199857211e2090c2dd02420662052c0a5099902160428730854b112c0be408583d6021437a417d85a205f2151c3d703fd00761ca801c82a7054c1fe417d82fa0a060ae818a80e301c40c8427f895a12a419681ce841304f40b9409d888a027202bc20900ad09e601f8b77019907a6262846703d109de386820d107909d603d807d08dd09ae10d8694847f08fc47242658ff600cc404426184be0c640b0424180c6090c014421984320f64121816e847f22d410b887483af12cc0eb8b84845b08b411f41c58482070a086c3730219070e0e181c50051092e2428322847f22241108840847b10c40e781c3005102461cf8090847308044504233842e1aaa118c879044220ca116c21f043620ba112c895040223220d7c4b3035d024604884e883cf0d9c36141e583ce0dbc0f2421d86f21a320fac36d03e907f61b683790d7507de1b183790d0107d647983670d81079e47b83650d8907961ac86ca83c72b34502828f1595077641e86b301ba2342077c31101dd07461e68556837b12cc25c8872836f046c26641b1889611ec5c240b9889202e20d7c4bd097e217200dc3df0035041e1278106834b096c0b0419f888e076a0ccc199012e1ed20cec4b70972214a0cac4b709722152077c4b901dd061e2668b5b07d106061058684804300842d1417d879a107a08fc4b7023d044e089817882db0c041e1416791a2082c3d840c7861e073c0b780b7018d05961d981fa82a30c441d0834e829f0a8420e414985de088a0a2c25316f104fe00b802704d504ee12e816e825f14f42674129825220541b4880282530dcc1b687fa823f0f4422480e2823b047c1b483730239001608f836906e61b1400288f6823f04a41b6811e825323c41b188f8823f0d6447e411d86be23da08dc4b3097212d4436411787a2112420f4115897212dc3e7411385de0eda051c2ff014504361bc83630d8d042e25c84b71069042622584e8820f0c2c0b1410584860862081c2fd077904065ad84cc81ff0e5418b81630a56090c22940fd841e1b6a07dc43f090103e62a2855a81e30a9c2c640db8422036a077c1bd067503b612c852481cb084c37b40e384f60d8c26885b7056a0fea070c4b50fa1037e223848081b7083c37040d98422080c2fd40d5817e1502001c3d1096a000a048c0910b9103462d884d2818f093c19340c3970e0ca205cc27b07f501560378054814f112c3cb409d84ca05ba048c1e716fd023e22684ba80b301a402c408d8fc6081c37e408b840619aa041c08304220216101871c81071f7410386f480f3080c108871680e71bbc10387d680df0844101872280d3082410882030e25016e3ef82070ded01660298057841a080437440558fc2081c37d40538dd6081c3e9404f811e0e2a016c4b70059012e017814880270e6c0094047886a1432021c2f703560222020c301077900ee2848b4a806f0d5c10082070e5900c610082070e5d00b61ad830d06a1008e337836d0cf5007e1cc81a8803b0c5c0d3401b87c200a2008c43707c60aa40ac400788d2021c235400586ba0d841b388f880070b542674001809600140018001000e0a441478ad4800f012c505828d1411000603c803106aa012c0018005003e0044003800109aa0414501801d07de09b4166844513aa28040c1860f0bba006c305401d8096000c0868005000e1614021401b896e13342dc853701f100060028003000e0004016828f09aa012c55d80c70b0a007c0088ab302662b1404981970036166c1f7826d082a0adc16683f314e602c428e810a8037012c08684e2800f012c09d828b051e2b32001c0050046001c001828b051e00741e2801b165d00760118057077d006e000800301de001402b804e8007000405b80050046015c003808b09aa046c042801f070212b41cc8161062e0f1400d828705b6292c08f8347003a138c0018437047e0424522401d850e021403c801f002218bc11a8a45057601c401d401b878a021400f801b14be291c08f82e7068e08f431d8003046a29641c48b8d141d000e00184e3087a11042228641006e105430583f303620402004c39b16e1001e020802309aa002402b8355000a000400380ef0496011c00e8b7b01f5011e07785cb005a02741e2805904ea0d1c57d8ae7008e143c0838b10800f008c26a8009049e015c1aa8005053a0acc2db80d9078a297c1a380068083046c01184d50b0a015c0208053070a0cc4271859b07de1052029c02306aa0024127800101de0a7415985b71446135400283c514be0d1c31f864507f21332020c0570ade0012019c30f064500761aa83c30bd9002602b802301160024002828f0046031c1e2801d05b6161426a80330b360b3416283ef082a27644f489d713ba278c1f9811f0266025c0cb805b067d00ce08d84e2803b031c00f801104da046c2c285908013001402b80230002027401980090116007c008801d04da1044206859f05fe190413d8654803b0f14048806505b60a3c041801d056e2d9c222843702da01540208069143a28e45198a27011a047c11f805280d301040ca85a1098d0026037801f010a059c0118057001201a2037c085003e) (q (ReplayFast.packedGroup 6 0xa840ce41d7843e21dc103872a81ef03dc44282070e6d02960ef8347081a07640eb80a5059200da052c221081a076420780a5088a077c0eb8347099a16c42cb8101049e0e64073815d08420a7c16741d781ee1acc470888511a2075c41e40a5814a08861bc836300621a9a07bc20d04021c8a052cb47073210340ec81df068e03dc0e78161049e0404052822281ef077c1a384cd0b62162420680b7044203da111c21f11750296252849b099a16dc282825505a60bfc052844704e6102a110cb47081a07640ef81d1043e22f41108830843f0834100871481ef0d1c26685af0aaa16c42c4821f01ee09da10fc765041a236a07bc21f0d66077407b421f841a1d1433b87750eb2155c10f8489098501ae222806a803b02b411184ef0039071625380b3055107061718231043e080441141a38972232c43e86af0c5207040e28315034506b61d781ac844312e426685b70a0a16c42cb8187079a029c22581b10586088415b42bd81ba0af426141d983b20d32162c741041a22e20ecc2010589068e2aa80dd0986076409981a30162150c00783d506260a0a05fc0bf11ea0dc4364439187220e5c36a43a7816e0d7216fc74d05be1d52136c26d119d0e8625c84b510c901c600b807081c312e4070438f896a0e3a1cdc39b041608043c3439b904208143c44397840a1ba21c8c213040e1de21c7c4b70972215a0b8c393092e05c2114c44509bd06f611481bc871b039415688ab00150e2e1c5820104161e721c5c7a5040a221a087c393021d0e261c48205040e080c36a438986361de410886d68637084c10786e883b7082c3c6417189460ebc0b881da82c70c6c0b142b985721e0c10986fc8573083c15c438788860642177c20711050b161038732855f084438f426d841a1d5a10ec39309c5007600e82ef015905e61ae82af003902b618b8395021e02b40bc41a9895a136c18b84a8813f027c1068213040e1e42014c0c90051034e1cc84a307be06a413680d283530b140d440c586da0872014c0c500510df6108881a86f70dec37b82030e3d0dee10382110fbd079e0f38766856f0adc23c426b873610a2096c49b039d049e13584f4811301f4093405180a204b2021c12501110006000804286430004190433180020cc200dc00100350c460008310864b00041924241800209020e1c001038508f6000823c81130004044431b80020c6a1a2c44500110b661c9834481e3096416c8483090a03c41f3437581da13f21b4c37101da03421b0c07506110d161d783c883b70ebc0ed425b872e0e420bdc25b02f5028e05184cc864f0a2c57740b987a202e20cfc367068901060208327073e067a0b0c161039d007e00f81ce86bf0e645b8401f894e007a1aec3950a4105862538160868312d4224834081cb10fc28f40db81b603943bf4029800200a21adc0bd05bd0d1e25b8346815f0cbc0574177899e16c42cb834102ee107a1acc2cb09ed04be25a812e86af081c10186fe83cf084440c40bf86b6079a021c0610085003600680bf0e510d3e3d184f9022d09ae098840a81830c7433c80c10d25093610382130f25085e1e58556801b003405fc2170e7a088438240bb817602fc34440bb817602f43eb42178436085c38840bf849a1c5c05f866a849b030405d86a482e309340b8423f847e09aa1a6c881041a1c7a104c49b0926128425382088697023410182110e49043e087817886931f6410386f0868f12e4259885e834b0e740d242f3896e038a0f2c1fd03c9026604c84f685270a4c1798291051a0a24523429387820d1c14b829314a10d1e592829914850b6612c836b05b10d0e10b8342868b037407b43438382130a1a0c47b099d0cfe143833e807702f401d82de867f0f2c1fd43058886062a0c9c305168902d605a8192835706840ac81ab08e10086010847883fb0d8c0fe417b873a058a032c06502f629b2184c435061107160e085aa830713141d8846503b5027e04f86d904021b5a04fc20b013d013602681c480cb01940bd8aad03062afa19dc24916d90b9e03d8126837f0b9c0df80bd01821a420dfc6bf01761ffa0d6c1ad037d0cce21f82d086630f6c17842d784aa0f3416b855686231384188852f039d0cb621b85a8864f0c0423c432588b610ba190c1c3039d03de26980f70a6e16e218fc20d04021c6a065c0250032032a18ec31d017a02fc37e431d8ea202ec400431184be099c19b823c861f112423c42f1888605ba0ebc221038203741b381d685570aac24642c78192073a119c2c7020908b61168233043e08843514007800e11c417881a086130f5c0b74307887206420a6c54f02990bee202840085e70bcc1f58a4885e70a1c1458a5c85db1e9c100879e84d721ac46e8217114508fe11f88390442220211fc21f043620a2119c22d04661ada116c26b0d4105fe116823e82f705ec0bf817714dd05ee535817b155d0bae17582ed0dba02fc36a42ed817602f43be42eb8cfe199c060867c85cf19d43a780bf0df109ae135869685c7214444a821711910b7e186835b06490ade04b82b685bb1ce439e808f0e690406080855a85b7110c291406380c2018c216406b80d60642097c3d1089204ba0ccc4490332107216cc52509f90b5600b841a85a312b426d83b4859b0e8c27442c98aba0db408042c5807e058a161c44b083d05ce0d58172857b) (ReplayFast.packedGroup 6 0x57e2378061045e196430886250cca198c0bf815e81db238c10088b080fb044411f81c101da142c45b888d043623aa03dc07b00fa11c20bec17d051a0a6452b417d94c20a4459d40c382fe07040be811b018505de11f817f038205f412b83290aee0b9415885b9099a120c1f3416782ce05dc47d417d82fe0db40e0417784a6095c476416784aa095c4734155878e147a0a9c87101ba24120a8c4db043903fe5908a41051e2c7a056c0ff015904e609c8a408297136426f414794820a2c58f414583d6027a003c16b000d050e1f1815a8227044c0d3413b8a161d82079c0f314f904e659082951631042e09c810b05160a5458e4139962e28ec1478b148047008c1b783790ea504d62a481aa80a70c440294121946e2c3c1478b0a823f037403240b18ad202c40cb8b128233129c18c8029039d042e51e8287147d03ce14c828f14f503060f180c101e6281a084c309048210b2083c05d01320e1a003c00703fd03ae03e81aa81af2864572828f15c500fe01f826e819b289457a828f15f1011606b8044804b009400c80cc81cb10241248b6b0675035e06b8295051e2bb206bc32715e5030614a828b159d02be14f8230813b12e41ba405d888a073c02e84a50275017602e81cf0642129404e405384c20584133823c8007000c029405786da015a053c37306c62012033c30100cd015e1b187f680a7015c02940a589b613140e284a8812f0f341f381070505024e04f8069834601740cf81cf04c2099c0e1405380a6000e0f6800280a701a40294003812e024c001820d0095025e10f800281270de4001404b86c619c201dc4db07260392018c44b0362029c084812108f100b6060831d0d85003e25c82c880132ed40054003815e000c004884d0d3e216401d870c8013000c0078167001e0024018838f000613342d7857b015e14fc0258181071e13342d7857b0aaa0374016827b04b5012e01881dd11be09ec016400f8006003c4688201112d003e0578003001200c41c784cd0b5e155400784cb0702012c35982010d51012e1868175099a16bc2bd81c901ba00b40758a0b156a2b1c55e81970272012c29d868304f602c2007c6c1118a23cc1a1889280130154001c0930736003c0a88031071e13342db82b50b62165c0888093015e110c20880a50006216c04b88568007000c34e835b0441000e0a2830d088612bc1e882f30172000c2278843037621cc0e78009016e09c443140978502045a007c09702a200c41c784cd0b6e0ad42d88589012602bc08c810b001e15740ed400f871e13342d7857b0b6e0ad42d885890d32185c30c88471092212c3c58187079a0674179827b028e050c22883ff02aa150c007831501ae0d4208cc38f04a20b24052410b82221624085855d0d3621541ad8708821710fc42480e381be05f2052c8471096047c4274093812e038c0a8803101262d242db82b50402082c052838b01721e62049c097041a02bc07181510062042c22184cb0702062c049815d02321d6c097826c8233037401c410b82a200c429380e382a212bc0718097169212e405784cb0702104408c810b009204aa085c5b1022208341648755028a0b12049c1c902ea110c0c5815d01d62ad45638abd141604cc0cb804b012614ec17c86830aa202c409781b481c702bc01b40a5841608043ca4097821602bc26685b10b12025c419855d1072103441a810b099a16dc15a82731075025e2658097014a07e204bc0af0996042c26685b1070216dc28282b50b12038c45f88cf0aba0f44466827703921044469830f0892025c1fd828f1431038e057810b099a16bc2bd85b7056a038c35686b1061a0f44001827b07fe074c01640e3815e042c26685af0b6215ec2db82b502220374071813506b600b413d8734826b230c05c88c681c7104406e84cd0b5e15ec2aa85b10b12038c016827b0aba2362071c0dd1182230c1e6827b01c60af41a98447089e08541cf81fb1191025e1e88153025e11241a0830f026a05dc04b81b30a9e052a14fc20d04021c0a13bc7e904221cba0a9c3d108a2054a139c0b9082220fa12dc8ff0d9a0d0c45242218e1e1c1c05c870a815f027c26581f9015e04ac07bc43f095a0e645b8822f071a1202057c4cb03f2096c07b84cb015e0e0c0cf825f04ce088419b811905b5067e218819f05e2129416340af80ba110c256839916e21324139825f04ce0fb411081c303520cd40578119095109ce218819f0192058212dc0f70a4d0946434886510ce02e442a424d88920cfc18740f186d603c2122c4db04b5088e102831a815f091405741a586320692110c05d0479068e02e8310833f017419840b9898202e20cec251079e0f9a07bc0f702a3132c0fc4101849a1c5c10286dc81ef07ac052c1ed006100e6111820d040219aa018c0a5021a0fcc052840d03be00c40ce84cd0b6207642a980368063067426685af0af616c42cb858903b203dc2ad83e909f60f341278039020200c41108223046205440cf83a7034508c641082070e09088e33682070d450886398820710fd00c6018887a82030834100871d0e061c643358151063e0e9c0cf40a5813e12bc0528221068a040210fc21f040e00c41b3866c843f1a8c1b3887a835b19ac1b38718833b12dc25c810b04022092080c40f014a13140ef840d035a03dc0ec8b4703ae0bfc12a82d70202))) (q (q (ReplayFast.packedGroup 6 0x84c09181f6800f000c15c840d000e00a4001838f099a16c42db8597056a14140068015004a00ac10786df0dc602e4372402b80aa066437c40258426084402a81990f0100361c78237001a005600880fd0dd9004610982a6801b13342db8505056616c419c80a305fe0a7423e82c10056066c0c2804f042201541878780800f0f5c184840d09b2000c25584cb001a13240038011002a04740db85b102222ddc09f824f038e12a41858323020100561eb8317072a06a40598112802310440068007061200a4206843507ae04d40f88b6e800f10d42558151082210d41eb800d0612004409f840d000d004625584d9086a091a006c4cb00220d5400a811d05b2003200ac011002a000c010c3730105005621a84ab06bd004601484cb002a00cc008843507ae0c24206802109960dfc208838f049e0d840148003099a07c4012803f030a0482012c5b7056616c408882bb05d60ca4012401182460042019c015086a0b4200ac00d095610d4014835f0822103400181f10066111c00a4033871e13342db850500660d2c111808308f20bf436d403384220e42014c00300b100963d587a903261eb2006c43506120f5c09f8b77004a118c006816b0211009e1b68032804b0a8c023816b010e152200fc43305c1006611581e8802f0c5c0b880a4802b08ec5b781648027041400a810e800f001c043813480230e0416c400383de000c0f58024801b006400b846308c205ac11a81a0800705140f581df000610e4006801107ba131422e8126802300440a281eb03be000c21c82e1001900462658415028a07ac0ef8003001a135c1848011070e0b2c16d4011802607ac0a281df00060c2421c845703da007c0b4801104f1004e0a281eb03be000c08383088023097c014400d801a1044008400d83d6027c0f58013002202c40f7817f0006136400681ed045a00ec07b826b03820dbc05e807d01a1004e00880b103d608bc0f684af028a10fc07b803703b200e403b825706de01241348155163100460f781eb0026000c07681eb03de004c0018035002207ac0f78013000605fc02680510886009c01e808f0b8e165c0c5815d022e0112013c003004d01362068010807b000c106876e802707ac5a381eb03de004c008840d061210d401e805d00d2026a01ec43509b212bc04d83870a66011c03d835909c5004e0f58011086a0c24009805d0125004e009804d03d60044206811b099e16c4088806307ae10d4184809f070e14cc01e80470356089403d82f709ee0d6405a825d0386031c11c401383d607bc008840d0612018c21a801300a6017626c84af00c9004e02e824f016e030c3df8447008e14cc009404d83d60184026888a80c307ac008840d06120184049805d87ae10d404f838700ba14cc07584f680c307ac0f78011081a046c26785af169a0c2421a84d9095e0184032c33709c5018605b824f0186023c17782dc80a3000c04d4027804e2222026c2070e79011610088ac806b22d410088e4804b00941008027840e1cea012c727041a2222010c0a105ea0562008c1ef0022105200fc4390315006e21b814a80270c1c04f4011816207b40f58011003e0094009801b04ea014200dc027039e126c252840b011210aa009c1eb003e08bc0f7804502fe01dc0588025073200441f981ed095e105c0b0832b006a0054074804d088e101422f84ff02fe08bc03a813d023e0194009801b035e13ac01085c905fe0cf4448884502f21ae2026c32b095e04b41ee804d081501160f58011004a007c0588027008a0cac0f5835509a616dc282800307ba12bc0e7849b009a102c2238b4705a6075a026c3dd09b2101c098842b024e056c04380d6808b000c01ac1a5086e098c0c7823c804f0e640b0402583de07b41c08010803f00440f581ef03da07341c08335045e007c001817f00ee042c201840904fd007e26c83dd04fe102411780ab066a0114060810b03aa02ba00dc1530da1004e48380dd0da5004605881eb03de07b400d801f045e05240088269028e100c20384090026000c0b38a95163228ec58d80f501e5004e04f8439024d00460e78011013e039c17382088023052411784370026027c0c8806d038600940088407028d00960268186803702c40f681ef03d60734012822f00360184001817f006a009c16a807e806b07ac11781ef03da02c40e6802500360184001817f00ee10c406483f3095e07240728147065e0bec01a406181a602b41cc808102720182040c08107720f22030c4d9073212bc08c802902be0bec121814302b210e4173816a803708bc0648431095e0504001817f00c2006c066802700ee01fc19782fb0952102409580fe80ff051c0448b6c80c30184073807e82830f7421b818f019a04e60a08169013d037606e8874806b026401a812b82fa03cc1b28905120e112c48140f38d9e1b4422586d2819b04640bd8028804b00940f280cc81af10e409e40cd845e052409c40b183d607b4095409b83020bb2032cab700ca09f4560403581ae048406681330162150c142803f006a026a01fc0f313cd0096012803e82bf03240b1414782be05dc0a3415f962a28ec1488b1880ff000c03f808102bd061e0f280fe82ef0a5c1448a3c829300340e0814902ed05e61a188e8829302f41164105820a05240bc411f90821ad43d3811f11a90606102820b1111) (ReplayFast.packedGroup 6 0x425c801c8003001c26785b1022200041088203004100061228491091e141c19682ab00d6000200cc01b000d0036001800d002a2dfc2db8007088a0a941a5844501c5003600180550006003400c801f096608dc0118211040e1f6c04183a30ab20232011c4b3004602141d185590695008e37982030e35003600c801f000e10dc26c84df16fe16bc5a685b1022200941088023006e0032012cb7f0b5e2d342d88111099604a4012803704ca095c3fd40258aa61fe2006c00d0e95008e3ae874906e6154a00cc019000d007e00384d9086e137c00c8123003d008638d800d0e2d007e5bf85b1003e080c03980c50aa5007e259801f042202ec03980330a821f6a00fc4b30dd21c6c38b80d50cd50076004801c80330914248848f065a141c2238090801b095c013400780060164002801903e2001c08681e1001a103c003800301060d2c00f82030422019c38a401f800600845a4801d8f9a081c373400d83e2000c003800d01060ddc01f8032801b0034003801d0006020c1a5801f096213342dc82e90042080c108816d0e2900862dc82e9000605b4017401f86960084101821109a61c542db801f0b71008607084cd0b6e16e4017801f8a0a0ba4020401d801a000c00f84d300aa16c41e685890aae00bc101801c8033000c1bd400d801a000c002837a801b00341b98019000e08dc1088084803300340038003014d00360068011001a000c00bc701040e1f9a006c007046e00341018211010a005c38a8b850b720ba40b68020802f001c11b800d042202141078b850b5e2d3400b80190db610fc19980370e7d00660038237001a08440428b850b720ba42db82b30b620ce42c48022801b000c017800d170a16e41748003000e00840b68082801b2e142d78b4d002e000c0038025001a1fbc21f8018804b2e142dc82e90b6e0acc2d883390b12000c0038023010500661998038802f001400b803d000e005c11b82030422021403c80f10e29005e0038003099604a400280171022206c3f88b8505fa017a00bc003000e00d2009c349096e015c26685b10aa601ca003c1e1024600ac0018007002608dc002801701b6079c0ca8175005a133c2db85af0a0a2d3401d82110ce6180c30087550eca0d9c0188019004900ee001805a8033060c00c8042802f01241088203000e00ac2568015005a00ec00b806f00121c6c0d68719079a03ba01dc02b00920054016821107320d1c26785b10b5e162401d802b068e133c2d78b4d0b6e14140098049002a00b40018045041e08dc0234045842206f415c8747099e00b42d880450ee501260158003022a133c2d88589002a00b402a81d1005d01162c481d08057048c001800506f600ac10182110012012403c809d0e2900ae001802f00660da40394007805600540918003000a0114027802d000e0e3c26785b10b2e0134108804b0eca1d8c3a0814f0ebd012e108838f099e16c42c485af073200ee1aa803b00960fa2026c045009e0e3c26785b10b2e00140018015024600b40038055009a205c3f8814f101501360278045071e133c2db8505056a16c42c4804c809f00ac09181fc809301e41b8803e808b000c0098005037a133c2d8804503cd00ae00a81750006004c11b8005005600b402483a1099a16dc15a850503ce014410182110ec61d043b2830f0892013a028c4cd0b6e141415a88170fe21bdc02a830f0892081c027c3d1069e0d0418183fd026e02a2024c013002a00ac016800309a616c42db8589056a1414022838f009a084402a804901f101361c78015005a000c02a80f9049a07443f9404b8396025a024c24d03a21d0a023c2110406004406c806f0bf200c2022c589008a08443b682170e8d011640e82170fe900ae0918003000a134c2d881110056158c022821105bd01162b1868f0ffa121c403402b8006048c26985b102220114108820300f200ac38a4045822201cc015868b022200ac37684550fd5010e0c480428027005415680fb031a10fc092832500e205ca008c21104061ca2003c317000e004c008403f8422022a01ec203055d00b6256802c807719dc1b3875880731fb401bc0df059900d6017807301e2020a019c669040e1a22017c6ed040e1f52016c4d90872091a015c25904960dd2011c217004500961be876880470dcc08182fd04aa07441d183a5057e089c14d401d84221c52002c0050051005600183888023001c1ae400583c20012004c21104061c0a003c0cb00390016014823700060f94265800702ea110c0c88305081a07c42088009019e008c00283850022005401689fb15522a345498a87012a00bc0998197029a06e2011c0090052001c221841103e2000c2558151004600b405f81bd099a16c40888025042204ec3a840259002142c4074023800600a4003844303220c142068009002207c40ae84cb004a07d4097802b0422008a015c36d0ffd00960018007081a00a4182815d088606440f880090956054400884d30b6204440128055025e06fc3ff850b1019002600484110043000c1a54009800e103418280090006008400ac15d002a0574012c203042201bc0978720802b015409780151026019c3f94021800e110c0c8801181320c22004c4430956091c0a884d904320022006c0110dd9001e20880070052000c0068020802b0dcc409400d801a048c1bc804a801b)) (q (ReplayFast.packedGroup 2 0x2c22184ab05e2138c16581908017110c24f84d9092a127425084db001a2ed4005823303210036255816f09ba12a2004c44116a9001e1ab87e504221c9a000c00300b2000c0038001073a12b40068389088a2dc400880168003004c0008009001e01e2009c001003a003c039400180aa00641c4801300aa) (ReplayFast.packedGroup 1 0x2903e6000c003800500060dec001805903c20002002c015000a002c1148413001612ac006800906fd0036206800d07b2055c1f68292801b)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16570 : (runProg 6 (evenMask 217) (s16570,get4 s16570 0) p16570).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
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
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h64 h78 h79 h80 h84 h92 h93 h100 h104 h107 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u92 (R u84 Z1005 84) 92) 116)
  have u82 := (R u116 (R u92 (R u84 Z1011 84) 92) 116)
  have u88 := (R u116 (R u92 (R u84 Z1014 84) 92) 116)
  have u68 := (R u116 (R u92 (R u84 Z1016 84) 92) 116)
  have u94 := (R u30 Z1500 30)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s16570 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5379,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R (R Z6750 u68 68) u82 82),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,(R u116 Z2640 116),(R Z4097 u78 78)⟩,⟨⟨(R u71 Z326 71),(R Z5515 u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1814 u100 100),(R Z7048 u104 104),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R (R (R Z2928 u88 88) u104 104) u128 128),(R Z4775 u107 107)⟩,⟨⟨(R u80 Z585 80),(R Z5808 u107 107),(R u80 Z585 80),(R u80 Z585 80)⟩,⟨Z2044,(R Z7668 u104 104),Z2044,Z2044⟩,Z3326,(R Z4951 u78 78)⟩,⟨⟨(R u30 Z1087 30),(R Z6440 u83 83),(R u30 Z1087 30),(R u30 Z1087 30)⟩,(R (R Z2292 u100 100) u107 107),Z3757,Z5203⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5418 u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1566,(R (R Z6811 u68 68) u83 83),Z1566,Z1566⟩,(R (R Z2744 u54 54) u61 61),(R Z4406 u93 93)⟩,⟨⟨(R u1 Z398 1),(R Z5565 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1879,(R Z7153 u104 104),Z1879,Z1879⟩,(R u121 Z2960 121),Z4812⟩,⟨⟨(R u7 Z725 7),(R (R Z5976 u68 68) u82 82),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z2151,(R Z7787 u104 104),Z2151,Z2151⟩,Z3384,(R (R Z4974 u78 78) u93 93)⟩,⟨⟨(R u7 Z1145 7),Z6572,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2402,Z3825,(R Z5234 u93 93)⟩⟩,⟨⟨⟨Z88,Z5441,Z88,Z88⟩,⟨(R u65 Z1689 65),(R Z6852 u68 68),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u126 Z2815 126),(R Z4610 u107 107)⟩,⟨⟨Z459,Z5611,Z459,Z459⟩,⟨(R (R Z1950 u46 46) u54 54),Z7229,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u57 Z3032 57),Z4864⟩,⟨⟨(R (R Z859 u82 82) u83 83),(R Z6120 u83 83),(R (R Z859 u82 82) u83 83),(R (R Z859 u82 82) u83 83)⟩,⟨Z2196,(R Z7843 u104 104),Z2196,Z2196⟩,Z3498,(R Z5006 u78 78)⟩,⟨⟨(R u57 Z1248 57),Z6652,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R Z2479 u16 16) u64 64),Z3875,Z5305⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5487,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1755,(R (R Z6877 u68 68) u104 104),Z1755,Z1755⟩,Z2865,Z4722⟩,⟨⟨Z515,Z5649,Z515,Z515⟩,⟨(R u7 Z1990 7),(R (R Z7547 u82 82) u104 104),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 Z3207 126),(R Z4931 u78 78)⟩,⟨⟨Z1044,Z6284,Z1044,Z1044⟩,Z2249,Z3645,(R Z5033 u78 78)⟩,⟨⟨(R u92 (R u84 Z1425 84) 92),(R Z6724 u68 68),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,(R u121 Z2548 121),Z3990,(R Z5336 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5390,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R (R Z6759 u68 68) u104 104),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,(R u116 Z2647 116),Z4194⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z5519 u93 93),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u36 Z1820 36),(R Z7100 u83 83),(R u36 Z1820 36),(R u36 Z1820 36)⟩,(R u57 Z2946 57),(R Z4785 u93 93)⟩,⟨⟨Z609,Z5828,Z609,Z609⟩,⟨Z2054,(R (R Z7713 u88 88) u104 104),Z2054,Z2054⟩,Z3337,(R Z4960 u78 78)⟩,⟨⟨(R (R (R Z1123 u82 82) u88 88) u94 94),Z6464,(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R (R Z1123 u82 82) u88 88) u94 94)⟩,Z2310,Z3776,Z5209⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5425 u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1586,(R Z6821 u68 68),Z1586,Z1586⟩,Z2757,Z4437⟩,⟨⟨(R u1 Z405 1),(R Z5580 u93 93),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1903,(R Z7163 u104 104),Z1903,Z1903⟩,(R u121 Z2964 121),(R Z4822 u93 93)⟩,⟨⟨(R u80 (R (R Z806 u78 78) u79 79) 80),(R Z5996 u68 68),(R u80 (R (R Z806 u78 78) u79 79) 80),(R u80 (R (R Z806 u78 78) u79 79) 80)⟩,⟨(R (R Z2162 u46 46) u58 58),Z7800,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3390,(R (R Z4978 u78 78) u93 93)⟩,⟨⟨(R u71 Z1169 71),Z6592,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2423,Z3833,(R Z5268 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5467,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z1700 65),(R Z6859 u68 68),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2826,Z4650⟩,⟨⟨Z486,Z5616,Z486,Z486⟩,⟨Z1960,Z7258,Z1960,Z1960⟩,(R Z3069 u107 107),(R Z4873 u107 107)⟩,⟨⟨(R Z885 u20 20),Z6208,(R Z885 u20 20),(R Z885 u20 20)⟩,Z2208,Z3506,(R Z5013 u78 78)⟩,⟨⟨Z1288,(R Z6674 u104 104),Z1288,Z1288⟩,(R (R Z2501 u104 104) u128 128),Z3883,Z5310⟩⟩,⟨⟨⟨Z270,Z5496,Z270,Z270⟩,⟨(R Z1759 u100 100),(R Z6896 u104 104),(R Z1759 u100 100),(R Z1759 u100 100)⟩,Z2872,(R Z4735 u78 78)⟩,⟨⟨(R Z543 u107 107),(R Z5723 u107 107),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R u7 Z1996 7),(R (R Z7581 u83 83) u88 88),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R Z3232 u61 61) u64 64),(R (R Z4938 u78 78) u93 93)⟩,⟨⟨Z1056,(R Z6376 u82 82),Z1056,Z1056⟩,(R u36 Z2253 36),Z3658,(R Z5046 u78 78)⟩,⟨⟨(R u92 (R u84 Z1429 84) 92),(R Z6728 u68 68),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z4010,(R Z5343 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5397,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z6775 u68 68),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,(R u116 (R u84 Z2705 84) 116),Z4248⟩,⟨⟨(R u7 Z338 7),(R Z5540 u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u36 Z1827 36),(R (R Z7123 u88 88) u104 104),(R u36 Z1827 36),(R u36 Z1827 36)⟩,(R u121 Z2952 121),Z4794⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u93 93),Z5834,(R (R (R Z649 u78 78) u79 79) u93 93),(R (R (R Z649 u78 78) u79 79) u93 93)⟩,⟨(R u57 Z2095 57),(R (R Z7724 u88 88) u104 104),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3352,(R Z4965 u78 78)⟩,⟨⟨(R (R (R Z1128 u82 82) u88 88) u94 94),Z6484,(R (R (R Z1128 u82 82) u88 88) u94 94),(R (R (R Z1128 u82 82) u88 88) u94 94)⟩,Z2346,Z3786,(R Z5222 u93 93)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5432,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1603 u79 79) u93 93),(R (R Z6832 u68 68) u88 88),(R (R Z1603 u79 79) u93 93),(R (R Z1603 u79 79) u93 93)⟩,Z2771,Z4526⟩,⟨⟨(R u65 Z424 65),(R Z5584 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1921,(R Z7208 u82 82),Z1921,Z1921⟩,Z3018,Z4833⟩,⟨⟨Z811,(R (R Z6010 u68 68) u104 104),Z811,Z811⟩,⟨Z2173,(R Z7818 u104 104),Z2173,Z2173⟩,Z3427,(R Z4984 u78 78)⟩,⟨⟨Z1198,(R Z6612 u104 104),Z1198,Z1198⟩,Z2435,Z3859,(R Z5281 u107 107)⟩⟩,⟨⟨⟨(R u36 Z159 36),Z5472,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u36 Z1715 36),(R (R Z6864 u68 68) u104 104),(R u36 Z1715 36),(R u36 Z1715 36)⟩,Z2838,Z4682⟩,⟨⟨Z490,(R Z5621 u107 107),Z490,Z490⟩,⟨(R Z1974 u104 104),Z7274,(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),Z4901⟩,⟨⟨Z932,(R Z6240 u82 82),Z932,Z932⟩,Z2213,Z3547,(R Z5018 u78 78)⟩,⟨⟨Z1341,Z6708,Z1341,Z1341⟩,(R u57 Z2518 57),(R Z3939 u107 107),Z5322⟩⟩,⟨⟨⟨(R Z295 u78 78),Z5506,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1764 u100 100),Z6910,(R Z1764 u100 100),(R Z1764 u100 100)⟩,Z2876,(R (R Z4742 u78 78) u107 107)⟩,⟨⟨Z550,(R Z5754 u107 107),Z550,Z550⟩,⟨(R u71 Z2019 71),(R Z7612 u83 83),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R Z3258 u128 128),(R (R Z4943 u78 78) u107 107)⟩,⟨⟨(R Z1074 u93 93),(R Z6404 u83 83),(R Z1074 u93 93),(R Z1074 u93 93)⟩,Z2258,Z3689,(R Z5050 u78 78)⟩,⟨⟨(R u92 (R u84 Z1437 84) 92),(R (R Z6737 u68 68) u88 88),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,(R Z2611 u82 82),Z4030,Z5367⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5405,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1556,(R (R Z6802 u68 68) u82 82),Z1556,Z1556⟩,Z2735,Z4331⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z5556 u93 93) u107 107),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u36 Z1836 36),(R Z7140 u104 104),(R u36 Z1836 36),(R u36 Z1836 36)⟩,(R u121 Z2956 121),Z4803⟩,⟨⟨(R u7 Z719 7),(R Z5958 u68 68),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u121 Z2117 121),Z7772,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3373,(R (R (R Z4970 u78 78) u93 93) u107 107)⟩,⟨⟨(R u7 Z1137 7),(R Z6512 u88 88),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u126 Z2386 126),Z3805,(R Z5230 u93 93)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5437,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u30 Z1608 30),(R (R Z6836 u68 68) u88 88),(R u30 Z1608 30),(R u30 Z1608 30)⟩,(R u126 Z2807 126),Z4582⟩,⟨⟨Z446,Z5602,Z446,Z446⟩,⟨Z1925,(R Z7220 u83 83),Z1925,Z1925⟩,(R u57 Z3022 57),Z4857⟩,⟨⟨(R u1 Z825 1),(R Z6020 u68 68),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z2183,(R Z7824 u104 104),Z2183,Z2183⟩,Z3443,(R Z4988 u78 78)⟩,⟨⟨(R Z1207 u20 20),(R Z6634 u104 104),(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R (R Z2453 u79 79) u107 107),Z3863,Z5291⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5477 u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1729,(R (R Z6869 u68 68) u104 104),Z1729,Z1729⟩,Z2854,Z4716⟩,⟨⟨Z499,Z5638,Z499,Z499⟩,⟨(R u7 Z1981 7),(R Z7505 u82 82),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 (R u121 Z3155 121) 126),(R Z4924 u78 78)⟩,⟨⟨(R Z942 u20 20),Z6260,(R Z942 u20 20),(R Z942 u20 20)⟩,(R u36 Z2244 36),Z3579,(R (R Z5025 u78 78) u107 107)⟩,⟨⟨(R Z1365 u28 28),(R (R Z6718 u68 68) u83 83),(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R u121 Z2541 121),Z3967,(R (R Z5331 u93 93) u107 107)⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z5511 u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u36 Z1771 36),(R Z7017 u104 104),(R u36 Z1771 36),(R u36 Z1771 36)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z4748 u78 78)⟩,⟨⟨(R (R Z571 u16 16) u28 28),Z5772,(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨(R Z2024 u104 104),(R (R Z7623 u83 83) u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z3317,(R Z4947 u78 78)⟩,⟨⟨(R u30 Z1078 30),(R Z6424 u83 83),(R u30 Z1078 30),(R u30 Z1078 30)⟩,(R u36 Z2262 36),Z3713,(R Z5194 u93 93)⟩,⟨⟨(R u92 Z1443 92),(R (R Z6743 u68 68) u104 104),(R u92 Z1443 92),(R u92 Z1443 92)⟩,Z2633,(R (R Z4065 u78 78) u93 93),Z5374⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5380,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R Z6753 u68 68) u88 88),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,(R u116 Z2642 116),(R Z4099 u78 78)⟩,⟨⟨(R u71 Z328 71),(R Z5516 u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z7088 u82 82),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,(R u57 Z2939 57),Z4776⟩,⟨⟨(R u92 Z588 92),(R Z5812 u107 107),(R u92 Z588 92),(R u92 Z588 92)⟩,⟨Z2046,(R Z7698 u88 88),Z2046,Z2046⟩,Z3328,(R (R Z4952 u78 78) u93 93)⟩,⟨⟨Z1088,(R Z6448 u83 83),Z1088,Z1088⟩,(R (R Z2293 u100 100) u107 107),Z3760,Z5205⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5421 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1569,(R (R (R Z6813 u68 68) u83 83) u104 104),Z1569,Z1569⟩,Z2748,(R Z4408 u93 93)⟩,⟨⟨(R u1 Z401 1),(R Z5576 u93 93),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1888,Z7154,Z1888,Z1888⟩,(R u121 Z2961 121),(R Z4813 u93 93)⟩,⟨⟨(R u80 Z803 80),(R (R Z5980 u68 68) u83 83),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨(R (R Z2157 u46 46) u58 58),Z7797,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3385,(R (R Z4975 u78 78) u93 93)⟩,⟨⟨(R u7 Z1146 7),Z6576,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2404,Z3826,Z5241⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5461,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z1692 65),(R Z6856 u68 68),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u126 Z2816 126),(R Z4612 u107 107)⟩,⟨⟨Z462,Z5612,Z462,Z462⟩,⟨Z1955,(R Z7241 u88 88),Z1955,Z1955⟩,(R u57 Z3034 57),Z4865⟩,⟨⟨Z871,Z6138,Z871,Z871⟩,⟨Z2198,(R Z7845 u104 104),Z2198,Z2198⟩,Z3500,(R Z5007 u78 78)⟩,⟨⟨(R u121 Z1270 121),(R Z6656 u104 104),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R (R Z2480 u16 16) u46 46) u64 64),Z3880,Z5306⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5491,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1756,(R Z6878 u68 68),Z1756,Z1756⟩,Z2866,Z4724⟩,⟨⟨Z519,Z5650,Z519,Z519⟩,⟨(R u7 Z1992 7),(R Z7548 u82 82),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z4932 u78 78)⟩,⟨⟨Z1046,Z6292,Z1046,Z1046⟩,(R u36 Z2250 36),Z3649,(R Z5042 u78 78)⟩,⟨⟨(R u92 Z1426 92),(R Z6725 u68 68),(R u92 Z1426 92),(R u92 Z1426 92)⟩,(R u121 Z2550 121),(R Z3994 u93 93),(R Z5337 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5391,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z6760 u68 68),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,(R Z2665 u83 83),(R Z4218 u107 107)⟩,⟨⟨Z334,(R Z5520 u93 93),Z334,Z334⟩,⟨(R u36 Z1822 36),(R (R Z7102 u83 83) u104 104),(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u57 Z2947 57),Z4788⟩,⟨⟨Z620,Z5829,Z620,Z620⟩,⟨Z2083,(R Z7714 u88 88),Z2083,Z2083⟩,Z3339,(R Z4961 u78 78)⟩,⟨⟨(R (R (R Z1124 u82 82) u88 88) u94 94),Z6468,(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R (R Z1124 u82 82) u88 88) u94 94)⟩,Z2342,Z3780,Z5212⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5427 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1588,(R Z6822 u68 68),Z1588,Z1588⟩,Z2766,Z4455⟩,⟨⟨(R u65 Z415 65),(R Z5581 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1905,(R Z7164 u104 104),Z1905,Z1905⟩,(R u126 (R u121 Z2996 121) 126),(R Z4825 u93 93)⟩,⟨⟨(R u80 (R (R Z807 u78 78) u79 79) 80),(R Z6002 u68 68),(R u80 (R (R Z807 u78 78) u79 79) 80),(R u80 (R (R Z807 u78 78) u79 79) 80)⟩,⟨Z2164,Z7802,Z2164,Z2164⟩,Z3412,(R Z4980 u78 78)⟩,⟨⟨(R u71 Z1171 71),Z6600,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2425,Z3835,Z5270⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5468,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z1701 65),(R Z6860 u68 68),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2827,Z4654⟩,⟨⟨(R Z487 u78 78),(R Z5617 u107 107),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1968,Z7265,Z1968,Z1968⟩,Z3071,(R Z4874 u107 107)⟩,⟨⟨(R Z886 u20 20),Z6212,(R Z886 u20 20),(R Z886 u20 20)⟩,Z2209,Z3519,(R Z5014 u78 78)⟩,⟨⟨(R u30 Z1293 30),(R Z6680 u104 104),(R u30 Z1293 30),(R u30 Z1293 30)⟩,(R u57 Z2509 57),Z3895,Z5312⟩⟩,⟨⟨⟨Z289,Z5498,Z289,Z289⟩,⟨(R Z1760 u100 100),(R Z6903 u82 82),(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2873,(R (R Z4737 u78 78) u93 93)⟩,⟨⟨(R (R Z544 u79 79) u107 107),Z5731,(R (R Z544 u79 79) u107 107),(R (R Z544 u79 79) u107 107)⟩,⟨(R u7 Z1997 7),(R Z7598 u83 83),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R Z3233 u61 61) u64 64),(R Z4939 u78 78)⟩,⟨⟨(R Z1070 u93 93),(R Z6380 u82 82),(R Z1070 u93 93),(R Z1070 u93 93)⟩,Z2254,Z3663,(R Z5047 u78 78)⟩,⟨⟨(R u92 (R u84 Z1431 84) 92),(R Z6731 u68 68),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,(R (R Z2584 u52 52) u58 58),(R Z4014 u107 107),(R Z5364 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5398,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z6794 u68 68) u82 82),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,(R u116 (R u84 Z2707 84) 116),(R Z4260 u93 93)⟩,⟨⟨(R u7 Z340 7),(R Z5547 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u36 Z1829 36),(R Z7124 u88 88),(R u36 Z1829 36),(R u36 Z1829 36)⟩,(R u121 Z2953 121),Z4796⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z5836,(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R u57 Z2097 57),(R Z7729 u88 88),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3353,(R (R Z4966 u78 78) u93 93)⟩,⟨⟨Z1129,Z6492,Z1129,Z1129⟩,(R u126 Z2377 126),Z3787,(R Z5225 u93 93)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5433,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1604 u79 79),(R (R Z6833 u68 68) u88 88),(R Z1604 u79 79),(R Z1604 u79 79)⟩,(R u126 Z2800 126),Z4534⟩,⟨⟨(R u65 Z430 65),(R Z5585 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1922,(R (R Z7210 u82 82) u104 104),Z1922,Z1922⟩,(R u57 Z3019 57),Z4834⟩,⟨⟨(R u1 Z814 1),(R (R Z6012 u68 68) u104 104),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2175,Z7819,Z2175,Z2175⟩,Z3428,(R Z4985 u78 78)⟩,⟨⟨(R Z1203 u20 20),Z6620,(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R (R Z2449 u79 79) u107 107),Z3860,(R Z5283 u107 107)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5473 u107 107),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u36 Z1723 36),(R Z6865 u68 68),(R u36 Z1723 36),(R u36 Z1723 36)⟩,Z2848,Z4686⟩,⟨⟨(R Z492 u78 78),(R Z5622 u107 107),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1975,Z7275,Z1975,Z1975⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z4903⟩,⟨⟨Z935,(R Z6244 u83 83),Z935,Z935⟩,Z2214,Z3550,(R Z5019 u78 78)⟩,⟨⟨Z1355,(R Z6713 u68 68),Z1355,Z1355⟩,(R u57 Z2521 57),Z3947,(R Z5327 u93 93)⟩⟩,⟨⟨⟨Z296,Z5507,Z296,Z296⟩,⟨Z1765,(R Z6912 u104 104),Z1765,Z1765⟩,Z2877,(R Z4745 u78 78)⟩,⟨⟨Z555,(R Z5757 u107 107),Z555,Z555⟩,⟨(R u71 Z2021 71),(R (R Z7613 u83 83) u104 104),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R Z3259 u128 128),(R Z4944 u78 78)⟩,⟨⟨(R Z1075 u93 93),(R (R Z6408 u83 83) u88 88),(R Z1075 u93 93),(R Z1075 u93 93)⟩,(R u36 Z2259 36),Z3696,(R Z5051 u78 78)⟩,⟨⟨(R u92 (R u84 Z1438 84) 92),(R Z6740 u68 68),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,Z2613,Z4034,Z5368⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5407,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1557,(R (R Z6806 u68 68) u83 83),Z1557,Z1557⟩,Z2738,Z4342⟩,⟨⟨Z387,(R Z5561 u93 93),Z387,Z387⟩,⟨(R (R u36 Z1839 36) u52 52),Z7145,(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,(R u121 Z2957 121),Z4807⟩,⟨⟨(R u7 Z720 7),(R Z5960 u68 68),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u121 Z2119 121),Z7775,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3375,(R (R Z4971 u78 78) u93 93)⟩,⟨⟨(R u7 Z1139 7),(R (R Z6516 u88 88) u104 104),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u126 Z2388 126),Z3806,(R Z5231 u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5438,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u92 (R u80 Z1638 80) 92),(R Z6848 u68 68),(R u92 (R u80 Z1638 80) 92),(R u92 (R u80 Z1638 80) 92)⟩,(R u126 Z2809 126),(R Z4590 u107 107)⟩,⟨⟨Z452,Z5604,Z452,Z452⟩,⟨Z1928,(R (R Z7222 u83 83) u104 104),Z1928,Z1928⟩,(R u57 Z3029 57),(R Z4859 u107 107)⟩,⟨⟨(R u1 Z827 1),(R Z6028 u68 68),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z2185,(R Z7826 u104 104),Z2185,Z2185⟩,Z3488,(R Z4989 u78 78)⟩,⟨⟨Z1235,(R Z6636 u104 104),Z1235,Z1235⟩,Z2454,Z3864,Z5296⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5478 u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1743,(R Z6870 u68 68),Z1743,Z1743⟩,Z2855,Z4718⟩,⟨⟨Z500,Z5639,Z500,Z500⟩,⟨(R u7 Z1984 7),(R Z7532 u82 82),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 (R u121 Z3156 121) 126),(R Z4926 u78 78)⟩,⟨⟨Z943,Z6268,Z943,Z943⟩,Z2245,Z3610,(R (R Z5026 u78 78) u107 107)⟩,⟨⟨(R u92 Z1373 92),(R Z6719 u68 68),(R u92 Z1373 92),(R u92 Z1373 92)⟩,(R u121 Z2542 121),(R Z3974 u78 78),(R Z5332 u93 93)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z5512 u93 93) u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u36 Z1773 36),Z7018,(R u36 Z1773 36),(R u36 Z1773 36)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z4749 u78 78)⟩,⟨⟨(R (R Z572 u16 16) u28 28),Z5777,(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R u36 Z2031 36),(R (R Z7624 u83 83) u104 104),(R u36 Z2031 36),(R u36 Z2031 36)⟩,Z3318,(R Z4948 u78 78)⟩,⟨⟨Z1079,(R Z6428 u83 83),Z1079,Z1079⟩,Z2280,Z3716,Z5197⟩,⟨⟨(R u30 Z1450 30),(R Z6744 u68 68),(R u30 Z1450 30),(R u30 Z1450 30)⟩,(R Z2634 u52 52),(R (R Z4067 u78 78) u93 93),Z5375⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z5383 u107 107),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z6756 u68 68),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,(R u116 Z2644 116),(R Z4114 u78 78)⟩,⟨⟨(R u71 Z329 71),(R Z5517 u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1817 u107 107),(R (R Z7090 u82 82) u104 104),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u57 Z2940 57),Z4780⟩,⟨⟨(R u92 (R u80 Z591 80) 92),(R Z5814 u107 107),(R u92 (R u80 Z591 80) 92),(R u92 (R u80 Z591 80) 92)⟩,⟨(R u36 Z2047 36),(R Z7705 u88 88),(R u36 Z2047 36),(R u36 Z2047 36)⟩,Z3333,(R Z4953 u78 78)⟩,⟨⟨(R u30 Z1090 30),(R Z6452 u88 88),(R u30 Z1090 30),(R u30 Z1090 30)⟩,(R Z2294 u100 100),Z3762,Z5207⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5422 u93 93) u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1577,(R (R Z6814 u68 68) u83 83),Z1577,Z1577⟩,Z2749,(R Z4416 u93 93)⟩,⟨⟨(R u1 Z402 1),(R Z5577 u93 93),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1893,Z7155,Z1893,Z1893⟩,(R u121 Z2962 121),(R Z4816 u93 93)⟩,⟨⟨(R u80 Z804 80),(R Z5984 u68 68),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z7798 u104 104),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3386,(R (R Z4976 u78 78) u93 93)⟩,⟨⟨(R u7 Z1148 7),Z6580,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2407,Z3829,Z5244⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5462,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z1694 65),(R Z6857 u68 68),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u126 Z2818 126),(R Z4614 u107 107)⟩,⟨⟨Z476,Z5613,Z476,Z476⟩,⟨Z1956,(R (R Z7243 u88 88) u104 104),Z1956,Z1956⟩,(R u121 Z3055 121),Z4866⟩,⟨⟨Z882,Z6144,Z882,Z882⟩,Z2202,Z3501,(R Z5008 u78 78)⟩,⟨⟨(R u121 Z1271 121),Z6664,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u80 Z2487 80),Z3881,Z5308⟩⟩,⟨⟨⟨Z247,Z5494,Z247,Z247⟩,⟨Z1757,(R Z6880 u68 68),Z1757,Z1757⟩,Z2868,Z4732⟩,⟨⟨(R Z540 u79 79),Z5652,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u7 Z1993 7),(R (R Z7557 u82 82) u104 104),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3211,(R Z4933 u78 78)⟩,⟨⟨Z1047,(R (R Z6352 u82 82) u83 83),Z1047,Z1047⟩,(R u36 Z2251 36),Z3651,(R Z5043 u78 78)⟩,⟨⟨(R u92 Z1427 92),(R (R Z6726 u68 68) u104 104),(R u92 Z1427 92),(R u92 Z1427 92)⟩,Z2560,Z3998,(R Z5338 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5392,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z6772 u68 68),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,(R u116 (R u84 Z2696 84) 116),Z4240⟩,⟨⟨(R u7 Z335 7),(R Z5534 u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u36 Z1823 36),(R Z7103 u83 83),(R u36 Z1823 36),(R u36 Z1823 36)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4789⟩,⟨⟨Z625,Z5831,Z625,Z625⟩,⟨(R u57 Z2086 57),(R Z7715 u88 88),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3341,(R Z4962 u78 78)⟩,⟨⟨(R (R Z1126 u88 88) u94 94),Z6472,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,Z2344,Z3782,Z5216⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5428 u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1600 u79 79) u93 93),(R (R Z6824 u68 68) u104 104),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,Z2767,Z4456⟩,⟨⟨(R u65 Z418 65),(R Z5582 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1919,(R Z7203 u82 82),Z1919,Z1919⟩,(R u126 (R u121 Z2997 121) 126),Z4828⟩,⟨⟨(R u80 (R (R Z808 u78 78) u79 79) 80),(R Z6004 u68 68),(R u80 (R (R Z808 u78 78) u79 79) 80),(R u80 (R (R Z808 u78 78) u79 79) 80)⟩,⟨Z2166,(R Z7808 u104 104),Z2166,Z2166⟩,Z3422,(R Z4981 u78 78)⟩,⟨⟨(R u71 Z1175 71),Z6602,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2426,Z3854,Z5272⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5469,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z1704 65),(R Z6862 u68 68),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2830,Z4662⟩,⟨⟨(R Z488 u78 78),(R Z5619 u107 107),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1969,(R Z7267 u104 104),Z1969,Z1969⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),Z4894⟩,⟨⟨(R Z887 u20 20),Z6224,(R Z887 u20 20),(R Z887 u20 20)⟩,Z2210,Z3545,(R Z5015 u78 78)⟩,⟨⟨(R u92 Z1317 92),(R Z6688 u104 104),(R u92 Z1317 92),(R u92 Z1317 92)⟩,(R u57 Z2512 57),Z3915,(R Z5313 u93 93)⟩⟩,⟨⟨⟨Z292,Z5502,Z292,Z292⟩,⟨(R Z1761 u100 100),Z6905,(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z2874,(R Z4738 u78 78)⟩,⟨⟨Z546,Z5741,Z546,Z546⟩,⟨(R u71 Z2016 71),(R Z7605 u83 83),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R Z3235 u61 61) u64 64),(R Z4941 u78 78)⟩,⟨⟨Z1072,(R (R Z6384 u82 82) u104 104),Z1072,Z1072⟩,(R u36 Z2256 36),Z3672,(R Z5048 u78 78)⟩,⟨⟨(R u92 (R u84 Z1434 84) 92),(R (R Z6734 u68 68) u82 82),(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,(R u116 Z2589 116),Z4022,Z5365⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5401,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1553,(R (R Z6798 u68 68) u82 82),Z1553,Z1553⟩,(R u116 (R Z2713 u100 100) 116),Z4306⟩,⟨⟨(R u7 Z341 7),(R Z5550 u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u36 Z1831 36),Z7137,(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R u121 Z2954 121),(R Z4799 u93 93)⟩,⟨⟨Z657,Z5867,Z657,Z657⟩,⟨(R u57 Z2099 57),Z7769,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3357,(R (R Z4968 u78 78) u93 93)⟩,⟨⟨(R u7 Z1132 7),(R Z6500 u88 88),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u126 Z2380 126),Z3789,(R (R Z5226 u93 93) u107 107)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5434 u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1605 u79 79) u93 93),(R (R (R Z6834 u68 68) u88 88) u104 104),(R (R Z1605 u79 79) u93 93),(R (R Z1605 u79 79) u93 93)⟩,(R u126 Z2803 126),Z4542⟩,⟨⟨(R u65 Z431 65),(R Z5586 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1923,(R Z7211 u82 82),Z1923,Z1923⟩,(R u57 Z3020 57),Z4836⟩,⟨⟨(R u1 Z817 1),(R Z6014 u68 68),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2177,Z7820,Z2177,Z2177⟩,Z3434,(R Z4986 u78 78)⟩,⟨⟨(R Z1205 u20 20),Z6628,(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R Z2451 u79 79),Z3861,(R Z5284 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5475 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u36 Z1724 36),(R Z6866 u68 68),(R u36 Z1724 36),(R u36 Z1724 36)⟩,Z2850,Z4698⟩,⟨⟨Z496,(R Z5623 u107 107),Z496,Z496⟩,⟨(R Z1976 u104 104),(R Z7283 u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u116 (R u92 Z3117 92) 116),(R Z4921 u78 78)⟩,⟨⟨(R Z938 u20 20),Z6248,(R Z938 u20 20),(R Z938 u20 20)⟩,Z2242,Z3572,(R (R Z5023 u78 78) u107 107)⟩,⟨⟨Z1358,(R Z6714 u68 68),Z1358,Z1358⟩,(R u57 Z2524 57),Z3951,(R Z5329 u93 93)⟩⟩,⟨⟨⟨(R Z298 u78 78),Z5508,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u36 Z1767 36),(R Z6964 u83 83),(R u36 Z1767 36),(R u36 Z1767 36)⟩,Z2878,(R Z4746 u78 78)⟩,⟨⟨Z561,(R Z5758 u107 107),Z561,Z561⟩,⟨(R u71 Z2022 71),(R Z7614 u83 83),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R Z3260 u128 128),(R Z4945 u78 78)⟩,⟨⟨Z1076,(R Z6416 u83 83),Z1076,Z1076⟩,(R u36 Z2260 36),Z3708,(R Z5053 u78 78)⟩,⟨⟨(R u92 Z1439 92),(R Z6741 u68 68),(R u92 Z1439 92),(R u92 Z1439 92)⟩,Z2629,Z4038,Z5370⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5409,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1559,(R (R (R Z6807 u68 68) u83 83) u88 88),Z1559,Z1559⟩,(R (R Z2740 u54 54) u61 61),Z4355⟩,⟨⟨(R u1 Z389 1),(R Z5562 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R u36 Z1844 36) u52 52),(R Z7147 u104 104),(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,(R u121 Z2958 121),Z4808⟩,⟨⟨(R u7 Z722 7),(R Z5964 u68 68),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z2131 u107 107),(R Z7777 u104 104),(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3378,(R (R Z4972 u78 78) u93 93)⟩,⟨⟨(R u7 Z1141 7),(R Z6524 u88 88),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u126 Z2391 126),Z3823,(R Z5232 u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5439,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u1 Z1663 1),(R Z6849 u68 68),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u126 Z2812 126),(R Z4594 u107 107)⟩,⟨⟨Z453,Z5607,Z453,Z453⟩,⟨Z1937,(R Z7223 u83 83),Z1937,Z1937⟩,(R u57 Z3030 57),Z4862⟩,⟨⟨(R u65 Z854 65),Z6040,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2187,Z7827,Z2187,Z2187⟩,Z3489,(R Z4990 u78 78)⟩,⟨⟨(R u57 Z1239 57),Z6638,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R Z2475 u46 46) u64 64),Z3866,Z5301⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5479 u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1744,(R (R Z6874 u68 68) u104 104),Z1744,Z1744⟩,Z2862,Z4719⟩,⟨⟨Z503,Z5642,Z503,Z503⟩,⟨(R u7 Z1986 7),(R Z7539 u82 82),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 Z3197 126),(R Z4927 u78 78)⟩,⟨⟨Z1023,Z6272,Z1023,Z1023⟩,Z2246,Z3613,(R Z5029 u78 78)⟩,⟨⟨(R Z1393 u83 83),(R (R Z6720 u68 68) u88 88),(R Z1393 u83 83),(R Z1393 u83 83)⟩,(R u121 Z2544 121),Z3982,(R Z5333 u93 93)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z5513 u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1791,(R Z7027 u104 104),Z1791,Z1791⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),Z4768⟩,⟨⟨(R u92 (R u80 Z578 80) 92),(R Z5800 u107 107),(R u92 (R u80 Z578 80) 92),(R u92 (R u80 Z578 80) 92)⟩,⟨(R u36 Z2041 36),Z7659,(R u36 Z2041 36),(R u36 Z2041 36)⟩,Z3319,(R Z4949 u78 78)⟩,⟨⟨(R u30 Z1081 30),(R (R Z6432 u83 83) u104 104),(R u30 Z1081 30),(R u30 Z1081 30)⟩,Z2281,Z3754,Z5198⟩,⟨⟨(R u30 Z1455 30),(R Z6745 u68 68),(R u30 Z1455 30),(R u30 Z1455 30)⟩,(R Z2635 u52 52),(R (R Z4068 u78 78) u93 93),Z5376⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z5384 u107 107),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z6757 u68 68),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,(R u116 Z2645 116),Z4192⟩,⟨⟨(R u71 Z332 71),(R Z5518 u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u36 Z1819 36),(R Z7091 u82 82),(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R u57 Z2945 57),Z4783⟩,⟨⟨Z599,(R Z5816 u107 107),Z599,Z599⟩,⟨(R u36 Z2049 36),(R (R Z7707 u88 88) u104 104),(R u36 Z2049 36),(R u36 Z2049 36)⟩,Z3335,(R (R Z4957 u78 78) u107 107)⟩,⟨⟨Z1112,Z6460,Z1112,Z1112⟩,Z2295,Z3763,(R Z5208 u93 93)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5423 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1579,(R (R Z6818 u68 68) u88 88),Z1579,Z1579⟩,Z2755,(R Z4434 u107 107)⟩,⟨⟨(R u1 Z404 1),(R Z5578 u93 93),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1897,(R Z7158 u104 104),Z1897,Z1897⟩,(R u121 Z2963 121),(R (R Z4817 u93 93) u107 107)⟩,⟨⟨(R u80 (R (R Z805 u78 78) u79 79) 80),(R (R Z5988 u68 68) u88 88),(R u80 (R (R Z805 u78 78) u79 79) 80),(R u80 (R (R Z805 u78 78) u79 79) 80)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7799,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3388,(R (R Z4977 u78 78) u93 93)⟩,⟨⟨(R u7 Z1149 7),(R Z6584 u104 104),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2413,Z3830,Z5245⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5464 u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z1698 65),(R (R Z6858 u68 68) u104 104),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2825,Z4645⟩,⟨⟨Z482,Z5614,Z482,Z482⟩,⟨Z1957,(R Z7244 u88 88),Z1957,Z1957⟩,(R u121 Z3057 121),(R Z4869 u107 107)⟩,⟨⟨Z883,Z6172,Z883,Z883⟩,Z2207,Z3505,(R Z5009 u78 78)⟩,⟨⟨(R Z1282 u93 93),Z6672,(R Z1282 u93 93),(R Z1282 u93 93)⟩,(R u80 Z2493 80),Z3882,Z5309⟩⟩,⟨⟨⟨Z268,Z5495,Z268,Z268⟩,⟨Z1758,Z6894,Z1758,Z1758⟩,Z2869,(R Z4734 u78 78)⟩,⟨⟨(R (R Z541 u79 79) u107 107),Z5715,(R (R Z541 u79 79) u107 107),(R (R Z541 u79 79) u107 107)⟩,⟨(R u7 Z1995 7),(R (R Z7558 u82 82) u104 104),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3231,(R Z4937 u78 78)⟩,⟨⟨Z1049,(R Z6368 u82 82),Z1049,Z1049⟩,Z2252,Z3656,(R Z5044 u78 78)⟩,⟨⟨(R u92 (R u84 Z1428 84) 92),(R Z6727 u68 68),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z4006,(R Z5339 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5394,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z6774 u68 68) u104 104),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,(R u116 (R u84 Z2699 84) 116),Z4246⟩,⟨⟨(R u7 Z337 7),(R Z5539 u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u36 Z1825 36),(R Z7121 u88 88),(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R u121 Z2951 121),Z4793⟩,⟨⟨(R (R (R Z646 u78 78) u79 79) u93 93),Z5832,(R (R (R Z646 u78 78) u79 79) u93 93),(R (R (R Z646 u78 78) u79 79) u93 93)⟩,⟨(R u57 Z2089 57),(R (R Z7723 u88 88) u104 104),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3351,(R Z4963 u78 78)⟩,⟨⟨(R (R Z1127 u82 82) u94 94),(R Z6476 u104 104),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,Z2345,Z3784,Z5218⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5429 u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1602 u79 79) u93 93),(R (R Z6831 u68 68) u88 88),(R (R Z1602 u79 79) u93 93),(R (R Z1602 u79 79) u93 93)⟩,Z2770,(R Z4518 u107 107)⟩,⟨⟨(R u65 Z422 65),(R Z5583 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1920,(R (R Z7204 u82 82) u88 88),Z1920,Z1920⟩,(R u126 (R u121 Z2998 121) 126),Z4830⟩,⟨⟨(R u80 (R Z809 u79 79) 80),(R Z6008 u68 68),(R u80 (R Z809 u79 79) 80),(R u80 (R Z809 u79 79) 80)⟩,⟨Z2171,(R Z7809 u104 104),Z2171,Z2171⟩,Z3425,(R (R Z4982 u78 78) u107 107)⟩,⟨⟨Z1197,Z6604,Z1197,Z1197⟩,Z2430,Z3858,Z5273⟩⟩,⟨⟨⟨(R u36 Z156 36),Z5470,(R u36 Z156 36),(R u36 Z156 36)⟩,⟨Z1712,(R Z6863 u68 68),Z1712,Z1712⟩,Z2836,Z4666⟩,⟨⟨(R Z489 u78 78),(R Z5620 u107 107),(R Z489 u78 78),(R Z489 u78 78)⟩,⟨(R Z1971 u104 104),(R Z7273 u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z4899⟩,⟨⟨(R Z888 u20 20),Z6232,(R Z888 u20 20),(R Z888 u20 20)⟩,Z2212,Z3546,(R Z5016 u78 78)⟩,⟨⟨(R (R Z1339 u82 82) u94 94),Z6700,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,(R u57 Z2515 57),Z3931,(R Z5318 u107 107)⟩⟩,⟨⟨⟨(R Z294 u78 78),Z5505,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1762 u100 100),(R Z6906 u88 88),(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z2875,(R Z4741 u78 78)⟩,⟨⟨Z548,Z5751,Z548,Z548⟩,⟨(R u71 Z2018 71),(R (R Z7607 u83 83) u104 104),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3257,(R Z4942 u78 78)⟩,⟨⟨(R Z1073 u93 93),(R Z6400 u82 82),(R Z1073 u93 93),(R Z1073 u93 93)⟩,(R u36 Z2257 36),Z3677,(R Z5049 u78 78)⟩,⟨⟨(R u92 (R u84 Z1435 84) 92),(R (R Z6735 u68 68) u83 83),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,(R u116 Z2598 116),Z4026,Z5366⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5403,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1554,(R (R Z6799 u68 68) u82 82),Z1554,Z1554⟩,Z2719,Z4329⟩,⟨⟨(R u7 Z344 7),(R (R Z5555 u93 93) u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u36 Z1833 36),Z7138,(R u36 Z1833 36),(R u36 Z1833 36)⟩,(R u121 Z2955 121),Z4800⟩,⟨⟨(R u7 Z716 7),(R Z5956 u68 68),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u121 Z2115 121),(R Z7771 u104 104),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3372,(R (R Z4969 u78 78) u93 93)⟩,⟨⟨(R u7 Z1135 7),(R Z6508 u88 88),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u126 Z2382 126),Z3803,(R Z5229 u93 93)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5435,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1606,(R (R Z6835 u68 68) u88 88),Z1606,Z1606⟩,(R u126 Z2806 126),(R Z4554 u107 107)⟩,⟨⟨Z440,Z5600,Z440,Z440⟩,⟨Z1924,(R Z7218 u83 83),Z1924,Z1924⟩,(R u57 Z3021 57),Z4837⟩,⟨⟨(R u1 Z823 1),(R Z6016 u68 68),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2180,(R Z7823 u104 104),Z2180,Z2180⟩,Z3437,(R Z4987 u78 78)⟩,⟨⟨Z1206,Z6632,Z1206,Z1206⟩,(R (R Z2452 u79 79) u107 107),Z3862,Z5290⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5476 u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u36 Z1726 36),(R Z6868 u68 68),(R u36 Z1726 36),(R u36 Z1726 36)⟩,Z2853,Z4710⟩,⟨⟨Z497,Z5631,Z497,Z497⟩,⟨Z1977,(R (R Z7494 u82 82) u83 83),Z1977,Z1977⟩,(R u126 (R u121 Z3151 121) 126),(R (R Z4923 u78 78) u93 93)⟩,⟨⟨(R Z940 u20 20),(R Z6252 u88 88),(R Z940 u20 20),(R Z940 u20 20)⟩,Z2243,Z3575,(R (R Z5024 u78 78) u107 107)⟩,⟨⟨(R Z1364 u28 28),(R (R Z6717 u68 68) u82 82),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u121 Z2538 121),Z3959,(R Z5330 u93 93)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z5510 u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u36 Z1768 36),Z7009,(R u36 Z1768 36),(R u36 Z1768 36)⟩,Z2888,(R Z4747 u78 78)⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R Z5759 u107 107),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R u71 Z2023 71),(R Z7615 u83 83),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R Z3261 u128 128),(R Z4946 u78 78)⟩,⟨⟨Z1077,(R Z6420 u83 83),Z1077,Z1077⟩,Z2261,Z3712,(R Z5055 u78 78)⟩,⟨⟨(R u92 (R u84 Z1440 84) 92),(R Z6742 u68 68),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,Z2632,Z4042,(R Z5373 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5414,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1560,(R (R Z6810 u68 68) u83 83),Z1560,Z1560⟩,(R (R Z2741 u54 54) u61 61),(R Z4390 u93 93)⟩,⟨⟨(R u1 Z392 1),(R Z5563 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1871,Z7152,Z1871,Z1871⟩,(R u121 Z2959 121),Z4809⟩,⟨⟨(R u7 Z723 7),(R Z5968 u68 68),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z2136,Z7778,Z2136,Z2136⟩,Z3382,(R (R Z4973 u78 78) u93 93)⟩,⟨⟨(R u7 Z1143 7),(R Z6532 u88 88),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2401,Z3824,(R Z5233 u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5440,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u1 Z1672 1),(R (R Z6851 u68 68) u104 104),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u126 Z2813 126),(R Z4602 u107 107)⟩,⟨⟨Z456,(R Z5608 u107 107),Z456,Z456⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z7227 u88 88),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u57 Z3031 57),Z4863⟩,⟨⟨(R u65 Z856 65),Z6100,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2188,(R Z7834 u104 104),Z2188,Z2188⟩,Z3491,(R Z5004 u78 78)⟩,⟨⟨(R u57 Z1242 57),Z6644,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R (R Z2477 u16 16) u46 46) u64 64),Z3868,Z5302⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5480 u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1746,(R (R Z6875 u68 68) u104 104),Z1746,Z1746⟩,Z2864,Z4720⟩,⟨⟨Z514,Z5643,Z514,Z514⟩,⟨(R u7 Z1987 7),(R (R Z7541 u82 82) u104 104),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 Z3198 126),(R (R Z4928 u78 78) u107 107)⟩,⟨⟨Z1032,(R Z6276 u104 104),Z1032,Z1032⟩,(R u36 Z2247 36),Z3644,(R Z5030 u78 78)⟩,⟨⟨(R u92 (R u84 Z1422 84) 92),(R Z6723 u68 68),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,(R u121 Z2547 121),Z3986,(R Z5334 u93 93)⟩⟩,⟨⟨⟨(R u71 Z325 71),(R Z5514 u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1813 u100 100) u107 107),Z7046,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,(R u116 Z2905 116),Z4774⟩,⟨⟨(R u92 (R u80 Z584 80) 92),(R Z5807 u107 107),(R u92 (R u80 Z584 80) 92),(R u92 (R u80 Z584 80) 92)⟩,⟨(R u36 Z2042 36),Z7660,(R u36 Z2042 36),(R u36 Z2042 36)⟩,Z3322,(R Z4950 u78 78)⟩,⟨⟨Z1082,(R Z6436 u83 83),Z1082,Z1082⟩,(R (R Z2289 u100 100) u107 107),Z3756,Z5202⟩,⟨⟨Z1461,(R Z6747 u68 68),Z1461,Z1461⟩,(R Z2637 u52 52),(R (R Z4086 u78 78) u107 107),Z5377⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16570 ok16570)
