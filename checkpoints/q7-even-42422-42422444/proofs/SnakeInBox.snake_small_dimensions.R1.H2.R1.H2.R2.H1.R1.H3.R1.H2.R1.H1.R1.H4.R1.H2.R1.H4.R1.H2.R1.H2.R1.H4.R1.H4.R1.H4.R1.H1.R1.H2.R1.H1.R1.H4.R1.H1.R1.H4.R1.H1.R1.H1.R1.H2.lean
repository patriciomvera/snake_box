import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s12331 : Store4 := (node (node (node (node (node (lf 1335431) (lf 4094124061) (lf 3514795) (lf 7305766419586253045782)) (node (lf 14161240211) (lf 16040845519) (lf 1035951068926492768) (lf 14161240211)) (node (lf 14966579351) (lf 6376054863) (lf 8412670153098246389800) (lf 14966579351)) (node (lf 11611234445) (lf 1080995317913600174) (lf 15704342614) (lf 11611234445))) (node (node (lf 92368641532038) (lf 6778691653) (lf 3457393) (lf 1044946176975650878)) (node (lf 100615582834835) (lf 117112149942421) (lf 10201251864) (lf 100615582834835)) (node (lf 1859747) (lf 15772442787) (lf 8855491092258906521644) (lf 1859747)) (node (lf 1080961229026328744) (lf 1859763) (lf 1053954471044661324) (lf 1080961229026328744))) (node (node (lf 918828892453707914) (lf 5436399625) (lf 3441023) (lf 918828892453707914)) (node (lf 87971199107208) (lf 8120885273) (lf 94568469331996) (lf 87971199107208)) (node (lf 1368103) (lf 132506789404841) (lf 981883682867068980) (lf 1368103)) (node (lf 12550824083) (lf 892989) (lf 1008926171352268890) (lf 12550824083))) (node (node (lf 1140957193) (lf 114912724082885) (lf 1106006) (lf 1140957193)) (node (lf 51129505521677) (lf 122060489179290) (lf 981870488727535644) (lf 51129505521677)) (node (lf 1400875) (lf 7584194661) (lf 8043699252721969889338) (lf 1400875)) (node (lf 8120623129) (lf 3424565) (lf 7231916385199915925512) (lf 8120623129)))) (node (node (node (lf 89070240874630) (lf 1564735) (lf 3457381) (lf 1044931881713664038)) (node (lf 117108257235091) (lf 123709085573325) (lf 126453166309478) (lf 117108257235091)) (node (lf 123705863954585) (lf 122610177917086) (lf 102266124582956) (lf 123705863954585)) (node (lf 4228243495) (lf 1657386792662171728) (lf 15033368672) (lf 4228243495))) (node (node (lf 1400971) (lf 15302492357) (lf 3252619) (lf 1044946177378304068)) (node (lf 1677910025) (lf 14295793812) (lf 954846689658306584) (lf 1677910025)) (node (lf 15369314467) (lf 1603345246266892356) (lf 819754096281436212) (lf 15369314467)) (node (lf 1466419) (lf 958565) (lf 1035944469373567060) (lf 1466419))) (node (node (lf 1433745) (lf 565257) (lf 10201686040) (lf 1433745)) (node (lf 102815008792731) (lf 8120868889) (lf 102265050841116) (lf 102815008792731)) (node (lf 127005875314855) (lf 61030076604459) (lf 112162400469046) (lf 127005875314855)) (node (lf 12148162708) (lf 210014640652350) (lf 8855491123045232099428) (lf 12148162708))) (node (node (lf 10805715081) (lf 114362968260804) (lf 15704612970) (lf 10805715081)) (node (lf 87971467575444) (lf 6241869901) (lf 1053928082765594652) (lf 87971467575444)) (node (lf 102815948431523) (lf 7315693613) (lf 1053944575440011322) (lf 102815948431523)) (node (lf 8120508441) (lf 3522875) (lf 7305793433487435923464) (lf 8120508441)))) (node (node (node (lf 1122439) (lf 105015911309471) (lf 3457383) (lf 1071984266072408106)) (node (lf 99516339658901) (lf 1080978823360118928) (lf 85772107743256) (lf 99516339658901)) (node (lf 725166411895472272) (lf 6913040483) (lf 131952938975276) (lf 725166411895472272)) (node (lf 11745452199) (lf 974931) (lf 15704457322) (lf 11745452199))) (node (node (lf 95118293082253) (lf 6912925767) (lf 3391869) (lf 1071984268622544976)) (node (lf 2214797321) (lf 103367511432038389123694614) (lf 1026904284635775000) (lf 2214797321)) (node (lf 12148121769) (lf 13208400242012121219110) (lf 119858847760436) (lf 12148121769)) (node (lf 12282405043) (lf 974951) (lf 1008922872817385556) (lf 12282405043))) (node (node (lf 1695883) (lf 58829979623499) (lf 94567329103916) (lf 1695883)) (node (lf 120409073885339) (lf 51133398212635) (lf 112160655638556) (lf 120409073885339)) (node (lf 1384489) (lf 130857656139978) (lf 123157516910646) (lf 1384489)) (node (lf 1107989974220161174) (lf 3482023) (lf 1080990362460094566) (lf 1107989974220161174))) (node (node (lf 14027202705) (lf 14027448523) (lf 1026932874555457612) (lf 14027202705)) (node (lf 6375858207) (lf 6510321693) (lf 112161460944936) (lf 6375858207)) (node (lf 6862972516324592599178) (lf 7584211051) (lf 14227783764) (lf 6862972516324592599178)) (node (lf 105015911211163) (lf 3391821) (lf 1044943974328483848) (lf 105015911211163)))) (node (node (node (lf 79790579942186610048679940) (lf 105015575691422) (lf 3457387) (lf 1044943977012838448)) (node (lf 810733705035423890) (lf 14698586323) (lf 100065759117336) (lf 810733705035423890)) (node (lf 2886000675) (lf 15772459235) (lf 8634103141776224976940) (lf 2886000675)) (node (lf 16040583343) (lf 2023651) (lf 981896877006602316) (lf 16040583343))) (node (node (lf 774704907479523466) (lf 5436399685) (lf 3506557) (lf 774704907479523466)) (node (lf 84122774184073) (lf 794711) (lf 981868289704280088) (lf 84122774184073)) (node (lf 98967590600866) (lf 9076843046387410583718) (lf 131953475846196) (lf 98967590600866)) (node (lf 12550856883) (lf 7986667575) (lf 123153356161110) (lf 12550856883))) (node (node (lf 1433759) (lf 1053962173398212746) (lf 1053944576715079738) (lf 1433759)) (node (lf 8043492070650799079562) (lf 12765561280206010400794) (lf 10469965852) (lf 8043492070650799079562)) (node (lf 15637749927) (lf 7584194667) (lf 12214796342) (lf 15637749927)) (node (lf 3691421721) (lf 3227943) (lf 127555160940592) (lf 3691421721))) (node (node (lf 14161191059) (lf 14966972619) (lf 116557561659476) (lf 14161191059)) (node (lf 10671579287) (lf 1826911) (lf 125355600674856) (lf 10671579287)) (node (lf 26941055131661) (lf 131407411994831) (lf 14630469718) (lf 26941055131661)) (node (lf 102816283967642) (lf 3359067) (lf 7453250294686092181516) (lf 102816283967642))))) (node (node (node (node (lf 1204363) (lf 4094074925) (lf 3375461) (lf 8191210135125922136086)) (node (lf 1220629) (lf 1712209) (lf 123154631426144) (lf 1220629)) (node (lf 14966841503) (lf 6376054815) (lf 1026913080728797224) (lf 14966841503)) (node (lf 11879686285) (lf 1080995317645164718) (lf 16107044950) (lf 11879686285))) (node (node (lf 106507) (lf 55531042086981) (lf 3482023) (lf 1071984267414585406)) (node (lf 100615985504407) (lf 14295908548) (lf 125354526933016) (lf 100615985504407)) (node (lf 11476983971) (lf 1876069) (lf 1053936878858616876) (lf 11476983971)) (node (lf 1080961229026328720) (lf 1728691) (lf 1080976068808933452) (lf 1080961229026328720))) (node (node (lf 81605370723245044590002182) (lf 581641) (lf 3473791) (lf 81605370723245044590002182)) (node (lf 87971199090824) (lf 794709) (lf 774704905868115996) (lf 87971199090824)) (node (lf 88858040197222780681601030) (lf 131957033582820) (lf 1026919679140855860) (lf 88858040197222780681601030)) (node (lf 1482805) (lf 761917) (lf 1053962167626055770) (lf 1482805))) (node (node (lf 9731940489) (lf 114912724082829) (lf 1138774) (lf 9731940489)) (node (lf 85837127663781805736230924) (lf 120410617757850) (lf 1008892086491807772) (lf 85837127663781805736230924)) (node (lf 58827026571307) (lf 7584194637) (lf 102262635151418) (lf 58827026571307)) (node (lf 3557105689) (lf 3359035) (lf 7305703361494888349704) (lf 3557105689)))) (node (node (node (lf 872488965) (lf 4228341815) (lf 3359079) (lf 1044939578563608618)) (node (lf 99516339626131) (lf 132505178595533) (lf 1080992562758418538) (lf 99516339626131)) (node (lf 123705863938201) (lf 15101321425) (lf 116559775957036) (lf 123705863938201)) (node (lf 11879702699) (lf 1657386792662171696) (lf 131956697071716) (lf 11879702699))) (node (node (lf 1663115) (lf 15302557893) (lf 3449251) (lf 1071984267817238596)) (node (lf 204823) (lf 6376054855) (lf 8486457120597125791768) (lf 204823)) (node (lf 12148121763) (lf 15638241477) (lf 112162266251316) (lf 12148121763)) (node (lf 3691421747) (lf 958549) (lf 1053958868151484500) (lf 3691421747))) (node (node (lf 1695889) (lf 663561) (lf 10470121500) (lf 1695889)) (node (lf 120407194837147) (lf 991329) (lf 7527109337371195686940) (lf 120407194837147)) (node (lf 127005875298467) (lf 13355938164705535475786) (lf 116560447045686) (lf 127005875298467)) (node (lf 1499191) (lf 210014640521278) (lf 1053967665184194660) (lf 1499191))) (node (node (lf 11879456905) (lf 114362968260748) (lf 16107266160) (lf 11879456905)) (node (lf 87971467575436) (lf 6241869853) (lf 1080949680529866780) (lf 87971467575436)) (node (lf 129205167038635) (lf 7315497005) (lf 1080966173204283450) (lf 129205167038635)) (node (lf 1531963) (lf 3244351) (lf 7674728314962298044424) (lf 1531963)))) (node (node (node (lf 1237127) (lf 105015844192430) (lf 3359083) (lf 7305793455477668479024)) (node (lf 117108525703317) (lf 1728595) (lf 92369177608216) (lf 117108525703317)) (node (lf 1008894837821505688) (lf 7181475939) (lf 11543707692) (lf 1008894837821505688)) (node (lf 12819226795) (lf 811091) (lf 16107110512) (lf 12819226795))) (node (node (lf 112710479126669) (lf 13826056326) (lf 3416479) (lf 1071984269562069086)) (node (lf 270361) (lf 712789) (lf 1035911484024733720) (lf 270361)) (node (lf 15369347241) (lf 13208400242012120989734) (lf 123157382692916) (lf 15369347241)) (node (lf 12550840499) (lf 974935) (lf 1026937271326900308) (lf 12550840499))) (node (node (lf 1302663) (lf 120410416455883) (lf 12080734260) (lf 1302663)) (node (lf 120407194820755) (lf 12765570287955625001034) (lf 116558702215196) (lf 120407194820755)) (node (lf 3288670247) (lf 130857656139946) (lf 125356540198966) (lf 3288670247)) (node (lf 1107986125593821334) (lf 3178761) (lf 1080992561483350122) (lf 1107986125593821334))) (node (node (lf 10134659219) (lf 14027448519) (lf 1035940073810214988) (lf 10134659219)) (node (lf 10805829787) (lf 6241820749) (lf 116559507521576) (lf 10805829787)) (node (lf 8633859947400709554314) (lf 7584211047) (lf 119860995244116) (lf 8633859947400709554314)) (node (lf 104466155454634) (lf 3457357) (lf 1071984263790706696) (lf 104466155454634)))) (node (node (node (lf 92919001391241) (lf 1613893) (lf 3375473) (lf 1044949474571059248)) (node (lf 954848893111279762) (lf 14295916691) (lf 819738700836945944) (lf 954848893111279762)) (node (lf 1368227) (lf 15369789603) (lf 8855464070661142249516) (lf 1368227)) (node (lf 1450033) (lf 2023635) (lf 1008918474770874444) (lf 1450033))) (node (node (lf 918820095555379338) (lf 581701) (lf 3359103) (lf 918820095555379338)) (node (lf 88520954912905) (lf 6510272537) (lf 1008889887468552216) (lf 88520954912905)) (node (lf 125355869667490) (lf 9076870067985174806694) (lf 12080578612) (lf 125355869667490)) (node (lf 12282388643) (lf 16577781943) (lf 125352379449430) (lf 12282388643))) (node (node (lf 1695903) (lf 100344827885064449117683724) (lf 102263910498362) (lf 1695903)) (node (lf 8043618172539944263818) (lf 122610245066907) (lf 918820093944234012) (lf 8043618172539944263818)) (node (lf 11879653513) (lf 7315742821) (lf 100063611895862) (lf 11879653513)) (node (lf 8120623157) (lf 3391789) (lf 5534689829625983565832) (lf 8120623157))) (node (node (lf 10403111059) (lf 16040714443) (lf 9329115222) (lf 10403111059)) (node (lf 12819095707) (lf 6510338139) (lf 128654135607336) (lf 12819095707)) (node (lf 11068532865974057410602) (lf 131407411994799) (lf 15033172054) (lf 11068532865974057410602)) (node (lf 855786745484361882) (lf 3391835) (lf 7674638245168773726220) (lf 855786745484361882))))) (node (node (node (node (lf 1335435) (lf 4094074909) (lf 3391845) (lf 1071984264998666266)) (node (lf 46732801187861) (lf 7583965261) (lf 1053968765970890854) (lf 46732801187861)) (node (lf 53328528777241) (lf 123710025195727) (lf 1026913082071089192) (lf 53328528777241)) (node (lf 96768634470540) (lf 1076488969238724782) (lf 983126) (lf 96768634470540))) (node (node (lf 1155211) (lf 125908377247941) (lf 3359091) (lf 7674737355146901635140)) (node (lf 711652314142883974) (lf 14295908500) (lf 131951596797976) (lf 711652314142883974)) (node (lf 11611218083) (lf 13134604257418382426180) (lf 1080958476622889004) (lf 11611218083)) (node (lf 1080961229026295952) (lf 135255098540210) (lf 1008922871206690900) (lf 1080961229026295952))) (node (node (lf 1187979) (lf 663621) (lf 3506559) (lf 1187979)) (node (lf 1269787) (lf 991317) (lf 98966515908636) (lf 1269787)) (node (lf 100616656707747) (lf 131957033582760) (lf 1035926878395613236) (lf 100616656707747)) (node (lf 11363716799950764785684) (lf 1711431637323710524) (lf 1080983765390327898) (lf 11363716799950764785684))) (node (node (lf 11879456909) (lf 112713566560397) (lf 14630871130) (lf 11879456909)) (node (lf 86322065875085) (lf 6510321755) (lf 1026906485001322524) (lf 86322065875085)) (node (lf 58827831877675) (lf 7584194605) (lf 981886981401952314) (lf 58827831877675)) (node (lf 8120606761) (lf 3391803) (lf 7674638242969750470664) (lf 8120606761)))) (node (node (node (lf 73735) (lf 11732412989545260630046) (lf 3408231) (lf 8781505956480817807402)) (node (lf 117108525670547) (lf 123709085556881) (lf 128652189565034) (lf 117108525670547)) (node (lf 123705863938193) (lf 15101206689) (lf 11543429164) (lf 123705863938193)) (node (lf 12819243183) (lf 1657386792527724592) (lf 15301804132) (lf 12819243183))) (node (node (lf 1155085) (lf 125358554316997) (lf 3187075) (lf 1071984267951456326)) (node (lf 1677893641) (lf 6376054807) (lf 954846691940007960) (lf 1677893641)) (node (lf 15369347235) (lf 127558718603460) (lf 116560312827956) (lf 15369347235)) (node (lf 3959857203) (lf 958517) (lf 116556286312532) (lf 3959857203))) (node (node (lf 1302667) (lf 1477224662940811272) (lf 85771236081692) (lf 1302667)) (node (lf 102814874558611) (lf 794649) (lf 8043618171436002656284) (lf 102814874558611)) (node (lf 6715398561535624495238) (lf 13355938164705535475754) (lf 12214517814) (lf 6715398561535624495238)) (node (lf 855784546461073558) (lf 1974497) (lf 1080989262948466788) (lf 855784546461073558))) (node (node (lf 14026940553) (lf 112713499443340) (lf 1106040) (lf 14026940553)) (node (lf 86321998758028) (lf 6510321749) (lf 98967321215016) (lf 86321998758028)) (node (lf 102816082649251) (lf 1957999) (lf 119860458373196) (lf 102816082649251)) (node (lf 11584834534455804051498) (lf 3547567) (lf 1044942874816839688) (lf 11584834534455804051498)))) (node (node (node (lf 1368199) (lf 105015844192414) (lf 3391851) (lf 7674728336952530599984)) (node (lf 117110136316053) (lf 6107603027) (lf 774702704563159064) (lf 117110136316053)) (node (lf 1008894837821472912) (lf 7181492323) (lf 918828890037256236) (lf 1008894837821472912)) (node (lf 16040452267) (lf 811059) (lf 954875279242330188) (lf 16040452267))) (node (node (lf 112711552868493) (lf 126457663250566) (lf 3441021) (lf 112711552868493)) (node (lf 204809) (lf 8120885333) (lf 1053925882802651160) (lf 204809)) (node (lf 15369412777) (lf 128108608643239) (lf 125356405981236) (lf 15369412777)) (node (lf 12148170915) (lf 974903) (lf 1035944470581657684) (lf 12148170915))) (node (node (lf 1433735) (lf 129206509478091) (lf 98965375615028) (lf 1433735)) (node (lf 120409073868947) (lf 12765570287955625000986) (lf 10469687324) (lf 120409073868947)) (node (lf 2751782921) (lf 130857655943338) (lf 128655075131446) (lf 2751782921)) (node (lf 1107989974220062870) (lf 3162383) (lf 720652914045222924) (lf 1107989974220062870))) (node (node (lf 10403094675) (lf 16040730831) (lf 1053954472319729740) (lf 10403094675)) (node (lf 10805829783) (lf 6241820701) (lf 11274993704) (lf 10805829783)) (node (lf 8633913990596238000266) (lf 7449960551) (lf 131955623329876) (lf 8633913990596238000266)) (node (lf 104466155454618) (lf 3490125) (lf 6272586616372495335436) (lf 104466155454618)))) (node (node (node (lf 756688309946753158) (lf 5704884293) (lf 3408241) (lf 1071984266475061296)) (node (lf 954862087519248530) (lf 14698569875) (lf 837753099346460696) (lf 954862087519248530)) (node (lf 1400995) (lf 15772475619) (lf 1026915281094344748) (lf 1400995)) (node (lf 62125695672361) (lf 2023603) (lf 1026932873280389196) (lf 62125695672361))) (node (node (lf 918828891648401546) (lf 4765294601) (lf 3383707) (lf 918828891648401546)) (node (lf 720660063086346376) (lf 991319) (lf 1035911485232824344) (lf 720660063086346376)) (node (lf 125356406571170) (lf 132506789404901) (lf 954862085102796852) (lf 125356406571170)) (node (lf 12282388627) (lf 958557) (lf 126451891093590) (lf 12282388627))) (node (node (lf 1695919) (lf 100344827939107644646129676) (lf 13691347020) (lf 1695919)) (node (lf 8043618171440365453450) (lf 122060489244874) (lf 954848890963263516) (lf 8043618171440365453450)) (node (lf 15637749897) (lf 7315742797) (lf 116560715481146) (lf 15637749897)) (node (lf 3691323417) (lf 3457325) (lf 5903633718300100444168) (lf 3691323417))) (node (node (lf 12013723795) (lf 14966972615) (lf 1035947770391609434) (lf 12013723795)) (node (lf 14966579355) (lf 6510338135) (lf 11275272232) (lf 14966579355)) (node (lf 11068532865973856059404) (lf 1080995317913796814) (lf 15301640278) (lf 11068532865973856059404)) (node (lf 4094124085) (lf 3473755) (lf 1071984264059142156) (lf 4094124085))))) (node (node (node (node (lf 1335443) (lf 4094009373) (lf 3424613) (lf 1071984265401319456)) (node (lf 99516071190675) (lf 7584096337) (lf 1080990363735162982) (lf 99516071190675)) (node (lf 123705863954589) (lf 123710025195679) (lf 98967589650476) (lf 123705863954589)) (node (lf 3154468903) (lf 1974385) (lf 14630715482) (lf 3154468903))) (node (node (lf 1269899) (lf 14228750533) (lf 3391859) (lf 1044943978355015748)) (node (lf 819742003734659206) (lf 117112082825364) (lf 10201530392) (lf 819742003734659206)) (node (lf 12148088995) (lf 1603345246266892386) (lf 100067638165556) (lf 12148088995)) (node (lf 1080961228892078224) (lf 991349) (lf 1026937269984608340) (lf 1080961228892078224))) (node (node (lf 1302673) (lf 5436383241) (lf 3539327) (lf 1302673)) (node (lf 50031738724379) (lf 696345) (lf 819740902141902876) (lf 50031738724379)) (node (lf 100617059377319) (lf 131957033566376) (lf 1053941276905127988) (lf 100617059377319)) (node (lf 12148170901) (lf 210014640652382) (lf 1035953266674679908) (lf 12148170901))) (node (node (lf 14026940557) (lf 114912724033677) (lf 15301959780) (lf 14026940557)) (node (lf 720662262378037388) (lf 6241869909) (lf 1035913684256079900) (lf 720662262378037388)) (node (lf 102816082665643) (lf 7315693645) (lf 1026922977675739194) (lf 102816082665643)) (node (lf 8120606745) (lf 3473723) (lf 1044931879700398088) (lf 8120606745)))) (node (node (node (lf 319495) (lf 105015911309487) (lf 3424615) (lf 1044942877098541098)) (node (lf 117110136283283) (lf 132505178579089) (lf 131950724448368) (lf 117110136283283)) (node (lf 123705863905425) (lf 123709957996704) (lf 125355869110316) (lf 123705863905425)) (node (lf 16040468655) (lf 974947) (lf 15436021862) (lf 16040468655))) (node (node (lf 42334217805837) (lf 1630279) (lf 3375485) (lf 1071984268219891786)) (node (lf 204821) (lf 5839052823) (lf 1008889885857857560) (lf 204821)) (node (lf 15369412771) (lf 13208400242012121219142) (lf 12080300084) (lf 15369412771)) (node (lf 3959873587) (lf 991351) (lf 981901275053113428) (lf 3959873587))) (node (node (lf 1433739) (lf 1663051) (lf 11543863340) (lf 1433739)) (node (lf 120407060603027) (lf 991257) (lf 837755300651417628) (lf 120407060603027)) (node (lf 8486285992611741450374) (lf 131407411962027) (lf 119858981978166) (lf 8486285992611741450374)) (node (lf 1107989974220161190) (lf 1966304) (lf 1053968764695822438) (lf 1107989974220161190))) (node (node (lf 11879587985) (lf 114362968211596) (lf 1138808) (lf 11879587985)) (node (lf 87971467526284) (lf 6510321741) (lf 100066832859176) (lf 87971467526284)) (node (lf 129205167022243) (lf 62129856929895) (lf 13691191372) (lf 129205167022243)) (node (lf 11584834534455804051482) (lf 3424585) (lf 7674737322161552801800) (lf 11584834534455804051482)))) (node (node (node (lf 1630343) (lf 105015844126878) (lf 3441003) (lf 7674737344151785357360)) (node (lf 117110136348821) (lf 6107619411) (lf 98966247473176) (lf 117110136348821)) (node (lf 1008894837687255184) (lf 15504023779) (lf 94566053756972) (lf 1008894837687255184)) (node (lf 12819226791) (lf 13651122103079349665842) (lf 112158239801420) (lf 12819226791))) (node (node (lf 112711552966797) (lf 15436669062) (lf 3473789) (lf 112711552966797)) (node (lf 88520954929301) (lf 5839167513) (lf 83570937479192) (lf 88520954929301)) (node (lf 15369412781) (lf 9076870068535266394278) (lf 128654940913716) (lf 15369412781)) (node (lf 12148170899) (lf 7986798679) (lf 119854821228630) (lf 12148170899))) (node (node (lf 1695879) (lf 129207314784459) (lf 12483387450) (lf 1695879)) (node (lf 6862900449933387776138) (lf 12765570287955624935450) (lf 119857237147676) (lf 6862900449933387776138)) (node (lf 3288670217) (lf 129207784521898) (lf 131953610063926) (lf 3288670217)) (node (lf 3691421737) (lf 3490077) (lf 792710508083281932) (lf 3691421737))) (node (node (lf 12013707411) (lf 13893198023) (lf 1080976070084001868) (lf 12013707411)) (node (lf 12819112095) (lf 6241755165) (lf 119858042454056) (lf 12819112095)) (node (lf 33538393350187) (lf 132507192090855) (lf 14228062292) (lf 33538393350187)) (node (lf 104466155389082) (lf 3424599) (lf 7305676342096147333132) (lf 104466155389082)))) (node (node (node (lf 83572548509830) (lf 6778626117) (lf 3441009) (lf 8191246185913173721150)) (node (lf 1237015) (lf 119860996235410) (lf 112160387203096) (lf 1237015)) (node (lf 1466531) (lf 15504007331) (lf 1035922480349102124) (lf 1466531)) (node (lf 132503030833321) (lf 1859795) (lf 1035940072535146572) (lf 132503030833321))) (node (node (lf 7527046286980976582794) (lf 663623) (lf 3408255) (lf 7527046286980976582794)) (node (lf 87971199107220) (lf 712729) (lf 756690507358601244) (lf 87971199107220)) (node (lf 125356406571176) (lf 128108608659625) (lf 98964100268084) (lf 125356406571176)) (node (lf 12550824099) (lf 893021) (lf 131949449314390) (lf 12550824099))) (node (node (lf 7600842271574581133446) (lf 100344827939109294114897932) (lf 14228217940) (lf 7600842271574581133446)) (node (lf 8043618172539877081226) (lf 122060489244826) (lf 85769960734748) (lf 8043618172539877081226)) (node (lf 1044931881915957384) (lf 7315742765) (lf 12483231802) (lf 1044931881915957384)) (node (lf 8120623145) (lf 3391797) (lf 1044926382142177288) (lf 8120623145))) (node (node (lf 14161207443) (lf 16040714439) (lf 119856096542810) (lf 14161207443)) (node (lf 12819095703) (lf 6376087639) (lf 918826691014000680) (lf 12819095703)) (node (lf 11068532865974057410572) (lf 1080995317913796782) (lf 15435874390) (lf 11068532865974057410572)) (node (lf 4094124077) (lf 3490139) (lf 5903633724897170210836) (lf 4094124077))))))
set_option maxRecDepth 524288 in
private def p12331 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1c1e0f98705837e0704004470383e603ec06c470186260d6c37fc42708120c9a1fec31306b60ff237ec637054a023400446fb844a0a8a37cc08900111bde1d982ff084109c612c827104dd1bd602582588de7105c20086a68de30f3420746ef821a1b8a376c1930dd703ec10b46e983fa157a373c1db0a95153e0ed854e8dc31b8429d46e581f201ec06c46e3872a0712370c20509b10f5e06281f481c70f5c07146df828610741c446dd87620dcc1e344fb83be13ea36dc231065d1b66119833a8daf0dcc0ab46d58d1e0c9a369c3590b991b462c686cf83b6154a2aac1db0aa91b362e983610b9517fe1d885fe8d770d8419345f1848617c20d3c371034d03d607a86ba8d970d6c35346b786b21ada040c0fd010108de07e823687d706441f546c981a20b82363c0d105be0e8c0fc46c58502065402f46c381a21afa2edc1b9039d02be200832681570e8c0e9403f80ce00fa054c0a9015602bc2ed407180e201bc187406b82b601ac0d242238b6a088c2cf421586c20ca4359838a8103020410a46c1823a04ea35fc29905bd1a6607e869886ff0e9418f800886fb0df402e837e8d3b0c4435483730d390aee15b82bb058216c235ec3670649189e196839f054d17fe1b9832e8be3092431345ed8be208ec2f6401986260d6c193400b801600622eec25706a10b6e1b4832881630b9421040ad81561772054c0b1015a02a42ff421585b6085235dc0b701490ff6213841906950e4620c83fc834f0d6417d81a707260e44169c34b082a0f1a0d3c2fb06b2069c16946b984ae09b2348c36106e20c4c348834a85a70b9417d82d28d6f0dbc18a834a8d6b00dc0c24439805600a421c46b38802107a358c28507111abe015802705c11ab631d83c88d5700ac01483d9004a08ac136460986260c9a23ac02b004e0a6417143d1884e0f441c443e788320f9a1eac3d5079111c6015802906b20d8c1b0847507b211c2053c04d0006029a2f3c025004e042c07545df804a009c07540ed804a009c076415787620f220aac1570bce0554304415782a6055c2ef46a986c21a7a353c31306490fee1fd82d48d4b00a40c9805e8d470eec1d2444581f201ec053427784ee08d21c7c20902c207ca0d3c3ff088a0ff420c837106960e3c1e341a1834e01240d0460d82ca0dc430646a1806e03ba34fc311064d1a76198840b08051a6e04881c88d3301d406b469786e20f2234ac19304311a4e14c82a28d230c94347c401082d1a3621383d107191a2e033803c8d130a641524687836607e2342c299054d089e113832c8d07095c171468182d607e201ac03504d519fe12b82dc87af0f5c1e2467d81a20b7a33dc31b001119e614c82dc85b30b9c16c467782d60d4a33ac16b03e519ce0d981f285b30a5416c4671863a0d42337c0f900f6035a11bc2db046d036e06b80db01020b72327c321001119060c681a28027004c07f805e8c730c641964635842e08640dc81f8887b0e0c1c08439863a0d5a13ec27d046510de0d681ec886b193c09d443383320e0a218c127001110be1ab8319064204f2215c6510649108e0318010873b019c133803c83ab066410c41cd839a0e740ea440f8af618d20e2c3ad03890ca61d48328864b0ea4192432787520c9a203c42b081d0fde21583f687df10ac1f744018856101a1f8c433085d0fb621983f087b710cc1ed43e987da0fa21ffc40107fd0fd620083f487af10041eb441988461062208c42308210fce21183f28813108c2044413887a104a205c43d08150f1621c83c4885f10c41e24429885e0f12213c4370789046621a83c4801f003c08c4041804a010201ec0250079053600a814c829f00540a74171805205c20b9c02902e50fae014864082eb00a40ba40a78026029a01dc025007500fe012803e814b004c0524237804e18e206cc02701b1035e01380d681bb009c06e4017802e08da1f2c10b079d0f7621183dc87b30c641ab402187b210a41f54011802200820c3c11b027504660c3811884b300ac12c43978866109c1cb4101802604040524183831a085a032c43f00a710cc1f24039804a01940c18038803b011c029801c87f710fc21983fa8cdb05240e7464387660bf41e5443b835e082c0f7442d80c609e21f1c43d07c510961cb83c50c861092210c3cb07ab0f14321843a87a718ec2014279804a00e2021c2790611006600c804307aa0f4a00fc011003d036e01380da882b10fc0a1c4330829037e01380de823304640a140df80f6037a1eac42d07a90f461e88420842b009c06f4213842a016410943df88660f7a335c0910cd306c40e446678c9e0022332c3b50795198e0d981c88cc3024c152465f8366197604a81c887f310f41fc43e183ea07dc0df8172821b10ac1f0403380660434075465b84ae09a232cc3c7071210ec21e841a823f047c08e81f88caf07d40fc8029023a064c0b9465580e60262119c0170465015e02880570011194e1d483290ca30f14203842b0869193e08f81210749193600b827704650a7e03c829e822f01cc04d4113822e011c089464b810e04ac0044649831e0e0a139c273046b005c11a4647825e0022322c2d3078a0fe4321c43d085d19060918170880b10cc202463f878a0f7421184368c7b0ba412882d88c7710f421d46398102036231bc29b001115ee15e82cb0af518d62c282b90b11) (ReplayFast.packedGroup 6 0x87c1c486b30d790cde18e83368887104422146c38d4a1b5a356c6df069503ce07980d683df0c7433b41ad835a07f40f746a5887e1014354469d87621a7234ac35b0ea918d61ad875e8a0f1c4428340f580e603d21f5c35307d60cea30bc025005609b230ac02700560b8a050c0a103a51826112832c8a67009c014804d009e18d433644ef862e0eec0a4827e80c7018c01e44378c1215da212c165086d0ce619c853283b31cbc0ec439987420e640e843af875e109224cc103042d124e24c84ef03c2124a24cc1e909311826159858489e313c429545e5858a06a22d5c0930d1116961bb8352820f009c01481f8819f033c083418b8316063c1a9457181f202920bac11d02e9156e0fe84368a8f0e8c0e444ed83a6073c07f80a4892f0f342d241e3808e1b3a0b9c1e302e6125c0f484ec8a7f02940e6423d8bca185411e86168197032c16f453d877612a41d244af86d605fa165c2cb095d14b629781e509e914a639f852c8a4f074c03fc07f074912e60248047042d12b60da8647011607220dbc08b001106d60da81b7001112a60dd81bd001110961d8858e858f157c105855884c7098c16341d783ae16221f0c03704d50f1e1d181ce878b042c187439789720bfc25b41e38a7613f40f184a6861b156427e81dd094d0b961728586861701dc03c83a485870ebc3794293837a073a0fac0570705075e161857682e7079c3a0416d85d21bda083c29d05bd015602a81d70a7501563a485268067080c3294001881e0f340008033057a1602019c5910003015428c800103720ebc30484030c76104c01982bd0b0500ce1b885470d2d00062c9805506e2146400085870b0a0ecc17f83c6800306e420780d1020e00cc0fc817303ea0a240008718820f03440fc8173020e05b43564055881e0f3402a82930e76103c3988761072d0a4e1498055058a1b9a149c1b300aa1a6c131c2bd058a0b3c25441ab858a0af42d541a9857a15c202ac5190616164438480550e8a1a9429d85870ab20ed418981ab052616142c982ff0ea1015620781a900aa0c3413141a98b220c4c38483a907c215dc2c3842505ce06a40d583c50ab50f861d4853f0a8214a429e81a90e01015606881070d2a0e8c02a86c2820f103c1f08107061d0c2e39d81b30d360b1a131c40f01a203ac18582630d910b1e25682c70ec512b62d682bf09591d8e15984b68e631cc43b0c09302161d84222c44501d11cbe39883968d87034417146a5881e034436181f502e607e4019872f060a00043524761812602fa3a2c46d0e8a1c123aec049008e08623aac31306951d0e00f815e8b83063410c45558aaa14da2a3c38f0ebd109638483a90b0e0a5417386f30849015601585c100aa1c12294c3a90a8214f42a3853f0a520a5417383130eb91b6e1b786da8e5f03241f047278eaa10a2380c2e707891bce1d983b50ab51b3e02583088d5b1d0c20780d102e600cc000805f04a60c143644295852a0a5c2d6417786de05da31ec28d0512017a1e2c2ff07890e461c8863c87ff1b3c29a42d786960e4416b43d7873e09fa1e2c297078a1bdc1ff820907ae0b521cbc727092d07660ec853a85270ea421f844105260e5a2a7c36906b6148a298c54f0a6105de1b483a90e0205dc356841c8dab1bcc3af46ad880a182220dc6ad0835146e1d486a687f70ecc14b82ff07f60f2a149c2930e5d0f1e1e383d30c1105de189838b02ee1b543af45198a320d641af835b0a351d7e189834c8d4f194435342d985b20e441a5475d877210923adc3a90e011d6612786b68933077c24c4757849e086c134475587f20b5234ac1f90d2a07d23a9c40b08351d461b883b5078d1d3e1b8873587e210fc1e346a3862e1a8a384c7350a75149e38485268e9b06fc0f9474b8e92075e2ac81d709f91d260f281db09dd1d060f2849287c301341f0473f83ca13ca2d2c5a505860b2c39f42bb8b4a0b0c16584ad057616b22d2c5a5058a1d023a3c0e9088a02fa2d2c5a5057a16c23a2c027009a013c10c87368e87009c00281728e830acc2dc473f857216b239ec31506de0d3239dc1b3012e072239cc09305511cde0fa81f700521c12336c027005207da2efc045009a04542ef44af859e0af425741d98e6215640ec84a684e309c413641a784a2069a290c52106be0d6429245c98b920d741af85148b93148c1b585a08aa30eec33643398b12076c2a8427f86720cdc13f823287c3016408183e08a43174c1b285228a3314841b283610a3114862e483690a411cd610185128e670eec18f83a48b8308641f042e585fe0bec2dc41938326170417584e283270b9417884e082e707e40fa819302e51cc60ed81e709311cbe0868401038a1c94192472d85321ca2391c7230b111cae18b833d06591ca611482a28e4f078429347258436020c153472385e21362390c1b9041e07ca2cdc59b09b60bbc271459b85ee0bc42cd437f87760dfa2edc3750bb610540ab471f8bb6105438e45078a0e1312388c2050e211c761ba83b1078d0fd60a483f48e37100434f471984221a9238bc31506ea1b6a38ac1b90e270eec0e94711840613020fdc0c5041207ea387c38f0791176e18a83750695141e103850687eb0eec2ed417d8c7e05f212ec02f078a0fd412e470d89ba0bdc2ca470b8aee1b9e373852c807700ec0c2470983be13b2278c1e509e1)) (q (ReplayFast.packedGroup 6 0xeec0a481cf03a603fc38041af893606ba24ec65f0bc9126e15e870c835f06bc0d984e304c612560e481ed824e0dfa0d7c519057a0b3c24e849b092a12c425a81af041605941b8831303d91c362f2846306991b1636480070861188614b82ff0ba1155e3628662836f049c0da81b70391129614d864683c3155c0f084a48c130c5c30445a9836a0dfc0e440d3853a034c17145a7857a0b142d3414f8236053a031c06301dd142618b827e89670a6c255c1290011053617c814c817302e4055431b86a6083c24242c9862e1c32147c0870c8d0a2e1128621065a0c6c36a405f851e0a2c02f42c1859216a416084aa85930b2415a84b281fb03f410082070a111c6603d81cc8e230a64373470d8c6e14f2383c20f0422017a382c1d30e0306c4052807303911bf631b8108863f0c7c1cf81098daa0a92060c1090181174e1278678856314c4004422f8216174a04fc22f013e0ac22fcc36b0bf10dfe0478008818f0bac06341bd877605241bf80a1837a0282325c64b0cd1037e04b80de81630bec0584547812a1a2206fc547054902fe08580e901be02fa1bcc37906f6017a03fc02f00fd10ae1d4842a8827100c20986348df3025433446db84520aa2222c15d0889151e04b854688c30e7c36c42a188c20a82157c461055d18a623086288cab118432a429d88c20a72307c4610c1d199e23086668923118424846d588c21be21a6c46106990dfe230837e860b1184182453d88c214f233dc4610cf51b2623086c8895b118425646c788c21bf20dac461036918f6230863c89531184254467788c21c12325c4610c95191e230864680bf118402f463788c218da170c64f0ced036e06d82e087d70c741f5400988c20022243c46104521a0c06a84868c9f118432746c5810e10c623084308cfb1184363867d02d20a720dbc461036d180e03980a480fb01f405245e9862a1b6a236c1650bd10ab6156860288c311b415e846086df0d641b746b18bba0e7c33f43b982de07e217ec3b905f9197600686228c4f025432e83a30549188611286268c1708c4316434986c61ac2185c6230c420d2430542a186160a8433346a78d1e1a5234cc1e3061d0fee27082ff09bd031e06383fa8c3f0134271821687570ea41d585b2855f18dc15342ad855a0abc30f44f58a9a16140ef84f48cab0e9414ec29d0011154e2a9858d03be13e200ec0b900e60074052462b85420a7a13dc49f04f619da0c2c16b030918a601486c48c1f0c8437c46018c56183c1a4862885e71c3417a82f309b5147e28e85250d86147a20dc29908350aae15582ad0c0109ae13c826a8c4b00dc138454f8a9e16741b5851c8a9f0da41b3851486bf153c28e835f0b9517be1d486a6898b136417585868923049400441578c76055a0f3c4c50922079c26c45498a9215ba079c69901e60c3a2f5c6790b0d0cc61d883308b7b0d842de40018646000207cc0b90ca9037e07c80de88a7114c23745e986b61b52298c1bb0e6509262988586848b099411440ab873602aa11dc245048608fc11d85ea848b17a412482450bdd17a6312824b0bd11b8e177844e85fb0bf410584208c7f0dcc1c445d38126030a2e8c2eb018e1c9a29cc64d04d110d614c843480c314e4011c55703b6164a006c00d0ba20dd42e9400d86e20dcc2e7400b80460034030800a86630c541ba83308bf3081c01782f70c7e05fa264c2570dce106e14e809a87bf0c4436e84430bfd0e461ab8351032a0e0a1c4c41b07110d2e128839106950c9e1b4840507be1b8c19344c185e20e7c34141038332040c0758281042e034418440fd898207fc26440d781ae037407e82dc87a70f4c36545f586e218d21f3c1650a550d3604a82a5053610c20f6c34d07ce07b21bfc1b106fd036603a80d881970c1c06545d586420bc22d8c0070275038e14283d0816708c4199407f8baa038a00ac01500fd02b605980ac84bb081c1b5825c82fb081c1b5802f05ee05f2295c3590e790dbe1b7838881cf03340fc818101cd111622280bc893f05ac1ab448780120c840b782f184ae0d5a176c2ed05ea0bc42d8406784d209b40338278890b0df41c1827b06ad1196132803c828305040e6407f8236002203ec07d00fd11762f2843688b3026c33440b5893e14ac0f3856e815b02d405642238446171a19bc377066d03ee0fc80fb03e5113e1b383f0844f089c11640ed812e03b2225c44b089d115e04880ec8897112c234846508ba115c0b2802b004a00a4013802f0bf217d412880c708b11206112861688a711240f3845283a302940e843fd87520ff223ec14902bd097e017825e887b10f41aa4473834a061216ac29705a9069e2438481090a11f40d38472820f06e40834687805600a41ab44e38052009c343412385c6048c16e42ed89ba0bb4271469184de09ac10d824f0d210c1618281690e0d0c1600480d50e6d094e129830505b90f66014802b07b11a9e1ad86a685af0d7412882e905ad149e0e781d301fe149c05246f385320a94373c2e30d320b7236fc20b035e07b22d2c31d0b4919c603a807905bd16f61b983b10cb115c61bb8670897b16f425e82b70b690f1e1cd83c683230eac17a83f0829b093c16e412381fa035a08ac1230322053203dc07b0ae101a603481148a9315240ed852a8d9f052c09c46c9836a002404381c88d7b025c33446b3850a) (q (ReplayFast.packedGroup 6 0x149200fc057011e138c0d9801f02921c4c33480730861023e02b801f03620eec0a48713039e03fc25a821700ba066404784610379023e0d887130776073c07f84e0811708f412084d480af015c00f81270cd2138c08880a680ff1b341ad86d280af015c148801f026219ac33481350116049c1a7807f079a0e0a03fc5930a2616342c7855f0b221aa40b2868f0be9015e03f849700ad01fe1398057079a025416540578522015c006813104e601fc09a83a702ee0b9c23c83af0a4203f42bb809b083619c437382f9049e1cd410382f50e3e13a203fc12700fe11d42d4407f826a0a4402b8131098a05da02bc05702620a44139807f026a023c04380a10441023e1d381b701fa13241738593085218ec16086dd056e0e5a03fc01f012a023c1c04057803e015c35e866b04c5015e03f805709c6029e2ab826280ff02b402bc291028e007c09881710082092c1798135045a07b41d38273010e01fc0938175014e048c14e811300ae013c2468159070a1802089c29d096a0f1a053c54f01fa09dc08980a684970254139417182e2098a111c5ad046216d20b8c24b028d029e2ce84e50a3a16ec2e380a7005e08c42fb4147852201fc09a81310b9203f40b88147079a0f5a0b8c58d075205c426583a1043e136c310859882e30ea41f883af081a087c2cf85a10e2e165a0a3c59b0b1a0ea4089407f80fe04c409a80fd0522153c17983a7084e134c20482230d3e163203fc131026a0a441398083008202540a3854f079a01fa0a3c273003e025404782750c9e04c409a81270686051c0b8804903161d0a0a3c145028e05c2053c0a70b950ade2c282b70aed044e328835080ff044c2cd81b500fd0f5e24e81768743165c17485b682ef164c2c681770b1d041629185ef0a3901fe28984d90ade041403f439986d60d942d1438184ea10c21a7c27500110c2e375849905bd0a4624d81ae84eb013425a8687014a0e62139c669003d092e23a855c83a3013425a81d084870e441a7827504d508ee14184a4845708ac1b283690b1508ae28883610a1d08660b080c5098106d60da8512820b129c08284d8840f16d417a84e682ef16440bb851283ff07cc07d821883eb092c121863104e618b20dbc3eb0a4a0d8428e40ed854a0e6c1eb4097812e144a050c3210141029e2b381650a39028632781f50052143200fc457079a007c26e80a6803f007c076837d0142084c1638135040d03b60538091014e0e8434381b6803f029c26e801e812f07fc2af401f814e007c048c1c9012e1a6c131401f803e029c0db843900a2013c05083810615007e1d180a708ae0cfc04881b7008a013c02880ed0c2a007c119822b04760a44355862501420e0422840918122042c22244dd89c606da185c02b0052084c24682c7061511460148213091a114422d848f058e183222bc0a7070706dc22b85de869f0124025838283eb0df4327834f009e07d2269c6530b19063e0c781a2879710fc1e544a1801a0df41a18622840f0d0c32e41ed83da081c2d944798d8a11e417a844c85cf0b9c2d782eb09b9125625084d2814f029c313845c889307b432943518d3e1b2c2e742218d0e1b1210ec3570a320d42103c21d044216720f6c21f044216520dac20709b104160828588814f098c053801f008a1254053801f008a06d2088c08f09c60022056c66309c607b2053c56d009a011408880a7015a11222b6c55d04c515861d486fe8abb049c2d4404780b2011c0d1417182e21212257c3b10c7d07d60fa850c87d70d941b485cc802706640094247840e00bc2574241848e0904309437786ee0faa2aac2a3090218da165c2cb0599121624283528a3306540b8450d86a60d54015864e830306040fc44fb84021882270c1b107761c1226bc6a7003113562f082390bc513462f885ec897716fc17f85c4896f0dc41c442cd89760b3415c84b6897712ec15f85b885cf0bd417384e0822f045c0e4403d807a1a2c34c44cd8af20bac26a44cb89960bdc17484cc8997158417584ca893b12742b682eb09a1134e26982eb0ae5129620281430d961d5c34a43ab81260eaa050c0a1057a1532234c1290c6e0a8a1a6c481012a12920d5c20b0dad028605084d70356028423481af069a13ea26bc0a10aa912f6112812d055d128617a850c893b0bdc17484d681431284050849d097a077c28c84f5056a13ca28cc0a1026a1272286c2e709ad12f60d78547012a04dc15282a90536089425e86468a17120409686370df512ce24081a989661bea050c50b0b4e142c24e84a103a614640d482b509ea1354286858301420bd40bb857e8a3306a415a813109e9142e24e8627035d12f6271844a894b089425282a6896307e407d80d8894306bc2bd849d012207242f381b4893b076c15e852e8757042c35086da850f0a1c1b743278d5e19f2101c203064d0e9e1d383aa84bb0bdc12e435986b21ab21a5c35d0695039e0e080e688d70d9c35942c1858212f2182c66d06090b3e1db85e883c30cfc30440a1814206bc09882cf01fa1a6c1d18661058a0782167c49d035d078628581ff0ab906be16781ae814304c409a80a103a70f342bd41af857a1282050c1af014207840e9857483c311ac1a641d3856a160a0d7c1d303c202860d784b1077605240d881cf014212d6027861e81430eec0a480a1086112c60d781d38362) (ReplayFast.packedGroup 6 0x157c0dc8709033e1b841dd81490e2a0fd402e80ff00d2180c07384ec813f0c4c1ba871d087e050c31a816103f21ad406280d1016a0b5c2c3407d85f20bec19385868033010c009801f009a1b842c9870900f6157c0dc80590b220f3c00c81490e2a0fd407f820f06e20c4c23580b5006e18f4348401980f6157c00c858e80b306e402c868080f707f429d401986ea0f040ab838f0031016606684908097012c12a828904d5011e18885bd029a0d62021c01304c602ec1e680bb0086011c026858500fa01342c980c10b1d011e02680130b0a0ecc0dc83bb02920fd438a852704120844301839f063a0a9c2c8821b01860dc41e983c88087013400980bb00f6011c2c280590b0a163c1db80430b0e0bfc1e683a90b260d841b987348087007c1e6858f0752164c1b080bf00860a1405a404780f601342c280bb008e01662c883cd06b60ecc1d4859306e20ff439a824f05f20bfc2f54047809a004c2c283b302920eec03d80bb0752011c18e80590b26161c1b0811905fe0a5c37b83f70e6a08241b681cd013e0cea03dc04d0b0a02ec03d858f01b20f3403ec04d0b22163c2c2859306fa01f4026801f0026164c2c783750b0a02ec191829901ba02d41298343046a182a06ec375062211aa06cc04d0182030e1e6859281830134060807d8b0e0bfc03e40c18026007c1b98311017e11ac05a40bf853219fc17c807d84620f7a03dc3cd009a007c009807d0b220c4c1dd823b0b260dc423580b500f6161c17586c703cd01ee009804d0b22164c1dd81490b0a0ecc1df829900f60824103407b8526073403d810105bd01f61dd8149063a149c1d181da80b305241dd831d0a4e0e8c03e8059060e0c2c38c82de80fb0c740a483bb00fa01b40e640bb8596004e00980b9809a11ba05bc3110b1d004e0268585009a004c055c2b30aed01761a0847c80b706e433a4047877605240a7404386e60f4200dc01b050d00ce18883610ac1006e3a982ce8027103c1e68012802b028c0604013824a103c0268117064602fc02186fd028a004c25480890106007c38481b706860474090804702be006c21680bb01f202e40e680ab04360824194851f08060f8c01980c3002a017402d848501b202da00ac20908661c1c1a980dd001a096400a860505a218ba019c70904a60414219800d0066181c2fe80e109b1011e37e80bf028a0c8c02183430242004c0cd804702b604ec09a86410346063c1e3805d03160a8c184800d043618cc10a84ba82770c8c1a1829904a60414324800d03ea17ca08bc40f003e045a009c689054a02fc00f832302761bf40218343028a02ac1e3811d01461b94104851f02ba057c216801306fa00342fe861102f21872009c39f0636004a0aec2a507460e7c0c68183090a195a09dc3230db502fe05f8062820b183c09140338bde0c8c019810481870ea421384090d3e046c2a240158aca150421285c280270a6c1cf813d002a08b408e83c7015609541a984b9002501360618005009a0c8c09d8323009a030c002801f027900ce019853682370ea411040738e2601cc276403386d200ca061c0c3035d043e20282030e4a0b6a084c01f030d030e2f286f90bca074c125804d04560744283811b064615ec37e814500860d0c00b80c30212086c05c84d08213194c15e84cc8187013411586930436047419485d508061014205841d057a15fc2c1858106de08fc18885fe80871bf40a281bb000e0eec1398109063e08f4389824101461b9431e811d02ba010c061810f02ee02de32b821680870a8405b826900860c3a115c323045503f607e857083a3074c02681d1027f0c8c09f41d1809a046c1e780bf8126042c330822f0b561bf4154839f003602fc0778465000205bc1ab414f86820cda08dc5e50646046c04a86da823715ec0268117864604fc031822905460aa434983a30daa046c08e83c7015612c405180f9079a0a8c1cf839b00da0d0c0c1815e80db090410b40638216024c031822e809b09bc0e8801f00da000e027804d000612d429f814f0776045a137c1d10c4e1792036c26f00da098a137c64b03a101b604d81d08023108c008806d04dd07460e881ae84e70eec18f827f02961bf20e8c1d104970af429641d183a2090e15e846283a31794092c1250df902e615180b90551045e0d8800303a101e60d883bb022e11643898079066a0e92120c05d03321b62084c1490aa20f1c0dd8108847b0a64158423b800e06ec0a284ec845b04f408e842e844304643778560840f0dc434b84b7047610fa100c2570de5044e08982bd037907de1b4856082a7054c34e41ef8532121c342402782d619d401381f680bf05ac0ff403580be00d20f6c16b03de0dec0ff4113803e124c313811282af1a7c0ab840283d313e40f484a282e30e4c0b841e388c60ad422f41db863a14f20dec52f03b615320bbc37906a505d6112855482e308042e840d3809a034a0b2c4f10add03ce03a80f2804f009c33b4159833a17e20a3c373069104d60f18070826311d414c8531059104ae2388476824f0f341a240db84ae177424f83910502016c06d412384ae090c2ee4113858a02b2088c3e501dd03f63268376815b13cc0ef854a8143028427e4045804a011423940a789260c32050c0a10b250066209801881430674289409b825616a2047c6370549015e1cc851506c6)))) (q (q (ReplayFast.packedGroup 6 0x19a059c01f0165019e112869300cd000619187390216006433080930756099c074800101020f12056c01f015a15da05ac0030225027617b809c815b000c05640b3800613d203bc0030da101a603b80688157120425e40a789020a2a052c00701a50286001874a813f000c124409d86d6097a04dc00306710266085803e811b0dc423640798d720a6434280790d05022e0018548810f0afc26f40858006156201fc03f005d019e13882790dea019a030c00300c101e603a80e5013101ce1d483690c8901be11884de80db0704340827880d3071c04e406584ae0f0c105806906da1ac41aa82f902c2199403286de80d30ed41e1820b079210fc02986df043210ea031c3a902b1015e0018552807f007c01f405580061c2a026c00307fd011600181bd0b0901060018054807f000c053402f8006076200ec0db0245006e1d68205084d0066049810b01dd004e15582ac8023007c08a81ff032e19ca007c06f0349000e00d8011001e004c0018467026e0f6433584e308ea0d34225401180220f3400180110032006e00785e508dd0066007801308ce11d424085e7001e004c23383d9005e041c121801880231bc40078011009e00a4022801c8023006c1dd8149009a004200dc03f001e00441ec81e3003500fe0078013007e0eec0a4804d08cd00fe007801107b2120401f401b8036122201fc00f08ea069c2bd801b891a11ec247801b0905006622d845508f6113400c847e8007003c01f801f000500fe229800e805f11c4095835d091500760028138801f018c1dd8041062e003c0d8801d0e5604bc32a86a30c56072200ec00f005e015c147801c805f018c1dd801d062e003c0d8805700e6052c01786550d4618ac196402f801e06c4031805700e600740a5837f095a01e200ec02f001e192c009800f003e00bc02b8095007e068403181b1068e042400e8712805f00bc007401d803a0552031c0690bca003c0208137003e01b403183cd068a068405086390109018e020800f00ae018c0348263010e19ec195822680db075c034c00f0082015c097837e80c7003c0208057025e05d4147826280af19a40074041801e00bc0098669012a169c04d403f8a06141415a8500805f007c00981e90b19003e017800f00ae0acc031400f80260104017803f001e04b437e40638a5a161202bc5290aed01060178172807f02dc2c6402f801e04cc008c0130afa0af404d400f801e0044125402d802a018a008c02d0022003c09486fd0bc900b6009800f057a15f2008c1af001f0044207800f0b0a00b403180aa805b003c2c2809b002202ac00ac093044a0aa2007c00f02e50046034809b013e003c26c8513034202842c9801102ca00bc1428015007e023200ac0410bf50046007840f013605cc289859306ca02840d0858500d20c5c26c850700da0044045828305120a341c6841d07b606440bf817b0aee00b40b0813104da005402b408b8a72022a036c225015501a6007840f013605cc26c8513079a06840508069050601b40208165005e02362eb85f880d302840d08585068a01a414580aa80db144c2c983650142068426c8507068a0a2c2bb82f500d901a60b28593068a0a1430d405782ee0962007c45d081e0f3429d809b00d2003a026c33f0a11003e20787090136003c0d48063009a15bc17b84d8809b015c1d6858f0b2602e42b7400f8e12026c0a881cb0b0a164c289858f0766003c207858f0136164c289836506e616141d980b5011a15bc1748285028e161c02684af083e0a6406582f90412101c06780b3014a0502046c2250552023425540b58b1e164c1d981e705d60bdc2c380b50042164438b80a3081a0be40a187590cf1003e1b28373075a0f441ea8735084e0a0c14280f105fe104420c80b5001e161c112865b0b2102e61b980e280430c64091400f866214ac05c8021001d02e61f3852b02c6083205bc4f903ca14d204fc3bb067a027c1dd833d0d9e1422051c3b30e3a110c38b409f8292142204dc0130b1901b62ec868c80d30cfc277405d86321772026c3730cb100661d684fa802702e402e809b0c96006404d806900ba004c0268323016e0d7c2d8866b036a0eec0d886270cd204243648667013e1c4c05180f502420eec0e7806d023a047c39082370c7a0c3a05bc3cd06460eec0d8831d074a19ac0da81b70cd20254360829f05e2027e17984488137098c02e809b003201740d88013064619a40c38072803301a40268013079a164c00c84fc80d30174034864b0576017404d80698026013402e809f0cd606d41e7806905da1d6c05b86c9023a16942c840b780ba027c335804d00260f3c03481b505da02da034c66b036a0c8c32f80bb077610d40c982e50eb601a205dc723036a02de2898369016e158204fc04d059902161be8084803300642c74073877601ca042c00d0c390176026846f009a14ec207805d010a004c0268323027e0eac21b4085881e0f34026801309b21b841918593068e0d8404f8577010a0bd408d409f80ba013404f801904e6163a04fc013009a13f203ec3a90dc501ee223864280d303f42b484e90b860d7c1d481710ac10176009817280870dc4169401986c20dcc38d841f02a60e2a009c01f0026114c00c83cd009a007c009804300321b84384807b0abe01642c881b9033e162402e858f00fa027a02ec01f00f6) (ReplayFast.packedGroup 6 0xea400b80dd06b600863a780b28033011404d8643087e014c03e80e1011606b4062845d00ae0ea401e801905f2005c210835b01b900560018112801b02dc12e80210029002606b8018800f1bc400180270eba0034056803502d600a4026800b005600ec003867700121a040f680750242198c07081050066008a015c02b001a00e2015c027001a00d4015816b030a02e42e0818d01f603fc03580690151009e0138034805700a433b816b00be19d407d80490b82066401d818500560d5201ac00301ba03c4056807f058602b40268313075200340058035084e102435d40358626003408281b3015e02f2018c3950855009602d80e0802b146c06e401183860182007c40f012200d2000c001007d003620783cd0a66011c06480cd004a005406e8031041e00440068185001e0694170810300e100c629981d505c10056023802500f2082400a80c9015a013400185c10d6a00c416180ef04a20dc434b84150d290096012853300861d3436340438a6605a43634025808e005420783cd015a010c33a81f301ba01fc0b3810b015a01341898047002a0324062840f0a660f34055802506960b64077824f0c7a0f82021c043081d011e207809901d6103c0c08043836600d601780e080631bc4078402586e203c2010c24f0ae2048200ec057009d0066171809e802f095c04f401581a2027a008c0250061003608380588017002c06982f70116002c06982f7008d002e01f801101ba003401a800b022a0efc00a804d0626007404f84750532151c34486930de61bf42988261049e0b0c07986bf05f20f3402180608023003401a820100ed003601a800b001a10e4052803e801b04541e680350016003400f81b3000600fc008834d012a0d1c076400d806a003402a804c801b018401a80dd0626034c175809f08ea0efc00182c30d26086c1928677080202f2005c00d01de003408a8019079a021401a849d002e04841b983b100420efc17b80e3017e01bc14281470cb20e2420e841f05f20c0418183ed07de101c33c82cf0666093c06e818900ba086c126825b010e002c0a8819d03420d1430c405d88ea1a1431c86710956049a023c01f01950066032800d822a0f34090806d009a0204006809f05d6048c05d400d810200d4090806d009a00640108299002e080406e800d00ba08c406180f9008e08e4046408180da006401a8121077e0ef406a80e501fa13ec118809f002e080402ec00d06fa0172036c03500da045200cc03500aa006203bc09f003b0bac0694019806a0484026801901ba00743788017001a0df402e823101fa02ec17c85d309ad007604f82eb0246028c05f4019809a048400c809f05d602fc04f82eb022a0bfc05d8076803300d423a86f103de02d400c860f003900860108035022a0f3407282eb013e02d4030405d868618b2010c08100ba0484010804d0d8602ec1048305013e0bac091408581ca0bdc074405d80ba0206032813701a60bdc0454065893a1cb401a405d822a019404f82eb019e017403bc3cd01c9017604f82eb0242008402686a503560172032c0f7022a0f3401a80030426044c09083bf00ca037408b85db049e01da032c06501b501760018080806b02ac17a80d28043015424a8387024200d402e802101ba0df418a8085002e0ec4197840d080e050c20f86b706de093c1418269065618b2042c08502410086099802080bb0db402e800c806b015424a8387006a00341c3834502420df400b862d010b047c17a806e80ab045402a806d807e029c259812680ab08940f0808501ce0bac092402b800e00ac132800900aa01d4036405b810a016a065c08501950496349809e816b151c01f405b816a016a054c0b50151021e05a808680df02d40374123816a0fea090c0b50b1d047e05a8222823b02d4374411b816a06d208bc0b50941045605a8722812f02d404b400d816a0032089c0b5058d042e05a8294821302d43844105816a1b8203fc0b500fd040605a846e81fb02d42df40f9816a158a07bc0b50abd03d605a858881e302d42c940ef816a15ba074c0b50b45039e05a84be81cb02d427540e3816a130a070c0b50a75037605a859081b702d42ac40d9816a144a06ac0b50ad5034e05a84d8819f02d426740cb816a13fa061c0b50a2d030605a84fc817f02d426f4081816a131a03cc1f10dd9015e14c809e80ab185c157404f85ba027a01ec6bf013d006614c8079009e07ba000c0930646042c2d580190102000401e402f838600bc0e1800300aa015a059c3cd00c1015e085874680ab024c02a82b30089013602b801f0099023e05980448103198400c810b0e72179c1d5839f048a0e740748357011e0c3c0b78080814b001c37e403586320f6412b805d05e2065408e829d00121a0c33f80a501aa0a04314821d006a0e4205dc6a50db902460d98090813f027c00f808509ed001e190800702de06fc05d82f10e05016e00f84fc806300c402d81b90e0e1a0413d80cd0c9d02f61b8841708821c3c2fa40bb837e0ee205cc0f70b8102b609b80b8815702b402a40a9815202f4253408580f6077c0a88041086e01ec0ef81dd0c4e129a03dc0b501090146028855a80ef1c44055405187d201ea027c229090e095c3734029805200ac02780510879013602680770a8502e60998040816f0c440fb4067833a091a00ac50b002a)) (q (ReplayFast.packedGroup 4 0x6026800501de0d9c04783a90012003c07b8097000203d417782fd00f50006000800981b2013400280ef06ce0ea400580d30236002400f80c100c603c410f800c8013036408d80e1009a1174069800b000a03bc1b383a902fa0584009804d000a03bc1b383a9001610a41fc845d011e0e8c02b816d05fe005c0fd82d4800b103c00a845d000a001c010802500220074326800880230f3400a8005000e01340088361002d008600a8005000e09f4004c00901ed005e02683a9011e034c27d80f6800b016c00b80050279005e02680d908ba00fc00a811b00161bf4001804505860384010804b064208cc00480f702de0d5c1278017052e0bfc039402186d2117408d800b0752004c06e845d008a046c005805705fe008200ac01508ba037c070400188ba00040264015805e003c047811d01ea008c06c8015009a0da41d9845d0752190c058843f00ae043a011c0f5001e03dc22e808f006e000c0898051007e02840b080930222067c35a401985fa036a009c3a90232043415282a30106086c01881c48013016c022800303d6044c00480c701a5002600181eb0426044c22e805b008a0414161800b009a006400482f9007a19bc00940098006044c16183cb08ba015c01f82a50112002402d810500060b0c005804d0752008c227808a8047) (q (ReplayFast.packedGroup 2 0xe08480d90012034c1b580e1075a023c00780f700060064002400981e20dac070845d0202000417b801b07ba0fcc03380c1050a027410d8468800f000422e84b300810016000845d007e00b404d4001800a013422e80ef06ce00040038009002e015c394400b85720f3407a400988ba000420783ab007d) (ReplayFast.packedGroup 1 0x602b4000400380b6000c00380ee8007023c00580d90012034c00182ef0009)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12331 : (runProg 5 (evenMask 217) (s12331,get4 s12331 0) p12331).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h44 h52 h63 h64 h66 h82 h94 h96 h97 h100 h107 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u92 := (R u28 Z1394 28)
  have u108 := (R u44 Z2242 44)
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
  have good : Claims4 f s12331 := ⟨⟨⟨⟨⟨(R u65 Z26 65),(R u62 Z1510 62),Z3763,Z7258⟩,⟨(R u65 Z431 65),(R u71 Z2023 71),Z4656,(R u65 Z431 65)⟩,⟨(R u71 Z749 71),(R u63 Z2418 63),Z5151,(R u71 Z749 71)⟩,⟨(R u82 Z1108 82),(R Z2875 u127 127),(R (R (R Z5621 u32 32) u96 96) u107 107),(R u82 Z1108 82)⟩⟩,⟨⟨(R (R Z190 u66 66) u100 100),(R u36 Z1726 36),Z3829,(R Z7785 u52 52)⟩,⟨Z522,Z2171,(R (R (R Z4829 u32 32) u96 96) u107 107),Z522⟩,⟨(R u82 (R u65 Z847 65) 82),(R u121 Z2551 121),Z5307,(R u82 (R u65 Z847 65) 82)⟩,⟨(R Z1230 u96 96),(R u121 Z2962 121),(R Z5748 u124 124),(R Z1230 u96 96)⟩⟩,⟨⟨(R Z298 u66 66),(R u36 Z1825 36),Z3883,(R Z298 u66 66)⟩,⟨(R (R Z597 u92 92) u108 108),(R u44 Z2252 44),(R (R Z4924 u32 32) u96 96),(R (R Z597 u92 92) u108 108)⟩,⟨Z917,Z2699,(R Z5395 u124 124),Z917⟩,⟨(R u121 Z1280 121),(R u62 Z3192 62),(R Z5821 u124 124),(R u121 Z1280 121)⟩⟩,⟨⟨(R u7 Z335 7),Z1951,(R (R (R Z4434 u32 32) u96 96) u107 107),(R u7 Z335 7)⟩,⟨Z667,(R (R Z2345 u110 110) u125 125),(R Z5034 u124 124),Z667⟩,⟨Z1023,(R u62 Z2783 62),Z5534,Z1023⟩,⟨(R u28 Z1404 28),Z3566,Z6831,(R u28 Z1404 28)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1553,Z3780,(R Z7586 u52 52)⟩,⟨Z470,Z2058,(R Z4704 u124 124),Z470⟩,⟨Z791,(R (R Z2453 u107 107) u127 127),(R (R Z5222 u32 32) u96 96),Z791⟩,⟨(R u7 Z1146 7),(R (R Z2899 u52 52) u64 64),(R (R (R Z5636 u32 32) u96 96) u124 124),(R u7 Z1146 7)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z1761 u66 66) u97 97) u100 100),Z3854,(R Z7806 u52 52)⟩,⟨(R u28 Z554 28),(R (R (R Z2188 u108 108) u110 110) u122 122),(R Z4859 u107 107),(R u28 Z554 28)⟩,⟨(R u82 Z894 82),(R (R Z2586 u18 18) u52 52),(R Z5325 u124 124),(R u82 Z894 82)⟩,⟨Z1235,(R u62 (R u57 Z2970 57) 62),(R Z5756 u107 107),Z1235⟩⟩,⟨⟨(R u71 Z321 71),(R u44 (R u36 Z1833 36) 44),(R (R Z4000 u32 32) u96 96),(R u71 Z321 71)⟩,⟨Z628,(R u44 Z2258 44),(R (R Z4966 u32 32) u96 96),Z628⟩,⟨Z952,Z2735,(R (R Z5432 u32 32) u96 96),Z952⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R u63 (R Z3233 u61 61) 63) u64 64),Z5857,(R (R (R Z1337 u92 92) u94 94) u122 122)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z1971 u110 110) u118 118),(R (R Z4456 u32 32) u96 96),(R u71 Z365 71)⟩,⟨(R (R Z701 u94 94) u110 110),(R u62 Z2356 62),(R Z5052 u124 124),(R (R Z701 u94 94) u110 110)⟩,⟨Z1054,(R u62 Z2790 62),(R Z5582 u124 124),Z1054⟩,⟨(R u28 Z1414 28),Z3596,Z6856,(R u28 Z1414 28)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z1591,Z3789,(R Z7687 u52 52)⟩,⟨Z478,(R Z2079 u100 100),(R (R Z4738 u32 32) u96 96),Z478⟩,⟨(R Z805 u96 96),(R u57 Z2509 57),(R (R Z5244 u32 32) u96 96),(R Z805 u96 96)⟩,⟨(R u71 Z1167 71),(R u57 Z2940 57),(R (R (R Z5648 u32 32) u96 96) u124 124),(R u71 Z1167 71)⟩⟩,⟨⟨Z287,(R u36 Z1773 36),Z3874,(R Z7848 u52 52)⟩,⟨(R u28 Z563 28),Z2215,(R Z4870 u107 107),(R u28 Z563 28)⟩,⟨(R u82 Z901 82),(R Z2635 u52 52),(R (R Z5344 u32 32) u96 96),(R u82 Z901 82)⟩,⟨(R u121 Z1265 121),(R u63 (R u57 Z3029 57) 63),(R Z5772 u124 124),(R u121 Z1265 121)⟩⟩,⟨⟨(R u71 Z326 71),Z1879,(R Z4248 u124 124),(R u71 Z326 71)⟩,⟨Z635,Z2304,(R (R Z4980 u32 32) u96 96),Z635⟩,⟨Z970,(R (R Z2766 u118 118) u125 125),(R (R Z5436 u32 32) u96 96),Z970⟩,⟨(R Z1390 u92 92),Z3335,(R Z5866 u124 124),(R Z1390 u92 92)⟩⟩,⟨⟨(R u71 Z370 71),(R u71 Z2007 71),Z4532,(R u71 Z370 71)⟩,⟨(R u7 Z725 7),(R u62 Z2364 62),(R (R Z5116 u32 32) u96 96),(R u7 Z725 7)⟩,⟨Z1070,(R u63 Z2827 63),(R (R (R Z5608 u32 32) u96 96) u107 107),Z1070⟩,⟨Z1487,Z3672,(R Z6867 u52 52),Z1487⟩⟩⟩,⟨⟨⟨Z162,(R (R Z1604 u96 96) u127 127),Z3806,(R Z7716 u52 52)⟩,⟨(R Z487 u66 66),(R u121 Z2115 121),(R (R Z4800 u32 32) u96 96),(R Z487 u66 66)⟩,⟨(R u1 Z823 1),(R u121 Z2538 121),Z5299,(R u1 Z823 1)⟩,⟨(R u71 Z1175 71),(R u121 Z2955 121),(R Z5730 u124 124),(R u71 Z1175 71)⟩⟩,⟨⟨(R Z294 u66 66),(R u36 Z1819 36),Z3878,(R Z294 u66 66)⟩,⟨Z574,(R u44 (R u36 Z2247 36) 44),(R Z4881 u124 124),Z574⟩,⟨(R u82 (R Z911 u66 66) 82),Z2663,(R (R Z5349 u32 32) u96 96),(R u82 (R Z911 u66 66) 82)⟩,⟨(R u121 Z1274 121),(R u57 Z3034 57),(R (R Z5800 u107 107) u124 124),(R u121 Z1274 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z1923 u97 97),Z4408,(R u71 Z330 71)⟩,⟨Z647,(R Z2320 u61 61),(R (R (R Z4989 u32 32) u96 96) u124 124),Z647⟩,⟨(R u82 Z1000 82),(R u62 Z2774 62),(R (R (R Z5441 u32 32) u96 96) u124 124),(R u82 Z1000 82)⟩,⟨(R u28 Z1397 28),Z3501,(R Z6525 u52 52),(R u28 Z1397 28)⟩⟩,⟨⟨(R u65 Z422 65),(R u71 Z2018 71),(R Z4584 u124 124),(R u65 Z422 65)⟩,⟨(R u71 Z742 71),Z2401,(R (R Z5121 u32 32) u96 96),(R u71 Z742 71)⟩,⟨Z1079,Z2863,(R (R (R Z5617 u32 32) u96 96) u107 107),Z1079⟩,⟨(R (R Z1498 u94 94) u125 125),Z3733,Z6976,(R (R Z1498 u94 94) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u62 Z1518 62),Z3775,Z7262⟩,⟨Z440,Z2030,(R Z4668 u124 124),Z440⟩,⟨(R u71 Z751 71),(R u63 Z2420 63),(R Z5159 u107 107),(R u71 Z751 71)⟩,⟨(R u82 Z1114 82),(R Z2876 u127 127),(R (R (R Z5622 u32 32) u96 96) u107 107),(R u82 Z1114 82)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z1729,Z3830,(R Z7796 u52 52)⟩,⟨Z525,(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R Z4832 u32 32) u96 96),Z525⟩,⟨(R u65 Z849 65),Z2560,(R Z5308 u124 124),(R u65 Z849 65)⟩,⟨(R Z1232 u96 96),(R u121 Z2963 121),(R Z5750 u124 124),(R Z1232 u96 96)⟩⟩,⟨⟨(R u7 Z317 7),(R u44 (R u36 Z1827 36) 44),Z3884,(R u7 Z317 7)⟩,⟨(R (R Z598 u92 92) u108 108),(R u44 (R u36 Z2253 36) 44),(R Z4935 u124 124),(R (R Z598 u92 92) u108 108)⟩,⟨Z938,(R (R Z2713 u100 100) u124 124),(R Z5406 u124 124),Z938⟩,⟨Z1288,(R u62 Z3193 62),(R Z5833 u124 124),Z1288⟩⟩,⟨⟨(R u71 Z361 71),Z1954,(R (R (R Z4436 u32 32) u96 96) u107 107),(R u71 Z361 71)⟩,⟨Z678,(R (R Z2346 u110 110) u125 125),(R Z5040 u124 124),Z678⟩,⟨Z1027,(R u62 Z2786 62),(R (R Z5557 u107 107) u124 124),Z1027⟩,⟨(R u28 Z1408 28),Z3589,Z6832,(R u28 Z1408 28)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u63 Z1566 63),Z3784,(R Z7658 u52 52)⟩,⟨Z472,Z2059,Z4712,Z472⟩,⟨Z797,(R u128 Z2488 128),(R (R Z5237 u32 32) u96 96),Z797⟩,⟨(R u71 Z1158 71),(R (R Z2900 u52 52) u64 64),(R (R Z5640 u32 32) u96 96),(R u71 Z1158 71)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z1762 u66 66) u97 97) u100 100),Z3861,(R Z7817 u52 52)⟩,⟨(R u44 (R u28 Z556 28) 44),(R u44 Z2194 44),Z4863,(R u44 (R u28 Z556 28) 44)⟩,⟨(R u82 Z895 82),(R u82 Z2602 82),(R (R Z5341 u32 32) u96 96),(R u82 Z895 82)⟩,⟨(R u57 Z1239 57),(R u62 (R u57 Z2971 57) 62),(R Z5757 u107 107),(R u57 Z1239 57)⟩⟩,⟨⟨(R u71 Z322 71),(R u44 (R u36 Z1836 36) 44),(R (R Z4072 u32 32) u96 96),(R u71 Z322 71)⟩,⟨Z629,(R u44 (R u36 Z2259 36) 44),Z4968,Z629⟩,⟨Z958,(R Z2740 u61 61),(R (R Z5433 u32 32) u96 96),Z958⟩,⟨Z1341,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z5858 u124 124),Z1341⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z1974 u110 110) u118 118),(R (R Z4460 u32 32) u96 96),(R u71 Z366 71)⟩,⟨(R (R Z702 u94 94) u110 110),(R u62 Z2358 62),(R Z5054 u124 124),(R (R Z702 u94 94) u110 110)⟩,⟨Z1058,(R u62 Z2792 62),(R Z5584 u124 124),Z1058⟩,⟨Z1447,Z3609,Z6858,Z1447⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z1601 u96 96) u127 127),Z3801,Z7705⟩,⟨Z479,Z2083,(R (R Z4755 u32 32) u96 96),Z479⟩,⟨(R Z807 u96 96),(R u57 Z2512 57),(R (R (R Z5245 u32 32) u96 96) u124 124),(R Z807 u96 96)⟩,⟨(R u71 Z1169 71),(R u57 Z2945 57),(R (R (R Z5650 u32 32) u96 96) u124 124),(R u71 Z1169 71)⟩⟩,⟨⟨Z288,(R (R (R Z1813 u97 97) u100 100) u107 107),Z3875,(R Z7852 u52 52)⟩,⟨(R u44 (R u28 Z565 28) 44),(R u44 (R u36 Z2244 36) 44),(R Z4871 u107 107),(R u44 (R u28 Z565 28) 44)⟩,⟨(R u82 Z903 82),(R Z2638 u52 52),(R (R Z5345 u32 32) u96 96),(R u82 Z903 82)⟩,⟨(R u121 Z1268 121),(R u63 (R u57 Z3030 57) 63),(R Z5777 u124 124),(R u121 Z1268 121)⟩⟩,⟨⟨(R u71 Z327 71),Z1899,(R (R Z4264 u32 32) u96 96),(R u71 Z327 71)⟩,⟨Z638,(R Z2316 u61 61),(R (R Z4981 u32 32) u96 96),Z638⟩,⟨(R u28 Z975 28),(R (R Z2767 u118 118) u125 125),(R (R Z5437 u32 32) u96 96),(R u28 Z975 28)⟩,⟨(R Z1391 u92 92),Z3351,(R Z5869 u124 124),(R Z1391 u92 92)⟩⟩,⟨⟨(R u65 Z415 65),(R u71 Z2010 71),Z4536,(R u65 Z415 65)⟩,⟨(R u71 Z733 71),(R u62 Z2365 62),(R (R Z5117 u32 32) u96 96),(R u71 Z733 71)⟩,⟨Z1072,(R u63 Z2830 63),(R (R Z5609 u32 32) u96 96),Z1072⟩,⟨(R (R Z1495 u94 94) u125 125),Z3675,(R Z6883 u52 52),(R (R Z1495 u94 94) u125 125)⟩⟩⟩,⟨⟨⟨Z184,Z1712,Z3826,(R Z7725 u52 52)⟩,⟨(R Z488 u66 66),(R u121 Z2119 121),(R Z4804 u107 107),(R Z488 u66 66)⟩,⟨(R u82 (R u65 Z840 65) 82),(R u121 Z2542 121),Z5300,(R u82 (R u65 Z840 65) 82)⟩,⟨Z1182,(R u121 Z2956 121),(R Z5736 u124 124),Z1182⟩⟩,⟨⟨(R Z295 u66 66),(R u44 (R u36 Z1820 36) 44),Z3880,(R Z295 u66 66)⟩,⟨Z583,(R u44 Z2249 44),(R Z4887 u124 124),Z583⟩,⟨(R u82 (R Z913 u66 66) 82),Z2665,(R (R (R Z5350 u32 32) u96 96) u124 124),(R u82 (R Z913 u66 66) 82)⟩,⟨(R u121 Z1276 121),(R u121 Z3059 121),(R (R Z5805 u107 107) u124 124),(R u121 Z1276 121)⟩⟩,⟨⟨(R u71 Z331 71),Z1947,(R Z4416 u124 124),(R u71 Z331 71)⟩,⟨Z649,Z2334,(R Z5010 u124 124),Z649⟩,⟨(R u82 Z1008 82),(R u62 Z2777 62),(R (R Z5479 u107 107) u124 124),(R u82 Z1008 82)⟩,⟨(R u28 Z1398 28),Z3528,Z6731,(R u28 Z1398 28)⟩⟩,⟨⟨(R u65 Z424 65),(R u71 Z2019 71),(R (R Z4616 u107 107) u124 124),(R u65 Z424 65)⟩,⟨(R u71 Z745 71),(R u63 Z2404 63),(R (R Z5123 u32 32) u96 96),(R u71 Z745 71)⟩,⟨(R Z1098 u18 18),Z2864,(R (R (R Z5618 u32 32) u96 96) u107 107),(R Z1098 u18 18)⟩,⟨(R Z1499 u125 125),Z3735,Z6987,(R Z1499 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u62 Z1519 62),Z3776,(R Z7397 u52 52)⟩,⟨Z459,(R u36 Z2042 36),Z4696,Z459⟩,⟨Z771,Z2429,(R Z5181 u124 124),Z771⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z2877 u127 127),(R (R (R (R Z5623 u32 32) u96 96) u107 107) u124 124),(R (R Z1126 u94 94) u118 118)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z1755,Z3833,Z7798⟩,⟨(R Z541 u107 107),(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R Z4835 u32 32) u96 96),(R Z541 u107 107)⟩,⟨(R u82 Z891 82),(R Z2581 u52 52),(R Z5310 u124 124),(R u82 Z891 82)⟩,⟨(R Z1233 u96 96),(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z5754 u107 107),(R Z1233 u96 96)⟩⟩,⟨⟨(R u71 Z318 71),(R u44 (R u36 Z1829 36) 44),Z3885,(R u71 Z318 71)⟩,⟨Z599,(R u44 (R u36 Z2256 36) 44),(R (R Z4939 u32 32) u96 96),Z599⟩,⟨Z945,(R (R Z2717 u100 100) u124 124),(R Z5410 u124 124),Z945⟩,⟨(R Z1313 u18 18),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z5835 u124 124),(R Z1313 u18 18)⟩⟩,⟨⟨(R u71 Z363 71),Z1957,(R (R Z4440 u32 32) u96 96),(R u71 Z363 71)⟩,⟨Z683,(R u62 Z2351 62),(R Z5045 u124 124),Z683⟩,⟨Z1032,(R u62 Z2787 62),(R Z5564 u124 124),Z1032⟩,⟨(R u28 Z1409 28),Z3591,Z6834,(R u28 Z1409 28)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z1574 u32 32),Z3786,Z7659⟩,⟨Z473,Z2071,(R Z4716 u124 124),Z473⟩,⟨Z799,(R u128 Z2500 128),(R (R (R Z5238 u32 32) u96 96) u107 107),Z799⟩,⟨(R u71 Z1163 71),(R (R Z2904 u52 52) u64 64),(R (R (R Z5641 u32 32) u96 96) u124 124),(R u71 Z1163 71)⟩⟩,⟨⟨Z247,(R (R Z1764 u66 66) u100 100),Z3866,(R Z7832 u52 52)⟩,⟨(R u28 Z560 28),(R u44 Z2196 44),(R Z4866 u124 124),(R u28 Z560 28)⟩,⟨(R u82 Z897 82),(R (R Z2607 u118 118) u122 122),(R (R Z5342 u32 32) u96 96),(R u82 Z897 82)⟩,⟨(R u57 Z1242 57),(R u62 (R u57 Z2972 57) 62),(R (R Z5759 u107 107) u124 124),(R u57 Z1242 57)⟩⟩,⟨⟨(R u71 Z324 71),(R (R u36 Z1841 36) u52 52),(R Z4116 u124 124),(R u71 Z324 71)⟩,⟨Z631,(R u44 (R u36 Z2260 36) 44),Z4971,Z631⟩,⟨Z964,(R Z2741 u61 61),(R (R (R Z5434 u32 32) u96 96) u107 107),Z964⟩,⟨(R Z1388 u92 92),(R u128 (R u126 Z3304 126) 128),(R Z5860 u124 124),(R Z1388 u92 92)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z1975 u110 110) u118 118),(R (R (R Z4462 u32 32) u96 96) u124 124),(R u71 Z367 71)⟩,⟨(R (R Z703 u94 94) u110 110),(R u62 Z2360 62),(R (R Z5075 u32 32) u96 96),(R (R Z703 u94 94) u110 110)⟩,⟨Z1060,Z2825,(R (R Z5600 u32 32) u96 96),Z1060⟩,⟨(R Z1469 u61 61),Z3620,(R Z6861 u52 52),(R Z1469 u61 61)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z1602 u96 96) u127 127),Z3803,Z7707⟩,⟨Z482,(R u57 Z2089 57),(R Z4775 u107 107),Z482⟩,⟨(R Z809 u96 96),(R u57 Z2518 57),(R Z5266 u124 124),(R Z809 u96 96)⟩,⟨(R u71 Z1171 71),(R u57 Z2946 57),(R Z5715 u124 124),(R u71 Z1171 71)⟩⟩,⟨⟨Z289,(R (R Z1814 u97 97) u100 100),Z3876,Z289⟩,⟨(R u44 (R u28 Z566 28) 44),(R u44 Z2245 44),(R Z4872 u107 107),(R u44 (R u28 Z566 28) 44)⟩,⟨(R u82 Z905 82),Z2643,(R (R Z5346 u32 32) u96 96),(R u82 Z905 82)⟩,⟨(R u121 Z1270 121),(R u63 (R u57 Z3031 57) 63),(R Z5781 u124 124),(R u121 Z1270 121)⟩⟩,⟨⟨(R u71 Z328 71),Z1900,(R Z4308 u124 124),(R u71 Z328 71)⟩,⟨Z644,(R Z2318 u61 61),(R (R (R Z4982 u32 32) u96 96) u107 107),Z644⟩,⟨(R u28 Z978 28),(R (R Z2769 u118 118) u125 125),(R (R Z5439 u32 32) u96 96),(R u28 Z978 28)⟩,⟨(R Z1392 u92 92),Z3382,Z6041,(R Z1392 u92 92)⟩⟩,⟨⟨(R u65 Z418 65),(R u71 Z2013 71),Z4540,(R u65 Z418 65)⟩,⟨(R u71 Z736 71),(R u62 Z2367 62),(R (R (R Z5118 u32 32) u96 96) u107 107),(R u71 Z736 71)⟩,⟨Z1074,(R u63 Z2836 63),(R (R Z5614 u32 32) u96 96),Z1074⟩,⟨(R (R Z1496 u94 94) u125 125),Z3677,Z6920,(R (R Z1496 u94 94) u125 125)⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),(R u36 Z1723 36),Z3827,(R Z7732 u52 52)⟩,⟨(R Z491 u66 66),(R u121 Z2128 121),(R Z4817 u107 107),(R Z491 u66 66)⟩,⟨(R u82 (R u65 Z843 65) 82),(R u121 Z2544 121),(R Z5301 u124 124),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1195,(R u121 Z2957 121),(R Z5741 u124 124),Z1195⟩⟩,⟨⟨(R Z296 u66 66),(R u36 Z1822 36),Z3881,(R Z296 u66 66)⟩,⟨(R Z593 u92 92),(R u44 (R u36 Z2250 36) 44),(R Z4896 u124 124),(R Z593 u92 92)⟩,⟨(R u82 (R Z915 u66 66) 82),Z2693,(R Z5380 u124 124),(R u82 (R Z915 u66 66) 82)⟩,⟨(R u121 Z1277 121),(R u62 Z3189 62),(R (R Z5809 u107 107) u124 124),(R u121 Z1277 121)⟩⟩,⟨⟨(R u71 Z332 71),Z1949,(R (R Z4428 u32 32) u96 96),(R u71 Z332 71)⟩,⟨Z650,(R (R Z2342 u110 110) u125 125),(R Z5019 u124 124),Z650⟩,⟨(R u82 Z1012 82),(R u62 Z2780 62),(R (R Z5511 u32 32) u96 96),(R u82 Z1012 82)⟩,⟨(R u28 Z1402 28),Z3531,Z6749,(R u28 Z1402 28)⟩⟩,⟨⟨(R u65 Z427 65),(R u71 Z2021 71),Z4632,(R u65 Z427 65)⟩,⟨(R u71 Z746 71),(R u63 Z2407 63),(R (R (R Z5125 u32 32) u96 96) u124 124),(R u71 Z746 71)⟩,⟨(R Z1101 u18 18),(R Z2872 u127 127),(R (R (R Z5619 u32 32) u96 96) u107 107),(R Z1101 u18 18)⟩,⟨(R u62 Z1507 62),Z3738,(R Z7036 u52 52),(R u62 Z1507 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u62 Z1520 62),Z3778,(R Z7488 u52 52)⟩,⟨Z469,(R u36 Z2047 36),Z4700,Z469⟩,⟨Z788,Z2431,(R (R Z5195 u32 32) u96 96),Z788⟩,⟨(R u7 Z1141 7),Z2878,(R (R (R Z5630 u32 32) u96 96) u124 124),(R u7 Z1141 7)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z1760 u66 66) u97 97) u100 100),Z3835,(R Z7801 u52 52)⟩,⟨(R Z545 u107 107),(R (R Z2187 u110 110) u122 122),(R (R (R Z4836 u32 32) u96 96) u124 124),(R Z545 u107 107)⟩,⟨(R u82 Z892 82),(R (R Z2582 u18 18) u52 52),(R (R Z5314 u32 32) u96 96),(R u82 Z892 82)⟩,⟨(R Z1234 u96 96),(R u62 (R u57 Z2966 57) 62),(R Z5755 u107 107),(R Z1234 u96 96)⟩⟩,⟨⟨(R u71 Z320 71),(R u36 Z1831 36),Z3886,(R u71 Z320 71)⟩,⟨Z609,(R u44 (R u36 Z2257 36) 44),(R Z4964 u124 124),Z609⟩,⟨Z948,(R (R Z2718 u100 100) u124 124),(R Z5413 u124 124),Z948⟩,⟨(R u82 Z1322 82),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z5855 u124 124),(R u82 Z1322 82)⟩⟩,⟨⟨(R u71 Z364 71),Z1963,(R (R Z4448 u32 32) u96 96),(R u71 Z364 71)⟩,⟨(R Z699 u94 94),(R u62 Z2354 62),(R Z5049 u124 124),(R Z699 u94 94)⟩,⟨Z1051,(R u62 Z2789 62),(R Z5575 u124 124),Z1051⟩,⟨(R u28 Z1410 28),Z3594,(R Z6837 u52 52),(R u28 Z1410 28)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1590,Z3787,(R Z7665 u52 52)⟩,⟨Z476,Z2072,(R Z4724 u124 124),Z476⟩,⟨Z802,(R (R Z2502 u108 108) u110 110),(R (R Z5241 u32 32) u96 96),Z802⟩,⟨(R u71 Z1165 71),(R u57 Z2939 57),(R (R (R Z5645 u32 32) u96 96) u124 124),(R u71 Z1165 71)⟩⟩,⟨⟨Z267,Z1765,Z3873,(R Z7842 u52 52)⟩,⟨(R u44 (R u28 Z562 28) 44),(R u44 Z2198 44),(R Z4869 u107 107),(R u44 (R u28 Z562 28) 44)⟩,⟨(R u82 Z899 82),(R Z2634 u52 52),(R (R (R Z5343 u32 32) u96 96) u107 107),(R u82 Z899 82)⟩,⟨(R u57 Z1248 57),(R u63 (R u57 Z3019 57) 63),(R Z5766 u124 124),(R u57 Z1248 57)⟩⟩,⟨⟨(R u71 Z325 71),Z1871,(R (R Z4204 u32 32) u96 96),(R u71 Z325 71)⟩,⟨Z632,(R u44 (R u36 Z2262 36) 44),(R Z4977 u124 124),Z632⟩,⟨Z966,Z2758,(R (R Z5435 u32 32) u96 96),Z966⟩,⟨(R Z1389 u92 92),(R u128 (R (R (R Z3315 u96 96) u124 124) u127 127) 128),(R Z5864 u124 124),(R Z1389 u92 92)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z1976 u110 110) u118 118),(R (R (R Z4464 u32 32) u96 96) u124 124),(R u71 Z368 71)⟩,⟨(R (R Z704 u94 94) u110 110),(R u62 Z2362 62),(R (R Z5089 u32 32) u96 96),(R (R Z704 u94 94) u110 110)⟩,⟨Z1067,Z2826,(R (R (R Z5606 u32 32) u96 96) u124 124),Z1067⟩,⟨(R Z1470 u61 61),Z3654,Z6864,(R Z1470 u61 61)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z1603 u96 96) u127 127),Z3805,Z7713⟩,⟨Z485,(R u57 Z2095 57),(R (R Z4786 u32 32) u96 96),Z485⟩,⟨(R Z810 u96 96),(R u121 Z2535 121),(R (R Z5283 u107 107) u124 124),(R Z810 u96 96)⟩,⟨(R u71 Z1172 71),(R (R u57 Z2948 57) u61 61),(R (R Z5723 u107 107) u124 124),(R u71 Z1172 71)⟩⟩,⟨⟨Z293,(R (R (R Z1815 u97 97) u100 100) u107 107),Z3877,Z293⟩,⟨Z573,(R u44 Z2246 44),(R (R Z4874 u107 107) u124 124),Z573⟩,⟨(R u82 Z908 82),Z2661,(R (R Z5348 u32 32) u96 96),(R u82 Z908 82)⟩,⟨(R u121 Z1271 121),(R u57 Z3032 57),(R (R Z5794 u107 107) u124 124),(R u121 Z1271 121)⟩⟩,⟨⟨(R u71 Z329 71),Z1905,(R (R Z4372 u32 32) u96 96),(R u71 Z329 71)⟩,⟨Z646,(R Z2319 u61 61),(R (R Z4983 u32 32) u96 96),Z646⟩,⟨(R u28 Z987 28),(R (R Z2770 u118 118) u125 125),(R (R Z5440 u32 32) u96 96),(R u28 Z987 28)⟩,⟨(R u28 Z1396 28),Z3456,Z6057,(R u28 Z1396 28)⟩⟩,⟨⟨(R u65 Z421 65),(R u71 Z2016 71),Z4544,(R u65 Z421 65)⟩,⟨(R u71 Z739 71),(R u62 Z2368 62),(R (R Z5119 u32 32) u96 96),(R u71 Z739 71)⟩,⟨Z1078,Z2852,(R (R (R Z5615 u32 32) u96 96) u124 124),Z1078⟩,⟨(R (R Z1497 u94 94) u125 125),Z3719,Z6975,(R (R Z1497 u94 94) u125 125)⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),(R u36 Z1724 36),Z3828,Z7779⟩,⟨Z493,(R (R Z2131 u97 97) u107 107),(R (R Z4827 u32 32) u96 96),Z493⟩,⟨(R u82 (R u65 Z845 65) 82),(R u121 Z2548 121),(R Z5305 u124 124),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1221,(R u121 Z2961 121),(R Z5745 u124 124),Z1221⟩⟩,⟨⟨Z297,(R u44 (R u36 Z1823 36) 44),Z3882,Z297⟩,⟨(R (R Z595 u92 92) u108 108),(R u44 (R u36 Z2251 36) 44),(R Z4919 u124 124),(R (R Z595 u92 92) u108 108)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2696,(R (R Z5388 u107 107) u124 124),(R u82 (R Z916 u66 66) 82)⟩,⟨(R u121 Z1279 121),(R u62 Z3191 62),(R (R Z5814 u107 107) u124 124),(R u121 Z1279 121)⟩⟩,⟨⟨(R u71 Z333 71),Z1950,(R (R Z4432 u32 32) u96 96),(R u71 Z333 71)⟩,⟨Z651,(R (R Z2344 u110 110) u125 125),(R (R Z5027 u107 107) u124 124),Z651⟩,⟨(R Z1021 u92 92),(R u62 Z2781 62),(R (R (R Z5519 u32 32) u96 96) u124 124),(R Z1021 u92 92)⟩,⟨(R u28 Z1403 28),Z3564,(R Z6816 u52 52),(R u28 Z1403 28)⟩⟩,⟨⟨(R u65 Z428 65),(R u71 Z2022 71),(R Z4644 u124 124),(R u65 Z428 65)⟩,⟨(R u71 Z748 71),(R u63 Z2413 63),(R Z5146 u124 124),(R u71 Z748 71)⟩,⟨(R Z1102 u18 18),(R Z2873 u127 127),(R (R (R Z5620 u32 32) u96 96) u107 107),(R Z1102 u18 18)⟩,⟨(R u62 Z1509 62),Z3739,Z7038,(R u62 Z1509 62)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12331 ok12331)
