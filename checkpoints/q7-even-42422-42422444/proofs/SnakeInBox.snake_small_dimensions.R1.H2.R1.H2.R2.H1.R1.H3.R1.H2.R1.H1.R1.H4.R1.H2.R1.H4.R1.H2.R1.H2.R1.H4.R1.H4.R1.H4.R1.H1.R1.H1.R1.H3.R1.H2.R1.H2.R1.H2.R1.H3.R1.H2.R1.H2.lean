import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s25770 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3219847) (lf 57349) (lf 57349)) (node (lf 11879637157) (lf 119859250413626) (lf 11879637157) (lf 11879637157)) (node (lf 8486466157489704943750) (lf 1071957876316946452) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16712016101)) (node (node (lf 1400971) (lf 864793392096739386) (lf 1400971) (lf 1400971)) (node (lf 4228243495) (lf 139652607492186) (lf 4228243495) (lf 4228243495)) (node (lf 14966989007) (lf 882806693175001126) (lf 14966989007) (lf 14966989007)) (lf 206716307161192)) (node (node (lf 14161191059) (lf 1144037459715145824) (lf 14161191059) (lf 14161191059)) (node (lf 855785096216887446) (lf 1103478676735262756) (lf 855785096216887446) (lf 855785096216887446)) (lf 1761493) (lf 3162391)) (node (node (lf 4228112407) (lf 1144037459110920220) (lf 4228112407) (lf 4228112407)) (node (lf 106115691389089) (lf 999900281473581064) (lf 106115691389089) (lf 106115691389089)) (lf 193520556818464) (lf 3342661))) (node (node (node (lf 1597573) (lf 98959536390155) (lf 1597573) (lf 1597573)) (node (lf 12416589961) (lf 8412724209487914467392) (lf 12416589961) (lf 12416589961)) (node (lf 1908945) (lf 8191102048734865047574) (lf 1908945) (lf 1908945)) (lf 1648378493358686254)) (node (node (lf 139275) (lf 981890280943468608) (lf 139275) (lf 139275)) (node (lf 11215908654132681342992) (lf 1103458883646619656) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 15101206733) (lf 1044949475108126800) (lf 15101206733) (lf 15101206733)) (lf 1720444884563640382)) (node (node (lf 117110136283283) (lf 16644137080) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638576050203) (lf 1103490772168654896) (lf 34638576050203) (lf 34638576050203)) (lf 12765570287405265141786) (lf 3391773)) (node (node (lf 15033958561) (lf 9371864818334892130348) (lf 15033958561) (lf 15033958561)) (node (lf 5033746499) (lf 7674512144379207122956) (lf 5033746499) (lf 5033746499)) (lf 1876195) (lf 3342673))) (node (node (node (lf 2483200005) (lf 136348770959388) (lf 2483200005) (lf 2483200005)) (node (lf 12550791339) (lf 126457528238156) (lf 12550791339) (lf 12550791339)) (node (lf 1679437) (lf 828759098794573850) (lf 1679437) (lf 1679437)) (lf 2023669)) (node (node (lf 1695879) (lf 13690830855) (lf 1695879) (lf 1695879)) (node (lf 1482931) (lf 134702523580428) (lf 1482931) (lf 1482931)) (lf 14430134419) (lf 17249018049)) (node (node (lf 2214764553) (lf 918836583665713180) (lf 2214764553) (lf 2214764553)) (node (lf 12685107381) (lf 1103503967784779846) (lf 12685107381) (lf 12685107381)) (lf 14832804045) (lf 3195179)) (node (node (lf 8338730055520019054755) (lf 8043618184630142189620) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 46734412128261) (lf 1044936278015803404) (lf 46734412128261) (lf 46734412128261)) (lf 9003056068993060733092) (lf 3277151))) (node (node (node (lf 581639) (lf 864790093561856052) (lf 581639) (lf 581639)) (node (lf 95119232770189) (lf 123159664394326) (lf 95119232770189) (lf 95119232770189)) (node (lf 990906280989769868) (lf 999900283084193824) (lf 990906280989769868) (lf 990906280989769868)) (lf 8523817079)) (node (node (lf 11879456909) (lf 1026938371845161046) (lf 11879456909) (lf 11879456909)) (node (lf 103915996881045) (lf 1103512760522489876) (lf 103915996881045) (lf 103915996881045)) (lf 47834326425623) (lf 3211529)) (node (node (lf 18143888236565) (lf 1026937269984591900) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953575599) (lf 7674521149379438624776) (lf 12953575599) (lf 12953575599)) (lf 105785658228184424664121374) (lf 3506491)) (node (node (lf 15369281669) (lf 8412697181293080428596) (lf 15369281669) (lf 15369281669)) (node (lf 125908377247941) (lf 6272631656766815633428) (lf 125908377247941) (lf 125908377247941)) (lf 127008828350631) (lf 3285391)))) (node (node (node (node (lf 548869) (lf 3408255) (lf 548869) (lf 548869)) (node (lf 12416589991) (lf 125356808634426) (lf 12416589991) (lf 12416589991)) (node (lf 13356277897) (lf 7305604289999667413014) (lf 13356277897) (lf 13356277897)) (lf 16040878251)) (node (node (lf 81000833945388945089052676) (lf 963872580610506763) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879702695) (lf 126458870415456) (lf 11879702695) (lf 11879702695)) (node (lf 16040714443) (lf 999900283486847014) (lf 16040714443) (lf 16040714443)) (lf 16712016057)) (node (node (lf 12013756563) (lf 15301640203) (lf 12013756563) (lf 12013756563)) (node (lf 1107989974287171734) (lf 1103475378334548006) (lf 1107989974287171734) (lf 1107989974287171734)) (lf 2040023) (lf 3293463)) (node (node (lf 6509830175) (lf 16643981340) (lf 6509830175) (lf 6509830175)) (node (lf 106115557105825) (lf 5534689831825006821388) (lf 106115557105825) (lf 106115557105825)) (lf 15101321425) (lf 3260743))) (node (node (node (lf 1335443) (lf 112155286536203) (lf 1335443) (lf 1335443)) (node (lf 828759099600830600) (lf 136352327729216) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1663051) (lf 1044936278686892054) (lf 1663051) (lf 1663051)) (lf 17114718439)) (node (node (lf 385035) (lf 1026926274868150283) (lf 385035) (lf 385035)) (node (lf 1369129474381414416) (lf 1103473177297993736) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1008921229322190992) (lf 8781587036667273412678) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 140204310388927)) (node (node (lf 116560313360530) (lf 810742494416699420) (lf 116560313360530) (lf 116560313360530)) (node (lf 1414162721943142426) (lf 134702926594110) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 122610245001371) (lf 3178785)) (node (node (lf 2617548835) (lf 119858310889516) (lf 2617548835) (lf 2617548835)) (node (lf 13624713411) (lf 6125012663782550487052) (lf 13624713411) (lf 13624713411)) (lf 15504007363) (lf 3490133))) (node (node (node (lf 11074084997) (lf 918828887084204043) (lf 11074084997) (lf 11074084997)) (node (lf 26941055131685) (lf 119860995244116) (lf 26941055131685) (lf 26941055131685)) (node (lf 42336231399437) (lf 8191246166121964421146) (lf 42336231399437) (lf 42336231399437)) (lf 2023651)) (node (node (lf 1140957193) (lf 1144026463994478603) (lf 1140957193) (lf 1140957193)) (node (lf 1532083) (lf 1103469879568367636) (lf 1532083) (lf 1532083)) (lf 186922681647172) (lf 3187075)) (node (node (lf 1269787) (lf 12482723868) (lf 1269787) (lf 1269787)) (node (lf 12685058221) (lf 1103509466014089296) (lf 12685058221) (lf 12685058221)) (lf 53332690034767) (lf 3211569)) (node (node (lf 55528894275589) (lf 7527136372163099492404) (lf 55528894275589) (lf 55528894275589)) (node (lf 11953940565910645915652) (lf 8191029990041315360788) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 61029942616135) (lf 3440993))) (node (node (node (lf 1630343) (lf 954862082686615563) (lf 1630343) (lf 1630343)) (node (lf 792728653582860428) (lf 126458199326806) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5436465227) (lf 8191237162221244547104) (lf 5436465227) (lf 5436465227)) (lf 8523800663)) (node (node (lf 14026940553) (lf 1117010364392734806) (lf 14026940553) (lf 14026940553)) (node (lf 12416606375) (lf 1103496267982045206) (lf 12416606375) (lf 12416606375)) (lf 12618104422856248672326) (lf 3326217)) (node (node (lf 10477894764999764770828) (lf 981902372551442460) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 17114325179) (lf 6272586614173472079880) (lf 17114325179) (lf 17114325179)) (lf 140202833862875) (lf 3277119)) (node (node (lf 1368103) (lf 126455917625396) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 8191102047635353419796) (lf 1630279) (lf 1630279)) (lf 9076870068535266394310) (lf 3359091)))) (node (node (node (node (lf 548875) (lf 98965106622475) (lf 548875) (lf 548875)) (node (lf 15637880999) (lf 112163071557696) (lf 15637880999) (lf 15637880999)) (node (lf 1908935) (lf 6125039690877872898070) (lf 1908935) (lf 1908935)) (lf 15973761194)) (node (node (lf 112709673787525) (lf 12482723851) (lf 112709673787525) (lf 112709673787525)) (node (lf 12819226795) (lf 126459138850916) (lf 12819226795) (lf 12819226795)) (node (lf 1712209) (lf 828759099868315690) (lf 1712209) (lf 1712209)) (lf 2105533)) (node (node (lf 1946329107) (lf 15436144742) (lf 1946329107) (lf 1946329107)) (node (lf 16711622837) (lf 1103492970520854566) (lf 16711622837) (lf 16711622837)) (lf 2040033) (lf 3490073)) (node (node (lf 53330676293661) (lf 8043591158634331406380) (lf 53330676293661) (lf 53330676293661)) (node (lf 9445602264933595545776) (lf 6124985642184786214924) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 123709890896033) (lf 3195211))) (node (node (node (lf 1089541) (lf 117653515763723) (lf 1089541) (lf 1089541)) (node (lf 1044936280432230536) (lf 117661435084876) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 12175256455500754599946) (lf 828750302701420570) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 17114718383)) (node (node (lf 81605370723245044590002182) (lf 1116998269764829248) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879686289) (lf 1103486371437723656) (lf 11879686289) (lf 11879686289)) (lf 6107619411) (lf 1153061708850118846)) (node (node (lf 1237015) (lf 918833285130780700) (lf 1237015) (lf 1237015)) (node (lf 105015911211163) (lf 134704134553680) (lf 105015911211163) (lf 105015911211163)) (lf 999920078253801626) (lf 3227941)) (node (node (lf 6644097059) (lf 125355869110316) (lf 6644097059) (lf 6644097059)) (node (lf 14161600707) (lf 7453178237092054122508) (lf 14161600707) (lf 14161600707)) (lf 1876069) (lf 3490135))) (node (node (node (lf 11074183301) (lf 1008900880973791243) (lf 11074183301) (lf 11074183301)) (node (lf 26941055082509) (lf 9371954912317672259668) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436448781) (lf 8191093047033168429088) (lf 5436448781) (lf 5436448781)) (lf 1859763)) (node (node (lf 2214731785) (lf 1026937269984591883) (lf 2214731785) (lf 2214731785)) (node (lf 12550824083) (lf 1103478675661520916) (lf 12550824083) (lf 12550824083)) (lf 186922681532436) (lf 3293443)) (node (node (lf 85232590831888008332066826) (lf 963875879145439260) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356244511) (lf 5460866824533992112136) (lf 35738356244511) (lf 35738356244511)) (lf 69825498701911) (lf 3375413)) (node (node (lf 15369281699) (lf 8043735278220454035508) (lf 15369281699) (lf 15369281699)) (node (lf 117111747289283) (lf 6272613642368306118676) (lf 117111747289283) (lf 117111747289283)) (lf 56631493189671) (lf 3391845))) (node (node (node (lf 1187977) (lf 1035926879402246196) (lf 1187977) (lf 1187977)) (node (lf 1433647) (lf 139652339056726) (lf 1433647) (lf 1433647)) (node (lf 5302214727) (lf 8560289137286418513952) (lf 5302214727) (lf 5302214727)) (lf 17114783975)) (node (node (lf 7674638256168252833928) (lf 1026940568519524363) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12416508055) (lf 1103472079396962336) (lf 12416508055) (lf 12416508055)) (lf 14967038103) (lf 3260685)) (node (node (lf 1279039888305586188) (lf 1144031961552699420) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1581121) (lf 828750301493461000) (lf 1581121) (lf 1581121)) (lf 1008928926708973774) (lf 3408193)) (node (node (lf 1324114368627269638) (lf 105565599039546) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 12027736546106338197510) (lf 828759098391920660) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 9076870068535266164902) (lf 3375481)))) (node (node (node (node (lf 1106053) (lf 136348502523915) (lf 1106053) (lf 1106053)) (node (lf 15637815461) (lf 8043744292016778559552) (lf 15637815461) (lf 15637815461)) (node (lf 15638077637) (lf 7674566193072293806102) (lf 15638077637) (lf 15638077637)) (lf 827437)) (node (node (lf 918813498284261508) (lf 954868683179196480) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16040583343) (lf 136354877866086) (lf 16040583343) (lf 16040583343)) (node (lf 1513262256791060496) (lf 1044936280431722544) (lf 1513262256791060496) (lf 1513262256791060496)) (lf 140753864720572)) (node (node (lf 5704491029) (lf 1144040758250029158) (lf 5704491029) (lf 5704491029)) (node (lf 12953526453) (lf 134702523826218) (lf 12953526453) (lf 12953526453)) (lf 1558297154224275530) (lf 3244315)) (node (node (lf 87046201075363972919820304) (lf 8043699245025388494892) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 9445602263833815416992) (lf 7010429357724455305228) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 1859683) (lf 3211601))) (node (node (node (lf 4630585349) (lf 1105948) (lf 4630585349) (lf 4630585349)) (node (lf 10994466657705893576714) (lf 123158993305676) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14698520779) (lf 828753601236353050) (lf 14698520779) (lf 14698520779)) (lf 974899)) (node (node (lf 1695889) (lf 963882479503720524) (lf 1695889) (lf 1695889)) (node (lf 1466419) (lf 1103496267042521096) (lf 1466419) (lf 1466419)) (lf 14295916739) (lf 17249067257)) (node (node (lf 117657878806662) (lf 1026919677798285340) (lf 117657878806662) (lf 117657878806662)) (node (lf 855787295844155546) (lf 1103509464806129726) (lf 855787295844155546) (lf 855787295844155546)) (lf 14832853205) (lf 3260711)) (node (node (lf 15235063971) (lf 136350985551916) (lf 15235063971) (lf 15235063971)) (node (lf 8338874188302428700867) (lf 6272631652368769122316) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 13134550210374361710628) (lf 3490139))) (node (node (node (lf 1105927) (lf 11543085067) (lf 1105927) (lf 1105927)) (node (lf 97318390292645) (lf 139652204838996) (lf 97318390292645) (lf 97318390292645)) (node (lf 121509793849485) (lf 828759099197227040) (lf 121509793849485) (lf 121509793849485)) (lf 2007269)) (node (node (lf 5436088337) (lf 1117009265149542484) (lf 5436088337) (lf 5436088337)) (node (lf 169328347856916) (lf 1103490770289606676) (lf 169328347856916) (lf 169328347856916)) (lf 14295802005) (lf 3449251)) (node (node (lf 102264984453258) (lf 1117004865827602460) (lf 102264984453258) (lf 102264984453258)) (node (lf 11732696719620923834398) (lf 8191020976244990836744) (lf 11732696719620923834398) (lf 11732696719620923834398)) (lf 69825364451415) (lf 3522869)) (node (node (lf 11611185285) (lf 8043744285419708792884) (lf 11611185285) (lf 11611185285)) (node (lf 13758931077) (lf 7453205263087864905748) (lf 13758931077) (lf 13758931077)) (lf 128108608643271) (lf 3309929))) (node (node (node (lf 352267) (lf 1116991672695062580) (lf 352267) (lf 352267)) (node (lf 7449485359) (lf 9150593986731289870426) (lf 7449485359) (lf 7449485359)) (node (lf 7449731143) (lf 999900283352629284) (lf 7449731143) (lf 7449731143)) (lf 2023655)) (node (node (lf 1812127763) (lf 1144034160575987723) (lf 1812127763) (lf 1812127763)) (node (lf 12819259543) (lf 1103496268653133856) (lf 12819259543) (lf 12819259543)) (lf 135804653068439) (lf 3244303)) (node (node (lf 6375612447) (lf 1144034160575987740) (lf 6375612447) (lf 6375612447)) (node (lf 175926222913568) (lf 8560009900915381501960) (lf 175926222913568) (lf 175926222913568)) (lf 1144036915530088654) (lf 3547567)) (node (node (lf 15503581351) (lf 9150539925943575281722) (lf 15503581351) (lf 15503581351)) (node (lf 15503777987) (lf 909828289731313684) (lf 15503777987) (lf 15503777987)) (lf 197919140266084) (lf 3473785))))) (node (node (node (node (node (lf 90117) (lf 3416479) (lf 90117) (lf 90117)) (node (lf 12416508069) (lf 9150566947541339553850) (lf 12416508069) (lf 12416508069)) (node (lf 14027382981) (lf 8191246162823429537812) (lf 14027382981) (lf 14027382981)) (lf 1908965)) (node (node (lf 1663115) (lf 864793387331960843) (lf 1663115) (lf 1663115)) (node (lf 7449468967) (lf 9372063002007264231514) (lf 7449468967) (lf 7449468967)) (node (lf 16040730831) (lf 891813892429758502) (lf 16040730831) (lf 16040730831)) (lf 25233924214)) (node (node (lf 10403111059) (lf 1144037459110920203) (lf 10403111059) (lf 10403111059)) (node (lf 1107989974287270054) (lf 134702523777060) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 16711868629) (lf 3211543)) (node (node (lf 6375596055) (lf 15301640220) (lf 6375596055) (lf 6375596055)) (node (lf 106115691323553) (lf 1044936277747367944) (lf 106115691323553) (lf 106115691323553)) (lf 1585320401457250336) (lf 3162439))) (node (node (node (lf 1204359) (lf 102258473926667) (lf 1204359) (lf 1204359)) (node (lf 15637881009) (lf 123158187999296) (lf 15637881009) (lf 15637881009)) (node (lf 1712265) (lf 7453250300183650320406) (lf 1712265) (lf 1712265)) (lf 1648386740299874350)) (node (node (lf 253969) (lf 981890277923356683) (lf 253969) (lf 253969)) (node (lf 1369129474381430828) (lf 1103463281693196296) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14027432081) (lf 1044957171689521246) (lf 14027432081) (lf 14027432081)) (lf 1720444884563509310)) (node (node (lf 117110136283269) (lf 17046757502) (lf 117110136283269) (lf 117110136283269)) (node (lf 1414164371814629418) (lf 1103496269726875696) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 122610379350171) (lf 3440925)) (node (node (lf 123158188531856) (lf 116559775957036) (lf 123158188531856) (lf 123158188531856)) (node (lf 5570617411) (lf 8191020978444014092300) (lf 5570617411) (lf 5570617411)) (lf 15369789635) (lf 3375445))) (node (node (node (lf 4630814725) (lf 139647037456412) (lf 4630814725) (lf 4630814725)) (node (lf 12550758563) (lf 136353133035596) (lf 12550758563) (lf 12550758563)) (node (lf 44535388921925) (lf 855785094605422618) (lf 44535388921925) (lf 44535388921925)) (lf 2007267)) (node (node (lf 1695919) (lf 13690830859) (lf 1695919) (lf 1695919)) (node (lf 12550840499) (lf 1103490769752735756) (lf 12550840499) (lf 12550840499)) (lf 14698569923) (lf 17248821441)) (node (node (lf 153933775552532) (lf 963872580610506780) (lf 153933775552532) (lf 153933775552532)) (node (lf 12685107373) (lf 1103509465343000646) (lf 12685107373) (lf 12685107373)) (lf 1008927827197329612) (lf 3244331)) (node (node (lf 1351717) (lf 8264979113515059462196) (lf 1351717) (lf 1351717)) (node (lf 55531042021381) (lf 5903633724897170210836) (lf 55531042021381) (lf 55531042021381)) (lf 1099004218327990436) (lf 3318163))) (node (node (node (lf 1122439) (lf 864790088797028363) (lf 1122439) (lf 1122439)) (node (lf 97318390243469) (lf 9150593984532266614870) (lf 97318390243469) (lf 97318390243469)) (node (lf 990904631520952460) (lf 1044936279357980704) (lf 990904631520952460) (lf 990904631520952460)) (lf 8121147495)) (node (node (lf 14026940557) (lf 1026938369496236043) (lf 14026940557) (lf 14026940557)) (node (lf 9002857885867424759972) (lf 1103473178237517846) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 65427317907527) (lf 3227913)) (node (node (lf 18143888236557) (lf 14227767324) (lf 18143888236557) (lf 18143888236557)) (node (lf 17114341567) (lf 8191029983444245594120) (lf 17114341567) (lf 17114341567)) (lf 105785658228184424395685918) (lf 3522875)) (node (node (lf 125905692565637) (lf 119858847760436) (lf 125905692565637) (lf 125905692565637)) (node (lf 117111747289221) (lf 6493992585651732906004) (lf 117111747289221) (lf 117111747289221)) (lf 135805726941383) (lf 3309935)))) (node (node (node (node (lf 286727) (lf 3506559) (lf 286727) (lf 286727)) (node (lf 11879637129) (lf 9371981919621785370682) (lf 11879637129) (lf 11879637129)) (node (lf 1712327) (lf 7453178242589612261398) (lf 1712327) (lf 1712327)) (lf 16040681643)) (node (node (lf 81000834017446539126980612) (lf 981886979388424203) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819243183) (lf 136354475212896) (lf 12819243183) (lf 12819243183)) (node (lf 14966972615) (lf 1044936279760633894) (lf 14966972615) (lf 14966972615)) (lf 9445854497302812360888)) (node (node (lf 14161240211) (lf 15301959780) (lf 14161240211) (lf 14161240211)) (node (lf 1107989973884518550) (lf 1103478676869480486) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 1843413) (lf 3326231)) (node (node (lf 4362346525) (lf 17046683676) (lf 4362346525) (lf 4362346525)) (node (lf 106115288670369) (lf 5682263784414951669772) (lf 106115288670369) (lf 106115288670369)) (lf 15101321377) (lf 3293511))) (node (node (node (lf 1597587) (lf 116557292929052) (lf 1597587) (lf 1597587)) (node (lf 1044936280432230564) (lf 8265096220299510841420) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 99739700883462732043010058) (lf 8191246163922941165590) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 16040911055)) (node (node (lf 385055) (lf 1035933476472012864) (lf 385055) (lf 385055)) (node (lf 11879702701) (lf 1103475376321282056) (lf 11879702701) (lf 11879702701)) (node (lf 1728595) (lf 8781650087062056714310) (lf 1728595) (lf 1728595)) (lf 140204310257855)) (node (node (lf 954862087049461892) (lf 918828887084204060) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105016045559963) (lf 134703329247300) (lf 105016045559963) (lf 105016045559963)) (lf 120410684874907) (lf 3277089)) (node (node (lf 2885984291) (lf 8412724198492798189612) (lf 2885984291) (lf 2885984291)) (node (lf 14161584323) (lf 6272586616372495335436) (lf 14161584323) (lf 14161584323)) (lf 15504007331) (lf 3539285))) (node (node (node (lf 10000375941) (lf 954857684640038923) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131661) (lf 9150566961834990714964) (lf 26941055131661) (lf 26941055131661)) (node (lf 5167996941) (lf 8781541976481743814682) (lf 5167996941) (lf 5167996941)) (lf 2023635)) (node (node (lf 2214731789) (lf 963886877550231636) (lf 2214731789) (lf 2214731789)) (node (lf 1466531) (lf 1103472078591655956) (lf 1466531) (lf 1466531)) (lf 186922681647124) (lf 3195139)) (node (node (lf 50029859676187) (lf 1116994970222805020) (lf 50029859676187) (lf 50029859676187)) (node (lf 864795044787683500) (lf 1103512764549021776) (lf 864795044787683500) (lf 864795044787683500)) (lf 69825498701915) (lf 3244337)) (node (node (lf 10773348923200854310916) (lf 105565196386356) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 11953940565911115702276) (lf 8559964871516177481748) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 61029942616103) (lf 3490145))) (node (node (node (lf 1122313) (lf 963869285364187188) (lf 1122313) (lf 1122313)) (node (lf 846773498580123788) (lf 9150621006130030886998) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 5436465223) (lf 8191246169420499304480) (lf 5436465223) (lf 5436465223)) (lf 7986798679)) (node (node (lf 11879587985) (lf 1144031962157006934) (lf 11879587985) (lf 11879587985)) (node (lf 12819308711) (lf 1103509462121775126) (lf 12819308711) (lf 12819308711)) (lf 12618104422856248672278) (lf 3178765)) (node (node (lf 1279039888305635348) (lf 1008923970718318620) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 140200551866543) (lf 7305604282303086018568) (lf 140200551866543) (lf 140200551866543)) (lf 140202833862863) (lf 3309887)) (node (node (lf 1324083581831888902) (lf 136351522422836) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 56630687883331) (lf 6494019607249497178132) (lf 56630687883331) (lf 56630687883331)) (lf 9076870068535266394278) (lf 3391859)))) (node (node (node (node (lf 286739) (lf 102263641554955) (lf 286739) (lf 286739)) (node (lf 15637733513) (lf 7896161332227578953792) (lf 15637733513) (lf 15637733513)) (node (lf 1630345) (lf 6493974572352735019030) (lf 1630345) (lf 1630345)) (lf 15973564586)) (node (node (lf 112711552868493) (lf 1116994971229945914) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040452267) (lf 9150621013826612281444) (lf 16040452267) (lf 16040452267)) (node (lf 12396644407632502292496) (lf 999900283755282474) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 2007261)) (node (node (lf 3556941843) (lf 15435874315) (lf 3556941843) (lf 3556941843)) (node (lf 1581241) (lf 1103496269055787046) (lf 1581241) (lf 1581241)) (lf 136354475983060) (lf 3522841)) (node (node (lf 4362346513) (lf 98967589650476) (lf 4362346513) (lf 4362346513)) (node (lf 9445602264933595545760) (lf 6272559594774731063308) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 15101206689) (lf 3244363))) (node (node (node (lf 872488965) (lf 119852807454731) (lf 872488965) (lf 872488965)) (node (lf 1044936280432214152) (lf 8412697194487219961932) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 120410416455883) (lf 7305631313796454940698) (lf 120410416455883) (lf 120410416455883)) (lf 140203773452495)) (node (node (lf 1187979) (lf 1144019867529101376) (lf 1187979) (lf 1187979)) (node (lf 106114751766673) (lf 1103489669972656136) (lf 106114751766673) (lf 106114751766673)) (lf 6107586627) (lf 1153061708849987774)) (node (node (lf 5838659603) (lf 963869282075574300) (lf 5838659603) (lf 5838659603)) (node (lf 102816351084699) (lf 134705074077790) (lf 102816351084699) (lf 102816351084699)) (lf 990912328639266970) (lf 3162407)) (node (node (lf 11208532131) (lf 9150611975841031946284) (lf 11208532131) (lf 11208532131)) (node (lf 15235342531) (lf 8781343810401557757964) (lf 15235342531) (lf 15235342531)) (lf 7047258149) (lf 3359067))) (node (node (node (lf 13221666949) (lf 1026915279751708683) (lf 13221666949) (lf 13221666949)) (node (lf 3288703013) (lf 125358553464916) (lf 3288703013) (lf 3288703013)) (node (lf 114912724082885) (lf 828753601639006240) (lf 114912724082885) (lf 114912724082885)) (lf 1728691)) (node (node (lf 3288473609) (lf 1035944471588290644) (lf 3288473609) (lf 3288473609)) (node (lf 1482805) (lf 134702523645972) (lf 1482805) (lf 1482805)) (lf 14295916693) (lf 3318163)) (node (node (lf 85232590957989897477251082) (lf 1026926274868150300) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 69823350956091) (lf 5903624711100845686792) (lf 69823350956091) (lf 69823350956091)) (lf 53332690001951) (lf 3391797)) (node (node (lf 125905692565667) (lf 8412670159695316156468) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907840311491) (lf 828750302298767380) (lf 125907840311491) (lf 125907840311491)) (lf 61029808136231) (lf 3359079))) (node (node (node (lf 1138699) (lf 12080021511) (lf 1138699) (lf 1138699)) (node (lf 3288719403) (lf 9372062999808240975958) (lf 3288719403) (lf 3288719403)) (node (lf 6375989323) (lf 828753601907441700) (lf 6375989323) (lf 6375989323)) (lf 17114783959)) (node (node (lf 1204243) (lf 14630469639) (lf 1204243) (lf 1204243)) (node (lf 16577405095) (lf 134702523744288) (lf 16577405095) (lf 16577405095)) (lf 14430036119) (lf 3326221)) (node (node (lf 2214846491) (lf 1008926169741606940) (lf 2214846491) (lf 2214846491)) (node (lf 35738356162593) (lf 7305631303900850290696) (lf 35738356162593) (lf 35738356162593)) (lf 1144037465621479638) (lf 3440961)) (node (node (lf 10847144907794593103878) (lf 9150449853951027707962) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12027736550504384708614) (lf 855785094202769428) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 9076870067985174806694) (lf 3408249)))) (node (node (node (node (lf 1138821) (lf 139647037456395) (lf 1138821) (lf 1138821)) (node (lf 12416491657) (lf 117660629778496) (lf 12416491657) (lf 12416491657)) (node (lf 14027366537) (lf 8191075027137100775446) (lf 14027366537) (lf 14027366537)) (lf 630829)) (node (node (lf 7527046280383705464964) (lf 954868679756480523) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1450033) (lf 139653412798566) (lf 1450033) (lf 1450033)) (node (lf 14027448525) (lf 1044939579503476798) (lf 14027448525) (lf 14027448525)) (lf 2089087)) (node (node (lf 3556941829) (lf 16643981319) (lf 3556941829) (lf 3556941829)) (node (lf 16711622837) (lf 1103509463463952426) (lf 16711622837) (lf 16711622837)) (lf 1558297154224275482) (lf 3277083)) (node (node (lf 123708011454609) (lf 8265060173910305767468) (lf 123708011454609) (lf 123708011454609)) (node (lf 1597507) (lf 7231790286609372577804) (lf 1597507) (lf 1597507)) (lf 6913040483) (lf 3244369))) (node (node (node (lf 1409392645) (lf 229387) (lf 1409392645) (lf 1409392645)) (node (lf 10994520702000933650442) (lf 125358016593996) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14698537163) (lf 8191102050933888303130) (lf 14698537163) (lf 14698537163)) (lf 811059)) (node (node (lf 1433739) (lf 981896874993221643) (lf 1433739) (lf 1433739)) (node (lf 3959857203) (lf 1103509461182251016) (lf 3959857203) (lf 3959857203)) (lf 14295916691) (lf 17249067233)) (node (node (lf 2214780949) (lf 12080021532) (lf 2214780949) (lf 2214780949)) (node (lf 846779546229620890) (lf 1103490773510832196) (lf 846779546229620890) (lf 846779546229620890)) (lf 14832853197) (lf 3309863)) (node (node (lf 11476983971) (lf 139649520484396) (lf 11476983971) (lf 11476983971)) (node (lf 1613893) (lf 828753600296828940) (lf 1613893) (lf 1613893)) (lf 128108474179749) (lf 3539291))) (node (node (node (lf 73735) (lf 11543863340) (lf 73735) (lf 73735)) (node (lf 103915728511147) (lf 8412697199984778100822) (lf 103915728511147) (lf 103915728511147)) (node (lf 114912724033677) (lf 882806692772347936) (lf 114912724033677) (lf 114912724033677)) (lf 2007253)) (node (node (lf 5436219409) (lf 1144030862041055243) (lf 5436219409) (lf 5436219409)) (node (lf 169328347742228) (lf 1103496267847827476) (lf 169328347742228) (lf 169328347742228)) (lf 9003002017000365523092) (lf 3514795)) (node (node (lf 119857170497674) (lf 1144026463994478620) (lf 119857170497674) (lf 119857170497674)) (node (lf 11732696719070832476190) (lf 8559955857719852957704) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 69825364451407) (lf 3359035)) (node (node (lf 15369347237) (lf 8486466143189543338036) (lf 15369347237) (lf 15369347237)) (node (lf 15369674949) (lf 7674566191972782178324) (lf 15369674949) (lf 15369674949)) (lf 131407277777095) (lf 3162479))) (node (node (node (lf 614411) (lf 1116991672963498036) (lf 614411) (lf 614411)) (node (lf 3154468903) (lf 125358956118106) (lf 3154468903) (lf 3154468903)) (node (lf 7449862223) (lf 828755801064947750) (lf 7449862223) (lf 7449862223)) (lf 2023639)) (node (node (lf 10134659219) (lf 1026943867054456843) (lf 10134659219) (lf 10134659219)) (node (lf 12819161239) (lf 1103509462792863776) (lf 12819161239) (lf 12819161239)) (lf 135804116066455) (lf 3260687)) (node (node (lf 2080595991) (lf 1026943867054456860) (lf 2080595991) (lf 2080595991)) (node (lf 106115691421873) (lf 828753600028393480) (lf 106115691421873) (lf 106115691421873)) (lf 1843297) (lf 3178821)) (node (node (lf 1892519) (lf 117660227125306) (lf 1892519) (lf 1892519)) (node (lf 14430101703) (lf 936849887495585812) (lf 14430101703) (lf 14430101703)) (lf 197920146923622) (lf 3506553))))) (node (node (node (node (node (lf 155653) (lf 3359103) (lf 155653) (lf 155653)) (node (lf 11208532105) (lf 123157785346106) (lf 11208532105) (lf 11208532105)) (node (lf 1630405) (lf 6125012669280108625942) (lf 1630405) (lf 1630405)) (lf 2040041)) (node (node (lf 1155085) (lf 954865381221548043) (lf 1155085) (lf 1155085)) (node (lf 7449600047) (lf 125359358771296) (lf 7449600047) (lf 7449600047)) (node (lf 13893198023) (lf 909828290939273254) (lf 13893198023) (lf 13893198023)) (lf 25233924200)) (node (node (lf 12013723795) (lf 15301640199) (lf 12013723795) (lf 12013723795)) (node (lf 1107989974287270038) (lf 1103489671851704356) (lf 1107989974287270038) (lf 1107989974287270038)) (lf 1843415) (lf 3227927)) (node (node (lf 6375858207) (lf 1117018059967332380) (lf 6375858207) (lf 6375858207)) (node (lf 141300197744817) (lf 8191246156226359771144) (lf 141300197744817) (lf 141300197744817)) (lf 193520556703776) (lf 3211591))) (node (node (node (lf 1204363) (lf 105562176487452) (lf 1204363) (lf 1204363)) (node (lf 15637815433) (lf 9150593972437638709312) (lf 15637815433) (lf 15637815433)) (node (lf 1908873) (lf 891813891356016662) (lf 1908873) (lf 1908873)) (lf 13503584176538181550126)) (node (node (lf 385041) (lf 1008911876090232843) (lf 385041) (lf 385041)) (node (lf 1369121227842879504) (lf 1103464381204840456) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 123709085556881) (lf 1071984267011932264) (lf 123709085556881) (lf 123709085556881)) (lf 141304358953199)) (node (node (lf 98966046916740) (lf 17046683659) (lf 98966046916740) (lf 98966046916740)) (node (lf 1414164371814629402) (lf 1103509463866605616) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 122610245066955) (lf 3490077)) (node (node (lf 123158188531856) (lf 117659287601196) (lf 123158188531856) (lf 123158188531856)) (node (lf 6644359235) (lf 8559955859918876213260) (lf 6644359235) (lf 6644359235)) (lf 15369789603) (lf 3391829))) (node (node (node (lf 9463472261) (lf 139646432673803) (lf 9463472261) (lf 9463472261)) (node (lf 6862972516324592599178) (lf 139651667968076) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436448843) (lf 999900282681540634) (lf 5436448843) (lf 5436448843)) (lf 2007251)) (node (node (lf 927837190414745734) (lf 13691347020) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 12148170915) (lf 1103509461450686476) (lf 12148170915) (lf 12148170915)) (lf 14698569875) (lf 1157564758855778496)) (node (node (lf 153933775552520) (lf 981886979388424220) (lf 153933775552520) (lf 153933775552520)) (node (lf 12953559221) (lf 1103512763877933126) (lf 12953559221) (lf 12953559221)) (lf 1826911) (lf 3309867)) (node (node (lf 55528894275619) (lf 102266661453876) (lf 55528894275619) (lf 55528894275619)) (node (lf 11953868503918561476612) (lf 828744804740546580) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 1099005867796758692) (lf 3375457))) (node (node (node (lf 1237127) (lf 918833289358835764) (lf 1237127) (lf 1237127)) (node (lf 103915460010125) (lf 125358687682646) (lf 103915460010125) (lf 103915460010125)) (node (lf 990906280989720716) (lf 8191210140623480274976) (lf 990906280989720716) (lf 990906280989720716)) (lf 8121147479)) (node (node (lf 10805715081) (lf 14362402902) (lf 10805715081) (lf 10805715081)) (node (lf 9002857885867424759956) (lf 134702523662358) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 52232641372183) (lf 3260681)) (node (node (lf 15944730714125) (lf 1117009263874179100) (lf 15944730714125) (lf 15944730714125)) (node (lf 140200686117039) (lf 8559964864919107715080) (lf 140200686117039) (lf 140200686117039)) (lf 105785658223678075989245982) (lf 3211583)) (node (node (lf 125906229436549) (lf 123157382692916) (lf 125906229436549) (lf 125906229436549)) (node (lf 125907840311429) (lf 828752501322055700) (lf 125907840311429) (lf 125907840311429)) (lf 131407143297191) (lf 3342703)))) (node (node (node (node (lf 155659) (lf 3539327) (lf 155659) (lf 155659)) (node (lf 15637815463) (lf 136351925076026) (lf 15637815463) (lf 15637815463)) (node (lf 15638077639) (lf 8781343815899115896854) (lf 15638077639) (lf 15638077639)) (lf 15235375275)) (node (node (lf 81000834017453136398098442) (lf 12482723847) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 16040468655) (lf 139653010145376) (lf 16040468655) (lf 16040468655)) (node (lf 16040714439) (lf 1071957877524906022) (lf 16040714439) (lf 16040714439)) (lf 2105589)) (node (node (lf 7748434236364146507923) (lf 1117018060974129252) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953526453) (lf 134702523793446) (lf 12953526453) (lf 12953526453)) (lf 16711950549) (lf 3408153)) (node (node (lf 6509830173) (lf 7822230229749414133804) (lf 6509830173) (lf 6509830173)) (node (lf 141300197630113) (lf 5903624713299868942348) (lf 141300197630113) (lf 141300197630113)) (lf 123710025113761) (lf 3342663))) (node (node (node (lf 1597603) (lf 116553869918219) (lf 1597603) (lf 1597603)) (node (lf 1044931881714614408) (lf 116561923440716) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 12175202411205714526218) (lf 6125039693076896153626) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 16040911023)) (node (node (lf 647199) (lf 12886007872) (lf 647199) (lf 647199)) (node (lf 12953460911) (lf 1103478674856214536) (lf 12953460911) (lf 12953460911)) (lf 5839167571) (lf 140203773386943)) (node (node (lf 954862087049461892) (lf 954857684640038940) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105015911276715) (lf 134703463465030) (lf 105015911276715) (lf 105015911276715)) (lf 999920078253867210) (lf 3326241)) (node (node (lf 2886000675) (lf 123156845821996) (lf 2886000675) (lf 2886000675)) (node (lf 15235326147) (lf 828747003226963980) (lf 15235326147) (lf 15235326147)) (lf 1859779) (lf 3359063))) (node (node (node (lf 11074117765) (lf 963864884028997643) (lf 11074117765) (lf 11074117765)) (node (lf 24741897609229) (lf 8412724220483030745172) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436448837) (lf 8781587012478017601562) (lf 5436448837) (lf 5436448837)) (lf 2023603)) (node (node (lf 3288473613) (lf 963886874261880843) (lf 3288473613) (lf 3288473613)) (node (lf 1466515) (lf 1103473178103300116) (lf 1466515) (lf 1466515)) (lf 1531270608053633044) (lf 3227907)) (node (node (lf 50031738724379) (lf 1144016568389681180) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564735) (lf 1103509466953613406) (lf 1564735) (lf 1564735)) (lf 53332690034719) (lf 3309873)) (node (node (lf 11611185315) (lf 7896125296833490157620) (lf 11611185315) (lf 11611185315)) (node (lf 14295802051) (lf 828747003763834900) (lf 14295802051) (lf 14295802051)) (lf 57731273252903) (lf 3514795))) (node (node (node (lf 1188959098322862084) (lf 963869282075574283) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 846771849111306380) (lf 9371981935014948159574) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6376005711) (lf 8191264183819008819232) (lf 6376005711) (lf 6376005711)) (lf 17114800375)) (node (node (lf 14027071633) (lf 1144031961552699403) (lf 14027071633) (lf 14027071633)) (node (lf 12819308695) (lf 1103512760656707606) (lf 12819308695) (lf 12819308695)) (lf 14430134423) (lf 3195149)) (node (node (lf 1279039888305635340) (lf 14362001436) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 17114325167) (lf 7453178234893030866952) (lf 17114325167) (lf 17114325167)) (lf 122610245099727) (lf 3350935)) (node (node (lf 10847144907794593103878) (lf 139650057355316) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 56630687948871) (lf 828755799856988180) (lf 56630687948871) (lf 56630687948871)) (lf 8781695141208057757862) (lf 3506547)))) (node (node (node (node (lf 548899) (lf 105562176487435) (lf 548899) (lf 548899)) (node (lf 12416589989) (lf 8043735284817523802176) (lf 12416589989) (lf 12416589989)) (node (lf 15637995657) (lf 828750302432985110) (lf 15637995657) (lf 15637995657)) (lf 15168258218)) (node (node (lf 112711552835717) (lf 918839886160166976) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819226791) (lf 136354743648356) (lf 12819226791) (lf 12819226791)) (node (lf 1513254010252525584) (lf 1044936280029069354) (lf 1513254010252525584) (lf 1513254010252525584)) (lf 2007229)) (node (node (lf 1946329093) (lf 15436177510) (lf 1946329093) (lf 1946329093)) (node (lf 16711688377) (lf 1103509463195516966) (lf 16711688377) (lf 16711688377)) (lf 1794139) (lf 3162395)) (node (node (lf 6510092321) (lf 102266124582956) (lf 6510092321) (lf 6510092321)) (node (lf 9445602264933595480224) (lf 6493920523659648335884) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 141302345375905) (lf 3342667))) (node (node (node (lf 1409359877) (lf 123151744991243) (lf 1409359877) (lf 1409359877)) (node (lf 1400875) (lf 119860458373196) (lf 1400875) (lf 1400875)) (node (lf 13893214411) (lf 7453205266386399789082) (lf 13893214411) (lf 13893214411)) (lf 1144045712428351662)) (node (node (lf 1187975) (lf 1144019866924613643) (lf 1187975) (lf 1187975)) (node (lf 12953460881) (lf 1103490769484300296) (lf 12953460881) (lf 12953460881)) (lf 14430150867) (lf 1153061708313116862)) (node (node (lf 5838725143) (lf 981883680853491740) (lf 5838725143) (lf 5838725143)) (node (lf 855787295844221098) (lf 134705745166440) (lf 855787295844221098) (lf 855787295844221098)) (lf 999919527894007962) (lf 3211559)) (node (node (lf 11476967587) (lf 9371972904725949218860) (lf 11476967587) (lf 11476967587)) (node (lf 14161633475) (lf 828750301761896460) (lf 14161633475) (lf 14161633475)) (lf 57731139018789) (lf 3391835))) (node (node (node (lf 13221798021) (lf 11543085063) (lf 13221798021) (lf 13221798021)) (node (lf 3288702989) (lf 126458065109076) (lf 3288702989) (lf 3288702989)) (node (lf 114912724082829) (lf 7305658338692754096160) (lf 114912724082829) (lf 114912724082829)) (lf 1108019663920054450)) (node (node (lf 5435957257) (lf 14227767307) (lf 5435957257) (lf 5435957257)) (node (lf 29140480991253) (lf 1103486372243030036) (lf 29140480991253) (lf 29140480991253)) (lf 14832804037) (lf 3326211)) (node (node (lf 85232590957989897410068490) (lf 12885426204) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823216705567) (lf 828743704423596040) (lf 69823216705567) (lf 69823216705567)) (lf 69825498701855) (lf 3424565)) (node (node (lf 125906229436579) (lf 116560312827956) (lf 125906229436579) (lf 125906229436579)) (node (lf 14295867589) (lf 7231844334202947633172) (lf 14295867589) (lf 14295867589)) (lf 108203214782563847118798886) (lf 3457383))) (node (node (node (lf 106507) (lf 12080701492) (lf 106507) (lf 106507)) (node (lf 3288719399) (lf 8412724223781565628506) (lf 3288719399) (lf 3288719399)) (node (lf 7449731147) (lf 828755800930730020) (lf 7449731147) (lf 7449731147)) (lf 2089207)) (node (node (lf 1812111379) (lf 14630469643) (lf 1812111379) (lf 1812111379)) (node (lf 16577405079) (lf 1103489671583268896) (lf 16577405079) (lf 16577405079)) (lf 122609976631495) (lf 3162383)) (node (node (lf 2214846487) (lf 1026940568519524380) (lf 2214846487) (lf 2214846487)) (node (lf 175926223028272) (lf 7674566185375712411656) (lf 175926223028272) (lf 175926223028272)) (lf 1144037465621479630) (lf 3506497)) (node (node (lf 1368227) (lf 112162668904506) (lf 1368227) (lf 1368227)) (node (lf 12027736550504854511622) (lf 882806691967041556) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 1908841) (lf 3424633)))) (node (node (node (node (lf 1204357) (lf 94560953008139) (lf 1204357) (lf 1204357)) (node (lf 15637880997) (lf 119859653066816) (lf 15637880997) (lf 15637880997)) (node (lf 1908933) (lf 8560009908611962896406) (lf 1908933) (lf 1908933)) (lf 1957999)) (node (node (lf 918828891648401546) (lf 963875882433953856) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 35737416622125) (lf 9372063008604333998182) (lf 35737416622125) (lf 35737416622125)) (node (lf 123709085573325) (lf 1044943977549987910) (lf 123709085573325) (lf 123709085573325)) (lf 69826438225983)) (node (node (lf 5704687637) (lf 16644104312) (lf 5704687637) (lf 5704687637)) (node (lf 16711688377) (lf 134702523875376) (lf 16711688377) (lf 16711688377)) (lf 1558297154224209946) (lf 3326235)) (node (node (lf 12886220944) (lf 112161729380396) (lf 12886220944) (lf 12886220944)) (node (lf 4765294659) (lf 7305577262904345001996) (lf 4765294659) (lf 4765294659)) (lf 6778806339) (lf 3260753))) (node (node (node (lf 2483134469) (lf 1138716) (lf 2483134469) (lf 2483134469)) (node (lf 11611234467) (lf 9150611993433217990732) (lf 11611234467) (lf 11611234467)) (node (lf 14698504387) (lf 828755800259641370) (lf 14698504387) (lf 14698504387)) (lf 679987)) (node (node (lf 1695883) (lf 1008918473160097803) (lf 1695883) (lf 1695883)) (node (lf 3557187619) (lf 1103512759717183496) (lf 3557187619) (lf 3557187619)) (lf 14698602707) (lf 17249067201)) (node (node (lf 1543675913) (lf 1144013269854748700) (lf 1543675913) (lf 1543675913)) (node (lf 855786745484361882) (lf 1103509465208782916) (lf 855786745484361882) (lf 855786745484361882)) (lf 15101305045) (lf 3326247)) (node (node (lf 12013887651) (lf 7084387492795500675124) (lf 12013887651) (lf 12013887651)) (node (lf 55531042021443) (lf 828755799320117260) (lf 55531042021443) (lf 55531042021443)) (lf 1099005867797004484) (lf 3162463))) (node (node (node (lf 188423) (lf 837768495797583924) (lf 188423) (lf 188423)) (node (lf 97318390292621) (lf 119861129461846) (lf 97318390292621) (lf 97318390292621)) (node (lf 990906280989769924) (lf 891813892027105312) (lf 990906280989769924) (lf 990906280989769924)) (lf 2007221)) (node (node (lf 9731940489) (lf 981902375571374166) (lf 9731940489) (lf 9731940489)) (node (lf 99517816152213) (lf 1103503964429336596) (lf 99517816152213) (lf 99517816152213)) (lf 1761367) (lf 3383707)) (node (node (lf 119859250946186) (lf 981901273039798300) (lf 119859250946186) (lf 119859250946186)) (node (lf 12953575611) (lf 5903633718300100444168) (lf 12953575611) (lf 12953575611)) (lf 69825364418639) (lf 3391803)) (node (node (lf 12148056197) (lf 117659824472116) (lf 12148056197) (lf 12148056197)) (node (lf 14295801989) (lf 8191075026037589147668) (lf 14295801989) (lf 14295801989)) (lf 135805324288199) (lf 3244399))) (node (node (node (lf 1155211) (lf 1144013270459334708) (lf 1155211) (lf 1155211)) (node (lf 4228243499) (lf 126458467762266) (lf 4228243499) (lf 4228243499)) (node (lf 14027448523) (lf 828759099599880230) (lf 14027448523) (lf 14027448523)) (lf 2039929)) (node (node (lf 10403094675) (lf 15033491552) (lf 10403094675) (lf 10403094675)) (node (lf 16577454247) (lf 1103512761327796256) (lf 16577454247) (lf 16577454247)) (lf 9076798001593970114710) (lf 3293455)) (node (node (lf 4228112411) (lf 15033171996) (lf 4228112411) (lf 4228112411)) (node (lf 106115691421857) (lf 891813890416492552) (lf 106115691421857) (lf 106115691421857)) (lf 53332689952801) (lf 3195205)) (node (node (lf 15503515811) (lf 9150548933142830039098) (lf 15503515811) (lf 15503515811)) (node (lf 15503843527) (lf 999900282278887444) (lf 15503843527) (lf 15503843527)) (lf 15638257893) (lf 3539321))))) (node (node (node (node (node (lf 286725) (lf 3383707) (lf 286725) (lf 286725)) (node (lf 15637733541) (lf 9150593969139103825978) (lf 15637733541) (lf 15637733541)) (node (lf 15637995717) (lf 6272586621870053474326) (lf 15637995717) (lf 15637995717)) (lf 16040878283)) (node (node (lf 80999653353768227677749252) (lf 963872583899070522) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879702699) (lf 9371972933313251541088) (lf 11879702699) (lf 11879702699)) (node (lf 14966972619) (lf 936849888703545382) (lf 14966972619) (lf 14966972619)) (lf 16712130745)) (node (node (lf 14161207443) (lf 15301927012) (lf 14161207443) (lf 14161207443)) (node (lf 1107986675349635222) (lf 1103509463061299236) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 16711950551) (lf 3277079)) (node (node (lf 1318945) (lf 15435874332) (lf 1318945) (lf 1318945)) (node (lf 141300197744801) (lf 8781650052977196253192) (lf 141300197744801) (lf 141300197744801)) (lf 123710025212065) (lf 3227975))) (node (node (node (lf 1335435) (lf 105557411463179) (lf 1335435) (lf 1335435)) (node (lf 15637880969) (lf 125357211287616) (lf 15637880969) (lf 15637880969)) (node (lf 1044949476048404616) (lf 999900282413105174) (lf 1044949476048404616) (lf 1044949476048404616)) (lf 13503584176538181550126)) (node (node (lf 647185) (lf 1026926277217255488) (lf 647185) (lf 647185)) (node (lf 1369129474381430800) (lf 1103472077786349576) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 15101206673) (lf 8191291226307494019142) (lf 15101206673) (lf 15101206673)) (lf 140204310388959)) (node (node (lf 116558232961156) (lf 1144050653854679160) (lf 116558232961156) (lf 116558232961156)) (node (lf 1414164371814563866) (lf 1103512762401538096) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 122610245066907) (lf 3522845)) (node (node (lf 1335331) (lf 8412697176895033917484) (lf 1335331) (lf 1335331)) (node (lf 13356277955) (lf 8781316788803793485836) (lf 13356277955) (lf 13356277955)) (lf 1892579) (lf 3424597))) (node (node (node (lf 10000343173) (lf 810742494416699403) (lf 10000343173) (lf 10000343173)) (node (lf 1417261) (lf 9150548947436481200212) (lf 1417261) (lf 1417261)) (node (lf 44535388921869) (lf 1044936278955327514) (lf 44535388921869) (lf 44535388921869)) (lf 2007219)) (node (node (lf 1187857) (lf 1117004866834595916) (lf 1187857) (lf 1187857)) (node (lf 12148170899) (lf 1103464382010146836) (lf 12148170899) (lf 12148170899)) (lf 1744981) (lf 3162371)) (node (node (lf 153933775536136) (lf 1008908577555300380) (lf 153933775536136) (lf 153933775536136)) (node (lf 12953559213) (lf 1103509465611436106) (lf 12953559213) (lf 12953559213)) (lf 53332690034775) (lf 3178801)) (node (node (lf 55528894341157) (lf 9371783757939645825076) (lf 55528894341157) (lf 55528894341157)) (node (lf 11953940561512599404548) (lf 7674521155976508391444) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 1892455) (lf 3408225))) (node (node (node (lf 1368199) (lf 954862086109429812) (lf 1368199) (lf 1368199)) (node (lf 846773498580123812) (lf 9371972927815693402198) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1695823) (lf 7305793446681575456800) (lf 1695823) (lf 1695823)) (lf 8523800679)) (node (node (lf 11879456905) (lf 14362001419) (lf 11879456905) (lf 11879456905)) (node (lf 9002839869819446395028) (lf 1103490770423824406) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 65426780905495) (lf 3293449)) (node (node (lf 18143888187405) (lf 1144030862041055260) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819325103) (lf 6125012661583527231496) (lf 12819325103) (lf 12819325103)) (lf 123710025195735) (lf 3244351)) (node (node (lf 8412526040113556504708) (lf 125356405981236) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670172895966150788) (lf 828753600833699860) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 135805189808295) (lf 3482023)))) (node (node (node (node (lf 286731) (lf 9059926027) (lf 286731) (lf 286731)) (node (lf 12416508041) (lf 139650460008506) (lf 12416508041) (lf 12416508041)) (node (lf 14027382921) (lf 6051252714582900473878) (lf 14027382921) (lf 14027382921)) (lf 15973761226)) (node (node (lf 95117487743109) (lf 12483354682) (lf 95117487743109) (lf 95117487743109)) (node (lf 11745452199) (lf 9372063005305799114848) (lf 11745452199) (lf 11745452199)) (node (lf 16040845519) (lf 8191246172719034187814) (lf 16040845519) (lf 16040845519)) (lf 2105565)) (node (node (lf 1220629) (lf 1144039658134208523) (lf 1220629) (lf 1220629)) (node (lf 1515701) (lf 1103490771497566246) (lf 1515701) (lf 1515701)) (lf 2040021) (lf 3424537)) (node (node (lf 53328528777233) (lf 7896017206044386557996) (lf 53328528777233) (lf 53328528777233)) (node (lf 7121298999747529801888) (lf 6051198665889813790732) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 15101304993) (lf 3162443))) (node (node (node (lf 7158066364012550996100) (lf 117656804573212) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1044936279761125512) (lf 9371900864724097204300) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 12175256455500821782538) (lf 6272613645666841002010) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 17114718415)) (node (node (lf 647215) (lf 12885426187) (lf 647215) (lf 647215)) (node (lf 12953460909) (lf 134702523547656) (lf 12953460909) (lf 12953460909)) (lf 6107603027) (lf 1153061708850118878)) (node (node (lf 116560313360516) (lf 11543085084) (lf 116560313360516) (lf 116560313360516)) (node (lf 105015911276699) (lf 134703731900490) (lf 105015911276699) (lf 105015911276699)) (lf 999920078253867162) (lf 3178789)) (node (node (lf 3422871587) (lf 9371954890327439704108) (lf 3422871587) (lf 3422871587)) (node (lf 13624729795) (lf 7305604284502109274124) (lf 13624729795) (lf 13624729795)) (lf 1859747) (lf 3424599))) (node (node (node (lf 13221601413) (lf 981879282806915083) (lf 13221601413) (lf 13221601413)) (node (lf 3020251173) (lf 123159530176596) (lf 3020251173) (lf 3020251173)) (node (lf 44535388872717) (lf 8781650062872800903194) (lf 44535388872717) (lf 44535388872717)) (lf 1859795)) (node (node (lf 5435957261) (lf 981901273039798283) (lf 5435957261) (lf 5435957261)) (node (lf 12550824099) (lf 1103475377126588436) (lf 12550824099) (lf 12550824099)) (lf 1531270608053633044) (lf 3252619)) (node (node (lf 85231410240267290920763402) (lf 918839882200645660) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356244527) (lf 1103512766159634536) (lf 35738356244527) (lf 35738356244527)) (lf 53332690001999) (lf 3326257)) (node (node (lf 12148056227) (lf 112162266251316) (lf 12148056227) (lf 12148056227)) (node (lf 15369543875) (lf 6125039689778361270292) (lf 15369543875) (lf 15369543875)) (lf 61029808365639) (lf 3539297))) (node (node (node (lf 1122437) (lf 981883680853491723) (lf 1122437) (lf 1122437)) (node (lf 846773498580074636) (lf 136353804124246) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7449747535) (lf 8191291205416773091360) (lf 7449747535) (lf 7449747535)) (lf 2040055)) (node (node (lf 14027202705) (lf 1008926169741606923) (lf 14027202705) (lf 14027202705)) (node (lf 16577454265) (lf 134702523695130) (lf 16577454265) (lf 16577454265)) (lf 14967038151) (lf 3244301)) (node (node (lf 1279038238836817932) (lf 1117010363385823260) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1144019871287689390) (lf 8781343808202534502408) (lf 1144019871287689390) (lf 1144019871287689390)) (lf 140202699612375) (lf 3375425)) (node (node (lf 1324114368157466630) (lf 7527136375461634375738) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 12027664488512300269574) (lf 7453250299084138692628) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 9076843046387410583718) (lf 3252619)))) (node (node (node (node (lf 77978150488493595035746308) (lf 116557292929035) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879620745) (lf 116561118134336) (lf 11879620745) (lf 11879620745)) (node (lf 1712325) (lf 7305631311597431685142) (lf 1712325) (lf 1712325)) (lf 827469)) (node (node (lf 774698310208405636) (lf 918839882200645643) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16040452263) (lf 139653278580836) (lf 16040452263) (lf 16040452263)) (node (lf 1513262256791076880) (lf 999900284157935664) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 1810621)) (node (node (lf 3557007381) (lf 1117019160485757030) (lf 3557007381) (lf 3557007381)) (node (lf 2039993) (lf 1103512761730449446) (lf 2039993) (lf 2039993)) (lf 52232909840411) (lf 3195163)) (node (node (lf 53330676293649) (lf 105564659515436) (lf 53330676293649) (lf 53330676293649)) (node (lf 9445602264933327044768) (lf 828743704692031500) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 9445746397716005126304) (lf 3178833))) (node (node (node (lf 2483101701) (lf 125351036682251) (lf 2483101701) (lf 2483101701)) (node (lf 90067113590792198824411146) (lf 8412724216084984234060) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13758980291) (lf 8191075029336124031002) (lf 13758980291) (lf 13758980291)) (lf 974931)) (node (node (lf 1433745) (lf 954875276826345483) (lf 1433745) (lf 1433745)) (node (lf 864788446912544912) (lf 1103492968507588616) (lf 864788446912544912) (lf 864788446912544912)) (lf 14698586323) (lf 1148553160883421374)) (node (node (lf 10256777031044682629126) (lf 1008905279020367900) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 855787295844221082) (lf 134706147819630) (lf 855787295844221082) (lf 855787295844221082)) (lf 15101305051) (lf 3227943)) (node (node (lf 12013838499) (lf 126455380754476) (lf 12013838499) (lf 12013838499)) (node (lf 15235375299) (lf 8191075021639542636556) (lf 15235375299) (lf 15235375299)) (lf 6778560549) (lf 3440987))) (node (node (node (lf 7231862348606289805445) (lf 11543830572) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3020201997) (lf 136353669906516) (lf 3020201997) (lf 3020201997)) (node (lf 112713566560397) (lf 8191102054232423186464) (lf 112713566560397) (lf 112713566560397)) (lf 2040053)) (node (node (lf 3288604689) (lf 1117009264881107028) (lf 3288604689) (lf 3288604689)) (node (lf 169328347856932) (lf 1103489670777962516) (lf 169328347856932) (lf 169328347856932)) (lf 14832803989) (lf 3350935)) (node (node (lf 120409073868947) (lf 13690830876) (lf 120409073868947) (lf 120409073868947)) (node (lf 11732417495893935505438) (lf 7674512142180183867400) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 52232909938767) (lf 3506485)) (node (node (lf 12148121765) (lf 9371900851529957670964) (lf 12148121765) (lf 12148121765)) (node (lf 15369609413) (lf 7305631310497920057364) (lf 15369609413) (lf 15369609413)) (lf 108203214755541699262988326) (lf 3228009))) (node (node (node (lf 221195) (lf 12080021515) (lf 221195) (lf 221195)) (node (lf 4228259887) (lf 123159932829786) (lf 4228259887) (lf 4228259887)) (node (lf 6375989319) (lf 7453250307880231714852) (lf 6375989319) (lf 6375989319)) (lf 16577781975)) (node (node (lf 5570207763) (lf 1144034161180262490) (lf 5570207763) (lf 5570207763)) (node (lf 12819259559) (lf 1103490771094913056) (lf 12819259559) (lf 12819259559)) (lf 122609976533143) (lf 3211535)) (node (node (lf 4228128799) (lf 14630469660) (lf 4228128799) (lf 4228128799)) (node (lf 175926223028256) (lf 8191075019440519381000) (lf 175926223028256) (lf 175926223028256)) (lf 1144037465621446862) (lf 3522881)) (node (node (lf 1433767) (lf 116560715481146) (lf 1433767) (lf 1433767)) (node (lf 98531217821735768159698950) (lf 891813891221798932) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 66527500755045) (lf 3449251)))) (node (node (node (node (lf 1335429) (lf 98965106622492) (lf 1335429) (lf 1335429)) (node (lf 15637717129) (lf 9150566950839874437184) (lf 15637717129) (lf 15637717129)) (node (lf 1613961) (lf 828753600967917590) (lf 1613961) (lf 1613961)) (lf 69826438291503)) (node (node (lf 918828891447050372) (lf 963875879145439243) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 35737416605713) (lf 139654620758136) (lf 35737416605713) (lf 35737416605713)) (node (lf 15101206735) (lf 1071965575314260038) (lf 15101206735) (lf 15101206735)) (lf 1720444884563640414)) (node (node (lf 46732801187861) (lf 16643981323) (lf 46732801187861) (lf 46732801187861)) (node (lf 1531963) (lf 1103489672657010736) (lf 1531963) (lf 1531963)) (lf 1558295504352788506) (lf 3375389)) (node (node (lf 15033704592) (lf 9150503889449974857772) (lf 15033704592) (lf 15033704592)) (node (lf 5033730115) (lf 7453151215494289850380) (lf 5033730115) (lf 5033730115)) (lf 15504023779) (lf 3293521))) (node (node (node (lf 4630618117) (lf 136348502523932) (lf 4630618117) (lf 4630618117)) (node (lf 12550774955) (lf 9371972922318135263308) (lf 12550774955) (lf 12550774955)) (node (lf 8043708269824413548682) (lf 7453250302382673575962) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1666396739890462770)) (node (node (lf 1433735) (lf 1026932871938015243) (lf 1433735) (lf 1433735)) (node (lf 3557187603) (lf 1103463281961631756) (lf 3557187603) (lf 3557187603)) (lf 14430134467) (lf 17249018081)) (node (node (lf 2214780937) (lf 864793387331960860) (lf 2214780937) (lf 2214780937)) (node (lf 12953559227) (lf 1103496271203270726) (lf 12953559227) (lf 12953559227)) (lf 15101305037) (lf 3162411)) (node (node (lf 15235113123) (lf 7822257255745224917044) (lf 15235113123) (lf 15235113123)) (node (lf 55531042086981) (lf 936849886958714892) (lf 55531042086981) (lf 55531042086981)) (lf 1099005867797004452) (lf 3244383))) (node (node (node (lf 319495) (lf 837768490630152203) (lf 319495) (lf 319495)) (node (lf 103915460059301) (lf 9150566962934502342742) (lf 103915460059301) (lf 103915460059301)) (node (lf 936861435992506508) (lf 936849888300892192) (lf 936861435992506508) (lf 936861435992506508)) (lf 2023543)) (node (node (lf 10805715085) (lf 1008923970718318603) (lf 10805715085) (lf 10805715085)) (node (lf 101716973625493) (lf 1103509461987557396) (lf 101716973625493) (lf 101716973625493)) (lf 52232641470535) (lf 3178761)) (node (node (lf 981886983751221386) (lf 1008922871206674460) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 140200686117051) (lf 828744803935240200) (lf 140200686117051) (lf 140200686117051)) (lf 105784551419033653416149022) (lf 3440955)) (node (node (lf 15369412773) (lf 9150548929844295155764) (lf 15369412773) (lf 15369412773)) (node (lf 15369543813) (lf 8560009907512451268628) (lf 15369543813) (lf 15369543813)) (lf 131407143526599) (lf 3260783))) (node (node (node (lf 1269899) (lf 1144013269854748683) (lf 1269899) (lf 1269899)) (node (lf 7449468971) (lf 136354072559706) (lf 7449468971) (lf 7449468971)) (node (lf 14027448519) (lf 855785095410728998) (lf 14027448519) (lf 14027448519)) (lf 206716307161192)) (node (node (lf 12013707411) (lf 15033171979) (lf 12013707411) (lf 12013707411)) (node (lf 16577454231) (lf 1103473179177041956) (lf 16577454231) (lf 16577454231)) (lf 15101255893) (lf 3326223)) (node (node (lf 6375596059) (lf 1117015860944044060) (lf 6375596059) (lf 6375596059)) (node (lf 106115691389105) (lf 936849886690279432) (lf 106115691389105) (lf 106115691389105)) (lf 193520556818512) (lf 3227973)) (node (node (lf 15503581351) (lf 8412697184591615311930) (lf 15503581351) (lf 15503581351)) (node (lf 15503909063) (lf 1044936278552674324) (lf 15503909063) (lf 15503909063)) (lf 1908967) (lf 3187075))))))
set_option maxRecDepth 524288 in
private def p25770 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x97e040825e887f020c21f409f80fa027a04dc07d013516fe32c85be85cf19741734245810209123e8c0810fa1026603e8098812f01f404b409d80fa027209cc0650271171632c85c48b8319642e045c38cb2170a26dc65b09b50b9632e82e485c71974171468b8cae1a2a65bc07f196d056e03f815a82b301fc0ac4cd58cba33526f4c6bb0d31379e14c8d808e7f1cfc11c4dab8b5a00ba6afc27701ae0dcc15047419abe1d023b4c0cd00be06a41288ce303d5156e2ab8d59026e156c384876706b5155e2ac85570ed20d6a6a1c58b033d100603484008f2b162c0d0476b8aea15dc25e85328ecf1f0c3b543978502017c0be8dab072e350a39bc68f0d2e0e421cbc7370fde1d9a1c7c3970d220e3a39dc76d0f291c563ff87148da3005c368873a9bcb00ac1f34de3805a0f9a6a6cd4d047537862da8a9083db017c0f646fb8b26067a058c6fb0161377e077847f018937760778ddb890203126eccd550115375e15680c49b8f01a46e34dd580f235626e9c7830dbd36ee02d8dba8def02c43c886f69ba30e842184d579aae02c26e7c27b1a8537360778dc89b971e143c8c8010f21372604082870189371e27981388deb016c05886f50ffe1b7c03680071a89370e075819e8f0f0e2c0ce46f981621bd437c87ff0fde1b7c3c38dc307dd37160338289018937060be80771b81370e004806c9b8303e46ac4dbf8066022a6dec0d308e21b3a6ddc2a719c2350a6dcc46900b60e841f84db781a611dc2e686ce9b6b1e5c24a46ff8dfe02c26d9c0b10dea1ffc36f806c9b6315f46614daf8dc61e6a367c05b0d9d36b637a80b09a8b35140f647698ed202c23f5c8030fd618fa668c05119a136ae19083569b531b8c3a54da786e60a9a6d2c57d092d355e6ab81f08ed31bec3f087688e8b1f0c3a24da380ca13c409c477f8fde1dfa3c6c76d0f1935566aa80b09b431bdc0584d4f864202c46a7814e998702c424b8cc30de9367e6c983789b3b1b8c3774d9b8962151c28d4d9985160dba11bc079046d365e1a983749b2b1364213475d90061d726b9c7a10eda1bca131c07d01c2098c6b94d938fea1dca368c7c30da136462578d388db71b6c3d44d8f99e616026c6c6610d011ed640187b48feb1fdc3fa46fd8dfa02c23d8c7b10f9a202a3d2c8030f49337e15d82d88e7f1cfc66f82a09b1708041814d899a560b5a6c3c6690aa21a8a6c2c2bb05ad360e3ac87790ffa1a0a697c0df1a79201640388051a5d360624180c49aff123c2ba46d781ba1b5a667c381199d35e615d8d789afb08e46a6c0b11a9a1d020f9c1ad0ba607ca6bdc7ef0e6d1b8e3f786e29ab301740588d59026d35e616b8d0b06491d6e403875a9aef0b5c69586809aeb1d046af82a49a5b34b434046ed90021bb269fcd3f054935ce02680969ae31cd46b7c8010e81355e6ab87369acf017c6b34d558dea1ffc3754733819a094415246d780fa011404b46d38f1a02c436b86fe8d931ccc39d86c90da61b7c3c58d549adb1be405846cf81621bd437c86c90d9e1b7c3c38d559aaa01b26b5c7ef0f0d35a639d87c30f15359e0d681ec9acb0e8427283f69ac703b42c981a49ac31bb46afc8010e9135760418d5b88fa0312382c7ef0e0935663828d578fde1be23a6c6d30e99355600483f09a7b01f469e47018ffe1c0238dc7e10e3535266a487329aa70a541834d518ffe1cca38bc8010e2d1e0e3ff87829a9f1c5c6a6c8010ded352e1c1836e82bb01fc0ae47078e0e1f8439c4d498ffe1b7a6a3c6d30e75351639d80b10da61bf20afc07f02bd350e0d681ea82bf040c0af4d41854234fe05887470ffe1bd269ec04b012d32f665e867e9a7701fc0af4cc18cc23302685cd0b0eb534e626587a90d061b6e36d87fa9a6f198469786dd8dba201269ac18d0b0134ce0a6816a9a631ea415d86db0eae0b62697c6610d4533fe67f875a9a5b0b64695c7f30ea7200c3a94d258cba349236cc7f50db21dcc1ba47ad8f5a1b7636e87f10d0534a614d83749a4f12b42654d2585820b92691c10f05b1348640286dd0ea20b6268fc63d05b1347633086829a3706e40174d198322160268bc7a70995345636d87cb0b01344e257851a9a2306541bb4d0f83220dda686c4b10a35342e40387509a1314ec34c4d078e461e9e3fb87a68f671ecc403871e8e231b6c3884d058f46340e40387b29a031ecc67fc8070fe133f639187558fee1d5267dc291048933e629d843908b933de33f8cf58afe33ce3fa87f70f9116f632c85bc99e31ae43454cef895a132212fc1b504be091227ac4f709ea0432676c53d033d33ae29f819e99d30b7407f81248b230ebc2c84ce781f60492672ca3b148617dc5204ce3854a33863998cdf8ffe1d1a66ec3430675336e35e8cd9868e1a6266bc0b9033d1e263c485dd8fc21c1a2ecc5d90bba195266ac34105860b8a669c0bd018200ba0dcc1b703721952668c2df0249333e072819c999b123c0624ccb81ca067a3dec7ff0f79332607d8126998f14fc2324cc5816a068a661c7ff0f2d165614686348b23020c242843e88a716542c8869883cb020c1d4845308fa10fa0eac1e503aa00ba3e8c1bb0489129e40187d0893f127c25380c499831a0465fc6a1197b1fc465dc807100932e63328682996f042c0ad4cb5897212ec0174cb38d0632c631c82d6995f151c656c4b10a31) (q (ReplayFast.packedGroup 6 0xe340364f21992a2f041258c989e3f162c359487b8232349a2fec5fd0b79210643d811f10812ef61288bbc9e3b1b04302868a9e2f020c03e8f169e37020c0408e129e332f4c5e68163172d3c4629b8f109e2f12842304f159b060b62783c3471e0d3c4e3f987531b093c46041807f0ad214c2787c4af09953c16041807f0a723c12786c7570f52349a785c4cb1e130b643ac87aa9e0f01f4040826a9e0b12dc2994f038d7a1aca730c4711cc13ab632e8eac9e03152c28d4eff8d2e0e6277ec6730d653bee0de81bf0ca93be63da87c70b01372e23883a107ee372c2184ef78b1615da77ac05f03521b1a779c4750742174c1fb4ef181c2097404d4eef86620562776c6670d413bae07580c484b30a1c12c8ee9836a0912773c6191371201640287f09dcb3b64062807f06753b8e223844317353b8607680df17413b7e28b842a9dbb01440954edb8d7e1a62378c71b0de202220a7c17b01f2053a6d7cdaf09293b66040829101893b5e36586e09dab01540174ed38d761aba3a0c5a90cf2195211bc27305421d0411b4ed184e606ac12482389d9f11e42e483f09d9b1d543b94ecb86ba0b2419a4ec9891e1652763c5810f96202a6c8c6611b2104be25e852e825304bc00e81289d8b0f5c2de4ec3895a05bc68384ca9d830c44182425f8526097a75fc0e309513af62a585809d770b0c19d45218ab2148275cc4b709b53ade1a983269d6b0f8426d4eb38cf613f2758c67b06093abe2a885809d5b0d1434c4eab85820b9a754c3e10b851d7e3af875519bd3a9e11f8cdc9d4b16843074ea38a7610e42964ea18b4a00ba74fc54b0a393a7603b807b1ce23a6e2578d179a2e1eda74cc29106dd3a5e3e387c90f4a1fd426586370d053a560ca85849d270b6431c86829d230d0c34c4e8f8d063a366c983769d171c94744c11f02dd3a1e1a683769d0b1d6c38f4e83847e1842740c5a10b7d39fe11f83349cfb0aec1944e7b855e0e4273cc07700ea39de0c8816c9ceb366c3db8e738fea1a0a738c4af0a3d39be33986b69cdb017c3c58d6b1a8e35b400781ec9cd701f406f80c49cd314ec2994e67809e0262732c32106b5398e37687849cc30e8472fc3f11cbb374c0364e5b81da376a3f1c05d09ca1f8c3c481369cb31c043754e5780723956069806c9ca7169c307435784ee0dcc37e876706ad394602280989c9f15b425e852c9c9b040c0ac45278a4e32da725c5c90c41392625e85370ace14b2723c0fd02b13916067803f089e022a721c15902ba042c2964e41849235d271fc383034936ae2d78daa9c7b00dc0364db182f236c22f1c5df0bc619526d8c46d1b6138ee6b383211c7308ec39a43b387aa11721d8c3b3076219526b1c78d07dd0e2e1c58d629a9f01e413e8d4e9a9b01e413e83211a9908ee6b7823a871b35240f64389871a0e2434c4e37895e146271ac0eb03391e1e07587869c6735240f54e3185820b8a717c48b080138b623687cc9c57038469e4e298b4216f2713c065018938962a086989c470b2419d4e218c6a387e2d386149c3b0e741f74de780ca379a70dc39d0d9538660f6801507e138462478e109c2f0bfc17c86549c2b09d42e58620999b0a646664e138b421852708c6ad1c012db609f8b6c9c1f0aec1914e0d9b0a342c1914e0b889e0222704c6df00d9381e3b087b90a31381600483ee99c709d42e58ce303d9380e27281369b6b1f346da4e01853218d26ffc02903cd37f616182d10249188e3e186229bf718542d085af03cd37e626e85c7080137de18f814e9beb06e40f34df380da35246e745bb8b7608c26f8c78d07e137be2e68d651acd37b61b881a49bbf0e741f84dd98ce61aba6e8c2991b8312340624dbf8052041417281e69b7b01e412481ab0e7d36ee076819e9aeb09cc0d58d7504710eb61d683ab0ca936de0bf87cc9b5b037c0ce4da781a609cc01b8249035608e46ab874286130c2409c4da581c6025a6b4cd470dce01b2184c67b06050c06180864d061135966b483f09aaf1b8c036455b830a156a39fc2730e7d351603a8dd8900f017c6a2480380be355a400c0db09291ffe03d8dbc8fef09d46db47ef84ea36ea364c0610d911fb62368da48fd309dc6d347e780f637423f2c2811b8107ce03081f28fc711cc6b247e180d2377a3edc0751b7d01b602d806c829f01dc0a741eb80be07aa045c075011508e603c823882a301dc0a8415580ee05521f9c06107e50fc603083f0810f01d4043442d80f610b21f7c06107dd0fde03083f687eb01841fa415380ee054a0f7c05f03dd07c602f81f0826f017409b442b80f610aa217c07b085d022603a8088811b01d4046423b80f208ea218c07b08611ebe3fb87ae8e1f1fdc387472190061c82366c7ef0d991f5e3f787d68e631fbc39847cd8ffe36b2363c7ff0d8d1e3e3ff87da8ef31ffc3c747778ef21dda3b1c7790ec51d663bc87588e4f1de439347138ef21c4a3e5c7cd0f951ee63e687b88f531f343d447258f9a1c923eac7e70fa91b5640386d48fa7201c3e9476d8eda1f923d0c76d0f411e063b687808f871f0c3f147d98f861f623e0c7e10f811cae3f0872a8d972004365477d90021df231fc7ed0c7d1b563f4863e802f1b5400b46cd8d9a005a365c6cb002d1b1e36380169bd70c840be827d06ad373e02f8dce99f7020467d4cf18cae33c2674c05119d1) (ReplayFast.packedGroup 6 0x341280fd01f0cfd40d60fd9034a09b0474804504b8c82190c2f447d98fb21e2a824c66f062a0c0a3e9c7d30fe10cae7df832b0d653a862e285bf07ca3a82694c34d1a51411e33c8306a08b19e481750438a561952820c14902d540fe18b868aa07b013404f43b7876a0eda81dc1c705b540e60a48e76a06f0cfc164835d066d40d633c8fcaa067047c8045031809a0262797c5f71e5d40be0fd85eea0133c2c804502d84663944137502b898a055c297502986d219d43594d1f9a3e133a711c15b1c45409e0ad8cdca04b3a24742ce851f9d408e08f8e9c9d87047c76150218ce6195280fc7f30f6a32ba7fac3471fe9401e8038682a03b1c840b84d2b9a561a1280dc18d12a533ce2c08cf30cfd40661898300a02f03f40924fe78d723f9a80ac54107aa4052491c92311fa15444725015824a136a809c4a301893b6e32b8eda9b3f367c3414d0b9a16383a67fc3531b1a33fc707501199be34ac6c6500f8ce217ca2fec3d70bf94036182900b8206056a804c683200b1fcc7efc7530f4a3f7a74dce9b20093fae1578feaa00f17c43f95005895e3c92801c02f05a2400626086549a0b12bc7388d0509913ffe2a588049ffb3b341bc4ffb81b636d27fcc3791b261a023e2cd030f8934e62568d389fef33cc34249fb86a627ea7fac2af04dd34e63328d3887b3128c1ec84649fe72fcc600869d17f92b864c4811f14ad2b7656e8ad50d3a2b827f8c5cd19793fbe0ed85c49fdb076c2df4feb83b609ba7f4c5ff0bd93f9e33686b29fcb03f40964fe3832228a27f0cafb169a15f45a44fdf9a3e132a7eec7f50e453d3606a8f4c9a9f05f46a74d4d82fa35326dfc0fb1b7d1cfe03c873e9fb7036c15347e383061f8a732c27d1cc9392e23c8e4a900311bc40047ef81a61fba71fc0eb1c7d3e2e01e8f8a9e7f05fc79f4f278a763c9a796c65b1e59382e0678e0a9fb30a2c7754521896214827ebc0d90fd91fa606b87e88fcf11c43f341f384fe07ca7d9c4691f653e3e01d8f8e9e2f14fc78b4fd58206371a3edc0c90fb53f2635e8fc88fa30a3c3e84fd3809a079a7e8c5d30d913f3e03b80791cf93f36247829301891b6e36d8cb89e5318147944fcb85920c0a7e4c3631e813f1e3e6801107dd397e72f81ee9f8b034c3644fc385860d0419b4fc1873a0fca6afc2491abd1b2672f86c89f7f15bc0974fbd8d761aca54ec66b0cca19a454e4fbb83520a040f54e5181ba39427dcc04719913ede25b852e9f6b16ac0174cbd8cc232f434f4fb3873e110c2154fb1808616d41e34faf890e14a42ba4fad8b5a10dc3074fab847e099a7d4cbf116aa085c5f24cc384ee036c6614fa7809e025a7d2c39d08d6113c01f8e451a8a1bbc09a8d6b07dd3e8e0cf8cd903393d3e2e98f4e8e631bbc39881ca9f43150426d44fd8c8a190427e4f9f895e13227cec4ab09911b7636e869e8db31b643424f9b8b1214542b84f9584463e527ccc52902b53e5e325865306153e5610a85be8f5b14ec23044e98cca1eb42744f938dda021a7c7c1671f1d3e4613080969f1f032c0444f8d8c9e136a7c5c2510115135626a86989f1306a40f54f87832216126b3c27b1acd20164028d8c9f0b094469f4f5d8cea3d726c1cd8319bd3e0e10e81b18b42170a0d7c1b1035e1b527c0c5d10cfe1b543f84f7f8f221cd22f8c75305b517b62f886490bd93df63428f7b8db633ba75ac4b50a823ad27bcc6610d3d3dde21c860e9ea706a47a94857920e186442b4f759b1e1a127b9c3a108553dc609d85809edf02d47b6c1a51ec53c8e6788f229cbf00540038e5e86233da405a81a500460064287831102560c5c7b14cf18cda33c27b1c06500c63d8a7b5c6df0f060fba731ce6301113da63028f678cde3ca2188c66f06223d6a6d4cda905493d9615c834d06153d8e5e28f6316aa01940318b5f82762d7a7b1c065178a018c5b84f61804600640934bc59ec204fc0a08bc49ec32f4c09e8c1496c307b4383813696af2d8409d8b5696c704fc6304b5980ca018c5b18b7702762d62791c0bf00ce0194180866f060e3c8c164836e901b1ddc4064f5f8ea60b625e3c13f02822f1a7aec06700ca0da4164830a984b19b43028cf096fb01a40328063184a2df409f8c5c9eb7019c03282c1060d3d6603480670b3e17ba7abc06700ca0d8c1804f55823a349a7a9c275100d1b2636481ec9ea30d0c19b4f4f850607b27a6c4931e97355c3cd4f49817206927a3c62b0b4e17a27a2c4571e870ea421f4f418cea1ac279fc51702a93cf60bd80f9026d3cee02e81830df93b2e06f8096876f0edc32a4e4f830204da219c53b0866393a746ce8d0d09381e28286bb0cc6199432f8a691c0e29742b48f3a9c0f198c3328a691d960d341b489fb1e7a151435685a70c7218dc7034f3d8d76197c79dc6290d5d381e7298611085208d470383229d97199432f866314d21aec31486b093a70cfc76549399272258608b811d12c124e649c811913a53ce679c881f023a20aa79cc119022e219a79bc065027200940624f358a361ece3d9816c9e670cfc34c4f318ce21aba797c6630cfd3cb625a8f2b8cf6195266cc6c319b13c2e31b86391e153c0e33a83631e053ca618e8f2284bf1684709825f0c1d3c9e21c84628bfb167c2fe4f258a9614621efc3cf07be00ba6f2c01d1bc9387e04180811c3d3c8e360868a871b))) (q (q (ReplayFast.packedGroup 6 0x202c3d287cb1ee2349a630c923101e20e434380c109ba15dc1888927103621e440c88fd016a01940318059034a06545bb8c1b18c204f4891813317ba202433c82ef09b21d4c48b8c6518d20b6c1f580390da11a1e40786869073203c41c86879fe2248c05a80230032143c343812b1ed93fc633d88e89073203c47e84dd0cde19d488e481b862222c2407c923101e206c33d889c9037248c407881b11fa154433a88b2901f206c407867b0cea2372407c67d101e14e4892480f901e065447e480f9036197c47e86830ffa1ddc1bc87fb0f96161406d805906ee09dc0c2846d0c9615143f98721101e14bc0a48db51072114473b480f9cf2203a0cbc7fd0eee1fec3e581970b06036c1bc481b91fa248c32f80c1016a01a40338063034a206c34d8ff10cf622742bb887c9fe3206c49180b5034a197c47e86830ff61f2c69a80c10d3613742bb806900ce018c412887d9a6e1b74142819518ae31ac5bb8d9f08f23fc47e2481b903619ec33a88ea9037248c05a81a511fa197c060806900ce019403184dd0cf219d448c88b30aee21f440d81951836315c6358b771b3e04cc2e683eb027a034c7048d2a9acb11e40d48d64a24310a430749238cf619d449188fd224244a44758cb90ff61f2c69a8842a253248c890806700ca40641a68d36a24f10e47344df187aa136a6cdc14d1b352e1e0348063170a174c5c349238cea248a470c2bb064922e626d83d507b622e430b88e0924719ec49147eb8ea60aec6c28cdf0fd600dc08985d1074a37c400b4ff18ba63fc2891c65f0d3e174c33c8916a243448489191258cf6144a891c0b500460064343812b11ef067c7b148dd91fa23dc2a8854b11b94486287891ca23f23f405a80650046006441f8125033e063408b8bc2a23b249c2a888e8a237185c4864b79827a04ec5bc51198ca219241834ef585761b52704c0371dea382288bc41d09b544562ff85eea22714e434c4ed79dae01b2888c06900ce019433c909f0ca20c2a73fc3431cfd443e33c8f5aa21b0eec24884268da306a43688fba9fd70d1c7f54fdb84f23f6a732c17d1cc93d6635e8f58a16b17fc85a4fab86863eaa7c5c0cd1f15438e1a090e2a21703ec09c4fa580ba3e922adc05d0ab50d5e0bb83569acb174c6b28f4e9ffb3ff466f50798d7614dc83c4f099eaa0aec7845109822e337a883c11f19bd44161a48698a20703b46c051019a6643fe67e8cdea1fb0aec87dc1171e29341e25781190996341c69950f9851a3baa83cc5690b2d3d6619f90789d9b3b3486e45c1859a0b2c33c8f590b3e42d41ef85c1197d43de03e808308c543d603f80830a6543ce1828203061543c6325864d021943be06e809aa1db19443248304a1d707d40e046678cc2199a84fc6790bdd34ee2d281d30b7d2f16029812a94c70b3469d490194c6240453c4a9d8cf6427a536ca9d14d90bd617a865496bf2f145b88b5f16a931d603f808106752ef66488bbd18e9438604190e0a1d332fc795c4bd1e551dae3b58530a1cf0a1c1468610a1cb0a1c1224e0b807e382a871c2c305c943861d4802e876b0ed421f50df82720c1a25fc65921b6196416384be8ccf2a743335085a10a14ca86ec35306ed436e1608f2a86130c2418050d98cf232fc32a50d7860e40060838654858f19ec80042c5858a0b1c0174cbf85960b340174b638cc232fa36ec6610db9297e5c08b63184d24062a88a5e91ef240447b854711d5435633d84c1059a1952869c6530605434633790cca19f03fc0808654a19b0b341814d0b9b0a0d4c68550cb9e2636326a6c1ad1a9929b63318a6ca19319843328a7094d717dc4f446678cce29aa863c4431e993ab63618eaca18b42dc1714a19895e12b450c50c39372071c4f547b18cd21ec434f50c18f221e6285fc0b90af142f6214851e948f12bc2588a46a177061c6c749998c2e26624d0c61713413ed620e822c8b5316a47da50b987a2136a3d8c7b109d542de0e781dd005d42d633c81fb0b520fe42f74d739ae6124a859c7790dd542c606d82791a7d42a6854845ca13b42743a847b789621edc28d50af81621f042af4ec79d8e1a8a77ccef9195d42b60878142a157152c2a88a5c9d9b3b3416c4c25863630923dbc7b709d542a62438570a027126c8094dc180d23702743c1951d0d429e2a38580a14b0ec42004f09823a3c22851c04b0255428605c8576997f32fc3414e758cca39d237bc6f7085912fe25f81d4a13f12fc32a509d9a06146a84dc34d1fcd42661ef85bca12f080c2f75095823a0b6a849c7f90faa1752848c4910a8a15fa847c11d1e1d423628d908b8a8a1aca844c67907fe17ba843c19506f13c062578f00a10b121c2bb5083a0f60cd2840c13906010ce603f8081067141fe25a9020a0fb02e42b8507b859e0b44017507986be0e4a2e0c1e10b8141de0618570a0eb182432a50738c0616f2838c6611e2941be31b851e9a4712ac31e8d22a0c30d741649060a0db15647bc4d239a46136a835c2c906d20cda834c2c906d20cd2833c6d7084d41962a88d348f6f1ebc3db4d2b9a560b6a831c18d02d53f767ee816aa0c304e4185505f995e25ba531c5590a96298a82ec2c91e593fe60c88ff8a0b7194419a50599b1e1a0a82bc5a503a216fa82ac6770ca9414e16483670669414629c84b700aa413e02884da99eb33d46c64d05877e) (ReplayFast.packedGroup 6 0x23dc48c4be9861e38c25e4c0810526440a5d5c16712312e1e14081f09703192c8694b5984ea286e2e6886093f711e47e84951819201b2493c31303f608aa491ca1b13f629c248ccbb502c22eb247bc16518611cc601e82510e623e2a475c02902492396867812491bb03e40a848c79df6091245cc3311c8522ce1d08517086122c628a815a91573bec67d48a7874211c41f848a19326337c4ca489d80f201dc5d542378356092411b4899972a2e3c6de8b9289bf137c309489582762e5a449c273054d221e3c086f29103040c09c487d808e339a43cc04702550ebe24283af0801218673683f110bb004441cc015100d20960ca818d12a115fe23d846f0afd189e23d8626903714dc2b4852e903333f4699481581a636a403646db8db633ba409c0551bc6079a407c4690929202602a81e68fef1504232455d8aba02c23b7c3450edd1fae21e852c8f630c34692476f861a38c236ac0db08da3502365c05521c11a2622a8ebe8cd3151484d83768c7f3dec68e45f384ea3f122e8c07f01da356a2e7c19f033a14fc1c4458380b636ca273c0db054a12543d0874e89c703a40318dda89c311c41d083ee89bf09140df860e874b040c7cc43518306380a15fc6031d0106be30185a11fd9065e2d08610823714e47db4113a116160202cc05911c902967868cde81430d348454059818201642b88545062223f42e780a10a2612dc29c86871eba029443088b11102199415f83d507b61ec444a40a5832a029443c80a99b1e32e2052c19500ce019403180a91126202426d810f014902a60ca8cb90cca1fcc3fe8d9f0ea61ddc14d8d11069a0c2c15c82d905ae043c0e18fb509b5029666f8d150ead02862e783131ead01662e78f0311fa01640c681951049016647e86870b9e065c05a81a509c202847ae8881014a01642878f0911310296034806500c62d742728b7280b3205447e8547114202d40d284e70a9e01a403280590a2622c429c8cb90cca0d4415f87f3027a0f6c3a98c17114e361426f81c50fd502860cb80b5034a01a40318023003202842728b73027a04945eb40a1832e02d40d2806900ca305c26f84e300c62d7460a88fd0d0e173c27084e70a9e01642c18d110ee61dbc38781af0286046c08980a100da1b7c6a881eb03de02a41f58ed6814301940d7806316ba01a460b8059014a028406981eb18261cd410a86cb181e0e9416a86d48b07018c03280b5034a2d740348c170b9e1a1c033834d05023f9c35985130d1e0c2c32982b90b061b240698d9f223d160e2e685d1183a18fc20e8711215a136a270c54f0aa601a4033806500c620444308f5d032a21742738583182a305c5ae84e109c6137c1bb8379069a0d3c3fb80d31fce0c2c364887905723e022c1c1951022153c2a9806900c60164011801909ca2dcc5be813d09c22f5c1bb8379025613641a780d318ce35b401c8d5689cf01a403380651822139462a44e180d2018c3b887730eea1e943fa87cb197221e4287868910ce33bc886858486a319946c142bf8cfa360c289810f1d71065e18885cf11fa02d4034806700ca018c02c851306a2065c40c8f031eba22c40d288391126065408784d91ffa306c5bb8c5718d631a466f80d309c204cc2738039073a1d440d78ed6832f0d4465c86650fe61d4c47e80b500d2019c0318f031eba0694463810f09b2360c4408813032a065c16c82db16ee315c6358c69057e0e74704435191fa0c4405a806900ce0194031805910f2204465c86651e063d743f887fb0ffa21840d2885d0f961ddc0ca88c71b3e0ddc60d858316ee315c63584d904ee034c1a884e1026611ac6348da1035e00e470d45cf90ea17cc3348687101e21f447e80c10aee173c65c87fd0eee19940338065062622cc688834d10360c2a43ec8fd19721ff43bb80c10aee0c4c662887d123222cc0ca85ff06ee0d34888487d8cca01a403380630aa21b7430e888710fa22aa2e7ccb90fe232ec3f987530cca01a403380650aa2361c36e834d0c3a0c2c15c85cf0ba62e1c615813d05b1173e034806700ca323c61085cf09c21b52443c06900ce3fa2421c77f078d203e47e866500ce0194407830710370ae487d8842901f32e43f88cbb00ce01946c3869f869a0c02334c5f30d0e21ac334810f0d3e23ac33080670046360c83088868d3f23ac47e806700ca22748388d1d05721ff418587771d0d19a62f988eb018215dc33488fd118e42ec68e46698cfa237428984b70a7222e22f9c5f311d219a401180190a1e04aa334c5f3103623a22f9c5f3062221e22f9c69f018215dc34388fd00ca0c4488e88390be619a41898c268cd3018c09e8313170117ce46389270cd201a4033806518062fa440783810be60c2a463c06516b2231c5ee813f1791231e09e8141183520e647e80b500ca06944588b59032a2f7409e8c1a9037206c18b8f6e903702d418a88f68d3f008c00c81248be701a403386510592224c66f875119761a7c30e85d30be6245a407c879124e019c0328301060e0d3415c8d211b0d20261ea83db2236231a3d8c617114d1a1e33a87b11246203c41c8687018213742bb881b11fa01a4404819518d520264918cc48f63248c40788390d0e030426e8577103623f405a80670f6206940ca8c568f631a1c41c8311101e249c47e8c6111ae12b432f8679122e174c34f87b11012)) (q (ReplayFast.packedGroup 6 0x3cb479f5171850618bc5d34dcd85062e9c2418dcca0eb1aa483a516f830a0bb45cc51458b960a0c0f6873d0f421db48a25137850613942e99136a2db11bc23c847517422e745cf80830fc10bd6166810705e945ae2e68227174945a61468d80a2cf351c6b3515981aa03648ac51658c162e4a8aec07900f645745c951639ffa2d428b0c42117493e061418f80a2bf169c30585eaa2bb182c5cf515b81ae034c8accb8d1ba22d428abc279054d455684d8b98a2a7102c5ce5151a2562e728a7c4e507e945365c6813f229742ec5a8514984122e5a8a3c13f1711385601c840517352d860348915018a3b64138829505162e4c5c88b95035a2d840f6873d0eda38528a2c28308ce122c23f84850c4a2e8c5d08b9f01aa1f742aa8496a28703542c15141891a100272fc5cd1cbd44fe0758e26a27b11a41cf842c882b10545d24f7197360e747b8513b8416084c5ca8621174943be105838e9ba3374485dc20f172d37466e88413173937be06d880e9ba32e447fe8ba50b9a107c5cd839d1bde2e8c23b83f10f16351c6b38b9321762e5c10d8221171e37445ca50bb9ffa2e942118413174243bc5ce47d984462e5a2fdc7d90bf53746149808101ca018c5e48ba1223603125b0c9150b9a172c5ce8dd1174d004e0c0805d16c235b46ac8d7b002607b25b0c00d001e2d82670c0db04e20a541488b91172641845c78d6719c242ea89cc27105122e440d6913783da1c1c79e513597120bec5cc5001820a4002899cb51226303ac897c13f171944b627b8ba2a257102c5d051298d5a182c7b68578a24b35245c751238b8e18d288fc06301ce031276ac17704ee1f322efc46b08d211b42378b9d173e2e8c5d38083075e31542ef8b949b9b09d413d8b951b9a2e4a1d6c3ad1da944765cb82f1171137be03180e5083e2e6c2098423173a2e841ce846b084a2e9448a90ef091e03141388293052e2e4c6f78b90a23706a413a8489173e11ac88d878b1a8e07aa88dc3a1084a0fc42e68ba49f8b2e5406d803700da1b7c6a88fc51722444e13a8f889f8b2e5406d803700da1b7c3c184671c962e9c247848917462e7c03d84e109ba13945c4888105f62e2c5cc817d1f8944460728ee116a2443601b90f889c711dc2718ba2a1f3035403645f98bf20fc2877c41f17360e745d38621172a085c7b850e1972a08845cb50d381b6125a85dc249054942b61788b969ee317247b88ecf0bf31f642fc509b85d62e5a403c05f0dfe201c39d801508614186830908b81b641c614189fa89c711c42358b9f1742020c2714f818b960e347c0506196a2352610d8b96970f0bb45cb43f99742171c13a838d122a01ac14d8abf0dea11ac237846d173a2e9c5d180690bbe2e340788ccd173204fc1fc8b88871b000c007838c8bbf122c03485db174a245431685df01891f7603d84690de9177e0728b510bca2e442e387dd173210145cd8b871a92395a1fcc3f907fe24542ef85c700d22e1c6a886df00da00c409c810721b11f761ff848b0faf1ab477b43a59c222e640be818117160e945c4478f8d3615da310c2790b9211ac3c787dd0c411e3e13c80db0f1e0a942e487d70c3217e23c7c2790f1e1d1a725cb9504f2036c4fd8b911c9641561018b969c972e5482a8ba504f2036c5c7803700da1b7c3c7c78f1c95415613c80db13f62e44821c211172d40fe2788ba2a05f3d3c5ce4ffd844e2e5a7f8c5d3073a11e41fb4f198ebe2382692c2e31a4a014409349a18c32268247bc8f71e313f462368db4933f185c4cf498d89f61952496ccbf1d6124a64c6892d023a24a24c6c117023226327e2c2770b053d2e06a8f4b101d3ede1ce8ece9f1b2d3c5a185d316290f9e02a83e69aaf013c32c865b0752355a407c443101d3e0614186f4961f2c3c2e585cd16892c3e58b85c9161d345e13e8db4927b047408c893c8ed712bc68b85188aeb15d43b580c49ef704240ac4e1f832234ca25ac4b520a9245678d8914924307ec11849159c3e242c48a892097c715041f090f6922b17dc48a476b817a020c03f876a849b09341258be298eb0cfc63a4dd38066374c4a84ecd85763b327bcc20f0bdd3dc65c785b517353db62bb85370a6524867ae89210bea1ae46134f5d9c3e02ec05e8635010602043094f2d8e3a1cec2184f0d8106020430a4e7b868e39ea77dc1fb0bde19441814ebb810201fc1a08eba9daf169c32a4ebf9c42184a754c605184d39a62a083e11f1a3aa266ec5a1005608fc1688e831c2633742448157087d38c611f83431f5609b407080988b4b16940e98ea89bb315bc6ec4e1b84ba1b5a706c4891c01380e32b865b0cba2b8657089ea9bc7190c32083ff205d376e53589e69b6714a42b84b2381aa034c59141ef835207ba6c7c23f13a5361e55d821d155d28e654286171471356e3c1877a9aaf115c1f34d41836a1b2a4c2c4471e9925664ac89849a43195c32d8a5692b3185c4ac48d98cb2196c52985f714a9210632b865b0cba210446c4d158cf20c2a67ec5a70c2133de2d386290c21331615d8e0c991f433c0174c678cb60c1c86b8f2d0271319635e834706c639ea630ce471cd1027e025809e98ab123c87c4c278cde40fa338c6710c5217aa610c4bd07690af615e82d8833315f40cc4c138cb6444a601c54b1ef12eae332854719ed011602290ee9233410c19d48f79756) (ReplayFast.packedGroup 6 0x2e8c5c68b8b0212042c2078b9109de100429385e317423b845d3840d16c22e92293c2b300562afc20085c70bc607c45d3873d0f421db424b86250af61e3a23ac4f71732063c5c482b301e600ac011813709ba104c2008b510b8e04fc2058b8d172e2e848ac85df08ea0bac5c844f7831e2e2415980f30056008c0c08e4f09ba10042e3841316a204fc2058b8d1742177c8ac847503f62e4223ac38d100508de0c78b8900ba0acc079802b08ea0a24145828717222e645c9818100f208dc6b69159225513d63838d6688eb063c5c48023004a1056062911f2265103e0c78b8900562afc0c1817b17462e2c29381090bc213bc2004403a2922e421bfc469174e0dfc5cf42378e0a35ec09b8df91acd07e638c8d7b035a07aa0c7c18f03f22e9c14b8b91046e08ee1498dcf172508de0c781f9174e0a5c5c8810317160a645cc829317260c840d682b31c7107e60c781f9172a0a1c1448b93172208dc39a823b0b8e359a11dc2370e6a063c0fc8b9505122e441438b93035a40bc0c781f9172a0a245c8805f0e72040c5c58077056608dc23a8da122b22e841458b99050e2e4c1908105067a1874061802b080213d4737840d17462e9434e85cb141508de0818b8b031e07e45ca828b17320a1c5c9832105122e440d682b3047507e611b8b9d08062e440c780c3005607e42798400846f100c5c8823716a2016c0818b8b031e0a545cc915b0e7202dc03b82b308f21bf43a6840f06e20dcc0ce8b8c881f456c8ab423782062e2c0c7840317220a545cc828f17260c845cc8dd1171a0dcc8ad8237040a2e3a201d15b0e72040c5c5807708062e8c23d840f16a217645ce84f70b96105227bd15b09ed17668ad85d309ef3d4c892440f8e72040c5c5807705661cec39c8103171601dc15985831f0200e45d284071735100e15984f708de11e423a8ba1173a171c201840f17362d4472b86df1aa207c227bc05f22b61ce40c78103171601dc0838105056600ac37e874d1a8e17645cc84f716a237443f48b8c89ef1ce40818b8b00ee0acc0c780c3005613dc39dcb9d0deb174c40144f789ee10042e386f48bb3030c05b8291172606b47a785d917391ce60c780c3016e040c5c58107020a0acc0158023004a028c056817f02e605f45d18b8d173233346e88295174e2d445c885d913f62e722eccabf16c213dc5d285d9080119de6e889fb16a1063e0c784fb970e2e6227cc467091a123c2448b9d174622cc5cf418fa15a2e4402f8103171601dc159817d031e189c27c8467091a123c24486ff173a2e8c5cf873b116513e60c7862702062e2c0be90ad172201dc083810505662afc27d85c70bc62e7433b8b9309f2182c5d18b9f08ee145c4034677856606b471d44f98c12182c31486550cee3db427c44fb831e189c0818b8b215a2e44083810500561f7c27d898d173d13ee015818f09f61f0c5ce862702062e2c03b82b302fa42b45c8805f020a041c3ef86ff0e760e8402f8abf0862145427c86550c1220e227cc6a709f215e227dc18f0c4e040c5c58077056605f48568b9100be00ac08281070fbe1bfc39d87390e3603cc55f8ba31a9a2e7c28b8f3f06422e4c304865508620e845ce84fb228135365c5898d80be182c41ccd4d17251f7e55f87df174611dc2398b9d173e4504303898c8fbf2afc3e18b9d0fbe11c45cf47c389ee450239cc18f0c4e040c5c5817d215a2e4402f8077020e04141598abf01621f0c5d1873908d611a45ce8b9f09ee178c1d74739820a041c0c78103171605f403b82b3215a2e4402f86270162119c3e18ba30e722afc8958b9d08e22e7c3ef85c71ace45923efc6350c0e1a9c32a47c388da11dc8a84627804600940639159018a120c5d0418f82062e2c0be90ad17220acc0798023004a2e9c3e180c722b203145d0847f09022e745d185d30d3a063c3ef8626831f45645d08481174611f45cf8517014e1c6c3e081510ac215ec0c78cd717191f0e5d38103171605f48568b9100be01dc1598dcd08ea35b46b587c309ba13cc5ce85d310720fda3e1c103171601dc159817d215a2e4402f84750dfe1cec37e87c31dae2e8c79685d30b962e745d283af081a2e7c2038ba10a2e3ecc5cd4f2d8d3a0acc3134ed788ea00ac7178b9d215a2e442e98103171601dc159817d100511d6082810308f611e423a8ba3173a2e7c27a83ae9b9b19e40838105157e3b5a2f3c47922762d44725820d0d9e17245d245e18bc2179c32a47898f2210c238ec351026e2e8c26e85770b1645322f2cba11dc21306074842f971a04fc5a842b3856645245ca827722a90dfe01585e50c0e0b341639140863f04dc3c484e085672e4413d8b9305022e64159833100560094011801d20f60dfc1418ba700522afc304831f174610bc260900309f20432217c6ad225213142bc431f972209ec5c98283174e182c5cf828117320acc1988b8b063e008c6e68ba1015e03cc28b8f3f0e3a1cec218842f07423b8c74cc40517390ace5c88275172a0094138837f223e2d441408b9900463f645c680c504f62e4c1418ba700522afc67d82b31d320b3483a8107228d0dfe5c8827b172609d45ca828117320a0c5d38271157e45c47968d4b06de0b345c6837f0c12435c17f889517113cb61418ba709122e7c2468b9d0742123c5d1827b17260a045cc80af01e60c7c1988b8b0a2e)))) (q (q (ReplayFast.packedGroup 6 0x2e7c0f28b9a8147068c1ab8b91046e2e740c78b8901e6028c8ad8b95051a0a1c09b8ba717261c242e9916686cb068c0c78b89056603cc14c829317322e4c0c08dd483e3068c1448ba302aa2e2c0c78b89056603cc2948b9f00f607c41b28ba705322e640c08d5886cb05545c58289174614a45cf851503460d5c5c88237173a174c6e541f183460a245d1818f171203cc05181370e061e4420a41a386ae2e441448ba3046e2e7426e81a322b2456c14a8ba1172a030c2c4828d050e15c45d38b930ba6359c7bf8414834708dc5ce818f171213741ab8b9105122e8c011802503e205d40c08b8d173237442c5840f16a22e9c0d18e5b1742422c5ca8eeb07063d220d1c58b016e030c77b8365034508ee8b18ba483e3138c5cc84dd05122e8c0f8823b174e457424786ad22461302271c237173a063c5c484dd06ae2e4402e82b304762e9c8ae8d6d0dc635ec26085cd174a3eec2938431171d1306159835710062e42218c21f16a108ee0f88357172208dc5ce82b30ba6200c11b8b9d06ae2e442e9861d05122e8c0aa8b8b0046009403c807b12262e4c5cf84870a52031485f860d201d07c61ab8b9105122e8c0aa8b8b046e2e7406181f100f201ec5c98b9f052614a45d385790c1a174c807891283e30d5c5c8818f171201741598d6d1af607c411d8ba683e308dc5ce82b30ba607c21abc18f17120d5c8a6441582aa2e2c11b8b9d0a2a14a43f38b9e86af0d5c05b82891a862e8a1abc2891746063c5c482b301e60a542188357174e45746ac818122a90d5e1ab841516a208dc5ce91491c9510c61ab828917460a540aa8b8b046e2e740c78b890566137409a8431174e10545a8813f171a162c1fb8b9f00f6179a218c18f171204d41ab849105122e8c14a81551716042411b8b9d00ba0acc0798023004a457424787cd0162031436f85dd0e3a1ab433a90f3060a2e3c104820f222203c220ac23722762e72207c48f0fad0fde2438db286af0a245d1818f1712008c0128ba11cb612042604295804600940639159018a12045d0428986ae2e441448295031e2e240c18237173a13940aa8b8b0216042415980f3157e0fdc6ac807900f62e4c5cf860d05fa19521fbc237173a456c3138625172a103c5d3428986ae2e4411b8b9d004600941fb80c722b2456c5d08b9522d20a245d38625081f17241068ba487ef2e641fb8237173a03cc0c78b89030613940aa8b8b02120acc6ac915d174e0c1475886750d3a23b21fbc237173a03cc0c78b8906a21c2c3c683571722060c27282b304122e541f7915b002235621abc3f7172a08dc5ce840f174e174c1ab8237173a063c5c480f3050e2e4c27a835086af18941ab440f87ee2e540c78b89030608dc5ce84e5056603cc146862722ba35621fbd15b06af063c5c48183046e2e7427282b303e6174c5d3915d031e2e241598183046e2e7427280f31ab107ce736885d07ed055601281f3172a0554011915b081e03140c78237173a2e241ab846b09c607e21abc0770bc22e440c78b8902f607cc5ca915b06ae171c159880283e707cc5d3818f1712008c012828d0c4e1054207c1f3174e063c5c4817b00ee08dc5ce805d0566119c244848f0dfe2e7c5d1878d074213941f74357972a055411b8b9d031e2e240118025081e2e541ab8b9922b607cc5d3818f171205ec03b8237173a0acc0798d5909ca0d667088ba286af05548ad81f3174e17845c8818f171205ec03b8237173a01741598023004a1b3c6d086fd0fca0d5c3c8876709ba13945c98ba309f203143058b9f074210c428a90bf0ae21a6c2c5835906e62e32367c237173a063c5c48023004a103a0fccee1085d05568ad81f3174e17845c8818f171205ec11b8b9d056603cc14c829317322e4c19081f906ae055423b846b0a2a2e8c5d086310b1235fa0f9c1f3172a456c37a41f38d9e030c11b8b9d0bc22e442e9818f171205ec079828705162e4c5cc81ad22720c8489b84dd03e61bd45d1873522b21c5c5d08f9b02a91bd611b8b9d08f2063c5c4817b056601dc2f086f517211b3e11b8b9d08f217845c885d3031e2e240bd80770566200c312c237173a063c5c480f3004600940639159018a2e84240847d17461f8c5cf45e1846e2e740c78b8901e6008c01285e1018e45648ad8ba1172a0a246e291691bba11f45d38ba3041a2e7c5d285c90fc517862f0818f171205ec03b8237173a0acc3128ba7172e08441078ba516a2172436746e5890216242b8462580ee063c5c4817b056601740a485e10162177437e876721e208dc5ce80f3059a35641a8810d09ba2e8c262848f0e3a15c434d86ad0b162e641828b8d06b208241b98b948bc308dc5ce818f1712008c012846708f211ac5d38ba1052e440c260c4c10189176635690be86af08dc5ce818f171201dc0bd80f3056635642728ba300ba1bf43b383211bd60d5c1b887951719103e233846b0bca03121bfd0bb172108de0c78b8900ba0acc11b84670916121423f8ba3173e2e840c1807b22b21bfc3d08405101e2e6a11bc40f0bba1b942098b510bb22e4411b8b95080a395c5cd4237804a2afc11b82890fc245b41bf8ba08bb3104c5a8840f0bba1b943848d47056613dc2ec8b95014e08da2ecc2b30a4f11d403644f79caa11d600381ea881f063c5c4802b157e13dc5cc8475014602b40c1817502f6) (q (ReplayFast.packedGroup 6 0x1423b80a302f22e3477090f909ee00246b1873c81470014063829116a2016c0f9829517421be400190f8800b063c5ce80ad000a122c0dd8ba2800b02b40c78b9d00d200145c880a305222d440d18b890302060c0ba8b9917462e3476c8b930fde162c6f641f1802604e20f2c4f3173902b60f28ba1015a028c0028b9104ea0a445a8915b03e22e6c01c81ef0b061b7c0078d5103d507c611b8b93010202b40c78b9d00d2028c0028b9104ea0a445a8915b00b607c46b6807b173e12140628293174e0c7c2e3838c863f063c5ce80051722101c48985cb174908de05680a3000a2e4413a829116a2456c02d80791ada07c61488b5103ca2e8437181ef1736063c74c41ef807243e20f2c18f22a502b60c78b9d015a2e8c236912a815b063c5ce840509de2e6c895829116a200e4056818f173a028c0028b9108d243e45cf86df046e0eba0d1c18f173a004c6e3418f8026068c056818e8347068c5d0829116a2028c8ad8005172209d414a86c8826b004c26e813503dd063e0f2818f03ca019418f847103e22e7a18fc1a31742028c0028b9104ea456c0f982958b9a45820f8c1a3174235740d18ba1014600145c8827505222d448ad89fb174e458414985cd1726359c39e8d510f1a1b7c1f980091ca907960518005172209d41488b5122b62e240f285c70d9211dc5d18d43085d07960518005172209d48ad81e5174e174c23c8913100507960d18ba1014600145c8827505222d448b085cd0ffe2e7c3058b931ace354436f8e57082e2e6a0d1c3e9014600145c8827505222d448ad908b034611ac5d386c90b8e07945c98081052603140328b89052a07c4159c05b1ada160c6bd8474852b060418f8b9883cb00145c8829116a2028c13a846b22b61b242e3908b174e0fa40d1801303ca2e6414c82b3063e2e24713807f171605fc14a431f83060d62159c005172206b403c846b05222d44051827522b6016c15941e5800a2e440d6807908d60a445a880a304ea456c02d81e5056735b46bd81ea83df04e45c441e588d60a445a880a3000a2e4413a801303022e240f5873d1aa21b7c72a8009027213746b14005800a0a3c5c980a322b641547208b8e800b019c0028ba11aba2e7c0f781e5173907be0028ba100ce11fc0628915081a2e920f2c0051742019c0f28ba30902031448a916083cb00145d0806722c2028c1488b51122a03142418ba70b9209e43ff81bb83ca2e5a002c06701460a6c1488b5120862e9448a80c503762e743108ba7091e12245d18b9f05664474272831f09c200143c686e921f107968b78183171104de01c8f4a81472e540f28403014624542e585cd174e2e741468dc08147028c1488b5100ce2e4409b8155171e08545cb415583de00dc6b440a38806028c5d3829116a20a0c1ab8dc9172605546b38d510dbe0d945ce84790d910d961488b511c2a01b21abc283122a0a445a880c308ce0d5c3648b9d0fc2122c2428ba117462e7c3ee914502fe06140d68b8b17322e4c198825903522e3a1abc29102a9028e48a829116a2028c1468ba1018a4564233848d09122e745cf8db90f16351c7308037171e08045c882911cbe2d42148d0e11a923ff45d283a5174e24540318357174203a41b2847f018a2e3c1bf8ffd174a09c48ad8dd1171a172c0d481ed19c635ec124874b17261fa41488b98874b3ff45d2891500c60d5c5d080e906ca11fc062915b053637445c6829305322e641b98d4911310d961ab8ba101d23ff45d289151ba22e340318b9d06ca0e945d38483018a0a5c149829917222e4c5cc8d671af61d2c6af9124874b2e741ab8ba11ffa2e946a4841b1ee10d960748ffd174a245403185cd0b922e445d382971b010d5e1bf8ffd174a004c1b28b8906ae0e2c6e38b9c871709d423585cd21a61e6c6b58d7b1c310d9613a915b1ffa2e946e88b8d02ea104c5ce846b14350d5e6e88b8d002615f414acda3174508ee2358dde83472e745c881a3171e0a545d3908b0c4208ea0d1c27500c245642339061174e12242478b9f174601ec0d188610dfa1f342e68d470dbe2e942938430834705e40c18b8d171237440d18b5109c21e2c3c68d470dd2149a14ac29b22363f145a841bb972a456c14a81b303762e3c7208b92852b12145cf848b174612345d3915b00260acc14a914a8567060c0c29134852b016c03d827908ce3fec2c18ee300620e9c6694289827e4472143c0c700d908de248827522b6016c2e3838d0f9a0fe42378ba50bb62e9a0f8c60b00f62e7a0f2c7d91749068e009818f89ba04e20aacb51026f03445c6915b172a45645d0838b172d028e077916880272afc11b8b9d02aa2e2c084810b002611e423b847108d62e9c5d18b9f1742181c32a86a70b123eba009c01305122e8c14a81a306ae2e4411b8b9d031e2e2415980a3171a05d409f81f316a245ac44a40a381462e9c1448ba306ae2e441598023004a374462a8b51172a04dc3c5878d1a8e1ba427b4137846e2e741ab8b91004a008c0518ba705122e8c62a8b951ba22d442f985c7031e2e24159805d0346004c14a915d0df213841d28b9e8147004c1448ba3046e2e741ab8b910ba60a540d1818f17120acc0f981750cee2e32009c1a306ae2e4411b8b9d031e2e2415981f101460d945d385d300262e641458291172a2e4c6708d6717421cf43c68ef31fe2) (ReplayFast.packedGroup 6 0x12f42968317087224de4e7838d145a402452148b3897a1a5c34a86910ade376449b88b292bb43fc38549498b4218047f64947832a062c4a3428193ee252408f89c484fb0a0413e8c7a92a32a2c7f18988926f181c296493582c2437244ec1af113923664e589ed06a634da459c4bd1f7e3dec810489d8a02185c1a485091133260c4f38a5320662a5244ac617152d221e1a988e090c32404541485d88ee453a25ac65b096920e62ff8de2901f11c47b9480788d63872401c54121711ffe1898c648ce3169c33847ef8b4241ca3f4c8d91a411a26019895085170a2c6a5447d88fa1a22333c69b0ccd0f6633e83d88fcf01d444e47e5859a435a3f1c46f21611f8600e8dbe8fbf197486d43d98cc229b2048c09107b11f7606f8e668fb3014468d423780ca02040da80fb00a200bc67d832d046e04e23ebc0cd1f090e161bd83850d311f1629f84a107ae11723e1cff71a691ec686e87959b2634723c7c3130d931af436441fd83fa07023c5c53f1bd11db633a906b05920da4806473d87ae1cee3018fee8bcf180c2f347398a7e3a4239ac1191a711c760c58cb91b264372385c11f02d51c26540814d13151c1e21c8c61098a049c029804b1e4d1c1630a860f052618d2381c0791af91be618781288deb090c0e046f18c023d9a369cc53183e04fc5bd43f786c60fda367c54b1a691b262f086b2897f0b0425f4323869a0c8a360c56f0d5b12f4751467788d6125231fc03f078a221c044462783ca193c89346258cc2401a0a2c05d00b60512218c061086104d609a85ea8c4313c44404399856a0e622f9c4b70872318426d45cf81d6173a0ddc5a103ca06c4793804d04c206ea2f3c3d70b8917962fb86631aed178635e83930722315435845df810a092c5de42df85be3b722eec0df0139176e3618f328ba311f421f447388e63b7a2b1d0f908d63daa293ce5d09c113ee11f8cdd204d13e606f84f580960262271c61b0c2e269a260c5810f8a1462136c61504da12247a2447f92022a3a23ac02d048a0a4c7d644319f6e11e436940cb807e032c0b186f102a110be11f834304d9106e1f18fa0882b0d143b780510f610c8e11a83228807062c74643f387e6100a207c1fb1fd1101e34281430e221fea201c66115010fe61a481d717d10fde1a282c10ede0c346c5839087e7381c53b43df8056008409243a58232047449b438d871a046408e893a871b258c08b89d487130e244ae811713a10e2608c811d12690d5e041848701890c7e2a38ef885d3262408b89ea858f1284663429185d2003c1488f67052a43b418f85130cb60d5c5af8cd7033e056c0758737058d0dfe51a861714f50d962a38a7085d30ba4758435994ee42ac54043578602332c87742c780560b34163843f1be2144a18fc6c302b60574166833f060a0e4c1c886410b1e0e22174c2c914c50a461808067052207dc10685d10e6e056c0ae802b067e0e44361819f19ae037c21f841d08c90a9e66b8576852b192c329830485230c04106838e85131b047b39049041a0e4211bc5ad153907e632e910483e7090c1ef8e2883e30eec31f41ed8c3226ba0f5c23f0c29079621c86148377025c0718cf883471a3c0c7c45d1b4a118a09ac6510c920c0a051c46d030a1f32009c12916bd003e07e815a801b03647164009868a1ec2003c63509121852002c00917120a445a8912f000e00140758b9504ee2e6413a909b1721001e0048b89000a0a445a89131000e06ec2368ba3092200345ce8005016a0a4407884ef0bbd00360048b89000a0a4423581f8800f001c5c8909b0019001e0038b8f035238cc0038b8f05222d4401b81ec800f00245c48005016a0a445a88013027e2e34770800f0dbe07bc5cd80070e7a35ec3c680a300f201ec5c98d41173d028e1488b51000a00245c4813f171a3b840f78b9b018e016c6b68135080a2e7470290f8800f00140048b8905222d4409f8b8d1dc2003c36f81eb05222d4400390f8801f00341488b5100122e2400280c700b6004c6a8800f0f9a05ec6e78b8b1dde2e4a007c00f03d500360048b89173200141488b5101462e440c781e51736068c03d8b9f000a01dc5c5800d000600245c482910922452407881f10dbe1c0472784dd080a2e741a88ba30b160fda0f8c29116a207b6143800483cb00245c4800505222d440f29131172907960048b89000a0a445a881a3053600140638291092203c40f286e70dd21d343d090d3054e15ec1b881a083cb0a440f78b50831f00245c48181000a031c1488b5100b61f3436f81bb031e07bc5cd41bb80122e242f2800483473b84897418f80122e240c0829116a2001406380b50166004c55f8b9705d20bcc0c78b8f006e160a0c7c1b30759028e0048b891732060400280c705222d4409f8b8d01d62e541598003001e38cc72a4009800a031c1488b5100b607c426e800901d62e340518783031e0a245cb8b9105da13cc5cc8b9d02ee0a047e3418f800a00240778ba103e211ac236912d173902b62be85628147002420186df000a00240758b8d01de2e840f884dd09e613c45ce8ba308d605e4051828109f500260f881e5172a42b45c8827503e2137400486df0f063544056829503da00541f940ad83e2137400486df0f062e548568b9104ea35445d0846b07de00540f54009972a42b45c881f109ba40fc13a829116a2))) (q (q (ReplayFast.packedGroup 6 0x15dc32f8f611ec5197e05a819c8aef02d42bb850b034915de30288ad0182019c032806316fa140428588fd032a305432f88e909ca297c1808f5b0d5615da32fc06511fa065403383011eb60d3432f8e8e8c0b18147914a4d8b36424a525c3db0fdd28f62488cf8945f142418d851100b128ae25b8ea2944b0f547d04a1f84860cea50dc4b7196d0cce32a8333118d28564d8861b1475282e30786150526231a0c9c1931b3e034c0a34981888e1f6a4b9cc63185204fc5c1496b92e625ac2ac8980940f113c01f839d0476356c1e34a0380ea01ec5d844878a4a121c1da43f588f20fd24fdccb509b51d960be8e6506421d9438b815293e312c450a49c1938215c24e3c65513871314261802e938315e435d86b0937f3e4c3c249bd88de125a300c601184d26ce0f584891d05267e5428a650aa22a5a4afc343047e09aa4a6c0811f99251e03b8db6928b10945ff493f806e3d32197c32f1ef522760698da91cad223606489fa8feb33e48488ea28f8f3c4c33f47a98cb6389239fc063008e323a399c24b0e7d1c2e25b84c5024d1c0e2378ffa849b0934002468b80f209cc6b64673933a273c5218a3b1482071c2f245e19e060d8c18685e08b03193432885ea8adb11847d3845c899f133c51e861b1365133e30c899e8897186430b899c864712247a1423d847a16bc875412f8cea15a47de4113847a16bc0e0400b8a12002c4c48505001604bc284811306460d0c2258a07022e206453c444b801604bc2848a7f08960534284800b06862832225c3230896047c0898191001604bc28483430e161c8c3aa87a71e1e441c501444b8226002c097850906460d0c2808a4b13f205be08b816e8227002c2828347022614245124113825e0d1c00581130a12287a089c00b068e28a40898503068e285a089c247068e0d0c1a48323028a13745058f0f0f561e9438987c702250fce0d587028227423c3d587270eb2047466f82db022624fa192c18d1a0d0c8e284800b069227aa0b7d0ff1c3d051608e889c801714040a28a2f00160c8c66f87570e4a05bc09783f31c3e0c921f9ca2f028a40244b14325a0122922191c145145e0d1c8048501142d05be0b78505068e288a0b7c14500160aec517812f02de0c8c0a683f286470514517800b19be1d5c3d483230a0a04bc4b9850112be12bc26783bb0e7505be0a28a2f0016337c3a8875b1a060aec2828691064a221c1a6844b02de2604280867b0d66257c2a28d1288970514517800b057604bc1f9c3f31e2905be0a28a2f0016337c3a8875b05760c941a688870eae1c9468183230a0a1a440b780850a0216042258e710a3a15b45284581828a28bc0058cdf0ea21d6c15d8325069a221c68185050d2214042c08a2b0d1612bc339908c8b031a5c1eb8e2908c617d4214906f1a590c8e0a2800b057628bc282812f068e1a441918a2112f629d40a68cdf0ea2340c3ad8325110e0d34543867b0d66151428d84af0a022932191c505068e288c0a2800b145e141466f87590ffa3cbc5448145145e002c66f87510eb61414097897d0646053453b43238576221c1918a8c8acf05c413b816b9f163584399400b868614140058a04822706340a3814302d605c42c280d5006e3cf4228856680170d1c1a189f1025e0d0c2828145145e1a440058945128e22cc1a685811e2a0b6432f86610eae044c4a645818c721a0c3fd867b0f96160475e85450d662532005c145145e0644005870f86f2367c3b886391ebd002e0c888b3069a0d0c348870f0016401c16d865f0cc21d5c3e58d190a8a1acc507400b832222cc13b85b30fea1a0c31c82d90eae1c943e5816b02e239e468c858502fa11b422887d700161cc23fac7f30ff61c843a987cb02e20af43b9c58508a21cc2387c191116609dc1a182470d0a34ac3f987fb0e421f2c0b581711a3216140be803d019a11b4228888d1a8918de35987cb0a93151468c414594360d241a38505025e0d0c3488145138626f44e089470a921dcc3e483771a6a3af41a685451dfa271a2a4c3430692051409789c1145e1e9c7878501137d0516282834913ca286c5178145069204bc4f14145831a053469987230e3e1c9c3fa870f1a061d6c3e78683028a051c69a85850c6e18e406a854d0a92147c192832900f6111468b4a63873a158a517c3490a020e3250dc34912751cbe3e38771032a286c68843238d2218a47a0832319f9072e363872f0395286e050858082271f2c0894a0b927e045c4de49d792aa045c4e541ad84f606b411c49d18852184a4b3c18b06ed24f649e8967022e275a4d7c9f50c2e28224aec14d023e25724c6cd3b2131256e0a6909d19bd24b605d8cbf125924de0e681d9005d24b633d8d531259206666f818b103122ce1bb87710ee61d4c3fa8e92913b34c4787456d8a8a3bf212dc11704b5159e72c808a84cb2f7c5bc8c1c84b7062c766412f8a1204bc280889d069224da097c12f0ada159c1a188b3097a1a5c87a869512b6449c21c81590046096c13284211319269e6178c07027e2da24c6c41d19f109964c684170846404c79381f704ca08b24c6c4390d2e33e43d6841f04ca024c11681f70ae9096e12d85950c25256e25e85a7224e3dec795468b92b640cc517412f897a1a5c1a1812f1c9a3acc33d8501113a0d24348898d08221a2c7518936931b1a5c280889d0692) (ReplayFast.packedGroup 6 0x279c44c8a910cc6289c0c881a1022e367c3418bd31166401c3fd84d904ee094c3888c5b113a051a319c27701450af615e89e7061e019a15ec1fb059218cc1898a270322045c38788b3069a345409881430e1a1c4c39087530f9e05c415e877305b518ce81a834d06ba0da45138a970f2a343a2d4c5a70995019e66a81dd07f20d0432e82c9122a17d433c81fb060e1f8403385a90762427a207c40f216a07ec33c806f00e22384181830706da389a207c3fd0c66103a3efc1fb0cf217d416083030f630dbc6cc82991242104c20746738582002451d867181f60c1a2f9c7e521bd132e0fd9088896b19c42658905150a1ec448a8a971306198425a870b0ce615042f9470b952e1dbc20a8009039e048442b80bf1a3a1f7c3fd899f0f9634d225ac9831412169c25a90fd13cd12d633c89830cb60b0420a8009096a19543858a749477234c3b749058ce20fe44824927926e249a482ca09152e260c4f3866121f9132e3388905151e2a1454b8a531362226468e80090c361fcc3fd810f14761e943e584cb1e1e13442558a7b07761fd2482c671150a1ec64c18a09144e2a5c0c887b08be7260c339850107aa17cc53a4671950a241455f86708ce719f450489e713620aec30d86728ce319f42fa8671153a339430d89b0957f0fe42fa8a091306279c15d869f1522198c87d4905922a24142f08898920b2a142fa8a8f0ce226c430d8909120a289c4c18a911362064433190591b3e1a0c14e829f04aa1fcc3fd87fd0e421f2c3bb8e770b0a0ddc0be8fd08ce319c43e88cf6953b150428083d50be6260c53aca0914ca29d453d4a8f87f2226633e88988733066c1cc4a8381fa049a0d1c437034529e621e81ea8c5b14fc0fc462b8c5618b406244858c563d1c2428e52907f40a41b4883f0c423f0a53ac14d1ce91ece3d9851e85630aac15880c494a302e40ce4a2f84e631ea48bc2b5122d27ee070809c803300644fd494d803225324e3c019138d1f6600c87d8926f006449b492d803224b24c6c01913191b2600c86c883e700640f9435780320d5a2d4c0190b51270e00c8d5c875b00641d646cb80321b2a48ec01921b115d600c8574922f00646eb491180322f22486c0192105241e00c8c5491fb006487444bf803212fa162c0190589238600c8cbe91af006480948d3803242da465c01920f522e600c8ea0915b0064775488f80323b92446c0191fb121d600c8e6a90e3006472d486b80323332433c0191bb9075600c81d4818b0064062449f8032127a017c019005d215e00c8cb4907f0b0c33683691d8120be05f8e829057429c3e486651ce5207e2b48ea2902f390c298478f8cea1e3a408c34d11c11e3e00c83630f1d0fde33a83f68fd717d434fc1fb0ce117861a280190cea1782343c23f20b607aa32fc6050662449a302c43903ca184c2d38e1087873a8c32783118a7610e40f288b90a610c3600c89c30fd600ba159c5370ad2193c324852d0c0e02d2060c655017f00646d540b58ad23b4a033c019218901963148f3080c70cc40ae4059a00204e200cc0590622006202cc5110031008e01c8a62803300640118063024a0164189830d00b2019c0328f6307060c02031c05906320c3406080bf0ede0acc88782190c6a24741e18ca500b2019c032901906320c343b782190706443c1e18019016a0c3402c82af012e018c3028b7d178217945c1460580ce019403186d28bcb0a0c4464577873a0f121f5c39d1ac90f0e1e185f712210f0e0ef8906877b14fc756430d80c601641de806706320c3411443bd90ea247402c806700ca018c1899019046208a41ae86030bfe070c483888f12220aec2f2430d861a077c42b430d80b2019c03182af0d3d0ace02c830d1ead064e29c8eb882a3354436f8e54822303e4088413388d60fba08cc515087d044628a815080d301ec03b8c0a80b3294445680b500d2019c03180230032067402c84dd0a121404282812711fa04cc0c88111122e235c08c8b53179e2f5c2e68bdf0c06108420e890d17b62f541de83c30ac5044608880590a0a23f4456813303221404528806700ca3ce4343819311a6219c33190fb1eca22ca0c9c0b5033a01a402c850511fa22b409981910046006428081271e722f5c0338bcf00c62d4c0328bc314a240cc74b8871102234642c28663030611dc06a82b31b3d04ce02c85010a1220ac41f8111103e3ce48044111861e15da02cc57700b20444517883e8223197c2bb811100b220bc65c87f30f4a197c693882a82230c3c79c40598cbe02d40ce80230032049c02c88fd0a2222b4528857700d2019c0328063031621ac469881711ae232c331813318222d7460b8bc30b9a18141f58111183a382410e8c0e826722b465c87fb0e2229444698663102e008c00c8127016a06742bb806900ce018c099830f10ce3ce4803819316a62f3c5eb83eb1c1121ae32f805911fa144448e81190aee402439a830f10d501662bb857b00b20c6c289465f8aee0c3c32f4a6d832a02a2528c5ff00ce01a42d3909e91d3077c15f46ab87ae1fba34fc1d70451181606880d31b3d15de05a806500c6008c00c85770c0a131c095819d16bd18162bb88ad00ce0194031802300321814355812b16be3dbc0c38505119632e43fe87770d3e0dda355c5770cbd18162bb860511ae197e280850b00b10ace13a82b28aef)) (q (ReplayFast.packedGroup 6 0xd1432e90f70d32068c51d41df8ede077c33d831905ba0d1428082e3060e07ec5058305040a075c0e781dd1e3a081c5b48cd71c0200ac4968245021e285438389d096d325cc5b2c06712012d8620f841d04612d76842852e96a3294c7878a7a957f290c30b8a94953b0efc52b4a7583be112a50ac76f03be075c225c44b142927464e88a7494e70b9452f49019372218630c8a9488ff240423f88610a8e29ca547c24514312a361568cd7115929d653889bb135a268c74d89a894e318644c18a851412294c1928a7a84cb09940a0813f179529b65bc8b6494c340dc1ae8a3f91020c0251bc54108c528868a1858301922efa2e5ca210b96173464f4a21990617246464a19800e1842149c2930489114e3088613010602fa20ac4531b750e660048415150640da1b2c0b7033d0d66361839885cb0b945308a8d0ab20d62172d0ab06ca0d62171c2e305ca014466447d38fa61a02509c675016924d64c1814d14f5221e443893519bd283e1d7845c940705341ad45a59cd20f842d281e3003127c650c89f0937b1b9c3a682a892fb062c0ca49558c963ef20cac955032a25f24a9c9530316406c51044cb8bfe132a41fc6b9107d26ae06d89bc815b11b4056419981b20662343c64d1355168e1a18686897f168c25f480380ee280a18ac4b9100509b6136861085130c5414446d180be1b42505c2c11a491c0e13c870292f7033c7d245278072149a0f9c08103e5177e14d85de89ef09d427b490d81ae3b52006c179001902b60bc80ac833305e40cc45c18bfe170219cc3391219254e4a9819512f526ae32989ab1035234e32984bb0972234c17347d780ea1f5a447c35308050dae1b5888e93e327c450949db8bfe3de4213498783b60abc11945f7952e17dc54d43c9930e17dc4c14017802e1e041e449d784ea20524e6c3d508c90f36092802f079a00624dac3af20cd1cd639a8266935715a44d547098e12283a4d5c32f1f79189631289aa8d43198435049b1825200121d5cf9f13c507c629b81f880cf07c433a80670cb224542fa85a11d0238a47f6905703c20eac01582cd0caa271c08390f306d233ec0cb8e130c5e0f5c21f43ab8b4219641d549a58cca198c4ed499fa28238bc357498f820e0c12493c23305d608b22f0c9c513da17844e541f183e2019c2fa892692db17d4714492787b638a248ec61b139d07c603385f51c5216847f681f113460f5c30d8a2c83e3019c2fa85a11fda38a448e896d00ce17d471485a11fda0f5c49381f11c5125b64dd83d70c362912493c9a50c3628c248ec0670cf6196448a85f50b423a0471487eb1fda415c1d5c9050d960eb41d582c9141524160f081d1005d1e5646b8795084d22e605b80c309511fae32c85a121a91f9616b89cd0c36263a3cac3af08bd1cd6818826a897f0f4c2de41d583aa168c25f45c58b8a0f4c45c4673936a186c51f44ad895a3bd2312c61b146d16a68858300899b105c26d41ff8cf20c0c18281ff1e6d0ffe32d84b70ca9015e1ee805686db196c42b891c86cf0db406242bd86ce03120e4c1230fc904d615d81c31b11019e09a82bd00ce17dc0e4850114a907262fb904d039104d62fa85a900cf0af42fb813503920af409a85f700ce29a4266850b14a904d615e81350c4a019c285813507fe07ec33c87350cba0b0418783070b4e016209ac3ff00ce0af4207813487ff07ec33c891507fe0c4c4b68795127642d43394795857a1fac03343ff87fe25b2207ce0721910ffe03382bd122a17d44aa8cb90ffa1ddc3f5893b061e0ffc1a683750536248420787948fd713342858962899b12b408e866519721fcc3d284cd200d019e15e85f700ce29a433287eb026a07223f5c2bd0bee019c4c347df9e06123c7e441c994d60fe430c89b6826b045c4d84067857a241433c891503f642d40338a610cca04d418984b50ce6281487e89e4826b19945118cb903161fec3fe8d9f0e221ddc1bb834d04ee0ffc18789e5022e401c0a381c9038e2052033c2bd120a019c09a862593ba0fe430c89a4826b17d408b85b30c4a1a7c5384067920a42d40fd82bd0cf224542fa866500ce0c4c25a87eb0ce6063409a89ed0aa23b1c30c834d132643341578926826b199487e8135141d019e48282bd0bea267c4eb830f00ce1a7c3ef49d7831a02a42a8869f13d9267e33282d3133e275c4d8c5b3200d267e33281911972367c05487fb0ffa153c3e587770b0a343c13b86190c2e139a39ac73513a9262e164835d201a40da482c5f503f624144c5831312fa04d44b6498b920a25f44b689550aa229b2266c5b5099924162fa869f131522ce30c892e8ee718644dd42bd8ee6141415e477394ca0af44c187350ee51f96090802e8f63066c18982b5071d1e562fa830f00ce1ec41ff47738a16294a387c88106151c2e2d3891c826b19e42a886dd1a6e18741a6813487ff07ec1808679219a17d477d83ff027117861a98b62857b0af454244b586ba0c4c81a42bd930612d41648915057a2a44331870f06820c3c1fc90e30ee6178481b80fd0e1634923b9c9831362438c0878a270322367c34187f304aa4072387c4b513060af454886630592279c3878313144e064408b8d9f0d0622cc80382530fe60d344d8872120823d42387c98313ce12d448a870f067e40dc3c78149152e045c0c68fdd1a391c3e25a8983057a) (ReplayFast.packedGroup 6 0x437a460c1e7036a37ea455c8ab0c1d221e6ce86888feb12f43fa47d79e1e27623e3c0db01a62dfa36ccfad0c22090c017436b868608fc217809501260c6403e88cb06720dac17184350c2519fe2178941012a232a2d5c6191325168e60189531e490f0e21c81eb0b46193c1e1456b9276278c4ea89e51e1e3c040b08ebc8aa715444b4454f80a237fc092434f859e16aa0b7c10102de274415f834f144e0b2403382bf08963eac36c8e7e869f0afc0b7834f00ce28b44c1854f0cca1a043f98753221228222a7c16f057e29921a7c1010a0205bc15f8898831f1aec0c7432580160d2a0c7c67505c61abc7a0856b06cd05be080867f02de0afc192416f8c2e063c51689570c2e274415f8a11069e26bc51c816f06fd0d3e30b867f00ce0afc4d785011472230451881910cca32e40548ff90fe61f1c74685450aa6153c390834f02361f5c81c418f831e19fc30b82bf064a0afc4ab86f500ce24c434087f30ea6221a498ce071489221e88489ae831f19fc15f818f064b0c94225418f8c2e19fc0c780671b1a1ff43bb87f30eba1d4c4e88887139227bc08b9010831f186403389d112620c940c7467f8202019c15f867f0de9250673f8d291f5516de08f82db0b6e347a498cd8d0ffa1ddc3f98753129e25044988d9721ba33fc6c280d71ae9282e2ff869e93a30afc33987ff089519ce5058673057e2a5a339c673055e282c08082bf0dea3eac4e84a0b9416198451982bf0c2e112c4ab82af1f5643f44d74a3382022662516c2bf0deb26644f346318c623f222d5c5af0de907f62d581fc942b196c83f43198b5a0c620ffc2cd03fd197e0808df48a6303646d8430d8a620c321e1c65f0785032e0b980ca9417185c52249d18cc226bc87e8982864b38c43378325003a00840c989c10ca2056c75349c183d626cc21f467f8c2e255c33f8a2c935b260c8198a52934308fc741862b1431266630b89ce8a6301fc041853089c7138c30c8998932f41f44a646d9869a0a6c36c470f85921c3c19b4955827a305a4a9c61d2241221e4fa89cf110e255a49ac1f50de924ae30784870d6d0c0e33d830283fb0b2c0fe4923a19a420248ec56f1e051b261b186750d9123a6080888e87570eac4ea488f923a264a33fc11f1e16401433f439586be0cfc35e85a11eb23e541ca483f88723ddc29d81eb0e0a123c40b426d868608fc136466f9c62013c217462f88723ddc38282dd0c0b120c2b643f9946a186c4d4436f8852187475243418bea3a020cbc5370a5d030e0cb8ea5048a030c7a141dd83ba265219dc8d708c9070632a81c110ad0c6e78d82e2860f19d41858da30d6506b66e78d7103590b8e318862f01890b0e516861b1345077630d89f483af185c51641cf8c2e27d2091c36f1371048607d90de8203048428483f903ae04840e7883f067619bc18d90e319aa077416183410c0a048c50582e3150606841028101224e15cc53941cf82420c6c18381ce87f3143c090433b8a220482183cc2502410b8611f833a82430fe447481211201073e16081d70cde3aa4348850f05c60c1c0e7830482470b04091830705c20b8a3b9c1f503ee2a3a302c3f90c091c7654e8a428e0f185430786311dd119ce15f844a8c0b23a422544d7978e2d5a265c24519f6030c31889c10d6d11d620e819286df186c521412187f20482192ce31009610ba090c8e902410c3e1268be0860728fc19b42e7934219ca0e7c1f706dd068e05f8475005d063e30c892a82470b0418181d71d5633546cc83071f7208a2090c18f061e04848718cd5039e068a090c1d70242063c0338501125e17dc1738123152d0b9e459877308061c7449141239412223c4c14121861e063c225854102420f5426b4121831e112c2a082c1061e1974091812105ce136487b42e78cea02fc32a8c6703ea215a163cf05132d063e1638067061e112c34287f30f4a063c1a090e31416043c08080fd224e132a0c7c2c700ce1a143f987a508960c3c2fb82e7064a14fc0c781dd1d56043c26542e785821974383843905ce073c149864f0c92449c7518e4d0c0a43b2163c30f126a019c22585f70d0a1fcc4a983250a7e063c0ee82c71d55254e225867d03921b04289493586821db48358157141522ae2478704831f112c3d287b51156294c53d8935031d22ae3da87a50c3222ac4d189a9031f39c47cf84290776063a455c8b30c3205344d446059156181240fc5ff0bd517de504861913290c464a985f7125d07262b482b3103e0c444aa41a388960d0475d8123034607222fbc8b3032217da4cdc6170c32266a271c4e31465265e05f83fe8677003c19d47f787aa1fda497c9970c32289a163c05300960b1a265c4cb16a124b615b822c91a70254017426584ca29b45ad44d7a1ee135a3b7ca850bef18644d640bb8b5e02ea15bd0e7056d135e46984da87ef0fdc26d40bb817602fa23ac47506310b7605b80b90c6902ee04080bb05b90a4e30a82930c1d132e30c89a3135236444dd44538bee2a7a1fbc64f1e1a215a1dec53f1db5068e1e881a30f51075e0eb86bd07ed0c96538892f132a268c4d683251351077e1c882010601075e0ef876f03ae0ef453a41df83be00221ccc6510c9a44521a2c5a709950b762d6845319a618d20efc2dd0732077c7b4851285bb04843b784d909ae0b7450a4319886e185216ec1dd03ae))))) (q (q (q (ReplayFast.packedGroup 6 0xc4c1b883011102048414a838d05532f9c5f98bcd072e2fb214ac6c3062639ec53090e500520b2c18441218d860c4c73d89b506010276086809f025207dc0fa83130af60dc409080710416127c0628467013a0d741c6815d97e22fec06d90d30f3e1d341548893048e33ec5f6409d8626048410582050d863da473d8391013a1b5c19f8ae1000a1f445f885df137104860fb8121093e0d74189863105f607ec7b4829500ce0ab42bd8371071a2ffc5aa8bf102ba2fea156c38316bd0a564f58a0d14de3c2452b415d840e10742088be517ea2fdc01b81ef08d63d3437384430e9a2fe47ed8e0d18010486189812100ce0274106838d17fd027603386c3062639ec3d881f70e6e0e44062833f0fa2057404e816f040e2ffc790892882bb1b0c1898e7b0939048618981f71ed22b845aa812104022f942bd849f122e2fec23380d5221a1ba43d084968243016c1898bf315a61b0c73d87b103ee15ec39b838f17e2127c06285db0b162fec23387d117fa2fb40c2807919850436285809f9ed2144c04f806f0626043433a86c906c624c434b83cd02ba0b3407d8304821b027c038806f1ed20c4c14a90b503f62384090810d02b90a5632d809f00e23da4189829502ba0ab4105887d070a0c02156c2e90626027c7b48071052a10940ae85a9069a298472389830ae60ab433342e9813e196c03781f503ee084c102885706760bdc17e865500e203141ae8f69052a0c4c1be834704ce40b430682e886fb1814267433b8626332c1c742ad80ce0b946514295862604362a0810d055e085c267415d8cb601bc06081f5054e202a086cced06f9030620f8018813f3da404f85130fbe245c189867506c63c0c49181f70ffe1b2434b87df071e21c443a89cd0895027e7b48313013e19e40fd84b5124217fc49882af055a08bc12281e70a2600741ee905121be15041cc858107fa1644710409f9ed2144c18980c1013e0ab415a82af1ed2196c153810d1a7a153c266854107aa0cea086c2af1ed20c4c0ae837b07060a540868b5e852b08bc88b854109990576157831306021a8c09c911709b600a4404822e81833da428980c1013e080410682ad056a0abc7b48d3d120227441ea879481833da4289809f0626030481b88811b862d7a060c09f062603041c182fb16bd030604f8201055e1f4406082b506261a8c0ae89d916bd05760fa8f6906262d7c0ae8139003a0fdc04b83d511ee05bc4ac40c1855a0c4c66b913f0b2a43b4308409f9ed2144c7b48313013e08c42fa829506ba0e1c723898301810e1e2fa847501810a9e32589ee81830d340ae86670ae60b9462288050e11027e7b48513062603041be82a7052a0d7417d82fd05ee07d41b08f691c8e260c04f838700ce25ca1c3c57308fe297a04fce471306196c1b88207013e0d1c7fa82670096215c32a860d099a0ba646b83b2813f1f442b982e9013e34f425182e50aa50df63478efe85d310842b989cd08290a9e14a80c105f60c4c5af40c1852a07d41ae8f6906260e1c1be80c1087e1ea427c82a705d110fe723898306e21f44315819f01da15cc3d484158aa605bc23f40c1852a0bf417b81f506ba0d84189837d070e196c66b819f10ea429407680c1054e135421342a7840e3fd2060c0c10466202421340c18cb60bec103847500ae057442b80c0852b3da41898737052a2e0418082312216445c28942959ed2144c14a8347062607dc1c786d5054e0ba632d8cd707be10542008d94854f0a54189838f03ee10fc36a8f6919ae0a9c31a87dd00ce114c1748ff28fbb2e0c614813d17fd1b561038ff519ae21d214ac313071e1cdc21f829503ea299411981f719ae21d40cf80ed139a3da410384cd82de2afa21fcf690a260c4c39b8881071e04e40838b5d0056007488581f703ea3da41b884cd09b610741ea823303ce091c2b98cd70fba10fc31a88030daa019c55f46d5993632645c18ca1188e328c652827900b605f436a44cf82de133a4dac229027224de014801d03cd1f1e6418477191104363f08138818304340604553992e1f1c64b8c931b7a31e22a5c54b0aa51cee49b826886b30d1c7f583591cce1cea4c7c98f0ca9180635f86008b8317f42e0459f8b3e180c7b485c10245167e32c859e83bf40dc1ae833f1102077a2e0c4a10f8a0f5c4da8cc6879f1fbc15f87eb079e24122cfc6790b8207ec2cf85f294e334d44c44a6d8b423dda532c1e71012413a522c3d307ca2382521c3e7084d0b862d68a7905c1048633c8120902305244084a3f812603c2126c005049a09445f54a3b89da385a51ac3a10ac5181605c84350c0a137a144c2c906ba0cfc1444a3387be0c52405c41f09b5199e333880b0f962a2c54f8a6f20ca2622333c47f0cce2a7a351c6971465199e33386a294671a3c39b8a8d072508f6165823c94630abc4804a2da1a24202513c88116b9127605c8435093a15b24f7c64f0ca617ca4ecc88113050f762ff81fb0cf2007403783dd21be08bc329904e93930b2473f494f8cea253a4c1c539130517ae2d385ea935f0b241b48e7e847b073411e49218bfe24824c1c4b716b922ae75184391155049e0938eaa8c630d8c3ef87b10c620312315c05103cd17ae33c81fb0bfe18ac2f54969886a137a090c121208d24d6164893492a700cc40a494f86d23f2a4a0c35d1f9524c601482cb03ea) (q (ReplayFast.packedGroup 6 0x1e5c6b58287001a251c00886d318720fbc1c2c4dd1101018e644839700c632141c28bbb050f0384143438599120e5c0318c85070a2dec073828798fa09e4139828719190e160748c8708da0e1463e80eb18a60ec40a08be6870b0e143cd83b38dc61a221d8c06b0765018e0748c8708da0ec43cd87990dc61e44376806318fa038407580e71776314c2238f8f17ce0ece369823789e6442a031c0e9190e09dc1398c7f18f608dc5dd806319021a242048b7a80c73ecc28a851700c630e211bcc7b01d2321c58680dd01be2dec629910d02821b4c6398be704c208da1d8c0e9190e031c2498447177603848698c7c872f03a46438c8908da087c5dd80dd01c2037c63e838516f6016c0748c8708da031c3cb89470da63f5461c438581d2434c643421f81d2321c644846d018e01d410f8c1f00ba060c3e68396843f03a46438c8908da031c05c80b701660e1462980e5227e2dec63e803300da087c374439996f600cc0748c8708da26121c2c07501d2321c644846d07320e14006439981d2321c06383978f2e124c1c9c44f070f1014640438580b601c45bd41bf97ce06fc64242878c1631ea0dfc163187203f47cc40ef8c163212074c0e916f6016c0718bbb006601d40768c5301de31f40598b0d0da605045f3910b01f6137427984f119061f1c6448179050e1b7c3718783121a0a5470e83ef18fe31ec640839b147606fc029802e87071b4c0a084f106c50df6045824b1dde31ea1b1d10b17cd0d867c78be6867f2b7c34c430da05606ec2d081e504860f94186432b8d220c942b7832a861f12fc48285c486070e7c224847321660222180c48101890ad626c8bc48523198c5268f2e849b0934187428b803e23aa120cf1b02020f3c08640bd820202f4282810c817b0904080809d00360094092828b1e0e0274120836106c602f2145c07d00fe0d8c189828b11ee20f205ec0bd0106020471084de848314141898101021a02040128083027243b430a409d859231d40808313013a0834086867b1c92262a106c33f059231d43c7809d062612d408089d30486363c1ae820d071e1cdc12082b50ce60c04752860f03ce43b4148801d1b450c06189838f05ba067a15ac35d062608341c78d8f0e6e0904144812284830274189833f059231d43c784b513a609046c782b50c1e1924148898b10e21eb406f856c856b048416e856c841b0a246c7903706ba0ad418081230706402c80c820d04023a0448043019b1e0a2415a833f059231d43c7809d096a3b247528900856b0c0c15a809d06260cfc1648c750f1e12d44e982411b1e40dc1ae806706023b24433891709160df4291856d13f619cc10082170432322c5c18ca5193a17945e0437da0163ac42b9430180ce0c4c81b835d19460864106816f06020e0c805430386260c0c6e1837c87070274189833f059231d43c784b50a760a44156437d8a8a0ad404e8313067e0b2463a878f096a274c1208d8f06ba0a241c9868f0522183c090856d0ce6048a148c64f0c9214b44c5409d859231d4189810106ba0a4480c8eb101390a4614886c30d1e1a344e9860d067e0b2463a878f206e402c795852b144d0c0e100830285230d7419f8313206e0e441648c75122e10ec805829086070d7419f82c906062502136c5a1047e06c413681e50cdd0dee1bb880d1dd90d6608e8fdf0e5d0cee3d287530b6d0c1608b818d22010bde47e813885d3018403d84711ad9049e0938bc4832b06540c6897d14450b364cd8624836b06d408081e6855b14ec41f862e85533a9c32881ea809b0f5c0d885a10bfa1c1470980b90936117c0268f90854f1fcc3f887b51976168a14ac0cd0d1509ee33d86750af1011606d8d3f1b6a091c220804484c70ec44cf425984e625ea0cbc58b02b2065a117c6bf0c59084e5ed8b75027a30620efc26f089505761ef812511c219c2090c4830c6904361898013013a2984301810d0a160574090806703be04a413d41df8626322c118822f1706096464a8dcf1aa21b7c344826317810576189873d06b10486189859e821b292c086409d8026027410982051d010276009809d149604a204ec0130626180c4c3809d0242019c5ff83130de2180c03385130d8607dc49485c1057e08040ef8ee9207a3c82090c3130b3e04363788512813b292c009c10d0252048404f8313021a02740098361093e01c4062815d042e0abc7b4829513a214fc24e4295844a0a6c038806b15c23ea45ff85eb17ce107c2098bf517ee16d42e68a9282bb119c1898a610af63da40ae806704f70e344a2415d86260dc45708be717e22fec13a80db02ba091c150874f043f1e84869415d86262fc45fd80db17ce0d841b886d7000a087c115815d1dd2069c3998bec843f09d410f876917c904860098313013a2984086809f0d860dc473d8121071a0c0444082a921ca00a409c412180de1b0c1898e7b060204e401481e7084a08aa009c09f021a02740908295122e119c1bd8383055e0d8424f831314c215ec7b4801300ce0e345aa8bfb17fe08645f289d1088224fa009c46715c22b4c5f38b5517f62f4c153801315a6220417f81390fc22f344638be500ee05cc5f6803704f6450a14ac09f021a02740908361093e0c4c318857b124208c41c68b5517f62fc40698be716c210445fa8bf7007241c42358c011e9a38342218bf88243) (ReplayFast.packedGroup 6 0xecc38c421f865e018a0d3c1051b8d04460118c8900c6060c0c28330815702b462980e501c22eec0118c89022202ac10f83991906028e0518c848223031c0748c870046322423680e1177602b462980e516f603ac63e81a701ce3204031855f0222307c17c8c7f04ee0b720d3c3b30f7d02b60708bbb01d2321c0118c8908da018c063857d015a31fc17c8c1f01ce0a1c64041118046322427282fe81cf113c6b98e0a815b008c64480e9190e15f40c380e11776018c088819906e631f40738b7b0da6041409c84f3015a320a088c023191205e40748c870afa01d423680c70e521cb43de87a10ac2124c34e8447191a3214305827d043e1f340308c8281c303a46438023191211b403180c701ba038406f8b7b18fa314c02d857d02f2044417c8c7f06e609dc0cc87290f7a251c2af83851871044606f80dd0da5008e11d81a718a6018c06e8bbb0046058c0b38c3917ce3dec0238dfc80470bdc64080e9190e03745dd844f01ce31f40318023034e314c1998e0b0dd61bcc38a87a1100232341b182f9065e176460f811118710d8e03180230c9a248a1b0c41319050bde17b841f16f50cce0bb8175066331fc17c8c1e85ef01ac11dc1a70046018c328864d161a016436941a78046018c328864d01722c340728b7b034e320402c8c1f027a3bdc2c58be709b2144c20e8cf0834f02dc05c8875177603945bd80b3115a31f401180630ca219345868059183e04f45f381a704a233a463941a781d2321c22781a6826f018c328864d0ca602dc586824704960bda011c023026e13bc64141378476320406e8bbb007e03a4643844f09ba201c3c287910dda04da011c4dd047632040748c8716f613bc0118c8285ff101464142f7866631ea11dc4f1183e018c11d80e5050e314a11dc06316f604f411d412d820204b216ecb7b006601d40638582850f04ec11dcbe7020203fc15a41bf81d21144643413781ba2eec0728c531f1e2f9c0638089037e058c28a80f1801e30e2031c06301d2321c06380f119060184235813717760a1c0728c5305ba3204227803f05ee31fc2128c8b0cee1e6c3cc8d6b0f221bb4403823b037e13742e585150bb10bde0728c5301ce31f403a80e9190e031c13b81771b690b7620f8287826e2eec0748c8701e2320c2358b7b050e018c09b8bbb01d2321c2278c81016602e405b82dd18a622b45b042dd830e04ca0dfc0c71f1e022440781be826f018c06e80df0267314c1c18b7a81e310440788bbb01ba038411840f1961a02e40318405190213bc0748c87018e113c0788c7d01d6039c5bd8137052a323409990a50d4e165214ac46f092904ce64080e9190e113c0428063018e2c342f18133190a11a4249857b0c52428209bcc530f321bb41d88360826714942438cc720f903c60318405190203a4643844f010a2c3405c84ef0536104c5bd80f1050e162c2b8813708de321464683af0a4a178a031c0e9190e02e405b8c8908da018c2be8c5301ca21d45bd8bbb02660a1e0748c87018e36bc344413380c6049c64180b7017203a46438c890afa314c43a83931775049e05b80b901d2321c644857d18a621d45dd80e516f600cc0758c7d024e32141438133191a09e440a8c87089e320463e824704a2092c6398c7b00aa0f32143c127190a02dc05c80e9190e15f46298875177601d40728b7b00b603ac63e846d050e092c63d860b191a09e438188010aaa188c3cf4287816e02e40748c870afa314c43a8bbb01ca2dec0d3c8870fb5049e0748c870afa314c05b80b910ea2eec0728b7b08da0e840748c87088e10b41d9879280c732240318c83050e2eec0938c5301ca028c1cc8c84814703945bd8033014603a4643846d1e9a04ce0758c7d01ca2dec03a806101d2321c23680c7017202cc5868441089e182c3038c8118f60ea47a1827302661d0c6b787450dc6368479d839702fe307c02a8c3902060bda099c24b04e6018411c8ed1034e31cc36583b3052a05fc0c18c390206307a093c07500c203a46438531014603a4643846d015a2dec0738c7d04ee09cc63f8c7b024e1e6c3cc8d6b0f22182c64283a1088e1384239842b09ca30e428a8c1f0662057a093c0e9190e031c249844701dd02b60748c8708da031c056879b08a2124a056c06b030e03a464380b3161a35ac369814117ce03ec88584dd0cf613b4403813319020e6c02984d90fb2049a051cc8d014631f40738b7b01d6314c03080e9190e0b747eb879b0f2e0bfc3de861f015a1b4c0a084dd06c50bfe6b583f510ba137460f814106c50b76629807501d214c464340a380ea01840748c8708da031c05c8b0d04f226ac298879b0f321e5c62986e30dda1f34051894701ca0e5c0c18c7f18722dec1cc8c1f00663214081837d0882113c4408c8105fe30840dc86ca850f018c6418061191203a464380e101be31f46298287190a01ec16e8c8d04f214c216ecc8501ba2dec0748c8719120f3c16e8c80879f11b401c90c685bb321403d80df18a6038463e806101d2321c16e8c7b04e614c216ec04f190a037c62980e118fa03745bd80e9190e0b741cb8261079b16ec0da439796f6443463942dd874201ec03080e9190e11b458686df0f0624346dc83ef18fe171c26e84e505ba307c354860900b10a1e0708c7d01d2321c23690d301be314c06e806101d2321c23680c70f36))) (q (q (ReplayFast.packedGroup 6 0x19c64582190b9e05ba023c0151902040401ec0fb056900ce00a8b611901005e0198f4d0af6067a00acbbb089e00fc1dd8491002a005c01e80470106321422f839f078a0404263802500362194095811d17cd011e5bd844f019e003462980231b5e07ba01ec01516f62eec01dc7810075005e00a8b7b18fa2eec1d9844f0dde1e4c3cd87db1002092c6468c7b0c1644f464240159776113c01f8017003600740248c73084a322c2da803d18fa3e2c39886ef002a210a01ec361089e00fc0068c5307d20e7450383c70b961dec48387831912201c27284dd0272307a00bc4251916005c5dd821718e6113c01e877f1f620e741b0403d889e00fc06786ef04ae022a011c46f08da32344838c88802f04045dd800d18a6000463e822b002e30e40cf850b1fca0e345f34017889e033c0068c530002005c6f78499092a32142bd846d19120d941ab4017889e00fc067879b0f321dfc3768e0b01160594123824b17ce31ec09481b5098e16c41e5400d801a2dec0118c1f02762f9c209841f008e108c6418c81190e0e74235810101b2405c61c80f9002e2eec0b1844f01ce382c01e80cb00b215f4379876b18fa1e846f740178046307c09d8be7001a2dec023841f1902108c643841319060e740809017187203e403b842508d605d402e801700b2014c36b4059801a2dec20f8c810846321c2098c83073a03642128c8b08d6085c6398fb10efe1e6c24a401799160004220809b048e014c10b8ef1002e31cc63d83bf078206ac0e5405398fa08ac0228261145d005e10b8ef118e631ec02185b50356005a01ec44f0c7d008e011800d16f600f42118c86807b220426e8fd5083e18846418c811912201c6b5879b1fad008e0068b7b1872008c5f3816101ea107c640803d004a108c2128413190e322c64180d9073a014c641806108d60004033805910d6253463f8d4f18f501666418c8d0b9617ec7674053807a104c64180610846321c23580d9020e107c6408c3917ce03d40b0817300ee2c34644857d01ce2eec0298c7f1c2e016463e804504e609e463d8609191901662128c8b0202107c6408be7042e31cc2da8e511f42179c49c405380ee330c6a78c7d1c3631ea01ec41f1902368c64484230826321c641813901b213744038d6b0f361fb2011c00d16f603ec08088790a0204e2006c18700d605043698be701f6371c0358187026632240a08be70da603ec0688c83001a30e400784c709b2046c6408039073a040409283df00962eec0b183030c7e113c64284410ba2321a007c10102510036035818702661f1c0068c8902f205045f386d301f6034402d800100fe220418484dd001e2eec03a8023031a402c0ac8eef0a2a0af463d90af0abe09fc3e08c8d0f3a379c2448c87190a111c249400f80fe391c00782bd086613d2011c88109da137464180fb0066008c642803d056a320427084491cc500f626e867b00fe320c586803d037201440ea83ad0cbe320412389bf1c39008e44084ed0cf601fc07d8b0d076e1f64011803d99aa0562011c0751102137407d805b00020ad46408e1d0f0a35ac3768d6d1c1609c44e18c86801b01ac0c38133191205e40a08be70da603ec068805b161a1934328800d177601d417c82c905960b0415a8c81046e320c3e3803d0046393461c4023806632240bc80d102c60c0c0118c84807b09c402c8d6d09ba35ac70e40238106052463f80331912016c01e805318f609f4011405380ea09143058247191a021c1428d54807b30e4644803d1902014c26c812b058a0e6c1d483ef190a1e1428b8788807b0e746e983ee80771ba4344400d80d6061c0a08be70da6012c07d800c80470c8403b8557064201dc0a987650e361572006c2c10249000605980630c9a028c6298001177603745bd814117ce0b04025815c8003008c64480a318a603a4643857d08da031c03a81bf09261e643cb879d0dda1cac01d81990112000401e8033001a31cc5bd821718fa0a74046403b80762f9c0518c530156058c078403b81d2321c0118c890146314c2be846d018e00ec0b380e7190202b46b98088815b02ac0748c87017211042238f431909028e0118c8900c602e405b887501d62eec63e80ad17ce028c38c80e1048e092c09b8c7b187205fc0de824502ca03d46fb40e181461bbc05b80b910ea2eec0728b7b006602ac0748c87018e39144c0808b190232142208f42814702b45f380b7017221d45dd80e516f6008c64480631ad604f460f81050272069c26e8c83024e138405140ad8156008c644800f187205fc03180ad036e02dc05c8875177601d40728b7b006603ac63e80e9190e008c644846d0d122884370827704f209cc3768c7f191a31ec19682450c16091c4c08c84815b02dc05c8875177601d40728b7b006603ac63e80e9190e008c644846d18e61a2451082510dc209e413986ed191a31ec4c080ee8157145405580ad187203845dd816302ca314c5f380e501d603fc028822881ff018c28a80ab015a30e40708bbb02ca2f9c07f8023023604b2070c02300c6194c28a80ad023614d461c80ab0166037c629816117ce03fc02590a3087a0b12056c06302120b240ac40ab81d2321c0118c8900c6031c0708bbb00ea02b462980e501d62dec63e805b006602ac0938c830222069c60f823b11ba30e409b821f010e31fc31986ea8477) (ReplayFast.packedGroup 6 0x4de30b88c2826701dc03a881d1d862132097c75f1f9d04b608e8e9c824f247c144807311220404096812711a904b603b807510ee3f3c3b08e8b107504ae0808876824f140c086411f9d0a02c208dc8a3116a003445241159cea32bc0a48429055103a607489e48223135c109410995c22f4a082c2b1147d03fe569869881cf13744b5855101cd03c633a834306d241a481489970d6103be08080ba81d3337c50240e78a8e25e2070c101004a045c1e4898881bf361450240cf80ce1a02029cf1b00a5032e332901e818716bc49a406597c6019205dc04713d502d6325892a8167169c05d40a1823e12bc0a6895b01423c62058c11720c502ae01b81512225026e15e89c880fb0abc1a3835d06260e441c78ff50d86037c0cf405380a609b2032c5410b49005e54f83531451003635d856900ca003483c8f110cea005c24f400d801a15a435d90290a6e3c4433a80b1102e1a1c0978a13002e21d444680ab0a2204042c9850b083a104404d8e4d0a560564014801d0c16180c15981c90caa1a5413581e702de01f45708ad115b62b5c5638acf15b2093412c409b8202206c26184c50c8a15a435d90290a6e205c509809b1e22182c34c873b069502c604d8a50815b009408e806714ad02ae0808593025e284c2b486bb2052026c29b819d102e03ac07280df0156182c13586990c8a19640cb8029003a079c49340ab8ad21aec8148537102e1a1c0808a130cea026c788869506560d2c13183b70c1609a415981c907fe1954262898d148502a629b8eda81470f5c663409b8ad23c0a045c11712fd022679384b7032600cc89340878282255203ecae1136101862958cb68093076c13640478092275402389e300b21fcc3d2838d1e1d014e2d081eb03a6078c66e843d005d011e023804d00c20afa026c0470cb201244ea853b0b4210e4043804d00a61b0466d81bb1e662774383807c809b10e40268046810f011c536861d0a7602244f685e1010e1b72044c049008e275436089dd19721fcc3d28cef077606ea043c545061901f61dd83411ef9011e02389dd0092275465c87f30f4a0e346934047808e14144f24047868a011c4f38617139e27a479787fb0f961fcc3da87a50c32264c03e87ff13d901f602489d500fa0eec1c684d0808f279c4f48f2f0ff61f2c3f987b50f4a012430b89cf0af619f402389ed0d8a18644c9800b00fa0eec1d584bd1156190c684407d809215ec3fa856a808f272c5358617139e19ec02980471275018e25782a680c3076c44740498092223c03081af13cd01864cc80498092142c4f240498092279c03089e300ce1a143f987fb0f6a1f2c03e806313b901f62bd893b214e366c0c889c5041a272a031c04913ce019c34287fb0f9624ec03089e30b56002c3d486cf00a627b2024c3e112da16840d881bb13c601244f286850ff61f2c03e806313b901f649d8eb519d21b3c50a89ec80c71fec3e583e10376278c49d818d214d01261f081bb13c606c44b6893b0a82196c27f804913ba103c3618f3309621a0434c89c50fe6097c0a687b5217901264e5804913da13fc20789dd07c21a043f88cbb0fe61ed40dd89e30ab212c4836836f0a31018625b893b0a82196c2d583c31d4627142a280610ad2336446c406180ce1f0c4f240499276062c33a804913ca13fc4ee8e071276014c220887310ee1a0c6cf87f30ffa1ed43bb8377069a09dc35985450ad2278c2588cad0a3613a423883a1029a052c3d489c50686264c14f86f6809324ec0c88049105602a44f185451455014e220887310ee1a6c35d86bd13ca272c02980670d0a1fcc3fd87fd0e421f2c3bb893b03223464746858506f215140c2827708da036c37e80b11b421d9c3e086ed06b601842a38a2b13c501860c885651a66053408a8e7704aa022a02cc0670d09014e35d89d50d7a272c4f2868f0d3624ec029805913ba32e436d87fb07761f2c51e8f8680b31a6c34786bd0d7627943608053939624ec0c8887310ee278c03386851d1a1fcc3fd87fd0e421e943e5877707563e1c68c83790776124423680db0a9a09dc23286fd010a1d9c501816c809314044ee404783223a34342834d0c6e1fea019c04b202d00b633187d30ba90086016802103cd00966ed89ea80470da438740178ad202d414c8fbc802b00741688ea7012d003e19180c2801b142c00740098dc21df42bb40018012321c0068c5300021bea004c009001a314c000858f033d002600b857b002a320c2358009001a314c0008b0d00462dec06a80251a5e17747658be708820074027813d0926320460f879b073a04e46b584dd07dd00965868001001a3e8c62940239f461b5a00bc00d18a600040cf4015882600240068c53002a2f9c27c8d2f080a12440008b0d002e11647d1401789f233ac22e401596f6101464080d5027a307c2798139110200ac61c80151c5e0ebc8a08c89190a323428b84431f66430414a4015801a314c5bd813d183e13cc09c8411001201f400083fd03fe22341184009802a32040048c1f083e2dec09e8be709b2003a004c0151902107c5bd8047001a314c0048bbb006604e40128023002a3204000841d1916019c00b8c850092172c2f68a990a2238fc5164017888e005a023c015070d002601980470011012614684891c4d00265f3800d18a600045868dc3033a141c27f800915c2)) (q (ReplayFast.packedGroup 6 0x2ee416a8004805b02a4033807300520d3c2d781fd0db207a4489861d005904ce09780730266030c42b4133825e1d4c16c810f1449049e32982b905b2043c18a841b1195014e077812f0ffa1ddc3a98073047e014c18c867f07861504077823f00f601e40e182db05ae043c15c8ea71cfe0d341bb83750536257c50d900b09b6115c09d8c2280a71d4c09780a900a60d0c3f88cbb00e6049c609816f0386414416b82b91d4e39fc0ab834d058e20bc352861d0d42052a093c0a9024e070c0b741278ea604bc02987b505ae18f409b806580ee01ec28f88f080a709b40e182db05ae043c15c806500a613ea026c3c30202049c02680a8825f235408080770e4201d443b8e89107504b60b780a881df02a402c88af0fe61d7407741278eba1c8403b80751f9e049a08fc7b50eba01dc03d811f025e3f3c096412f8f6a1d744428fcf023d03be054867d013a22447e780ee825b39c4445411f80ee01ec08f41279d12208a08fc8691ce221ba078c501002502a609388af015203c408f8101108d047e078883b0152247c09382d3023e21440c881a1022e0c5c03b8075176a30c40198bd2823f03c4054891f0a1a141c099884a81e3040443b883b031603c403b8075022e05a439187250eaa1dd416d88ff0237094c84340f1923e186430089088153247c03d80a90236040435c812f025a140c08f8833106a20844188caf0f761d8c7e780f11045047e05488f5024e04bc48f812d0a0601dc03a811f114a227c2a384b1031a3cd208fc11b025e247c096850300ee01ec03a813d023e237a09ec07700f639e40c8871f0e4a340c3ba86690a3904b609781010152049c03b807b00ea04b44378863104227940b984af03221eca096c12f123e046c35c866d020202a40938079025a0684094813d119e293c44d8191022e0c145e8823f110904f681188ef06b2228a096c0a9025a20ca097c91f0a1a247c03b807b025e1c7c681875b027a39c428f84b10a0e233209ec91f02360404054886f1f9e222c1a183170ed904be08080a900ee01d409e812f106621bc74488ce827b049c03b8075104e218c744889a825f01dc03a816302022084096c12d1059046e054812700ee01ec03a811b11f2211445a812f02ce236a097c91f0236211409388b5015223e403b807b00ea140c476811f8962057208dc11b0152247c03b807b023e04bc477813d149e056438f8d030a42140c46f4159823604bc08f8127114a01dc03a8162827b23bc09388a500ee01ec03a8166825f247c4a4811f0152049c09788a311e204f41a4834310de096c445413d8152247c1de813c825f247c35f811f0236195c03b807b00ea04bc0b281590c2e238c00586990a7a23440b3c4af02b90566093815882cb049c0ac807700f612c403a815d83161eca097c91f024e01dc03d812f112e0ef41a1800b02ba227c3b087b90a4104be03b8075025e1eec3938163831605b2097c07700f639c4290812f0016239a097c91f0d7e195c34c83bd0a7a22da08fc11b106a02a4419812f0f72047a097c07700f639c4290882d0a0220c208fc91f0d7e02a4419865700ee01ec3b0816306860b2474883bd0a7a20a427d882d1a0a20da08dc0a9024e01dc03d811b104e21144198e9f0f761ddc3b1816305923a1c73f411b824e02a448f807700f601d408d88f9116a06443d984af0962236c28188ec8237040403b807b023639e438f8d031d3e02a447a411b8152049c03b807b10c6228c74f87bb0e4e02c2054c0a90236059c08d891f024e0404006882110c6279473c81910e4e1c943e7877506ee0d3408f411b8152249408d891f0cae003435c812f02ca2812097c91f0d7219b4097811b0cae049c0bc85391d22220c73c87210e5d05e648f86b90cda046c093817911060d644424179923e1ae432b816586860594748412f823602a448f884510461ae41a18c13025d05968358523205104be0938827015221140068835123e1ae433683591059046e054811b025e211408088211f9e1d740068835123e1ae4336872e825f02a448f816502f204bc2868902825f040400689e5025e0034080811713c905e60b2807700ea05e4080800d13ca40945274179815201dc03a88db02f21d843928e8902cd05e60548fcf02cd0596054811b123e01dc03c8e790e3e1d6c7e78327069a05920b9c10110d105960b28167820221fa0b2ce790e4e1f3c08fc5491fcd046e28a812700ee046c4138101023e218a054c127015222ba0acc617115102a6054807700f2056473c871f0eb63adc0b288c30c2e2244029890882cb01dc03c80a902b239e438f875b1d6e0f0c448415982b20f0c029816482b302a441181630eba1dc41a98d108153247c32b812700ee01d40548827114a1afc29b8e9103f2220c4318fcf0ec21c94744850d113502a648f815906860f0c02980a9117a185c47d4159923e01dc03a81591046281435f85370a0e07e4444885f0316045c0b487230f4e21ec286888482b301dc03c8eb70ec21c9448f815902ce21dc0f888fe82cf247c03b8075107623fc744850d11a9059641b86171051058e093807700f2208c75b882682bb247c0938883112e22947e7822f10c5056635f88fe82a7313c61d85d3189105462e98bae81bb01cc062807700f21f9c61e887501ba0bb44d3414b921e185c464413d8c2e22ea059c0b303d5) (ReplayFast.packedGroup 6 0x1e143c884450859022e2708b428103190c786407f960e085459a4079819a094415040278202009c4d7807f0b56020401389af00f240cc0a5408180fe009c4d788b280ff19f403c8101135a02ea013c079020201fc0b781c300b2009c3f9407f801e01e4505807f020202045278a17088201643fe87770fe61d4c39087f100ce011c52a8a5312c627dc331859b1a1e06446c28ff91dea09dc0b584ab02da05240a69127149102060808047071a402203cc675020219642d08f1b00b21fcc3d2808b00f202d404085c3077629140b140818202282c02c87f300f202d404585a102ce1e943a98f1b038607440ed81a305261fac21c8153071a020205ac753020a05ba03cc5a102ce3c6c32c867506d20b2432a80c302de02d40e889c700f1030e33a86590b420b2432a84ab06d2022c02c87f30f4a3c6c061894f06160bd4264830f07763e0a061c6750cb2168432a84ab011601643f987a509920eec0d882070b79022e2d081671e36196433a808b038605bc2df85c3148a0f4c32a811b06d2030c0178107131e08447cb411b835e046a045c0590fe61d4c33e8101011602ea082c1af0209059e0f082be82cb0b3c50f41639f3a195208dc101001e01fc02c87fd0eee1fcc3a98a4f142e011c4d189f7023636120a5c9a30c32294a006c00d015104160e1814a80ff041402c87f3020201fc02388991166186419d89a282a3040444c41058d56041403f88e8820b04040b781c300b21fcc3a9808b871a0b6a03fc10100b21fcc4d7807f0cfa02ec0b781c30ea636140a8407f9e2e063c04984a5198e01fc25280b9083e041203fc00d0d76019c00785051e2e063c25280930cea01643f987a50ffa1ddc663807f069a3c7a03fc3bb0116061c746807e81170eec252807f06ea0a6c20f8a3e80ff285c4f884c880ef0404023401381162792007c07f035e01dc03f8013001e0afa03bc07f002601dc1ca40819a4e401c3eb407f8ffe01fc05e80590fe61d4c04e8101010214041ea854121ee027a040c0470bee0e3466f407f80b21fcc04e810102de070c013c75300361bd46c281ce803705bc0e187530dea36145044013802601fc0b781630202009c00d87ff03cd01fe009807f0102189a009cf030ade058c08080128297052c44741639496003433e891d0a2505765c28c2b027e31aa073c0e712d6152c4b841598cd612b206fc0df13c9042606d846d0211054e31c82d71349054614082da829736140ee404583da2a1a001c003008904f600184308277000c36841378006160a099c0030fc504be0018db4825b000c2ad412b80061b1a093c0030dfd047e0018d6c8213000c37e40f180061b32077c0031ab103760018d3e819f2a04054c0a914fe14443368f2914ee1ae4336810113c628742878359149102de8198a48815302a408089e3016e0306524903312ed02de08089e314020aec2808a5d0cca43ec4bb40a9935e01ec35589af07f101ee4d4861914f501e6301867505920da4879807920160cf203cc6590c12195408381f280ef0d7c30186590d7a292c2d08f331d8a150c2c3819b06361ad2007c1d10c0616843f787071d8a003a03ac61913c101ce08e8fde80d301a423d846d195101a6653846f1955019616f865b0fb1014e03780c0809b0404078402d80ce2b82008c1290342254408440038152000c3f98058800704040168003015200440e1804d00a626bc68e80cf11b6199428088ec80a700440e1804d00061d7405480cf0cca014c7e788850a022222029c8690a0221b2008c011005a000c3a980a9135e34740678cb110fd004600180a90022033a026c07b00ee1ed4738802d000602a4096804d00a6347447c4053898e00b41b5804d023d00b60808053005a216443b81c7121100b6029802d0c322422029c0030ea602a415f81c3020232cc43b402d80061d4c0548cb3108d00463ae875300ee01e431c832905ae217a001c12b00061d747e78890800704bc3da875300ee01ec0298003005a01940e182db05ae043c31e81930022186c28f88ba802301dc03d801080cb000c096402d8006014c0978065057e00b430c8617109101961dd81c300ca0f6c016406581521d4c16b863b094e019c2dc402d90a6186c45f4003825e0f5409787530006070c16d810f062a0b5c31e80730a82014c26d8193097624140164003825e1504029875300060f8c0d88d2300ca10e4016c7b500ee01ec01640658a821d4c1f18d230f6a01dc03d8a370096064c016c0650c32004628f884e800704bc2a08003097210dc2d683d10772102c22e400380e61d4c09781270a82014c099802d0486000c1ea8018800701cc093802d048600bc42b807700f603f407d912700ea34bc6d280970dae38ac05c8003186a2db4034400381f603f432d8011000601dc305860d219e19ec33c827b075e244c077815301ba02dc6268c0d18962dbc272856281df03bc03b82f305fa30c462183731881037603b8c0516ce04fc61640b78ba62dac619813f181101d60398243005e03f432d807700ea200c5d6860b0c1a2ecc1b690cf20ba244c17983af02a22ea2016c63b00e604dc06e80b70fce03f4016802e81bb01cc03b807b00f230fc30a80fd017d02de0398435005a00bc07e8097067a02dc06e41378c76150403981370276115c0168018827701ec03c8c7705aa2fba09bc07500f2)))) (q (q (ReplayFast.packedGroup 6 0x190c2298a19047e08d41308a0d1582342c4de8688818b195c32c8a950d26196c32e88091fa62cac232871c816b08d432e86570cb200940e1834d016a0da46628a0c816b08d432b8a290cb22a5432e80250386114c6858a0d047e3b9a03cc203040e2cd432b806715321fa432e8659004a07dc0e18643163209cc03c834d05f62b9450c86570cb22a542cd86930d2a1a6c8348a0d1b0a35e43a8814902f603e4681815914de03bc7df846908da38dc06740799632190c32086470d2a1a3432b833521e62ca45068321002e2bbc359815f0a521852021c04304062aba021c1fb00f22aec03386570cb2001c556803d15722a5448d865d004a036c34a8233154e010c86181c704de355c55b892705e211a45588aa504ee060406e40838302047a031c5b515e1010e55385b5156500f60418043016a07ec14b803d0bea018c00386410d1a048411982eb0d6502d6031803d081617d432086430bd2001c32b865900861a3435784530cb6197449380ad02522b72021c083007a17d403180070b12010c11982eb0c82190c32386950d1a1ac405a86110c1e1f447d78336816b001c321869504de11f4307404381060a5c0214083807a17d403180cc808712040038695007a24540318659018a235c07181de807b018c003803d0816105c2108043167a2aec5928b431caa1b7c3c1808309ba3f0470e85c708ee11e45a68e11169d020e2108abb00c6105c0218007164a395436f8783007a195c32d80830b12144a041c40b08422d0c20b8b3d073a1a4c34a868d0cae196c5a6847707e20fbc2e384e515d6442c19f80830906380414c80271082127c289408385f6020201ec03d08422aea03cc211155d00f601e85c7000e190c32080b50816105c21085ef1686412c59e8b25052e0e740698e3d0dbe1b9c3c1874d07e2229c23b8b47169a020c438807915f502d60318421160d00f6031803d08422aec58380371672164c57d840b016900f63468641007a1acc031810511720484210800715762c945838b39169a2d3c069803704ee061423d8136820b190c3468641007a1acc24d870508fa1104031800708422aec5928b07158a221c7c540ed95662ad455383eb155103460038b1f16422c041f58b0a819b001c116403d8c863c34240854500c6001c01e804308422cf455d8b25160e2ce40698277019a03b42c684a9088201b436f86e10dc61e0c3bc86ed1f162b1423e8b4708162d0c1748527114e203c0c0817d0cd61eda066c00708422c9455d8063160e034c01e804315f601b4373874d045a01e60038b2516720dcc13b8d5f00f22c6c562828f01c60c0205ac177000e2c9413b80d3168601b409b86e708f211c43a68b4f168e357c3058b1a808700445598043154d00f620c8063000e2aec5928b0701a600dc01e88710b1a22e4036844108b61b8456286ed1f15018e20b806281032c3c7c64063810217d403186430c82102c84b80630102102c05a86570cb619741018067019902d62fa86590cae02d407040cd953204a4045cad90b9a2b32040c40b00c61a4c34a868d0102022c59e803901860cfc1018007164a034c5a18b1520e22d3c0668df316350336488814115f5030e32d865d025102d63218641212d022e10e80628103018c10e8aba80c7018c20b8b2a80c7018c0038b1d155e2cdc0408b351cae1b7c3c18fb708162cb2040caaf00c6081c000840d000e2c740698b3720e22cb2031c00700c6108411840638cb2190c32e81b300c63f4c130861508fa164c0454063840e001c031860b163a2abc5608b19049609cc44e406387761a4c23186590cae07ec59a8ac1165e11246724011807200dc58240078102001c32e8011021a38d2008c01100c6088c1128aae80c701ac00880070446018a008c6570cb6197405a80c30412085411080cd025200b45658acd15922a8c01b80d1027e01b400886df05da35447dd8ad4819b1a4c34a868d0cb6197457d8abb028204a419f40c3816a030c045caaf15e61a4c34a868d0cb619740a0808a81872cd43218641041600042098b2d0b9a17bc32b80671531018e57986930d2a1a3455780630282442c07f40b58c86439c32b865d0f0e2cd407586930cb2190434a868d0cb6031424280e1011704a407f403d8d261a54346865d15762bec0a0813f067e00f4575407f8f1a049a031c0b515c9004632b865b0cba2bac0168ac6800f20e400382250446086426e8b03155e00dc210841d08222cb45988a631655001e32c865700c628c426e86430116001c59a807f04422aec01b90e700221654090848d09122d245a18a35168d0046321800700fe2cd41108abb04122c542828b4f0c1e0a0c06180cd08fa032456240078cae1414031865b0cba001c00840b5955e04fc57940078cb2195c05a82ab0116018c54c80810d26190c10482b107f62c3c0038121091209742308abe816b196432b80631201022e28286570cb6018c320868d0cba295c05d8a8b06b228a2031c08b016a141432d8a5500b2196c013864315362a2430b806314820ab453e40b581161964548408b80ce190c32d802721ce2864045860b169e02d458a85d31686102c3058b4f0506030e0618b48819b06a47198e3c81872cd403f82211f122aec6a880370dbe43e205ac2091669022e32d80270c86439c26e8705168e183c2338121091a2d245a183a10116) (q (ReplayFast.packedGroup 6 0x1a3432b865b166a03847dc80fe800f0044209841f004e00840038b4e8043009c00884132096107c32c86570cb603841078fb901022b2c6f08ad6800f00445a18b3d160e083c1f58b148007000c0138011004200dc8258423083e00942bd858b005a0154003803500862bd2003c0070cae2c8403385c9153100d602a8011006a2b945738ae9041e0e2c57140358cae19640708067007a2a642e48b3a805b009c0038b4f15d62c945a48b4315f601740ba82791356036c23587a1024d009601b8021004e412c00880070846107c32b865b0a261374016818701ca06940128b4f15d62c945a48b43167a2cd402e827901b611ac40383811ad6020c59c40258cae004403586590cba03843f48025006a051a016c0272096196432b865b0cba00b40708055008a04a456b4055804e00440038b2716962bb459b8afd168a036c2358175041e2d6458b40458022001c0228b1d041e086c06840458cae196407082790086035c01e8ae70b9204f40c48a888087004457c8af715e611ac1ce85c90436018c2fc403d84f2196c32e80d702ea04f40948ad8805b009c0038b4f15d62c945a48b43167a2bec13c846f00ba036c403817500fd00862098010800700840168027000e004420f841316762c845a28ae716822cfc034827900ba060c06d812f089e000c561402d87d213f432b865b0a26004420f80370d1a1a4c2cb802d07d2009c82584fd0c821a3435780110cae083c0408a9914d20f6434187fb0e2200f457584e5169900b60138007166e2b945998b31166a2cac58e82790306036c09e4027805a009c701402d806e030c016403580e61c32016c011006a083c01386930c86190434a868d0cae0cfc2118413083e276c0458a98804f019c0088035005a089c0138b4d0086333c59c4043830a004410d8007044e083c5928b07162a108c13b805f169204246a38f88807b004420f8011030e01ac32c86430c82195c211841313b603840a340278c3a151436e80070d2a00d4008802d043603944a68267091e15140c3865b004e1a4c32c86430cae162c77b8575008a0a5c2128f752112114a016c65b004e187432e802d0a8a00f40338cbd127900f6008865b0cba1094094868d0d261a54021402d8022108c061803d00221a4c34a868d084a00b4021c067067d00b632b865b0cba00b47f083a5149d00f600886930d1a108c2cb40358022001c32b865b163a00d42118413083e2cc45968b2b01b6144c26e88071ad61e6c2268676806f10940084035802200d42128b34806b001c58e8021166215ec00886590cae104c20f8b2d16560e2c0008205160616d40338a948043108c008c007007a01545918043006e00841168035002201b44eb88150dd22c4c057827904e61e8424a8b171612182c2228b10802310740084035806a016c32b865d0176196432d80590c321fcc52987530156425201ac25315fd008601a821d006e008458a865b0cba019c701812915990086003803d00aa2c8c021827500420a943a586e31af613da010c0350cae1964010806710c1008632c865d048e24dc01086570176087434986410d2a1a3432d86450c32294c4858065023a0cfa02dc6570cb2218201ac055008600dc00086570cba02ec34986590d2a1a3432d80c301fe00d44eb861912c1015602a80c31545015632b865d0176010c01b8aa904ea017c01e8ab901b6196c701802700f2016c236805516c60614097861b01b901565578055006e196432186410cae187440f808c80b7196c32b865d0176380c0138079155e015401b865900b61b74046c0e11576104410e80ec80f3047452c405b9c0617fc0338aba80ab010c02d805500f22a840568037155209d401e8ab901b6196432d82a50e921bb404681cd016a11042238de50d962ada05ac695000e01e401e8ab90086036c02d8aa100aa02b401b8aa904ea0a943a486ed0e9e1e84046826b09ce20042348abd0c162ada046c6570cba02ec32c865b1026268c4dc844120660232056c659048e092c0da8aaa80f3016c6c38079007a2ae46ab8ab708d2016c0218037155209d406d86590cb6139c15284410e960f9c6b583a7156a173445340799aae016c02a86590cba091c460405b806e001c7da40438186001c568865b0cba0e3201bc03d03f6196432b803700862d2432d865d015a04a456d404384222cc201bc00703f6191c34a865d00f202d41088037048e010c3e88313124e0bc419b805b164a2c1c1288ac5006636b4132405b8cb2195c32d865d00ce02b432c86570cb6197454a90c302522b2a021c2470422196432b8b65000e2c945838249163500de05a821100f2001c02181fb0cb2195c32d865d018a249c178803700ce02b402d86f91595016e32c86570b662a5201bc007007a2c8c02d8b25160e2ce4575803704ee06040998b4f0c162d1c2348136818b02d410880070d2a01e413380c5164a2c6c0218da7160d031632b8067137102d603c8007007a010c59182330bea001c58e8b03016a094c32d80271c7a1ba43d08037000e2c7432c8815015e09e413b84951982225205acb03000e2c7471e86e90f4200dc32c86570cba02ec54a81c7102a02bc30b849480f3010c0fd803d000e080c58e8203040e2cd403381f70366001c59180c5048e03343ff8079016a09845948ac104ee254a066c2470cba196432b80250386) (ReplayFast.packedGroup 6 0x1403b82d3071a01dc02c87f30be2070c3a98cdf0882000401b896313ee00d403e8a16806f402403b40018c3200dc00789bb0cc2215442d867d020202ec18980590ff21f543f9875d0ea61fc40338371013a26544508d850082185c0e2899d000207a43e881f703f61dcc4db85990522175c77a861d0c3e03dc1d18969025603c43a38743054608e448b8c908003010400081ad1cfa383c0a480f5069a04ec5c0859d224e3bd42598020806f04042d880590fe61d4c30b85ab116624bc08b82db006b01643fe87770fe61c84033840303160de41b98566804714fc011400380061c2a019c0030f1500c60018de8805b000c48c402980063a42011c00319b1007e00187408033000c34c401580061952009ccb91a020452004ca711515001600280590ff61f2c3f9875300ce15041ea90f70202140400484910946126c2508089021a004c010823d0136005408083d50a8203a406f810f03860064029809500ad00565d588250b09004e08083d50a02150487b810d000a00242508491149601643fd87cb0ede3a54497400980120f542a090f70fee117421b8015002633e401084350852021400280590fe61d4c390806702021404285810d003e08f4049809b0032043c07480cb14d2209433181711286360c499401f820200241ea85410a0243dc086850b08ba1fdc67c80210852292c00280590ffa1ddc3f9875300ce025c18880c70052007c7d09015021e03cc203892f1d1a0de413b80470ede348c66f812d0981007e033885703ea3e5c1a68e8d125d002628083d50a82117421b843521ee1fdc00a80130802292c002850f0202131c220801f003a00c403780910096142c04a842709b6027c188864f03420adc011821116e2316462e8c5b00123952011c64f0c960c442a0845d086a10a467c90f7005a1844019836709960c1c34880228067000c25580590fe61ed403386c50d320d2c15e8f970262101c01080470a32045c073402d80520b8c7008f96802b194c470804b1f41004e00181010a0215041ea90f70bfe043433c81fb08ba457c28581a10b4e1fdc00280670caa17cc25d8013038201bc04880951259004e1ea85410a02086c668802904c9001608083d50a160224001850f00262a640028015020214042a083d521ee04345258951034200cc016847f0cea00d43fb845d009610d4472860712021adc0498366806b00cc2878501002a00140098a99020215041ea90f7021a25440d0802d08fe128c24d83670cea15041ea90f705c61ada019c5010a820f5483e907721ee0c04854402d820200b42098425041e31ac63885cd18ad00b61ea8c690a821404263844116ee00e40168033009630dc673803702ba306c1ce85770ef61e0438087790dd23cf487c83ed18de10b422a8c6c805b31a401c844108c62edc1d78689001231aa009c003020200141458a330a0215041ea90f7021a143c2e385a70cf2282c0fd836d0e7e142c2b9847f00a2012c4a881a116ee315c6288bb701920552002c021020214042a083d521ee0434287850b09b606844a884ab000a104420580370d3e11742b9847f08522f742608012800b143c00a802d0a820f5426d84bb0c9e040428090f7021a142c4a881a1006a00145b98bd70272021a01ac5ff208900b62a083d509b6194c87b84230436083c02987f702261b5a002c50f153215041ea84db097612ac080850121ee043428589510342008452584c7000a004c016831f0a8e19ac85384290f9211743d7842101c22de4275400597aa04e41ce844116a600e42bb877b0f021de4374868900da43e400280a7022210b422a8bd8805b277c08b896e802b0404280854107aa43dc08680150a16136c0d0864b097624c4029813916bd005600180210a1e0404280854107aa43dc0868a33098e1104087850b09a625440d08c5b005a0214019804b024a1c2c07980fb006e317401a806b00e2108c22e8147002a10a438687210ea61ed40b8905f01d100de1ea85410a02102c507403596e200e460a85770ef61e0438086e906a243e452f86e518bd00b61ea8c5b098e11043fb8bb50846102c01f8b7118ba00ec2bb4029a21604e425d84da804b14ec010c0210a1600a40608024805300842888a7e804300a408089e31402008450e897704b6033a014c02914fe02a4284810113c625dc08b80210342287453b819105ca15cc5ee850f025100a6054802900f6000c010867d0d8a00a44bb81011d220dfc0238541016d00a608089e3150200844bb80b714ee01643fd87cb143a16840c8905d1d5e2972010c021017a29da013c0030e710086013857b004229fc00782e5004229fc033800f150232f469b8285013a00a412380590ff61f2c3f9875d0cc204044f18a0112ee23cc15d901121960d5467a8cf30afe058406c83f3065100a604e8241020200a44d48027004229fc02c87fb0f961fcc3ae800f1502019c30c89ff12ea296c15d901121963abc0b0824f065100a603a8990804f00a428080268053008403b8a7e804f00840608a7e804b04044f140218a1e144428480cf0d3615cc080838902520c741728bfc802305bc0e180590fe232ec3f987b50ea6004417382cd09c6168c31e84b10fc900461a1823f138200ac71140078b5e00a4121816503ca056a001c03700060044010821b000d008601380110826412c34986590d2a))) (q (q (ReplayFast.packedGroup 5 0x62c00a8bda8033061c038853f0d760404026858b003a3c247aa87ab0e4e1d6400c817105b6021400f805b000100668148018803f1284051401d801a1aec00891012052006a00ac57b08823c247aa876b0f461eac21484691a061c4c39387590f8a34340a181470002035481d84930f321c5c376814f0fb605c2003c8110d65000e1648ea7000610bc00380fd00a20052003c00312be10bc10a800312be08fc1a19053085e085c7ae800716be03ac4d082012231001e001842f05923a9c08181d90029000e0248057000e000c1648ea7047e0d0c8298f5d002a042c081801f1432446400e8dad16bd007610582051f5500561648ea7047e0d0c8298f5d017e02cc50c8061003d001e1648ea7047e0d0c8298f5d01fa018c025802f017e001c50c86790029000e1648ea7047e0d0c8298f5d009e007401580670006026405c806e80073d74027802b05923a9c085801d139208fc04982bd086a184c30e8f5d00060d3401b805c809f08fc1a1804f000e0c64469404f85923a9c1a1823f1162272417780151ca202fc027808f057a1cd403482230c26120c246842680af025402b4037807a00fc01b818b06f501ae0a4806b00d9016602a86ab00b101c602b81af00b101be08c8ebe800b001402b402180ca017c297802080db14cc010406b88720082034c43b0041019e0ab802080cb12f4010406386860b8202fc56f0041016e02d80bb0052337c016400180022a52004c0010011005e000801680bb000454c405b8002430a02cc0010245015e0008abe80ab0004480405380022542026c00115c1011e0008a46808b00045374043800227f2020c00113e500fe0008a28807b00044c4403b80022a2a01bc001153d00b60008a0c803700044fc40198002252a009c00112dd00460008964801f295c000c03b006e112c0808001006e05bc0ed800f00b2006c3f9400f801e08fc1a1802d0a7241a400985ad006e05bc0ed803d005a140408080108027008401b816f03b6000401e823f068600b428081d906720d340338a3900263ffc4d78a66801f00f411f8343001e19f400c90690d8900f6285802c8077292c0164037800a00b2007c02d0a02003c0808f5d021900b601681af00020542016c03700b21fcc3d28753005a01dc01d81c305ae18f426483bb0fdd00ee15f802c806f00b435582c2805b052c01b811d00ed005600a89b303d60ed41a181eb047e00b201cc545006b1ab401040018c2e000200fc01f0005000601c8001006a16c4462804d142100060008077006a05bc09a80588003000401a89f48003019c01a800113920d342018956807300e401a8101209a266201cc1d7006b) (ReplayFast.packedGroup 3 0x64029895c8013003c08080bb009a0292003c1010176001c05e80070d7601c4004802700b10026080804d000e003400a8675001201c4080801100860c94019401180e214fc00686bb0202028400983250061002600d8a1710320042003c007003a26bc02a4007801e047400a867500e200b466f80070eae1af43e5804500a6002401e8d070071001e08e807119be1d443ad8045028a009402f800700410076038873d00b1006602f8034802b137428980bd020204a402686bb00e214fc00c84a10b2e151400a800f00e200343b584290f8a015200ac6bb00e214fc25085970a8a13740068047005200f44ad801b0082)) (q (ReplayFast.packedGroup 2 0x143c0004003820206840ca812917a500060008a4b00090006038800700021aac02a8003005a00240224003813a000a000c6ab000202740078055005a008c01d8101017600f488387570e4a0c14058802500ca01aa000c101007e1aac02a800f000202ec01e833b0ee2259c01e800b069a272401680170066) (ReplayFast.packedGroup 1 0x380010202001400140018a220002003c3170001000e003838d0005001e7b48000800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25770 : (runProg 6 (evenMask 217) (s25770,get4 s25770 0) p25770).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h54 h56 h64 h76 h78 h79 h84 h91 h100 h108 h117 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s25770 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3868,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z997 84),(R (R Z5563 u56 56) u120 120),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1817,(R Z7136 u28 28),Z1817,Z1817⟩,(R u84 Z2707 84)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4370,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1146 7),(R (R Z5836 u56 56) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2012 71),(R Z7589 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u65 Z422 65),Z4670,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1388 91),Z6358,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u108 (R u100 Z2270 100) 108),Z3422⟩,⟨⟨(R u7 Z722 7),(R Z5041 u78 78),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1638,(R Z6845 u28 28),Z1638,Z1638⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),Z3641⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4059 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1013 84),Z5632,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u108 (R u100 Z1861 100) 108),Z7224,(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,(R (R Z2848 u53 53) u56 56)⟩,⟨⟨(R u7 Z302 7),Z4438,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1203 u20 20),Z5954,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u100 Z2067 100),(R Z7761 u28 28),(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z476,(R (R Z4724 u56 56) u120 120),Z476,Z476⟩,⟨Z1461,Z6506,Z1461,Z1461⟩,(R Z2321 u61 61),Z3452⟩,⟨⟨(R (R (R Z807 u76 76) u78 78) u79 79),Z5267,(R (R (R Z807 u76 76) u78 78) u79 79),(R (R (R Z807 u76 76) u78 78) u79 79)⟩,⟨(R u1 Z1672 1),Z6896,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 (R u117 Z2538 117) 121),Z3696⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4116 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u117 Z1064 117),(R (R Z5744 u56 56) u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1924,(R Z7343 u28 28),Z1924,Z1924⟩,(R u121 Z2949 121)⟩,⟨⟨(R u71 Z329 71),(R (R Z4541 u56 56) u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z6062 u28 28),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,(R u121 Z2125 121),(R u126 Z3303 126)⟩,⟨⟨(R u12 Z557 12),(R Z4968 u78 78),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u126 Z1533 126),Z6642,(R u126 Z1533 126),(R u126 Z1533 126)⟩,(R u126 Z2391 126),Z3519⟩,⟨⟨Z859,Z5332,Z859,Z859⟩,⟨Z1730,(R Z6999 u28 28),Z1730,Z1730⟩,Z2610,Z3754⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4262,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1108,(R (R Z5799 u56 56) u120 120),Z1108,Z1108⟩,⟨(R Z1974 u118 118),(R Z7450 u28 28),(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u71 Z363 71),Z4598,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1331,Z6166,Z1331,Z1331⟩,Z2204,Z3352⟩,⟨⟨Z653,(R Z5015 u78 78),Z653,Z653⟩,⟨(R u91 Z1584 91),Z6759,(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2425,Z3595⟩,⟨⟨(R u84 Z906 84),Z5391,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1755,Z7083,Z1755,Z1755⟩,Z2655,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3882,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z1001 84),(R (R Z5574 u56 56) u120 120),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u100 Z1848 100),Z7181,(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u117 Z2758 117)⟩,⟨⟨Z269,Z4387,Z269,Z269⟩,⟨(R u71 Z1161 71),(R (R Z5844 u56 56) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2019 71),(R Z7594 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u108 Z3117 108)⟩,⟨⟨(R u65 Z430 65),(R (R Z4683 u56 56) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1392 91),Z6402,(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R u108 (R u100 Z2276 100) 108),Z3428⟩,⟨⟨(R u12 Z765 12),(R (R (R Z5054 u56 56) u78 78) u120 120),(R u12 Z765 12),(R u12 Z765 12)⟩,⟨Z1646,Z6884,Z1646,Z1646⟩,(R u108 Z2485 108),Z3647⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4079 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1017 84),(R (R Z5650 u56 56) u120 120),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1871,(R Z7255 u28 28),Z1871,Z1871⟩,(R u117 Z2862 117)⟩,⟨⟨(R u7 Z309 7),Z4447,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1208 u20 20) u56 56),Z5978,(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R Z2080 u120 120),Z7826,(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3255⟩,⟨⟨(R (R Z489 u76 76) u78 78),(R Z4921 u78 78),(R (R Z489 u76 76) u78 78),(R (R Z489 u76 76) u78 78)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6534 u28 28),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2336,Z3469⟩,⟨⟨(R u1 Z814 1),(R (R Z5289 u56 56) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1692 65),Z6919,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 Z2547 121),Z3713⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4211,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1077,(R (R Z5765 u56 56) u120 120),Z1077,Z1077⟩,⟨Z1931,Z7380,Z1931,Z1931⟩,(R u121 Z2955 121)⟩,⟨⟨(R u7 Z335 7),Z4551,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z6110,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,(R (R (R Z2157 u44 44) u46 46) u58 58),Z3318⟩,⟨⟨Z599,(R (R (R Z4976 u56 56) u78 78) u120 120),Z599,Z599⟩,⟨(R u126 Z1544 126),Z6682,(R u126 Z1544 126),(R u126 Z1544 126)⟩,Z2403,Z3546⟩,⟨⟨Z884,Z5341,Z884,Z884⟩,⟨(R Z1736 u36 36),Z7050,(R Z1736 u36 36),(R Z1736 u36 36)⟩,Z2619,Z3760⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4275,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1125 u118 118),(R (R Z5808 u56 56) u120 120),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1981 7),Z7465,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z3030 57)⟩,⟨⟨(R u71 Z367 71),Z4614,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u91 Z1369 91),Z6214,(R u91 Z1369 91),(R u91 Z1369 91)⟩,(R Z2210 u44 44),Z3359⟩,⟨⟨(R Z673 u30 30),(R Z5021 u78 78),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u91 Z1592 91),Z6767,(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2430,Z3610⟩,⟨⟨Z917,(R (R Z5409 u56 56) u120 120),Z917,Z917⟩,⟨Z1765,Z7104,Z1765,Z1765⟩,Z2660,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3911,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z1005 84),(R (R Z5605 u56 56) u120 120),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u108 (R u100 Z1852 100) 108),Z7189,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,⟨⟨Z286,(R (R Z4411 u56 56) u120 120),Z286,Z286⟩,⟨(R u71 Z1169 71),(R (R Z5854 u56 56) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2030,(R Z7633 u28 28),Z2030,Z2030⟩,(R u126 Z3203 126)⟩,⟨⟨(R u12 Z441 12),(R (R Z4698 u56 56) u120 120),(R u12 Z441 12),(R u12 Z441 12)⟩,⟨(R u91 Z1424 91),Z6426,(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u108 (R u100 Z2285 100) 108),Z3437⟩,⟨⟨Z774,Z5200,Z774,Z774⟩,⟨Z1654,Z6888,Z1654,Z1654⟩,Z2495,Z3663⟩⟩,⟨⟨⟨Z35,(R Z4087 u78 78),Z35,Z35⟩,⟨(R u84 Z1021 84),(R (R Z5722 u56 56) u120 120),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1897 u53 53),(R Z7297 u28 28),(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u117 Z2866 117)⟩,⟨⟨(R u7 Z317 7),Z4462,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1220 84),Z5994,(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R u57 Z2095 57),(R Z3259 u125 125)⟩,⟨⟨Z493,(R Z4941 u78 78),Z493,Z493⟩,⟨Z1487,(R Z6550 u28 28),Z1487,Z1487⟩,(R Z2345 u125 125),Z3491⟩,⟨⟨(R u1 Z827 1),(R (R Z5300 u56 56) u120 120),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1700 65),Z6926,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2560,Z3722⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4227,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1088,Z5773,Z1088,Z1088⟩,⟨(R u54 Z1940 54),Z7408,(R u54 Z1940 54),(R u54 Z1940 54)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z339 7),Z4567,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1280 121),Z6126,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R (R (R Z2162 u44 44) u46 46) u58 58),Z3325⟩,⟨⟨Z621,(R Z4982 u78 78),Z621,Z621⟩,⟨Z1556,Z6713,Z1556,Z1556⟩,Z2407,Z3563⟩,⟨⟨(R u84 Z894 84),Z5374,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1743,Z7070,Z1743,Z1743⟩,Z2629,Z3776⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z4294,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨Z1129,(R (R Z5815 u56 56) u120 120),Z1129,Z1129⟩,⟨(R u7 Z1990 7),Z7486,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z3055 121)⟩,⟨⟨Z386,Z4627,Z386,Z386⟩,⟨(R u91 Z1375 91),Z6294,(R u91 Z1375 91),(R u91 Z1375 91)⟩,(R u108 Z2222 108),Z3376⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5028 u78 78),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1606,(R Z6783 u28 28),Z1606,Z1606⟩,(R Z2449 u79 79),Z3615⟩,⟨⟨(R (R Z942 u20 20) u27 27),(R (R Z5518 u56 56) u120 120),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨(R Z1788 u36 36),(R Z7118 u28 28),(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2664,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3967,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1009 84),Z5617,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u100 Z1856 100),Z7197,(R u100 Z1856 100),(R u100 Z1856 100)⟩,(R u62 (R u54 Z2790 54) 62)⟩,⟨⟨(R Z295 u78 78),Z4430,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u71 Z1175 71),(R (R Z5866 u56 56) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2056 u36 36) u56 56),(R Z7695 u28 28),(R (R Z2056 u36 36) u56 56),(R (R Z2056 u36 36) u56 56)⟩,(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩,⟨⟨(R u12 Z453 12),Z4706,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u84 Z1431 84),(R Z6454 u28 28),(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R (R Z2316 u46 46) u61 61),Z3445⟩,⟨⟨Z782,Z5260,Z782,Z782⟩,⟨Z1658,Z6892,Z1658,Z1658⟩,Z2507,Z3690⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4110 u56 56) u78 78) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1046 u53 53),(R (R Z5735 u56 56) u120 120),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u117 Z1905 117),(R Z7322 u28 28),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z322 71),Z4518,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1235,Z6010,Z1235,Z1235⟩,(R u121 Z2117 121),(R u126 Z3291 126)⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R Z4946 u78 78),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨(R Z1497 u125 125),Z6594,(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R u126 Z2380 126),Z3503⟩,⟨⟨(R u65 Z847 65),(R (R Z5310 u56 56) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1706,Z6947,Z1706,Z1706⟩,(R Z2584 u58 58),Z3739⟩⟩,⟨⟨⟨Z88,(R (R Z4243 u56 56) u120 120),Z88,Z88⟩,⟨Z1103,(R (R Z5787 u56 56) u120 120),Z1103,Z1103⟩,⟨Z1959,(R Z7434 u28 28),Z1959,Z1959⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u7 Z343 7),Z4584,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z6142,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,(R u108 Z2177 108),Z3333⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z5010 u78 78),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R Z1578 u27 27),Z6745,(R Z1578 u27 27),(R Z1578 u27 27)⟩,Z2413,Z3570⟩,⟨⟨(R u84 Z902 84),Z5382,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u100 Z1751 100),Z7076,(R u100 Z1751 100),(R u100 Z1751 100)⟩,Z2642,Z3799⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4306,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1139 7),Z5821,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1996 7),(R Z7528 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 (R u91 Z3059 91) 121)⟩,⟨⟨(R u1 Z398 1),Z4647,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1379 91),Z6330,(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2234,Z3385⟩,⟨⟨(R u7 Z714 7),(R Z5035 u78 78),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6791,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R Z2453 u79 79),Z3620⟩,⟨⟨(R u84 Z950 84),Z5549,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u100 Z1794 100),(R Z7131 u28 28),(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R (R (R Z2689 u20 20) u36 36) u56 56),Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3875,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z998 84),Z5564,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u100 Z1845 100),Z7155,(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R u100 (R u84 Z2708 84) 100)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4371,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1148 7),Z5837,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2013 71),(R Z7590 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u65 Z424 65),Z4671,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1389 91),(R Z6362 u28 28),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u108 Z2271 108),Z3424⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5044 u56 56) u78 78) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1640,(R Z6846 u28 28),Z1640,Z1640⟩,(R (R Z2479 u44 44) u64 64),Z3642⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4067 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1014 84),(R (R Z5635 u56 56) u120 120),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u108 (R u100 Z1862 100) 108),Z7232,(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,(R (R Z2849 u53 53) u56 56)⟩,⟨⟨(R u7 Z304 7),Z4439,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1204 u20 20) u56 56),Z5958,(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨(R u100 Z2069 100),(R Z7766 u28 28),(R u100 Z2069 100),(R u100 Z2069 100)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z486,(R (R Z4726 u56 56) u120 120),Z486,Z486⟩,⟨(R (R Z1469 u30 30) u61 61),Z6514,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2325,Z3454⟩,⟨⟨(R (R Z808 u78 78) u79 79),(R (R Z5274 u56 56) u120 120),(R (R Z808 u78 78) u79 79),(R (R Z808 u78 78) u79 79)⟩,⟨(R u1 Z1674 1),Z6898,(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u121 Z2541 121),Z3707⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4118 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u117 Z1067 117),(R (R Z5750 u56 56) u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1925,(R Z7353 u28 28),Z1925,Z1925⟩,(R u121 Z2951 121)⟩,⟨⟨(R u71 Z332 71),(R (R Z4543 u56 56) u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1268 121),Z6074,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u121 Z2126 121),(R u126 Z3306 126)⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u44 44),(R Z4970 u78 78),(R (R (R u12 Z569 12) u28 28) u44 44),(R (R (R u12 Z569 12) u28 28) u44 44)⟩,⟨(R u126 Z1535 126),Z6646,(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R Z2396 u78 78),Z3521⟩,⟨⟨Z864,Z5333,Z864,Z864⟩,⟨Z1732,Z7038,Z1732,Z1732⟩,(R Z2611 u118 118),Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4263,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1114,Z5800,Z1114,Z1114⟩,⟨(R Z1975 u118 118),(R Z7451 u28 28),(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z364 71),Z4599,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1336,Z6182,Z1336,Z1336⟩,Z2206,Z3353⟩,⟨⟨Z654,(R (R (R Z5018 u56 56) u78 78) u120 120),Z654,Z654⟩,⟨(R u91 Z1586 91),Z6761,(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2426,Z3596⟩,⟨⟨Z909,(R (R Z5394 u56 56) u120 120),Z909,Z909⟩,⟨Z1756,Z7084,Z1756,Z1756⟩,Z2656,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3885,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u84 Z1002 84),Z5580,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u108 (R u100 Z1849 100) 108),Z7182,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,(R u117 Z2761 117)⟩,⟨⟨Z270,Z4391,Z270,Z270⟩,⟨(R u71 Z1163 71),(R (R Z5850 u56 56) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2021 71),(R Z7595 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3119⟩,⟨⟨(R u65 Z431 65),(R (R Z4684 u56 56) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1393 91),Z6406,(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u108 (R u100 Z2279 100) 108),Z3430⟩,⟨⟨(R u12 Z770 12),(R (R (R Z5055 u56 56) u78 78) u120 120),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1649,Z6885,Z1649,Z1649⟩,(R u108 Z2487 108),Z3649⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4082 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1018 84),Z5710,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1893,Z7275,Z1893,Z1893⟩,(R u117 Z2863 117)⟩,⟨⟨(R u7 Z314 7),Z4450,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z1209 84),Z5982,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2083,Z7831,Z2083,Z2083⟩,Z3256⟩,⟨⟨(R Z490 u76 76),(R Z4926 u78 78),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1476,(R Z6538 u28 28),Z1476,Z1476⟩,Z2339,Z3472⟩,⟨⟨(R u1 Z817 1),Z5292,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1694 65),Z6920,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 Z2548 121),Z3715⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4215,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1079,Z5766,Z1079,Z1079⟩,⟨(R u54 Z1934 54),Z7382,(R u54 Z1934 54),(R u54 Z1934 54)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 Z336 7),Z4554,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6114,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,(R (R (R Z2159 u44 44) u46 46) u58 58),Z3319⟩,⟨⟨Z603,(R Z4977 u78 78),Z603,Z603⟩,⟨(R Z1547 u78 78),Z6686,(R Z1547 u78 78),(R Z1547 u78 78)⟩,Z2404,Z3547⟩,⟨⟨(R Z887 u20 20),(R (R Z5349 u56 56) u120 120),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1738 u36 36),Z7051,(R Z1738 u36 36),(R Z1738 u36 36)⟩,Z2620,Z3762⟩⟩,⟨⟨⟨Z141,Z4278,Z141,Z141⟩,⟨(R Z1126 u118 118),Z5809,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u7 Z1984 7),Z7471,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z368 71),Z4618,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u91 Z1372 91),Z6226,(R u91 Z1372 91),(R u91 Z1372 91)⟩,(R Z2212 u44 44),Z3372⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5022 u78 78),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1594,Z6772,Z1594,Z1594⟩,Z2435,Z3611⟩,⟨⟨(R (R Z938 u20 20) u27 27),(R (R Z5415 u56 56) u120 120),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1779,Z7107,Z1779,Z1779⟩,Z2661,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3919,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1006 84),Z5608,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z7191,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,⟨⟨Z289,Z4414,Z289,Z289⟩,⟨(R u71 Z1171 71),Z5855,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2052 u36 36),(R Z7649 u28 28),(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u12 Z443 12),(R (R Z4699 u56 56) u120 120),(R u12 Z443 12),(R u12 Z443 12)⟩,⟨(R u91 (R u84 Z1425 84) 91),Z6430,(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,(R u108 (R Z2291 u76 76) 108),Z3439⟩,⟨⟨(R u12 Z775 12),(R (R Z5205 u56 56) u120 120),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1655,Z6889,Z1655,Z1655⟩,(R u108 Z2498 108),Z3665⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4091 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1022 84),Z5726,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1899,Z7300,Z1899,Z1899⟩,Z2868⟩,⟨⟨(R u71 Z318 71),Z4466,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1222,Z5998,Z1222,Z1222⟩,(R u57 Z2100 57),(R Z3260 u125 125)⟩,⟨⟨(R u12 Z497 12),(R Z4943 u78 78),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1490,(R Z6558 u28 28),Z1490,Z1490⟩,(R Z2346 u125 125),Z3498⟩,⟨⟨(R u65 Z840 65),Z5301,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1701 65),Z6931,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u54 Z2573 54),Z3733⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4231,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u54 Z1089 54),(R (R Z5776 u56 56) u120 120),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1951,(R Z7413 u28 28),Z1951,Z1951⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z340 7),Z4570,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1288,(R Z6130 u28 28),Z1288,Z1288⟩,(R u108 Z2166 108),Z3326⟩,⟨⟨Z623,(R Z4985 u78 78),Z623,Z623⟩,⟨Z1557,Z6733,Z1557,Z1557⟩,Z2408,Z3564⟩,⟨⟨Z897,Z5376,Z897,Z897⟩,⟨Z1744,(R Z7072 u28 28),Z1744,Z1744⟩,Z2632,Z3784⟩⟩,⟨⟨⟨Z194,(R (R Z4301 u56 56) u120 120),Z194,Z194⟩,⟨(R u7 Z1132 7),Z5816,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1992 7),(R Z7491 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z3056 121)⟩,⟨⟨Z387,(R (R Z4637 u56 56) u120 120),Z387,Z387⟩,⟨(R u91 Z1376 91),(R Z6310 u28 28),(R u91 Z1376 91),(R u91 Z1376 91)⟩,(R u108 Z2224 108),Z3380⟩,⟨⟨(R u7 Z707 7),(R Z5029 u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1614,Z6786,Z1614,Z1614⟩,(R Z2450 u79 79),Z3616⟩,⟨⟨(R Z943 u27 27),Z5519,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R Z1789 u36 36),(R Z7128 u28 28),(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z2665,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3971,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1010 84),(R (R Z5622 u56 56) u120 120),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u100 Z1857 100),Z7199,(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R u62 (R u54 Z2792 54) 62)⟩,⟨⟨Z296,Z4431,Z296,Z296⟩,⟨Z1182,(R (R Z5867 u56 56) u120 120),Z1182,Z1182⟩,⟨(R u100 Z2057 100),(R Z7739 u28 28),(R u100 Z2057 100),(R u100 Z2057 100)⟩,Z3211⟩,⟨⟨(R u12 Z454 12),(R (R Z4721 u56 56) u120 120),(R u12 Z454 12),(R u12 Z454 12)⟩,⟨(R u84 Z1435 84),Z6486,(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R (R Z2318 u46 46) u61 61),Z3446⟩,⟨⟨Z804,Z5261,Z804,Z804⟩,⟨Z1659,Z6893,Z1659,Z1659⟩,(R u57 Z2509 57),Z3691⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4111 u56 56) u78 78) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1049 u53 53),(R (R Z5740 u56 56) u120 120),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u117 Z1911 117),Z7329,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z325 71),Z4523,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 Z1242 57),Z6022,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u121 Z2119 121),(R u126 Z3293 126)⟩,⟨⟨(R u12 Z547 12),(R (R (R Z4949 u56 56) u78 78) u120 120),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R Z1498 u125 125),Z6602,(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R u126 Z2382 126),Z3505⟩,⟨⟨(R u65 Z849 65),(R (R Z5311 u56 56) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1712,(R Z6961 u28 28),Z1712,Z1712⟩,Z2602,Z3741⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4244 u56 56) u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1104,Z5790,Z1104,Z1104⟩,⟨Z1963,(R Z7445 u28 28),Z1963,Z1963⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u7 Z344 7),Z4587,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z6150,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,Z2187,Z3337⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z5011 u78 78),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R Z1579 u27 27),Z6746,(R Z1579 u27 27),(R Z1579 u27 27)⟩,Z2415,Z3589⟩,⟨⟨(R u84 Z903 84),Z5385,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u100 Z1752 100),Z7077,(R u100 Z1752 100),(R u100 Z1752 100)⟩,Z2645,Z3818⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4308,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5825 u56 56) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1997 7),(R Z7568 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 (R u91 Z3060 91) 121)⟩,⟨⟨(R u65 Z415 65),Z4651,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1384 91),Z6342,(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2235,Z3386⟩,⟨⟨(R u7 Z716 7),(R Z5036 u78 78),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1634,(R Z6808 u28 28),Z1634,Z1634⟩,Z2454,Z3632⟩,⟨⟨(R u91 (R u84 Z952 84) 91),(R (R Z5556 u56 56) u120 120),(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,⟨(R u100 Z1796 100),(R Z7132 u28 28),(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R (R (R Z2691 u20 20) u36 36) u56 56),Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3880,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z999 84),(R (R Z5569 u56 56) u120 120),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z7175,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,(R u100 (R u84 Z2712 84) 100)⟩,⟨⟨Z247,Z4383,Z247,Z247⟩,⟨(R u7 Z1149 7),(R (R Z5840 u56 56) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2016 71),(R Z7591 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u65 Z427 65),(R (R Z4681 u56 56) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1390 91),Z6370,(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u108 (R u100 Z2273 100) 108),Z3425⟩,⟨⟨(R u7 Z725 7),(R Z5045 u78 78),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1641,Z6866,Z1641,Z1641⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),Z3644⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4070 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1015 84),Z5636,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z7250 u28 28),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,(R Z2850 u56 56)⟩,⟨⟨(R u7 Z305 7),Z4443,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5962,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2071,(R Z7768 u28 28),Z2071,Z2071⟩,Z3242⟩,⟨⟨(R (R Z487 u76 76) u78 78),(R (R Z4727 u56 56) u120 120),(R (R Z487 u76 76) u78 78),(R (R Z487 u76 76) u78 78)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6526,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2332,Z3456⟩,⟨⟨(R (R Z809 u76 76) u79 79),(R (R Z5282 u56 56) u120 120),(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨(R u1 Z1675 1),Z6899,(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R u121 Z2542 121),Z3708⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4119 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1070,(R (R Z5751 u56 56) u120 120),Z1070,Z1070⟩,⟨(R u54 Z1927 54),(R Z7359 u28 28),(R u54 Z1927 54),(R u54 Z1927 54)⟩,(R u121 Z2952 121)⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R Z4544 u56 56) u120 120),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u121 Z1270 121),Z6094,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u121 Z2128 121),(R Z3315 u120 120)⟩,⟨⟨(R (R (R u12 Z571 12) u28 28) u44 44),(R Z4971 u78 78),(R (R (R u12 Z571 12) u28 28) u44 44),(R (R (R u12 Z571 12) u28 28) u44 44)⟩,⟨(R u126 Z1539 126),Z6650,(R u126 Z1539 126),(R u126 Z1539 126)⟩,Z2401,Z3524⟩,⟨⟨Z873,(R (R Z5337 u56 56) u120 120),Z873,Z873⟩,⟨(R Z1734 u36 36),(R Z7043 u28 28),(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R Z2612 u118 118),Z3758⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4272,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1119,(R (R Z5804 u56 56) u120 120),Z1119,Z1119⟩,⟨(R Z1976 u118 118),Z7458,(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z365 71),(R (R Z4610 u56 56) u120 120),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1337,(R Z6194 u28 28),Z1337,Z1337⟩,Z2207,Z3355⟩,⟨⟨Z657,(R Z5019 u78 78),Z657,Z657⟩,⟨Z1588,Z6762,Z1588,Z1588⟩,Z2427,Z3608⟩,⟨⟨Z910,(R (R Z5400 u56 56) u120 120),Z910,Z910⟩,⟨Z1757,(R Z7085 u28 28),Z1757,Z1757⟩,Z2658,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3886,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z1003 84),(R (R Z5584 u56 56) u120 120),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u100 Z1850 100),Z7187,(R u100 Z1850 100),(R u100 Z1850 100)⟩,(R u117 Z2764 117)⟩,⟨⟨Z271,(R (R Z4409 u56 56) u120 120),Z271,Z271⟩,⟨(R u71 Z1165 71),(R (R Z5851 u56 56) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2022 71),(R Z7596 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 Z3200 126)⟩,⟨⟨Z436,Z4686,Z436,Z436⟩,⟨(R u91 Z1421 91),(R Z6410 u28 28),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u108 Z2280 108),Z3433⟩,⟨⟨(R u12 Z771 12),Z5198,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1652,Z6886,Z1652,Z1652⟩,Z2489,Z3651⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4083 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1019 84),(R (R Z5714 u56 56) u120 120),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1894 u53 53),Z7294,(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u117 Z2864 117)⟩,⟨⟨(R u7 Z315 7),(R (R Z4458 u56 56) u120 120),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1213 84),Z5986,(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R u57 Z2086 57),Z3257⟩,⟨⟨(R Z491 u78 78),(R Z4927 u78 78),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1484,(R Z6542 u28 28),Z1484,Z1484⟩,(R Z2342 u125 125),Z3475⟩,⟨⟨(R u1 Z823 1),(R (R Z5295 u56 56) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1695 65),(R Z6922 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u121 (R u117 Z2550 117) 121),Z3716⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4219,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1082,Z5768,Z1082,Z1082⟩,⟨(R u54 Z1936 54),Z7391,(R u54 Z1936 54),(R u54 Z1936 54)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u7 Z337 7),Z4555,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6118,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,(R (R Z2160 u44 44) u58 58),Z3321⟩,⟨⟨Z609,(R Z4978 u78 78),Z609,Z609⟩,⟨Z1553,Z6702,Z1553,Z1553⟩,Z2405,Z3550⟩,⟨⟨(R u84 Z891 84),Z5364,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u100 Z1740 100),(R Z7058 u28 28),(R u100 Z1740 100),(R u100 Z1740 100)⟩,Z2623,Z3763⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4279,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z1127 u118 118),Z5810,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u7 Z1986 7),Z7476,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z3045 121)⟩,⟨⟨(R u71 Z369 71),Z4619,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u91 Z1373 91),Z6230,(R u91 Z1373 91),(R u91 Z1373 91)⟩,(R u108 Z2219 108),Z3373⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R Z5026 u56 56) u78 78) u120 120),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u91 Z1597 91),Z6773,(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2438,Z3613⟩,⟨⟨(R Z940 u20 20),(R (R Z5416 u56 56) u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1782,(R Z7108 u28 28),Z1782,Z1782⟩,Z2662,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3923,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z1007 84),Z5609,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u100 Z1854 100),(R Z7192 u28 28),(R u100 Z1854 100),(R u100 Z1854 100)⟩,(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,⟨⟨Z292,Z4426,Z292,Z292⟩,⟨(R u71 Z1172 71),(R (R Z5860 u56 56) u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2053 u36 36) u56 56),(R Z7650 u28 28),(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u12 Z451 12),(R (R Z4700 u56 56) u120 120),(R u12 Z451 12),(R u12 Z451 12)⟩,⟨(R u91 Z1427 91),Z6442,(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2295,Z3441⟩,⟨⟨(R u12 Z777 12),(R (R Z5232 u56 56) u120 120),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1656,Z6890,Z1656,Z1656⟩,Z2500,Z3670⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4095 u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1023,(R (R Z5729 u56 56) u120 120),Z1023,Z1023⟩,⟨(R u117 Z1900 117),Z7301,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R Z2876 u120 120)⟩,⟨⟨(R u71 Z319 71),Z4467,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1225 84),Z6002,(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R u121 Z2112 121),(R Z3261 u125 125)⟩,⟨⟨(R u12 Z500 12),(R Z4944 u78 78),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R Z1495 u125 125),(R Z6562 u28 28),(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R Z2347 u125 125),Z3500⟩,⟨⟨(R u65 Z843 65),Z5302,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1703 65),(R Z6936 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2576,Z3735⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4241 u56 56) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u54 Z1092 54),(R (R Z5780 u56 56) u120 120),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z1954,Z7416,Z1954,Z1954⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u7 Z341 7),(R (R Z4579 u56 56) u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1296,Z6134,Z1296,Z1296⟩,(R u108 Z2173 108),Z3327⟩,⟨⟨Z625,(R (R (R Z4988 u56 56) u78 78) u120 120),Z625,Z625⟩,⟨Z1569,(R Z6738 u28 28),Z1569,Z1569⟩,Z2411,Z3566⟩,⟨⟨Z899,(R (R Z5379 u56 56) u120 120),Z899,Z899⟩,⟨(R u100 Z1749 100),Z7074,(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2635,Z3789⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4302 u56 56) u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1135 7),Z5817,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1993 7),(R Z7502 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 (R u91 Z3057 91) 121)⟩,⟨⟨(R u1 Z392 1),(R (R Z4639 u56 56) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1377 91),Z6318,(R u91 Z1377 91),(R u91 Z1377 91)⟩,Z2226,Z3382⟩,⟨⟨(R u7 Z710 7),(R Z5030 u78 78),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6788,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R Z2451 u79 79),Z3618⟩,⟨⟨(R u91 (R u84 Z945 84) 91),(R (R Z5539 u56 56) u120 120),(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,⟨(R Z1790 u36 36),(R Z7129 u28 28),(R Z1790 u36 36),(R Z1790 u36 36)⟩,Z2666,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4055 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1011 84),(R (R Z5629 u56 56) u120 120),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u108 (R u100 Z1858 100) 108),Z7200,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,Z2825⟩,⟨⟨(R Z297 u78 78),Z4434,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1184,Z5868,Z1184,Z1184⟩,⟨Z2058,(R Z7752 u28 28),Z2058,Z2058⟩,Z3231⟩,⟨⟨(R u12 Z456 12),(R (R Z4722 u56 56) u120 120),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u84 Z1438 84),(R Z6494 u28 28),(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R (R Z2319 u46 46) u61 61),Z3449⟩,⟨⟨(R (R (R Z805 u76 76) u78 78) u79 79),(R (R Z5265 u56 56) u120 120),(R (R (R Z805 u76 76) u78 78) u79 79),(R (R (R Z805 u76 76) u78 78) u79 79)⟩,⟨(R u1 Z1663 1),Z6894,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u57 Z2515 57),Z3692⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4112 u56 56) u78 78) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u117 Z1056 117),Z5741,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1914 117),(R Z7333 u28 28),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z326 71),Z4527,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 Z1244 57),Z6026,(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R u121 Z2121 121),(R u126 Z3294 126)⟩,⟨⟨(R u12 Z548 12),(R Z4951 u78 78),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R Z1499 u125 125),Z6622,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u126 Z2386 126),Z3506⟩,⟨⟨(R u65 Z854 65),Z5327,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1720,(R Z6972 u28 28),Z1720,Z1720⟩,(R Z2607 u118 118),Z3750⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4258,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1105,(R (R Z5793 u56 56) u120 120),Z1105,Z1105⟩,⟨(R Z1971 u118 118),(R Z7446 u28 28),(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u71 Z361 71),Z4590,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1322,Z6158,Z1322,Z1322⟩,Z2189,Z3341⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z5013 u78 78),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R u91 Z1580 91),Z6749,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2418,Z3591⟩,⟨⟨(R u84 Z904 84),(R (R Z5387 u56 56) u120 120),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u100 Z1753 100),Z7079,(R u100 Z1753 100),(R u100 Z1753 100)⟩,Z2647,Z3821⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4310,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1143 7),(R (R Z5829 u56 56) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2007 71),(R Z7578 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3071⟩,⟨⟨(R u65 Z418 65),(R (R Z4662 u56 56) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1385 91),Z6346,(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2241,Z3388⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5039 u56 56) u78 78) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1635,(R Z6841 u28 28),Z1635,Z1635⟩,Z2463,Z3633⟩,⟨⟨(R u91 Z958 91),Z5557,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u100 Z1797 100),(R Z7134 u28 28),(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R u100 Z2695 100),Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3881,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1000 84),Z5570,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u100 Z1847 100),Z7176,(R u100 Z1847 100),(R u100 Z1847 100)⟩,(R u117 Z2757 117)⟩,⟨⟨Z268,Z4386,Z268,Z268⟩,⟨(R u71 Z1158 71),Z5842,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2018 71),(R Z7592 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u108 Z3107 108)⟩,⟨⟨(R u65 Z428 65),(R (R Z4682 u56 56) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1391 91),Z6394,(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u108 Z2274 108),Z3427⟩,⟨⟨Z758,(R (R (R Z5048 u56 56) u78 78) u120 120),Z758,Z758⟩,⟨Z1642,Z6882,Z1642,Z1642⟩,Z2484,Z3645⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4071 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1016 84),(R (R Z5640 u56 56) u120 120),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u100 Z1867 100),(R Z7254 u28 28),(R u100 Z1867 100),(R u100 Z1867 100)⟩,(R Z2851 u53 53)⟩,⟨⟨(R u7 Z306 7),Z4446,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1207 u20 20) u56 56),Z5974,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u100 Z2074 100),Z7824,(R u100 Z2074 100),(R u100 Z2074 100)⟩,Z3254⟩,⟨⟨(R (R Z488 u76 76) u78 78),Z4730,(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨(R (R Z1471 u30 30) u61 61),Z6530,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,Z2334,Z3458⟩,⟨⟨Z811,Z5286,Z811,Z811⟩,⟨(R u65 Z1689 65),Z6900,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 (R u117 Z2544 117) 121),Z3710⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4191,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1076,Z5759,Z1076,Z1076⟩,⟨Z1928,(R Z7360 u28 28),Z1928,Z1928⟩,(R u121 Z2953 121)⟩,⟨⟨Z334,Z4546,Z334,Z334⟩,⟨(R u121 Z1271 121),Z6102,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2136,Z3317⟩,⟨⟨(R (R (R u12 Z572 12) u28 28) u44 44),(R Z4972 u78 78),(R (R (R u12 Z572 12) u28 28) u44 44),(R (R (R u12 Z572 12) u28 28) u44 44)⟩,⟨(R u126 Z1541 126),Z6666,(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2402,Z3545⟩,⟨⟨Z882,Z5339,Z882,Z882⟩,⟨(R Z1735 u36 36),Z7048,(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2613,Z3759⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4274,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1124 u118 118),Z5806,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1977,Z7461,Z1977,Z1977⟩,(R u57 Z3029 57)⟩,⟨⟨(R u71 Z366 71),(R (R Z4611 u56 56) u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1338,Z6206,Z1338,Z1338⟩,Z2209,Z3357⟩,⟨⟨Z663,(R Z5020 u78 78),Z663,Z663⟩,⟨(R u91 Z1590 91),Z6766,(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2428,Z3609⟩,⟨⟨Z915,(R (R Z5405 u56 56) u120 120),Z915,Z915⟩,⟨Z1763,(R Z7097 u28 28),Z1763,Z1763⟩,Z2659,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3899 u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z1004 84),(R (R Z5585 u56 56) u120 120),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u100 Z1851 100),Z7188,(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,⟨⟨Z285,(R (R Z4410 u56 56) u120 120),Z285,Z285⟩,⟨(R u71 Z1167 71),Z5852,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2023 71),Z7615,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 Z3202 126)⟩,⟨⟨Z440,Z4691,Z440,Z440⟩,⟨(R u91 (R u84 Z1422 84) 91),Z6422,(R u91 (R u84 Z1422 84) 91),(R u91 (R u84 Z1422 84) 91)⟩,(R u108 (R u100 Z2282 100) 108),Z3434⟩,⟨⟨Z773,Z5199,Z773,Z773⟩,⟨Z1653,Z6887,Z1653,Z1653⟩,(R u108 Z2493 108),Z3661⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4086 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1020 84),Z5716,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z1895 u53 53),Z7295,(R Z1895 u53 53),(R Z1895 u53 53)⟩,(R u117 Z2865 117)⟩,⟨⟨(R u7 Z316 7),(R (R Z4459 u56 56) u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1219 84),(R Z5990 u28 28),(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R u57 Z2089 57),(R Z3258 u125 125)⟩,⟨⟨(R (R Z492 u76 76) u78 78),(R (R (R Z4934 u56 56) u78 78) u120 120),(R (R Z492 u76 76) u78 78),(R (R Z492 u76 76) u78 78)⟩,⟨Z1485,(R Z6546 u28 28),Z1485,Z1485⟩,(R Z2344 u125 125),Z3488⟩,⟨⟨(R u1 Z825 1),Z5297,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1698 65),Z6925,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 (R u117 Z2551 117) 121),Z3719⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4223,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u54 Z1083 54),(R (R Z5771 u56 56) u120 120),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z1937,Z7396,Z1937,Z1937⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z338 7),Z4559,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1279 121),Z6122,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R Z2161 u46 46) u58 58),Z3322⟩,⟨⟨Z620,(R Z4980 u78 78),Z620,Z620⟩,⟨Z1555,Z6710,Z1555,Z1555⟩,Z2406,Z3551⟩,⟨⟨(R u84 Z892 84),(R (R Z5370 u56 56) u120 120),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u100 Z1741 100),Z7069,(R u100 Z1741 100),(R u100 Z1741 100)⟩,Z2625,Z3764⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z4283,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R Z1128 u118 118),(R (R Z5814 u56 56) u120 120),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u7 Z1987 7),Z7480,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 (R u91 Z3048 91) 121)⟩,⟨⟨(R u71 Z370 71),Z4623,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u91 Z1374 91),(R Z6254 u28 28),(R u91 Z1374 91),(R u91 Z1374 91)⟩,(R u108 Z2220 108),Z3375⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5027 u78 78),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1603 u79 79),Z6778,(R Z1603 u79 79),(R Z1603 u79 79)⟩,Z2439,Z3614⟩,⟨⟨(R (R Z941 u20 20) u27 27),Z5510,(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨(R Z1787 u36 36),Z7112,(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2663,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3935,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1008 84),(R (R Z5614 u56 56) u120 120),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u108 (R u100 Z1855 100) 108),Z7195,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,(R u62 (R u54 Z2789 54) 62)⟩,⟨⟨(R Z294 u78 78),Z4427,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u71 Z1174 71),(R (R Z5861 u56 56) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2055 u36 36) u56 56),(R Z7694 u28 28),(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u12 Z452 12),Z4702,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u91 (R u84 Z1429 84) 91),Z6446,(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,Z2310,Z3443⟩,⟨⟨Z778,(R (R Z5244 u56 56) u120 120),Z778,Z778⟩,⟨Z1657,(R Z6891 u28 28),Z1657,Z1657⟩,Z2504,Z3689⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4099 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1044,Z5732,Z1044,Z1044⟩,⟨(R u117 Z1903 117),Z7304,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z321 71),Z4515,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1232 u120 120),Z6006,(R Z1232 u120 120),(R Z1232 u120 120)⟩,(R u121 Z2115 121),(R Z3263 u125 125)⟩,⟨⟨(R Z519 u27 27),(R Z4945 u78 78),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R Z1496 u125 125),(R Z6566 u28 28),(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R u126 Z2377 126),Z3501⟩,⟨⟨(R u65 Z845 65),(R (R Z5304 u56 56) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1704 65),Z6943,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u54 Z2579 54),Z3737⟩⟩,⟨⟨⟨Z87,(R (R Z4242 u56 56) u120 120),Z87,Z87⟩,⟨(R u54 Z1095 54),(R (R Z5786 u56 56) u120 120),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨Z1957,Z7420,Z1957,Z1957⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u7 Z342 7),Z4582,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z6138,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,(R u108 Z2175 108),Z3328⟩,⟨⟨Z644,(R (R (R Z5009 u56 56) u78 78) u120 120),Z644,Z644⟩,⟨(R Z1574 u27 27),Z6743,(R Z1574 u27 27),(R Z1574 u27 27)⟩,Z2412,Z3569⟩,⟨⟨(R u84 Z901 84),Z5381,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u100 Z1750 100),Z7075,(R u100 Z1750 100),(R u100 Z1750 100)⟩,Z2637,Z3795⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4303 u56 56) u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z5820 u56 56) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1995 7),Z7506,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u1 Z396 1),Z4646,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u91 Z1378 91),Z6322,(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2233,Z3384⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5033 u56 56) u78 78) u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6790,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R Z2452 u79 79),Z3619⟩,⟨⟨(R u91 (R u84 Z948 84) 91),(R (R Z5548 u56 56) u120 120),(R u91 (R u84 Z948 84) 91),(R u91 (R u84 Z948 84) 91)⟩,⟨Z1791,(R Z7130 u28 28),Z1791,Z1791⟩,Z2668,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4058 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1012 84),Z5630,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R Z7217 u28 28),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,Z2843⟩,⟨⟨(R Z298 u78 78),Z4435,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1196,(R (R Z5872 u56 56) u120 120),Z1196,Z1196⟩,⟨(R u100 Z2061 100),(R Z7753 u28 28),(R u100 Z2061 100),(R u100 Z2061 100)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z459,(R (R Z4723 u56 56) u120 120),Z459,Z459⟩,⟨Z1447,Z6502,Z1447,Z1447⟩,(R (R Z2320 u46 46) u61 61),Z3451⟩,⟨⟨(R (R (R Z806 u76 76) u78 78) u79 79),Z5266,(R (R (R Z806 u76 76) u78 78) u79 79),(R (R (R Z806 u76 76) u78 78) u79 79)⟩,⟨(R u1 Z1666 1),Z6895,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u121 Z2535 121),Z3694⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4114 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u117 Z1058 117),Z5742,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1919,Z7337,Z1919,Z1919⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u71 Z328 71),Z4531,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1245 57),Z6030,(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R u121 Z2123 121),(R u126 Z3302 126)⟩,⟨⟨(R u12 Z551 12),(R Z4966 u78 78),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u126 Z1530 126),Z6634,(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R u126 Z2388 126),Z3517⟩,⟨⟨(R u65 Z856 65),Z5330,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1729,(R Z6996 u28 28),Z1729,Z1729⟩,(R Z2608 u118 118),Z3753⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4259,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1107,Z5794,Z1107,Z1107⟩,⟨(R Z1973 u118 118),(R Z7448 u28 28),(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z3018⟩,⟨⟨(R u71 Z362 71),Z4595,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1328,Z6162,Z1328,Z1328⟩,Z2200,Z3351⟩,⟨⟨(R Z651 u79 79),(R Z5014 u78 78),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1583,(R Z6754 u28 28),Z1583,Z1583⟩,Z2423,Z3593⟩,⟨⟨(R u84 Z905 84),Z5388,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u100 Z1754 100),Z7080,(R u100 Z1754 100),(R u100 Z1754 100)⟩,Z2651,Z3822⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4311,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1145 7),(R (R Z5835 u56 56) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2010 71),(R Z7588 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,⟨⟨(R u65 Z421 65),(R (R Z4663 u56 56) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1386 91),Z6350,(R u91 Z1386 91),(R u91 Z1386 91)⟩,(R u108 Z2269 108),Z3390⟩,⟨⟨(R u7 Z720 7),(R Z5040 u78 78),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1637,(R Z6843 u28 28),Z1637,Z1637⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),Z3635⟩,⟨⟨(R u91 Z961 91),Z5560,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u100 Z1799 100),(R Z7135 u28 28),(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u100 (R u84 Z2702 84) 100),Z3866⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25770 ok25770)
